"""Run one mma.sync.m16n8k16 bf16->f32 per test on the GPU; write D.bin beside the inputs.

Compiles mma_src.SRC with NVRTC to a cubin for the card's own arch, loads it with the driver API in
torch's context, and launches it on torch-allocated buffers."""
import sys, os, ctypes
import torch
from cuda.bindings import nvrtc, driver as cu

sys.path.insert(0, os.path.dirname(__file__))
from mma_src import SRC

def chk(r):
    err, *rest = r if isinstance(r, tuple) else (r,)
    if int(err) != 0:
        raise RuntimeError(f'CUDA error {err}')
    return rest[0] if len(rest) == 1 else rest

def compile_cubin(arch):
    prog = chk(nvrtc.nvrtcCreateProgram(SRC.encode(), b'mma.cu', 0, [], []))
    opts = [f'--gpu-architecture={arch}'.encode(), b'-std=c++17']
    r = nvrtc.nvrtcCompileProgram(prog, len(opts), opts)
    log_n = chk(nvrtc.nvrtcGetProgramLogSize(prog)); log = b' ' * log_n
    nvrtc.nvrtcGetProgramLog(prog, log); print(log.decode(errors='replace').strip())
    chk(r)
    n = chk(nvrtc.nvrtcGetCUBINSize(prog)); buf = b' ' * n
    chk(nvrtc.nvrtcGetCUBIN(prog, buf))
    return buf

def main(d):
    torch.cuda.init(); dev = torch.device('cuda')
    cc = torch.cuda.get_device_capability()
    arch = f'sm_{cc[0]}{cc[1]}' + ('a' if cc[0] >= 9 else '')
    print('device', torch.cuda.get_device_name(), 'arch', arch, 'nvrtc', chk(nvrtc.nvrtcVersion()))
    cubin = compile_cubin(arch)
    with open(f'{d}/mma.cubin', 'wb') as f:
        f.write(cubin)
    torch.zeros(1, device=dev)  # make torch's (primary) context current
    mod = chk(cu.cuModuleLoadData(cubin))
    fn = chk(cu.cuModuleGetFunction(mod, b'mma_bf16'))
    def load(name, dt):
        raw = open(f'{d}/{name}.bin', 'rb').read()
        return torch.frombuffer(bytearray(raw), dtype=dt).to(dev)
    A = load('A', torch.int16); B = load('B', torch.int16); C = load('C', torch.int32)
    n = A.numel() // 256
    D = torch.full((n * 128,), -1, dtype=torch.int32, device=dev)
    args = (A.data_ptr(), B.data_ptr(), C.data_ptr(), D.data_ptr(), n)
    types = (ctypes.c_void_p,) * 4 + (ctypes.c_int,)
    wpb = 4
    torch.cuda.synchronize()
    chk(cu.cuLaunchKernel(fn, (n + wpb - 1) // wpb, 1, 1, 32 * wpb, 1, 1, 0, 0, (args, types), 0))
    chk(cu.cuCtxSynchronize())
    Dh = D.cpu()
    with open(f'{d}/D.bin', 'wb') as f:
        f.write(bytes(Dh.view(torch.uint8).tolist()))
    print('mmas', n, 'unwritten', int((Dh == -1).sum()))

if __name__ == '__main__':
    main(sys.argv[1])
