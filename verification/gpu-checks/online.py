"""Does the online rescaling make the row sum lean high? fp32, 63 rows x n, randn. Emulates the
kernel's per-thread update (lse_update) sequentially over a row with (a) torch's fp32 exp and (b) a
correctly rounded fp32 exp (computed in float64, then rounded), and reports each sum's mean signed
relative error in fp32 eps against the float64 sum. Also the mean signed error of torch's fp32 exp
alone on arguments in [-20, 0]."""
import json, torch
torch.manual_seed(0)
EPS = torch.finfo(torch.float32).eps
d = -20 * torch.rand(1 << 24, device="cuda")
e32 = torch.exp(d).double(); e64 = torch.exp(d.double())
print(json.dumps({"exp_mean_err_eps": ((e32 - e64) / (EPS * e64)).mean().item(),
                  "exp_rms_err_eps": ((e32 - e64) / (EPS * e64)).pow(2).mean().sqrt().item()}), flush=True)
def exp_rn(x):  # correctly rounded fp32 exp
    return torch.exp(x.double()).float()
for n in (64, 256, 1024, 4096):
    for kind, ex in (("torch_exp", torch.exp), ("rounded_exp", exp_rn)):
        acc = []
        for seed in range(3):
            g = torch.Generator(device="cuda").manual_seed(seed)
            X = torch.randn(4096, n, device="cuda", generator=g)
            m = torch.full((X.shape[0],), float("-inf"), device="cuda"); s = torch.zeros(X.shape[0], device="cuda")
            for j in range(n):
                x = X[:, j]
                mn = torch.maximum(m, x); small = torch.minimum(m, x)
                e = torch.where(small == mn, torch.ones_like(x), ex(small - mn))
                s = torch.where(x > m, s * e + 1.0, s + e)
                m = mn
            X64 = X.double(); S64 = torch.exp(X64 - X64.amax(-1, keepdim=True)).sum(-1)
            acc.append(((s.double() - S64) / (EPS * S64)))
        a = torch.cat(acc)
        print(json.dumps({"n": n, "exp": kind, "sum_mean_err_eps": a.mean().item(), "se": (a.std() / a.numel() ** 0.5).item()}), flush=True)
