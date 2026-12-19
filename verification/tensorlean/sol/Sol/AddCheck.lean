import Sol.AddConc
namespace Sol.AddConc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b0 : ∀ m < 16, check (0 + m) = true := by decide
theorem check_r0 (n : Nat) (h1 : 0 ≤ n) (h2 : n < 16) : check n = true := by
  have h := check_b0 (n - 0) (by omega)
  rwa [show 0 + (n - 0) = n by omega] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b1 : ∀ m < 16, check (16 + m) = true := by decide
theorem check_r1 (n : Nat) (h1 : 16 ≤ n) (h2 : n < 32) : check n = true := by
  have h := check_b1 (n - 16) (by omega)
  rwa [show 16 + (n - 16) = n by omega] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b2 : ∀ m < 16, check (32 + m) = true := by decide
theorem check_r2 (n : Nat) (h1 : 32 ≤ n) (h2 : n < 48) : check n = true := by
  have h := check_b2 (n - 32) (by omega)
  rwa [show 32 + (n - 32) = n by omega] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b3 : ∀ m < 16, check (48 + m) = true := by decide
theorem check_r3 (n : Nat) (h1 : 48 ≤ n) (h2 : n < 64) : check n = true := by
  have h := check_b3 (n - 48) (by omega)
  rwa [show 48 + (n - 48) = n by omega] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b4 : ∀ m < 16, check (64 + m) = true := by decide
theorem check_r4 (n : Nat) (h1 : 64 ≤ n) (h2 : n < 80) : check n = true := by
  have h := check_b4 (n - 64) (by omega)
  rwa [show 64 + (n - 64) = n by omega] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b5 : ∀ m < 16, check (80 + m) = true := by decide
theorem check_r5 (n : Nat) (h1 : 80 ≤ n) (h2 : n < 96) : check n = true := by
  have h := check_b5 (n - 80) (by omega)
  rwa [show 80 + (n - 80) = n by omega] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b6 : ∀ m < 16, check (96 + m) = true := by decide
theorem check_r6 (n : Nat) (h1 : 96 ≤ n) (h2 : n < 112) : check n = true := by
  have h := check_b6 (n - 96) (by omega)
  rwa [show 96 + (n - 96) = n by omega] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b7 : ∀ m < 16, check (112 + m) = true := by decide
theorem check_r7 (n : Nat) (h1 : 112 ≤ n) (h2 : n < 128) : check n = true := by
  have h := check_b7 (n - 112) (by omega)
  rwa [show 112 + (n - 112) = n by omega] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b8 : ∀ m < 16, check (128 + m) = true := by decide
theorem check_r8 (n : Nat) (h1 : 128 ≤ n) (h2 : n < 144) : check n = true := by
  have h := check_b8 (n - 128) (by omega)
  rwa [show 128 + (n - 128) = n by omega] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b9 : ∀ m < 16, check (144 + m) = true := by decide
theorem check_r9 (n : Nat) (h1 : 144 ≤ n) (h2 : n < 160) : check n = true := by
  have h := check_b9 (n - 144) (by omega)
  rwa [show 144 + (n - 144) = n by omega] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b10 : ∀ m < 16, check (160 + m) = true := by decide
theorem check_r10 (n : Nat) (h1 : 160 ≤ n) (h2 : n < 176) : check n = true := by
  have h := check_b10 (n - 160) (by omega)
  rwa [show 160 + (n - 160) = n by omega] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b11 : ∀ m < 16, check (176 + m) = true := by decide
theorem check_r11 (n : Nat) (h1 : 176 ≤ n) (h2 : n < 192) : check n = true := by
  have h := check_b11 (n - 176) (by omega)
  rwa [show 176 + (n - 176) = n by omega] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b12 : ∀ m < 16, check (192 + m) = true := by decide
theorem check_r12 (n : Nat) (h1 : 192 ≤ n) (h2 : n < 208) : check n = true := by
  have h := check_b12 (n - 192) (by omega)
  rwa [show 192 + (n - 192) = n by omega] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b13 : ∀ m < 16, check (208 + m) = true := by decide
theorem check_r13 (n : Nat) (h1 : 208 ≤ n) (h2 : n < 224) : check n = true := by
  have h := check_b13 (n - 208) (by omega)
  rwa [show 208 + (n - 208) = n by omega] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b14 : ∀ m < 16, check (224 + m) = true := by decide
theorem check_r14 (n : Nat) (h1 : 224 ≤ n) (h2 : n < 240) : check n = true := by
  have h := check_b14 (n - 224) (by omega)
  rwa [show 224 + (n - 224) = n by omega] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_b15 : ∀ m < 16, check (240 + m) = true := by decide
theorem check_r15 (n : Nat) (h1 : 240 ≤ n) (h2 : n < 256) : check n = true := by
  have h := check_b15 (n - 240) (by omega)
  rwa [show 240 + (n - 240) = n by omega] at h
theorem check_all : ∀ n < 256, check n = true := by
  intro n hn
  by_cases h0 : n < 16
  · exact check_r0 n (by omega) h0
  by_cases h1 : n < 32
  · exact check_r1 n (by omega) h1
  by_cases h2 : n < 48
  · exact check_r2 n (by omega) h2
  by_cases h3 : n < 64
  · exact check_r3 n (by omega) h3
  by_cases h4 : n < 80
  · exact check_r4 n (by omega) h4
  by_cases h5 : n < 96
  · exact check_r5 n (by omega) h5
  by_cases h6 : n < 112
  · exact check_r6 n (by omega) h6
  by_cases h7 : n < 128
  · exact check_r7 n (by omega) h7
  by_cases h8 : n < 144
  · exact check_r8 n (by omega) h8
  by_cases h9 : n < 160
  · exact check_r9 n (by omega) h9
  by_cases h10 : n < 176
  · exact check_r10 n (by omega) h10
  by_cases h11 : n < 192
  · exact check_r11 n (by omega) h11
  by_cases h12 : n < 208
  · exact check_r12 n (by omega) h12
  by_cases h13 : n < 224
  · exact check_r13 n (by omega) h13
  by_cases h14 : n < 240
  · exact check_r14 n (by omega) h14
  exact check_r15 n (by omega) hn
end Sol.AddConc
