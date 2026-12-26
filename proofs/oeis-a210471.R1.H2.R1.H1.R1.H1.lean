import OMAReductions.R_oeis_a210471_R1_H2_R1_H1_R1
import Mathlib

-- Step oeis-a210471.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a210471.R1.H2.R1.H1.R1
-- Credit: @mattdax
-- H1 := ∀ m : ℕ, 10 ≤ m → m ≤ 310 → m % 2 = 0 →     (∀ r : ℕ, 1 ≤ r → 5 * (4 * m + 3) + 9 ≠ 2 ^ (4 * r + 2)) →     (¬ ∃ r u a : ℕ, 5 * m + 6 = 2 ^ r * u ∧ u % 2 = 1 ∧       3 * u + (4 * m + 3) = 2 ^ a) →     ∃ B : ℕ, ∀ k : ℕ, (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3))^[k] (5 * m + 6) % 2 = 1 →       (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3))^[k] (5 * m + 6) ≤ B

namespace ReturnBound

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249422 (via LTS Wiki)
-- Credit: @NickPlaysCrypto for checkTree and its soundness proof.
private def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | d + 1, i => checkTree f d i && checkTree f d (i + 2 ^ d)

private theorem checkTree_merge (f : ℕ → Bool) (d i : ℕ)
    (h1 : checkTree f d i = true) (h2 : checkTree f d (i + 2 ^ d) = true) :
    checkTree f (d + 1) i = true := by
  unfold checkTree
  rw [h1, h2]
  rfl

private theorem checkTree_sound (f : ℕ → Bool) (d i : ℕ) (h : checkTree f d i = true) :
    ∀ t, i ≤ t → t < i + 2 ^ d → f t = true := by
  induction d generalizing i with
  | zero =>
    intro t h1 h2
    have : t = i := by omega
    subst this; exact h
  | succ d ih =>
    intro t h1 h2
    unfold checkTree at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : t < i + 2 ^ d
    · exact ih i h.1 t h1 hmid
    · exact ih (i + 2 ^ d) h.2 t (by omega) (by rw [Nat.pow_succ] at h2; omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a210471.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @kimihiro64 for the bound by the finite prefix.
private abbrev step (m u : ℕ) : ℕ :=
  if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3)

private theorem bound_of_repeat (f : ℕ → ℕ) (u i j : ℕ)
    (hij : i < j) (heq : f^[i] u = f^[j] u) :
    ∃ B : ℕ, ∀ k : ℕ, f^[k] u ≤ B := by
  let B := (Finset.range j).sup (fun t => f^[t] u)
  refine ⟨B, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < j
    · exact Finset.le_sup (f := fun t => f^[t] u) (Finset.mem_range.mpr hk)
    · have hsub : k - (j - i) < k := by omega
      have h1 : k - j + j = k := by omega
      have h2 : k - j + i = k - (j - i) := by omega
      have hh := congrArg (fun x => f^[k - j] x) heq
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, h1, h2] at hh
      exact hh ▸ ih _ hsub


private def earlyBlock (_i : ℕ) : ℕ :=
  0xd20007e001d60300c36014028080f87c018121a01707d050fc004ac1912d2700018080e404d1a1b41708856084af0d404214a4594051301011c0f000522e81f000190d400138170ecd94c0161680f0008d424002540f00064040a509c000007f0182311c320090b0005d12c160f8500348018040000e30080f06c0c02c780c800008152381d0342d00800000fe02000038030684402832000410008e02452008000000007c431600400800000000081d0180000000080061000000800

private def early (i : ℕ) : ℕ :=
  (earlyBlock i >>> (10 * (i % 512))) % 1024

private def lateBlock (_i : ℕ) : ℕ :=
  0x112200c63ca064809851c3b64312309302f8ceae9330edef7b81066d911de7318040181e010e785e43e47145300d77693f5a558664c9770263e4870bc944743d3503e1f47217873365035acb832822158e157430344aa289710a0bf1b04b0615b1913127c600c93917cffb30821f068074c4300611098a1104319c3d20c8f198b4478855f83d06c57548860415a0c44a1900f0e07d088be2805a0d900030761785c2180c10c69410142303c0f0d20a4390b89f020480cc1e1b8270cc0e

private def late (i : ℕ) : ℕ :=
  (lateBlock i >>> (10 * (i % 512))) % 1024


-- Parameter m = 10 + 2i. Each table entry is checked against the
-- actual iterates, so the table does not need to give the first repeat.
private def test (i : ℕ) : Bool :=
  let m := 10 + 2*i
  let u := 5*m+6
  decide (151 ≤ i) || decide (early i < late i ∧
    (step m)^[early i] u = (step m)^[late i] u)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_0 : checkTree test 3 0 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_8 : checkTree test 3 8 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_16 : checkTree test 3 16 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_24 : checkTree test 3 24 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_32 : checkTree test 3 32 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_40 : checkTree test 3 40 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_48 : checkTree test 3 48 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_56 : checkTree test 3 56 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_64 : checkTree test 3 64 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_72 : checkTree test 3 72 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_80 : checkTree test 3 80 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_88 : checkTree test 3 88 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_96 : checkTree test 3 96 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_104 : checkTree test 3 104 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_112 : checkTree test 3 112 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_120 : checkTree test 3 120 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_128 : checkTree test 3 128 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_136 : checkTree test 3 136 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_144 : checkTree test 3 144 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_152 : checkTree test 3 152 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_160 : checkTree test 3 160 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_168 : checkTree test 3 168 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_176 : checkTree test 3 176 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_184 : checkTree test 3 184 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_192 : checkTree test 3 192 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_200 : checkTree test 3 200 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_208 : checkTree test 3 208 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_216 : checkTree test 3 216 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_224 : checkTree test 3 224 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_232 : checkTree test 3 232 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_240 : checkTree test 3 240 = true :=
  by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem cert_3_248 : checkTree test 3 248 = true :=
  by decide +kernel
private theorem cert_4_0 : checkTree test 4 0 = true :=
  checkTree_merge test 3 0 cert_3_0 cert_3_8
private theorem cert_4_16 : checkTree test 4 16 = true :=
  checkTree_merge test 3 16 cert_3_16 cert_3_24
private theorem cert_4_32 : checkTree test 4 32 = true :=
  checkTree_merge test 3 32 cert_3_32 cert_3_40
private theorem cert_4_48 : checkTree test 4 48 = true :=
  checkTree_merge test 3 48 cert_3_48 cert_3_56
private theorem cert_4_64 : checkTree test 4 64 = true :=
  checkTree_merge test 3 64 cert_3_64 cert_3_72
private theorem cert_4_80 : checkTree test 4 80 = true :=
  checkTree_merge test 3 80 cert_3_80 cert_3_88
private theorem cert_4_96 : checkTree test 4 96 = true :=
  checkTree_merge test 3 96 cert_3_96 cert_3_104
private theorem cert_4_112 : checkTree test 4 112 = true :=
  checkTree_merge test 3 112 cert_3_112 cert_3_120
private theorem cert_4_128 : checkTree test 4 128 = true :=
  checkTree_merge test 3 128 cert_3_128 cert_3_136
private theorem cert_4_144 : checkTree test 4 144 = true :=
  checkTree_merge test 3 144 cert_3_144 cert_3_152
private theorem cert_4_160 : checkTree test 4 160 = true :=
  checkTree_merge test 3 160 cert_3_160 cert_3_168
private theorem cert_4_176 : checkTree test 4 176 = true :=
  checkTree_merge test 3 176 cert_3_176 cert_3_184
private theorem cert_4_192 : checkTree test 4 192 = true :=
  checkTree_merge test 3 192 cert_3_192 cert_3_200
private theorem cert_4_208 : checkTree test 4 208 = true :=
  checkTree_merge test 3 208 cert_3_208 cert_3_216
private theorem cert_4_224 : checkTree test 4 224 = true :=
  checkTree_merge test 3 224 cert_3_224 cert_3_232
private theorem cert_4_240 : checkTree test 4 240 = true :=
  checkTree_merge test 3 240 cert_3_240 cert_3_248
private theorem cert_5_0 : checkTree test 5 0 = true :=
  checkTree_merge test 4 0 cert_4_0 cert_4_16
private theorem cert_5_32 : checkTree test 5 32 = true :=
  checkTree_merge test 4 32 cert_4_32 cert_4_48
private theorem cert_5_64 : checkTree test 5 64 = true :=
  checkTree_merge test 4 64 cert_4_64 cert_4_80
private theorem cert_5_96 : checkTree test 5 96 = true :=
  checkTree_merge test 4 96 cert_4_96 cert_4_112
private theorem cert_5_128 : checkTree test 5 128 = true :=
  checkTree_merge test 4 128 cert_4_128 cert_4_144
private theorem cert_5_160 : checkTree test 5 160 = true :=
  checkTree_merge test 4 160 cert_4_160 cert_4_176
private theorem cert_5_192 : checkTree test 5 192 = true :=
  checkTree_merge test 4 192 cert_4_192 cert_4_208
private theorem cert_5_224 : checkTree test 5 224 = true :=
  checkTree_merge test 4 224 cert_4_224 cert_4_240
private theorem cert_6_0 : checkTree test 6 0 = true :=
  checkTree_merge test 5 0 cert_5_0 cert_5_32
private theorem cert_6_64 : checkTree test 6 64 = true :=
  checkTree_merge test 5 64 cert_5_64 cert_5_96
private theorem cert_6_128 : checkTree test 6 128 = true :=
  checkTree_merge test 5 128 cert_5_128 cert_5_160
private theorem cert_6_192 : checkTree test 6 192 = true :=
  checkTree_merge test 5 192 cert_5_192 cert_5_224
private theorem cert_7_0 : checkTree test 7 0 = true :=
  checkTree_merge test 6 0 cert_6_0 cert_6_64
private theorem cert_7_128 : checkTree test 7 128 = true :=
  checkTree_merge test 6 128 cert_6_128 cert_6_192
private theorem cert_8_0 : checkTree test 8 0 = true :=
  checkTree_merge test 7 0 cert_7_0 cert_7_128


theorem cover (m : ℕ) (hl : 10 ≤ m) (hu : m ≤ 310) (he : m % 2 = 0) :
    ∃ B : ℕ, ∀ k : ℕ, (step m)^[k] (5*m+6) ≤ B := by
  let i := (m-10)/2
  have h := checkTree_sound test 8 0 cert_8_0 i (by omega) (by omega)
  have eq : 10 + 2*i = m := by omega
  have hi : ¬ 151 ≤ i := by omega
  simp only [test, hi, decide_false, Bool.false_or, decide_eq_true_eq, eq] at h
  exact bound_of_repeat _ _ _ _ h.1 h.2

end ReturnBound

theorem OMA.solution : OMA.R_oeis_a210471_R1_H2_R1_H1_R1.H1 := by
  intro m hl hu he _ _
  obtain ⟨B,hB⟩ := ReturnBound.cover m hl hu he
  exact ⟨B,fun k _ => hB k⟩
