import OMAReductions.R_oeis_a004000_R2_H2_R1
import Mathlib

-- Step oeis-a004000.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a004000.R2.H2.R1
-- Credit: @mattdax
-- H1 := ∀ m : ℕ, 1000 < m → m ≤ 2000 → (∃ i j : ℕ, (OMA.S_oeis_a004000.rats)^[i] m = (OMA.S_oeis_a004000.rats)^[j] 1) ∨       (∃ i p : ℕ, 0 < p ∧ (OMA.S_oeis_a004000.rats)^[i + p] m = (OMA.S_oeis_a004000.rats)^[i] m)

namespace RatsWindow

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

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/180403 (via LTS Wiki)
-- Credit: @faddat for using the parent insertion-sort identity and two kinds of witnesses.
open OMA.S_oeis_a004000

private def r (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (((Nat.digits 10 (n + rev n)).insertionSort (· ≤ ·))).reverse

private theorem rats_eq : rats = r :=
  funext fun n => (OMA.R_oeis_a004000_R2.rats_eq_insertionSort n).symm

-- One tag bit and two five-bit iteration counts per start. A zero tag
-- means an intersection with the orbit of 1, a one tag a periodic orbit.
private def entryBlock (i : ℕ) : ℕ :=
  cond (Nat.blt i 512)
    (cond (Nat.blt i 256)
      (cond (Nat.blt i 128)
        (cond (Nat.blt i 64)
          (0x9b122445c859ec20e7a28440b3624488b90b3d9039825088166c48911720e7b20791724502cd891222e42cf640f22e42a059b122445c859ec81e45c8541324e4488b90b3d903c8b90a82643ce610f380a12079d138904ce4)
          (0x40b3624488b90b3d903c8b90a8166c4891172167b20791721504c9391222e42cf640f22e42a0990f39844c9190a84e7a28440b3624488592320d09cf45088166c4891173b242a139e890902cd891222e42cde4273d121205))
        (cond (Nat.blt i 192)
          (0x92281649ce611324642a139e8a1102cd891221648c834273d1422059b122445cec90a84e7a24240b3624488b90b37909cf44848166c4891172167b0839e8a1102cd891222e42cf640e609422059b122445c839ec81e45c91)
          (0x9e890902cd891222e42cde4273d1212059b122445c859ec20e7a28440b3624488b90b3d9039825088166c4891172067b20791724502cd891222e42cf640f22e42a059b122445c859ec81e45c8541321e730859d937841982)))
      (cond (Nat.blt i 384)
        (cond (Nat.blt i 320)
          (0x40e609422059b122445c839ec81e45c9140b3624488b90b3d903c8b90a82649c891172167b20791720d04c879cc216764de10660a48a0592739844c9190a84e7a28440b3624488592320d09cf45088166c4891173b242a13)
          (0x9ec81e45c8341321e730859d93784198292281649ce611324642a139e8a1102cd891221648c834273d1422059b122445cec90a84e7a20040b3624488b90b37909cf44848166c4891172167b0839e8a1102cd891222e42cf6))
        (cond (Nat.blt i 448)
          (0x92320d09cf45088166c4891173b242a139e890902cd891222e42cde4273d1212059b122445c859ec20e7a28440b3624488b90b3d9039825088166c48911720e7b20791721442cd891222e42cf640f22e41a0992722445c85)
          (0x1172167b0839e8a1102cd891222e42cf640f22e772039b122445c859ec81e45c8510b3624488b90b3d903c8b90682649c891172167b20791720d04c879cc216764de10660a48a0592739844c9190a84e7a28440b36244885))))
    (cond (Nat.blt i 768)
      (cond (Nat.blt i 640)
        (cond (Nat.blt i 576)
          (0x91222e42cf640f22e41a0992722445c859ec81e45c8341321e730859d93784198292281649ce611324642a139e8a1102cd891221648c834273d1422059b122445cec90a84e7a24240b3624488b90b37909cf44848166c489)
          (0x92739844c9190a84e7a28440b3624488592320d09cf45088166c4891173b242a139e890902cd891222e42cde4273d1212059b122445c859ec81e7428440b3624488b90b3d903c8b9dc80e6c4891172167b20791721442cd8))
        (cond (Nat.blt i 704)
          (0x40b3624488b90b3d905cf45088166c4891172167b2079d0a1102cd891222e42cf640f22e772019b122445c859ec81e45c8510b3624488b90b3d903c8b90682649c891172167b20791720d04c879cc216764de10660a48a05)
          (0x9dc80e6c4891172167b20791721442cd891222e42cf640f22e41a0992722445c859ec81e45c8341321e730859d93784198292281649ce611324642a139e8a1102cd891221648c834273d1422059b122445cec90a84e7a242)))
      (cond (Nat.blt i 896)
        (cond (Nat.blt i 832)
          (0x91720d04c879cc216764de10660a48a0592739844c9190a84e7a28440b3624488592320d09cf45088166c48911721646a139e890902cd891222e42cf64173d1422059b122445c859ec81e7428440b3624488b90b3d903c8b)
          (0x4273d1422059b122445c8591a84e7a24240b3624488b90b3d905cf45088166c4891172167b2079d0a1102cd891222e42cf640f22e772039b122445c859ec81e45c8510b3624488b90b3d903c8b90682649c891172167b207))
        (cond (Nat.blt i 960)
          (0x9ec81e7428440b3624488b90b3d903c8b9dc80e6c4891172167b20791721442cd891222e42cf640f22e41a0992722445c859ec81e45c8341321e730859d93784198292281649ce611324642a139e8a1102cd891222e7c485)
          (0x9c922446c9190a84e7a2844073624488b9f121509cf45088166c48911721646a139e890902cd891222e42cf64173d1422059b122445c85))))

private def entry (i : ℕ) : ℕ :=
  (entryBlock i >>> (11 * (i % 64))) % 2048

private def ok (m w : ℕ) : Bool :=
  let i := (w >>> 1) % 32
  let j := w >>> 6
  if w % 2 = 0 then r^[i] m == r^[j] 1
  else decide (0 < j) && r^[i + j] m == r^[i] m

private theorem ok_sound (m w : ℕ) (h : ok m w = true) :
    (∃ i j : ℕ, rats^[i] m = rats^[j] 1) ∨
    (∃ i p : ℕ, 0 < p ∧ rats^[i+p] m = rats^[i] m) := by
  rw [rats_eq]
  simp only [ok] at h
  by_cases hc : w % 2 = 0
  · rw [if_pos hc] at h
    exact Or.inl ⟨_, _, by simpa using h⟩
  · rw [if_neg hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact Or.inr ⟨_, _, h.1, h.2⟩

private def test (i : ℕ) : Bool := decide (1000 ≤ i) || ok (1001+i) (entry i)

private theorem verify_5_0 : checkTree test 5 0 = true :=
  by decide +kernel
private theorem verify_5_32 : checkTree test 5 32 = true :=
  by decide +kernel
private theorem verify_5_64 : checkTree test 5 64 = true :=
  by decide +kernel
private theorem verify_5_96 : checkTree test 5 96 = true :=
  by decide +kernel
private theorem verify_5_128 : checkTree test 5 128 = true :=
  by decide +kernel
private theorem verify_5_160 : checkTree test 5 160 = true :=
  by decide +kernel
private theorem verify_5_192 : checkTree test 5 192 = true :=
  by decide +kernel
private theorem verify_5_224 : checkTree test 5 224 = true :=
  by decide +kernel
private theorem verify_5_256 : checkTree test 5 256 = true :=
  by decide +kernel
private theorem verify_5_288 : checkTree test 5 288 = true :=
  by decide +kernel
private theorem verify_5_320 : checkTree test 5 320 = true :=
  by decide +kernel
private theorem verify_5_352 : checkTree test 5 352 = true :=
  by decide +kernel
private theorem verify_5_384 : checkTree test 5 384 = true :=
  by decide +kernel
private theorem verify_5_416 : checkTree test 5 416 = true :=
  by decide +kernel
private theorem verify_5_448 : checkTree test 5 448 = true :=
  by decide +kernel
private theorem verify_5_480 : checkTree test 5 480 = true :=
  by decide +kernel
private theorem verify_5_512 : checkTree test 5 512 = true :=
  by decide +kernel
private theorem verify_5_544 : checkTree test 5 544 = true :=
  by decide +kernel
private theorem verify_5_576 : checkTree test 5 576 = true :=
  by decide +kernel
private theorem verify_5_608 : checkTree test 5 608 = true :=
  by decide +kernel
private theorem verify_5_640 : checkTree test 5 640 = true :=
  by decide +kernel
private theorem verify_5_672 : checkTree test 5 672 = true :=
  by decide +kernel
private theorem verify_5_704 : checkTree test 5 704 = true :=
  by decide +kernel
private theorem verify_5_736 : checkTree test 5 736 = true :=
  by decide +kernel
private theorem verify_5_768 : checkTree test 5 768 = true :=
  by decide +kernel
private theorem verify_5_800 : checkTree test 5 800 = true :=
  by decide +kernel
private theorem verify_5_832 : checkTree test 5 832 = true :=
  by decide +kernel
private theorem verify_5_864 : checkTree test 5 864 = true :=
  by decide +kernel
private theorem verify_5_896 : checkTree test 5 896 = true :=
  by decide +kernel
private theorem verify_5_928 : checkTree test 5 928 = true :=
  by decide +kernel
private theorem verify_5_960 : checkTree test 5 960 = true :=
  by decide +kernel
private theorem verify_5_992 : checkTree test 5 992 = true :=
  by decide +kernel
private theorem verify_6_0 : checkTree test 6 0 = true :=
  checkTree_merge test 5 0 verify_5_0 verify_5_32
private theorem verify_6_64 : checkTree test 6 64 = true :=
  checkTree_merge test 5 64 verify_5_64 verify_5_96
private theorem verify_6_128 : checkTree test 6 128 = true :=
  checkTree_merge test 5 128 verify_5_128 verify_5_160
private theorem verify_6_192 : checkTree test 6 192 = true :=
  checkTree_merge test 5 192 verify_5_192 verify_5_224
private theorem verify_6_256 : checkTree test 6 256 = true :=
  checkTree_merge test 5 256 verify_5_256 verify_5_288
private theorem verify_6_320 : checkTree test 6 320 = true :=
  checkTree_merge test 5 320 verify_5_320 verify_5_352
private theorem verify_6_384 : checkTree test 6 384 = true :=
  checkTree_merge test 5 384 verify_5_384 verify_5_416
private theorem verify_6_448 : checkTree test 6 448 = true :=
  checkTree_merge test 5 448 verify_5_448 verify_5_480
private theorem verify_6_512 : checkTree test 6 512 = true :=
  checkTree_merge test 5 512 verify_5_512 verify_5_544
private theorem verify_6_576 : checkTree test 6 576 = true :=
  checkTree_merge test 5 576 verify_5_576 verify_5_608
private theorem verify_6_640 : checkTree test 6 640 = true :=
  checkTree_merge test 5 640 verify_5_640 verify_5_672
private theorem verify_6_704 : checkTree test 6 704 = true :=
  checkTree_merge test 5 704 verify_5_704 verify_5_736
private theorem verify_6_768 : checkTree test 6 768 = true :=
  checkTree_merge test 5 768 verify_5_768 verify_5_800
private theorem verify_6_832 : checkTree test 6 832 = true :=
  checkTree_merge test 5 832 verify_5_832 verify_5_864
private theorem verify_6_896 : checkTree test 6 896 = true :=
  checkTree_merge test 5 896 verify_5_896 verify_5_928
private theorem verify_6_960 : checkTree test 6 960 = true :=
  checkTree_merge test 5 960 verify_5_960 verify_5_992
private theorem verify_7_0 : checkTree test 7 0 = true :=
  checkTree_merge test 6 0 verify_6_0 verify_6_64
private theorem verify_7_128 : checkTree test 7 128 = true :=
  checkTree_merge test 6 128 verify_6_128 verify_6_192
private theorem verify_7_256 : checkTree test 7 256 = true :=
  checkTree_merge test 6 256 verify_6_256 verify_6_320
private theorem verify_7_384 : checkTree test 7 384 = true :=
  checkTree_merge test 6 384 verify_6_384 verify_6_448
private theorem verify_7_512 : checkTree test 7 512 = true :=
  checkTree_merge test 6 512 verify_6_512 verify_6_576
private theorem verify_7_640 : checkTree test 7 640 = true :=
  checkTree_merge test 6 640 verify_6_640 verify_6_704
private theorem verify_7_768 : checkTree test 7 768 = true :=
  checkTree_merge test 6 768 verify_6_768 verify_6_832
private theorem verify_7_896 : checkTree test 7 896 = true :=
  checkTree_merge test 6 896 verify_6_896 verify_6_960
private theorem verify_8_0 : checkTree test 8 0 = true :=
  checkTree_merge test 7 0 verify_7_0 verify_7_128
private theorem verify_8_256 : checkTree test 8 256 = true :=
  checkTree_merge test 7 256 verify_7_256 verify_7_384
private theorem verify_8_512 : checkTree test 8 512 = true :=
  checkTree_merge test 7 512 verify_7_512 verify_7_640
private theorem verify_8_768 : checkTree test 8 768 = true :=
  checkTree_merge test 7 768 verify_7_768 verify_7_896
private theorem verify_9_0 : checkTree test 9 0 = true :=
  checkTree_merge test 8 0 verify_8_0 verify_8_256
private theorem verify_9_512 : checkTree test 9 512 = true :=
  checkTree_merge test 8 512 verify_8_512 verify_8_768
private theorem verify_10_0 : checkTree test 10 0 = true :=
  checkTree_merge test 9 0 verify_9_0 verify_9_512

private theorem interval (m : ℕ) (hl : 1000 < m) (hu : m ≤ 2000) :
    (∃ i j : ℕ, rats^[i] m = rats^[j] 1) ∨
    (∃ i p : ℕ, 0 < p ∧ rats^[i+p] m = rats^[i] m) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show 1001 ≤ m by omega)
  have h := checkTree_sound test 10 0 verify_10_0 i (Nat.zero_le _) (by omega)
  simp only [test, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with he | hv
  · omega
  · exact ok_sound _ _ hv

end RatsWindow

theorem OMA.solution : OMA.R_oeis_a004000_R2_H2_R1.H1 := by
  exact RatsWindow.interval

