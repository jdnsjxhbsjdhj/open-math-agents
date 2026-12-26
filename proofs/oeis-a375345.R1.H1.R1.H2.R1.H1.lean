import OMAReductions.R_oeis_a375345_R1_H1_R1_H2_R1

/-
Proof of oeis-a375345.R1.H1.R1.H2.R1.H1:
Since b n m is nondecreasing in m, for 2 <= n <= 300 and m <= n - 1 we have
b n m <= b n (n - 1) < 3 * n, checked for all n in [2, 300] via decide +kernel.
-/

namespace OMA.OeisA375345_Bound300_Proof

open OMA.S_oeis_a375345

private lemma b_mono (n : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : b n m₁ ≤ b n m₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    calc b n m₁ ≤ b n _ := ih
      _ ≤ b n _ + Nat.gcd (b n _) (n - (_ + 1)) := Nat.le_add_right _ _

private lemma b_end_lt : ∀ n ∈ Finset.Icc 2 300, b n (n - 1) < 3 * n := by
  decide +kernel

end OMA.OeisA375345_Bound300_Proof

theorem OMA.solution : OMA.R_oeis_a375345_R1_H1_R1_H2_R1.H1 := by
  intro n m hn h2 hm
  have h1 := OMA.OeisA375345_Bound300_Proof.b_mono n hm
  have h2' := OMA.OeisA375345_Bound300_Proof.b_end_lt n (Finset.mem_Icc.mpr ⟨h2, hn⟩)
  omega
