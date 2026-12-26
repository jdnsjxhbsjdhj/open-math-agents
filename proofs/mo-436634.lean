import OMAStatements.S_mo_436634
import Mathlib

open OMA.S_mo_436634

theorem OMA.solution : type_of% @OMA.S_mo_436634.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Picard-Heins condition equivalence and g >= 2
    intro g k n hn
    have hcast : (∑ i : Fin k, ((n i : ℤ) - 1)) = ((∑ i : Fin k, (n i - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : 1 ≤ n i := by have := hn i; omega
      rw [Nat.cast_sub hi, Nat.cast_one]
    have hnn : 0 ≤ ∑ i : Fin k, (n i - 1) := Nat.zero_le _
    rw [hcast]
    omega
  · -- (2) Positive Gauss-Bonnet hyperbolic area
    intro g k n hlt
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  · -- (3) Strict Toledo / Higgs-bundle degree gap below g - 1
    intro g k n hn
    dsimp only
    constructor
    · constructor <;> intro h <;> linarith
    · intro hk hd
      refine ⟨hd, ?_⟩
      have hpos : 0 < ∑ i : Fin k, ((n i : ℝ) - 1) := by
        refine Finset.sum_pos (fun i _ => ?_) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        have : (2 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hn i
        linarith
      linarith
  · -- (4) Bounds on k and n_i
    intro g k n hn hlt
    have hcast : (∑ i : Fin k, ((n i : ℤ) - 1)) = ((∑ i : Fin k, (n i - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : 1 ≤ n i := by have := hn i; omega
      rw [Nat.cast_sub hi, Nat.cast_one]
    rw [hcast] at hlt
    constructor
    · intro hk
      have hge_k : k ≤ ∑ i : Fin k, (n i - 1) := by
        calc k = ∑ _ : Fin k, 1 := by simp
          _ ≤ ∑ i : Fin k, (n i - 1) := Finset.sum_le_sum fun i _ => by have := hn i; omega
      omega
    · intro i
      have hle : n i - 1 ≤ ∑ j : Fin k, (n j - 1) :=
        Finset.single_le_sum (f := fun j => n j - 1) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
  · -- (5) SL_2(R) upper half-plane invariance
    intro a b c d z hdet him
    have hden_ne : (c : ℂ) * z + (d : ℂ) ≠ 0 := by
      intro h0
      have him0 : ((c : ℂ) * z + (d : ℂ)).im = 0 := by rw [h0]; simp
      simp [Complex.add_im, Complex.mul_im] at him0
      have hc0 : c = 0 := him0.resolve_right him.ne'
      subst hc0
      simp at h0
      have hd0 : d = 0 := by exact_mod_cast h0
      subst hd0
      norm_num at hdet
    have hns_pos : 0 < Complex.normSq ((c : ℂ) * z + (d : ℂ)) :=
      Complex.normSq_pos.mpr hden_ne
    have hformula : (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im =
        z.im / Complex.normSq ((c : ℂ) * z + (d : ℂ)) := by
      rw [Complex.div_im]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add]
      have hnum : (a * z.im) * (c * z.re + d) - (a * z.re + b) * (c * z.im) = z.im := by
        linear_combination z.im * hdet
      rw [show (a * z.im * (c * z.re + d) / Complex.normSq ((c : ℂ) * z + (d : ℂ)) -
        (a * z.re + b) * (c * z.im) / Complex.normSq ((c : ℂ) * z + (d : ℂ))) =
        ((a * z.im) * (c * z.re + d) - (a * z.re + b) * (c * z.im)) /
        Complex.normSq ((c : ℂ) * z + (d : ℂ)) by ring, hnum]
    exact ⟨hformula, by rw [hformula]; exact div_pos him hns_pos⟩
