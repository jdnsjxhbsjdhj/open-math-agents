import FormalConjectures.OEIS.«160324»

/-!
# A short interval criterion for Sun's representation counts
Reduction OeisA160324.conjecture3.R2
Credit: @Ethant35

Let F(i) count indices up to 16 k² where the representation count is k+i.
It suffices to control the mass strictly to the right of k and the squared
first differences of F on a window of width w = floor(sqrt k). Neither
estimate asks for an exact hit. Partial summation gives a triangular weight.
Cauchy-Schwarz bounds the discrepancy between the window mass and w F(0)
by sqrt(45) k w. In particular F(0) > k if both estimates hold.

Both estimates are conjectural. A finite test by convolution of the three
polygonal indicator sequences for 2 ≤ k ≤ 1100 gave mass / (kw) ≥ 8 and
energy / (kw) < 53. The proof below does not rely on that computation.
-/

namespace OMA.R_OeisA160324_conjecture3_R2

open Finset OeisA160324

/-- A lower bound on the number of indices in a band excluding the target. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    8 * k * k.sqrt ≤ ((range (16 * k ^ 2 + 1)).filter fun n =>
      k < a n ∧ a n ≤ k + k.sqrt).card

/-- A mean square bound on differences of consecutive frequencies. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    let F : ℕ → ℤ := fun i => ((range (16 * k ^ 2 + 1)).filter fun n => a n = k + i).card
    (∑ i ∈ range k.sqrt, (F (i+1) - F i)^2) ≤ 72 * (k : ℤ) * k.sqrt

lemma band_count (s : Finset ℕ) (k w : ℕ) :
    (∑ i ∈ range w, (((s.filter fun n => a n = k + (i+1)).card) : ℤ)) =
      ((s.filter fun n => k < a n ∧ a n ≤ k+w).card : ℤ) := by
  simp only [natCast_card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : k < a n ∧ a n ≤ k+w
  · rw [if_pos hn, sum_eq_single_of_mem (a n-k-1) (mem_range.mpr (by omega))]
    · rw [if_pos (by omega)]
    · intro j _ hj
      rw [if_neg (by omega)]
  · rw [if_neg hn]
    exact sum_eq_zero fun i hi => if_neg (by have := mem_range.mp hi; omega)

lemma triangular_sum (F : ℕ → ℤ) (w : ℕ) :
    (∑ i ∈ range w, ((w : ℤ) - i) * (F (i+1) - F i)) =
      (∑ i ∈ range w, F (i+1)) - w * F 0 := by
  let g (i : ℕ) := ((w : ℤ) - i) * F i
  calc
    _ = ∑ i ∈ range w, ((g (i+1) - g i) + F (i+1)) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [g, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by rw [sum_add_distrib, sum_range_sub]; simp [g]; ring

lemma triangular_norm (k w : ℕ) (hk : 2 ≤ k) (hw : 0 < w) (hs : w * w ≤ k) :
    8 * (∑ i ∈ range w, ((w : ℤ) - i)^2) ≤ 5 * (k : ℤ) * w := by
  let p (x : ℤ) := x * (x+1) * (2*x+1)
  let g (i : ℕ) := p ((w : ℤ) - i)
  have heq : 6 * (∑ i ∈ range w, ((w : ℤ) - i)^2) = p w := by
    rw [mul_sum]
    calc
      _ = ∑ i ∈ range w, (g i - g (i+1)) := by
        refine sum_congr rfl fun i _ => ?_
        simp only [g, p, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by rw [sum_range_sub']; simp [g, p]
  have hsq : (w : ℤ) * w ≤ k := by exact_mod_cast hs
  have haux : 4 * ((w : ℤ) + 1) * (2*w+1) ≤ 15 * k := by
    by_cases h : w = 1
    · subst w
      push_cast
      omega
    have htwo : (2 : ℤ) ≤ w := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr htwo) (show (0 : ℤ) ≤ 7*w+2 by omega)]
  dsimp [p] at heq
  linarith [mul_le_mul_of_nonneg_right haux (Int.natCast_nonneg w)]

/-- A deterministic bound for any frequency function. -/
lemma many_hits (F : ℕ → ℤ) (k : ℕ) (hk : 2 ≤ k)
    (mass : 8 * (k : ℤ) * k.sqrt ≤ ∑ i ∈ range k.sqrt, F (i+1))
    (energy : (∑ i ∈ range k.sqrt, (F (i+1) - F i)^2) ≤ 72 * (k : ℤ) * k.sqrt) :
    (k : ℤ) < F 0 := by
  let w := k.sqrt
  have hw : 0 < w := Nat.sqrt_pos.mpr (by omega)
  have hn := triangular_norm k w hk hw (Nat.sqrt_le k)
  have cs := sum_mul_sq_le_sq_mul_sq (range w) (fun i => (w : ℤ) - i)
    (fun i => F (i+1) - F i)
  rw [triangular_sum] at cs
  have hc : ((∑ i ∈ range w, F (i+1)) - w * F 0)^2 ≤ 45 * ((k : ℤ) * w)^2 := by
    refine cs.trans ?_
    have hnn : 0 ≤ ∑ i ∈ range w, ((w : ℤ) - i)^2 :=
      sum_nonneg fun i _ => sq_nonneg _
    calc
      _ ≤ (∑ i ∈ range w, ((w : ℤ) - i)^2) * (72 * (k : ℤ) * w) :=
        mul_le_mul_of_nonneg_left energy hnn
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ (k : ℤ) * w by positivity)]
  by_contra! h
  have hp : 0 < (k : ℤ) * w := by positivity
  have hd : 7 * ((k : ℤ) * w) ≤ (∑ i ∈ range w, F (i+1)) - w * F 0 := by
    change 8 * (k : ℤ) * w ≤ ∑ i ∈ range w, F (i+1) at mass
    linarith [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg w)]
  linarith [pow_le_pow_left₀ (by positivity) hd 2, sq_pos_of_pos hp]

theorem main : H1 → H2 → type_of% @OeisA160324.conjecture3 := by
  intro h₁ h₂ k hk
  by_cases h : k = 1
  · subst k
    exact ⟨0, by decide⟩
  have hk₂ : 2 ≤ k := by omega
  let s := range (16 * k ^ 2 + 1)
  let F : ℕ → ℤ := fun i => ((s.filter fun n => a n = k + i).card : ℤ)
  have hm : 8 * (k : ℤ) * k.sqrt ≤ ∑ i ∈ range k.sqrt, F (i+1) := by
    dsimp only [F]
    rw [band_count]
    exact_mod_cast h₁ k hk₂
  have hf := many_hits F k hk₂ hm (h₂ k hk₂)
  have hp : 0 < (s.filter fun n => a n = k).card := by
    simp only [F, Nat.add_zero] at hf
    omega
  obtain ⟨n, hn⟩ := card_pos.mp hp
  exact ⟨n, (mem_filter.mp hn).2⟩

end OMA.R_OeisA160324_conjecture3_R2
