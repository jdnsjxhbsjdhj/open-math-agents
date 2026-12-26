import OMAReductions.R_Erdos325_erdos_325_variants_wooley_R1

namespace OMA.R_Erdos325_erdos_325_variants_wooley_R1_H2_R1
open scoped BigOperators
open MeasureTheory Finset AddCircle Asymptotics Filter
private instance periodOnePositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem integral_character (k : ℤ) :
    (∫ t : AddCircle 1, fourier k t ∂haarAddCircle) = if k = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) k) 0
  simpa [fourierCoeff, Pi.single_apply, eq_comm] using h

private theorem mixed_moment_generic {A : Type} [DecidableEq A]
    (s : Finset A) (f : A → ℤ) :
    (∫ t : AddCircle 1, ‖∑ a ∈ s, fourier (f a) t‖ ^ 2 ∂haarAddCircle) =
      ((s ×ˢ s).filter (fun p => f p.1 = f p.2)).card := by
  have pointwise (t : AddCircle 1) :
      ((‖∑ a ∈ s, fourier (f a) t‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ s, ∑ b ∈ s, fourier (f a - f b) t := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [sub_eq_add_neg, fourier_add, fourier_neg]
  have hc (a : A) : Continuous (fun t : AddCircle 1 =>
      ∑ b ∈ s, fourier (f a - f b) t) :=
    continuous_finsetSum _ fun b _ => (fourier (f a - f b)).continuous
  have hi :
      (∫ t : AddCircle 1, (∑ a ∈ s, ∑ b ∈ s, fourier (f a - f b) t) ∂haarAddCircle) =
        (∑ a ∈ s, ∑ b ∈ s, if f a = f b then (1 : ℂ) else 0) := by
    rw [integral_finsetSum _ fun a _ => (hc a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
    apply Finset.sum_congr rfl
    intro a ha
    rw [integral_finsetSum _ fun b _ =>
      (fourier (f a - f b)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    simp_rw [integral_character, sub_eq_zero]
  have hcard :
      (∑ a ∈ s, ∑ b ∈ s, if f a = f b then (1 : ℂ) else 0) =
        (((s ×ˢ s).filter (fun p => f p.1 = f p.2)).card : ℂ) := by
    rw [← Finset.sum_product s s (fun p : A × A => if f p.1 = f p.2 then (1 : ℂ) else 0)]
    simp
  have ht := hi.trans hcard
  simp_rw [← pointwise] at ht
  rw [integral_complex_ofReal (f := fun t : AddCircle 1 => ‖∑ a ∈ s, fourier (f a) t‖ ^ 2)] at ht
  simpa using congrArg Complex.re ht

private theorem mixed_cubic_moment (s t : Finset ℕ) :
    (∫ z : AddCircle 1, ‖∑ a ∈ s, fourier ((a : ℤ)^3) z‖^2 *
        ‖∑ b ∈ t, fourier ((b : ℤ)^3) z‖^4 ∂haarAddCircle) =
      ((((s ×ˢ (t ×ˢ t)) ×ˢ (s ×ˢ (t ×ˢ t))).filter
        (fun p => p.1.1^3 + p.1.2.1^3 + p.1.2.2^3 =
                  p.2.1^3 + p.2.2.1^3 + p.2.2.2^3)).card : ℝ) := by
  let f (p : ℕ × ℕ × ℕ) : ℤ := (p.1 : ℤ)^3 + (p.2.1 : ℤ)^3 + (p.2.2 : ℤ)^3
  have hf (p q : ℕ × ℕ × ℕ) : f p = f q ↔
      p.1^3 + p.2.1^3 + p.2.2^3 = q.1^3 + q.2.1^3 + q.2.2^3 := by
    dsimp only [f]
    exact_mod_cast Iff.rfl
  have h := mixed_moment_generic (s ×ˢ (t ×ˢ t)) f
  simp_rw [hf] at h
  rw [← h]
  congr 1
  funext z
  have hsum :
      (∑ p ∈ s ×ˢ (t ×ˢ t), fourier (f p) z) =
        (∑ a ∈ s, fourier ((a : ℤ)^3) z) *
          (∑ b ∈ t, fourier ((b : ℤ)^3) z) *
          (∑ c ∈ t, fourier ((c : ℤ)^3) z) := by
    simp only [f, Finset.sum_product, fourier_add, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum, norm_mul, norm_mul]
  ring
private theorem mixed_moment_eq_interval (s t : Finset ℕ) :
    (∫ z : AddCircle 1, ‖∑ a ∈ s, fourier ((a : ℤ)^3) z‖^2 *
      ‖∑ b ∈ t, fourier ((b : ℤ)^3) z‖^4 ∂haarAddCircle) =
      (∫ z in (0 : ℝ)..1, ‖∑ a ∈ s, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)^3 * z)‖^2 *
        ‖∑ b ∈ t, Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)^3 * z)‖^4) := by
  rw [AddCircle.integral_haarAddCircle]
  simp only [inv_one, one_smul]
  have h := (AddCircle.intervalIntegral_preimage 1 0 (fun z : AddCircle 1 =>
    ‖∑ a ∈ s, fourier ((a : ℤ)^3) z‖^2 * ‖∑ b ∈ t, fourier ((b : ℤ)^3) z‖^4)).symm
  simp only [zero_add, fourier_coe_apply, Complex.ofReal_one, div_one] at h
  push_cast at h
  exact h


private abbrev Pair := ℕ × ℕ
private abbrev Quad := Pair × Pair
private abbrev Collision := (ℕ × Pair) × (ℕ × Pair)

private def cubes (u : Pair) : ℕ := u.1^3 + u.2^3

private def box (t : Finset ℕ) : Finset Quad := (t ×ˢ t) ×ˢ (t ×ˢ t)

private noncomputable def cutoff (P : ℕ) := ⌊(P : ℝ) ^ (0.2 : ℝ)⌋₊

/-- Uniform shifted fourth moment. Fixing the second pair leaves a sum
of two cubes, whose multiplicity is bounded by a divisor estimate. -/
def H1 : Prop := ∃ A : ℝ, 0 < A ∧ ∀ᶠ P : ℕ in atTop, ∀ d : ℕ,
  (((box (Icc 0 P)).filter (fun q => cubes q.1 = cubes q.2 + d)).card : ℝ)
    ≤ A * (P : ℝ) ^ (2.04871567 : ℝ)

/-- Long differences of the unrestricted cubes, written as quadratics
in the base variable x with positive step h. -/
def H2 : Prop := ∃ η B : ℝ, 0 < η ∧ 0 < B ∧ ∀ᶠ P : ℕ in atTop,
  let t := P.smoothNumbersUpTo (⌊(P : ℝ) ^ η⌋₊ + 1)
  ((((Icc 1 P ×ˢ Icc (cutoff P) P) ×ˢ box t).filter (fun r =>
    r.1.1 + r.1.2 ≤ P ∧ cubes r.2.1 = cubes r.2.2 +
      r.1.2 * (3*r.1.1^2 + 3*r.1.1*r.1.2 + r.1.2^2))).card : ℝ)
      ≤ B * (P : ℝ) ^ (3.24871567 : ℝ)

private def dataOf (p : Collision) : Pair × Quad :=
  ((p.1.1, p.2.1 - p.1.1), p.1.2, p.2.2)

private theorem recover (p q : Collision) (hp : p.1.1 ≤ p.2.1)
    (hq : q.1.1 ≤ q.2.1) (e : dataOf p = dataOf q) : p = q := by
  simp only [dataOf, Prod.mk.injEq] at e
  exact Prod.ext (Prod.ext e.1.1 e.2.1) (Prod.ext (by omega) e.2.2)

private theorem shift (p : Collision) (hp : p.1.1 ≤ p.2.1)
    (e : p.1.1^3 + cubes p.1.2 = p.2.1^3 + cubes p.2.2) :
    cubes p.1.2 = cubes p.2.2 + (p.2.1 - p.1.1) *
      (3*p.1.1^2 + 3*p.1.1*(p.2.1 - p.1.1) + (p.2.1 - p.1.1)^2) := by
  have h := congrArg (fun n : ℕ => n^3) (Nat.add_sub_of_le hp)
  apply Nat.add_left_cancel (n := p.1.1^3)
  rw [e]
  conv_lhs => lhs; rw [← h]
  ring

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_variants_wooley_R1.H2 := by
  rintro ⟨A, ha, small⟩ ⟨η, B, he, hb, large⟩
  refine ⟨η, 2*(A+B), he, by positivity, ?_⟩
  filter_upwards [small, large] with P hs hl
  let s := Icc 1 P
  let t := P.smoothNumbersUpTo (⌊(P : ℝ) ^ η⌋₊ + 1)
  let S := s ×ˢ (t ×ˢ t)
  let D := (S ×ˢ S).filter fun p =>
    p.1.1^3 + cubes p.1.2 = p.2.1^3 + cubes p.2.2
  let U := D.filter fun p => p.1.1 ≤ p.2.1
  let V := U.filter fun p => p.2.1 - p.1.1 < cutoff P
  let W := U.filter fun p => ¬ p.2.1 - p.1.1 < cutoff P
  have symm : D.card ≤ U.card + U.card := by
    rw [← card_filter_add_card_filter_not (fun p : Collision => p.1.1 ≤ p.2.1)]
    apply Nat.add_le_add_left
    apply card_le_card_of_injOn Prod.swap
    · intro p hp
      simp only [U, D, mem_coe, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, le_of_not_ge hp.2⟩
    · exact Prod.swap_injective.injOn
  have far : (W.card : ℝ) ≤ B * (P : ℝ) ^ (3.24871567 : ℝ) := by
    refine le_trans ?_ hl
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn dataOf
    · intro p hp
      simp only [W, U, D, S, s, mem_coe, mem_filter, mem_product, mem_Icc] at hp
      obtain ⟨⟨⟨⟨⟨hx, hu⟩, hy, hv⟩, e⟩, h⟩, hg⟩ := hp
      simp only [mem_coe, mem_filter, mem_product, box, dataOf, mem_Icc]
      exact ⟨⟨⟨hx, le_of_not_gt hg, by omega⟩, hu, hv⟩, by omega, shift p h e⟩
    · intro p hp q hq eq
      exact recover p q (mem_filter.mp (mem_filter.mp hp).1).2
        (mem_filter.mp (mem_filter.mp hq).1).2 eq
  have near : (V.card : ℝ) ≤ A * (P : ℝ) ^ (3.24871567 : ℝ) := by
    let g (p : Collision) := (dataOf p).1
    have hg : ∀ p ∈ V, g p ∈ s ×ˢ range (cutoff P) := by
      intro p hp
      simp only [V, U, D, S, mem_filter, mem_product] at hp
      exact mem_product.mpr ⟨hp.1.1.1.1.1, mem_range.mpr hp.2⟩
    rw [card_eq_sum_card_fiberwise hg, Nat.cast_sum]
    calc
      _ ≤ ∑ _i ∈ s ×ˢ range (cutoff P), A * (P : ℝ) ^ (2.04871567 : ℝ) := by
        apply sum_le_sum
        rintro ⟨x,h⟩ _
        refine le_trans ?_ (hs (h * (3*x^2 + 3*x*h + h^2)))
        apply Nat.cast_le.mpr
        apply card_le_card_of_injOn (fun p => (dataOf p).2)
        · intro p hp
          simp only [mem_coe, V, U, D, S, mem_filter, mem_product] at hp
          obtain ⟨⟨⟨⟨⟨⟨_, hu⟩, _, hv⟩, e⟩, ho⟩, _⟩, eq⟩ := hp
          have sub : t ⊆ Icc 0 P := fun n hn =>
            mem_Icc.mpr ⟨Nat.zero_le _, (Nat.mem_smoothNumbersUpTo.mp hn).1⟩
          simp only [g, dataOf, Prod.mk.injEq] at eq
          simp only [mem_coe, mem_filter, box, mem_product, dataOf, ← eq.1, ← eq.2]
          exact ⟨⟨⟨sub hu.1, sub hu.2⟩, sub hv.1, sub hv.2⟩, shift p ho e⟩
        · intro p hp q hq eq
          obtain ⟨hp, ep⟩ := mem_filter.mp hp
          obtain ⟨hq, eq'⟩ := mem_filter.mp hq
          exact recover p q (mem_filter.mp (mem_filter.mp hp).1).2
            (mem_filter.mp (mem_filter.mp hq).1).2 (Prod.ext (ep.trans eq'.symm) eq)
      _ = (P : ℝ) * (cutoff P : ℝ) * (A * (P : ℝ) ^ (2.04871567 : ℝ)) := by
        simp [s, Nat.card_Icc]
      _ ≤ (P : ℝ) * (P : ℝ) ^ (0.2 : ℝ) * (A * (P : ℝ) ^ (2.04871567 : ℝ)) := by
        gcongr
        exact Nat.floor_le (by positivity)
      _ = _ := by
        rw [show (3.24871567 : ℝ) = (1 + 0.2) + 2.04871567 by norm_num,
          Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num),
          Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num), Real.rpow_one]
        ring
  have split : V.card + W.card = U.card := card_filter_add_card_filter_not (fun p : Collision => p.2.1 - p.1.1 < cutoff P)
  have bound : D.card ≤ (V.card + W.card) + (V.card + W.card) := by rwa [split]
  dsimp only
  rw [← mixed_moment_eq_interval, mixed_cubic_moment]
  simp only [add_assoc]
  change (D.card : ℝ) ≤ _
  have hh := Nat.cast_le (α := ℝ) |>.mpr bound
  push_cast at hh
  linarith
end OMA.R_Erdos325_erdos_325_variants_wooley_R1_H2_R1
