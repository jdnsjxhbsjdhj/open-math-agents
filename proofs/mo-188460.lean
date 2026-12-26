import OMAStatements.S_mo_188460

open OMA.S_mo_188460

namespace OMA.P188460

section
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

theorem ne {a : R} (ha : a ≠ 0) : algebraMap R K a ≠ 0 := by
  intro h
  exact ha ((IsFractionRing.injective R K) (by rw [h, map_zero]))

theorem hull_reg {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : RegularPair a b (hull (K := K) a b) := by
  rintro s ⟨⟨n, r, h⟩, -⟩ t ⟨-, m, r', h'⟩ hst
  have ha' := ne (K := K) ha
  have hb' := ne (K := K) hb
  refine ⟨s / algebraMap R K a, ⟨⟨n + 1, r, ?_⟩, m + 1, r', ?_⟩, ?_⟩
  · have h1 : algebraMap R K a * (s / algebraMap R K a) = s := by field_simp
    rw [pow_succ, mul_assoc, h1, h]
  · have h1 : s / algebraMap R K a = t / algebraMap R K b := by
      rw [div_eq_div_iff ha' hb']
      linear_combination hst
    have h2 : algebraMap R K b * (t / algebraMap R K b) = t := by field_simp
    rw [h1, pow_succ, mul_assoc, h2, h']
  · field_simp

theorem step {a b : R} (ha : a ≠ 0) {A : Subalgebra R K} (hA : RegularPair a b A) {y : K}
    (h1 : algebraMap R K a * y ∈ A) (h2 : algebraMap R K b * y ∈ A) : y ∈ A := by
  obtain ⟨c, hc, h⟩ := hA _ h1 _ h2 (by ring)
  rwa [mul_left_cancel₀ (ne ha) h]

theorem climb_b {a b : R} (ha : a ≠ 0) {A : Subalgebra R K} (hA : RegularPair a b A) (m : ℕ) : ∀ y : K,
    algebraMap R K a * y ∈ A → algebraMap R K b ^ m * y ∈ A → y ∈ A := by
  induction m with
  | zero =>
    intro y _ h
    simpa using h
  | succ m ih =>
    intro y h1 h2
    refine ih y h1 (step ha hA ?_ ?_)
    · have h3 := A.mul_mem (A.algebraMap_mem (b ^ m)) h1
      rw [map_pow] at h3
      convert h3 using 1
      ring
    · convert h2 using 1
      ring

theorem climb_a {a b : R} (ha : a ≠ 0) {A : Subalgebra R K} (hA : RegularPair a b A) (m n : ℕ) : ∀ y : K,
    algebraMap R K a ^ n * y ∈ A → algebraMap R K b ^ m * y ∈ A → y ∈ A := by
  induction n with
  | zero =>
    intro y h _
    simpa using h
  | succ n ih =>
    intro y h1 h2
    refine ih y (climb_b ha hA m _ ?_ ?_) h2
    · convert h1 using 1
      ring
    · have h3 := A.mul_mem (A.algebraMap_mem (a ^ n)) h2
      rw [map_pow] at h3
      convert h3 using 1
      ring

theorem unique {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (A : Subalgebra R K) :
    (A ≤ hull a b ∧ RegularPair a b A) ↔ A = hull a b := by
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm h1 ?_
    rintro x ⟨⟨n, r, h⟩, m, r', h'⟩
    refine climb_a ha h2 m n x ?_ ?_
    · rw [h]
      exact A.algebraMap_mem r
    · rw [h']
      exact A.algebraMap_mem r'
  · rintro rfl
    exact ⟨le_refl _, hull_reg ha hb⟩

theorem same (a b : R) (x : K) :
    ((∃ (n : ℕ), ∃ y ∈ hull (K := K) a b, algebraMap R K a ^ n * x = y) ↔
      ∃ (n : ℕ) (r : R), algebraMap R K a ^ n * x = algebraMap R K r) ∧
    ((∃ (n : ℕ), ∃ y ∈ hull (K := K) a b, algebraMap R K b ^ n * x = y) ↔
      ∃ (n : ℕ) (r : R), algebraMap R K b ^ n * x = algebraMap R K r) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨n, y, ⟨⟨m, r, h⟩, -⟩, hy⟩
    exact ⟨m + n, r, by rw [pow_add, mul_assoc, hy, h]⟩
  · rintro ⟨n, r, h⟩
    exact ⟨n, _, (hull (K := K) a b).algebraMap_mem r, h⟩
  · rintro ⟨n, y, ⟨-, m, r, h⟩, hy⟩
    exact ⟨m + n, r, by rw [pow_add, mul_assoc, hy, h]⟩
  · rintro ⟨n, r, h⟩
    exact ⟨n, _, (hull (K := K) a b).algebraMap_mem r, h⟩
end

open Polynomial

/-- the ring of the example -/
def B : Subring ℚ[X][X] where
  carrier := {f | IsPinched f}
  mul_mem' := by
    intro f g hf hg
    have hf' : (f.coeff 0).coeff 1 = 0 := hf
    have hg' : (g.coeff 0).coeff 1 = 0 := hg
    show ((f * g).coeff 0).coeff 1 = 0
    rw [mul_coeff_zero, mul_coeff_one, hf', hg']
    ring
  one_mem' := by
    show ((1 : ℚ[X][X]).coeff 0).coeff 1 = 0
    rw [coeff_one_zero, coeff_one]
    norm_num
  add_mem' := by
    intro f g hf hg
    have hf' : (f.coeff 0).coeff 1 = 0 := hf
    have hg' : (g.coeff 0).coeff 1 = 0 := hg
    show ((f + g).coeff 0).coeff 1 = 0
    rw [coeff_add, coeff_add, hf', hg', add_zero]
  zero_mem' := by
    show ((0 : ℚ[X][X]).coeff 0).coeff 1 = 0
    rw [coeff_zero, coeff_zero]
  neg_mem' := by
    intro f hf
    have hf' : (f.coeff 0).coeff 1 = 0 := hf
    show ((-f).coeff 0).coeff 1 = 0
    rw [coeff_neg, coeff_neg, hf', neg_zero]

theorem mem_B (f : ℚ[X][X]) : f ∈ B ↔ (f.coeff 0).coeff 1 = 0 := Iff.rfl

theorem X_mul_mem (f : ℚ[X][X]) : X * f ∈ B := by
  rw [mem_B, mul_coeff_zero, coeff_X_zero, zero_mul, coeff_zero]

theorem sq_mul_mem (f : ℚ[X][X]) : C (X ^ 2) * f ∈ B := by
  rw [mem_B, coeff_C_mul, coeff_X_pow_mul']
  norm_num

theorem example_B : ∃ B : Subring ℚ[X][X], (∀ f, f ∈ B ↔ IsPinched f) ∧ (X : ℚ[X][X]) ∈ B ∧ (C (X ^ 2) : ℚ[X][X]) ∈ B ∧
      (∃ s ∈ B, ∃ t ∈ B, C (X ^ 2) * s = X * t ∧ ¬ ∃ c ∈ B, s = X * c) ∧
      (∀ s t : ℚ[X][X], C (X ^ 2) * s = X * t → ∃ c, s = X * c) ∧
      (∀ f : ℚ[X][X], ∃ p ∈ B, ∃ q ∈ B, f = p + C X * q) ∧
      (∀ f : ℚ[X][X], X * f ∈ B ∧ C (X ^ 2) * f ∈ B) := by
  refine ⟨B, fun f => Iff.rfl, ?_, ?_, ⟨X * C X, X_mul_mem _, C (X ^ 2) * C X, sq_mul_mem _, by ring, ?_⟩, ?_, ?_,
    fun f => ⟨X_mul_mem f, sq_mul_mem f⟩⟩
  · simpa using X_mul_mem 1
  · simpa using sq_mul_mem 1
  · rintro ⟨c, hc, h⟩
    rw [← mul_left_cancel₀ X_ne_zero h, mem_B, coeff_C_zero, coeff_X_one] at hc
    exact one_ne_zero hc
  · intro s t h
    have h1 := congrArg (fun f : ℚ[X][X] => f.coeff 0) h
    simp only [mul_coeff_zero, coeff_C_zero, coeff_X_zero, zero_mul] at h1
    have h2 : s.coeff 0 = 0 := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 X_ne_zero)
    exact X_dvd_iff.2 h2
  · intro f
    refine ⟨f - C X * C (C ((f.coeff 0).coeff 1)), ?_, C (C ((f.coeff 0).coeff 1)), ?_, by ring⟩
    · rw [mem_B, coeff_sub, mul_coeff_zero, coeff_C_zero, coeff_C_zero, coeff_sub, coeff_X_mul, coeff_C_zero, sub_self]
    · rw [mem_B, coeff_C_zero, coeff_C]
      norm_num

end OMA.P188460

theorem OMA.solution : type_of% @OMA.S_mo_188460.main :=
  ⟨fun _ _ _ _ _ _ _ _ _ ha hb A => OMA.P188460.unique ha hb A, fun _ _ _ _ _ _ _ a b _ _ x => OMA.P188460.same a b x,
    OMA.P188460.example_B⟩
