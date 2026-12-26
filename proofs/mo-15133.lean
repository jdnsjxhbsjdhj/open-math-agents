import OMAStatements.S_mo_15133

open OMA.S_mo_15133

namespace OMA.P_mo_15133

variable {k : Type} [Field k]

theorem res_shift (f : LaurentSeries k) (n : ℤ) :
    res k (HahnSeries.single (-1 - n) (1 : k) * f) = HahnSeries.coeff f n := by
  unfold res
  have h := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := f) (a := n) (b := -1 - n)
  rw [show n + (-1 - n) = (-1 : ℤ) by ring] at h
  rw [h, one_mul]

theorem regular_single (m : ℤ) (hm : 0 ≤ m) : Regular k (HahnSeries.single m (1 : k)) := by
  intro n hn
  exact HahnSeries.coeff_single_of_ne (by omega)

theorem regular_zero : Regular k (0 : LaurentSeries k) := by
  intro n _
  simp

theorem regular_one : Regular k (1 : LaurentSeries k) := by
  have h := regular_single (k := k) 0 le_rfl
  exact h

theorem res_regular {f : LaurentSeries k} (h : Regular k f) : res k f = 0 := h (-1) (by norm_num)

end OMA.P_mo_15133

open OMA.P_mo_15133

theorem OMA.solution : type_of% @OMA.S_mo_15133.main := by
  intro k _ A _ _ O hO
  have key : ∀ η : A →ₗ[LaurentSeries k] LaurentSeries k,
      (∀ f ∈ O, res k (η f) = 0) ↔ (∀ f ∈ O, Regular k (η f)) := by
    intro η
    constructor
    · intro h f hf n hn
      have h1 := h _ (hO _ (regular_single (k := k) (-1 - n) (by omega)) f hf)
      rw [map_smul, smul_eq_mul, res_shift] at h1
      exact h1
    · intro h f hf
      exact res_regular (h f hf)
  have perfect : ∀ f : A, f ≠ 0 →
      ∃ η : A →ₗ[LaurentSeries k] LaurentSeries k, res k (η f) ≠ 0 := by
    intro f hf
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (LaurentSeries k) A, φ f ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf ((Module.forall_dual_apply_eq_zero_iff (LaurentSeries k) f).1 hc)
    refine ⟨HahnSeries.single (-1 - (φ f).order) (1 : k) • φ, ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, res_shift]
    exact HahnSeries.coeff_order_eq_zero.not.2 hφ
  refine ⟨key, perfect, ?_⟩
  intro ι _ b hb f
  constructor
  · intro h
    rw [hb]
    intro i
    have hreg : ∀ g ∈ O, Regular k (b.coord i g) := by
      intro g hg
      rw [Module.Basis.coord_apply]
      exact (hb g).1 hg i
    intro n hn
    have hmem : ∀ g ∈ O,
        Regular k ((HahnSeries.single (0 : ℤ) (1 : k) • b.coord i) g) := by
      intro g hg
      have e : (HahnSeries.single (0 : ℤ) (1 : k) : LaurentSeries k) = 1 := rfl
      rw [e, one_smul]
      exact hreg g hg
    have h0 : ∀ g ∈ O, res k ((HahnSeries.single (-1 - n) (1 : k) • b.coord i) g) = 0 := by
      intro g hg
      rw [LinearMap.smul_apply, smul_eq_mul, res_shift]
      exact hreg g hg n hn
    have h1 := h _ h0
    rw [LinearMap.smul_apply, smul_eq_mul, res_shift, Module.Basis.coord_apply] at h1
    exact h1
  · intro hf η hη
    exact hη f hf
