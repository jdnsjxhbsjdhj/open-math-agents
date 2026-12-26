import OMAStatements.S_mo_46830
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Choose

open OMA.S_mo_46830

private theorem splitting {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] (f : E →ₗ[ℝ] F) :
    ∃ s : F →ₗ[ℝ] E, (∀ x, f (s (f x)) = f x) ∧ (∀ y, s (f (s y)) = s y) := by
  obtain ⟨l, hl⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have lc (x : E) : l (f x) = f.rangeRestrict x := LinearMap.congr_fun hl (f.rangeRestrict x)
  have rc (y : f.range) : f.rangeRestrict (r y) = y := LinearMap.congr_fun hr y
  refine ⟨r.comp l, ?_, ?_⟩
  · intro x
    rw [LinearMap.comp_apply, lc]
    exact congrArg Subtype.val (rc (f.rangeRestrict x))
  · intro y
    simp only [LinearMap.comp_apply, lc, rc]

theorem OMA.solution : type_of% @OMA.S_mo_46830.main := by
  intro C _ _ d dd b
  choose s ds sd using fun i => splitting (d i)
  let δ := fun i => (s i).comp (LinearMap.id - (s (i+1)).comp (d (i+1)))
  have e (i : ℕ) (x : C (i+1)) : δ i x = s i (x - s (i+1) (d (i+1) x)) := rfl
  have ed (i : ℕ) (x : C i) : δ i (d i x) = s i (d i x) := by
    rw [e, dd, map_zero, sub_zero]
  have dsd (i : ℕ) (x : C i) : d i (δ i (d i x)) = d i x := by rw [ed, ds]
  have sds (i : ℕ) (x : C (i+1)) : δ i (d i (δ i x)) = δ i x := by rw [ed, e, sd]
  have ss (i : ℕ) (x : C (i+2)) : δ i (δ (i+1) x) = 0 := by
    rw [e, e (i+1), sd, sub_self, map_zero]
  let H := fun i => LinearMap.id - (d i).comp (δ i) - (δ (i+1)).comp (d (i+1))
  have he (i : ℕ) (x : C (i+1)) : H i x = x - d i (δ i x) - δ (i+1) (d (i+1) x) := rfl
  have hd (i : ℕ) (x : C i) : H i (d i x) = 0 := by
    rw [he, dsd, dd, map_zero, sub_self, sub_zero]
  have hs (i : ℕ) (x : C (i+2)) : H i (δ (i+1) x) = 0 := by
    rw [he, ss, map_zero, sub_zero, sds, sub_self]
  let g : ∀ i, MetricForm (C (i+1)) := fun i => {
    pair := fun x y => (b i).pair (δ i x) (δ i y) +
      (b (i+1)).pair (H i x) (H i y) +
      (b (i+1)).pair (δ (i+1) (d (i+1) x)) (δ (i+1) (d (i+1) y))
    sym := by
      intro x y
      rw [(b i).sym, (b (i+1)).sym (H i x), (b (i+1)).sym (δ (i+1) (d (i+1) x))]
    add := by
      intro x y z
      simp only [map_add, MetricForm.add]
      ac_rfl
    scale := by
      intro r x y
      simp only [map_smul, MetricForm.scale, mul_add]
    nn := fun x => add_nonneg (add_nonneg ((b i).nn _) ((b (i+1)).nn _)) ((b (i+1)).nn _)
    definite := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg
        (add_nonneg ((b i).nn _) ((b (i+1)).nn _)) ((b (i+1)).nn _)).mp hx
      obtain ⟨h₃,h₄⟩ := (add_eq_zero_iff_of_nonneg ((b i).nn _) ((b (i+1)).nn _)).mp h₁
      have h := (b (i+1)).definite _ h₄
      rwa [he, (b i).definite _ h₃, map_zero, (b (i+1)).definite _ h₂, sub_zero, sub_zero] at h }
  refine ⟨δ, g, ss, ?_, ?_⟩
  · intro i x y
    have zl (j : ℕ) (z : C j) : (b j).pair 0 z = 0 := by
      simpa using (b j).scale 0 z z
    have zr (j : ℕ) (z : C j) : (b j).pair z 0 = 0 := by rw [(b j).sym, zl]
    simp only [g, hd, hs, dd, ss, sds, map_zero, zl, zr, add_zero, zero_add]
  · intro i Δ
    have harmonic (x : C (i+1)) : Δ x = 0 ↔ d (i+1) x = 0 ∧ δ i x = 0 := by
      constructor
      · intro h
        constructor
        · simpa only [Δ, map_add, dd, dsd, zero_add, map_zero] using congrArg (d (i+1)) h
        · simpa only [Δ, map_add, ss, sds, add_zero, map_zero] using congrArg (δ i) h
      · rintro ⟨h,k⟩
        simp only [Δ, h, k, map_zero, add_zero]
    refine ⟨harmonic, ?_⟩
    intro x hx
    refine ⟨H i x, ⟨(harmonic _).mpr ⟨?_, ?_⟩, δ i x, ?_⟩, ?_⟩
    · rw [he, map_sub, map_sub, dd, dsd, sub_zero, sub_self]
    · rw [he, map_sub, map_sub, ss, sds, sub_self, sub_zero]
    · rw [he, hx, map_zero, sub_zero, sub_sub_cancel]
    · rintro y ⟨hy,z,hz⟩
      obtain ⟨hdy,hsy⟩ := (harmonic y).mp hy
      have hhy : H i y = y := by rw [he, hdy, hsy, map_zero, map_zero, sub_zero, sub_zero]
      have h := congrArg (H i) hz
      rw [map_sub, hd, hhy] at h
      exact (sub_eq_zero.mp h).symm
