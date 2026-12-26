import OMAStatements.S_mo_409522
import Mathlib

open OMA.S_mo_409522 in
theorem OMA.solution : type_of% @OMA.S_mo_409522.main := by
  intro K V _ _ _ _ h2 B hB
  obtain ⟨p, hp⟩ := (LinearMap.ker B).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (LinearMap.ker B).injective_subtype)
  have hp' : ∀ n : LinearMap.ker B, p (n : V) = n := fun n => LinearMap.congr_fun hp n
  constructor
  · intro Q
    refine ⟨⟨Q.1.compl₁₂ p p, fun x y => Q.2 (p x) (p y)⟩, ?_⟩
    apply Subtype.ext
    ext x y
    change Q.1 (p (x : V)) (p (y : V)) = Q.1 x y
    rw [hp', hp']
  · intro P
    have hPs : ∀ x y, P.1 x y = P.1 y x := P.2
    constructor
    · intro hP
      have h0 : ∀ x y : LinearMap.ker B, P.1 (x : V) (y : V) = 0 := fun x y =>
        LinearMap.congr_fun (LinearMap.congr_fun (congrArg Subtype.val (LinearMap.mem_ker.1 hP)) x) y
      let q : V →ₗ[K] V := (LinearMap.ker B).subtype ∘ₗ p
      let r : V →ₗ[K] V := LinearMap.id - q
      let C : V →ₗ[K] V →ₗ[K] K := P.1.compl₁₂ q r + (2⁻¹ : K) • P.1.compl₁₂ r r
      have hC : ∀ x y, C x y = P.1 (q x) (r y) + 2⁻¹ * P.1 (r x) (r y) := fun x y => rfl
      have hr : ∀ x, r x = x - q x := fun x => rfl
      have hmem : ∀ x, C x ∈ LinearMap.range B := by
        intro x
        have h1 : C x ∈ (LinearMap.ker B).dualAnnihilator := by
          rw [Submodule.mem_dualAnnihilator]
          intro n hn
          have : r n = 0 := by
            rw [hr, sub_eq_zero]
            exact (congrArg Subtype.val (hp' ⟨n, hn⟩)).symm
          rw [hC, this]
          simp
        rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h1
        obtain ⟨f, hf⟩ := h1
        obtain ⟨v, rfl⟩ := (Module.evalEquiv K V).surjective f
        refine ⟨v, ?_⟩
        rw [← hf]
        ext y
        exact hB v y
      obtain ⟨X, hX'⟩ := Module.projective_lifting_property B.rangeRestrict
        (C.codRestrict _ hmem) B.surjective_rangeRestrict
      have hX : ∀ x, B (X x) = C x := fun x =>
        congrArg Subtype.val (LinearMap.congr_fun hX' x)
      refine ⟨X, fun x y => ?_⟩
      rw [hB x, hX, hX, hC, hC, hPs (r y) (r x), hPs (q y) (r x)]
      have h3 : P.1 (q x) (q y) = 0 := h0 _ _
      simp only [hr, map_sub, LinearMap.sub_apply, h3]
      field_simp
      ring
    · rintro ⟨X, hX⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      ext x y
      change P.1 (x : V) (y : V) = 0
      have hx : B (x : V) = 0 := x.2
      have hy : B (y : V) = 0 := y.2
      rw [hX, hB _ (y : V), hx, hy]
      simp
