import OMAStatements.S_mo_506233
import Mathlib

lemma mo506233_forward {G T G1 : Type} [Group G] [CommGroup T] [Group G1] (z : G) (ε : T)
    (hz2 : z ^ 2 = 1) (π : G × T →* G1) (hker : π.ker = Subgroup.zpowers (z, ε))
    (φ : G1 ≃* G × T) (hφ : ∀ g, φ (π (g, 1)) = (g, 1)) :
    ∃ lam : T →* G, (∀ t, lam t ∈ Subgroup.center G) ∧ lam ε = z := by
  refine ⟨(MonoidHom.fst G T).comp (φ.toMonoidHom.comp (π.comp (MonoidHom.inr G T))), ?_, ?_⟩
  · intro t
    rw [Subgroup.mem_center_iff]
    intro g
    have h : ((g, 1) : G × T) * (1, t) = (1, t) * (g, 1) := by
      ext <;> simp
    have := congrArg (fun x => (φ (π x)).1) h
    simp only [map_mul, Prod.fst_mul, hφ] at this
    exact this
  · have h1 : π (z, ε) = 1 := by
      rw [← MonoidHom.mem_ker, hker]
      exact Subgroup.mem_zpowers _
    have h2 : ((1, ε) : G × T) = (z⁻¹, 1) * (z, ε) := by
      ext <;> simp
    have h3 : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by rw [← pow_two, hz2])
    show (φ (π (1, ε))).1 = z
    rw [h2, map_mul, h1, mul_one, hφ]
    exact h3

theorem OMA.solution : type_of% @OMA.S_mo_506233.main := by
  refine ⟨?_, ?_⟩
  · intro G T G1 _ _ _ z ε hz hz2 hε2 hε π hπ hker sq hsq hsqker
    constructor
    · rintro ⟨φ, hφ, -⟩
      exact mo506233_forward z ε hz2 π hker φ hφ
    · rintro ⟨lam, hc, hlam⟩
      let ψ : G × T →* G × T := MonoidHom.mk' (fun p => (p.1 * lam p.2, sq p.2)) (by
        intro a b
        refine Prod.ext ?_ (by simp)
        have h := Subgroup.mem_center_iff.mp (hc a.2) b.1
        show a.1 * b.1 * lam (a.2 * b.2) = a.1 * lam a.2 * (b.1 * lam b.2)
        rw [map_mul, mul_assoc a.1, mul_assoc a.1, ← mul_assoc b.1, h, mul_assoc])
      have hzz : z * z = 1 := by rw [← pow_two, hz2]
      have hzε : ψ (z, ε) = 1 := by
        refine Prod.ext ?_ ?_
        · show z * lam ε = 1
          rw [hlam, hzz]
        · exact (hsqker ε).mpr (Or.inr rfl)
      have hk : ψ.ker = π.ker := by
        apply le_antisymm
        · rintro ⟨g, t⟩ h
          rw [MonoidHom.mem_ker] at h
          have h1 : g * lam t = 1 := congrArg Prod.fst h
          have h2 : sq t = 1 := congrArg Prod.snd h
          rw [hker]
          rcases (hsqker t).mp h2 with rfl | rfl
          · rw [map_one, mul_one] at h1
            subst h1
            exact one_mem _
          · rw [hlam] at h1
            have : g = z := by
              have := eq_inv_of_mul_eq_one_left h1
              rw [this]
              exact inv_eq_of_mul_eq_one_right hzz
            subst this
            exact Subgroup.mem_zpowers _
        · rw [hker, Subgroup.zpowers_le]
          exact hzε
      have hψ : Function.Surjective ψ := by
        rintro ⟨h, s⟩
        obtain ⟨t, rfl⟩ := hsq s
        refine ⟨(h * (lam t)⁻¹, t), Prod.ext ?_ rfl⟩
        show h * (lam t)⁻¹ * lam t = h
        rw [inv_mul_cancel_right]
      let e1 := QuotientGroup.quotientKerEquivOfSurjective π hπ
      let e2 := QuotientGroup.quotientKerEquivOfSurjective ψ hψ
      let φ : G1 ≃* G × T :=
        e1.symm.trans ((QuotientGroup.quotientMulEquivOfEq hk.symm).trans e2)
      have hφ : ∀ x, φ (π x) = ψ x := by
        intro x
        have : e1.symm (π x) = QuotientGroup.mk x := by
          rw [MulEquiv.symm_apply_eq]
          rfl
        show e2 (QuotientGroup.quotientMulEquivOfEq hk.symm (e1.symm (π x))) = ψ x
        rw [this]
        rfl
      refine ⟨φ, fun g => ?_, fun g t => ?_⟩
      · rw [hφ]
        refine Prod.ext ?_ (map_one sq)
        show g * lam 1 = g
        rw [map_one, mul_one]
      · rw [hφ]
        rfl
  · intro k _ _ h2 G1 _ π hπ hker
    rintro ⟨φ, hφ⟩
    have hz2 : (-1 : Matrix.SpecialLinearGroup (Fin 2) k) ^ 2 = 1 := by
      rw [neg_one_sq]
    obtain ⟨lam, hc, hlam⟩ := mo506233_forward (-1) (-1) hz2 π hker φ hφ
    obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 2) (by norm_num)
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
    let u : kˣ := Units.mk0 i hi0
    have hu : u ^ 2 = -1 := by
      apply Units.ext
      simpa [u] using hi
    have h1 : lam u ^ 2 = 1 := by
      obtain ⟨r, hr, hA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp (hc u)
      rw [Fintype.card_fin] at hr
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_pow, ← hA, ← map_pow, hr, map_one,
        Matrix.SpecialLinearGroup.coe_one]
    rw [← map_pow, hu, hlam] at h1
    have h3 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) k => A.1 0 0) h1
    simp at h3
    apply h2
    linear_combination -h3
