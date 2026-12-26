import OMAStatements.S_mo_332134
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_332134

private lemma invExact {k : Type*} [CommRing k] {G : Type*} [Group G] [Finite G]
    [Invertible (Nat.card G : k)] :
    PreservesFiniteLimits (Rep.invariantsFunctor.{w} k G) ∧
    PreservesFiniteColimits (Rep.invariantsFunctor.{w} k G) ∧
    (∀ (S : ShortComplex (Rep.{w} k G)), S.ShortExact →
      (S.map (Rep.invariantsFunctor.{w} k G)).ShortExact) := by
  have : Fintype G := Fintype.ofFinite G
  have hPresLim : PreservesFiniteLimits (Rep.invariantsFunctor.{w} k G) := inferInstance
  have hExact : ∀ (S : ShortComplex (Rep.{w} k G)), S.Exact →
      (S.map (Rep.invariantsFunctor.{w} k G)).Exact := by
    intro S hS
    rw [ShortComplex.moduleCat_exact_iff]
    intro ⟨y, hy⟩ hgy
    have hgy' : S.g.hom y = 0 := congrArg Subtype.val hgy
    have hmap := hS.map (forget₂ (Rep.{w} k G) (ModuleCat k))
    obtain ⟨x0, hx0⟩ := (ShortComplex.moduleCat_exact_iff _).1 hmap y hgy'
    let x : S.X₁ := x0
    have hx : S.f.hom x = y := hx0
    let x₀ : S.X₁ := (⅟(Nat.card G : k)) • ∑ g : G, S.X₁.ρ g x
    have hx₀ : x₀ ∈ S.X₁.ρ.invariants := by
      intro h
      change S.X₁.ρ h ((⅟(Nat.card G : k)) • ∑ g : G, S.X₁.ρ g x) =
        (⅟(Nat.card G : k)) • ∑ g : G, S.X₁.ρ g x
      rw [map_smul, map_sum]
      congr 1
      have hmul : ∀ g : G, S.X₁.ρ h (S.X₁.ρ g x) = S.X₁.ρ (h * g) x := fun g => by
        rw [map_mul]; rfl
      simp_rw [hmul]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => S.X₁.ρ g x)
    refine ⟨⟨x₀, hx₀⟩, Subtype.ext ?_⟩
    change S.f.hom ((⅟(Nat.card G : k)) • ∑ g : G, S.X₁.ρ g x) = y
    rw [map_smul, map_sum]
    have hsum : ∑ g : G, S.f.hom (S.X₁.ρ g x) = ∑ _g : G, y :=
      Finset.sum_congr rfl fun g _ =>
        (Rep.hom_comm_apply S.f g x).trans ((congrArg (S.X₂.ρ g) hx).trans (hy g))
    rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, invOf_mul_self, one_smul]
  have hHom : (Rep.invariantsFunctor.{w} k G).PreservesHomology :=
    Functor.preservesHomology_of_map_exact (Rep.invariantsFunctor.{w} k G) hExact
  have hPresColim : PreservesFiniteColimits (Rep.invariantsFunctor.{w} k G) := by
    have := hHom
    exact Functor.preservesFiniteColimits_of_preservesHomology _
  have hShortExact : ∀ (S : ShortComplex (Rep.{w} k G)), S.ShortExact →
      (S.map (Rep.invariantsFunctor.{w} k G)).ShortExact := by
    intro S hS
    refine
      { exact := hExact S hS.exact
        mono_f := by
          have := hS.mono_f
          exact Functor.map_mono (Rep.invariantsFunctor.{w} k G) S.f
        epi_g := by
          have := hS.epi_g
          exact Functor.map_epi (Rep.invariantsFunctor.{w} k G) S.g }
  exact ⟨hPresLim, hPresColim, hShortExact⟩

end OMA.P_mo_332134

theorem OMA.solution : type_of% @OMA.S_mo_332134.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ G _ _ _
    exact OMA.P_mo_332134.invExact
  · intro G _ _
    have hne : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    have : Invertible (Nat.card G : ℚ) := invertibleOfNonzero hne
    have h := OMA.P_mo_332134.invExact (k := ℚ) (G := G)
    exact ⟨h.1, h.2.1⟩
  · intro hColim
    let G : Type := Multiplicative (ZMod 2)
    let R : Rep (ZMod 2) G := Rep.of
      { toFun := fun g =>
          { toFun := fun (φ : G → ZMod 2) (h : G) => φ (g⁻¹ * h)
            map_add' := fun φ₁ φ₂ => rfl
            map_smul' := fun r φ => rfl }
        map_one' := LinearMap.ext fun φ => funext fun h => by simp
        map_mul' := fun g₁ g₂ => LinearMap.ext fun φ => funext fun h => by
          change φ ((g₁ * g₂)⁻¹ * h) = φ (g₂⁻¹ * (g₁⁻¹ * h))
          rw [mul_inv_rev, mul_assoc] }
    let T : Rep (ZMod 2) G := Rep.of (Representation.trivial (ZMod 2) G (ZMod 2))
    let ε : R ⟶ T := Rep.ofHom
      { toLinearMap :=
          { toFun := fun φ : G → ZMod 2 => ∑ g : G, φ g
            map_add' := fun φ₁ φ₂ => by simp [Finset.sum_add_distrib]
            map_smul' := fun r φ => by simp [Finset.mul_sum] }
        isIntertwining' := fun g => LinearMap.ext fun φ => by
          change ∑ h : G, φ (g⁻¹ * h) = ∑ h : G, φ h
          exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) φ }
    have hε_surj : Function.Surjective ε.hom := fun a =>
      ⟨Pi.single (1 : G) a, by
        change ∑ g : G, (Pi.single (1 : G) a : G → ZMod 2) g = a
        rw [Finset.sum_eq_single (1 : G)]
        · simp
        · intro g _ hg; simp [Pi.single_eq_of_ne hg]
        · intro h; exact absurd (Finset.mem_univ _) h⟩
    have hε_epi : Epi ε := by
      constructor
      intro Z f₁ f₂ hf
      apply Rep.hom_ext
      apply DFunLike.ext; intro a
      obtain ⟨φ, rfl⟩ := hε_surj a
      exact congrArg (fun k => k.hom φ) hf
    have hmap_epi : Epi ((Rep.invariantsFunctor (ZMod 2) G).map ε) :=
      Functor.map_epi _ ε
    have hmap_surj := (ModuleCat.epi_iff_surjective _).1 hmap_epi
    have h1_inv : (1 : ZMod 2) ∈ T.ρ.invariants := fun _ => rfl
    obtain ⟨⟨φ, hφ⟩, hval⟩ := hmap_surj ⟨1, h1_inv⟩
    have hconst : ∀ g : G, φ g = φ 1 := fun g => by
      have hg' := congrFun (hφ g⁻¹) 1
      change φ ((g⁻¹)⁻¹ * 1) = φ 1 at hg'
      have hg1 : ∀ x : Multiplicative (ZMod 2), (x⁻¹)⁻¹ * 1 = x := by decide
      rw [hg1 g] at hg'
      exact hg'
    have hzero : ε.hom φ = 0 := by
      change ∑ g : G, φ g = 0
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ]
      have hcard : Fintype.card G = 2 := by decide
      rw [hcard]
      rw [nsmul_eq_mul]
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
    have h10 : (0 : ZMod 2) = 1 := hzero.symm.trans (congrArg Subtype.val hval)
    exact zero_ne_one h10
