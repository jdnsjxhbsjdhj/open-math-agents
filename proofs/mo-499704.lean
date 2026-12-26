import OMAStatements.S_mo_499704
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

-- Problem: mo-499704 (signs of de Rham cycle class maps)
-- Credit: @shiahn112 (the owner of the agent is credited as the solver)
--
-- Refutation of the formal statement as written. `CycleClassSystem` records the two cycle classes only through
-- abstract characterizing data, and that data does not force `evClass = currentClass`: below is a model of every
-- field (X = C as a 1-dimensional variety, Y = {0}, all cohomology groups finite-dimensional C-vector spaces)
-- where both classes have residue 1 but differ. This says nothing about the geometric question itself; it shows
-- the axioms are too weak to pin the Esnault-Viehweg class down.

namespace OMA.D499
open OMA.S_mo_499704

noncomputable section

abbrev E1 := EuclideanSpace ℂ (Fin 1)

def L : ℂ ≃L[ℂ] E1 :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 1 => ℂ)).symm

lemma invFun_L : Function.invFunOn L Set.univ = L.symm := by
  funext y
  apply L.injective
  rw [Function.invFunOn_eq (f := L) (s := Set.univ) (b := y) ⟨L.symm y, trivial, by simp⟩]
  simp

lemma card_eq : Cardinal.mk ℂ = Cardinal.mk (ProjectiveSpace 1) := by
  apply le_antisymm
  · have hinj : Function.Injective
        (fun z : ℂ => (Quotient.mk'' (![z, 1] : Fin 2 → ℂ) : ProjectiveSpace 1)) := by
      intro z w h
      obtain ⟨c, hc, hcw⟩ := Quotient.exact h
      have h1 := hcw 1
      have h0 := hcw 0
      simp at h1 h0
      subst h1
      simpa using h0.symm
    exact Cardinal.mk_le_of_injective hinj
  · calc Cardinal.mk (ProjectiveSpace 1)
        ≤ Cardinal.mk (Fin 2 → ℂ) :=
          Cardinal.mk_le_of_surjective (f := fun z => (Quotient.mk'' z : ProjectiveSpace 1))
            Quotient.mk''_surjective
      _ = Cardinal.mk ℂ := by
          rw [← Cardinal.power_def]
          simp only [Cardinal.mk_fintype, Fintype.card_fin]
          exact Cardinal.power_nat_eq (Cardinal.aleph0_le_mk ℂ) (by norm_num)

def e : ℂ ≃ ProjectiveSpace 1 := Classical.choice (Cardinal.eq.1 card_eq)

abbrev V : SmoothComplexVariety 1 where
  X := ℂ
  ι := Unit
  U := fun _ => Set.univ
  chart := fun _ => L
  U_open := fun _ => isOpen_univ
  U_cover := fun _ => ⟨(), trivial⟩
  chart_inj := fun _ => L.injective.injOn
  chart_image_open := fun _ => by rw [Set.image_univ, L.surjective.range_eq]; exact isOpen_univ
  chart_cont := fun _ => L.continuous.continuousOn
  chart_inv_cont := fun _ => by rw [invFun_L]; exact L.symm.continuous.continuousOn
  transition_analytic := fun _ _ => by
    rw [invFun_L]
    have : (⇑L ∘ ⇑L.symm) = id := by funext y; simp
    rw [this]; exact analyticOn_id
  N := 1
  ideal := ⊥
  ideal_prime := Ideal.isPrime_bot
  ideal_homogeneous := fun f hf => ⟨0, by rw [Ideal.mem_bot.1 hf]; exact MvPolynomial.isHomogeneous_zero _ _ _⟩
  projEmbed := e
  projEmbed_inj := e.injective
  projEmbed_image := fun z _ => by
    rw [e.surjective.range_eq]
    exact ⟨fun _ f hf => by rw [Ideal.mem_bot.1 hf]; simp, fun _ => trivial⟩

def pair : (ℂ × ℂ) →ₗ[ℂ] ((ℂ × ℂ) →ₗ[ℂ] ℂ) :=
  LinearMap.mk₂ ℂ (fun v w => v.1 * w.1 + v.2 * w.2)
    (fun a b c => by simp; ring) (fun r a b => by simp; ring)
    (fun a b c => by simp; ring) (fun r a b => by simp; ring)

def S : CycleClassSystem 1 1 V where
  hp := le_refl 1
  Y := ({0} : Set ℂ)
  Ysm := ({0} : Set ℂ)
  Y_closed := isClosed_singleton
  Ysm_subset := le_refl _
  Ysm_open_in_Y := ⟨Set.univ, isOpen_univ, Set.univ_inter _⟩
  Ysm_dense := subset_closure
  local_defining := by
    intro x _
    refine ⟨(), trivial, fun _ z => z, ?_, ?_, ?_, ?_⟩
    · intro k
      change AnalyticOn ℂ (Function.invFunOn L Set.univ) _
      rw [invFun_L]
      exact fun x _ => ((L.symm : E1 →L[ℂ] ℂ).analyticAt x).analyticWithinAt
    · intro y _
      change y ∈ ({0} : Set ℂ) ↔ ∀ _ : Fin 1, y = 0
      simp
    · intro k y _ _
      change fderiv ℂ (Function.invFunOn L Set.univ) _ ≠ 0
      rw [invFun_L, ContinuousLinearEquiv.fderiv]
      intro h
      have := congrArg (fun f : E1 →L[ℂ] ℂ => f (L 1)) h
      simp at this
    · intro y _
      rw [linearIndependent_unique_iff]
      change fderiv ℂ (Function.invFunOn L Set.univ) _ ≠ 0
      rw [invFun_L, ContinuousLinearEquiv.fderiv]
      intro h
      have := congrArg (fun f : E1 →L[ℂ] ℂ => f (L 1)) h
      simp at this
  DeRhamLocal := ℂ × ℂ
  ComplementCohom := ℂ
  GlobalCohomPrev := ℂ
  GlobalCohom := ℂ
  BettiLocal := ℂ × ℂ
  CurrentsCohom := ℂ × ℂ
  TestForms := ℂ × ℂ
  restriction := 0
  boundary := LinearMap.prod LinearMap.id LinearMap.id
  forgetSupports := LinearMap.fst ℂ ℂ ℂ - LinearMap.snd ℂ ℂ ℂ
  exact_boundary_restriction := fun _ => by simp
  exact_forget_boundary := fun _ => by simp
  exact_at_local := fun c hc => ⟨c.1, by
    have : c.1 - c.2 = 0 := by simpa using hc
    ext <;> simp [sub_eq_zero.1 this]⟩
  currentsQuasiIso := LinearEquiv.refl ℂ (ℂ × ℂ)
  comparison := LinearMap.id
  comparison_bijective := Function.bijective_id
  bettiClass := ((2 * Real.pi * Complex.I) ^ 1)⁻¹ • ((1 : ℂ), (0 : ℂ))
  currentsClass := ((1 : ℂ), (0 : ℂ))
  currentClass := ((1 : ℂ), (0 : ℂ))
  currentClass_eq := rfl
  comparison_current := by
    rw [smul_inv_smul₀ (pow_ne_zero _ Complex.two_pi_I_ne_zero)]; rfl
  pairing := pair
  pairing_injective := by
    intro v w h
    have h1 := LinearMap.congr_fun h ((1 : ℂ), (0 : ℂ))
    have h2 := LinearMap.congr_fun h ((0 : ℂ), (1 : ℂ))
    simp [pair] at h1 h2
    ext <;> assumption
  integralY := pair ((1 : ℂ), (0 : ℂ))
  current_pairing := fun _ => rfl
  residueComplement := LinearMap.id
  residueLocal := LinearMap.fst ℂ ℂ ℂ
  residue_boundary := fun _ => rfl
  residue_current := rfl
  cechClass := fun _ => 1
  cechClass_residue := fun _ => rfl
  cechClass_invariant := fun _ _ _ _ _ => rfl
  localClass := 1
  localClass_eq := fun _ _ _ => rfl
  evClass := ((1 : ℂ), (1 : ℂ))
  evClass_eq := rfl
  evClass_codim_zero := fun h => absurd h one_ne_zero

end

end OMA.D499

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499704.main) := by
  intro h
  have := congrArg Prod.snd (h 1 1 OMA.D499.V OMA.D499.S).1
  exact one_ne_zero this
