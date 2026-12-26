import OMAStatements.S_mo_225366

-- Problem: mo-225366
-- Upstream: https://mathoverflow.net/questions/225366
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter Function OMA.S_mo_225366
open scoped ContDiff Manifold Topology

namespace OMA.P_mo_225366

theorem slice {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (φ : LocalFlow n M) {t : ℝ} {x : M} (h : (t, x) ∈ φ.domain) :
    MDifferentiableAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun t) x :=
  (ContMDiffAt.comp x (g := fun p : ℝ × M => φ.toFun p.1 p.2)
    (φ.smooth.contMDiffAt (φ.isOpen_domain.mem_nhds h))
    (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)

end OMA.P_mo_225366

open OMA.P_mo_225366 in
theorem OMA.solution : type_of% @OMA.S_mo_225366.main := by
  intro n M _ _ _ φ g
  refine (and_iff_left_of_imp fun h => by simp only [h]).2 fun x u v => ?_
  have O := fun z => φ.isOpen_domain.mem_nhds (x := z)
  have ce : ∀ (p q : M) (A B : Euc n →L[ℝ] Euc n), p = q → A = B →
      metricEval g p (A u) (A v) = metricEval g q (B u) (B v) := by
    rintro _ _ _ _ rfl rfl
    rfl
  apply EventuallyEq.deriv_eq
  filter_upwards [(Continuous.prodMk_left x).continuousAt.eventually (O _ (φ.mem_zero x))] with t ht
  have e : ∀ᶠ p : ℝ × M in 𝓝 (0, x), (p.1, φ.toFun t p.2) ∈ φ.domain ∧
      φ.toFun (p.1 + t) p.2 = φ.toFun p.1 (φ.toFun t p.2) := by
    have c1 : ContinuousAt (fun p : ℝ × M => (t, p.2)) (0, x) := by fun_prop
    have c2 : ContinuousAt (fun p : ℝ × M => (p.1, φ.toFun t p.2)) (0, x) :=
      continuousAt_fst.prodMk ((slice φ ht).continuousAt.comp_of_eq continuousAt_snd rfl)
    have c3 : ContinuousAt (fun p : ℝ × M => (p.1 + t, p.2)) (0, x) := by fun_prop
    filter_upwards [c1.eventually (O _ ht), c2.eventually (O _ (φ.mem_zero _)),
      c3.eventually (O _ (by simp; exact ht))] with p h1 h2 h3
    exact ⟨h2, φ.map_add h1 h2 h3⟩
  rw [nhds_prod_eq] at e
  refine (EventuallyEq.deriv_eq (f := fun s => pullbackAt φ (metricEval g) x u v (s + t)) ?_).trans
    (by rw [deriv_comp_add_const, zero_add])
  filter_upwards [e.curry] with s hs
  have he : φ.toFun (s + t) =ᶠ[𝓝 x] (φ.toFun s ∘ φ.toFun t) := hs.mono fun y hy => hy.2
  exact (ce _ _ _ _ he.self_of_nhds (he.mfderiv_eq.trans
    (mfderiv_comp x (slice φ hs.self_of_nhds.1) (slice φ ht)))).symm
