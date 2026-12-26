import OMAStatements.S_mo_97211
import Mathlib

open OMA.S_mo_97211 OMA.S_mo_97211.LocData

namespace OMA_Helpers

variable {V E : Type} [Fintype V] [Fintype E] {N : ℕ} {K : Type} [Field K]

open Classical in
theorem capV (D : LocData V E N K) (v : V) (m : {h : End E // D.at_ h = v} → Part N) :
    D.cappedVertex v m = ∑ c : D.Conf v, D.vert v c * ∏ h, D.rub h.1 (D.leg v c h) (m h) := by
  unfold LocData.cappedVertex LocData.bareVertex
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [ite_mul]

theorem delta [DecidableEq E] (R : End E → Matrix (Part N) (Part N) K) (hR : ∀ h, IsUnit (R h))
    (a b : End E → Part N) :
    ∑ m : End E → Part N, ∏ h, (R h (a h) (m h) * (R h)⁻¹ (m h) (b h)) = if a = b then 1 else 0 := by
  classical
  have h1 := Finset.prod_univ_sum (fun _ : End E => (Finset.univ : Finset (Part N)))
    (fun h k => R h (a h) k * (R h)⁻¹ k (b h))
  rw [Fintype.piFinset_univ] at h1
  rw [← h1]
  have h2 : ∀ h, ∑ k, R h (a h) k * (R h)⁻¹ k (b h) = if a h = b h then 1 else 0 := by
    intro h
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hR h)),
      Matrix.one_apply]
  simp_rw [h2]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

theorem edgeprod [DecidableEq E] (D : LocData V E N K) (m : End E → Part N) :
    ∏ e, D.cappedEdge e (m (e, false)) (m (e, true)) =
      ∑ p : E → Part N, (∏ e, D.edge e (p e)) * ∏ h : End E, (D.rub h)⁻¹ (m h) (p h.1) := by
  classical
  unfold LocData.cappedEdge
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Fintype.prod_bool]
  ring

theorem vertprod [DecidableEq E] (D : LocData V E N K) (m : End E → Part N) :
    ∏ v, D.cappedVertex v (fun h => m h.1) =
      ∑ᶠ c : (∀ v, D.Conf v), (∏ v, D.vert v (c v)) *
        ∏ h : End E, D.rub h (D.leg (D.at_ h) (c (D.at_ h)) ⟨h, rfl⟩) (m h) := by
  classical
  rw [finsum_eq_sum_of_fintype]
  simp_rw [capV]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Fintype.prod_fiberwise D.at_]
  refine Finset.prod_congr rfl fun v _ => ?_
  refine Finset.prod_congr rfl fun h _ => ?_
  obtain ⟨h, rfl⟩ := h
  rfl

theorem capped [DecidableEq E] (D : LocData V E N K) : D.Z = D.cappedZ := by
  classical
  unfold LocData.cappedZ
  simp_rw [vertprod, edgeprod, finsum_eq_sum_of_fintype, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ c : (∀ v, D.Conf v), ∑ m : End E → Part N, ∑ p : E → Part N,
      ((∏ v, D.vert v (c v)) *
        ∏ h : End E, D.rub h (D.leg (D.at_ h) (c (D.at_ h)) ⟨h, rfl⟩) (m h)) *
      ((∏ e, D.edge e (p e)) * ∏ h : End E, (D.rub h)⁻¹ (m h) (p h.1)) =
      ∑ p : E → Part N, if (∀ (v : V) (h : {h : End E // D.at_ h = v}), D.leg v (c v) h = p h.1.1)
        then (∏ v, D.vert v (c v)) * ∏ e, D.edge e (p e) else 0 := by
    intro c
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := delta D.rub D.rub_unit (fun h => D.leg (D.at_ h) (c (D.at_ h)) ⟨h, rfl⟩) (fun h => p h.1)
    have e : (∀ (v : V) (h : {h : End E // D.at_ h = v}), D.leg v (c v) h = p h.1.1) ↔
        ((fun h => D.leg (D.at_ h) (c (D.at_ h)) ⟨h, rfl⟩) = (fun h : End E => p h.1)) := by
      constructor
      · intro H; funext h; exact H _ ⟨h, rfl⟩
      · rintro H v ⟨h, rfl⟩; exact congrFun H h
    rw [if_congr e rfl rfl, ← mul_boole, ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [key]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Finset.sum_filter]
  unfold LocData.Z
  symm
  refine Finset.sum_bij' (fun x hx => (⟨x, (Finset.mem_filter.1 hx).2⟩ : D.Fixed)) (fun x _ => x.1)
    ?_ ?_ ?_ ?_ ?_
  · intros; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_97211.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ n a ha f hf
    have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := a) (P := f) ha.injOn (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hf))
    simpa using h.symm
  · intro V E _ _ _ N K _ D
    exact OMA_Helpers.capped D
  · intro V E _ _ _ N K K' _ _ D D' φ hat hv he
    rw [OMA_Helpers.capped D, OMA_Helpers.capped D']
    unfold LocData.cappedZ
    simp only [map_sum, map_mul, map_prod, hv, he]
