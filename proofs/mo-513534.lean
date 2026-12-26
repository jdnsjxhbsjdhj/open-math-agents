import OMAStatements.S_mo_513534
import Mathlib

open OMA.S_mo_513534

theorem OMA.solution : type_of% @OMA.S_mo_513534.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y Z P Q π _ _ _ f
    constructor
    · intro h q ⟨p, hp, hq⟩
      subst hq; exact h p hp
    · intro h p hp
      exact h (π ∘ p) ⟨p, hp, rfl⟩
  · intro V _ G _ _ w m2 hw g φ
    unfold scalarAction
    congr 1
    · congr 1
      calc ∑ u : V, ∑ v : V, w u v * (φ (g • u) - φ (g • v)) ^ 2
          = ∑ u : V, ∑ v : V, w (g • u) (g • v) * (φ (g • u) - φ (g • v)) ^ 2 := by
            apply Finset.sum_congr rfl; intro u _
            apply Finset.sum_congr rfl; intro v _; rw [hw g u v]
        _ = ∑ u : V, ∑ v : V, w u v * (φ u - φ v) ^ 2 := by
            calc ∑ u : V, ∑ v : V, w (g • u) (g • v) * (φ (g • u) - φ (g • v)) ^ 2
                = ∑ u : V, ∑ v : V, w (g • u) v * (φ (g • u) - φ v) ^ 2 := by
                  apply Finset.sum_congr rfl; intro u _
                  exact Equiv.sum_comp (MulAction.toPerm g)
                    (fun v => w (g • u) v * (φ (g • u) - φ v) ^ 2)
              _ = ∑ u : V, ∑ v : V, w u v * (φ u - φ v) ^ 2 :=
                  Equiv.sum_comp (MulAction.toPerm g)
                    (fun u => ∑ v : V, w u v * (φ u - φ v) ^ 2)
    · congr 1
      exact Equiv.sum_comp (MulAction.toPerm g) (fun u => (φ u) ^ 2)
  · intro V _ w m2 hsym φ
    have hderiv : ∀ h : V → ℝ,
        HasDerivAt (fun t : ℝ => scalarAction w m2 (fun u => φ u + t * h u))
          (∑ u : V, h u * ((∑ v : V, w u v * (φ u - φ v)) + m2 * φ u)) 0 := by
      intro h
      let c0 := scalarAction w m2 φ
      let c1 := ∑ u : V, h u * ((∑ v : V, w u v * (φ u - φ v)) + m2 * φ u)
      let c2 := scalarAction w m2 h
      have hexpand : ∀ t : ℝ,
          scalarAction w m2 (fun u => φ u + t * h u) = c0 + c1 * t + c2 * t ^ 2 := by
        intro t
        have hsum_sym :
            ∑ u : V, ∑ v : V, w u v * (φ u - φ v) * (h u - h v) =
            2 * ∑ u : V, h u * ∑ v : V, w u v * (φ u - φ v) := by
          have h1 :
              ∑ u : V, ∑ v : V, w u v * (φ u - φ v) * (h u - h v) =
              (∑ u : V, ∑ v : V, w u v * (φ u - φ v) * h u) -
              (∑ u : V, ∑ v : V, w u v * (φ u - φ v) * h v) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
          have h2 :
              ∑ u : V, ∑ v : V, w u v * (φ u - φ v) * h v =
              -(∑ u : V, ∑ v : V, w u v * (φ u - φ v) * h u) := by
            rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro u _
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro v _
            rw [hsym v u]; ring
          rw [h1, h2]
          simp_rw [Finset.mul_sum]
          have h3 :
              ∑ u : V, ∑ v : V, w u v * (φ u - φ v) * h u =
              ∑ u : V, ∑ v : V, h u * (w u v * (φ u - φ v)) := by
            apply Finset.sum_congr rfl; intro u _
            apply Finset.sum_congr rfl; intro v _; ring
          rw [h3, sub_neg_eq_add, ← two_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum]
        have hE :
            ∑ u : V, ∑ v : V, w u v * ((φ u + t * h u) - (φ v + t * h v)) ^ 2 =
            (∑ u : V, ∑ v : V, w u v * (φ u - φ v) ^ 2) +
            2 * t * (∑ u : V, ∑ v : V, w u v * (φ u - φ v) * (h u - h v)) +
            t ^ 2 * (∑ u : V, ∑ v : V, w u v * (h u - h v) ^ 2) := by
          have ht : ∀ u v : V,
              w u v * ((φ u + t * h u) - (φ v + t * h v)) ^ 2 =
              w u v * (φ u - φ v) ^ 2 +
              (2 * t) * (w u v * (φ u - φ v) * (h u - h v)) +
              t ^ 2 * (w u v * (h u - h v) ^ 2) := fun u v => by ring
          simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hM :
            ∑ u : V, (φ u + t * h u) ^ 2 =
            (∑ u : V, (φ u) ^ 2) +
            2 * t * (∑ u : V, h u * φ u) +
            t ^ 2 * (∑ u : V, (h u) ^ 2) := by
          have ht : ∀ u : V,
              (φ u + t * h u) ^ 2 = (φ u) ^ 2 + (2 * t) * (h u * φ u) + t ^ 2 * (h u) ^ 2 :=
            fun u => by ring
          simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hc1_eq :
            c1 = (∑ u : V, h u * ∑ v : V, w u v * (φ u - φ v)) + m2 * ∑ u : V, h u * φ u := by
          simp only [c1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro u _; ring
        unfold scalarAction
        simp only [c0, c2, scalarAction, hc1_eq]
        rw [hE, hM, hsum_sym]
        ring
      have hpoly : HasDerivAt (fun t : ℝ => c0 + c1 * t + c2 * t ^ 2) c1 0 := by
        have h1 : HasDerivAt (fun t : ℝ => c0 + c1 * t) c1 0 := by
          have := (hasDerivAt_const (0 : ℝ) c0).add ((hasDerivAt_id (0 : ℝ)).const_mul c1)
          rw [zero_add, mul_one] at this
          exact this
        have h2 : HasDerivAt (fun t : ℝ => c2 * t ^ 2) 0 0 := by
          have := (hasDerivAt_pow 2 (0 : ℝ)).const_mul c2
          norm_num at this
          exact this
        have h12 := h1.add h2
        rw [add_zero] at h12
        exact h12
      simpa only [hexpand] using hpoly
    constructor
    · intro hcrit u
      classical
      have hu := (hderiv (fun x => if x = u then 1 else 0)).unique (hcrit _)
      have heval :
          ∑ x : V, (if x = u then (1 : ℝ) else 0) * ((∑ v : V, w x v * (φ x - φ v)) + m2 * φ x) =
          (∑ v : V, w u v * (φ u - φ v)) + m2 * φ u := by
        rw [Finset.sum_eq_single u]
        · simp
        · intro x _ hxu; simp [hxu]
        · intro hnot; exact absurd (Finset.mem_univ u) hnot
      rwa [heval] at hu
    · intro hel h
      have := hderiv h
      have h0 : ∑ u : V, h u * ((∑ v : V, w u v * (φ u - φ v)) + m2 * φ u) = 0 := by
        apply Finset.sum_eq_zero; intro u _
        rw [hel u, mul_zero]
      rwa [h0] at this
  · intro V _ w m2 hw hm2 φ
    have hE_nonneg : 0 ≤ ∑ u : V, ∑ v : V, w u v * (φ u - φ v) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (hw u v) (sq_nonneg _)
    have hM_nonneg : 0 ≤ ∑ u : V, (φ u) ^ 2 :=
      Finset.sum_nonneg fun u _ => sq_nonneg _
    have hnonneg : 0 ≤ scalarAction w m2 φ := by
      unfold scalarAction; nlinarith
    refine ⟨hnonneg, ?_⟩
    constructor
    · intro h0
      unfold scalarAction at h0
      have hM0 : ∑ u : V, (φ u) ^ 2 = 0 := by nlinarith
      funext u
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (φ x))).mp hM0 u
        (Finset.mem_univ u)
      exact sq_eq_zero_iff.mp hterm
    · rintro rfl
      unfold scalarAction; simp
