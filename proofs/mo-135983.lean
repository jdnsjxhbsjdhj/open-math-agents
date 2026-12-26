import OMAStatements.S_mo_135983

open OMA.S_mo_135983
open Polynomial

namespace OMA.P135983

variable {k : Type} [Field k] [DecidableEq k]

theorem sub_C_ne_zero (g : k[X]) (c : k) (hd : g.natDegree ≠ 0) : g - C c ≠ 0 := by
  intro h
  apply hd
  rw [← natDegree_sub_C (a := c), h, natDegree_zero]

theorem fiber_eq (g : k[X]) (c : k) (hq : g - C c ≠ 0) :
    {z : k | g.eval z = c} = ↑(g - C c).roots.toFinset := by
  ext z
  simp only [Set.mem_setOf_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq, IsRoot.def, eval_sub,
    eval_C, sub_eq_zero]

theorem fiberCard_eq (g : k[X]) (c : k) (hq : g - C c ≠ 0) :
    fiberCard g c = (g - C c).roots.toFinset.card := by
  unfold fiberCard
  rw [fiber_eq g c hq, Set.ncard_coe_finset]

theorem fiber_sum [IsAlgClosed k] (g : k[X]) (hd : g.natDegree ≠ 0)
    (hm : ∀ z : k, ((g - C (g.eval z)).rootMultiplicity z : k) ≠ 0) (c : k) :
    fiberCard g c + ∑ z ∈ (g - C c).roots.toFinset, (derivative g).rootMultiplicity z = g.natDegree := by
  have hq := sub_C_ne_zero g c hd
  rw [fiberCard_eq g c hq, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  have h1 : ∀ z ∈ (g - C c).roots.toFinset,
      1 + (derivative g).rootMultiplicity z = (g - C c).roots.count z := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hq] at hz
    have hc : c = g.eval z := by
      have h4 := hz
      rw [IsRoot.def, eval_sub, eval_C, sub_eq_zero] at h4
      exact h4.symm
    have h5 : ((g - C c).rootMultiplicity z : k) ≠ 0 := by
      rw [hc]
      exact hm z
    have h2 : (derivative (g - C c)).rootMultiplicity z = (g - C c).rootMultiplicity z - 1 :=
      derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hz (mem_nonZeroDivisors_of_ne_zero h5)
    rw [derivative_sub, derivative_C, sub_zero] at h2
    have h3 : 0 < (g - C c).rootMultiplicity z := (rootMultiplicity_pos hq).2 hz
    rw [count_roots, h2]
    omega
  rw [Finset.sum_congr rfl h1, Multiset.toFinset_sum_count_eq,
    ← (IsAlgClosed.splits (g - C c)).natDegree_eq_card_roots, natDegree_sub_C]

theorem natDegree_derivative_of_cast_ne_zero (g : k[X]) (hd : (g.natDegree : k) ≠ 0) :
    derivative g ≠ 0 ∧ (derivative g).natDegree = g.natDegree - 1 := by
  have hd0 : g.natDegree ≠ 0 := by
    intro h
    rw [h] at hd
    exact hd Nat.cast_zero
  have hg0 : g ≠ 0 := by
    intro h
    rw [h] at hd0
    exact hd0 natDegree_zero
  have hc : (derivative g).coeff (g.natDegree - 1) ≠ 0 := by
    rw [coeff_derivative]
    have e : g.natDegree - 1 + 1 = g.natDegree := Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)
    have e2 : ((g.natDegree - 1 : ℕ) : k) + 1 = (g.natDegree : k) := by
      rw [← Nat.cast_add_one, e]
    rw [e, e2, coeff_natDegree]
    exact mul_ne_zero (leadingCoeff_ne_zero.2 hg0) hd
  have hne : derivative g ≠ 0 := by
    intro h
    rw [h] at hc
    exact hc (coeff_zero _)
  refine ⟨hne, ?_⟩
  have h1 := le_natDegree_of_ne_zero hc
  have h2 := natDegree_derivative_lt hd0
  omega

theorem tame [IsAlgClosed k] (g : k[X]) (hd : (g.natDegree : k) ≠ 0)
    (hm : ∀ z : k, ((g - C (g.eval z)).rootMultiplicity z : k) ≠ 0) :
    {c : k | fiberCard g c ≠ g.natDegree}.Finite ∧
      ∑ᶠ c : k, (g.natDegree - fiberCard g c) = g.natDegree - 1 := by
  have hd0 : g.natDegree ≠ 0 := by
    intro h
    rw [h] at hd
    exact hd Nat.cast_zero
  obtain ⟨hne, hdeg⟩ := natDegree_derivative_of_cast_ne_zero g hd
  have hB : ∀ c : k, g.natDegree - fiberCard g c =
      ∑ z ∈ Finset.filter (fun z => g.eval z = c) (derivative g).roots.toFinset,
        (derivative g).rootMultiplicity z := by
    intro c
    have hA := fiber_sum g hd0 hm c
    have hsub : ∑ z ∈ Finset.filter (fun z => g.eval z = c) (derivative g).roots.toFinset,
        (derivative g).rootMultiplicity z =
        ∑ z ∈ (g - C c).roots.toFinset, (derivative g).rootMultiplicity z := by
      apply Finset.sum_subset
      · intro z hz
        rw [Finset.mem_filter] at hz
        rw [Multiset.mem_toFinset, mem_roots (sub_C_ne_zero g c hd0), IsRoot.def, eval_sub, eval_C, hz.2,
          sub_self]
      · intro z hz hnz
        rw [Multiset.mem_toFinset, mem_roots (sub_C_ne_zero g c hd0), IsRoot.def, eval_sub, eval_C,
          sub_eq_zero] at hz
        have hzZ : z ∉ (derivative g).roots.toFinset := fun h => hnz (Finset.mem_filter.2 ⟨h, hz⟩)
        rw [Multiset.mem_toFinset, mem_roots hne] at hzZ
        exact rootMultiplicity_eq_zero hzZ
    rw [hsub]
    omega
  have hsum : ∑ z ∈ (derivative g).roots.toFinset, (derivative g).rootMultiplicity z = g.natDegree - 1 := by
    have h1 : ∀ z ∈ (derivative g).roots.toFinset,
        (derivative g).rootMultiplicity z = (derivative g).roots.count z := fun z _ => (count_roots _).symm
    rw [Finset.sum_congr rfl h1, Multiset.toFinset_sum_count_eq,
      ← (IsAlgClosed.splits (derivative g)).natDegree_eq_card_roots, hdeg]
  have hzero : ∀ c : k, c ∉ (derivative g).roots.toFinset.image (fun z => g.eval z) →
      g.natDegree - fiberCard g c = 0 := by
    intro c hc
    rw [hB c]
    apply Finset.sum_eq_zero
    intro z hz
    rw [Finset.mem_filter] at hz
    exact absurd (Finset.mem_image.2 ⟨z, hz.1, hz.2⟩) hc
  constructor
  · apply Set.Finite.subset (Finset.finite_toSet ((derivative g).roots.toFinset.image (fun z => g.eval z)))
    intro c hc
    by_contra hcon
    have h0 := hzero c hcon
    have hA := fiber_sum g hd0 hm c
    apply hc
    omega
  · rw [finsum_eq_sum_of_support_subset (s := (derivative g).roots.toFinset.image (fun z => g.eval z))]
    · rw [Finset.sum_congr rfl (fun c _ => hB c),
        Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem _ hz), hsum]
    · intro c hc
      by_contra hcon
      exact hc (hzero c hcon)

theorem tame' [IsAlgClosed k] (g : k[X]) (hd : (g.natDegree : k) ≠ 0)
    (hm : ∀ z : k, ((g - C (g.eval z)).rootMultiplicity z : k) ≠ 0) :
    {c : k | fiberCard g c ≠ g.natDegree}.Finite ∧ pushforwardEuler g = 1 := by
  have hd0 : g.natDegree ≠ 0 := by
    intro h
    rw [h] at hd
    exact hd Nat.cast_zero
  obtain ⟨h1, h2⟩ := tame g hd hm
  refine ⟨h1, ?_⟩
  unfold pushforwardEuler
  rw [h2]
  omega

theorem char0 [IsAlgClosed k] [CharZero k] (g : k[X]) (hd : 0 < g.natDegree) :
    {c : k | fiberCard g c ≠ g.natDegree}.Finite ∧ pushforwardEuler g = 1 := by
  apply tame' g (Nat.cast_ne_zero.2 hd.ne')
  intro z
  apply Nat.cast_ne_zero.2
  apply Nat.pos_iff_ne_zero.1
  apply (rootMultiplicity_pos (sub_C_ne_zero g _ hd.ne')).2
  rw [IsRoot.def, eval_sub, eval_C, sub_self]

theorem artin_schreier [IsAlgClosed k] (p : ℕ) [CharP k p] (hp : p.Prime) :
    (∀ c : k, fiberCard (X ^ p - X : k[X]) c = p) ∧ pushforwardEuler (X ^ p - X : k[X]) = p := by
  have hdeg : (X ^ p - X : k[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow, natDegree_X]
    exact hp.one_lt
  have hfib : ∀ c : k, fiberCard (X ^ p - X : k[X]) c = p := by
    intro c
    have hq : (X ^ p - X : k[X]) - C c ≠ 0 := sub_C_ne_zero _ c (by rw [hdeg]; exact hp.ne_zero)
    have hder : derivative ((X ^ p - X : k[X]) - C c) = -1 := by
      rw [derivative_sub, derivative_sub, derivative_C, derivative_X_pow, derivative_X,
        CharP.cast_eq_zero k p]
      simp
    have hsep : ((X ^ p - X : k[X]) - C c).Separable := by
      rw [separable_def, hder]
      exact isCoprime_one_right.neg_right
    rw [fiberCard_eq _ c hq, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_sub_C, hdeg]
  refine ⟨hfib, ?_⟩
  unfold pushforwardEuler
  simp [hdeg, hfib]

end OMA.P135983

open OMA.P135983 in
theorem OMA.solution : type_of% @OMA.S_mo_135983.main := by
  classical
  exact ⟨fun k _ _ g hd hm => tame' g hd hm, fun k _ _ _ g hd => char0 g hd,
    fun p k _ _ _ hp => artin_schreier p hp⟩
