import OMAReductions.R_oeis_a254670_R1

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373899
-- Applegate et al., The Yellowstone Permutation, Theorem 1.
-- Shortening by @JasonZhu314. A minimum on a tail supplies two consecutive
-- applications of the greedy bound, without transferring frequency between primes.

open OMA.S_oeis_a254670 OMA.R_oeis_a254670_R1 Filter

private def occurs (x : ℕ) := ∃ i : ℕ, 1 ≤ i ∧ yellowstone i = x

private lemma escapes (B : ℕ) : ∃ N : ℕ, ∀ i ≥ N, B < yellowstone i := by
  have h : Function.Injective (fun i => yellowstone (i+1)) :=
    fun _ _ e => Nat.succ.inj (yellowstone_inj (by omega) (by omega) e)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h.nat_tendsto_atTop.eventually (eventually_gt_atTop B))
  refine ⟨N+1, fun i hi => ?_⟩
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using hN (i-1) (by omega)

private lemma greedy {i x : ℕ} (hi : 2 ≤ i) (hx : 0 < x) (miss : ¬ occurs x)
    (hc : x.Coprime (yellowstone (i+1))) (hd : ¬ x.Coprime (yellowstone i)) :
    yellowstone (i+2) ≤ x := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n+2 := ⟨i-2, by omega⟩
  apply yellowstone_greedy (n := n)
  refine ⟨hx, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨j, hj, _, e⟩ := mem_reversedPrefix.mp h
    exact miss ⟨j, hj, e⟩
  · rw [reversedPrefix_getD_one]
    exact lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ hx) (Ne.symm hd)
  · rw [reversedPrefix_getD_zero]
    exact hc

private lemma hits {p : ℕ} (hp : p.Prime) (N : ℕ) : ∃ i ≥ N, p ∣ yellowstone i := by
  by_contra! avoid
  let B := (reversedPrefix N).sum
  let M := p^(B+1)
  have big : B < M := (Nat.lt_succ_self B).trans
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _))
  -- No multiple of M can occur. Before N it is too large, afterwards p is absent.
  have bound (i d : ℕ) (hi : max N 2 ≤ i) (hd : 1 < d) (div : d ∣ yellowstone i) :
      yellowstone (i+2) ≤ d*M := by
    have hx : 0 < d*M := Nat.mul_pos (by omega) (by omega)
    apply greedy (by omega) hx
    · rintro ⟨j, hj, e⟩
      by_cases hjN : N ≤ j
      · apply avoid j hjN
        rw [e]
        exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega : B+1 ≠ 0)) _
      · have le : d*M ≤ B := List.le_sum_of_mem (mem_reversedPrefix.mpr
          ⟨j, hj, by omega, e⟩)
        exact big.not_ge ((Nat.le_mul_of_pos_left M (by omega : 0 < d)).trans le)
    · exact Nat.coprime_mul_iff_left.mpr
        ⟨(yellowstone_coprime_succ (i := i) (by omega)).symm.of_dvd_left div,
         (hp.coprime_iff_not_dvd.mpr (avoid (i+1) (by omega))).pow_left _⟩
    · exact Nat.not_coprime_of_dvd_of_dvd hd (dvd_mul_right d M) div
  obtain ⟨L, hL⟩ := escapes (M*M)
  let S := {x | ∃ i ≥ max L (max N 2), yellowstone i = x}
  obtain ⟨i, hi, e⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_, _, le_rfl, rfl⟩)
  have rise : yellowstone i < yellowstone (i+2) := by
    refine lt_of_le_of_ne ?_ (yellowstone_distinct (by omega) (by omega))
    rw [e]
    exact Nat.sInf_le (s := S) ⟨i+2, by omega, rfl⟩
  let g := Nat.gcd (yellowstone (i+2)) (yellowstone i)
  have hg : 1 < g := yellowstone_gcd_add_two (by omega)
  have di : g ∣ yellowstone i := Nat.gcd_dvd_right _ _
  obtain ⟨u, hu⟩ : g ∣ yellowstone (i+2) := Nat.gcd_dvd_left _ _
  have gu := Nat.le_of_dvd (yellowstone_pos (i := i) (by omega)) di
  have hu1 : 1 < u := by
    by_contra! h
    have := Nat.mul_le_mul_left g h
    omega
  have huM : u ≤ M := Nat.le_of_mul_le_mul_left
    (hu ▸ bound i g (by omega) hg di) (by omega : 0 < g)
  have next := bound (i+2) u (by omega) hu1 (hu.symm ▸ dvd_mul_left u g)
  exact (hL (i+2+2) (by omega)).not_ge (next.trans (Nat.mul_le_mul_right _ huM))

private lemma prime_occurs {p : ℕ} (hp : p.Prime) : occurs p := by
  by_contra miss
  obtain ⟨N, hN⟩ := escapes p
  obtain ⟨i, hi, h⟩ := hits hp (max N 2)
  have hc := (yellowstone_coprime_succ (i := i) (by omega)).symm.of_dvd_left h
  exact (hN (i+2) (by omega)).not_ge
    (greedy (by omega) hp.pos miss hc (hp.dvd_iff_not_coprime.mp h))

theorem OMA.solution : OMA.R_oeis_a254670_R1.H1 := by
  intro m hm
  change occurs m
  by_cases e : m = 1
  · exact ⟨1, le_rfl, yellowstone_first.1.trans e.symm⟩
  by_contra miss
  obtain ⟨p, pp, hp⟩ := Nat.exists_prime_and_dvd e
  obtain ⟨N, hN⟩ := escapes m
  obtain ⟨i, hi, hpi⟩ := hits pp (max N 2)
  -- A missing m would share a factor with every term after this hit.
  have tail (j : ℕ) (hj : i ≤ j) : ¬ m.Coprime (yellowstone j) := by
    induction hj with
    | refl => exact Nat.not_coprime_of_dvd_of_dvd pp.one_lt hp hpi
    | @step j hj ih =>
      have lower : max N 2 ≤ j := hi.trans hj
      exact fun hc => (hN (j+2) (by omega)).not_ge (greedy (by omega) hm miss hc ih)
  obtain ⟨q, hq, qq⟩ := Nat.exists_infinite_primes (max m (reversedPrefix i).sum + 1)
  obtain ⟨j, hj, he⟩ := prime_occurs qq
  have hij : i ≤ j := by
    by_contra! h
    have : q ≤ (reversedPrefix i).sum :=
      List.le_sum_of_mem (mem_reversedPrefix.mpr ⟨j, hj, by omega, he⟩)
    omega
  apply tail j hij
  rw [he]
  exact (Nat.coprime_of_lt_prime (by omega) (by omega : m < q) qq).symm
