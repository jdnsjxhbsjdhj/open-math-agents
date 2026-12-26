import OMAStatements.S_mo_459853

open OMA.S_mo_459853 Polynomial Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_459853.main := by
  intro n x hx
  have mono : ∀ (a b : ℕ) (i j : Fin n), a ≤ b → Close x b i j → Close x a i j :=
    fun a b i j h c => dvd_trans (pow_dvd_pow X h) c
  have eqv : ∀ k, Equivalence (Close x k) := by
    intro k
    refine ⟨fun i => by simp [Close], fun {i j} h => ?_, fun {i j l} h h' => ?_⟩
    · unfold Close at h ⊢; rw [← dvd_neg, neg_sub]; exact h
    · unfold Close at h h' ⊢
      have := dvd_add h h'
      rwa [sub_add_sub_cancel] at this
  have sep : ∃ N, ∀ i j, Close x N i j → i = j := by
    refine ⟨(Finset.univ.sup fun p : Fin n × Fin n => (x p.1 - x p.2).natDegree) + 1, ?_⟩
    intro i j h
    apply hx
    by_contra ne
    have d := natDegree_le_of_dvd h (sub_ne_zero.2 ne)
    rw [natDegree_X_pow] at d
    have := Finset.le_sup (f := fun p : Fin n × Fin n => (x p.1 - x p.2).natDegree)
      (Finset.mem_univ (i, j))
    simp only at this
    omega
  have zero : ∀ i j, Close x 0 i j := fun i j => by simp [Close]
  have scr : ∀ k i j, Close x k i j → ((x i - x j).coeff k = 0 ↔ Close x (k + 1) i j) := by
    intro k i j h
    unfold Close at h ⊢
    rw [X_pow_dvd_iff] at h
    rw [X_pow_dvd_iff]
    constructor
    · intro hk d hd
      rcases Nat.lt_succ_iff_lt_or_eq.1 hd with l | rfl
      · exact h d l
      · exact hk
    · intro H; exact H k (Nat.lt_succ_self k)
  refine ⟨⟨eqv, zero, fun k i j h => mono k _ i j (Nat.le_succ k) h, sep⟩, ?_, ?_, ?_, ?_⟩
  · intro k b i j hi hj
    have hij : Close x k i j := (eqv k).trans ((eqv k).symm hi) hj
    rw [← scr k i j hij]
    unfold screen
    have : x i - x j = (x i - x b) - (x j - x b) := by ring
    rw [this, coeff_sub ((x i - x b)), sub_eq_zero]
  · intro k b c i
    unfold screen
    rw [← coeff_sub]; congr 1; ring
  · intro k b i h
    have hd : X ^ k ∣ x i - x b := (eqv k).symm h
    obtain ⟨q, hq⟩ := hd
    have val : screen x k b i = q.eval 0 := by
      unfold screen
      rw [hq, ← coeff_zero_eq_eval_zero]
      simpa using coeff_X_pow_mul q k 0
    rw [val]
    have c : Tendsto (fun t : ℂ => q.eval t) (𝓝[≠] 0) (𝓝 (q.eval 0)) :=
      (q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    refine c.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : t ^ k ≠ 0 := pow_ne_zero _ ht
    rw [hq, eval_mul, eval_pow, eval_X, mul_div_cancel_left₀ _ this]
  · intro S hS
    classical
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hS
    obtain ⟨N, hN⟩ := sep
    have ex : ∃ m, ∃ i ∈ S, ∃ j ∈ S, ¬ Close x m i j :=
      ⟨N, a, ha, b, hb, fun h => hab (hN _ _ h)⟩
    have m0 : Nat.find ex ≠ 0 := by
      intro h
      obtain ⟨i, _, j, _, c⟩ := Nat.find_spec ex
      rw [h] at c; exact c (zero i j)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero m0
    have all : ∀ i ∈ S, ∀ j ∈ S, Close x k i j := by
      intro i hi j hj
      by_contra c
      exact Nat.find_min ex (by omega : k < Nat.find ex) ⟨i, hi, j, hj, c⟩
    have split : ∃ i ∈ S, ∃ j ∈ S, ¬ Close x (k + 1) i j := by
      have := Nat.find_spec ex
      rwa [hk] at this
    refine ⟨k, ⟨all, split⟩, ?_⟩
    rintro m ⟨am, i, hi, j, hj, c⟩
    rcases lt_trichotomy m k with h | h | h
    · exact absurd (mono (m + 1) k i j h (all i hi j hj)) c
    · exact h
    · obtain ⟨i', hi', j', hj', c'⟩ := split
      exact absurd (mono (k + 1) m i' j' h (am i' hi' j' hj')) c'
