import OMAStatements.S_mo_370185

open OMA.S_mo_370185 MeasureTheory

lemma dense_D (k : ℕ) : IsDenseSet (D k) := by
  intro p
  obtain ⟨N, hN⟩ := p.2.bddAbove
  set n := N + 1 with hn
  let q : ℕ → Option Bool := fun i => if n ≤ i ∧ i ≤ 2 * n + k then some false else p.1 i
  have hq : {i | q i ≠ none}.Finite := by
    apply (p.2.union (Set.finite_Icc n (2 * n + k))).subset
    intro i hi
    by_cases h : n ≤ i ∧ i ≤ 2 * n + k
    · exact Or.inr h
    · left
      simpa only [q, Set.mem_setOf_eq, if_neg h] using hi
  refine ⟨⟨q, hq⟩, ⟨n, fun i h1 h2 => ?_⟩, fun i b hb => ?_⟩
  · exact if_pos ⟨h1, h2⟩
  · have hi : i ≤ N := hN (show p.1 i ≠ none by rw [hb]; exact Option.some_ne_none b)
    have : ¬ (n ≤ i ∧ i ≤ 2 * n + k) := by omega
    show q i = some b
    simp only [q, if_neg this, hb]

lemma cyl_measure (s : Finset ℕ) :
    fairCoin (Set.pi (s : Set ℕ) (fun _ => {false})) = (2⁻¹ : ENNReal) ^ s.card := by
  unfold fairCoin
  rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.singleton false)]
  have : (PMF.uniformOfFintype Bool).toMeasure {false} = 2⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton false)]
    simp
  simp [this]

lemma meas_D (k : ℕ) :
    fairCoin {f | (D k ∩ filterOf f).Nonempty} ≤ (2⁻¹ : ENNReal) ^ k := by
  have hsub : {f : ℕ → Bool | (D k ∩ filterOf f).Nonempty} ⊆
      ⋃ n : ℕ, Set.pi ((Finset.Icc n (2 * n + k) : Finset ℕ) : Set ℕ) (fun _ => {false}) := by
    rintro f ⟨p, ⟨n, hn⟩, hf⟩
    refine Set.mem_iUnion.2 ⟨n, fun i hi => ?_⟩
    rw [Finset.coe_Icc] at hi
    exact hf i false (hn i hi.1 hi.2)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (le_of_eq ?_))
  have h1 : ∀ n : ℕ, fairCoin (Set.pi ((Finset.Icc n (2 * n + k) : Finset ℕ) : Set ℕ)
      (fun _ => {false})) = (2⁻¹ : ENNReal) ^ (k + 1) * (2⁻¹ : ENNReal) ^ n := by
    intro n
    rw [cyl_measure, Nat.card_Icc, ← pow_add]
    congr 1
    omega
  rw [tsum_congr h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv, pow_succ, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

lemma null_generic (F : Set (Set Cond)) (hF : ∀ k, D k ∈ F) :
    fairCoin {f | Generic F f} = 0 := by
  have h : ∀ k : ℕ, fairCoin {f | Generic F f} ≤ (2⁻¹ : ENNReal) ^ k := by
    intro k
    refine (measure_mono ?_).trans (meas_D k)
    intro f hf
    exact hf (D k) (hF k) (dense_D k)
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (2⁻¹ : ENNReal)) ENNReal.one_half_lt_one
  exact le_antisymm (ge_of_tendsto' ht h) bot_le

lemma meets_open (E : Set Cond) : IsOpen {f : ℕ → Bool | (E ∩ filterOf f).Nonempty} := by
  have : {f : ℕ → Bool | (E ∩ filterOf f).Nonempty} = ⋃ p ∈ E, {f | p ∈ filterOf f} := by
    ext f
    simp [Set.Nonempty]
  rw [this]
  refine isOpen_biUnion (fun p _ => ?_)
  have h2 : {f : ℕ → Bool | p ∈ filterOf f} =
      Set.pi {n | p.1 n ≠ none} (fun n => {b | p.1 n = some b}) := by
    ext f
    constructor
    · intro hf n hn
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hn
      have := hf n b hb
      show p.1 n = some (f n)
      rw [this, hb]
    · intro hf n b hb
      have h3 : p.1 n = some (f n) := hf n (show p.1 n ≠ none by rw [hb]; exact Option.some_ne_none b)
      rw [hb] at h3
      exact (Option.some.inj h3).symm
  rw [h2]
  exact isOpen_set_pi p.2 (fun _ _ => isOpen_discrete _)

lemma meets_dense (E : Set Cond) (hE : IsDenseSet E) :
    Dense {f : ℕ → Bool | (E ∩ filterOf f).Nonempty} := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨x, hx⟩
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hV x hx
  let p : ℕ → Option Bool := fun n => if n ∈ I then some (x n) else none
  have hp : {n | p n ≠ none}.Finite := by
    apply I.finite_toSet.subset
    intro n hn
    by_contra h
    exact hn (if_neg h)
  obtain ⟨q, hqE, hq⟩ := hE ⟨p, hp⟩
  refine ⟨fun n => (q.1 n).getD false, hsub (fun n hn => ?_), q, hqE, fun n b hb => ?_⟩
  · have h1 : q.1 n = some (x n) := hq n (x n) (if_pos hn)
    show (q.1 n).getD false ∈ u n
    rw [h1]
    exact (hu n hn).2
  · show (q.1 n).getD false = b
    rw [hb]
    rfl

lemma comeager_generic (F : Set (Set Cond)) (hF : F.Countable) :
    {f | Generic F f} ∈ residual (ℕ → Bool) ∧ Dense {f | Generic F f} := by
  have h : {f | Generic F f} ∈ residual (ℕ → Bool) := by
    have : ∀ᶠ f in residual (ℕ → Bool), ∀ E ∈ F, IsDenseSet E → (E ∩ filterOf f).Nonempty := by
      rw [eventually_countable_ball hF]
      intro E _
      by_cases hE : IsDenseSet E
      · have : {f : ℕ → Bool | (E ∩ filterOf f).Nonempty} ∈ residual (ℕ → Bool) :=
          residual_of_dense_open (meets_open E) (meets_dense E hE)
        filter_upwards [this] with f hf _
        exact hf
      · exact Filter.Eventually.of_forall (fun _ h => absurd h hE)
    exact this
  exact ⟨h, dense_of_mem_residual h⟩

theorem OMA.solution : type_of% @OMA.S_mo_370185.main :=
  ⟨dense_D, meas_D, null_generic, comeager_generic⟩
