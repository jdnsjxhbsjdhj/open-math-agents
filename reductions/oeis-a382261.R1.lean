import OMAStatements.S_oeis_a382261

-- Credit: @sunidhiashtekar. The following infimum argument is due to @ryouiki,
-- who checked it on the A382261 research desk.
namespace OMA.R_oeis_a382261_R1
open OMA.S_oeis_a382261 Set

theorem exists_floor_rpow_eq_at_sInf {S : Set ℝ} (hne : S.Nonempty)
    (hS : (0 : ℝ) ∈ lowerBounds S) {e : ℝ} (he : 0 ≤ e) :
    ∃ x ∈ S, ⌊x ^ e⌋₊ = ⌊(sInf S) ^ e⌋₊ := by
  let a := sInf S
  have ha : 0 ≤ a := le_csInf hne hS
  let U := {y : ℝ | y ^ e < (⌊a ^ e⌋₊ : ℝ) + 1}
  have hU : IsOpen U := isOpen_lt (Real.continuous_rpow_const he) continuous_const
  have haU : a ∈ U := Nat.lt_floor_add_one (a ^ e)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a haU
  obtain ⟨x, hx, hxε⟩ := exists_lt_of_csInf_lt hne (show sInf S < a + ε by
    change a < a + ε
    linarith)
  have hax : a ≤ x := csInf_le ⟨0, hS⟩ hx
  have hxball : x ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hax)]
    linarith
  refine ⟨x, hx, (Nat.floor_eq_iff (Real.rpow_nonneg (ha.trans hax) e)).mpr ⟨?_, hball hxball⟩⟩
  exact (Nat.floor_le (Real.rpow_nonneg ha e)).trans (Real.rpow_le_rpow ha hax he)

theorem isLeast_generators_sInf (hne : ({x : ℝ | IsPrimeGenerator x} : Set ℝ).Nonempty) :
    IsLeast {x : ℝ | IsPrimeGenerator x} (sInf {x : ℝ | IsPrimeGenerator x}) := by
  have hS : (1 : ℝ) ∈ lowerBounds {x : ℝ | IsPrimeGenerator x} := by
    intro x hx
    by_contra! h
    have hp := (hx.2 1 (by decide)).two_le
    change 2 ≤ ⌊x ^ (Real.goldenRatio ^ 1)⌋₊ at hp
    have hpow := Real.rpow_le_one hx.1.le h.le (pow_nonneg Real.goldenRatio_pos.le 1)
    have hfl := Nat.floor_le (Real.rpow_nonneg hx.1.le (Real.goldenRatio ^ 1))
    have hl : (2 : ℝ) ≤ (⌊x ^ (Real.goldenRatio ^ 1)⌋₊ : ℝ) := by exact_mod_cast hp
    linarith
  have hS0 : (0 : ℝ) ∈ lowerBounds {x : ℝ | IsPrimeGenerator x} :=
    fun _ hx => le_trans zero_le_one (hS hx)
  refine ⟨⟨lt_of_lt_of_le zero_lt_one (le_csInf hne hS), ?_⟩,
    fun _ hx => csInf_le ⟨1, hS⟩ hx⟩
  intro k hk
  obtain ⟨x, hx, hfloor⟩ := exists_floor_rpow_eq_at_sInf
    hne hS0 (pow_nonneg Real.goldenRatio_pos.le k)
  change (⌊(sInf {x : ℝ | IsPrimeGenerator x}) ^ (Real.goldenRatio ^ k)⌋₊).Prime
  rw [← hfloor]
  exact hx.2 k hk

private theorem phi_pos : 0 < phi := Real.goldenRatio_pos

private theorem window_bounds {n p : ℕ} {x : ℝ} (hx : x ∈ (Icc ((p : ℝ) ^ (phi ^ n)⁻¹) (((p : ℝ) + 1) ^ (phi ^ n)⁻¹))) :
    0 ≤ x ∧ (p : ℝ) ≤ x ^ (phi ^ n) ∧ x ^ (phi ^ n) ≤ p + 1 := by
  have hx0 := (Real.rpow_nonneg (Nat.cast_nonneg p) ((phi ^ n)⁻¹)).trans hx.1
  exact ⟨hx0, (Real.rpow_inv_le_iff_of_pos (by positivity) hx0 (pow_pos phi_pos n)).mp hx.1,
    (Real.le_rpow_inv_iff_of_pos hx0 (by positivity) (pow_pos phi_pos n)).mp hx.2⟩

private theorem child_bounds {n p q : ℕ} {x : ℝ} (h : ((p : ℝ) ^ phi ≤ q ∧ (q : ℝ) + 1 < ((p : ℝ) + 1) ^ phi))
    (hx : x ∈ (Icc ((q : ℝ) ^ (phi ^ (n+1))⁻¹) (((q : ℝ) + 1) ^ (phi ^ (n+1))⁻¹))) :
    x ∈ (Icc ((p : ℝ) ^ (phi ^ n)⁻¹) (((p : ℝ) + 1) ^ (phi ^ n)⁻¹)) ∧ x ^ (phi ^ n) < (p : ℝ) + 1 := by
  obtain ⟨hx0, hlo, hhi⟩ := window_bounds hx
  have hpow : x ^ (phi ^ (n+1)) = (x ^ (phi ^ n)) ^ phi := by
    rw [pow_succ, Real.rpow_mul hx0]
  rw [hpow] at hlo hhi
  have hn := Real.rpow_nonneg hx0 (phi ^ n)
  have hlower := (Real.rpow_le_rpow_iff (Nat.cast_nonneg p) hn phi_pos).mp (h.1.trans hlo)
  have hupper := (Real.rpow_lt_rpow_iff hn (by positivity) phi_pos).mp (hhi.trans_lt h.2)
  exact ⟨⟨(Real.rpow_inv_le_iff_of_pos (by positivity) hx0 (pow_pos phi_pos n)).mpr hlower,
    (Real.le_rpow_inv_iff_of_pos hx0 (by positivity) (pow_pos phi_pos n)).mpr hupper.le⟩, hupper⟩

private theorem generator_of_generations (s : ℕ → Finset ℕ)
    (hs : ∀ n, (s n).Nonempty) (hp : ∀ n p, p ∈ s n → Nat.Prime p)
    (hstep : ∀ n q, q ∈ s (n+1) → ∃ p ∈ s n, ((p : ℝ) ^ phi ≤ q ∧ (q : ℝ) + 1 < ((p : ℝ) + 1) ^ phi)) :
    ({x : ℝ | IsPrimeGenerator x} : Set ℝ).Nonempty := by
  let G (n : ℕ) : Set ℝ := ⋃ p ∈ s n, (Icc ((p : ℝ) ^ (phi ^ n)⁻¹) (((p : ℝ) + 1) ^ (phi ^ n)⁻¹))
  have hcompact : ∀ n, IsCompact (G n) := fun n =>
    (s n).isCompact_biUnion (fun _ _ => isCompact_Icc)
  have hnest (n : ℕ) : G (n+1) ⊆ G n := by
    intro x hx
    obtain ⟨q, hq, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨p, hmem, hchild⟩ := hstep n q hq
    exact mem_iUnion₂.mpr ⟨p, hmem, (child_bounds hchild hx).1⟩
  have hne (n : ℕ) : (G n).Nonempty := by
    obtain ⟨p, hmem⟩ := hs n
    exact ⟨_, mem_iUnion₂.mpr ⟨p, hmem, le_rfl,
      Real.rpow_le_rpow (Nat.cast_nonneg p) (by linarith) (inv_nonneg.mpr (pow_pos phi_pos n).le)⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed G hnest hne
    (hcompact 0) (fun n => (hcompact n).isClosed)
  have hfloor (n : ℕ) : Nat.Prime ⌊x ^ (phi ^ n)⌋₊ := by
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (mem_iInter.mp hx (n+1))
    obtain ⟨p, hmem, hchild⟩ := hstep n q hq
    obtain ⟨hxwin, hlt⟩ := child_bounds hchild hxq
    obtain ⟨hn, hlo, _⟩ := window_bounds hxwin
    rw [(Nat.floor_eq_iff (Real.rpow_nonneg hn _)).mpr ⟨hlo, hlt⟩]
    exact hp n p hmem
  have hx0 := hfloor 0
  simp only [pow_zero, Real.rpow_one] at hx0
  have hxpos : 0 < x := by
    by_contra! h
    rw [Nat.floor_of_nonpos h] at hx0
    exact Nat.not_prime_zero hx0
  exact ⟨x, hxpos, fun n _ => hfloor n⟩

/-- A weak consequence of the Chebyshev estimates. -/
def H1 : Prop := ∀ T : ℝ, ∃ X ≥ T, ∃ s : Finset ℕ,
  s.Nonempty ∧ X ^ (9/10 : ℝ) ≤ s.card ∧
    ∀ p ∈ s, Nat.Prime p ∧ X ≤ p ∧ (p : ℝ) ≤ 4*X

/-- Many prime parents in one band produce enough distinct children in another.
Matomäki's exceptional-interval bound controls the parents with few children. -/
def H2 : Prop :=
  let dense := fun (X : ℝ) (s : Finset ℕ) => s.Nonempty ∧ X ^ (9/10 : ℝ) ≤ s.card ∧
    ∀ p ∈ s, Nat.Prime p ∧ X ≤ p ∧ (p : ℝ) ≤ 4*X
  ∃ T : ℝ, ∀ X ≥ T, ∀ s, dense X s → ∃ Y ≥ X, ∃ t, dense Y t ∧
    ∀ q ∈ t, ∃ p ∈ s, (p : ℝ) ^ phi ≤ q ∧ (q : ℝ) + 1 < ((p : ℝ) + 1) ^ phi

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a382261.main := by
  intro h₁ h₂
  let dense := fun (X : ℝ) (s : Finset ℕ) => s.Nonempty ∧ X ^ (9/10 : ℝ) ≤ s.card ∧
    ∀ p ∈ s, Nat.Prime p ∧ X ≤ p ∧ (p : ℝ) ≤ 4*X
  classical
  obtain ⟨T, hT⟩ := h₂
  let Band := {a : ℝ × Finset ℕ // T ≤ a.1 ∧ dense a.1 a.2}
  obtain ⟨X, hX, s, hs⟩ := h₁ T
  let start : Band := ⟨(X,s), hX, hs⟩
  have step (a : Band) : ∃ b : Band, ∀ q ∈ b.val.2, ∃ p ∈ a.val.2, ((p : ℝ) ^ phi ≤ q ∧ (q : ℝ) + 1 < ((p : ℝ) + 1) ^ phi) := by
    obtain ⟨Y, hY, t, ht, hpar⟩ := hT a.val.1 a.property.1 a.val.2 a.property.2
    exact ⟨⟨(Y,t), a.property.1.trans hY, ht⟩, hpar⟩
  let seq : ℕ → Band := Nat.rec start (fun _ a => (step a).choose)
  refine ⟨_, isLeast_generators_sInf ?_⟩
  exact generator_of_generations (fun n => (seq n).val.2)
    (fun n => (seq n).property.2.1) (fun n p hp => ((seq n).property.2.2.2 p hp).1)
    (fun n => (step (seq n)).choose_spec)

end OMA.R_oeis_a382261_R1
