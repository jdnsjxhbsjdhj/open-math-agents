import OMAReductions.R_Erdos323_erdos_323_parts_i_R1_H2_R1

namespace OMA.R_Erdos323_erdos_323_parts_i_R1_H2_R1_H1_R1

open Filter Asymptotics Finset

/-- Only equations with no cancellable terms, in a box of side m.
The exponent loss is measured against the volume of the full k-dimensional box. -/
def H1 : Prop :=
  let box (s m : ℕ) := Fintype.piFinset fun _ : Fin s => Icc 1 m
  let collisions (k s m : ℕ) :=
    (box s m ×ˢ box s m).filter fun p => ∑ i, p.1 i ^ k = ∑ i, p.2 i ^ k
  let disjointCount (k s m : ℕ) :=
    ((collisions k s m).filter fun p => ∀ i j, p.1 i ≠ p.2 j).card
  ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ s : ℕ, s ≤ k →
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      (disjointCount k s m : ℝ) ≤ C * m ^ s * ((m : ℝ) ^ k) ^ ε

/-- Elementary deletion bound. Choose a matching position on each side and
the common value, then delete the two entries. Overcounting is harmless. -/
def H2 : Prop :=
  let box (s m : ℕ) := Fintype.piFinset fun _ : Fin s => Icc 1 m
  let collisions (k s m : ℕ) :=
    (box s m ×ˢ box s m).filter fun p => ∑ i, p.1 i ^ k = ∑ i, p.2 i ^ k
  let disjointCount (k s m : ℕ) :=
    ((collisions k s m).filter fun p => ∀ i j, p.1 i ≠ p.2 j).card
  ∀ k s m : ℕ, (collisions k (s+1) m).card ≤ disjointCount k (s+1) m +
    (s+1)^2 * m * (collisions k s m).card

lemma bound (h : H1) (d : H2) (k : ℕ) (hk : 3 ≤ k) (ε : ℝ) (he : 0 < ε)
    (s : ℕ) (hs : s ≤ k) :
  let box (s m : ℕ) := Fintype.piFinset fun _ : Fin s => Icc 1 m
  let collisions (k s m : ℕ) :=
    (box s m ×ˢ box s m).filter fun p => ∑ i, p.1 i ^ k = ∑ i, p.2 i ^ k
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      ((collisions k s m).card : ℝ) ≤ C * m ^ s * ((m : ℝ) ^ k) ^ ε := by
  intro box collisions
  unfold H1 at h
  unfold H2 at d
  dsimp only at h d
  induction s with
  | zero =>
    obtain ⟨C, hC⟩ := h k hk ε he 0 hs
    refine ⟨C, fun m hm => ?_⟩
    simpa [collisions, box] using hC m hm
  | succ s ih =>
    obtain ⟨A, hA⟩ := ih (by omega)
    obtain ⟨B, hB⟩ := h k hk ε he (s+1) hs
    refine ⟨B + (s+1 : ℝ)^2 * A, fun m hm => ?_⟩
    have hd := Nat.cast_le (α := ℝ) |>.mpr (d k s m)
    push_cast at hd
    refine hd.trans ((add_le_add (hB m hm)
      (mul_le_mul_of_nonneg_left (hA m hm) (by positivity))).trans_eq ?_)
    ring

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_i_R1_H2_R1.H1 := by
  intro h d k hk ε he
  let box (s m : ℕ) := Fintype.piFinset fun _ : Fin s => Icc 1 m
  let collisions (k s m : ℕ) :=
    (box s m ×ˢ box s m).filter fun p => ∑ i, p.1 i ^ k = ∑ i, p.2 i ^ k
  obtain ⟨C, hC⟩ := bound h d k hk ε he k le_rfl
  refine IsBigO.of_bound |C| ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  let m := Nat.findGreatest (fun t => t ^ k ≤ N) N
  have hm : 1 ≤ m := Nat.le_findGreatest (P := fun t => t ^ k ≤ N) hN (by simpa)
  have hp : m ^ k ≤ N :=
    Nat.findGreatest_spec (P := fun t => t ^ k ≤ N) hN (by simpa)
  let T := (box k N).filter fun v => ∑ i, v i ^ k ≤ N
  let f := fun v : Fin k → ℕ => ∑ i, v i ^ k
  have sub : T ⊆ box k m := by
    intro v hv
    obtain ⟨hv, ht⟩ := mem_filter.mp hv
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨hi, hi'⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp hv i)
    exact mem_Icc.mpr ⟨hi, Nat.le_findGreatest (P := fun t => t ^ k ≤ N) hi'
      ((single_le_sum (f := fun j => v j ^ k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ht)⟩
  have count : (∑ l ∈ Icc 1 N, (T.filter fun v => f v = l).card ^ 2) ≤
      (collisions k k m).card := by
    calc
      _ ≤ ∑ l ∈ Icc 1 N, ((collisions k k m).filter fun p => f p.1 = l).card := by
        apply sum_le_sum
        intro l _
        rw [sq, ← card_product]
        apply card_le_card
        intro p hp'
        obtain ⟨ha, hb⟩ := mem_product.mp hp'
        obtain ⟨ha, ea⟩ := mem_filter.mp ha
        obtain ⟨hb, eb⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨sub ha, sub hb⟩,
          ea.trans eb.symm⟩, ea⟩
      _ ≤ _ := by
        simp only [card_filter]
        rw [sum_comm]
        refine (sum_le_sum (g := fun _ => 1) ?_).trans_eq (by simp)
        intro p _
        rw [sum_ite_eq]
        split <;> simp
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hp' : (m : ℝ)^k ≤ N := by exact_mod_cast hp
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Real.rpow_add hn, Real.rpow_one, ← mul_assoc]
  refine (Nat.cast_le.mpr count).trans ((hC m hm).trans ?_)
  exact mul_le_mul (mul_le_mul (le_abs_self C) hp' (by positivity) (abs_nonneg _))
    (Real.rpow_le_rpow (by positivity) hp' he.le) (by positivity) (by positivity)

end OMA.R_Erdos323_erdos_323_parts_i_R1_H2_R1_H1_R1
