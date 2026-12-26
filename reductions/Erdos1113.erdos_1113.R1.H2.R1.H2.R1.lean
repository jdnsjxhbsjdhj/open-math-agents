import OMAReductions.R_Erdos1113_erdos_1113_R1_H2_R1

namespace OMA.R_Erdos1113_erdos_1113_R1_H2_R1_H2_R1

private def a : ℕ := 44745755 ^ 4 * 2 ^ 214
private def M : ℕ :=
  28175030690878621283 * 1510812110108891689109077 * 2857168592362399043023

private noncomputable def period (m p : ℕ) := orderOf ((16 : ZMod p) ^ m)

/-- A finite covering by sets spaced by multiples of d has total density bound
at least one. This follows by counting in a common multiple of the periods. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (d : ℕ → ℕ) (E : ℕ → ℕ → Prop),
    (∀ p ∈ S, 0 < d p) →
    (∀ p ∈ S, ∀ i j : ℕ, i ≤ j → E p i → E p j → d p ∣ j - i) →
    (∀ i : ℕ, ∃ p ∈ S, E p i) →
    1 ≤ ∑ p ∈ S, (1 : ℚ) / d p

/-- Only primes for which the negative seed belongs to the group of
d-th roots of unity contribute to the reciprocal order estimate. -/
def H2 : Prop :=
  ∀ B m : ℕ, m.Coprime M →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ B ∧
      ¬ (orderOf (16 : ZMod p)).Coprime M) →
    (∀ p ∈ S, 0 < period m p ∧ (-(a : ZMod p)) ^ period m p = 1) →
    (∑ p ∈ S, (1 : ℚ) / period m p) < 1

theorem main : H1 → H2 → OMA.R_Erdos1113_erdos_1113_R1_H2_R1.H2 := by
  intro cover bound B m hm
  classical
  let E := fun (p i : ℕ) => (-(a : ZMod p)) * ((16 : ZMod p) ^ m) ^ (i+1) = 1
  let S := (Finset.range (B+1)).filter fun p =>
    p.Prime ∧ ¬ (orderOf (16 : ZMod p)).Coprime M
  let T := S.filter fun p => ∃ i : ℕ, E p i
  have good : ∀ p ∈ T, p.Prime ∧ p ≤ B ∧ ¬ (orderOf (16 : ZMod p)).Coprime M := by
    intro p hp
    obtain ⟨h, hpr, hn⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    exact ⟨hpr, Nat.le_of_lt_succ (Finset.mem_range.mp h), hn⟩
  have active : ∀ p ∈ T, 0 < period m p ∧ (-(a : ZMod p)) ^ period m p = 1 := by
    intro p hp
    letI : Fact p.Prime := ⟨(good p hp).1⟩
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hp).2
    unfold E at hi
    have hu := (IsUnit.of_mul_eq_one _ (show ((16 : ZMod p) ^ m) ^ (i+1) * (-(a : ZMod p)) = 1 by rw [mul_comm, hi]))
    have hx := (isUnit_pow_iff (Nat.succ_ne_zero i)).mp hu
    refine ⟨hx.isOfFinOrder.orderOf_pos, ?_⟩
    have h := congrArg (fun z : ZMod p => z ^ period m p) hi
    dsimp only [period] at h ⊢
    rw [mul_pow, pow_right_comm ((16 : ZMod p) ^ m), pow_orderOf_eq_one,
      one_pow, mul_one, one_pow] at h
    exact h
  apply Classical.byContradiction
  intro h
  push Not at h
  apply (bound B m hm T good active).not_ge
  apply cover T (period m) E (fun p hp => (active p hp).1)
  · intro p _ i j hij hi hj
    unfold E at hi hj
    apply orderOf_dvd_of_pow_eq_one
    calc
      _ = ((-(a : ZMod p)) * ((16 : ZMod p) ^ m) ^ (i+1)) *
          ((16 : ZMod p) ^ m) ^ (j-i) := by rw [hi, one_mul]
      _ = 1 := by rw [mul_assoc, ← pow_add, show i+1+(j-i) = j+1 by omega, hj]
  · intro i
    obtain ⟨p, hp, hB, hn, hd⟩ := h (i+1)
    have hz : ((a * 16 ^ (m * (i+1)) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    have he : E p i := by
      unfold E
      rw [neg_mul, ← pow_mul, eq_neg_of_add_eq_zero_left hz, neg_neg]
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hB), hp, hn⟩, i, he⟩, he⟩

end OMA.R_Erdos1113_erdos_1113_R1_H2_R1_H2_R1
