import OMAReductions.R_Erdos470_erdos_470_parts_i_R1_H2_R1

/-! Sieve both translates up to t. The remaining composite terms must
have a factor in (t, 2t]. Separate a quantitative lower bound for the
first sieve from a relative upper bound for losses in the second. -/
namespace OMA.R_Erdos470_erdos_470_parts_i_R1_H2_R1_H2_R2

def H1 : Prop := ∀ t n : ℕ, 0 < n → n < (2*t+1)^2 →
  2*t < n.minFac → n.Prime

def H2 : Prop := ∀ t : ℕ, 507 < t → Odd t →
  let center : ℕ := 2 * (2*t^2-1)
  let survivors : Finset ℕ :=
    (Finset.Ico 1 (2*t)).filter fun j =>
      j^2 < 2*t^2-1-j ∧ t < (center-j).minFac ∧ t < (center+j).minFac
  t ≤ 8 * survivors.card * (Nat.log 2 t)^2

def H3 : Prop := ∀ t : ℕ, 507 < t → Odd t →
  let center : ℕ := 2 * (2*t^2-1)
  let survivors : Finset ℕ :=
    (Finset.Ico 1 (2*t)).filter fun j =>
      j^2 < 2*t^2-1-j ∧ t < (center-j).minFac ∧ t < (center+j).minFac
  let losses : Finset ℕ :=
    (survivors).filter fun j =>
      (center-j).minFac ≤ 2*t ∨ (center+j).minFac ≤ 2*t
  6 * losses.card ≤ 5 * survivors.card

theorem factor_bound : H1 := by
  intro t n hn hlt hf
  by_contra h
  exact (Nat.not_le_of_lt hlt) ((Nat.pow_le_pow_left hf 2).trans
    (Nat.minFac_sq_le_self hn h))

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_parts_i_R1_H2_R1.H2 := by
  intro prime lower upper t ht ho
  let center : ℕ := 2 * (2*t^2-1)
  let survivors : Finset ℕ :=
    (Finset.Ico 1 (2*t)).filter fun j =>
      j^2 < 2*t^2-1-j ∧ t < (center-j).minFac ∧ t < (center+j).minFac
  let losses : Finset ℕ :=
    (survivors).filter fun j =>
      (center-j).minFac ≤ 2*t ∨ (center+j).minFac ≤ 2*t
  have hl : t ≤ 8 * survivors.card * (Nat.log 2 t)^2 := lower t ht ho
  have hu : 6 * losses.card ≤ 5 * survivors.card := upper t ht ho
  have hpos : survivors.card ≠ 0 := by
    intro hz
    simp [hz] at hl
    omega
  obtain ⟨j, hj, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show losses.card < survivors.card by omega)
  have hgood := (Finset.mem_filter.mp hj).2
  have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
  simp only [losses, Finset.mem_filter, hj, true_and, not_or, not_le] at hn
  have hc : center = 4*t^2-2 := by unfold center; omega
  have hsq : (2*t+1)^2 = 4*t^2+4*t+1 := by ring
  have hbig : t ≤ t^2 := by nlinarith
  refine ⟨j, hi.1, hgood.1, ?_, ?_⟩
  · exact prime t (center-j) (by omega) (by omega) hn.1
  · exact prime t (center+j) (by omega) (by omega) hn.2

end OMA.R_Erdos470_erdos_470_parts_i_R1_H2_R1_H2_R2
