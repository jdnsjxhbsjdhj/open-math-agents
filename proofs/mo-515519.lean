import OMAStatements.S_mo_515519

open OMA.S_mo_515519

private theorem sumNat_add (f g : Nat → Nat) (n : Nat) :
    sumNat (fun i => f i + g i) n = sumNat f n + sumNat g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, ih]
    omega

private theorem sumNat_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumNat (fun i => c * f i) n = c * sumNat f n := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat, ih, Nat.mul_add]

private theorem two_mul_sumNat_id (n : Nat) :
    2 * sumNat id n = n * (n - 1) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat, id, Nat.mul_add]
    rw [ih]
    cases n with
    | zero => simp
    | succ m =>
      have h1 : m + 1 + 1 - 1 = m + 1 := by omega
      have h2 : m + 1 - 1 = m := by omega
      rw [h1, h2]
      calc (m + 1) * m + 2 * (m + 1)
          = (m + 1) * m + (m + 1) * 2 := by rw [Nat.mul_comm 2 (m + 1)]
        _ = (m + 1) * (m + 2) := by rw [← Nat.mul_add]
        _ = (m + 2) * (m + 1) := by rw [Nat.mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_515519.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n σ hσ
    calc sumNat (fun i => 5 * (i + σ i)) n
        = 5 * sumNat (fun i => i + σ i) n := sumNat_mul_left 5 (fun i => i + σ i) n
      _ = 5 * (sumNat id n + sumNat σ n) := by
          congr 1
          exact sumNat_add id σ n
      _ = 5 * (2 * sumNat id n) := by rw [hσ]; omega
      _ = 5 * (n * (n - 1)) := by rw [two_mul_sumNat_id n]
      _ = 5 * n * (n - 1) := by rw [Nat.mul_assoc]
  · intro a D p q _ hne hlt
    have h0 : p * D - q * a = 0 := by
      have : (p * D - q * a).natAbs = 0 := by omega
      exact Int.natAbs_eq_zero.mp this
    exact hne (Int.sub_eq_zero.mp h0)
  · intro a D _ p q hne
    have h0 : p * D - q * a ≠ 0 := fun h => hne (Int.sub_eq_zero.mp h)
    have hpos : 1 ≤ (p * D - q * a).natAbs := Int.natAbs_pos.mpr h0
    exact Int.ofNat_le.mpr hpos
