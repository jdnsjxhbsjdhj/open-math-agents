import OMAReductions.R_Erdos734_erdos_734_R3

/-!
# A uniform bound for weighted binomial coefficients

Credit: @zebramaster

Following the ratio argument suggested by @Ethant35 in the reduction,
use a symmetric quadratic weight with its maximum at the middle.
Squaring the central coefficient estimate avoids real square roots.
-/

private theorem evenCentreBound (n : ℕ) :
    (2*n+1) * n.centralBinom ^ 2 ≤ 4 ^ (2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (n+1)^2 by positivity)
    calc
      _ = (2*n+3) * ((n+1) * (n+1).centralBinom)^2 := by ring
      _ = ((2*n+3) * (2*n+1)) * (4 * ((2*n+1) * n.centralBinom^2)) := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ (4*(n+1)^2) * (4 * 4^(2*n)) :=
        Nat.mul_le_mul (by nlinarith) (Nat.mul_le_mul_left 4 ih)
      _ = (n+1)^2 * 4^(2*(n+1)) := by rw [mul_add, mul_one, pow_add]; ring

private theorem centreBound (m : ℕ) : (m+1) * m.choose (m/2) ^ 2 ≤ 4^m := by
  obtain ⟨n, rfl | rfl⟩ : ∃ n, m = 2*n ∨ m = 2*n+1 := ⟨m/2, by omega⟩
  · rw [show 2*n/2 = n by omega]
    exact evenCentreBound n
  · have hs : (2*n+1).choose (n+1) = (2*n+1).choose n := by
      simpa only [show 2*n+1-n = n+1 by omega] using
        Nat.choose_symm (show n ≤ 2*n+1 by omega)
    have hc : (n+1).centralBinom = 2 * (2*n+1).choose n := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2*(n+1) = 2*n+1+1 by omega,
        Nat.choose_succ_succ', hs, ← two_mul]
    rw [show (2*n+1)/2 = n by omega]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    calc
      _ = (2*n+1+1) * (n+1).centralBinom^2 := by rw [hc]; ring
      _ ≤ (2*(n+1)+1) * (n+1).centralBinom^2 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 4^(2*(n+1)) := evenCentreBound (n+1)
      _ = 4 * 4^(2*n+1) := by rw [show 2*(n+1) = 2*n+1+1 by omega, pow_succ, mul_comm]

private def weight (m u : ℕ) : ℕ :=
  (4 * (m + 1) + Nat.dist m (2 * u) ^ 2) * m.choose u

-- Compare adjacent terms up to the middle of the row.
private theorem weight_next (m u : ℕ) (hu : u < m / 2) :
    weight m u ≤ weight m (u + 1) := by
  let z := m - 2 * (u + 1)
  have hm : m = 2 * u + z + 2 := by omega
  have h₀ : Nat.dist m (2 * u) = z + 2 := by unfold Nat.dist; omega
  have h₁ : Nat.dist m (2 * (u + 1)) = z := by unfold Nat.dist; omega
  have hratio : (4 * (m + 1) + (z + 2) ^ 2) * (u + 1) ≤
      (4 * (m + 1) + z ^ 2) * (m - u) := by
    rw [show m - u = u + z + 2 by omega, hm]
    ring_nf
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos u)
  unfold weight
  rw [h₀, h₁, mul_assoc, mul_assoc, Nat.choose_succ_right_eq, mul_comm (m.choose u) (u + 1),
    mul_comm (m.choose u) (m - u),
    ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hratio

private theorem weight_le_centre (m u : ℕ) :
    weight m u ≤ weight m (m / 2) := by
  have left : ∀ v ≤ m / 2, weight m v ≤ weight m (m / 2) := by
    intro v hv
    induction hv using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ v hv ih => exact (weight_next m v hv).trans ih
  by_cases h : u ≤ m / 2
  · exact left u h
  by_cases hu : u ≤ m
  · have he : weight m u = weight m (m - u) := by
      unfold weight
      rw [Nat.choose_symm hu, show Nat.dist m (2 * u) = Nat.dist m (2 * (m-u)) by
        unfold Nat.dist; omega]
    rw [he]
    exact left _ (by omega)
  · simp [weight, Nat.choose_eq_zero_of_lt (lt_of_not_ge hu)]

private theorem rowBound (m u : ℕ) (hc : (m+1) * m.choose (m/2) ^ 2 ≤ 4^m) :
    let h := Nat.sqrt m + 1
    let D := Nat.dist m (2*u)
    h*(h^2+D^2)*m.choose u ≤ 10*h^2*2^m := by
  let h := Nat.sqrt m + 1
  have hlo : m + 1 ≤ h ^ 2 := Nat.lt_succ_sqrt' m
  have hhi : h ^ 2 ≤ 4 * (m + 1) := by
    unfold h
    nlinarith [Nat.sqrt_le' m, Nat.sqrt_le_self m]
  have hp : h * m.choose (m / 2) ≤ 2 * 2^m := by
    suffices (h * m.choose (m / 2)) ^ 2 ≤ (2 * 2^m)^2 by
      exact le_of_not_gt fun hlt => (not_lt_of_ge this) (Nat.pow_lt_pow_left hlt (by decide))
    calc
      _ = h ^ 2 * m.choose (m / 2) ^ 2 := mul_pow _ _ _
      _ ≤ (4 * (m + 1)) * m.choose (m / 2) ^ 2 := Nat.mul_le_mul_right _ hhi
      _ ≤ 4 * 4^m := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hc
      _ = (2 * 2^m)^2 := by rw [mul_pow, ← pow_mul, mul_comm m, pow_mul]; rfl
  have hd : Nat.dist m (2 * (m / 2)) ^ 2 ≤ 1 := by
    have he : Nat.dist m (2 * (m / 2)) ≤ 1 := by unfold Nat.dist; omega
    exact Nat.pow_le_pow_left he 2 |>.trans (by decide)
  have hw : weight m (m / 2) ≤ 5 * h ^ 2 * m.choose (m / 2) :=
    Nat.mul_le_mul_right _ (by omega)
  calc
    _ = h * ((h^2 + Nat.dist m (2*u)^2) * m.choose u) := mul_assoc _ _ _
    _ ≤ h * weight m u := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hhi _))
    _ ≤ h * (5 * h ^ 2 * m.choose (m / 2)) :=
      Nat.mul_le_mul_left _ ((weight_le_centre m u).trans hw)
    _ = 5 * h ^ 2 * (h * m.choose (m / 2)) := by ring
    _ ≤ 5 * h ^ 2 * (2 * 2^m) := Nat.mul_le_mul_left _ hp
    _ = _ := by ring

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R3.H2 := by
  exact ⟨10, fun m u => rowBound m u (centreBound m)⟩
