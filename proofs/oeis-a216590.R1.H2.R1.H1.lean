import OMAReductions.R_oeis_a216590_R1_H2_R1

-- Factorial sieve adapted from SkylerIreland, proofs/oeis-a246810.R1.H1.lean.
-- Divide the factorial into blocks of one hundred consecutive factors.
private def wheel : ℕ → ℕ
  | 0 => 1
  | k+1 => wheel k * (k*100+1).ascFactorial 100

private theorem wheel_eq (k : ℕ) : wheel k = (k*100).factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wheel, ih, Nat.factorial_mul_ascFactorial, Nat.succ_mul]

private abbrev Test (n : ℕ) : Prop :=
  71500 < n ∧ n < 71501^2 ∧ n.gcd (wheel 715) = 1

private theorem ok {n : ℕ} (h : Test n) : n.Prime := by
  obtain ⟨lo,hi,c⟩ := h
  change n.Coprime (wheel 715) at c
  rw [wheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)] at c
  by_contra hn
  have a := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have b : 71501^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
  omega

private theorem test_of_prime {n : ℕ} (h : n.Prime) (lo : 71500 < n) (hi : n < 71501^2) : Test n := by
  refine ⟨lo, hi, ?_⟩
  change n.Coprime (wheel 715)
  rw [wheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1),h.minFac_eq]
  exact lo

private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 4294967296
  Test n → 1 ≤ p ∧ p ≤ n/1470 ∧
    ∀ i : Fin 7, Test (n-(i.val+1)*(210*p))

-- Entries are read from the least significant end of each row.
private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (5082095280 + 25*j + i.val) (row >>> (32*i.val))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x000000000002f23b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x0000000000000000000000000000000000000000000000000000000000000000000074b100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b33e0000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012cdd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0000000000000000000000000000000000000000000000000000a5c3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x0000000000000000000706070000000000000000000000000000000000000000000000000000000000033f6f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8469000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩

private theorem cover (k : ℕ) (hk : k < 12) : Covered k := by
  interval_cases k
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11

theorem OMA.solution : OMA.R_oeis_a216590_R1_H2_R1.H1 := by
  intro n hl hu hp
  let a := n-5082095280
  obtain ⟨r,f⟩ := cover (a/25) (by omega)
  have h := f ⟨a%25,by omega⟩
  dsimp only at h
  rw [show 5082095280 + 25*(a/25) + (a%25) = n by omega] at h
  generalize r >>> (32*(a%25)) = u at h
  have hx := h (test_of_prime hp (by omega) (by omega))
  obtain ⟨t1,t2,runs⟩ := hx
  refine ⟨_,Finset.mem_Icc.mpr ⟨t1,t2⟩,?_⟩
  intro i hi
  obtain ⟨lo,hu'⟩ := Finset.mem_Icc.mp hi
  have hr := ok (runs ⟨i-1, by omega⟩)
  dsimp only at hr
  rw [show i-1+1=i by omega] at hr
  exact hr
