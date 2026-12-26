import OMAReductions.R_oeis_a215895_R1_H2_R1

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
  12000 < n ∧ n < 12001^2 ∧ n.gcd (wheel 120) = 1

private theorem ok {n : ℕ} (h : Test n) : n.Prime := by
  obtain ⟨lo,hi,c⟩ := h
  change n.Coprime (wheel 120) at c
  rw [wheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)] at c
  by_contra hn
  have a := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have b : 12001^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
  omega

private theorem test_of_prime {n : ℕ} (h : n.Prime) (lo : 12000 < n) (hi : n < 12001^2) : Test n := by
  refine ⟨lo, hi, ?_⟩
  change n.Coprime (wheel 120)
  rw [wheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1),h.minFac_eq]
  exact lo

private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 4294967296
  Test n → 1 ≤ p ∧ p ≤ n/90 ∧
    Test (n-3*(30*p)) ∧ Test (n-2*(30*p)) ∧ Test (n-1*(30*p)) ∧
    Test (n+1*(30*p)) ∧ Test (n+2*(30*p)) ∧ Test (n+3*(30*p))

-- Entries are read from the least significant end of each row.
private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (94532498 + 25*j + i.val) (row >>> (32*i.val))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0000000000000000000000000003456700000000000000000000000000000000000000000001748f000000000000000000000000000215ea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005dae000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000153790000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x000000000000000000000000000000000000000000000000000000000000000000023e7e00000000000000000000000000000000000000000000000000000000000000000000000000013144000000000000000000000000000000000000000000009d80, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e180000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x000000000000000000000000000000000000000000000000000000000000000000000000000000000006ff6d0000000000000000000000000000000000000000000000000000000000000000000000000000157e00000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x0000000000000000000000000002c9f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f96000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x0000000000000000000000000000000000000000000000000000918d000000000000000000000000000000000000000000000000000000000000000000000000000009f40000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x00035be8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a215895_R1_H2_R1.H1 := by
  intro n hl hu hp
  let a := n-94532498
  obtain ⟨r,f⟩ := cover (a/25) (by omega)
  have h := f ⟨a%25,by omega⟩
  dsimp only at h
  rw [show 94532498 + 25*(a/25) + (a%25) = n by omega] at h
  generalize r >>> (32*(a%25)) = u at h
  have hx := h (test_of_prime hp (by omega) (by omega))
  obtain ⟨t1,t2,b,c,d,e,f',g⟩ := hx
  exact ⟨_,Finset.mem_Icc.mpr ⟨t1,t2⟩,ok b,ok c,ok d,ok e,ok f',ok g⟩
