import OMAReductions.R_oeis_a210650_R1_H2_R1

-- Credit: @vavo

private theorem factor_mem (ds : List ℕ) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ ds.prod) (hp : ∀ d ∈ ds, Nat.Prime d) : q ∈ ds := by
  induction ds with
  | nil => exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | cons a l ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp a (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih h fun d hm => hp d (by simp [hm])))

private def power {p : ℕ} (g : ZMod p) : ℕ → ℕ → ZMod p
  | 0, _ => 1
  | k+1, e => power g k (e/2) ^ 2 * g ^ (e%2)

private theorem power_eq {p : ℕ} (g : ZMod p) (k e : ℕ) (h : e < 2^k) :
    power g k e = g ^ e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this,power]
  | succ k ih =>
    rw [pow_succ] at h
    rw [power, ih _ (by omega), ← pow_mul, ← pow_add]
    congr 1
    omega


private def test (p g k : ℕ) (ds : List ℕ) : Bool :=
  decide (ds.prod = p-1 ∧ p < 2^k ∧ power (g : ZMod p) k (p-1) = 1) &&
    ds.all (fun d => decide (power (g : ZMod p) k ((p-1)/d) ≠ 1))

private theorem certify {p : ℕ} (g k : ℕ) (ds : List ℕ) (h : test p g k ds = true)
    (hp : ∀ d ∈ ds, Nat.Prime d) : p.Prime := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨he,hl,ha⟩,hd⟩ := h
  apply lucas_primality p g
  · rw [← power_eq _ k _ (by omega)]
    exact ha
  intro q hq hdiv
  rw [← power_eq _ k _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  exact hd q (factor_mem ds q hq (he.symm ▸ hdiv) hp)

private theorem prime0 : Nat.Prime 2130706433 := by
  apply certify 3 31 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 127] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime1 : Nat.Prime 167772161 := by
  apply certify 3 28 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime2 : Nat.Prime 469762049 := by
  apply certify 3 29 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime3 : Nat.Prime 2013265921 := by
  apply certify 31 31 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime4 : Nat.Prime 8858370049 := by
  apply certify 23 34 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime5 : Nat.Prime 118897 := by
  apply certify 15 17 [2, 2, 2, 2, 3, 2477] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime6 : Nat.Prime 626349397 := by
  apply certify 5 30 [2, 2, 3, 439, 118897] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime5]
  decide +kernel

private theorem prime7 : Nat.Prime 3758096383 := by
  apply certify 3 32 [2, 3, 626349397] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime6]
  decide +kernel

private theorem prime8 : Nat.Prime 3221225473 := by
  apply certify 5 32 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime9 : Nat.Prime 2147483647 := by
  apply certify 7 31 [2, 3, 3, 7, 11, 31, 151, 331] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime10 : Nat.Prime 11119 := by
  apply certify 3 14 [2, 3, 17, 109] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime11 : Nat.Prime 132560719 := by
  apply certify 3 27 [2, 3, 1987, 11119] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime10]
  decide +kernel

private theorem prime12 : Nat.Prime 21474836479 := by
  apply certify 3 35 [2, 3, 3, 3, 3, 132560719] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime11]
  decide +kernel

private theorem prime13 : Nat.Prime 77309411329 := by
  apply certify 7 37 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime14 : Nat.Prime 14939 := by
  apply certify 2 14 [2, 7, 11, 97] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime15 : Nat.Prime 896341 := by
  apply certify 2 20 [2, 2, 3, 5, 14939] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime14]
  decide +kernel

private theorem prime16 : Nat.Prime 1030792151 := by
  apply certify 7 30 [2, 5, 5, 23, 896341] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime15]
  decide +kernel

private theorem prime17 : Nat.Prime 51539607551 := by
  apply certify 17 36 [2, 5, 5, 1030792151] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime16]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime18 : Nat.Prime 491149 := by
  apply certify 2 19 [2, 2, 3, 3, 7, 1949] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime19 : Nat.Prime 1065151889407 := by
  apply certify 5 40 [2, 3, 3, 3, 3, 11, 1217, 491149] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime18]
  decide +kernel

private theorem prime20 : Nat.Prime 206158430209 := by
  apply certify 22 38 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime21 : Nat.Prime 2061584302081 := by
  apply certify 7 41 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime22 : Nat.Prime 82463372083 := by
  apply certify 5 37 [2, 3, 3, 3, 3, 7, 13, 19, 37, 73, 109] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime23 : Nat.Prime 824633720831 := by
  apply certify 7 40 [2, 5, 82463372083] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime22]
  decide +kernel

private theorem prime24 : Nat.Prime 2748779069441 := by
  apply certify 3 42 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime25 : Nat.Prime 7013 := by
  apply certify 2 13 [2, 2, 1753] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime26 : Nat.Prime 434807 := by
  apply certify 5 19 [2, 31, 7013] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime25]
  decide +kernel

private theorem prime27 : Nat.Prime 281754937 := by
  apply certify 5 29 [2, 2, 2, 3, 3, 3, 3, 434807] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime26]
  decide +kernel

private theorem prime28 : Nat.Prime 1127019749 := by
  apply certify 2 31 [2, 2, 281754937] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime27]
  decide +kernel

private theorem prime29 : Nat.Prime 49588868957 := by
  apply certify 2 36 [2, 2, 11, 1127019749] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime28]
  decide +kernel

private theorem prime30 : Nat.Prime 280375465082879 := by
  apply certify 11 48 [2, 11, 257, 49588868957] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime29]
  decide +kernel

private theorem prime31 : Nat.Prime 6597069766657 := by
  apply certify 5 43 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime32 : Nat.Prime 39582418599937 := by
  apply certify 5 46 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime33 : Nat.Prime 20919967 := by
  apply certify 3 25 [2, 3, 1627, 2143] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime34 : Nat.Prime 502079209 := by
  apply certify 19 29 [2, 2, 2, 3, 20919967] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime33]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime35 : Nat.Prime 26388279066623 := by
  apply certify 5 45 [2, 11, 2389, 502079209] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime34]
  decide +kernel

private theorem prime36 : Nat.Prime 263882790666241 := by
  apply certify 7 48 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime37 : Nat.Prime 16267 := by
  apply certify 3 14 [2, 3, 2711] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime38 : Nat.Prime 9436421633 := by
  apply certify 3 34 [2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 103, 16267] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime37]
  decide +kernel

private theorem prime39 : Nat.Prime 471821081651 := by
  apply certify 2 39 [2, 5, 5, 9436421633] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime38]
  decide +kernel

private theorem prime40 : Nat.Prime 246290604621823 := by
  apply certify 3 48 [2, 3, 3, 29, 471821081651] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime39]
  decide +kernel

private theorem prime41 : Nat.Prime 64157 := by
  apply certify 2 16 [2, 2, 43, 373] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime42 : Nat.Prime 33206507 := by
  apply certify 2 25 [2, 3593, 4621] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime43 : Nat.Prime 2322168557862911 := by
  apply certify 14 52 [2, 5, 109, 64157, 33206507] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime41, prime42]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime44 : Nat.Prime 57559066717 := by
  apply certify 2 36 [2, 2, 3, 19, 29, 41, 67, 3169] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime45 : Nat.Prime 4362862139015167 := by
  apply certify 3 52 [2, 3, 3, 4211, 57559066717] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime44]
  decide +kernel

private theorem prime46 : Nat.Prime 393191 := by
  apply certify 7 19 [2, 5, 7, 41, 137] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime47 : Nat.Prime 153344491 := by
  apply certify 14 28 [2, 3, 5, 13, 393191] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime46]
  decide +kernel

private theorem prime48 : Nat.Prime 232470248357 := by
  apply certify 2 38 [2, 2, 379, 153344491] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime47]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime49 : Nat.Prime 1407374883553279 := by
  apply certify 3 51 [2, 3, 1009, 232470248357] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime48]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime50 : Nat.Prime 67217 := by
  apply certify 3 17 [2, 2, 2, 2, 4201] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime51 : Nat.Prime 192912791 := by
  apply certify 11 28 [2, 5, 7, 41, 67217] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime50]
  decide +kernel

private theorem prime52 : Nat.Prime 40897511693 := by
  apply certify 2 36 [2, 2, 53, 192912791] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime51]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime53 : Nat.Prime 73786413344884785151 := by
  apply certify 15 66 [2, 3, 5, 5, 17, 257, 2753, 40897511693] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, prime52]
  decide +kernel

private theorem prime54 : Nat.Prime 7881299347898369 := by
  apply certify 6 53 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a210650_R1_H2_R1.H1 := by
  intro n lo hi _
  interval_cases n
  · exact ⟨7, by decide, by decide, Or.inr (Or.inl prime0)⟩
  · exact ⟨2, by decide, by decide, Or.inr (Or.inr (Or.inr prime1))⟩
  · exact ⟨3, by decide, by decide, Or.inr (Or.inl prime2)⟩
  · exact ⟨4, by decide, by decide, Or.inr (Or.inl prime3)⟩
  · exact ⟨5, by decide, by decide, Or.inr (Or.inr (Or.inr prime4))⟩
  · exact ⟨3, by decide, by decide, Or.inl prime7⟩
  · exact ⟨1, by decide, by decide, Or.inr (Or.inr (Or.inr prime8))⟩
  · exact ⟨1, by decide, by decide, Or.inl prime9⟩
  · exact ⟨2, by decide, by decide, Or.inr (Or.inr (Or.inl prime12))⟩
  · exact ⟨3, by decide, by decide, Or.inr (Or.inr (Or.inr prime13))⟩
  · exact ⟨1, by decide, by decide, Or.inr (Or.inr (Or.inl prime17))⟩
  · exact ⟨5, by decide, by decide, Or.inl prime19⟩
  · exact ⟨1, by decide, by decide, Or.inr (Or.inr (Or.inr prime20))⟩
  · exact ⟨4, by decide, by decide, Or.inr (Or.inl prime21)⟩
  · exact ⟨1, by decide, by decide, Or.inr (Or.inr (Or.inl prime23))⟩
  · exact ⟨2, by decide, by decide, Or.inr (Or.inr (Or.inr prime24))⟩
  · exact ⟨8, by decide, by decide, Or.inl prime30⟩
  · exact ⟨1, by decide, by decide, Or.inr (Or.inr (Or.inr prime31))⟩
  · exact ⟨3, by decide, by decide, Or.inr (Or.inr (Or.inr prime32))⟩
  · exact ⟨1, by decide, by decide, Or.inr (Or.inr (Or.inl prime35))⟩
  · exact ⟨4, by decide, by decide, Or.inr (Or.inl prime36)⟩
  · exact ⟨3, by decide, by decide, Or.inl prime40⟩
  · exact ⟨5, by decide, by decide, Or.inr (Or.inr (Or.inl prime43))⟩
  · exact ⟨5, by decide, by decide, Or.inl prime45⟩
  · exact ⟨2, by decide, by decide, Or.inr (Or.inr (Or.inl prime49))⟩
  · exact ⟨17, by decide, by decide, Or.inl prime53⟩
  · exact ⟨3, by decide, by decide, Or.inr (Or.inl prime54)⟩
