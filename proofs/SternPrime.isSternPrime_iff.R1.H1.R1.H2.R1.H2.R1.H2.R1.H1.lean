import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1_H2_R1_H2_R1


namespace SternWindow

-- Evaluate modular powers by repeated squaring, with explicit fuel.
def mp (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, n => ((mp p a t (n / 2)) ^ 2 * a ^ (n % 2)) % p

theorem mp_cast (p a t n : ℕ) (h : n < 2^t) :
    (mp p a t n : ZMod p) = (a : ZMod p)^n := by
  induction t generalizing n with
  | zero => have : n = 0 := by simpa using h
            simp [mp, this]
  | succ t ih =>
    rw [pow_succ] at h
    rw [mp, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ih _ (by omega),
      ← pow_mul, ← pow_add, show n / 2 * 2 + n % 2 = n by omega]

theorem factor {q : ℕ} (hq : q.Prime) (l : List ℕ) (hl : ∀ d ∈ l, Nat.Prime d)
    (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons a l ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with ha | ht
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hl a (by simp))).mp ha))
    · exact List.mem_cons.mpr (.inr (ih (fun d h => hl d (by simp [h])) ht))

theorem cert (p a : ℕ) (l : List ℕ) (hp : p < 2^45) (hp' : 1 < p)
    (hl : l.prod = p-1) (hf : ∀ d ∈ l, Nat.Prime d)
    (ha : mp p a 45 (p-1) = 1) (hb : ∀ d ∈ l, mp p a 45 ((p-1)/d) % p ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← mp_cast p a 45 _ (by omega), ha, Nat.cast_one]
  intro q hq hd he
  apply hb q (factor hq l hf (hl.symm ▸ hd))
  rw [← mp_cast p a 45 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at he
  have h := congrArg ZMod.val he
  rwa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp'] at h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000111 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000111 ∧ Nat.Prime (20000000000111 - 2*b^2) := by
  refine ⟨330, by decide, by decide, ?_⟩
  change Nat.Prime 19999999782311
  apply cert _ 23 [2, 5, 17, 19, 1163, 1571, 3389] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000119 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000119 ∧ Nat.Prime (20000000000119 - 2*b^2) := by
  refine ⟨577, by decide, by decide, ?_⟩
  change Nat.Prime 19999999334261
  apply cert _ 2 [2, 2, 5, 11, 73, 617, 1361, 1483] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000143 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000143 ∧ Nat.Prime (20000000000143 - 2*b^2) := by
  refine ⟨590, by decide, by decide, ?_⟩
  change Nat.Prime 19999999303943
  apply cert _ 5 [2, 7, 431, 431, 2111, 3643] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000147 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000147 ∧ Nat.Prime (20000000000147 - 2*b^2) := by
  refine ⟨1872, by decide, by decide, ?_⟩
  change Nat.Prime 19999992991379
  apply cert _ 2 [2, 31, 47, 577, 3571, 3331] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000207 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000207 ∧ Nat.Prime (20000000000207 - 2*b^2) := by
  refine ⟨4383, by decide, by decide, ?_⟩
  change Nat.Prime 19999961578829
  apply cert _ 2 [2, 2, 7, 11, 11, 83, 179, 251, 1583] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000219 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000219 ∧ Nat.Prime (20000000000219 - 2*b^2) := by
  refine ⟨1221, by decide, by decide, ?_⟩
  change Nat.Prime 19999997018537
  apply cert _ 3 [2, 2, 2, 53, 89, 241, 607, 3623] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000339 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000339 ∧ Nat.Prime (20000000000339 - 2*b^2) := by
  refine ⟨5934, by decide, by decide, ?_⟩
  change Nat.Prime 19999929575627
  apply cert _ 2 [2, 7, 7, 7, 7, 11, 13, 13, 13, 23, 59, 127] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000399 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000399 ∧ Nat.Prime (20000000000399 - 2*b^2) := by
  refine ⟨318, by decide, by decide, ?_⟩
  change Nat.Prime 19999999798151
  apply cert _ 7 [2, 5, 5, 61, 1009, 2029, 3203] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000443 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000443 ∧ Nat.Prime (20000000000443 - 2*b^2) := by
  refine ⟨259, by decide, by decide, ?_⟩
  change Nat.Prime 19999999866281
  apply cert _ 11 [2, 2, 2, 5, 7, 43, 701, 787, 3011] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000467 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000467 ∧ Nat.Prime (20000000000467 - 2*b^2) := by
  refine ⟨8, by decide, by decide, ?_⟩
  change Nat.Prime 20000000000339
  apply cert _ 2 [2, 23, 157, 397, 2767, 2521] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000503 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000503 ∧ Nat.Prime (20000000000503 - 2*b^2) := by
  refine ⟨351, by decide, by decide, ?_⟩
  change Nat.Prime 19999999754101
  apply cert _ 6 [2, 2, 3, 3, 5, 5, 23, 23, 271, 379, 409] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000567 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000567 ∧ Nat.Prime (20000000000567 - 2*b^2) := by
  refine ⟨6750, by decide, by decide, ?_⟩
  change Nat.Prime 19999908875567
  apply cert _ 5 [2, 37, 137, 587, 1637, 2053] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000611 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000611 ∧ Nat.Prime (20000000000611 - 2*b^2) := by
  refine ⟨273, by decide, by decide, ?_⟩
  change Nat.Prime 19999999851553
  apply cert _ 5 [2, 2, 2, 2, 2, 3, 3, 7, 131, 313, 313, 773] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000627 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000627 ∧ Nat.Prime (20000000000627 - 2*b^2) := by
  refine ⟨12, by decide, by decide, ?_⟩
  change Nat.Prime 20000000000339
  apply cert _ 2 [2, 23, 157, 397, 2767, 2521] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000663 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000663 ∧ Nat.Prime (20000000000663 - 2*b^2) := by
  refine ⟨456, by decide, by decide, ?_⟩
  change Nat.Prime 19999999584791
  apply cert _ 7 [2, 5, 59, 107, 211, 761, 1973] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000711 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000711 ∧ Nat.Prime (20000000000711 - 2*b^2) := by
  refine ⟨1284, by decide, by decide, ?_⟩
  change Nat.Prime 19999996703399
  apply cert _ 11 [2, 19, 19, 53, 313, 449, 3719] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000719 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000719 ∧ Nat.Prime (20000000000719 - 2*b^2) := by
  refine ⟨1472, by decide, by decide, ?_⟩
  change Nat.Prime 19999995667151
  apply cert _ 11 [2, 5, 5, 131, 557, 1583, 3463] <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem hit20000000000951 : ∃ b : ℕ, 1 ≤ b ∧ 2*b^2 < 20000000000951 ∧ Nat.Prime (20000000000951 - 2*b^2) := by
  refine ⟨483, by decide, by decide, ?_⟩
  change Nat.Prime 19999999534373
  apply cert _ 2 [2, 2, 11, 13, 37, 41, 79, 197, 1481] <;> decide +kernel

-- A proper divisor for each omitted offset. Zero marks a retained candidate.
private def divisors : List ℕ := [617, 3, 827087, 5, 3, 1747, 7433, 3, 5, 23, 3, 127, 53, 3, 113, 17, 3, 7, 5, 3, 9029, 1879, 3, 5, 7, 3, 19, 0, 3, 0, 11, 3, 17, 5, 3, 0, 0, 3, 5, 47, 3, 11, 227, 3, 499, 7, 3, 239, 5, 3, 115331, 0, 3, 5, 0, 3, 13, 39563, 3, 7, 61, 3, 463, 5, 3, 53, 7, 3, 5, 13, 3, 911, 291923, 3, 11, 89, 3, 43, 5, 3, 7, 59, 3, 5, 0, 3, 47, 7, 3, 55903, 1217, 3, 139, 5, 3, 13, 11, 3, 5, 0, 3, 7, 19, 3, 41, 9467, 3, 11, 5, 3, 0, 31, 3, 5, 13841, 3, 0, 17, 3, 151, 43, 3, 7, 5, 3, 0, 3137, 3, 5, 7, 3, 149, 73, 3, 13, 560531, 3, 79, 5, 3, 11, 0, 3, 5, 422707, 3, 21341, 13, 3, 1009433, 7, 3, 0, 5, 3, 1041121, 0, 3, 5, 19, 3, 6353, 11, 3, 7, 0, 3, 197, 5, 3, 23, 7, 3, 5, 67, 3, 337, 0, 3, 0, 47, 3, 29, 5, 3, 7, 13, 3, 5, 23059, 3, 103, 7, 3, 5297, 11, 3, 19, 5, 3, 2953, 1549, 3, 5, 31, 3, 7, 37, 3, 419999, 97, 3, 13, 5, 3, 661, 19, 3, 5, 17, 3, 1481, 2245157, 3, 53, 13, 3, 7, 5, 3, 401, 139, 3, 5, 7, 3, 17, 0, 3, 11, 29, 3, 1193, 5, 3, 487, 2017, 3, 5, 43]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem sieve : ∀ j ∈ List.range 250,
    let q := 20000000000003 + 4*j
    let d := divisors[j]?.getD 0
    q ∈ ([20000000000111, 20000000000119, 20000000000143, 20000000000147, 20000000000207, 20000000000219, 20000000000339, 20000000000399, 20000000000443, 20000000000467, 20000000000503, 20000000000567, 20000000000611, 20000000000627, 20000000000663, 20000000000711, 20000000000719, 20000000000951] : List ℕ) ∨ (1 < d ∧ d < q ∧ d ∣ q) := by
  decide +kernel

end SternWindow

open SternWindow in
theorem OMA.solution : OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q lo hi hp hr
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j < 250 ∧ q = 20000000000003 + 4*j :=
    ⟨(q - 20000000000003) / 4, by omega, by omega⟩
  rcases sieve j (List.mem_range.mpr hj) with h | ⟨hd, hlt, hdiv⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
    · rw [e]; exact hit20000000000111
    · rw [e]; exact hit20000000000119
    · rw [e]; exact hit20000000000143
    · rw [e]; exact hit20000000000147
    · rw [e]; exact hit20000000000207
    · rw [e]; exact hit20000000000219
    · rw [e]; exact hit20000000000339
    · rw [e]; exact hit20000000000399
    · rw [e]; exact hit20000000000443
    · rw [e]; exact hit20000000000467
    · rw [e]; exact hit20000000000503
    · rw [e]; exact hit20000000000567
    · rw [e]; exact hit20000000000611
    · rw [e]; exact hit20000000000627
    · rw [e]; exact hit20000000000663
    · rw [e]; exact hit20000000000711
    · rw [e]; exact hit20000000000719
    · rw [e]; exact hit20000000000951
  · rcases (Nat.dvd_prime hp).mp hdiv with e | e <;> omega
