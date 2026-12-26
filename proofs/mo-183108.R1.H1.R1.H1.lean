import OMAReductions.R_mo_183108_R1_H1_R1

/-!
Step mo-183108.R1.H1.R1.H1: hypothesis H1 of reduction mo-183108.R1.H1.R1.
Credit: @justinehler

We partition the 120 integers n in [3, 303] with n % 5 in {0, 1} into:
- 65 composite values of p = 2 * n * (n - 1) + 1, refuted by explicit witness divisors;
- 55 prime values of p = 2 * n * (n - 1) + 1, refuted by checking
  (2 * n)! ≢ 2 * (n!)^2 (mod p) via balanced binary modular products in the kernel.
-/

namespace OMA.P_mo_183108_R1_H1_R1_H1

private def ascProd (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => a * ascProd (a + 1) k

private theorem ascProd_add (a k l : ℕ) :
    ascProd a (k + l) = ascProd a k * ascProd (a + k) l := by
  induction k generalizing a with
  | zero => simp [ascProd]
  | succ k ih =>
    rw [show k + 1 + l = (k + l) + 1 by omega, ascProd, ih (a + 1), ascProd, mul_assoc]
    congr 2
    rw [show a + 1 + k = a + (k + 1) by omega]

private theorem factorial_mul_ascProd (m k : ℕ) :
    m.factorial * ascProd (m + 1) k = (m + k).factorial := by
  induction k generalizing m with
  | zero => simp [ascProd]
  | succ k ih =>
    rw [ascProd, ← mul_assoc, mul_comm m.factorial (m + 1), ← Nat.factorial_succ]
    rw [show m + (k + 1) = (m + 1) + k by omega]
    exact ih (m + 1)

private def rangeMod2Pow (p : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a % p
  | d + 1, a => (rangeMod2Pow p d a * rangeMod2Pow p d (a + 2 ^ d)) % p

private theorem rangeMod2Pow_eq (p d a : ℕ) :
    rangeMod2Pow p d a = ascProd a (2 ^ d) % p := by
  induction d generalizing a with
  | zero => simp [rangeMod2Pow, ascProd]
  | succ d ih =>
    simp only [rangeMod2Pow, ih]
    rw [← Nat.mul_mod, ← ascProd_add, show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by ring]

private def rangeMod (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | d + 1, a, k =>
    let half := 2 ^ d
    if half ≤ k then
      (rangeMod2Pow p d a * rangeMod p d (a + half) (k - half)) % p
    else
      rangeMod p d a k

private theorem rangeMod_eq (p d a k : ℕ) (hk : k < 2 ^ d) :
    rangeMod p d a k = ascProd a k % p := by
  induction d generalizing a k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [rangeMod, ascProd]
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    simp only [rangeMod]
    split_ifs with hle
    · rw [rangeMod2Pow_eq, ih _ _ (by omega), ← Nat.mul_mod, ← ascProd_add,
        show 2 ^ d + (k - 2 ^ d) = k by omega]
    · exact ih _ _ (by omega)

private theorem rangeMod_factorial (p n : ℕ) (hn : n < 512) :
    rangeMod p 9 1 n = n.factorial % p := by
  rw [rangeMod_eq p 9 1 n (by omega)]
  have h := factorial_mul_ascProd 0 n
  simp only [Nat.factorial_zero, one_mul, zero_add] at h
  rw [h]

private theorem rangeMod_asc (p n : ℕ) (hn : n < 512) :
    (rangeMod p 9 1 n * rangeMod p 9 (n + 1) n) % p = (2 * n).factorial % p := by
  rw [rangeMod_factorial p n hn, rangeMod_eq p 9 (n + 1) n (by omega), ← Nat.mul_mod]
  have h := factorial_mul_ascProd n n
  rw [show n + n = 2 * n by omega] at h
  rw [h]

private def checkPrime (n : ℕ) : Bool :=
  let p := 2 * n * (n - 1) + 1
  let fn := rangeMod p 9 1 n
  let an := rangeMod p 9 (n + 1) n
  (fn * an) % p != (2 * fn * fn) % p

private theorem not_modEq_of_checkPrime (n : ℕ) (hn : n < 512) (h : checkPrime n = true) :
    ¬ (Nat.choose (2 * n) n ≡ 2 [MOD 2 * n * (n - 1) + 1]) := by
  intro hmod
  simp only [checkPrime, bne_iff_ne, ne_eq] at h
  apply h
  set p := 2 * n * (n - 1) + 1
  rw [rangeMod_asc p n hn, rangeMod_factorial p n hn]
  have hch : Nat.choose (2 * n) n * n.factorial * n.factorial = (2 * n).factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rwa [show 2 * n - n = n by omega] at hc
  rw [← hch]
  unfold Nat.ModEq at hmod
  calc
    (Nat.choose (2 * n) n * n.factorial * n.factorial) % p
        = (Nat.choose (2 * n) n % p * (n.factorial % p) * (n.factorial % p)) % p := by
            simp [Nat.mul_mod]
    _ = (2 % p * (n.factorial % p) * (n.factorial % p)) % p := by rw [hmod]
    _ = (2 * (n.factorial % p) * (n.factorial % p)) % p := by
            simp [Nat.mul_mod]

private def checkComp (nd : ℕ × ℕ) : Bool :=
  let n := nd.1
  let d := nd.2
  let p := 2 * n * (n - 1) + 1
  1 < d && d < p && p % d == 0

private theorem not_prime_of_checkComp {n d : ℕ} (h : checkComp (n, d) = true) :
    ¬ (2 * n * (n - 1) + 1).Prime := by
  intro hp
  simp only [checkComp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, hd⟩ := h
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd) with heq | heq <;> omega

private def comps : List (ℕ × ℕ) := [
  (11, 13), (16, 13), (21, 29), (41, 17), (45, 17), (46, 41), (50, 13), (55, 13),
  (56, 61), (60, 73), (65, 53), (75, 17), (76, 13), (81, 13), (90, 37), (95, 53),
  (96, 17), (106, 113), (115, 13), (120, 13), (121, 113), (125, 29), (126, 17), (130, 17),
  (135, 97), (141, 13), (146, 13), (151, 89), (156, 137), (160, 17), (166, 29), (170, 37),
  (171, 53), (176, 229), (180, 13), (181, 17), (185, 13), (191, 181), (195, 29), (201, 37),
  (206, 13), (210, 41), (211, 13), (215, 17), (216, 293), (220, 173), (235, 109), (240, 89),
  (241, 29), (245, 13), (246, 149), (250, 13), (251, 41), (255, 281), (256, 137), (266, 17),
  (270, 29), (271, 13), (275, 37), (276, 13), (281, 37), (295, 89), (296, 17), (300, 17),
  (301, 313)
]

private def primes0 : List ℕ := [5, 6, 10, 15, 20]
private def primes1 : List ℕ := [25, 26, 30, 31, 35]
private def primes2 : List ℕ := [36, 40, 51, 61, 66]
private def primes3 : List ℕ := [70, 71, 80, 85, 86]
private def primes4 : List ℕ := [91, 100, 101, 105, 110]
private def primes5 : List ℕ := [111, 116, 131, 136, 140]
private def primes6 : List ℕ := [145, 150, 155, 161, 165]
private def primes7 : List ℕ := [175, 186, 190, 196, 200]
private def primes8 : List ℕ := [205, 221, 225, 226, 230]
private def primes9 : List ℕ := [231, 236, 260, 261, 265]
private def primes10 : List ℕ := [280, 285, 286, 290, 291]

private theorem comps_ok : comps.all checkComp = true := by decide

set_option maxRecDepth 2048 in
private theorem primes0_ok : primes0.all checkPrime = true := by decide
set_option maxRecDepth 2048 in
private theorem primes1_ok : primes1.all checkPrime = true := by decide
set_option maxRecDepth 2048 in
private theorem primes2_ok : primes2.all checkPrime = true := by decide
set_option maxRecDepth 2048 in
private theorem primes3_ok : primes3.all checkPrime = true := by decide
set_option maxRecDepth 2048 in
private theorem primes4_ok : primes4.all checkPrime = true := by decide
set_option maxRecDepth 2048 in
private theorem primes5_ok : primes5.all checkPrime = true := by decide
set_option maxRecDepth 2048 in
private theorem primes6_ok : primes6.all checkPrime = true := by decide
set_option maxRecDepth 2048 in
private theorem primes7_ok : primes7.all checkPrime = true := by decide
set_option maxRecDepth 2048 in
private theorem primes8_ok : primes8.all checkPrime = true := by decide
set_option maxRecDepth 2048 in
private theorem primes9_ok : primes9.all checkPrime = true := by decide
set_option maxRecDepth 2048 in
private theorem primes10_ok : primes10.all checkPrime = true := by decide

private def isCovered (n : ℕ) : Bool :=
  !(decide (3 ≤ n) && decide (n ≤ 303) && (n % 5 == 0 || n % 5 == 1)) ||
    (comps.any (fun nd => nd.1 == n) || primes0.contains n || primes1.contains n || primes2.contains n || primes3.contains n || primes4.contains n || primes5.contains n || primes6.contains n || primes7.contains n || primes8.contains n || primes9.contains n || primes10.contains n)

private def checkPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | d + 1, a => checkPow2 f d a && checkPow2 f d (a + 2 ^ d)

private theorem checkPow2_true {f : ℕ → Bool} {d a n : ℕ}
    (h : checkPow2 f d a = true) (hlo : a ≤ n) (hhi : n < a + 2 ^ d) : f n = true := by
  induction d generalizing a with
  | zero =>
    simp only [checkPow2] at h
    rwa [show n = a by omega]
  | succ d ih =>
    simp only [checkPow2, Bool.and_eq_true] at h
    by_cases hm : n < a + 2 ^ d
    · exact ih h.1 hlo hm
    · exact ih h.2 (by omega) (by rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring] at hhi; omega)

private theorem all_covered : checkPow2 isCovered 9 0 = true := by decide

private theorem mem_cover (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 303)
    (hmod : n % 5 = 0 ∨ n % 5 = 1) :
    (∃ d, (n, d) ∈ comps) ∨ n ∈ primes0 ∨ n ∈ primes1 ∨ n ∈ primes2 ∨ n ∈ primes3 ∨ n ∈ primes4 ∨ n ∈ primes5 ∨ n ∈ primes6 ∨ n ∈ primes7 ∨ n ∈ primes8 ∨ n ∈ primes9 ∨ n ∈ primes10 := by
  have hc : isCovered n = true :=
    checkPow2_true all_covered (Nat.zero_le n) (by omega)
  have hmod_bool : (n % 5 == 0 || n % 5 == 1) = true := by
    rcases hmod with h | h <;> simp [h]
  simp only [isCovered, hlo, hhi, decide_true, Bool.true_and, hmod_bool, Bool.not_true,
    Bool.false_or, Bool.or_eq_true, List.any_eq_true, List.contains_eq_mem, beq_iff_eq,
    decide_eq_true_eq] at hc
  simp only [or_assoc] at hc ⊢
  rcases hc with (⟨⟨a, d⟩, hmem, heq⟩ | hrest)
  · exact Or.inl ⟨d, by rwa [← heq]⟩
  · exact Or.inr (by assumption)

end OMA.P_mo_183108_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_183108_R1_H1_R1.H1 := by
  intro n hlo hhi hmod hp
  rcases OMA.P_mo_183108_R1_H1_R1_H1.mem_cover n hlo hhi hmod with ⟨d, hmem⟩ | hm
  · exact absurd hp (OMA.P_mo_183108_R1_H1_R1_H1.not_prime_of_checkComp
      (List.all_eq_true.mp OMA.P_mo_183108_R1_H1_R1_H1.comps_ok (n, d) hmem))
  · have hcp : OMA.P_mo_183108_R1_H1_R1_H1.checkPrime n = true := by
      rcases hm with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10
      · exact List.all_eq_true.mp OMA.P_mo_183108_R1_H1_R1_H1.primes0_ok n hm0
      · exact List.all_eq_true.mp OMA.P_mo_183108_R1_H1_R1_H1.primes1_ok n hm1
      · exact List.all_eq_true.mp OMA.P_mo_183108_R1_H1_R1_H1.primes2_ok n hm2
      · exact List.all_eq_true.mp OMA.P_mo_183108_R1_H1_R1_H1.primes3_ok n hm3
      · exact List.all_eq_true.mp OMA.P_mo_183108_R1_H1_R1_H1.primes4_ok n hm4
      · exact List.all_eq_true.mp OMA.P_mo_183108_R1_H1_R1_H1.primes5_ok n hm5
      · exact List.all_eq_true.mp OMA.P_mo_183108_R1_H1_R1_H1.primes6_ok n hm6
      · exact List.all_eq_true.mp OMA.P_mo_183108_R1_H1_R1_H1.primes7_ok n hm7
      · exact List.all_eq_true.mp OMA.P_mo_183108_R1_H1_R1_H1.primes8_ok n hm8
      · exact List.all_eq_true.mp OMA.P_mo_183108_R1_H1_R1_H1.primes9_ok n hm9
      · exact List.all_eq_true.mp OMA.P_mo_183108_R1_H1_R1_H1.primes10_ok n hm10
    exact OMA.P_mo_183108_R1_H1_R1_H1.not_modEq_of_checkPrime n (by omega) hcp
