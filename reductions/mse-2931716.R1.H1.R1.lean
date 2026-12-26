import OMAReductions.R_mse_2931716_R1

-- Reduction mse-2931716.R1.H1.R1 of step mse-2931716.R1.H1
-- Credit: @MonMothma1ABY

/-!
Primality certificates for generalized harmonic numbers.
The 22 certified indices each have a positive exponent, an exact reduced fraction
and a proof of primality for the sum of its two components.
The 23 explicit pairs in H1 are candidates, not certified witnesses.
H2 leaves 43 indices with unrestricted positive exponents. Both use
only natural-number arithmetic. They retain the
cancellation factor, since the common denominator need not be reduced.
-/

namespace OMA.R_mse_2931716_R1_H1_R1

/-- The 23 remaining primality checks for explicit candidate exponents. -/
def H1 : Prop :=
  ∀ z ∈ ([(13,34), (18,6), (26,12), (28,75), (30,8), (31,6), (33,7), (37,5), (41,121), (46,125), (51,3), (53,38), (58,14), (60,19), (61,3), (62,4), (67,20), (72,4), (74,5), (78,6), (82,7), (88,14), (89,30)] : List (ℕ × ℕ)),
    let i := z.1
    let r := z.2
    let A := ((List.range i).map fun j => (i.factorial / (j+1))^r).sum
    let B := i.factorial^r
    (A / A.gcd B + B / A.gcd B).Prime

/-- The 43 indices still requiring a choice of exponent. -/
def H2 : Prop :=
  ∀ i ∈ ([17, 21, 32, 34, 40, 43, 44, 45, 47, 50, 52, 54, 55, 57, 59, 63, 64, 65, 66, 68, 69, 70, 71, 73, 75, 76, 79, 80, 81, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 97, 98, 100] : List ℕ), ∃ r : ℕ, 1 ≤ r ∧
    let A := ((List.range i).map fun j => (i.factorial / (j+1))^r).sum
    let B := i.factorial^r
    (A / A.gcd B + B / A.gcd B).Prime

-- The parent used Lucas certificates for smaller cases.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-2931716.R1.lean (via LTS Wiki)
-- Credit: @chaselario
-- Here each certificate has its own bit count and uses a local recursion.
lemma prime_member (q : ℕ) (hq : q.Prime) (fs : List ℕ) (hp : ∀ x ∈ fs, Nat.Prime x)
    (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp x List.mem_cons_self)).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)) h)

private lemma cert (p a b : ℕ) (fs : List ℕ)
    (hp : 1 < p) (hb : p-1 < 2^b) (hf : p-1 = fs.prod) (hpfs : ∀ q ∈ fs, Nat.Prime q) :
    let f := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ g e => (g (e/2)^2 * a^(e%2)) % p)
    f b (p-1) = 1 →
    (∀ q ∈ fs, f b ((p-1)/q) % p ≠ 1) →
    p.Prime := by
  intro f hfull hsub
  have hpow : ∀ k e : ℕ, e < 2^k → (f k e : ZMod p) = (a : ZMod p)^e := by
    intro k
    induction k with
    | zero =>
      intro e he
      have he0 : e = 0 := by omega
      subst e
      change ((1 : ℕ) : ZMod p) = (a : ZMod p)^0
      simp
    | succ k ih =>
      intro e he
      change (((f k (e/2)^2 * a^(e%2)) % p : ℕ) : ZMod p) = _
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
        ih (e/2) (by rw [pow_succ] at he; omega), ← pow_mul, ← pow_add,
        show e/2 * 2 + e%2 = e by omega]
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow b _ hb, hfull, Nat.cast_one]
  · intro q hq hdiv he
    rw [hf] at hdiv
    have : NeZero p := ⟨by omega⟩
    apply hsub q (prime_member q hq fs hpfs hdiv)
    rw [← ZMod.val_natCast, hpow b _ ((Nat.div_le_self _ _).trans_lt hb), he]
    rw [← Nat.cast_one (R := ZMod p), ZMod.val_natCast, Nat.mod_eq_of_lt hp]

private lemma scaled (M r i : ℕ) (hM : ∀ n : ℕ, 1 ≤ n → n ≤ i → n ∣ M) :
    (M : ℚ)^r * (∑ n ∈ Finset.Icc 1 i, 1 / (n : ℚ)^r) =
      (↑(((List.range i).map fun j => (M / (j+1))^r).sum) : ℚ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ i+1), mul_add,
      ih (fun n hn hp => hM n hn (by omega)), List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton, Nat.cast_add, Nat.cast_pow]
    rw [Nat.cast_div_charZero (hM (i+1) (by omega) le_rfl), div_pow, mul_one_div]
    simp

private lemma witness (i r a b : ℕ) (hr : 1 ≤ r) (hb : b ≠ 0) (hcop : Nat.Coprime a b)
    (hs : (((List.range i).map fun j => (i.factorial / (j+1))^r).sum) * b = a * i.factorial^r)
    (hp : (a+b).Prime) :
    ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 i, 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  refine ⟨r, hr, ?_⟩
  have hn : (i.factorial : ℚ)^r ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero i)
  have he : (∑ n ∈ Finset.Icc 1 i, 1 / (n : ℚ)^r) = (a : ℚ)/b := by
    apply mul_left_cancel₀ hn
    rw [scaled i.factorial r i (fun n hn hi => Nat.dvd_factorial hn hi), ← mul_div_assoc]
    apply (eq_div_iff (show (b : ℚ) ≠ 0 by exact_mod_cast hb)).mpr
    rw [mul_comm ((i.factorial : ℚ)^r) (a : ℚ)]
    exact_mod_cast hs
  let q : ℚ := ⟨(a : ℤ), b, hb, by simpa using hcop⟩
  have hq : (a : ℚ) / b = q := by simpa [q] using Rat.num_div_den q
  dsimp only
  rw [he,hq]
  simpa [q] using hp

/-- Removing the exact common factor converts an integer test
into the required statement about the canonical rational numerator. -/
private lemma of_test (i r : ℕ) (hr : 1 ≤ r) :
    let A := ((List.range i).map fun j => (i.factorial / (j+1))^r).sum
    let B := i.factorial^r
    (A / A.gcd B + B / A.gcd B).Prime →
    ∃ r : ℕ, 1 ≤ r ∧
      let s : ℚ := ∑ n ∈ Finset.Icc 1 i, 1 / (n : ℚ)^r
      (s.num.natAbs + s.den).Prime := by
  intro A B hp
  have hb : 0 < B := pow_pos (Nat.factorial_pos i) r
  have hg := Nat.gcd_pos_of_pos_right A hb
  refine witness i r (A/A.gcd B) (B/A.gcd B) hr
    (Nat.div_gcd_pos_of_pos_right A hb).ne' (Nat.coprime_div_gcd_div_gcd hg) ?_ hp
  change A * (B / A.gcd B) = (A / A.gcd B) * B
  apply Nat.eq_of_mul_eq_mul_right hg
  rw [Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right A B),
    mul_right_comm (A / A.gcd B) B, Nat.div_mul_cancel (Nat.gcd_dvd_left A B)]


-- Index 14, exponent 1.
set_option maxRecDepth 4096 in
private lemma p1 : Nat.Prime 383023 := by
  apply cert 383023 3 19 [2, 3, 3, 3, 41, 173]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p2 : Nat.Prime 1532093 := by
  apply cert 1532093 2 21 [2, 2, 383023]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p1] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case14 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (14 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 14 1 1171733 360360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p2

-- Index 15, exponent 1.
set_option maxRecDepth 4096 in
private lemma p3 : Nat.Prime 1907 := by
  apply cert 1907 2 11 [2, 953]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p4 : Nat.Prime 389029 := by
  apply cert 389029 2 19 [2, 2, 3, 17, 1907]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p3] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p5 : Nat.Prime 1556117 := by
  apply cert 1556117 2 21 [2, 2, 389029]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p4] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case15 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (15 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 15 1 1195757 360360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p5

-- Index 16, exponent 5.
set_option maxRecDepth 4096 in
private lemma p6 : Nat.Prime 6329 := by
  apply cert 6329 3 13 [2, 2, 2, 7, 113]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p7 : Nat.Prime 151897 := by
  apply cert 151897 10 18 [2, 2, 2, 3, 6329]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p6] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p8 : Nat.Prime 2213 := by
  apply cert 2213 2 12 [2, 2, 7, 79]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p9 : Nat.Prime 823237 := by
  apply cert 823237 2 20 [2, 2, 3, 31, 2213]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p8] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p10 : Nat.Prime 14768871781 := by
  apply cert 14768871781 6 34 [2, 2, 3, 5, 13, 23, 823237]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p9] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p11 : Nat.Prime 119915995159235757968737 := by
  apply cert 119915995159235757968737 5 77 [2, 2, 2, 2, 2, 3, 37, 101, 149, 151897, 14768871781]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p7, p10] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p12 : Nat.Prime 3000777862864715607409674689 := by
  apply cert 3000777862864715607409674689 3 92 [2, 2, 2, 2, 2, 2, 17, 23, 119915995159235757968737]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p11] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p13 : Nat.Prime 396102677898142460178077058949 := by
  apply cert 396102677898142460178077058949 2 99 [2, 2, 3, 11, 3000777862864715607409674689]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p12] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case16 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (16 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 16 5 201641519028625175870313858949 194461158869517284307763200000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p13

-- Index 19, exponent 5.
set_option maxRecDepth 4096 in
private lemma p14 : Nat.Prime 2393 := by
  apply cert 2393 3 12 [2, 2, 2, 13, 23]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p15 : Nat.Prime 1913 := by
  apply cert 1913 3 11 [2, 2, 2, 239]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p16 : Nat.Prime 1346753 := by
  apply cert 1346753 3 21 [2, 2, 2, 2, 2, 2, 11, 1913]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p15] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p17 : Nat.Prime 237028529 := by
  apply cert 237028529 3 28 [2, 2, 2, 2, 11, 1346753]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p16] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p18 : Nat.Prime 189043 := by
  apply cert 189043 2 18 [2, 3, 7, 7, 643]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p19 : Nat.Prime 9830237 := by
  apply cert 9830237 2 24 [2, 2, 13, 189043]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p18] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p20 : Nat.Prime 33349 := by
  apply cert 33349 2 16 [2, 2, 3, 7, 397]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p21 : Nat.Prime 191027 := by
  apply cert 191027 5 18 [2, 11, 19, 457]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p22 : Nat.Prime 25074521888929 := by
  apply cert 25074521888929 11 45 [2, 2, 2, 2, 2, 3, 41, 33349, 191027]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p20, p21] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p23 : Nat.Prime 1604769400891457 := by
  apply cert 1604769400891457 3 51 [2, 2, 2, 2, 2, 2, 25074521888929]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p22] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p24 : Nat.Prime 1354937385546026674642190011 := by
  apply cert 1354937385546026674642190011 7 91 [2, 3, 5, 7, 409, 9830237, 1604769400891457]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p19, p23] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p25 : Nat.Prime 464193959307873921651102349350883664915669 := by
  apply cert 464193959307873921651102349350883664915669 2 139 [2, 2, 151, 2393, 237028529, 1354937385546026674642190011]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p14, p17, p24] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case19 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (19 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 19 5 236304506035993305443901582534565405715669 227889453271880616207200766816318259200000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p25

-- Index 20, exponent 1.
set_option maxRecDepth 4096 in
private lemma p26 : Nat.Prime 3449 := by
  apply cert 3449 3 12 [2, 2, 2, 431]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p27 : Nat.Prime 41389 := by
  apply cert 41389 6 16 [2, 2, 3, 3449]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p26] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p28 : Nat.Prime 35677319 := by
  apply cert 35677319 13 26 [2, 431, 41389]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p27] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p29 : Nat.Prime 71354639 := by
  apply cert 71354639 11 27 [2, 35677319]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p28] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case20 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (20 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 20 1 55835135 15519504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p29

-- Index 22, exponent 5.
set_option maxRecDepth 4096 in
private lemma p30 : Nat.Prime 13477 := by
  apply cert 13477 2 14 [2, 2, 3, 1123]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p31 : Nat.Prime 1752011 := by
  apply cert 1752011 7 21 [2, 5, 13, 13477]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p30] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p32 : Nat.Prime 14016089 := by
  apply cert 14016089 3 24 [2, 2, 2, 1752011]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p31] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p33 : Nat.Prime 9397 := by
  apply cert 9397 2 14 [2, 2, 3, 3, 3, 3, 29]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p34 : Nat.Prime 104400671 := by
  apply cert 104400671 7 27 [2, 5, 11, 101, 9397]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p33] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p35 : Nat.Prime 46309 := by
  apply cert 46309 2 16 [2, 2, 3, 17, 227]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p36 : Nat.Prime 276721 := by
  apply cert 276721 31 19 [2, 2, 2, 2, 3, 5, 1153]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p37 : Nat.Prime 2069 := by
  apply cert 2069 2 12 [2, 2, 11, 47]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p38 : Nat.Prime 645529 := by
  apply cert 645529 7 20 [2, 2, 2, 3, 13, 2069]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p37] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p39 : Nat.Prime 49633457464862287 := by
  apply cert 49633457464862287 3 56 [2, 3, 46309, 276721, 645529]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p35, p36, p38] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p40 : Nat.Prime 185279234513471834742968495213 := by
  apply cert 185279234513471834742968495213 2 98 [2, 2, 7, 1277, 104400671, 49633457464862287]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p34, p39] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p41 : Nat.Prime 337595731303050081517596011903192654411 := by
  apply cert 337595731303050081517596011903192654411 2 128 [2, 5, 13, 14016089, 185279234513471834742968495213]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p32, p40] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case22 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (22 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 22 5 171857947105318724275995454218597556811 165737784197731357241600557684595097600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p41

-- Index 23, exponent 2.
set_option maxRecDepth 4096 in
private lemma p42 : Nat.Prime 51769 := by
  apply cert 51769 19 16 [2, 2, 2, 3, 3, 719]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p43 : Nat.Prime 3801811823 := by
  apply cert 3801811823 5 32 [2, 73, 503, 51769]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p42] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p44 : Nat.Prime 6250178637013 := by
  apply cert 6250178637013 2 43 [2, 2, 3, 137, 3801811823]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p43] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p45 : Nat.Prime 304508703195273361 := by
  apply cert 304508703195273361 17 59 [2, 2, 2, 2, 3, 5, 7, 29, 6250178637013]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p44] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case23 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (23 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 23 2 187497409728228241 117011293467045120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p45

-- Index 24, exponent 3.
set_option maxRecDepth 4096 in
private lemma p46 : Nat.Prime 4673 := by
  apply cert 4673 3 13 [2, 2, 2, 2, 2, 2, 73]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p47 : Nat.Prime 4019 := by
  apply cert 4019 2 12 [2, 7, 7, 41]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p48 : Nat.Prime 11864089 := by
  apply cert 11864089 14 24 [2, 2, 2, 3, 3, 41, 4019]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p47] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p49 : Nat.Prime 14281 := by
  apply cert 14281 19 14 [2, 2, 2, 3, 5, 7, 17]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p50 : Nat.Prime 3511 := by
  apply cert 3511 7 12 [2, 3, 3, 3, 5, 13]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p51 : Nat.Prime 266837 := by
  apply cert 266837 2 19 [2, 2, 19, 3511]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p50] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p52 : Nat.Prime 5336741 := by
  apply cert 5336741 2 23 [2, 2, 5, 266837]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p51] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p53 : Nat.Prime 152427996443 := by
  apply cert 152427996443 2 38 [2, 14281, 5336741]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p49, p52] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p54 : Nat.Prime 43402063581394450249 := by
  apply cert 43402063581394450249 23 66 [2, 2, 2, 3, 11864089, 152427996443]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p48, p53] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p55 : Nat.Prime 7508316552148998967822620541 := by
  apply cert 7508316552148998967822620541 2 93 [2, 2, 3, 5, 617, 4673, 43402063581394450249]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p46, p54] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case24 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (24 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 24 3 4097343541970887059090818941 3410973010178111908731801600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p55

-- Index 25, exponent 6.
set_option maxRecDepth 4096 in
private lemma p56 : Nat.Prime 2237 := by
  apply cert 2237 2 12 [2, 2, 13, 43]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p57 : Nat.Prime 117769103 := by
  apply cert 117769103 5 27 [2, 11, 2237, 2393]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p56, p14] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p58 : Nat.Prime 706614619 := by
  apply cert 706614619 2 30 [2, 3, 117769103]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p57] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p59 : Nat.Prime 22737282688819631 := by
  apply cert 22737282688819631 7 55 [2, 5, 17, 191, 991, 706614619]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p58] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p60 : Nat.Prime 47653 := by
  apply cert 47653 13 16 [2, 2, 3, 11, 19, 19]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p61 : Nat.Prime 190613 := by
  apply cert 190613 2 18 [2, 2, 47653]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p60] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p62 : Nat.Prime 6857 := by
  apply cert 6857 3 13 [2, 2, 2, 857]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p63 : Nat.Prime 41143 := by
  apply cert 41143 3 16 [2, 3, 6857]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p62] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p64 : Nat.Prime 986197711 := by
  apply cert 986197711 3 30 [2, 3, 5, 17, 47, 41143]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p63] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p65 : Nat.Prime 15600731 := by
  apply cert 15600731 2 24 [2, 5, 17, 163, 563]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p66 : Nat.Prime 31201463 := by
  apply cert 31201463 5 25 [2, 15600731]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p65] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p67 : Nat.Prime 1872087781 := by
  apply cert 1872087781 2 31 [2, 2, 3, 5, 31201463]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p66] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p68 : Nat.Prime 14369 := by
  apply cert 14369 3 14 [2, 2, 2, 2, 2, 449]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p69 : Nat.Prime 454679 := by
  apply cert 454679 7 19 [2, 7, 47, 691]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p70 : Nat.Prime 68201851 := by
  apply cert 68201851 3 27 [2, 3, 5, 5, 454679]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p69] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p71 : Nat.Prime 367062362083 := by
  apply cert 367062362083 2 39 [2, 3, 3, 13, 23, 68201851]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p70] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p72 : Nat.Prime 31645914484623763 := by
  apply cert 31645914484623763 3 55 [2, 3, 14369, 367062362083]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p68, p71] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p73 : Nat.Prime 163310014593703544580856364772524977754302057 := by
  apply cert 163310014593703544580856364772524977754302057 5 147 [2, 2, 2, 3, 13, 47, 190613, 986197711, 1872087781, 31645914484623763]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p61, p64, p67, p72] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p74 : Nat.Prime 742645193546459381714798693781059423571069339638125113056193401 := by
  apply cert 742645193546459381714798693781059423571069339638125113056193401 3 209 [2, 2, 2, 5, 5, 22737282688819631, 163310014593703544580856364772524977754302057]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p59, p73] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case25 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (25 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 25 6 374514847074097692620869583237653514404492162402669113056193401 368130346472361689093929110543405909166577177235456000000000000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p74

-- Index 27, exponent 1.
set_option maxRecDepth 4096 in
private lemma p75 : Nat.Prime 8377 := by
  apply cert 8377 5 14 [2, 2, 2, 3, 349]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p76 : Nat.Prime 1803701 := by
  apply cert 1803701 2 21 [2, 2, 5, 5, 17, 1061]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p77 : Nat.Prime 392849685203 := by
  apply cert 392849685203 2 39 [2, 13, 8377, 1803701]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p75, p76] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case27 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (27 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 27 1 312536252003 80313433200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p77

-- Index 29, exponent 3.
set_option maxRecDepth 4096 in
private lemma p78 : Nat.Prime 759463 := by
  apply cert 759463 3 20 [2, 3, 11, 37, 311]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p79 : Nat.Prime 39492077 := by
  apply cert 39492077 2 26 [2, 2, 13, 759463]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p78] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p80 : Nat.Prime 385397 := by
  apply cert 385397 2 19 [2, 2, 11, 19, 461]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p81 : Nat.Prime 9967 := by
  apply cert 9967 3 14 [2, 3, 11, 151]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p82 : Nat.Prime 17322647 := by
  apply cert 17322647 5 25 [2, 11, 79, 9967]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p81] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p83 : Nat.Prime 6469 := by
  apply cert 6469 2 13 [2, 2, 3, 7, 7, 11]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p84 : Nat.Prime 16103 := by
  apply cert 16103 5 14 [2, 83, 97]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p85 : Nat.Prime 103961966387 := by
  apply cert 103961966387 2 37 [2, 499, 6469, 16103]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p83, p84] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p86 : Nat.Prime 16657442094495654305314393 := by
  apply cert 16657442094495654305314393 15 84 [2, 2, 2, 3, 385397, 17322647, 103961966387]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p80, p82, p85] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p87 : Nat.Prime 27814663434393193102605437557652083603 := by
  apply cert 27814663434393193102605437557652083603 3 125 [2, 3, 3, 3, 3, 3, 3, 29, 39492077, 16657442094495654305314393]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p79, p86] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case29 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (29 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 29 3 15180148658710783705030088844500083603 12634514775682409397575348713152000000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p87

-- Index 35, exponent 1.
set_option maxRecDepth 4096 in
private lemma p88 : Nat.Prime 3301 := by
  apply cert 3301 6 12 [2, 2, 3, 5, 5, 11]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p89 : Nat.Prime 1705666609 := by
  apply cert 1705666609 7 31 [2, 2, 2, 2, 3, 3, 73, 211, 769]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p90 : Nat.Prime 67564865715709 := by
  apply cert 67564865715709 2 46 [2, 2, 3, 3301, 1705666609]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p88, p89] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case35 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (35 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 35 1 54437269998109 13127595717600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p90

-- Index 36, exponent 1.
set_option maxRecDepth 4096 in
private lemma p91 : Nat.Prime 4409 := by
  apply cert 4409 3 13 [2, 2, 2, 19, 29]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p92 : Nat.Prime 8819 := by
  apply cert 8819 2 14 [2, 4409]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p91] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p93 : Nat.Prime 370399 := by
  apply cert 370399 3 19 [2, 3, 7, 8819]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p92] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p94 : Nat.Prime 25927931 := by
  apply cert 25927931 2 25 [2, 5, 7, 370399]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p93] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p95 : Nat.Prime 51855863 := by
  apply cert 51855863 5 26 [2, 25927931]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p94] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p96 : Nat.Prime 6844973917 := by
  apply cert 6844973917 5 33 [2, 2, 3, 11, 51855863]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p95] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p97 : Nat.Prime 67929521152309 := by
  apply cert 67929521152309 2 46 [2, 2, 3, 827, 6844973917]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p96] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case36 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (36 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 36 1 54801925434709 13127595717600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p97

-- Index 38, exponent 2.
set_option maxRecDepth 4096 in
private lemma p98 : Nat.Prime 6367 := by
  apply cert 6367 3 13 [2, 3, 1061]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p99 : Nat.Prime 7177 := by
  apply cert 7177 10 13 [2, 2, 2, 3, 13, 23]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p100 : Nat.Prime 19100910863 := by
  apply cert 19100910863 5 35 [2, 11, 19, 6367, 7177]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p98, p99] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p101 : Nat.Prime 2861 := by
  apply cert 2861 2 12 [2, 2, 5, 11, 13]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p102 : Nat.Prime 1667 := by
  apply cert 1667 2 11 [2, 7, 7, 17]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p103 : Nat.Prime 40009 := by
  apply cert 40009 11 16 [2, 2, 2, 3, 1667]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p102] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p104 : Nat.Prime 3769 := by
  apply cert 3769 7 12 [2, 2, 2, 3, 157]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p105 : Nat.Prime 339211 := by
  apply cert 339211 2 19 [2, 3, 3, 5, 3769]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p104] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p106 : Nat.Prime 3294714606630445307 := by
  apply cert 3294714606630445307 5 62 [2, 7, 11, 19, 29, 2861, 40009, 339211]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p101, p103, p105] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p107 : Nat.Prime 74763275424083426574112359889909 := by
  apply cert 74763275424083426574112359889909 6 106 [2, 2, 3, 3, 3, 11, 19100910863, 3294714606630445307]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p100, p106] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case38 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (38 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 38 2 46216358869207937188943565649909 28546916554875489385168794240000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p107

-- Index 39, exponent 1.
set_option maxRecDepth 4096 in
private lemma p108 : Nat.Prime 40751 := by
  apply cert 40751 14 16 [2, 5, 5, 5, 163]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p109 : Nat.Prime 4273 := by
  apply cert 4273 5 13 [2, 2, 2, 2, 3, 89]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p110 : Nat.Prime 60676601 := by
  apply cert 60676601 6 26 [2, 2, 2, 5, 5, 71, 4273]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p109] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p111 : Nat.Prime 2551756396706233 := by
  apply cert 2551756396706233 5 52 [2, 2, 2, 3, 43, 40751, 60676601]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p108, p110] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case39 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (39 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 39 1 2066035355155033 485721041551200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p111

-- Index 42, exponent 3.
set_option maxRecDepth 4096 in
private lemma p112 : Nat.Prime 36389 := by
  apply cert 36389 3 16 [2, 2, 11, 827]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p113 : Nat.Prime 727781 := by
  apply cert 727781 2 20 [2, 2, 5, 36389]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p112] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p114 : Nat.Prime 20021 := by
  apply cert 20021 3 15 [2, 2, 5, 7, 11, 13]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p115 : Nat.Prime 160169 := by
  apply cert 160169 3 18 [2, 2, 2, 20021]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p114] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p116 : Nat.Prime 3458689387 := by
  apply cert 3458689387 2 32 [2, 3, 59, 61, 160169]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p115] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p117 : Nat.Prime 20752136323 := by
  apply cert 20752136323 2 35 [2, 3, 3458689387]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p116] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p118 : Nat.Prime 16269674877233 := by
  apply cert 16269674877233 3 44 [2, 2, 2, 2, 7, 7, 20752136323]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p117] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p119 : Nat.Prime 9613 := by
  apply cert 9613 2 14 [2, 2, 3, 3, 3, 89]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p120 : Nat.Prime 38453 := by
  apply cert 38453 2 16 [2, 2, 9613]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p119] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p121 : Nat.Prime 11382089 := by
  apply cert 11382089 3 24 [2, 2, 2, 37, 38453]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p120] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p122 : Nat.Prime 1054782721 := by
  apply cert 1054782721 21 30 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 19, 61, 79]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p123 : Nat.Prime 97797344325679 := by
  apply cert 97797344325679 11 47 [2, 3, 3, 3, 17, 101, 1054782721]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p122] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p124 : Nat.Prime 4862187120678990051466609 := by
  apply cert 4862187120678990051466609 19 83 [2, 2, 2, 2, 3, 7, 13, 11382089, 97797344325679]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p121, p123] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p125 : Nat.Prime 398699343895677184220261939 := by
  apply cert 398699343895677184220261939 2 89 [2, 41, 4862187120678990051466609]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p124] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p126 : Nat.Prime 472354704950207417622820080011129579073124674488233 := by
  apply cert 472354704950207417622820080011129579073124674488233 5 169 [2, 2, 2, 3, 11, 379, 727781, 16269674877233, 398699343895677184220261939]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p113, p118, p125] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case42 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (42 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 42 3 257821609833832348126575080735950781504161602488233 214533095116375069496244999275178797568963072000000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p126

-- Index 48, exponent 1.
set_option maxRecDepth 4096 in
private lemma p127 : Nat.Prime 2857 := by
  apply cert 2857 11 12 [2, 2, 2, 3, 7, 17]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p128 : Nat.Prime 6883 := by
  apply cert 6883 2 13 [2, 3, 31, 37]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p129 : Nat.Prime 1927241 := by
  apply cert 1927241 11 21 [2, 2, 2, 5, 7, 6883]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p128] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p130 : Nat.Prime 1723 := by
  apply cert 1723 3 11 [2, 3, 7, 41]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p131 : Nat.Prime 17231 := by
  apply cert 17231 13 15 [2, 5, 1723]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p130] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p132 : Nat.Prime 103387 := by
  apply cert 103387 5 17 [2, 3, 17231]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p131] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p133 : Nat.Prime 58930591 := by
  apply cert 58930591 6 26 [2, 3, 5, 19, 103387]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p132] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p134 : Nat.Prime 12330215295317805947 := by
  apply cert 12330215295317805947 2 64 [2, 19, 2857, 1927241, 58930591]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p127, p129, p133] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p135 : Nat.Prime 172623014134449283259 := by
  apply cert 172623014134449283259 2 68 [2, 7, 12330215295317805947]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p134] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p136 : Nat.Prime 345246028268898566519 := by
  apply cert 345246028268898566519 13 69 [2, 172623014134449283259]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p135] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case48 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (48 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 48 1 282000222059796592919 63245806209101973600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p136

-- Index 49, exponent 2.
set_option maxRecDepth 4096 in
private lemma p137 : Nat.Prime 3259 := by
  apply cert 3259 3 12 [2, 3, 3, 181]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p138 : Nat.Prime 13037 := by
  apply cert 13037 2 14 [2, 2, 3259]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p137] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p139 : Nat.Prime 7151 := by
  apply cert 7151 7 13 [2, 5, 5, 11, 13]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p140 : Nat.Prime 14303 := by
  apply cert 14303 5 14 [2, 7151]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p139] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p141 : Nat.Prime 1058423 := by
  apply cert 1058423 7 21 [2, 37, 14303]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p140] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p142 : Nat.Prime 6287 := by
  apply cert 6287 7 13 [2, 7, 449]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p143 : Nat.Prime 9767 := by
  apply cert 9767 5 14 [2, 19, 257]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p144 : Nat.Prime 67957 := by
  apply cert 67957 2 17 [2, 2, 3, 7, 809]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p145 : Nat.Prime 1327472039 := by
  apply cert 1327472039 11 31 [2, 9767, 67957]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p143, p144] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p146 : Nat.Prime 58408769717 := by
  apply cert 58408769717 3 36 [2, 2, 11, 1327472039]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p145] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p147 : Nat.Prime 1129625606326781 := by
  apply cert 1129625606326781 2 51 [2, 2, 5, 967, 58408769717]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p146] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p148 : Nat.Prime 377573938250243006871382661 := by
  apply cert 377573938250243006871382661 3 89 [2, 2, 5, 17, 271, 577, 6287, 1129625606326781]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p142, p147] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p149 : Nat.Prime 41680117156613855760832564338434978489 := by
  apply cert 41680117156613855760832564338434978489 3 125 [2, 2, 2, 13037, 1058423, 377573938250243006871382661]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p138, p141, p148] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p150 : Nat.Prime 26258473808666729129324515533214036448071 := by
  apply cert 26258473808666729129324515533214036448071 3 135 [2, 3, 3, 5, 7, 41680117156613855760832564338434978489]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p149] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p151 : Nat.Prime 25208134856320059964151534911885474990148161 := by
  apply cert 25208134856320059964151534911885474990148161 11 145 [2, 2, 2, 2, 2, 2, 3, 5, 26258473808666729129324515533214036448071]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p150] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case49 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (49 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 49 2 15604058017022744466148977281125827189188161 9604076839297315498002557630759647800960000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p151

-- Index 56, exponent 3.
set_option maxRecDepth 4096 in
private lemma p152 : Nat.Prime 4573571 := by
  apply cert 4573571 2 23 [2, 5, 37, 47, 263]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p153 : Nat.Prime 26861 := by
  apply cert 26861 2 15 [2, 2, 5, 17, 79]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p154 : Nat.Prime 161167 := by
  apply cert 161167 3 18 [2, 3, 26861]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p153] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p155 : Nat.Prime 81872837 := by
  apply cert 81872837 2 27 [2, 2, 127, 161167]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p154] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p156 : Nat.Prime 6679 := by
  apply cert 6679 7 13 [2, 3, 3, 7, 53]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p157 : Nat.Prime 120223 := by
  apply cert 120223 6 17 [2, 3, 3, 6679]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p156] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p158 : Nat.Prime 539507 := by
  apply cert 539507 5 20 [2, 11, 137, 179]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p159 : Nat.Prime 10790141 := by
  apply cert 10790141 2 24 [2, 2, 5, 539507]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p158] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p160 : Nat.Prime 77833387286581 := by
  apply cert 77833387286581 2 47 [2, 2, 3, 5, 120223, 10790141]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p157, p159] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p161 : Nat.Prime 2113 := by
  apply cert 2113 5 12 [2, 2, 2, 2, 2, 2, 3, 11]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p162 : Nat.Prime 37139 := by
  apply cert 37139 2 16 [2, 31, 599]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p163 : Nat.Prime 1073521 := by
  apply cert 1073521 31 21 [2, 2, 2, 2, 3, 3, 3, 5, 7, 71]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p164 : Nat.Prime 3581 := by
  apply cert 3581 2 12 [2, 2, 5, 179]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p165 : Nat.Prime 82191113 := by
  apply cert 82191113 3 27 [2, 2, 2, 19, 151, 3581]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p164] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p166 : Nat.Prime 333677014824011 := by
  apply cert 333677014824011 2 49 [2, 5, 11, 13, 17, 167, 82191113]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p165] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p167 : Nat.Prime 71413373451669876463118757113 := by
  apply cert 71413373451669876463118757113 3 96 [2, 2, 2, 11, 61, 37139, 1073521, 333677014824011]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p162, p163, p166] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p168 : Nat.Prime 12071716648270275917325594702381521 := by
  apply cert 12071716648270275917325594702381521 3 114 [2, 2, 2, 2, 5, 2113, 71413373451669876463118757113]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p161, p167] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p169 : Nat.Prime 1084092116710339175062486862061615410491613818894452734319226496074679 := by
  apply cert 1084092116710339175062486862061615410491613818894452734319226496074679 23 230 [2, 41, 53, 709, 4573571, 81872837, 77833387286581, 12071716648270275917325594702381521]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p152, p155, p160, p168] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case56 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (56 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 56 3 591748242848160576162862823371062176951900724931704119769870464074679 492343873862178598899624038690553233539713093962748614549356032000000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p169

-- Index 77, exponent 1.
set_option maxRecDepth 4096 in
private lemma p170 : Nat.Prime 4583 := by
  apply cert 4583 5 13 [2, 29, 79]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p171 : Nat.Prime 806609 := by
  apply cert 806609 3 20 [2, 2, 2, 2, 11, 4583]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p170] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p172 : Nat.Prime 2311769 := by
  apply cert 2311769 3 22 [2, 2, 2, 19, 67, 227]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p173 : Nat.Prime 34870723597 := by
  apply cert 34870723597 2 36 [2, 2, 3, 3, 419, 2311769]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p172] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p174 : Nat.Prime 65171 := by
  apply cert 65171 2 16 [2, 5, 7, 7, 7, 19]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p175 : Nat.Prime 9905993 := by
  apply cert 9905993 3 24 [2, 2, 2, 19, 65171]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p174] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p176 : Nat.Prime 1781137165373 := by
  apply cert 1781137165373 2 41 [2, 2, 79, 569, 9905993]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p175] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p177 : Nat.Prime 1987505337026110797013793 := by
  apply cert 1987505337026110797013793 3 81 [2, 2, 2, 2, 2, 34870723597, 1781137165373]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p173, p176] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p178 : Nat.Prime 73744425850091533377950933665103 := by
  apply cert 73744425850091533377950933665103 5 106 [2, 23, 806609, 1987505337026110797013793]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p171, p177] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case77 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (77 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 77 1 61303359776139104182852056677903 12441066073952429195098876987200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p178

-- Index 96, exponent 1.
set_option maxRecDepth 4096 in
private lemma p179 : Nat.Prime 4049 := by
  apply cert 4049 3 12 [2, 2, 2, 2, 11, 23]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p180 : Nat.Prime 24258061 := by
  apply cert 24258061 6 25 [2, 2, 3, 3, 5, 19, 41, 173]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p181 : Nat.Prime 15518900460263 := by
  apply cert 15518900460263 5 44 [2, 79, 4049, 24258061]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p179, p180] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p182 : Nat.Prime 1092043 := by
  apply cert 1092043 2 21 [2, 3, 3, 3, 3, 3, 3, 7, 107]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p183 : Nat.Prime 3083 := by
  apply cert 3083 2 12 [2, 23, 67]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p184 : Nat.Prime 6387977 := by
  apply cert 6387977 3 23 [2, 2, 2, 7, 37, 3083]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p183] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p185 : Nat.Prime 9714516022751 := by
  apply cert 9714516022751 11 44 [2, 5, 5, 5, 7, 11, 79, 6387977]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p184] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p186 : Nat.Prime 30383228649038713319153 := by
  apply cert 30383228649038713319153 3 75 [2, 2, 2, 2, 179, 1092043, 9714516022751]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p182, p185] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p187 : Nat.Prime 4418089000986947559043789457061782529431 := by
  apply cert 4418089000986947559043789457061782529431 19 132 [2, 5, 937, 15518900460263, 30383228649038713319153]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p181, p186] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case96 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (96 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 96 1 3699322246041458103739317199996707235031 718766754945489455304472257065075294400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p187

-- Index 99, exponent 1.
set_option maxRecDepth 4096 in
private lemma p188 : Nat.Prime 2003 := by
  apply cert 2003 5 11 [2, 7, 11, 13]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p189 : Nat.Prime 4007 := by
  apply cert 4007 5 12 [2, 2003]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p188] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p190 : Nat.Prime 2327197 := by
  apply cert 2327197 6 22 [2, 2, 3, 19, 59, 173]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p191 : Nat.Prime 1926919117 := by
  apply cert 1926919117 5 31 [2, 2, 3, 3, 23, 2327197]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p190] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p192 : Nat.Prime 11561514703 := by
  apply cert 11561514703 5 34 [2, 3, 1926919117]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p191] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p193 : Nat.Prime 42453881989417 := by
  apply cert 42453881989417 5 46 [2, 2, 2, 3, 3, 3, 17, 11561514703]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p192] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p194 : Nat.Prime 541309 := by
  apply cert 541309 2 20 [2, 2, 3, 79, 571]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p195 : Nat.Prime 5413091 := by
  apply cert 5413091 6 23 [2, 5, 541309]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p194] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p196 : Nat.Prime 3258680783 := by
  apply cert 3258680783 5 32 [2, 7, 43, 5413091]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p195] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p197 : Nat.Prime 22619 := by
  apply cert 22619 2 15 [2, 43, 263]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p198 : Nat.Prime 53923697 := by
  apply cert 53923697 3 26 [2, 2, 2, 2, 149, 22619]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p197] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p199 : Nat.Prime 56943424033 := by
  apply cert 56943424033 7 36 [2, 2, 2, 2, 2, 3, 11, 53923697]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p198] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p200 : Nat.Prime 3340087949062034241103 := by
  apply cert 3340087949062034241103 3 72 [2, 3, 3, 3258680783, 56943424033]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p196, p199] <;> norm_num

set_option maxRecDepth 4096 in
private lemma p201 : Nat.Prime 430689078465424131398426421923562466714007 := by
  apply cert 430689078465424131398426421923562466714007 5 139 [2, 379, 4007, 42453881989417, 3340087949062034241103]
    (by decide) (by decide) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, p189, p193, p200] <;> norm_num

set_option maxRecDepth 4096 in
private lemma case99 : ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 (99 : ℕ), 1 / (n : ℚ)^r
    (s.num.natAbs + s.den).Prime := by
  exact witness 99 1 360968703235711654233892612988250163157207 69720375229712477164533808935312303556800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p201

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_mse_2931716_R1.H1 := by
  intro ht hu i hlo hhi
  let known : List ℕ := [14, 15, 16, 19, 20, 22, 23, 24, 25, 27, 29, 35, 36, 38, 39, 42, 48, 49, 56, 77, 96, 99]
  let trials : List (ℕ × ℕ) := [(13,34), (18,6), (26,12), (28,75), (30,8), (31,6), (33,7), (37,5), (41,121), (46,125), (51,3), (53,38), (58,14), (60,19), (61,3), (62,4), (67,20), (72,4), (74,5), (78,6), (82,7), (88,14), (89,30)]
  let remaining : List ℕ := [17, 21, 32, 34, 40, 43, 44, 45, 47, 50, 52, 54, 55, 57, 59, 63, 64, 65, 66, 68, 69, 70, 71, 73, 75, 76, 79, 80, 81, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 97, 98, 100]
  have cover : ∀ j : Fin 101, 13 ≤ j.val →
      j.val ∈ known ∨ j.val ∈ trials.map Prod.fst ∨ j.val ∈ remaining := by
    unfold known trials remaining
    decide +kernel
  rcases cover ⟨i, by omega⟩ hlo with h | h | h
  · change i ∈ known at h
    simp only [known, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case14
    · exact case15
    · exact case16
    · exact case19
    · exact case20
    · exact case22
    · exact case23
    · exact case24
    · exact case25
    · exact case27
    · exact case29
    · exact case35
    · exact case36
    · exact case38
    · exact case39
    · exact case42
    · exact case48
    · exact case49
    · exact case56
    · exact case77
    · exact case96
    · exact case99

  · change i ∈ trials.map Prod.fst at h
    obtain ⟨⟨n,r⟩,hm,eq⟩ := List.mem_map.mp h
    change n = i at eq
    subst n
    have pos : ∀ z ∈ trials, 1 ≤ z.2 := by unfold trials; decide +kernel
    exact of_test i r (pos (i,r) hm) (ht (i,r) hm)
  · obtain ⟨r,hr,hp⟩ := hu i h
    exact of_test i r hr hp

end OMA.R_mse_2931716_R1_H1_R1
