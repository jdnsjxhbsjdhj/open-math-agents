import OMAReductions.R_oeis_a152483_R1

-- Reduction oeis-a152483.R1.H1.R1 of step oeis-a152483.R1.H1
-- Credit: @k-karthik-pai

namespace OMA.R_oeis_a152483_R1_H1_R1

-- Source: https://oeis.org/A152483
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/158842 (parent)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351658 (bit lemmas)

/- It suffices to use products with one factor in {3,5,7}.
If at least two of these divide n, take out a common 3 or 5.
The quotient is even and still divisible by 5 or 7, so only
a restricted binary Goldbach statement is needed there.
Otherwise at least one of the pairs of distinct weights is
coprime to n. We only need one of the three linear forms. -/
def H1 : Prop := ∀ m : ℕ, 20000 < m → Even m → (5 ∣ m ∨ 7 ∣ m) →
  ∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ m = p+q

def H2 : Prop := ∀ n : ℕ, 100000 < n → Even n → ¬15 ∣ n → ¬21 ∣ n → ¬35 ∣ n →
  ∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧
    (n = 3*p+5*q ∨ n = 3*p+7*q ∨ n = 5*p+7*q)

open OMA.S_oeis_a152483

private theorem prod {p q : ℕ} (hp : p.Prime) (op : Odd p) (hq : q.Prime) (oq : Odd q) :
    IsOddSemiprime (p*q) := by
  refine ⟨op.mul oq,?_⟩
  rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq,
    Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
  rfl

private theorem times3 {p : ℕ} (h : p.Prime) (o : Odd p) : IsOddSemiprime (3*p) :=
  prod (by decide) ⟨1,rfl⟩ h o

private theorem times5 {p : ℕ} (h : p.Prime) (o : Odd p) : IsOddSemiprime (5*p) :=
  prod (by decide) ⟨2,rfl⟩ h o

private theorem times7 {p : ℕ} (h : p.Prime) (o : Odd p) : IsOddSemiprime (7*p) :=
  prod (by decide) ⟨3,rfl⟩ h o

private theorem large (gold : H1) (mixed : H2) (n : ℕ) (hn : 100000 < n) (ev : Even n) :
    ∃ a b : ℕ, IsOddSemiprime a ∧ IsOddSemiprime b ∧ n = a+b := by
  by_cases d15 : 15 ∣ n
  · obtain ⟨k,rfl⟩ := d15
    have ek : Even k := (Nat.even_mul.mp ev).resolve_left (by decide)
    obtain ⟨p,q,hp,op,hq,oq,e⟩ := gold (5*k) (by omega) (Nat.even_mul.mpr (.inr ek))
      (Or.inl ⟨k,rfl⟩)
    exact ⟨3*p,3*q,times3 hp op,times3 hq oq,by omega⟩
  by_cases d21 : 21 ∣ n
  · obtain ⟨k,rfl⟩ := d21
    have ek : Even k := (Nat.even_mul.mp ev).resolve_left (by decide)
    obtain ⟨p,q,hp,op,hq,oq,e⟩ := gold (7*k) (by omega) (Nat.even_mul.mpr (.inr ek))
      (Or.inr ⟨k,rfl⟩)
    exact ⟨3*p,3*q,times3 hp op,times3 hq oq,by omega⟩
  by_cases d35 : 35 ∣ n
  · obtain ⟨k,rfl⟩ := d35
    have ek : Even k := (Nat.even_mul.mp ev).resolve_left (by decide)
    obtain ⟨p,q,hp,op,hq,oq,e⟩ := gold (7*k) (by omega) (Nat.even_mul.mpr (.inr ek))
      (Or.inr ⟨k,rfl⟩)
    exact ⟨5*p,5*q,times5 hp op,times5 hq oq,by omega⟩
  obtain ⟨p,q,hp,op,hq,oq,e⟩ := mixed n hn ev d15 d21 d35
  rcases e with e|e|e
  · exact ⟨3*p,5*q,times3 hp op,times5 hq oq,e⟩
  · exact ⟨3*p,7*q,times3 hp op,times7 hq oq,e⟩
  · exact ⟨5*p,7*q,times5 hp op,times7 hq oq,e⟩

/- A sparse certificate for the finite interval. Store factor pairs,
and check the even positions of the sumset by shifts and unions. -/
private theorem stripe {d k i : ℕ} (hd : 0 < d) (hi : i < k) :
    Nat.testBit ((2^(d*k)-1)/(2^d-1)) (d*i) = true := by
  let w := 2^d - 1
  let F := fun j : ℕ => (2^(d*j)-1)/w
  have ht : 1 < 2^d := Nat.one_lt_pow hd.ne' (by decide)
  have hw : 0 < w := by dsimp [w]; omega
  have ht' : 2^d = w+1 := by dsimp [w]; omega
  have step (j : ℕ) (ih : 2^(d*j) = w*F j + 1) : F (j+1) = 2^d * F j + 1 := by
    apply Nat.div_eq_of_eq_mul_right hw
    apply Nat.sub_eq_of_eq_add
    rw [Nat.mul_succ, pow_add, ih, ht']
    ring
  have eq (j : ℕ) : 2^(d*j) = w * F j + 1 := by
    induction j with
    | zero => simp [F]
    | succ j ih =>
      rw [step j ih, Nat.mul_succ, pow_add, ih, ht']
      ring
  change (F k).testBit (d*i) = true
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [step k (eq k), Nat.mul_zero, Nat.testBit_two_pow_mul_add _ ht, if_pos hd]
      decide
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [step k (eq k), Nat.testBit_two_pow_mul_add _ ht, Nat.mul_succ,
        if_neg (by omega), Nat.add_sub_cancel]
      exact ih (by omega)

private theorem bit_union {α : Type} (xs : List α) (f : α → ℕ) (i : ℕ) :
    (xs.foldr (fun t u => f t ||| u) 0).testBit i = true ↔
      ∃ t ∈ xs, (f t).testBit i = true := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h|⟨s,hs,hh⟩)
      · exact ⟨t,Or.inl rfl,h⟩
      · exact ⟨s,Or.inr hs,hh⟩
    · rintro ⟨s,rfl|hs,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨s,hs,h⟩

private theorem seed_prime {p : ℕ} (hp : p < 40401)
    (h : (if p ≤ 200 then decide p.Prime else decide (p.Coprime (Nat.factorial 200))) = true) :
    p.Prime := by
  split at h
  · exact of_decide_eq_true h
  · have hc : p.Coprime (Nat.factorial 200) := of_decide_eq_true h
    have hm := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have := Nat.pow_le_pow_left (show 201 ≤ p.minFac by omega) 2
    omega

private def ok (p : ℕ) : Bool :=
  decide (p < 40401) &&
    (if p ≤ 200 then decide p.Prime else decide (p.Coprime (Nat.factorial 200)))

private def addChoices (m : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldr (fun p acc => (m <<< p) ||| acc) 0

private theorem choose {m n : ℕ} {xs : List ℕ} (h : (addChoices m xs).testBit n = true) :
    ∃ p ∈ xs, ∃ t, n = p+t ∧ m.testBit t = true := by
  obtain ⟨p,hp,hit⟩ := (bit_union xs (fun p => m <<< p) n).mp h
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  exact ⟨p,hp,n-p,by omega,hit.2⟩

private def bits (xs : List ℕ) : ℕ :=
  xs.foldr (fun a m => 2^a ||| m) 0

private theorem owns (xs : List ℕ) (i : ℕ) :
    (bits xs).testBit i = true ↔ i ∈ xs := by
  unfold bits
  rw [bit_union xs (fun a => 2^a)]
  simp [Nat.testBit_two_pow]

private theorem ok_sound {p : ℕ} (h : ok p = true) : p.Prime := by
  rw [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  exact seed_prime h.1 h.2

private def valid (t : ℕ × ℕ) : Bool :=
  ok t.1 && decide (t.1 % 2 = 1) && ok t.2 && decide (t.2 % 2 = 1)

private def values (xs : List (ℕ × ℕ)) := xs.map (fun t => t.1*t.2)

private theorem value_sound {xs : List (ℕ × ℕ)} (h : xs.all valid = true)
    {a : ℕ} (ha : a ∈ values xs) : IsOddSemiprime a := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  have he := List.all_eq_true.mp h t ht
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at he
  exact prod (ok_sound he.1.1.1) (Nat.odd_iff.mpr he.1.1.2)
    (ok_sound he.1.2) (Nat.odd_iff.mpr he.2)

private def exceptions : List ℕ :=
  [0,2,4,6,8,10,12,14,16,20,22,26,28,32,38,52,62]

private def covers (mask : ℕ) (xs : List (ℕ × ℕ)) : Prop :=
  xs.all valid = true ∧
  mask &&& (bits exceptions ||| addChoices (bits (values xs)) (values xs)) = mask

private theorem uncovered (mask n : ℕ) (xs : List (ℕ × ℕ))
    (hit : mask.testBit n = true) (h : covers mask xs)
    (bad : ¬ ∃ a b : ℕ, IsOddSemiprime a ∧ IsOddSemiprime b ∧ n = a+b) :
    n ∈ exceptions := by
  have he := congrArg (fun b : ℕ => b.testBit n) h.2
  change (mask &&& (bits exceptions ||| addChoices (bits (values xs)) (values xs))).testBit n =
    mask.testBit n at he
  rw [Nat.testBit_and,hit,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at he
  rcases he with he|he
  · exact (owns exceptions n).mp he
  obtain ⟨a,ha,b,e,hb⟩ := choose he
  exact (bad ⟨a,b,value_sound h.1 ha,value_sound h.1 ((owns _ _).mp hb),e⟩).elim

private def maskEven (k : ℕ) : ℕ := (2^(2*k)-1)/(2^2-1)

private theorem bitEven (n k : ℕ) (ev : Even n) (hi : n < 2*k) :
    (maskEven k).testBit n = true := by
  obtain ⟨i,hi'⟩ := ev
  rw [show n = 2*i by omega]
  exact stripe (by decide) (by omega)

private def pairs : List (ℕ × ℕ) :=
  [(3, 3), (3, 5), (3, 7), (5, 5), (3, 11), (5, 7), (3, 13), (7, 7), (5, 11), (3, 19), (7, 11),
  (3, 29), (7, 13), (3, 31), (7, 17), (3, 41), (7, 19), (5, 29), (3, 61), (3, 71), (5, 43), (3,
  73), (3, 79), (3, 83), (5, 53), (3, 103), (3, 107), (3, 109), (5, 67), (7, 53), (5, 79), (5,
  83), (7, 61), (5, 89), (3, 157), (7, 71), (5, 107), (5, 109), (3, 191), (7, 83), (3, 197), (7,
  97), (3, 227), (5, 137), (5, 139), (3, 239), (3, 257), (3, 271), (3, 281), (3, 283), (5, 173),
  (7, 127), (5, 181), (3, 307), (3, 313), (5, 191), (7, 139), (5, 197), (7, 149), (3, 373), (5,
  229), (7, 167), (3, 401), (5, 241), (5, 257), (5, 263), (5, 269), (7, 197), (3, 479), (7,
  211), (3, 499), (3, 503), (5, 313), (3, 523), (7, 239), (5, 337), (3, 607), (7, 269), (3,
  631), (7, 271), (3, 641), (3, 683), (7, 293), (5, 421), (3, 709), (5, 433), (3, 751), (3,
  757), (5, 461), (3, 769), (3, 797), (5, 487), (5, 503), (5, 509), (3, 853), (5, 521), (7,
  379), (5, 541), (3, 911), (3, 941), (5, 569), (5, 571), (7, 409), (3, 971), (7, 431), (3,
  1009), (3, 1049), (3, 1063), (3, 1093), (3, 1097), (3, 1123), (3, 1151), (5, 691), (3, 1163),
  (5, 701), (3, 1171), (7, 521), (5, 733), (5, 739), (3, 1237), (5, 761), (3, 1277), (7, 563),
  (7, 569), (5, 797), (5, 839), (3, 1409), (5, 853), (3, 1459), (5, 883), (3, 1481), (5, 911),
  (7, 673), (3, 1571), (7, 677), (3, 1601), (3, 1613), (3, 1627), (5, 977), (7, 709), (5, 1009),
  (7, 733), (3, 1733), (3, 1741), (7, 757), (7, 773), (5, 1097), (3, 1907), (3, 1931), (7, 839),
  (3, 1979), (3, 1987), (3, 1993), (3, 1997), (3, 1999), (5, 1217), (3, 2039), (5, 1237), (7,
  887), (3, 2131), (5, 1291), (3, 2153), (3, 2179), (7, 937), (7, 971), (5, 1361), (5, 1381),
  (3, 2309), (3, 2351), (7, 1009), (7, 1021), (5, 1451), (3, 2441), (7, 1051), (5, 1481), (5,
  1511), (3, 2543), (7, 1091), (5, 1531), (5, 1543), (5, 1579), (3, 2647), (3, 2689), (5, 1621),
  (3, 2713), (7, 1181), (3, 2767), (5, 1669), (5, 1697), (7, 1213), (3, 2861), (7, 1237), (3,
  2903), (3, 2953), (7, 1283), (7, 1289), (7, 1291), (3, 3041), (3, 3109), (3, 3119), (3, 3163),
  (3, 3191), (7, 1373), (5, 1933), (3, 3229), (3, 3299), (3, 3307), (3, 3319), (7, 1427), (7,
  1433), (7, 1439), (5, 2063), (3, 3457), (3, 3517), (3, 3527), (3, 3547), (3, 3581), (7, 1543),
  (3, 3613), (5, 2213), (5, 2221), (5, 2237), (5, 2239), (3, 3739), (5, 2273), (3, 3851), (3,
  3889), (5, 2339), (5, 2377), (7, 1709), (7, 1721), (7, 1723), (5, 2467), (3, 4153), (7, 1789),
  (5, 2531), (5, 2551), (3, 4259), (3, 4337), (7, 1867), (3, 4357), (3, 4373), (7, 1877), (5,
  2647), (5, 2699), (3, 4517), (3, 4549), (5, 2741), (5, 2749), (5, 2753), (3, 4637), (5, 2789),
  (7, 2017), (3, 4721), (3, 4733), (7, 2039), (5, 2857), (3, 4789), (7, 2053), (7, 2063), (7,
  2081), (5, 2953), (5, 2969), (7, 2131), (3, 4993), (5, 3049), (7, 2179), (5, 3083), (3, 5171),
  (7, 2221), (5, 3137), (3, 5281), (7, 2267), (5, 3229), (5, 3299), (3, 5503), (5, 3313), (3,
  5527), (7, 2389), (5, 3359), (3, 5701), (5, 3461), (7, 2503), (3, 5903), (5, 3559), (5, 3593),
  (7, 2591), (7, 2609), (3, 6089), (7, 2633), (3, 6211), (7, 2671), (5, 3769), (3, 6329), (5,
  3803), (3, 6343), (7, 2731), (3, 6449), (3, 6491), (5, 3923), (7, 2837), (3, 6637), (3, 6653),
  (5, 4003), (5, 4027), (3, 6719), (5, 4073), (3, 6791), (7, 2917), (3, 6823), (3, 6827), (3,
  6911), (3, 6977), (3, 7013), (5, 4219), (3, 7039), (7, 3023), (5, 4243), (3, 7213), (3, 7219),
  (3, 7309), (3, 7333), (3, 7351), (5, 4421), (7, 3167), (5, 4519), (3, 7577), (3, 7591), (5,
  4621), (7, 3359), (7, 3361), (7, 3371), (3, 7963), (5, 4787), (7, 3461), (7, 3463), (3, 8081),
  (3, 8167), (7, 3541), (3, 8273), (3, 8291), (7, 3559), (5, 4993), (7, 3571), (5, 5009), (3,
  8419), (3, 8443), (3, 8447), (3, 8467), (3, 8537), (3, 8609), (5, 5179), (5, 5231), (3, 8719),
  (5, 5237), (7, 3761), (3, 8807), (7, 3863), (5, 5417), (3, 9109), (7, 3911), (7, 3917), (3,
  9181), (5, 5563), (3, 9349), (3, 9439), (7, 4049), (7, 4057), (5, 5693), (3, 9491), (5, 5701),
  (5, 5717), (5, 5743), (3, 9587), (5, 5783), (3, 9679), (5, 5821), (3, 9743), (3, 9851), (7,
  4229), (7, 4231), (3, 9929), (5, 6043), (5, 6053), (3, 10093), (7, 4337), (5, 6113), (5,
  6133), (5, 6151), (7, 4397), (3, 10271), (3, 10273), (3, 10321), (5, 6211), (7, 4483), (7,
  4507), (7, 4517), (7, 4519), (5, 6353), (3, 10607), (3, 10627), (3, 10657), (5, 6421), (7,
  4591), (5, 6469), (3, 10847), (3, 10853), (3, 10861), (7, 4657), (5, 6563), (3, 10939), (5,
  6637), (7, 4793), (3, 11251), (5, 6761), (3, 11311), (5, 6791), (3, 11437), (5, 6899), (3,
  11633), (7, 4993), (7, 5023), (5, 7057), (5, 7069), (5, 7103), (3, 11863), (7, 5099), (3,
  11903), (3, 11939), (7, 5119), (3, 11969), (3, 12011), (3, 12251), (3, 12289), (7, 5281), (5,
  7417), (7, 5309), (3, 12491), (3, 12589), (5, 7561), (7, 5407), (5, 7649), (7, 5471), (7,
  5483), (5, 7687), (3, 12899), (7, 5531), (3, 12959), (3, 12967), (3, 13127), (3, 13151), (5,
  7937), (7, 5689), (5, 8059), (5, 8111), (7, 5839), (7, 5843), (5, 8221), (3, 13709), (7,
  5897), (5, 8269), (3, 13879), (3, 14029), (3, 14051), (5, 8461), (5, 8467), (5, 8521), (5,
  8537), (7, 6101), (3, 14303), (3, 14407), (7, 6197), (5, 8677), (7, 6199), (3, 14533), (7,
  6247), (7, 6277), (3, 14669), (3, 14753), (3, 14923), (3, 15083), (7, 6481), (3, 15149), (3,
  15173), (3, 15193), (5, 9137), (3, 15329), (3, 15427), (3, 15443), (5, 9281), (5, 9323), (7,
  6673), (5, 9343), (3, 15601), (3, 15643), (7, 6733), (7, 6803), (3, 15889), (5, 9551), (7,
  6823), (7, 6827), (7, 6829), (3, 16007), (7, 6869), (3, 16187), (5, 9719), (7, 6949), (3,
  16231), (7, 6967), (7, 6977), (5, 9803), (3, 16369), (3, 16417), (3, 16477), (5, 9901), (5,
  9923), (5, 9929), (3, 16561), (7, 7109), (5, 9967), (7, 7127), (3, 16661), (3, 16693), (3,
  16699), (3, 16729), (3, 16741), (3, 16763), (5, 10061), (7, 7187), (5, 10079), (3, 16823), (7,
  7211), (3, 16843), (3, 16927), (5, 10177), (3, 16987), (5, 10211), (7, 7331), (5, 10273), (5,
  10477), (7, 7529), (3, 17579), (7, 7573), (5, 10639), (5, 10687), (3, 17891), (5, 10739), (7,
  7673), (3, 17923), (5, 10789), (5, 10799), (3, 18041), (5, 10867), (3, 18149), (3, 18307), (5,
  10993), (3, 18371), (7, 7919), (3, 18481), (7, 7951), (7, 7963), (7, 8011), (3, 18839), (5,
  11321), (7, 8087), (3, 19013), (7, 8161), (7, 8221), (7, 8231), (5, 11527), (3, 19309), (3,
  19417), (3, 19553), (3, 19687), (5, 11939), (3, 19979), (3, 20071), (3, 20323), (5, 12203),
  (3, 20369), (7, 8731), (5, 12269), (3, 20507), (3, 20611), (7, 8839), (3, 20641), (7, 8867),
  (3, 20731), (7, 8887), (5, 12487), (3, 20963), (3, 21019), (5, 12671), (3, 21179), (5, 12743),
  (5, 12781), (7, 9133), (3, 21313), (3, 21317), (3, 21323), (3, 21377), (5, 12853), (3, 21433),
  (5, 12967), (7, 9277), (7, 9281), (7, 9311), (3, 21737), (7, 9337), (7, 9349), (3, 21821), (5,
  13163), (7, 9413), (7, 9439), (3, 22229), (5, 13339), (7, 9539), (5, 13381), (3, 22303), (5,
  13421), (3, 22381), (5, 13457), (3, 22651), (3, 22807), (5, 13751), (5, 13807), (3, 23021),
  (3, 23099), (5, 13933), (3, 23269), (5, 14033), (7, 10037), (3, 23549), (3, 23603), (7,
  10139), (3, 23689), (5, 14303), (3, 23887), (7, 10243), (7, 10247), (5, 14347), (3, 23977),
  (3, 24001), (3, 24071), (5, 14627), (3, 24481), (7, 10499), (7, 10657), (3, 24967), (3,
  24977), (7, 10711), (7, 10733), (5, 15073), (7, 10781), (3, 25253), (5, 15173), (3, 25673),
  (3, 25679), (5, 15443), (3, 25763), (7, 11069), (7, 11071), (7, 11087), (5, 15629), (5,
  15667), (5, 15679), (3, 26297), (3, 26431), (3, 26489), (3, 26497), (5, 15901), (3, 26539),
  (3, 26557), (7, 11393), (5, 15973), (5, 16063), (7, 11489), (7, 11633), (7, 11677), (3,
  27271), (5, 16363), (5, 16411), (3, 27431), (7, 11789), (5, 16529), (7, 11831), (5, 16633),
  (3, 27809), (5, 16699), (7, 11933), (7, 11953), (7, 12043), (5, 16883), (7, 12107), (7,
  12253), (3, 28687), (3, 28697), (5, 17419), (5, 17539), (7, 12553), (7, 12569), (3, 29437),
  (3, 29803), (3, 30259), (7, 12973), (3, 30593), (7, 13147), (3, 30713), (7, 13219), (3,
  30859), (3, 31121), (3, 31379), (3, 31481), (5, 19013), (5, 19051), (5, 19139), (5, 19163),
  (5, 19213), (3, 32933)]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 5000000 in
private theorem verified : covers (maskEven 50001) pairs := by
  unfold covers
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a152483_R1.H1 := by
  intro gold mixed n h
  obtain ⟨pos,ev,bad⟩ := h
  by_cases hi : 100000 < n
  · exact (bad (large gold mixed n hi ev)).elim
  have mem := uncovered _ n pairs (bitEven n 50001 ev (by omega)) verified bad
  simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem.resolve_left pos.ne'

end OMA.R_oeis_a152483_R1_H1_R1
