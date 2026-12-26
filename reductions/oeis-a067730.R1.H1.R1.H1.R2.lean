import OMAReductions.R_oeis_a067730_R1_H1_R1
import Mathlib

-- Reduction oeis-a067730.R1.H1.R1.H1.R2 of step oeis-a067730.R1.H1.R1.H1
-- Credit: @Genbox
-- Following @loopstudioapp's Pell split, descend both signs by 1+√2.
-- The index modulo six gives two pairs of lists of possible prime divisors.
-- Use the Euler product bound from the first reduction with cutoff 521.

open ArithmeticFunction

namespace OMA.R_oeis_a067730_R1_H1_R1_H1_R2

private lemma pell_reach (n k m : ℕ) (hn : 470 < n) (hnm : n = 2^k*m)
    (hm : IsSquare m) (hs : IsSquare (n-1) ∨ IsSquare (n+1)) :
    ∃ t : ℕ, n = 2 * (((fun a : ℕ × ℕ => (a.1+2*a.2, a.1+a.2))^[t] (1,0)).2)^2 := by
  obtain ⟨s, side⟩ : ∃ s : ℕ, s^2+1 = n ∨ s^2 = n+1 := by
    rcases hs with ⟨s, he⟩ | ⟨s, he⟩
    · exact ⟨s, Or.inl (by rw [sq]; omega)⟩
    · exact ⟨s, Or.inr (by rw [sq]; omega)⟩
  obtain ⟨u, rfl⟩ := hm
  let y := 2^(k/2)*u
  have two : n = 2*y^2 := by
    rcases Nat.mod_two_eq_zero_or_one k with he | ho
    · have eq : n = y^2 := by
        rw [hnm, show k = k/2*2 by omega, pow_mul]
        unfold y
        ring
      have adjacent (a b : ℕ) (e : a^2+1 = b^2) (big : 1 < b^2) : False := by
        have lt : a < b := by nlinarith
        have pos : 0 < a := by
          by_contra! h
          rw [show a = 0 by omega] at e
          omega
        have gap := Nat.pow_le_pow_left (show a+1 ≤ b by omega) 2
        nlinarith
      exfalso
      rcases side with h | h
      · exact adjacent s y (by omega) (by omega)
      · exact adjacent y s (by omega) (by omega)
    · rw [hnm, show k = k/2*2+1 by omega, pow_succ, pow_mul]
      unfold y
      ring
  let F := fun a : ℕ × ℕ => (a.1+2*a.2, a.1+a.2)
  have reach (b : ℕ) : ∀ a : ℕ, a^2+1 = 2*b^2 ∨ a^2 = 2*b^2+1 →
      ∃ t : ℕ, F^[t] (1,0) = (a,b) := by
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro a eq
      by_cases z : b = 0
      · subst b
        have ha : a = 1 := by rcases eq with e | e <;> nlinarith
        exact ⟨0, by rw [ha]; rfl⟩
      have low : b ≤ a := by
        by_contra! h
        rcases eq with e | e <;> nlinarith
      have high : a < 2*b := by
        by_contra! h
        have hb : 1 ≤ b := by omega
        have hs := Nat.pow_le_pow_left h 2
        rcases eq with e | e <;> nlinarith
      have down : (2*b-a)^2+1 = 2*(a-b)^2 ∨ (2*b-a)^2 = 2*(a-b)^2+1 := by
        zify [high.le, low] at eq ⊢
        rcases eq with e | e
        · right; linarith
        · left; linarith
      obtain ⟨t, ht⟩ := ih (a-b) (by omega) (2*b-a) down
      refine ⟨t+1, ?_⟩
      rw [Function.iterate_succ_apply', ht]
      simp only [F, Prod.mk.injEq]
      omega
  rw [two] at side
  obtain ⟨t, ht⟩ := reach y s side
  refine ⟨t, ?_⟩
  change n = 2 * (F^[t] (1,0)).2^2
  rw [ht]
  exact two


open OMA.OddSigmaHelpers ArithmeticFunction

private lemma pell_euler (m B K : ℕ) (L : List ℕ) (hm : m ≠ 0) (hb : 1 < B)
    (hc : m.primeFactors.card ≤ K)
    (small : ∀ p ∈ m.primeFactors, p < B → p ∈ L)
    (valid : ∀ p ∈ L, 1 < p ∧ p < B) :
    (sigma 1 m : ℚ) ≤ (m : ℚ) * (((B:ℚ)/(B-1))^K *
      (L.map fun p : ℕ => ((p:ℚ)*(B-1))/((p-1)*B)).prod) := by
  let b := (B:ℚ)/(B-1)
  let w (p : ℕ) := ((p:ℚ)*(B-1))/((p-1)*B)
  have hB : 1 < (B : ℚ) := by exact_mod_cast hb
  have den := sub_pos.mpr hB
  have b1 : 1 ≤ b := (one_le_div den).mpr (by linarith)
  have w1 (p : ℕ) (hp : p ∈ L) : 1 ≤ w p := by
    have low : 1 < (p : ℚ) := by exact_mod_cast (valid p hp).1
    have high : (p : ℚ) < B := by exact_mod_cast (valid p hp).2
    exact (one_le_div (mul_pos (sub_pos.mpr low) (by linarith : 0 < (B:ℚ)))).mpr
      (by nlinarith)
  have prod_bound (R : List ℕ) (ok : ∀ p ∈ R, 1 ≤ w p)
      (s : Finset ℕ) (incl : ∀ p ∈ s, p ∈ R) :
      (∏ p ∈ s, w p) ≤ (R.map w).prod := by
    induction R generalizing s with
    | nil =>
      have : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
        simpa using incl p hp
      simp [this]
    | cons p R ih =>
      have hp := ok p (by simp)
      have rest := ih (fun q hq => ok q (List.mem_cons_of_mem _ hq))
      rw [List.map_cons, List.prod_cons]
      by_cases mem : p ∈ s
      · rw [← Finset.mul_prod_erase _ _ mem]
        apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hp)
        refine rest _ fun q hq => ?_
        obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hq
        exact (List.mem_cons.mp (incl q hs)).resolve_left hne
      · have sub (q : ℕ) (hq : q ∈ s) : q ∈ R := by
          exact (List.mem_cons.mp (incl q hq)).resolve_left (by rintro rfl; contradiction)
        have pos := Finset.one_le_prod (s := s) (f := w) fun q hq => ok q (incl q hq)
        exact (rest s sub).trans
          (le_mul_of_one_le_left (zero_le_one.trans (pos.trans (rest s sub))) hp)
  have main := sigma_upper hm (fun p => b * (if p < B then w p else 1)) (by
    intro p hp
    have low : 1 < (p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have dp := sub_pos.mpr low
    have bound : (p:ℚ)/(p-1) ≤ b * (if p < B then w p else 1) := by
      by_cases h : p < B
      · rw [if_pos h]
        apply le_of_eq
        dsimp [b, w]
        field_simp
      · have ge : (B:ℚ) ≤ p := by exact_mod_cast le_of_not_gt h
        rw [if_neg h, mul_one]
        exact (div_le_div_iff₀ dp den).mpr (by nlinarith)
    refine ⟨((one_le_div dp).mpr (by linarith)).trans bound, ?_⟩
    linarith only [(div_le_iff₀ dp).mp bound])
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_filter, mul_comm _ (m:ℚ)] at main
  have sub (p : ℕ) (hp : p ∈ m.primeFactors.filter (· < B)) : p ∈ L :=
    small p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  apply main.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact mul_le_mul (pow_le_pow_right₀ b1 hc) (prod_bound L w1 _ sub)
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (w1 p (sub p hp)))
    (pow_nonneg (zero_le_one.trans b1) _)

private lemma pell_joint (n K : ℕ) (L R : List ℕ) (hn : 470 < n) (he : Even n)
    (smallL : ∀ p ∈ (n-1).primeFactors, p < 521 → p ∈ L)
    (smallR : ∀ p ∈ (n+1).primeFactors, p < 521 → p ∈ R)
    (valid : ∀ p ∈ L ++ R, 1 < p ∧ p < 521)
    (cert : let w := fun S : List ℕ =>
        (S.map fun p : ℕ => ((p:ℚ)*(521-1))/((p-1)*521)).prod
      0 ≤ w L ∧ w L ≤ w R ∧ w L + w R * (521/520:ℚ)^K < (7*471:ℚ)/(2*472))
    (eq : sigma 1 (n-1) + sigma 1 (n+1) = sigma 1 (2*n)) :
    K < (n-1).primeFactors.card + (n+1).primeFactors.card := by
  by_contra! hK
  let w (S : List ℕ) := (S.map fun p : ℕ => ((p:ℚ)*(521-1))/((p-1)*521)).prod
  let b := (521/520:ℚ)
  let x := b ^ (n-1).primeFactors.card
  let y := b ^ (n+1).primeFactors.card
  change 0 ≤ w L ∧ w L ≤ w R ∧ w L + w R * b^K < (7*471:ℚ)/(2*472) at cert
  obtain ⟨hl, hlr, limit⟩ := cert
  have hr := hl.trans hlr
  have hb : 1 ≤ b := by norm_num [b]
  have hx : 1 ≤ x := one_le_pow₀ hb
  have hy : 1 ≤ y := one_le_pow₀ hb
  have hxy : x * y ≤ b ^ K := by
    unfold x y
    rw [← pow_add]
    exact pow_le_pow_right₀ hb hK
  have sum : x * w L + y * w R < (7*471:ℚ)/(2*472) := by
    have d := sub_nonneg.mpr (hlr.trans (le_mul_of_one_le_left hr hy))
    have debt := mul_nonneg (sub_nonneg.mpr hx) d
    linarith only [limit, debt, mul_le_mul_of_nonneg_left hxy hr]
  have left := pell_euler (n-1) 521 _ L (by omega) (by decide) le_rfl smallL
    (fun p hp => valid p (List.mem_append.mpr (Or.inl hp)))
  have right := pell_euler (n+1) 521 _ R (by omega) (by decide) le_rfl smallR
    (fun p hp => valid p (List.mem_append.mpr (Or.inr hp)))
  simp only [Nat.cast_ofNat, show (521:ℚ)/(521-1) = b by norm_num [b]] at left right
  change (sigma 1 (n-1) : ℚ) ≤ ((n-1:ℕ):ℚ) * (x * w L) at left
  change (sigma 1 (n+1) : ℚ) ≤ ((n+1:ℕ):ℚ) * (y * w R) at right
  have le : ((n-1:ℕ):ℚ) ≤ ((n+1:ℕ):ℚ) := by exact_mod_cast (show n-1 ≤ n+1 by omega)
  have lh := left.trans (mul_le_mul_of_nonneg_right le (mul_nonneg (zero_le_one.trans hx) hl))
  have up := add_le_add lh right
  rw [← mul_add] at up
  have strict := up.trans_lt (mul_lt_mul_of_pos_left sum (by positivity))
  rw [Nat.cast_add, Nat.cast_one] at strict
  have down := sigma_double (by omega : 0 < n) he
  rw [← eq] at down
  have low : 7*(n:ℚ) ≤ 2*((sigma 1 (n-1):ℚ) + sigma 1 (n+1)) := by exact_mod_cast down
  have floorN : (471:ℚ) ≤ n := by exact_mod_cast (show 471 ≤ n by omega)
  linarith only [strict, low, floorN]


open Finset in
private lemma pell_lower (m B : ℕ) (L : List ℕ) (hm : m ≠ 0) (hb : 1 < B)
    (small : ∀ p ∈ m.primeFactors, p < B → p ∈ L)
    (valid : ∀ p ∈ L, 1 < p ∧ p < B) (nd : L.Nodup) :
    B^m.primeFactors.card * L.prod ≤ m * B^L.length := by
  let P := m.primeFactors
  let S := L.toFinset
  let U := P ∪ S
  have ps : P ⊆ U := subset_union_left
  have ss : S ⊆ U := subset_union_right
  have lower : B^(U \ S).card ≤ ∏ p ∈ U \ S, p := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    obtain ⟨hu, hs⟩ := mem_sdiff.mp hp
    have inP := (mem_union.mp hu).resolve_right hs
    exact le_of_not_gt fun h => hs (List.mem_toFinset.mpr (small p inP h))
  have upper : (∏ p ∈ U \ P, p) ≤ B^(U \ P).card := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    obtain ⟨hu, hP⟩ := mem_sdiff.mp hp
    have inS := (mem_union.mp hu).resolve_left hP
    exact (valid p (List.mem_toFinset.mp inS)).2.le
  have listprod : (∏ p ∈ S, p) = L.prod := by
    simpa using List.prod_toFinset id nd
  have combined : B^(U \ S).card * L.prod ≤ B^(U \ P).card * m := by
    rw [← listprod]
    refine (Nat.mul_le_mul_right _ lower).trans ?_
    rw [prod_sdiff ss, ← prod_sdiff ps]
    exact Nat.mul_le_mul upper (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m))
  have balance : B^(U \ P).card * B^P.card = B^(U \ S).card * B^L.length := by
    rw [← List.toFinset_card_of_nodup nd, ← pow_add, ← pow_add, card_sdiff_add_card_eq_card ps,
      card_sdiff_add_card_eq_card ss]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B^(U \ S).card by positivity)
  change B^(U \ S).card * (B^P.card * L.prod) ≤ _
  calc
    _ = B^P.card * (B^(U \ S).card * L.prod) := by ac_rfl
    _ ≤ B^P.card * (B^(U \ P).card * m) := Nat.mul_le_mul_left _ combined
    _ = m * (B^(U \ P).card * B^P.card) := by ac_rfl
    _ = _ := by rw [balance]; ac_rfl


private lemma pell_period (p d t : ℕ) (hp : 1 < p) (hd : 0 < d)
    (period : let F := fun a : ℕ × ℕ => (a.1+2*a.2, a.1+a.2)
              (F^[d] (1,0)).2 % p = 0 ∧ (F^[d] (1,0)).1 ^ 2 % p = 1) :
    let F := fun a : ℕ × ℕ => (a.1+2*a.2, a.1+a.2)
    (2 * (F^[t] (1,0)).2 ^ 2) % p = (2 * (F^[t%d] (1,0)).2 ^ 2) % p := by
  let F := fun a : ℕ × ℕ => (a.1+2*a.2, a.1+a.2)
  let a := fun i : ℕ => F^[i] (1,0)
  change (a d).2 % p = 0 ∧ (a d).1 ^ 2 % p = 1 at period
  have sq : (a d).1 ^ 2 ≡ 1 [MOD p] := period.2.trans (Nat.mod_eq_of_lt hp).symm
  have step (i : ℕ) : a (i+1) = ((a i).1+2*(a i).2, (a i).1+(a i).2) :=
    Function.iterate_succ_apply' F i (1,0)
  have scale (i : ℕ) :
      (a (d+i)).1 ≡ (a d).1 * (a i).1 [MOD p] ∧
      (a (d+i)).2 ≡ (a d).1 * (a i).2 [MOD p] := by
    induction i with
    | zero =>
      rw [show a 0 = (1,0) from rfl, Nat.add_zero, mul_one, mul_zero]
      exact ⟨Nat.ModEq.refl _, period.1.trans (Nat.zero_mod p).symm⟩
    | succ i ih =>
      rw [← Nat.add_assoc, step (d+i), step i]
      dsimp only
      rw [mul_add, mul_add, mul_left_comm (a d).1 2]
      exact ⟨ih.1.add (ih.2.mul_left 2), ih.1.add ih.2⟩
  have shift (i : ℕ) : (a (d+i)).2 ^ 2 ≡ (a i).2 ^ 2 [MOD p] := by
    apply ((scale i).2.pow 2).trans
    rw [mul_pow]
    simpa only [one_mul] using sq.mul_right ((a i).2 ^ 2)
  change 2 * (a t).2 ^ 2 ≡ 2 * (a (t%d)).2 ^ 2 [MOD p]
  apply Nat.ModEq.mul_left
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t < d
    · rw [Nat.mod_eq_of_lt h]
    · have eq : d+(t-d) = t := by omega
      have drop := shift (t-d)
      rw [eq] at drop
      rw [Nat.mod_eq_sub_mod (by omega : d ≤ t)]
      exact drop.trans (ih (t-d) (by omega))

private lemma pell_size (n K Q : ℕ) (L R : List ℕ)
    (hn : 470 < n)
    (smallL : ∀ p ∈ (n-1).primeFactors, p < 521 → p ∈ L)
    (smallR : ∀ p ∈ (n+1).primeFactors, p < 521 → p ∈ R)
    (valid : ∀ p ∈ L ++ R, 1 < p ∧ p < 521)
    (nd : L.Nodup ∧ R.Nodup)
    (cert : Q^2 * 521^(L.length + R.length) ≤ 521^(K+1) * (L.prod * R.prod))
    (many : K < (n-1).primeFactors.card + (n+1).primeFactors.card) :
    Q < n := by
  have a := pell_lower (n-1) 521 L (by omega) (by decide) smallL
    (fun p h => valid p (List.mem_append.mpr (Or.inl h))) nd.1
  have b := pell_lower (n+1) 521 R (by omega) (by decide) smallR
    (fun p h => valid p (List.mem_append.mpr (Or.inr h))) nd.2
  have ab := Nat.mul_le_mul a b
  rw [mul_mul_mul_comm, ← pow_add, mul_mul_mul_comm (n-1), ← pow_add] at ab
  have h := cert.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 521) many)).trans ab)
  have cut := Nat.le_of_mul_le_mul_right h (by positivity)
  have ne : (n-1)*(n+1)+1 = n^2 := by
    zify [show 1 ≤ n by omega]
    ring
  by_contra! hle
  have := Nat.pow_le_pow_left hle 2
  omega

/-- All solutions in this regime have at least 50 prime factors across
the two neighbours, counted without multiplicity, and exceed 10^53. -/
def H1 : Prop :=
  ∀ n k m : ℕ, 470 < n → Even n → Odd m → n = 2^k*m → IsSquare m →
    (IsSquare (n-1) ∨ IsSquare (n+1)) →
    sigma 1 (n-1) + sigma 1 (n+1) = sigma 1 (2*n) →
    10^53 < n ∧ 50 ≤ (n-1).primeFactors.card + (n+1).primeFactors.card ∧
    (7 ∣ n-1 → 10^76 < n ∧ 67 ≤ (n-1).primeFactors.card + (n+1).primeFactors.card)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem H1_holds : H1 := by
  intro n k m hn he _ hnm hm hs eq
  obtain ⟨t,nt⟩ := pell_reach n k m hn hnm hm hs
  let T : List (ℕ × ℕ) :=
    [(3,12),(5,6),(7,6),(11,12),(13,42),(17,24),(19,60),(23,66),
     (29,30),(31,30),(37,114),(41,30),(43,132),(47,138),(53,54),(59,60),
     (61,186),(67,204),(71,210),(73,36),(79,78),(83,84),(89,132),(97,48),
     (101,102),(103,102),(107,108),(109,330),(113,84),(127,126),(131,132),(137,102),
     (139,420),(149,150),(151,150),(157,474),(163,492),(167,498),(173,174),(179,36),
     (181,546),(191,570),(193,96),(197,18),(199,18),(211,636),(223,222),(227,228),
     (229,138),(233,348),(239,42),(241,120),(251,84),(257,192),(263,786),(269,30),
     (271,270),(277,834),(281,420),(283,852),(293,294),(307,924),(311,930),(313,78),
     (317,318),(331,996),(337,84),(347,348),(349,1050),(353,66),(359,1074),(367,366),
     (373,1122),(379,228),(383,1146),(389,78),(397,1194),(401,600),(409,102),(419,420),
     (421,1266),(431,1290),(433,216),(439,438),(443,444),(449,672),(457,114),(461,462),
     (463,462),(467,468),(479,1434),(487,162),(491,492),(499,1500),(503,1506),(509,510)]
  let L0 : List ℕ := [23,41,47,71,79,103,167,191,223,239,263,311,353,359,383,
     431,479,503]
  let L1 : List ℕ := [3,11,17,19,43,59,67,73,83,89,97,107,113,131,139,
     163,179,193,211,227,233,241,251,257,281,283,307,331,337,347,
     379,401,419,433,443,449,467,491,499]
  let L2 : List ℕ := [7,23,31,41,47,71,79,103,127,151,167,191,199,223,239,
     263,271,311,313,353,359,367,383,409,431,439,457,463,479,487,
     503]
  let L3 : List ℕ := [3,17,19,43,59,67,89,113,139,163,211,227,233,241,257,
     281,283,307,331,337,379,401,419,443,449,499]
  let F := fun a : ℕ × ℕ => (a.1+2*a.2, a.1+a.2)
  let run := fun i : ℕ => Nat.rec (motive := fun _ => ℕ × ℕ) (1,0) (fun _ z => F z) i
  let check := fun z : ℕ × ℕ =>
    let p := z.1
    let d := z.2
    decide (1 < p ∧ 0 < d ∧ 6 ∣ d ∧
      (run d).2 % p = 0 ∧ (run d).1 ^ 2 % p = 1) &&
    (List.range d).all fun j =>
      let a := (2 * (run j).2 ^ 2) % p
      let mid := 2 ≤ j%6 ∧ j%6 ≤ 4
      decide ((a = 1 → p ∈ (if mid then L2 else L0)) ∧
        (a = p-1 → p ∈ (if mid then L3 else L1)))
  have complete : ∀ p : Fin 521, p.val.Prime → p.val ≠ 2 → p.val ∈ T.map Prod.fst := by
    decide +kernel
  have periods : T.all check = true := by
    decide +kernel

  have run_eq (i : ℕ) : run i = F^[i] (1,0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change F (run i) = _
      rw [ih, Function.iterate_succ_apply']
  let mid := 2 ≤ t%6 ∧ t%6 ≤ 4
  have sieve (p : ℕ) (hp : p.Prime) (ho : p ≠ 2) (lt : p < 521) :
      (p ∣ n-1 → p ∈ (if mid then L2 else L0)) ∧
      (p ∣ n+1 → p ∈ (if mid then L3 else L1)) := by
    obtain ⟨⟨q,d⟩,hd,hq⟩ := List.mem_map.mp (complete ⟨p,lt⟩ hp ho)
    change q = p at hq
    subst q
    obtain ⟨h,all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp periods (p,d) hd)
    obtain ⟨hp',hd',h6,period⟩ := of_decide_eq_true h
    change 0 < d at hd'
    change (run d).2 % p = 0 ∧ (run d).1 ^ 2 % p = 1 at period
    rw [run_eq] at period
    have test := of_decide_eq_true (List.all_eq_true.mp all (t%d)
      (List.mem_range.mpr (Nat.mod_lt _ hd')))
    change (2 * (run (t%d)).2^2 % p = 1 → p ∈
        (if 2 ≤ t%d%6 ∧ t%d%6 ≤ 4 then L2 else L0)) ∧
      (2 * (run (t%d)).2^2 % p = p-1 → p ∈
        (if 2 ≤ t%d%6 ∧ t%d%6 ≤ 4 then L3 else L1)) at test
    have modn : n % p = 2 * (run (t%d)).2^2 % p := by
      rw [nt, run_eq]
      exact pell_period p d t hp' hd' period
    rw [← modn, Nat.mod_mod_of_dvd t (show 6 ∣ d from h6)] at test
    constructor
    · intro hdv
      apply test.1
      have hh := Nat.mod_eq_zero_of_dvd hdv
      have hx := Nat.add_mod (n-1) 1 p
      rwa [Nat.sub_add_cancel (by omega), hh, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt hp.one_lt] at hx
    · intro hdv
      apply test.2
      have hx := Nat.mod_eq_zero_of_dvd hdv
      rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt] at hx
      have hlt := Nat.mod_lt n hp.pos
      by_cases hh : n%p + 1 < p
      · rw [Nat.mod_eq_of_lt hh] at hx
        omega
      omega
  have left : ∀ p ∈ (n-1).primeFactors, p < 521 → p ∈ (if mid then L2 else L0) := by
    intro p hp lt
    have d := Nat.dvd_of_mem_primeFactors hp
    have ne : p ≠ 2 := by rintro rfl; obtain ⟨a,ha⟩ := he; omega
    exact (sieve p (Nat.prime_of_mem_primeFactors hp) ne lt).1 d
  have right : ∀ p ∈ (n+1).primeFactors, p < 521 → p ∈ (if mid then L3 else L1) := by
    intro p hp lt
    have d := Nat.dvd_of_mem_primeFactors hp
    have ne : p ≠ 2 := by rintro rfl; obtain ⟨a,ha⟩ := he; omega
    exact (sieve p (Nat.prime_of_mem_primeFactors hp) ne lt).2 d
  by_cases h : mid
  · rw [if_pos h] at left right
    have valid : ∀ p ∈ L2 ++ L3, 1 < p ∧ p < 521 := by
      exact fun p hp => of_decide_eq_true (List.all_eq_true.mp
        (show (L2 ++ L3).all (fun p => decide (1 < p ∧ p < 521)) = true by decide +kernel) p hp)
    have many := pell_joint n 66 L2 L3 hn he left right valid (by decide +kernel) eq
    have size := pell_size n 66 (10^76) L2 L3 hn left right valid
      (by decide +kernel) (by decide +kernel) many
    exact ⟨lt_trans (by decide : 10^53 < (10:ℕ)^76) size, by omega, fun _ => ⟨size,many⟩⟩
  · rw [if_neg h] at left right
    have valid : ∀ p ∈ L0 ++ L1, 1 < p ∧ p < 521 := by
      exact fun p hp => of_decide_eq_true (List.all_eq_true.mp
        (show (L0 ++ L1).all (fun p => decide (1 < p ∧ p < 521)) = true by decide +kernel) p hp)
    have many := pell_joint n 49 L0 L1 hn he left right valid (by decide +kernel) eq
    have size := pell_size n 49 (10^53) L0 L1 hn left right valid
      (by decide +kernel) (by decide +kernel) many
    refine ⟨size,many,fun d => ?_⟩
    have hp : 7 ∈ (n-1).primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,d,by omega⟩
    exact False.elim ((show 7 ∉ L0 by decide +kernel) (left 7 hp (by decide)))
/-- Residual case without a factor 7 on the left. -/
def H2 : Prop :=
  ∀ n k m : ℕ, 10^53 < n → Even n → 4 ≤ (n-1).primeFactors.card →
    Odd m → n = 2^k*m → IsSquare m → (IsSquare (n-1) ∨ IsSquare (n+1)) →
    ¬ 7 ∣ n-1 → 50 ≤ (n-1).primeFactors.card + (n+1).primeFactors.card →
    sigma 1 (n-1) + sigma 1 (n+1) ≠ sigma 1 (2*n)

/-- A factor 7 excludes several of the small primes on the right. -/
def H3 : Prop :=
  ∀ n k m : ℕ, 10^76 < n → Even n → 4 ≤ (n-1).primeFactors.card →
    Odd m → n = 2^k*m → IsSquare m → (IsSquare (n-1) ∨ IsSquare (n+1)) →
    7 ∣ n-1 → 67 ≤ (n-1).primeFactors.card + (n+1).primeFactors.card →
    sigma 1 (n-1) + sigma 1 (n+1) ≠ sigma 1 (2*n)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a067730_R1_H1_R1.H1 := by
  intro lower away seven n k m hn he hc ho hnm hm hs eq
  obtain ⟨size,many,extra⟩ := lower n k m hn he ho hnm hm hs eq
  by_cases h : 7 ∣ n-1
  · exact seven n k m (extra h).1 he hc ho hnm hm hs h (extra h).2 eq
  · exact away n k m size he hc ho hnm hm hs h many eq

end OMA.R_oeis_a067730_R1_H1_R1_H1_R2
