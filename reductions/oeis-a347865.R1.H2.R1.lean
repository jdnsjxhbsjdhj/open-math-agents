import OMAReductions.R_oeis_a347865_R1

-- Reduction oeis-a347865.R1.H2.R1 of A347865 (odd n)
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A347865
-- Source: reductions/oeis-a348890.R2.lean (coprime-shift pigeonhole reduction)
-- Source: reductions/oeis-a349661.R1.H2.R1.lean (kernel bitset certificate)

/-!
For every odd `n ≤ 10^6`, a shift-and-or bitset certificate verifies a representation
`n = w^2 + 2*x^2 + y^4 + 3*z^4`, and quadratic reciprocity for `-2` ensures every prime
`p ≡ 5, 7 (mod 8)` divides `w^2 + 2*x^2` to an even power.

For every odd `n > 10^6`, a `280`-row table indexed by `(n % 560) / 2` gives seven
shifts `s = y^4 + 3*z^4 ≤ 999600` avoiding `5` and `7`, leaving `n - s = 2^k * m`
with `k ∈ {0, 1}` and `m % 8 ∈ {1, 3}`, and pairwise distinct modulo each of the six
primes `13, 23, 29, 31, 37, 47`. By pigeonhole, some shift leaves `m` free of all prime
factors congruent to `5` or `7` modulo `8` up to `47`.

Continuing this sieve up to the cube root leaves only the obstruction of two distinct
primes `47 < p < q`, both congruent to `5` or `7` modulo `8`, with `n < p^3`, multiplying
a smaller odd factor `u < p` free of all such primes.
-/

namespace OMA.R_oeis_a347865_R1_H2_R1

open Finset

private def sums (term : ℕ → ℕ) (base : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i acc => acc ||| (base <<< term i))

private lemma unpack {term : ℕ → ℕ} {base count n : ℕ}
    (h : (sums term base count).testBit n = true) :
    ∃ i < count, ∃ r, base.testBit r = true ∧ term i + r = n := by
  induction count with
  | zero => simp [sums] at h
  | succ count ih =>
    change (sums term base count ||| (base <<< term count)).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with prev | last
    · obtain ⟨i, hi, r, hr, eq⟩ := ih prev
      exact ⟨i, by omega, r, hr, eq⟩
    · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at last
      exact ⟨count, Nat.lt_succ_self _, n - term count, last.2, by omega⟩

private def yBits := sums (fun y => y ^ 4) 1 32
private def zBits := sums (fun z => 3 * z ^ 4) yBits 25
private def xBits := sums (fun x => 2 * x ^ 2) zBits 708
private def wBits := sums (fun w => w ^ 2) xBits 1001

set_option maxRecDepth 16000 in
/-- Every index through one million except 744 is represented by `w^2 + 2*x^2 + y^4 + 3*z^4`. -/
private lemma certificate :
    ((wBits ||| (1 <<< 744)) &&& (2 ^ 1000001 - 1)) = 2 ^ 1000001 - 1 := by decide +kernel

private theorem throughMillion (n : ℕ) (hodd : n % 2 = 1) (hi : n ≤ 1000000) :
    ∃ w x y z : ℕ, w ^ 2 + 2 * x ^ 2 + y ^ 4 + 3 * z ^ 4 = n := by
  have mask : (2 ^ 1000001 - 1 : ℕ).testBit n = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have skip : ((1 <<< 744 : ℕ)).testBit n = false := by
    rw [Nat.testBit_shiftLeft]
    by_cases hlt : n < 744
    · simp [hlt]
    · have hne : n - 744 ≠ 0 := by omega
      have hbit : (1 : ℕ).testBit (n - 744) = false := by
        simpa only [show (2 : ℕ) ^ 1 - 1 = 1 by decide, show ¬ n - 744 < 1 by omega, decide_false]
          using Nat.testBit_two_pow_sub_one 1 (n - 744)
      simp [hbit]
  have cert := congrArg (fun b : ℕ => b.testBit n) certificate
  change ((wBits ||| (1 <<< 744)) &&& (2 ^ 1000001 - 1)).testBit n = _ at cert
  simp only [Nat.testBit_and, Nat.testBit_or, mask, skip, Bool.or_false, Bool.and_true] at cert
  obtain ⟨w, _, r3, h3, e3⟩ := unpack (base := xBits) cert
  obtain ⟨x, _, r2, h2, e2⟩ := unpack (base := zBits) h3
  obtain ⟨z, _, r1, h1, e1⟩ := unpack (base := yBits) h2
  obtain ⟨y, _, r0, h0, e0⟩ := unpack (base := 1) h1
  have lastZero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h0
  refine ⟨w, x, y, z, ?_⟩
  omega

private theorem even_fact_of_norm (r : ℕ) (hrep : ∃ w x : ℕ, w ^ 2 + 2 * x ^ 2 = r) :
    ∀ p ∈ r.primeFactors, (p % 8 = 5 ∨ p % 8 = 7) → Even (r.factorization p) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro p hmem h8
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd : p ∣ r := Nat.dvd_of_mem_primeFactors hmem
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hmem).2.2
    obtain ⟨w, x, hwx⟩ := hrep
    have : Fact p.Prime := ⟨hp⟩
    have hpx : p ∣ x := by
      by_contra hnx
      have hxz : (x : ZMod p) ≠ 0 := fun hz =>
        hnx ((ZMod.natCast_eq_zero_iff x p).mp hz)
      have hmod : (w : ZMod p) ^ 2 + 2 * (x : ZMod p) ^ 2 = 0 := by
        have hz : ((w ^ 2 + 2 * x ^ 2 : ℕ) : ZMod p) = 0 := by
          rw [hwx]
          exact (ZMod.natCast_eq_zero_iff r p).mpr hdvd
        push_cast at hz
        exact hz
      have hsq : IsSquare (-2 : ZMod p) := by
        refine ⟨(w : ZMod p) * (x : ZMod p)⁻¹, ?_⟩
        field_simp [hxz]
        linear_combination -hmod
      have h13 := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mp hsq
      omega
    obtain ⟨x', rfl⟩ := hpx
    have hpw2 : p ∣ w ^ 2 := by
      have h2x : p ∣ 2 * (p * x') ^ 2 := ⟨2 * p * x' ^ 2, by ring⟩
      have heq : w ^ 2 = r - 2 * (p * x') ^ 2 := by omega
      rw [heq]
      exact Nat.dvd_sub hdvd h2x
    have hpw : p ∣ w := hp.dvd_of_dvd_pow hpw2
    obtain ⟨w', rfl⟩ := hpw
    let r' := w' ^ 2 + 2 * x' ^ 2
    have hmul : r = p ^ 2 * r' := by
      dsimp [r']
      nlinarith [hwx]
    have hr'_pos : 0 < r' := by
      by_contra h0
      have : r' = 0 := by omega
      rw [this, mul_zero] at hmul
      omega
    have hr'_lt : r' < r := by
      have hp2 : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
      nlinarith
    have hfac : r.factorization p = 2 + r'.factorization p := by
      rw [hmul, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) (Nat.ne_of_gt hr'_pos),
        Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
    have hev : Even (r'.factorization p) := by
      by_cases hd' : p ∣ r'
      · exact ih r' hr'_lt ⟨w', x', rfl⟩ p
          (Nat.mem_primeFactors.mpr ⟨hp, hd', Nat.ne_of_gt hr'_pos⟩) h8
      · rw [Nat.factorization_eq_zero_of_not_dvd hd']
        exact ⟨0, rfl⟩
    obtain ⟨t, ht⟩ := hev
    rw [hfac, ht]
    exact ⟨t + 1, by ring⟩

private theorem odd_mod8_of_clear :
    ∀ u : ℕ, u % 2 = 1 →
      (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → ¬ p ∣ u) →
      u % 8 = 1 ∨ u % 8 = 3 := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hodd clear
    by_cases hu1 : u = 1
    · exact Or.inl (by omega)
    have hu2 : 2 ≤ u := by omega
    let p := u.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ u := Nat.minFac_dvd u
    have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with hp2 | ho
      · exfalso
        have : 2 ∣ u := by rw [← hp2]; exact hpdvd
        omega
      · exact ho
    have hp8 : p % 8 = 1 ∨ p % 8 = 3 := by
      by_contra hnot
      have hbad : p % 8 = 5 ∨ p % 8 = 7 := by omega
      exact clear p hp hbad hpdvd
    obtain ⟨q, hq⟩ := hpdvd
    have hq_pos : 0 < q := by
      by_contra h0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    have hq_lt : q < u := by
      have := hp.two_le
      nlinarith
    have hq_odd : q % 2 = 1 := by
      have hm := congrArg (fun x => x % 2) hq
      rw [Nat.mul_mod, hpodd, one_mul, Nat.mod_mod] at hm
      omega
    have hq8 := ih q hq_lt hq_odd (fun t ht h8 hd =>
      clear t ht h8 (by rw [hq]; exact dvd_mul_of_dvd_right hd p))
    have hm := congrArg (fun x => x % 8) hq
    rw [Nat.mul_mod] at hm
    rcases hp8 with p1 | p3 <;> rcases hq8 with q1 | q3
    · rw [p1, q1] at hm; exact Or.inl (by omega)
    · rw [p1, q3] at hm; exact Or.inr (by omega)
    · rw [p3, q1] at hm; exact Or.inr (by omega)
    · rw [p3, q3] at hm; exact Or.inl (by omega)

private theorem badfactor (l : ℕ) (res : l % 8 = 5 ∨ l % 8 = 7) :
    ∃ q : ℕ, q.Prime ∧ (q % 8 = 5 ∨ q % 8 = 7) ∧ q ∣ l := by
  by_contra hno
  push Not at hno
  have hodd : l % 2 = 1 := by rcases res with h | h <;> omega
  have h8 := odd_mod8_of_clear l hodd (fun q hq hbad => hno q hq hbad)
  rcases res with h | h <;> rcases h8 with g | g <;> omega

private theorem even_fact_pow_two_mul_clear {k m : ℕ}
    (clear : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → ¬ p ∣ m) :
    ∀ p ∈ (2 ^ k * m).primeFactors, (p % 8 = 5 ∨ p % 8 = 7) →
      Even ((2 ^ k * m).factorization p) := by
  intro p hmem h8
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hmem
  have hdvd : p ∣ 2 ^ k * m := Nat.dvd_of_mem_primeFactors hmem
  exfalso
  rcases hp.dvd_mul.mp hdvd with h2 | hm
  · have := hp.dvd_of_dvd_pow h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) this
    omega
  · exact clear p hp h8 hm

private theorem even_fact_pow_two_sq_mul {k p u : ℕ}
    (hp : p.Prime) (_hp8 : p % 8 = 5 ∨ p % 8 = 7) (hu_pos : 0 < u) (hu_lt : u < p)
    (hclear : ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → ¬ t ∣ u) :
    ∀ t ∈ (2 ^ k * (p * (p * u))).primeFactors, (t % 8 = 5 ∨ t % 8 = 7) →
      Even ((2 ^ k * (p * (p * u))).factorization t) := by
  intro t hmem ht8
  have ht : t.Prime := Nat.prime_of_mem_primeFactors hmem
  have hdvd : t ∣ 2 ^ k * (p * (p * u)) := Nat.dvd_of_mem_primeFactors hmem
  have h2nd : ¬ t ∣ 2 ^ k := fun h2 => by
    have := Nat.le_of_dvd (by decide) (ht.dvd_of_dvd_pow h2)
    omega
  have hmul_pos : p * (p * u) ≠ 0 := by
    have := hp.pos
    positivity
  rw [Nat.factorization_mul (pow_ne_zero k (by decide)) hmul_pos,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h2nd, zero_add]
  by_cases htp : t = p
  · subst t
    have hpu : ¬ p ∣ u := fun hd => by have := Nat.le_of_dvd hu_pos hd; omega
    have hmul : p * (p * u) = p ^ 2 * u := by ring
    rw [hmul, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) (Nat.ne_of_gt hu_pos),
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hpu, add_zero]
    exact even_two
  · have hnd1 : ¬ t ∣ p := fun hd => htp ((Nat.prime_dvd_prime_iff_eq ht hp).mp hd)
    have hnd2 : ¬ t ∣ u := hclear t ht ht8
    have hnd : ¬ t ∣ p * (p * u) := by
      intro hd
      rcases ht.dvd_mul.mp hd with h1 | h2
      · exact hnd1 h1
      · rcases ht.dvd_mul.mp h2 with h21 | h22
        · exact hnd1 h21
        · exact hnd2 h22
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    exact ⟨0, rfl⟩

private theorem foldl_all {α : Type} (pred : ℕ → α → Bool) (l : List α) (start : ℕ) (b : Bool)
    (h : (l.foldl (fun p r => (p.1 && pred p.2 r, p.2 + 1)) (b, start)).1 = true) :
    ∀ i (_hi : i < l.length), pred (start + i) l[i] = true := by
  induction l generalizing start b with
  | nil => intro i hi; simp at hi
  | cons a as ih =>
    simp only [List.foldl_cons] at h
    have hb : (b && pred start a) = true := by
      have aux : ∀ (l' : List α) (s : ℕ) (c : Bool),
          (l'.foldl (fun p r => (p.1 && pred p.2 r, p.2 + 1)) (c, s)).1 = true → c = true := by
        intro l'
        induction l' with
        | nil => intro s c hc; exact hc
        | cons x xs ihx =>
          intro s c hc
          simp only [List.foldl_cons] at hc
          have := ihx (s + 1) (c && pred s x) hc
          simp only [Bool.and_eq_true] at this
          exact this.1
      exact aux as (start + 1) (b && pred start a) h
    simp only [Bool.and_eq_true] at hb
    intro i hi
    cases i with
    | zero => simpa using hb.2
    | succ i =>
      have := ih (start + 1) (b && pred start a) h i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem mod16_norm (v : ℕ)
    (h : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 16 = 2 ∨ v % 16 = 6) :
    ∃ k m : ℕ, v = 2 ^ k * m ∧ (m % 8 = 1 ∨ m % 8 = 3) ∧ m ∣ v := by
  rcases h with h | h | h | h
  · exact ⟨0, v, by ring, Or.inl h, dvd_refl v⟩
  · exact ⟨0, v, by ring, Or.inr h, dvd_refl v⟩
  · exact ⟨1, v / 2, by omega, Or.inl (by omega), ⟨2, by omega⟩⟩
  · exact ⟨1, v / 2, by omega, Or.inr (by omega), ⟨2, by omega⟩⟩

private theorem dvd_sub_mod_eq {n si sj q : ℕ} (_hi : si ≤ n) (hj : sj ≤ n)
    (hij : si < sj) (hdi : q ∣ n - si) (hdj : q ∣ n - sj) :
    si % q = sj % q := by
  have dd : q ∣ (n - si) - (n - sj) := Nat.dvd_sub hdi hdj
  have heq : (n - si) - (n - sj) = sj - si := by omega
  rw [heq] at dd
  have hmod : (sj - si) % q = 0 := Nat.mod_eq_zero_of_dvd dd
  have hsplit : sj = (sj - si) + si := by omega
  conv_rhs => rw [hsplit]
  rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod]

private theorem dvd_sub_imp_mod_eq {n s q : ℕ} (hs : s ≤ n) (hd : q ∣ n - s) :
    n % q = s % q := by
  have hmod : (n - s) % q = 0 := Nat.mod_eq_zero_of_dvd hd
  have hsplit : n = (n - s) + s := by omega
  conv_lhs => rw [hsplit]
  rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem table560 (idx : ℕ) (hidx : idx < 280) :
    let c := 2 * idx + 1
    ∃ y z : ℕ → ℕ,
      (∀ j < 7,
        let s := (y j) ^ 4 + 3 * (z j) ^ 4
        let v := c + 999600 - s
        s ≤ 999600 ∧ c % 5 ≠ s % 5 ∧ c % 7 ≠ s % 7 ∧
          (v % 8 = 1 ∨ v % 8 = 3 ∨ v % 16 = 2 ∨ v % 16 = 6)) ∧
      (∀ j < 7, ∀ i < j,
        let si := (y i) ^ 4 + 3 * (z i) ^ 4
        let sj := (y j) ^ 4 + 3 * (z j) ^ 4
        si < sj ∧ si % 13 ≠ sj % 13 ∧ si % 23 ≠ sj % 23 ∧ si % 29 ≠ sj % 29 ∧
          si % 31 ≠ sj % 31 ∧ si % 37 ≠ sj % 37 ∧ si % 47 ≠ sj % 47) := by
  let rows : List ℕ := [
      833206633358826733568, 30577217793502103561, 71099925363335214316,
      868470800192252488941, 885475964637170345984, 182974737727803686912,
      864037734113472853035, 732942188812776678447, 890920886560614662162,
      812398166346825741578, 790511887677942890925, 329327602277853279233,
      890884858381938485634, 837833940939692906502, 730224323670236640419,
      857392541044225129709, 890855382053579399168, 890862985728206331026,
      803262514759021800864, 402575670100255323141, 890920578938162284802,
      890733974640883021828, 857392541044225129709, 71099800037337965677,
      109120686941991364992, 837828874281547988992, 859424229624072417440,
      706767250166784240713, 848582493687423424712, 759345822175850403840,
      865913483493494858861, 221056438566470923501, 885547329337346500616,
      549969477937854026757, 724725409759426034912, 827229532974117827849,
      588023984239975514248, 832798916575760744640, 868723729793725871341,
      866057519579069322413, 182974737727803686912, 890234944687064508439,
      788202661412454442286, 651427017919655388397, 848762620080141084896,
      108980938481139450048, 73133581953106293931, 661395748519918609511,
      837833940939692906502, 36463422995092089029, 859698436953481847856,
      859247428155397616833, 848656583625625977074, 886256855394300532736,
      854812031373633111213, 866683599029775279151, 890733974640883021828,
      817451207938720942089, 871678091016722153901, 753063807841855349927,
      803262516184003805254, 615824473786436028416, 790387913220439457005,
      732942188812776678447, 759345822175850403840, 837828874271884312576,
      731791515935064831010, 329219234037796975853, 849363789263482999170,
      835456717989825484800, 73471087838369996201, 802119994904935834861,
      832798916575760744640, 890862985728206331026, 718960802236391800032,
      184086212627098150125, 890625593581267992994, 890592117190410913856,
      857392541044225129709, 854812031373633111213, 108980938481139450048,
      550549532727375301632, 775454096301334373792, 706767250166784240713,
      848762620080141084896, 886256785169437560832, 368620823133338115309,
      868921755821795228909, 886256855394300532736, 35380517837901015053,
      588747057432599244970, 510770594316914273473, 885653162161395411080,
      549531507492254908480, 435342119805062917287, 866681083334281444589,
      615824473786436028416, 890872980481639475223, 848619392695092543784,
      29029102940165514407, 872438061394656068000, 546509862194796173380,
      511516003900188636203, 661339788452706704809, 835456717989825484800,
      886257186210733817856, 731721970600299177069, 402395972950673337345,
      848656583625625977074, 886183025048098842624, 866681347229705362857,
      864037734113472853035, 890592117190410913856, 890234944133439435781,
      435342136350345494560, 184085821703469835501, 583876633413344722982,
      886256854992406643014, 732876882282410320943, 730224323670236640419,
      886256785169437560832, 257422968563275150341, 849322211581615381933,
      624051986572940260353, 849291784240264085666, 837626915909590581248,
      658817625051920184491, 857392541044225129709, 549531507492254908480,
      330534534655854787597, 431814609419779683498, 183347230892493091853,
      890873396454672998416, 832945494403813146688, 854812031373633111213,
      865913483493494858861, 546509862194796173380, 549397025744026083331,
      774825713708640221408, 587572459719397557261, 849325585873592930546,
      616182661554125146112, 71099800037337965677, 868723729793725871341,
      886183025048098842624, 886257266739223134208, 731021399999499388265,
      716136542796447335691, 849309288465569405064, 109167978474453280832,
      868921755688651437155, 73133581953106293931, 886256854992406643014,
      890872980481639475223, 849257637137126436064, 789925836861769950445,
      895536874527641332334, 885473215785342337216, 859426048363411387563,
      854812031373633111213, 837626915909590581248, 890776006109143696388,
      790364258327018584173, 402575670540588360705, 768582766693443770530,
      886261912808284422144, 661395884859425465581, 790387913220439457005,
      832945494403813146688, 768239440714574144525, 868921877242928660909,
      826965632329282833837, 849048080312019501094, 832945494403813146688,
      804159857184172643501, 73471087838369996201, 616182661554125146112,
      329326877263917154308, 790363850279674623010, 753232789576315210755,
      872438114401047210592, 833087357791800203270, 732942188812776678447,
      857392541044225129709, 109167978474453280832, 890522312774336530701,
      511513562998158515309, 893576116310637786125, 890661164955564679426,
      886185263591757728068, 857392541044225129709, 368620823133338115309,
      885473215785342337216, 549397025744026083331, 361283793930720291040,
      360958352753568005357, 583876633413344722982, 890920886560614711314,
      71099800037337965677, 435342119805062917287, 886261912808284422144,
      183629796515918132229, 793967076518806331692, 672179604962074014763,
      849289534639115042978, 549396539758195460096, 221056438566470923501,
      511516003900188636203, 832945494403813146688, 28848955388431709450,
      872384016143783208238, 328615901601518236909, 803262133538315141426,
      890920890958453539008, 866057519579069322413, 866681347229705362857,
      833087357791800203270, 890920121296958532801, 790442005958419988589,
      753063807841855349927, 848656583625626132738, 892897764488897372160,
      661395748519918609511, 732876882282410320943, 886185263591757728068,
      890235208635152151552, 71099989195213938990, 868543145422404099309,
      803262133367126345888, 757051298078095575040, 866683599029775279151,
      658817625051920184491, 890920886560614711314, 29474958971820324040,
      214868538661903177120, 783420767598441444461, 583876633413571479878,
      837833940939692906502, 732942188812776678447, 854812031373633111213,
      549396539758195460096, 890862700401710730433, 803262514759021800864,
      183376469105698911245, 759011940615833518304, 833206633358826733568,
      802119994904935834861, 71099800037337965677, 890920890958453539008,
      885475896412013081608, 872380102986876495136, 217928532213481153729,
      848582493687423424712, 890920886560614662162, 854812031373633111213,
      868921755688651437155, 892897764488897372160, 886256854992275198218,
      219812167224596537644, 176425163076456686755, 803262516184003805254,
      890855382053579399168, 868921755821795228909, 859426048363411387563,
      757051298078095575040, 696544395791274606592, 803270399496443967597,
      651427017919655388397, 803262133538315141426, 109120686941991364992,
      866681083334281444589, 661395884859425465581, 837833940939692906502,
      890920121296958532801, 849313200973548805492, 361451496912335451245,
      509801272774280366400, 885547329337346500616, 661339788452706704809,
      804159857184172643501]
  let okRow : ℕ → ℕ → Bool := fun i0 r =>
    let c := 2 * i0 + 1
    let y := fun j : ℕ => (r >>> (10 * j)) % 32
    let z := fun j : ℕ => (r >>> (10 * j + 5)) % 32
    let S := fun j : ℕ => (y j) ^ 4 + 3 * (z j) ^ 4
    (List.range 7).all fun j =>
      let s := S j
      let u := (c + 999600 - s) % 16
      decide (s ≤ 999600 ∧ c % 5 ≠ s % 5 ∧ c % 7 ≠ s % 7 ∧
        (u % 8 = 1 ∨ u % 8 = 3 ∨ u = 2 ∨ u = 6)) &&
      ((List.range j).all fun i =>
        let si := S i
        decide (si < s ∧ si % 13 ≠ s % 13 ∧ si % 23 ≠ s % 23 ∧ si % 29 ≠ s % 29 ∧
          si % 31 ≠ s % 31 ∧ si % 37 ≠ s % 37 ∧ si % 47 ≠ s % 47))
  have hlen : rows.length = 280 := by decide +kernel
  have cert : (rows.foldl (fun p r => (p.1 && okRow p.2 r, p.2 + 1)) (true, 0)).1 = true := by
    decide +kernel
  have hrow := foldl_all okRow rows 0 true cert idx (by omega)
  simp only [Nat.zero_add, okRow, List.all_eq_true, List.mem_range] at hrow
  let r := rows[idx]'(by omega)
  refine ⟨fun j => (r >>> (10 * j)) % 32, fun j => (r >>> (10 * j + 5)) % 32, ?_, ?_⟩
  · intro j hj
    have hjh := hrow j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hjh
    obtain ⟨hs, h5, h7, hu⟩ := hjh.1
    refine ⟨hs, h5, h7, ?_⟩
    dsimp only [r]
    omega
  · intro j hj i hi
    have hjh := hrow j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hjh
    exact hjh.2 i hi

private theorem small_bad_primes (p : ℕ) (hp : p.Prime)
    (hbad : p % 8 = 5 ∨ p % 8 = 7) (hle : p ≤ 47) :
    p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 47 := by
  have tab : ∀ q : Fin 48, q.val.Prime → (q.val % 8 = 5 ∨ q.val % 8 = 7) →
      q.val = 5 ∨ q.val = 7 ∨ q.val = 13 ∨ q.val = 23 ∨ q.val = 29 ∨
        q.val = 31 ∨ q.val = 37 ∨ q.val = 47 := by decide
  exact tab ⟨p, by omega⟩ hp hbad

theorem sieve47 (n : ℕ) (hodd : n % 2 = 1) (big : 1000000 < n) :
    ∃ y z k m : ℕ, n = y ^ 4 + 3 * z ^ 4 + 2 ^ k * m ∧
      (m % 8 = 1 ∨ m % 8 = 3) ∧
      ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → p ≤ 47 → ¬ p ∣ m := by
  have hidx : (n % 560) / 2 < 280 := by omega
  have hc_eq : 2 * ((n % 560) / 2) + 1 = n % 560 := by omega
  obtain ⟨y, z, hval, hpair⟩ := table560 ((n % 560) / 2) hidx
  change (∀ j < 7, _) at hval
  rw [hc_eq] at hval
  let S := fun j : ℕ => (y j) ^ 4 + 3 * (z j) ^ 4
  let T : Finset ℕ := {13, 23, 29, 31, 37, 47}
  have hcard : T.card < 7 := by decide
  by_contra hfail
  push Not at hfail
  have blocked (j : Fin 7) : ∃ q : ↥T, q.val ∣ n - S j.val := by
    obtain ⟨hs, hno5, hno7, hv⟩ := hval j.val j.isLt
    have hs' : S j.val ≤ 999600 := hs
    have hno5' : (n % 560) % 5 ≠ S j.val % 5 := hno5
    have hno7' : (n % 560) % 7 ≠ S j.val % 7 := hno7
    have h16 : (n - S j.val) % 8 = 1 ∨ (n - S j.val) % 8 = 3 ∨
        (n - S j.val) % 16 = 2 ∨ (n - S j.val) % 16 = 6 := by
      have hdiv : 1785 ≤ n / 560 := by omega
      have he : n - S j.val = (n % 560 + 999600 - S j.val) + 560 * (n / 560 - 1785) := by
        have hdm := Nat.div_add_mod n 560
        omega
      have eqd (d : ℕ) (hd : d ∣ 560) : (n - S j.val) % d = (n % 560 + 999600 - S j.val) % d := by
        rw [← Nat.mod_mod_of_dvd (n - S j.val) hd, he, Nat.add_mul_mod_self_left,
          Nat.mod_mod_of_dvd _ hd]
      rw [eqd 8 (by decide), eqd 16 (by decide)]
      exact hv
    obtain ⟨k, m, hrep, hm8, hmdvd⟩ := mod16_norm (n - S j.val) h16
    have hns : n = S j.val + 2 ^ k * m := by
      rw [← hrep]
      exact (Nat.add_sub_of_le (by omega)).symm
    obtain ⟨q, hq, hbad, hqle, hqdvd⟩ := hfail (y j.val) (z j.val) k m hns hm8
    have hqd : q ∣ n - S j.val := dvd_trans hqdvd hmdvd
    have hqmem : q ∈ T := by
      rcases small_bad_primes q hq hbad hqle with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso
        have hmod := dvd_sub_imp_mod_eq (by omega : S j.val ≤ n) hqd
        rw [Nat.mod_mod_of_dvd n (show 5 ∣ 560 by decide)] at hno5'
        exact hno5' hmod
      · exfalso
        have hmod := dvd_sub_imp_mod_eq (by omega : S j.val ≤ n) hqd
        rw [Nat.mod_mod_of_dvd n (show 7 ∣ 560 by decide)] at hno7'
        exact hno7' hmod
      · simp [T]
      · simp [T]
      · simp [T]
      · simp [T]
      · simp [T]
      · simp [T]
    exact ⟨⟨q, hqmem⟩, hqd⟩
  choose f hf using blocked
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_coe, Fintype.card_fin] using hcard)
  have clash (a b : Fin 7) (hab : a < b) (hfe : f a = f b) : False := by
    have ha_d := hf a
    rw [hfe] at ha_d
    have hle_a : S a.val ≤ n := le_trans (hval a.val a.isLt).1 (by omega)
    have hle_b : S b.val ≤ n := le_trans (hval b.val b.isLt).1 (by omega)
    have hpr := hpair b.val b.isLt a.val hab
    have hme := dvd_sub_mod_eq hle_a hle_b hpr.1 ha_d (hf b)
    have hmem := (f b).property
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hq | hq | hq | hq | hq | hq <;> rw [hq] at hme
    · exact hpr.2.1 hme
    · exact hpr.2.2.1 hme
    · exact hpr.2.2.2.1 hme
    · exact hpr.2.2.2.2.1 hme
    · exact hpr.2.2.2.2.2.1 hme
    · exact hpr.2.2.2.2.2.2 hme
  exact (lt_or_gt_of_ne hne).elim (fun h => clash i j h heq) (fun h => clash j i h heq.symm)

/-- Remove the least remaining prime factor congruent to 5 or 7 mod 8 at or below the cube root. -/
def H1 : Prop := ∀ n p : ℕ, n % 2 = 1 → 1000000 < n →
  p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → 47 < p → p ^ 3 ≤ n →
  (∃ y z k m : ℕ, n = y ^ 4 + 3 * z ^ 4 + 2 ^ k * m ∧
    (m % 8 = 1 ∨ m % 8 = 3) ∧ p ∣ m ∧
    ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → t < p → ¬ t ∣ m) →
  ∃ y z k m : ℕ, n = y ^ 4 + 3 * z ^ 4 + 2 ^ k * m ∧
    (m % 8 = 1 ∨ m % 8 = 3) ∧
    ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → t ≤ p → ¬ t ∣ m

/-- Above the cube root, only a product of two distinct such primes times a smaller odd factor free of them needs treatment. -/
def H2 : Prop := ∀ n p q y z k u : ℕ, n % 2 = 1 → 1000000 < n →
  p.Prime → q.Prime → (p % 8 = 5 ∨ p % 8 = 7) → (q % 8 = 5 ∨ q % 8 = 7) →
  47 < p → p < q → n < p ^ 3 → 0 < u → u < p → (u % 8 = 1 ∨ u % 8 = 3) →
  (∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → ¬ t ∣ u) →
  n = y ^ 4 + 3 * z ^ 4 + 2 ^ k * (p * q * u) →
  ∃ y' z' k' m : ℕ, n = y' ^ 4 + 3 * z' ^ 4 + 2 ^ k' * m ∧
    (m % 8 = 1 ∨ m % 8 = 3) ∧
    ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → t ≤ p → ¬ t ∣ m

theorem main : H1 → H2 → OMA.R_oeis_a347865_R1.H2 := by
  intro step pair n hodd
  by_cases small : n ≤ 1000000
  · obtain ⟨w, x, y, z, hwxyz⟩ := throughMillion n hodd small
    refine ⟨y, z, w ^ 2 + 2 * x ^ 2, by omega, ?_⟩
    exact even_fact_of_norm (w ^ 2 + 2 * x ^ 2) ⟨w, x, rfl⟩
  have big : 1000000 < n := by omega
  by_contra hbad
  have bound (y z k m : ℕ) (e : n = y ^ 4 + 3 * z ^ 4 + 2 ^ k * m) : m ≤ n := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hle := Nat.mul_le_mul_right m hpow
    rw [one_mul] at hle
    omega
  let S := fun b : ℕ =>
    ∃ y z k m : ℕ, n = y ^ 4 + 3 * z ^ 4 + 2 ^ k * m ∧
      (m % 8 = 1 ∨ m % 8 = 3) ∧
      ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → t ≤ b → ¬ t ∣ m
  have init : S 47 := sieve47 n hodd big
  have climb (b : ℕ) : S (47 + b) := by
    induction b with
    | zero => exact init
    | succ b ih =>
      obtain ⟨y, z, k, m, he, hm8, clear⟩ := ih
      let p := 47 + b.succ
      have gt : 47 < p := by dsimp [p]; omega
      have prev (t : ℕ) (ht : t.Prime) (h8 : t % 8 = 5 ∨ t % 8 = 7) (lt : t < p) : ¬ t ∣ m :=
        clear t ht h8 (by dsimp [p] at lt; omega)
      by_cases hit : p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ p ∣ m
      · obtain ⟨hp, hp8, div⟩ := hit
        by_cases hcube : p ^ 3 ≤ n
        · exact step n p hodd big hp hp8 gt hcube ⟨y, z, k, m, he, hm8, div, prev⟩
        have mn := bound y z k m he
        obtain ⟨l, em⟩ := div
        have lres : l % 8 = 5 ∨ l % 8 = 7 := by
          have hmmod := congrArg (fun x => x % 8) em
          rw [Nat.mul_mod] at hmmod
          rcases hp8 with h5 | h7 <;> rcases hm8 with m1 | m3
          · rw [h5, m1] at hmmod; omega
          · rw [h5, m3] at hmmod; omega
          · rw [h7, m1] at hmmod; omega
          · rw [h7, m3] at hmmod; omega
        obtain ⟨q, hq, hq8, u, el⟩ := badfactor l lres
        have eqm : m = p * (q * u) := by rw [em, el]
        have pq : p ≤ q := by
          by_contra hlt
          push Not at hlt
          apply prev q hq hq8 hlt
          rw [eqm]
          exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
        have up : u < p := by
          by_contra hge
          push Not at hge
          apply hcube
          calc
            p ^ 3 = p * (p * p) := by ring
            _ ≤ p * (q * u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul pq hge)
            _ = m := eqm.symm
            _ ≤ n := mn
        have hupos : 0 < u := by
          by_contra h0
          have : u = 0 := by omega
          simp [eqm, this] at hm8
        have hu_clear : ∀ t : ℕ, t.Prime → (t % 8 = 5 ∨ t % 8 = 7) → ¬ t ∣ u := by
          intro t ht ht8 hd
          apply prev t ht ht8 (lt_of_le_of_lt (Nat.le_of_dvd hupos hd) up)
          rw [eqm]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
        have hu_odd : u % 2 = 1 := by
          have hmmod := congrArg (fun x => x % 2) eqm
          have hm_odd : m % 2 = 1 := by rcases hm8 with h | h <;> omega
          have hp_odd : p % 2 = 1 := by rcases hp8 with h | h <;> omega
          have hq_odd : q % 2 = 1 := by rcases hq8 with h | h <;> omega
          rw [Nat.mul_mod, hp_odd, one_mul, Nat.mod_mod, Nat.mul_mod, hq_odd, one_mul,
            Nat.mod_mod] at hmmod
          omega
        have hu8 : u % 8 = 1 ∨ u % 8 = 3 := odd_mod8_of_clear u hu_odd hu_clear
        rcases pq.eq_or_lt with same | hlt
        · rw [← same] at eqm
          exfalso
          apply hbad
          refine ⟨y, z, 2 ^ k * m, by omega, ?_⟩
          rw [eqm]
          exact even_fact_pow_two_sq_mul hp hp8 hupos up hu_clear
        · have e : n = y ^ 4 + 3 * z ^ 4 + 2 ^ k * (p * q * u) := by
            rw [he, eqm]; ring
          exact pair n p q y z k u hodd big hp hq hp8 hq8 gt hlt (by omega)
            hupos up hu8 hu_clear e
      · refine ⟨y, z, k, m, he, hm8, ?_⟩
        intro t ht ht8 le hd
        by_cases eq : t = p
        · subst t
          exact hit ⟨ht, ht8, hd⟩
        exact prev t ht ht8 (by dsimp [p] at *; omega) hd
  obtain ⟨y, z, k, m, he, hm8, clear⟩ := climb n
  have mn := bound y z k m he
  have hmpos : 0 < m := by rcases hm8 with h | h <;> omega
  apply hbad
  refine ⟨y, z, 2 ^ k * m, by omega, ?_⟩
  exact even_fact_pow_two_mul_clear (fun t ht ht8 hd =>
    clear t ht ht8 (by have := Nat.le_of_dvd hmpos hd; omega) hd)

end OMA.R_oeis_a347865_R1_H2_R1
