import OMAReductions.R_oeis_a234615_R1_H3_R1

/-!
Zhi-Wei Sun's OEIS A234615(i), https://oeis.org/A234615 and
https://arxiv.org/abs/1402.6641. Sun's table already reports the numerical
counts. The goal here is the finite existence statement at
@walterreade’s https://lefttosolve.com/r/134134, refining @gawydion’s
https://lefttosolve.com/r/115471. PRs #339263 and #336659 address two
different hypotheses for n ≤ 36.

For this interval one can use just a few small prime arguments of q.
We compute all the required strict partition counts from the product
∏ (1 + b^i) in radix b = 2^572. Each coefficient counts subsets of
{1,...,571} and is at most 2^571, so there is no carry between digits.
The underlying subset bijection also appears in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000009.R3.lean
by @Bondyboy2001, building on @Jwolf52.
-/
namespace Sun234615
open OMA.S_oeis_a234615 Finset

private def radix : ℕ := 2 ^ 572
private def packed (b m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (packed b m k * (1 + b^(k+1))) % b^m

private def digit (n : ℕ) := packed radix 572 571 / radix^n % radix

private theorem readCoeff {α : Type} (s : Finset α) (w : α → ℕ)
    {b n : ℕ} (hb : 1 < b) (hs : s.card < b) (hn : 0 < n) :
    (∑ x ∈ s, b ^ w x) / b ^ n % b = (s.filter (fun x => w x = n)).card := by
  let lo := fun x => if w x < n then b ^ w x else 0
  let hi := fun x => if w x < n then 0 else b ^ (w x - n)
  have bp : 0 < b := by omega
  have splitSum : (∑ x ∈ s, b ^ w x) =
      (∑ x ∈ s, lo x) + b ^ n * (∑ x ∈ s, hi x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : w x < n
    · simp [lo, hi, h]
    · simp only [lo, hi, if_neg h, zero_add, ← Nat.pow_add, Nat.add_sub_of_le (not_lt.mp h)]
  have small : (∑ x ∈ s, lo x) < b ^ n := by
    calc
      _ ≤ ∑ _x ∈ s, b ^ (n-1) := by
        refine Finset.sum_le_sum fun x _ => ?_
        unfold lo
        split
        · exact Nat.pow_le_pow_right bp (by omega)
        · exact Nat.zero_le _
      _ = s.card * b^(n-1) := by simp
      _ < b * b^(n-1) := Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos bp)
      _ = b^n := by rw [Nat.mul_comm, ← Nat.pow_succ, show (n - 1).succ = n by omega]
  have high : ∀ x, hi x % b = if w x = n then 1 else 0 := by
    intro x
    rcases lt_trichotomy (w x) n with h | h | h
    · simp [hi, h, ne_of_lt h]
    · simp [hi, h, Nat.mod_eq_of_lt hb]
    · simp only [hi, if_neg (not_lt.mpr h.le), if_neg (ne_of_gt h)]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
  rw [splitSum, Nat.add_mul_div_left _ _ (Nat.pow_pos bp), Nat.div_eq_of_lt small,
    Nat.zero_add, Finset.sum_nat_mod]
  simp_rw [high]
  rw [Finset.sum_boole, Nat.cast_id, Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (Finset.card_filter_le _ _) hs

private theorem subsetQ (n : ℕ) (hn : n ≤ 571) :
    q n = ((Icc 1 571).powerset.filter (fun t : Finset ℕ => ∑ x ∈ t, x = n)).card := by
  unfold q
  refine card_bij' (fun p _ => p.parts.toFinset)
    (fun s hs => ⟨s.val, fun {i} hi => (mem_Icc.mp ((mem_powerset.mp (mem_filter.mp hs).1) hi)).1,
      by simpa [sum_val] using (mem_filter.mp hs).2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    have hd : p.parts.Nodup := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_powerset.mpr (fun i hi => ?_), ?_⟩
    · have h := Multiset.mem_toFinset.mp hi
      have le := Multiset.le_sum_of_mem h
      rw [p.parts_sum] at le
      exact mem_Icc.mpr ⟨p.parts_pos h, le.trans hn⟩
    · rw [sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hd]
      simpa using p.parts_sum
  · intro s _
    exact mem_filter.mpr ⟨mem_univ _, s.nodup⟩
  · intro p hp
    have hd : p.parts.Nodup := (mem_filter.mp hp).2
    ext1
    simp [Multiset.dedup_eq_self.mpr hd]
  · intro s _
    ext1
    simp

private theorem packedForm {b m : ℕ} (hb : 1 < b) (hm : m ≠ 0) (k : ℕ) :
    packed b m k = (∏ i ∈ Icc 1 k, (1 + b^i)) % b^m := by
  induction k with
  | zero =>
    rw [packed, Finset.Icc_eq_empty_of_lt (by decide), Finset.prod_empty]
    exact (Nat.mod_eq_of_lt (Nat.one_lt_pow hm hb)).symm
  | succ k ih =>
    rw [packed, ih, Finset.prod_Icc_succ_top (by omega), Nat.mod_mul_mod]

private theorem digitMod (v b m n : ℕ) (hl : n < m) :
    (v % b^m) / b^n % b = v / b^n % b := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  rw [← Nat.pow_succ]
  exact Nat.pow_dvd_pow _ hl

private theorem coeffPacked {b k n : ℕ} (hb : 1 < b) (hn : 0 < n) (hl : n ≤ k)
    (hc : (Icc 1 k).powerset.card < b) :
    ((Icc 1 k).powerset.filter (fun s => ∑ i ∈ s, i = n)).card =
      packed b (k+1) k / b^n % b := by
  rw [packedForm hb (Nat.succ_ne_zero _), digitMod _ _ _ _ (Nat.lt_succ_of_le hl),
    Finset.prod_one_add]
  have e (t : Finset ℕ) : (∏ i ∈ t, b^i) = b^(∑ i ∈ t, i) :=
    Finset.prod_pow_eq_pow_sum t (fun i => i) b
  simp_rw [e]
  exact (readCoeff _ (fun s => ∑ i ∈ s, i) hb hc hn).symm

private theorem q_digit (n : ℕ) (hn : 0 < n) (hl : n ≤ 571) :
    q n = digit n := by
  have hc : (Icc (1:ℕ) 571).powerset.card < radix := by
    rw [Finset.card_powerset, Nat.card_Icc]
    decide +kernel
  exact (subsetQ n hl).trans (coeffPacked (show 1 < radix by decide +kernel) hn hl hc)

/- The twelve strict-partition values require a few larger primality checks.
The following fixed table supplies witnesses for mathlib’s Lucas criterion.
Each row lists the prime being checked, the base, and the prime factors
of its predecessor, with multiplicities. -/
private def smallPrime (m : ℕ) : Bool :=
  Nat.ble 2 m && Nat.beq (Nat.gcd m (Nat.factorial m.sqrt)) 1

private theorem smallPrime_ok {m : ℕ} (h : smallPrime m = true) : m.Prime := by
  rw [smallPrime, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro k hk hs hd
  have div := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hs)
  rw [h.2, Nat.dvd_one] at div
  omega

-- Binary powering for the fixed 54-bit certificates.
private def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let r := residue p a k (n/2)
    (r*r*(if n%2 = 0 then 1 else a)) % p

private theorem residue_cast (p a k n : ℕ) (h : n < 2^k) :
    (residue p a k n : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, residue]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have h₁ := ih (n/2) ((Nat.div_lt_iff_lt_mul (by decide)).2 h)
    rw [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, h₁, ← pow_add]
    by_cases b : n%2 = 0
    · rw [if_pos b, Nat.cast_one, mul_one, show n/2+n/2=n by omega]
    · rw [if_neg b, ← pow_succ, show n/2+n/2+1=n by omega]

private abbrev Row := ℕ × ℕ × List ℕ

private def listed (t : List Row) (p : ℕ) : Bool :=
  decide (p ∈ t.map Prod.fst) || (Nat.ble p 100000 && smallPrime p)

private def inspectRow (t : List Row) (e : Row) : Bool :=
  let (p,a,l) := e
  decide (1 < p ∧ p < 2^54 ∧ l.prod = p-1 ∧ residue p a 54 (p-1) = 1) &&
    l.all fun r => listed t r && decide (residue p a 54 ((p-1)/r) ≠ 1)

private def checks : List Row → Bool
  | [] => true
  | e :: t => inspectRow t e && checks t

private theorem certifiedRow {t : List Row} (ih : ∀ p, listed t p = true → p.Prime)
    {p a : ℕ} {l : List ℕ} (h : inspectRow t (p,a,l) = true) : p.Prime := by
  simp only [inspectRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hp, hb, hl, he⟩, hw⟩ := h
  let _ : Fact (1 < p) := ⟨hp⟩
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [← residue_cast _ _ 54 _ (by omega), he, Nat.cast_one]
  intro q hq hdiv
  rw [← hl] at hdiv
  obtain ⟨r, hr, hd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp hdiv
  have eq := (Nat.prime_dvd_prime_iff_eq hq (ih r (hw r hr).1)).mp hd
  subst q
  have hr' : (p-1)/r < 2^54 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [← residue_cast _ _ 54 _ hr']
  intro hbad
  have v := congrArg ZMod.val hbad
  rw [ZMod.val_natCast, ZMod.val_one, residue, Nat.mod_mod] at v
  exact (hw r hr).2 v

private theorem certified {t : List Row} (h : checks t = true) (p : ℕ)
    (hp : listed t p = true) : p.Prime := by
  induction t generalizing p with
  | nil =>
    simp only [listed, List.map_nil, List.not_mem_nil, decide_false, Bool.false_or,
      Bool.and_eq_true] at hp
    exact smallPrime_ok hp.2
  | cons e t ih =>
    obtain ⟨n,a,l⟩ := e
    rw [checks, Bool.and_eq_true] at h
    by_cases e : p = n
    · subst p
      exact certifiedRow (ih h.2) h.1
    · apply ih h.2 p
      simpa [listed, e] using hp

private def lucasData : List Row :=
  [(10743948315198451, 2, [2, 3, 3, 5, 5, 11, 37, 43, 233, 251, 23327]),
   (1651411233432319, 3, [2, 3, 29, 9490869157657]),
   (9490869157657, 7, [2, 2, 2, 3, 29, 13636306261]),
   (3626048321047, 5, [2, 3, 3, 201447128947]),
   (201447128947, 2, [2, 3, 7, 149, 907, 35491]),
   (48626519093, 2, [2, 2, 17, 715095869]),
   (35692320959, 7, [2, 7, 25309, 100733]),
   (23515017983, 5, [2, 73, 163, 988109]),
   (13636306261, 2, [2, 2, 3, 3, 3, 3, 5, 359, 23447]),
   (715095869, 2, [2, 2, 178773967]),
   (281138047, 3, [2, 3, 7, 199, 33637]),
   (178773967, 10, [2, 3, 3, 3, 3, 7, 157649]),
   (20792119, 6, [2, 3, 19, 182387]),
   (988109, 3, [2, 2, 11, 17, 1321]),
   (182387, 2, [2, 91193]),
   (157649, 3, [2, 2, 2, 2, 59, 167]),
   (100733, 2, [2, 2, 25183])]

private theorem lucasData_ok : checks lucasData = true := by
  decide +kernel

private theorem smallPrime_iff (m : ℕ) : smallPrime m = true ↔ m.Prime := by
  refine ⟨smallPrime_ok, fun p => ?_⟩
  rw [smallPrime, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  refine ⟨p.two_le, (p.coprime_iff_not_dvd.mpr ?_).gcd_eq_one⟩
  rw [p.dvd_factorial]
  exact Nat.not_le_of_lt (Nat.sqrt_lt_self p.one_lt)

private def countBits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => countBits f n + (bif f n then 1 else 0)

private theorem countBits_eq {P : ℕ → Prop} [DecidablePred P] (f : ℕ → Bool)
    (hf : ∀ i, f i = true ↔ P i) (n : ℕ) : countBits f n = Nat.count P n := by
  induction n with
  | zero => simp [countBits]
  | succ n ih =>
    rw [countBits, Nat.count_succ, ih]
    by_cases h : P n
    · rw [if_pos h, (hf n).2 h]
      rfl
    · rw [if_neg h, Bool.eq_false_iff.mpr (mt (hf n).1 h)]
      rfl

private def rank (p : ℕ) := countBits smallPrime p + 1
private def tot (m : ℕ) := countBits (fun i => Nat.beq (Nat.gcd m i) 1) m

private theorem rank_eq {p : ℕ} (hp : p.Prime) : prime (rank p) = p := by
  rw [prime, rank, Nat.add_sub_cancel, countBits_eq _ smallPrime_iff, Nat.nth_count hp]

private theorem tot_eq (m : ℕ) : tot m = Nat.totient m := by
  rw [tot, countBits_eq (P := fun i => m.Coprime i) _ (fun i => ?_),
    Nat.count_eq_card_filter_range, Nat.totient_eq_card_coprime]
  rw [Nat.beq_eq, Nat.coprime_iff_gcd_eq_one]

private def args : List ℕ := [23, 43, 59, 79, 151, 191, 269, 277, 283, 373, 521, 571]

-- Ten bits per chosen prime, starting at n = 37.
private def choices : ℕ := 0x741d3c4075843d04c1711c9d10cbf19c9d1840311c072d4255841d6c44307c2f20cc501c1311c0d184590142b00c2514c1d01c6b02c65014951b4070bc651ac3b02c0328c070ac7110c0704c0701cc52d46505c9d11c0710c1705c0d274c12541352c6701c1f05c1d28c1d07ca313df32242513c9707c2b11c0701c6707c7f0bc5901cbf10c650ec2f01cc105c0702c1f01c4702deb07c0b02c4f05c672541319c6704c3b13c2b37c7f0bc7107c9711c4701ca32741f254071c46101c0b11c171fc132741f0ece900c470bc0b37c6713c1313c1f07c050a42b04c0b29c7f04c4f01c1f07d3d00c0301c0b10c2b25c0b3bc4719c1f0340734cad25c0b00c4f04c6701ca70ac594e40b25c170ac071ae3300c0b07c072244f00c2f01c0b04c0b184115847f00c0b0340704c6b04c072b41104c9700c030ac7f04c0b00c1320cfb01c2f01c0307c170ac0b05c2b02c0b00c0705c8301c130ac0704c170940302c250ac0d00c29044130ac0b00c3d01c0305c0507c1f01c0d

private def available (n : ℕ) : Bool :=
  let p := Nat.land 1023 (Nat.shiftRight choices (10*(n-37)))
  smallPrime p && Nat.blt (rank p) n && decide (p + tot (n - rank p) ∈ args)

private theorem args_ok :
    ∀ p ∈ args, 0 < p ∧ p ≤ 571 ∧ smallPrime p = true ∧
      listed lucasData (digit p - 1) = true := by
  decide +kernel

private theorem checked :
    (List.range' 37 300).all available = true := by
  decide +kernel

private theorem selected {n p : ℕ} (h : smallPrime p = true)
    (hk : rank p < n) (hm : p + tot (n - rank p) ∈ args) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Good n k := by
  refine ⟨rank p, Nat.succ_pos _, hk, ?_⟩
  rw [Good, rank_eq (smallPrime_ok h), ← tot_eq]
  obtain ⟨hl, hu, hprime, hcert⟩ := args_ok _ hm
  rw [q_digit _ hl hu]
  exact ⟨smallPrime_ok hprime, certified lucasData_ok _ hcert⟩

end Sun234615
open Sun234615

theorem OMA.solution : OMA.R_oeis_a234615_R1_H3_R1.H1 := by
  intro n lo hi
  have h := List.all_eq_true.mp checked n (by rw [List.mem_range'_1]; omega)
  simp only [available, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
  exact selected h.1.1 h.1.2 h.2
