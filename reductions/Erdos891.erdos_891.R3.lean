import FormalConjectures.ErdosProblems.«891»

/-!
Erdős 891 via simultaneous prime values near smooth numbers.

Let S be the first k primes, and P their product. A failed interval has
a unique multiple Pt of P. Both Pt and t are S-smooth. For each p in S
divide the multiples of Q = P/p in that interval by Q. This gives p
consecutive numbers, including pt. Each of the other p−1 must be a
product of factors in S minus p and just one large prime to exponent one.

The exponent conclusion uses H1, a special case of Bérczes, Bugeaud,
Győry, Mello, Ostafe and Sha, arXiv:2310.09704, Theorems 2.1 and 2.2.
Apply the theorems over the rationals to a X³ ± d, with three simple
roots. The b here is an S-unit, so its S-norm is one. If y is an S-unit
absorb its power into b and use exponent two. Otherwise Theorem 2.2
bounds the exponent, then Theorem 2.1 bounds x in all cases.

H2 and H3 are open simultaneous prime obstructions. For k = 2, H2
only concerns square t. Otherwise, using smooth gaps, congruences,
the lifting-the-exponent lemma, and two algebraic factorizations,
the exponents of 2 and 3 in the central multiple are confined to
(8,2), (8,10) or (8,6) modulo 12, at offsets 0, 0, 3 respectively.
H3 concerns explicit prime values in those three classes.

See Yi Yu, Zenodo records 24706270, 24739115 and 24767403, for
earlier six-term restrictions and the square obstruction at M−1.
-/
-- Credit: @Ethant35

open Finset Filter
open scoped ArithmeticFunction.omega

namespace OMA.R_Erdos891_erdos_891_R3

/-- Uniform in the positive S-unit b and in the exponent. -/
def H1 : Prop := ∀ (S : Finset ℕ) (a d : ℕ), 0 < a → 0 < d →
  ∀ᶠ x : ℕ in atTop, ∀ b y e : ℕ, 0 < b → b.primeFactors ⊆ S → 0 < y → 2 ≤ e →
    Nat.dist (a*x^3) (b*y^e) ≠ d

/-- With t supported on the first k primes, it should be impossible for
all the indicated affine forms to be prime after the allowed factors are
removed. B may be any fixed threshold large enough for that k. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k →
  let S := (range k).image (Nat.nth Nat.Prime)
  let P := ∏ q ∈ S, q
  ∃ B : ℕ, P ≤ B ∧ ∀ᶠ t : ℕ in atTop, t.primeFactors ⊆ S →
    (k = 2 → ∃ x : ℕ, t = x^2) → ∀ r < P, ¬ (∀ p ∈ S,
      let c := r / (∏ q ∈ S.erase p, q)
      ∀ j < p, j ≠ c →
        ∃ q b : ℕ, B < q ∧ q.Prime ∧ b.primeFactors ⊆ S.erase p ∧
          p*t + j - c = b*q)

/-- Three exponent classes. In the third class the two primes flanking
the square root are also required. -/
def H3 : Prop := ∀ᶠ M : ℕ in atTop, ∀ A B : ℕ, M = 2^A * 3^B →
  A%12 = 8 → (∃ e q : ℕ, 13 < q ∧ q.Prime ∧ M+1 = 5^e*q) →
  (M/2+1).Prime →
  ((B%12 = 2 ∨ B%12 = 10) → ¬ ((M/3+1).Prime ∧ (M/4+1).Prime)) ∧
  (B%12 = 6 → ∀ w : ℕ, M = w^2 →
    ¬ ((M/2-1).Prime ∧ (M/3-1).Prime ∧ (w-1).Prime ∧ (w+1).Prime))

lemma cube_part {S : Finset ℕ} (hs : ∀ p ∈ S, 0 < p) {n : ℕ} (hn : 0 < n)
    (hf : n.primeFactors ⊆ S) :
    ∃ a ∈ Icc 1 (∏ p ∈ S, p^2), ∃ x : ℕ, n = a*x^3 := by
  let F := n.primeFactors
  let a := ∏ p ∈ F, p ^ (n.factorization p % 3)
  let x := ∏ p ∈ F, p ^ (n.factorization p / 3)
  have ha : 0 < a := prod_pos (fun p hp => pow_pos (hs p (hf hp)) _)
  have hb : a ≤ ∏ p ∈ F, p^2 := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    exact Nat.pow_le_pow_right (hs p (hf hp)) (by omega)
  have hc : (∏ p ∈ F, p^2) ∣ ∏ p ∈ S, p^2 := prod_dvd_prod_of_subset _ _ _ hf
  have hp : 0 < ∏ p ∈ S, p^2 := prod_pos (fun p hp => pow_pos (hs p hp) _)
  refine ⟨a, mem_Icc.mpr ⟨ha,hb.trans (Nat.le_of_dvd hp hc)⟩, x, ?_⟩
  calc
    n = ∏ p ∈ F, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn.ne'
    _ = a*x^3 := by
      dsimp only [a,x]
      rw [← prod_pow, ← prod_mul_distrib]
      apply prod_congr rfl
      intro p _
      rw [← pow_mul, ← pow_add, mul_comm (_ / 3) 3, Nat.mod_add_div]

/-- For a fixed finite prime set and radius, the non-smooth part at
every other point of the neighbourhood is neither one nor a perfect power. -/
lemma no_near_power (h1 : H1) {S : Finset ℕ} (hs : ∀ p ∈ S, 0 < p)
    (T : Finset ℕ) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, n.primeFactors ⊆ S →
      ∀ b y e : ℕ, 0 < b → b.primeFactors ⊆ T → 0 < y → 2 ≤ e →
        Nat.dist n (b*y^e) ∉ Icc 1 L := by
  let A := ∏ p ∈ S, p^2
  have h : ∀ᶠ x : ℕ in atTop, ∀ a ∈ Icc 1 A, ∀ d ∈ Icc 1 L, ∀ b y e : ℕ,
      0 < b → b.primeFactors ⊆ T → 0 < y → 2 ≤ e →
      Nat.dist (a*x^3) (b*y^e) ≠ d :=
    (eventually_all_finset _).mpr fun a ha => (eventually_all_finset _).mpr fun d hd =>
      h1 T a d (mem_Icc.mp ha).1 (mem_Icc.mp hd).1
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop (A*N^3)] with n hn
  intro hf b y e hb hbt hy he hd
  obtain ⟨a,ha,x,hx⟩ := cube_part hs (by omega) hf
  have hn' : N ≤ x := by
    by_contra! hlt
    have := Nat.mul_le_mul (show a ≤ A from (mem_Icc.mp ha).2) (Nat.pow_le_pow_left hlt.le 3)
    omega
  exact hN x hn' a ha _ hd b y e hb hbt hy he (by rw [hx])

/-- One available prime slot and the exclusion of higher powers force
one large prime with multiplicity exactly one. -/
lemma forced_prime {S : Finset ℕ} {p z B : ℕ} (hp : p ∈ S) (hz : 0 < z)
    (hw : (S.erase p ∪ z.primeFactors).card ≤ S.card)
    (hpow : ∀ b y e : ℕ, 0 < b → b.primeFactors ⊆ S ∪ Icc 1 B → 0 < y → 2 ≤ e →
      z ≠ b*y^e) :
    ∃ q b : ℕ, B < q ∧ q.Prime ∧ b.primeFactors ⊆ S.erase p ∧ z = b*q := by
  have hlarge : ¬ z.primeFactors ⊆ S ∪ Icc 1 B := by
    intro h
    exact hpow z 1 2 hz h (by decide) (by decide) (by simp)
  obtain ⟨q,hq,hout⟩ := Finset.not_subset.mp hlarge
  obtain ⟨hq', hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hqS : q ∉ S := fun h => hout (mem_union_left _ h)
  have hqB : B < q := by
    by_contra! h
    exact hout (mem_union_right _ (mem_Icc.mpr ⟨hq'.one_le, h⟩))
  have hi : q ∉ S.erase p := fun h => hqS (mem_of_mem_erase h)
  have heq : insert q (S.erase p) = S.erase p ∪ z.primeFactors := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_union_right _ hq) subset_union_left
    · rw [card_insert_of_notMem hi, card_erase_of_mem hp]
      have := card_pos.mpr ⟨p,hp⟩
      omega
  let e := z.factorization q
  let b := z / q^e
  have he : 0 < e := hq'.factorization_pos_of_dvd hz.ne' hqd
  have hz' : z = b*q^e := by rw [mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self z q).symm
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h => hz.ne' (by rw [hz', h, zero_mul]))
  have hbs : b.primeFactors ⊆ S.erase p := by
    intro r hr
    have hr' : r ∈ z.primeFactors := Nat.primeFactors_mono (Nat.ordCompl_dvd z q) hz.ne' hr
    have hrq : r ≠ q := by
      rintro rfl
      exact Nat.not_dvd_ordCompl hq' hz.ne' (Nat.mem_primeFactors.mp hr).2.1
    have hu : r ∈ S.erase p ∪ z.primeFactors := mem_union_right _ hr'
    rw [← heq, mem_insert] at hu
    exact hu.resolve_left hrq
  have he1 : e = 1 := by
    by_contra h
    exact hpow b q e hb (hbs.trans ((erase_subset _ _).trans subset_union_left))
      hq'.pos (by omega) hz'
  exact ⟨q,b,hqB,hq',hbs,by rwa [he1, pow_one] at hz'⟩

lemma shift_dist {u v j c p : ℕ} (h : v + c = u + j)
    (hj : j < p) (hc : c < p) (hne : j ≠ c) :
    Nat.dist u v ∈ Icc 1 p := by
  rw [mem_Icc]
  unfold Nat.dist
  omega

/-- A window containing the central multiple Qpt meets exactly the
multiples Qz with z = pt + j − floor(r/Q), 0 ≤ j < p. -/
lemma window {Q p t r n j : ℕ} (hQ : 0 < Q) (ht : 0 < t)
    (hpos : n + r = Q*p*t) (hr : r < Q*p) (hj : j < p) (hne : j ≠ r / Q) :
    let z := p*t + j - r/Q
    0 < z ∧ Q*z ∈ Ico n (n+Q*p) ∧ Nat.dist (p*t) z ∈ Icc 1 p := by
  intro z
  have hc : r/Q < p := (Nat.div_lt_iff_lt_mul hQ).mpr (by rwa [mul_comm])
  have hp : p ≤ p*t := Nat.le_mul_of_pos_right p ht
  have hz : z + r/Q = p*t + j := Nat.sub_add_cancel (by omega)
  have hz' : Q*z + Q*(r/Q) = n+r+Q*j := by
    rw [← mul_add, hz, mul_add, ← mul_assoc, hpos]
  have hlow := Nat.mul_div_le r Q
  have hu := Nat.lt_mul_div_succ r hQ
  rw [Nat.mul_succ] at hu
  have hjQ := Nat.mul_le_mul_left Q (show j+1 ≤ p from hj)
  rw [Nat.mul_succ] at hjQ
  exact ⟨by omega, mem_Ico.mpr ⟨by omega, by omega⟩, shift_dist hz hj hc hne⟩

lemma multiples {P n N : ℕ} (hP : 0 < P) (hn : P*N < n) :
    ∃ t r : ℕ, N < t ∧ n+r = P*t ∧ r < P := by
  let t := (n-1)/P + 1
  have hlow : n ≤ P*t := by
    have := Nat.lt_mul_div_succ (n-1) hP
    unfold t
    omega
  have hhigh : P*t < n+P := by
    unfold t
    rw [Nat.mul_succ]
    have := Nat.mul_div_le (n-1) P
    omega
  exact ⟨t, P*t-n, (Nat.mul_lt_mul_left hP).mp (hn.trans_le hlow), by omega, by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Erdos891.erdos_891.R2.H2.R1.H1.lean#L6347-L6416 (via LTS Wiki)
lemma prime_count (z : ℕ) : ω z = z.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

lemma pattern (h1 : H1) (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) (B : ℕ) :
    let P := ∏ q ∈ S, q
    ∀ᶠ t : ℕ in atTop, ∀ n r : ℕ, n+r = P*t → r < P →
    (∀ m ∈ Ico n (n+P), ω m ≤ S.card) →
    t.primeFactors ⊆ S ∧ ∀ p ∈ S,
      let c := r / (∏ q ∈ S.erase p, q)
      ∀ j < p, j ≠ c →
        ∃ q b : ℕ, B < q ∧ q.Prime ∧ b.primeFactors ⊆ S.erase p ∧
          p*t + j - c = b*q := by
  intro P
  have hP : 0 < P := prod_pos fun p hp => (hs p hp).pos
  have hPS : P.primeFactors = S := Nat.primeFactors_prod hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (no_near_power h1 (S := S) (fun p hp => (hs p hp).pos) (S ∪ Icc 1 B) P)
  filter_upwards [eventually_gt_atTop N] with t ht
  intro n r hc hr hw
  have ht' : 0 < t := by omega
  have hcenter := hw (P*t) (mem_Ico.mpr ⟨by omega,by omega⟩)
  rw [prime_count, Nat.primeFactors_mul hP.ne' ht'.ne', hPS] at hcenter
  have he : S = S ∪ t.primeFactors := eq_of_subset_of_card_le subset_union_left hcenter
  have hts : t.primeFactors ⊆ S := (show t.primeFactors ⊆ S ∪ t.primeFactors from
    subset_union_right).trans (by exact he.ge)
  refine ⟨hts, ?_⟩
  intro p hp c j hj hn
  let Q := ∏ q ∈ S.erase p, q
  have hQ : 0 < Q := prod_pos fun q hq => (hs q (mem_of_mem_erase hq)).pos
  have hQP : Q*p = P := S.prod_erase_mul (fun q => q) hp
  have hQS : Q.primeFactors = S.erase p :=
    Nat.primeFactors_prod fun q hq => hs q (mem_of_mem_erase hq)
  let z := p*t + j - c
  obtain ⟨hz, hm, hd⟩ := window (p := p) (t := t) (r := r) (n := n) hQ ht'
    (by rw [hQP,hc]) (by rwa [hQP]) hj hn
  change 0 < z at hz
  change Q*z ∈ Ico n (n+Q*p) at hm
  rw [hQP] at hm
  have hzm := hw _ hm
  rw [prime_count, Nat.primeFactors_mul hQ.ne' hz.ne', hQS] at hzm
  refine forced_prime hp hz hzm ?_
  intro b y e hb hbS hy he' hz'
  have hpS : (p*t).primeFactors ⊆ S := by
    rw [Nat.primeFactors_mul (hs p hp).ne_zero ht'.ne', (hs p hp).primeFactors]
    exact union_subset (singleton_subset_iff.mpr hp) hts
  have hpP : p ≤ P := hQP ▸ Nat.le_mul_of_pos_left p hQ
  have hdist : Nat.dist (p*t) z ∈ Icc 1 P :=
    mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans hpP⟩
  change z = b*y^e at hz'
  rw [hz'] at hdist
  exact hN (p*t) (ht.le.trans (Nat.le_mul_of_pos_left t (hs p hp).pos))
    hpS b y e hb hbS hy he' hdist


lemma two_support {n p q : ℕ} (hn : 0 < n) (hc : ω n ≤ 2)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hdp : p ∣ n) (hdq : q ∣ n) :
    n.primeFactors = {p,q} := by
  have hs : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    apply insert_subset
    · exact Nat.mem_primeFactors.mpr ⟨hp, hdp, hn.ne'⟩
    · exact singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hq,hdq,hn.ne'⟩)
  have he : ω n = n.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
  exact (eq_of_subset_of_card_le hs (by simp [hne]; omega)).symm

lemma pair_exclusion {n p q : ℕ} (hn : 0 < n) (hc : ω n ≤ 2)
    (hf : ¬ n.primeFactors ⊆ range 14) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (h1 : p < 14) (h2 : q < 14) (hdp : p ∣ n) : ¬ q ∣ n := by
  intro hdq
  apply hf
  rw [two_support hn hc hp hq hne hdp hdq]
  exact insert_subset (mem_range.mpr h1) (singleton_subset_iff.mpr (mem_range.mpr h2))

lemma three {n p q r : ℕ} (hn : 0 < n) (hc : ω n ≤ 2) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hdp : p ∣ n) (hdq : q ∣ n) (hdr : r ∣ n)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : False := by
  have hm : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,hdr,hn.ne'⟩
  rw [two_support hn hc hp hq hpq hdp hdq] at hm
  simp [Ne.symm hpr,Ne.symm hqr] at hm

lemma other_prime {n p : ℕ} (hn : 0 < n) (h : ∀ e : ℕ, n ≠ p^e) :
    ∃ q, q.Prime ∧ q ∣ n ∧ p ≠ q := by
  by_contra! he
  have hs : n.primeFactors = {p} := by
    apply eq_singleton_iff_unique_mem.mpr
    have hne : n ≠ 1 := by simpa using h 0
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hne
    have hi : p = q := he q hq hd
    exact ⟨hi.symm ▸ Nat.mem_primeFactors.mpr ⟨hq,hd,hn.ne'⟩, fun x hx =>
      (he x (Nat.mem_primeFactors.mp hx).1 (Nat.mem_primeFactors.mp hx).2.1).symm⟩
  have hf := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [hs, prod_singleton] at hf
  exact h _ hf

lemma split_factors {n p u v : ℕ} (hn : 0 < n) (hc : ω n ≤ 2)
    (hp : p.Prime) (hdp : p ∣ n) (hu : 0 < u) (hv : 0 < v)
    (hdu : u ∣ n) (hdv : v ∣ n)
    (hsep : ∀ q : ℕ, q.Prime → q ∣ u → q ∣ v → False)
    (hu' : ∀ e : ℕ, u ≠ p^e) (hv' : ∀ e : ℕ, v ≠ p^e) : False := by
  obtain ⟨q,hq,hqu,hpq⟩ := other_prime hu hu'
  obtain ⟨r,hr,hrv,hpr⟩ := other_prime hv hv'
  exact three hn hc hp hq hr hdp (dvd_trans hqu hdu) (dvd_trans hrv hdv) hpq hpr
    (by rintro rfl; exact hsep q hq hqu hrv)

lemma pow_reduce {u d m : ℕ} (h : u^d ≡ 1 [MOD m]) (a : ℕ) :
    u^a ≡ u^(a%d) [MOD m] := by
  have hh := h.pow (a/d)
  rw [← pow_mul,one_pow] at hh
  calc
    u^a = u^(a%d) * u^(d*(a/d)) := by rw [← pow_add, Nat.mod_add_div]
    _ ≡ u^(a%d)*1 [MOD m] := hh.mul_left _
    _ = _ := mul_one _

lemma parity {A B : ℕ} (he : Even A ∨ Even B)
    (h5 : (2^A*3^B)%5 = 1 ∨ (2^A*3^B)%5 = 4) :
    A%2 = 0 ∧ B%2 = 0 := by
  have htest : ∀ a b : Fin 4, (a.val%2 = 0 ∨ b.val%2 = 0) →
      ((2^a.val*3^b.val)%5 = 1 ∨ (2^a.val*3^b.val)%5 = 4) →
      a.val%2 = 0 ∧ b.val%2 = 0 := by decide
  have h := (pow_reduce (show 2^4 ≡ 1 [MOD 5] by decide) A).mul
    (pow_reduce (show 3^4 ≡ 1 [MOD 5] by decide) B)
  unfold Nat.ModEq at h
  rw [h] at h5
  rw [Nat.even_iff, Nat.even_iff] at he
  have hx := htest ⟨A%4,by omega⟩ ⟨B%4,by omega⟩ (by dsimp; omega) h5
  dsimp at hx
  omega

lemma odd_nonpower {n : ℕ} (h : 1 < n) (hd : ¬2 ∣ n) :
    ∀ e : ℕ, n ≠ 2^e := by
  rintro (_ | e) rfl
  · simp at h
  · exact hd (dvd_pow_self 2 (by omega))

lemma cube_plus {x M : ℕ} (hx : 6 ∣ x) (hl : 2 ≤ x) (hm : M = 2*x^3)
    (hw : ω (M+2) ≤ 2) : False := by
  let u := x+1
  let v := x^2+1-x
  have hv : v+x = x^2+1 := Nat.sub_add_cancel (by nlinarith)
  have huv : M+2 = 2*(u*v) := by
    dsimp only [u]
    nlinarith only [hm,hv,congrArg (fun z => x*z) hv]
  have hn : 0 < M+2 := by omega
  have hu2 : ¬2 ∣ u := by unfold u; omega
  have hv2 : ¬2 ∣ v := by
    have h2 : 2 ∣ x^2 := dvd_pow (show 2 ∣ x by omega) (by decide)
    omega
  have hv1 : 1 < v := by nlinarith
  refine split_factors hn hw Nat.prime_two (huv ▸ dvd_mul_right 2 (u*v))
    (by unfold u; omega) (by omega)
    (by rw [huv]; exact dvd_trans (dvd_mul_right _ _) (dvd_mul_left _ _))
    (by rw [huv]; exact dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _))
    ?_ (odd_nonpower (by unfold u; omega) hu2) (odd_nonpower hv1 hv2)
  intro q hq hqu hqv
  have heq : v+u = (x-1)*u+3 := by
    unfold u
    have hh : x-1+1 = x := by omega
    nlinarith only [hv,hh,congrArg (fun z => z*x) hh]
  have hd := dvd_add hqv hqu
  rw [heq, Nat.dvd_add_right (dvd_mul_of_dvd_right hqu _)] at hd
  have h3 := (Nat.prime_three.dvd_iff_eq hq.ne_one).mp hd
  unfold u at hqu
  subst q
  omega

lemma val_exact {p a k : ℕ} [Fact p.Prime] (ha : a ≠ 0) (h1 : p^k ∣ a)
    (h2 : ¬ p^(k+1) ∣ a) : padicValNat p a = k := by
  have lo := (padicValNat_dvd_iff_le ha).mp h1
  have hi := mt (padicValNat_dvd_iff_le ha).mpr h2
  omega

lemma smooth_lte {x e : ℕ} (hx : 0 < x) (hs : x.primeFactors ⊆ {2,3}) (he : 0 < e)
    (hd : x ∣ 5^e - 1) : x ∣ 24*e := by
  have hpos : 0 < 5^(2*e)-1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow (by positivity) (by decide))
  have hd' := dvd_trans hd (Nat.pow_sub_one_dvd_pow_sub_one 5 (dvd_mul_left e 2))
  have hbound := (Nat.factorization_le_iff_dvd hx.ne' hpos.ne').mpr hd'
  apply (Nat.factorization_prime_le_iff_dvd hx.ne' (by positivity : 24*e ≠ 0)).mp
  intro p hp
  by_cases hd : p ∣ x
  · have hm := hs (Nat.mem_primeFactors.mpr ⟨hp,hd,hx.ne'⟩)
    refine (show x.factorization p ≤ (5^(2*e)-1).factorization p from hbound p).trans ?_
    rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp]
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl
    · have h := padicValNat.pow_two_sub_one (x := 5) (n := 2*e)
        (by decide) (by decide) (by positivity) (even_two_mul e)
      rw [padicValNat.mul (by decide) he.ne', show padicValNat 2 2 = 1 from val_exact (by decide) (by decide) (by decide),
        show padicValNat 2 (5+1) = 1 from val_exact (by decide) (by decide) (by decide),
        show padicValNat 2 (5-1) = 2 from val_exact (by decide) (by decide) (by decide)] at h
      rw [padicValNat.mul (by decide) he.ne',show padicValNat 2 24 = 3 from val_exact (by decide) (by decide) (by decide)]
      omega
    · have h := padicValNat.pow_sub_pow (p := 3) (x := 25) (y := 1) (by decide)
        (by decide) (by decide) (by decide) he.ne'
      rw [one_pow, show padicValNat 3 (25-1) = 1 from val_exact (by decide) (by decide) (by decide)] at h
      rw [pow_mul, show (5:ℕ)^2 = 25 by decide,h,padicValNat.mul (by decide) he.ne',
        show padicValNat 3 24 = 1 from val_exact (by decide) (by decide) (by decide)]
  · exact (Nat.factorization_eq_zero_of_not_dvd hd).trans_le (Nat.zero_le _)

lemma five_grows {e : ℕ} (he : 10 ≤ e) : 2304 * e^2 < 5^e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e he ih =>
    rw [pow_succ 5]
    nlinarith only [ih,he,show 10^2 ≤ e^2 from Nat.pow_le_pow_left he 2,
      Nat.mul_le_mul_left e he]

lemma no_five {x z : ℕ} (hx : 240 ≤ x) (hs : x.primeFactors ⊆ {2,3})
    (hz : 1 < z) (hu : z ≤ 4*x^2) (hd : x ∣ z-1) : ∀ e : ℕ, z ≠ 5^e := by
  intro e he
  have hp : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h,pow_zero] at he; omega
  rw [he] at hd hu
  have hl := Nat.le_of_dvd (by positivity) (smooth_lte (by omega) hs hp hd)
  have hb := five_grows (e := e) (by omega)
  nlinarith only [hu,hb,Nat.pow_le_pow_left hl 2]

lemma separate (h1 : H1) : ∃ N : ℕ, 2 ≤ N ∧ ∀ w ≥ N, w.primeFactors ⊆ range 14 →
    ∀ z : ℕ, z ≠ w → w ≤ z+5 → z ≤ w+5 → ¬ z.primeFactors ⊆ range 14 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (no_near_power h1 (S := Icc 1 13)
    (fun p hp => (mem_Icc.mp hp).1) (range 14) 5)
  refine ⟨N+6,by omega,?_⟩
  intro w hw hs z hne hl hu hz
  have hs' : w.primeFactors ⊆ Icc 1 13 := by
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp hp).1.one_le,
      Nat.le_of_lt_succ (mem_range.mp (hs hp))⟩
  apply hN w (by omega) hs' z 1 2 (by omega) hz (by decide) (by decide)
  rw [one_pow,mul_one,mem_Icc]
  unfold Nat.dist
  omega

lemma minus_one {w : ℕ} (hw : 2 ≤ w) (hc : ω (w^2-1) ≤ 2)
    (hl : ¬ (w-1).primeFactors ⊆ range 14) (hr : ¬ (w+1).primeFactors ⊆ range 14)
    {p : ℕ} (hp : p.Prime) (hb : p < 14) : ¬ p ∣ w^2-1 := by
  intro hd
  obtain ⟨q,hq,hq'⟩ := Finset.not_subset.mp hl
  obtain ⟨r,hr,hr'⟩ := Finset.not_subset.mp hr
  obtain ⟨hq1,hq2,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨hr1,hr2,_⟩ := Nat.mem_primeFactors.mp hr
  rw [mem_range] at hq' hr'
  have hne : q ≠ r := by
    intro h
    subst r
    have hdiv : q ∣ 2 := by
      have := Nat.dvd_sub hr2 hq2
      rwa [show w+1-(w-1) = 2 by omega] at this
    have := Nat.le_of_dvd (by decide) hdiv
    omega
  have he : w^2-1 = (w-1)*(w+1) := by
    have h : w-1+1 = w := by omega
    have h' : w^2 = (w-1)*(w+1)+1 := by nlinarith [congrArg (fun t => t*w) h]
    omega
  exact three (Nat.sub_pos_of_lt (by nlinarith only [hw])) hc hp hq1 hr1 hd (by rw [he]; exact dvd_mul_of_dvd_left hq2 _)
    (by rw [he]; exact dvd_mul_of_dvd_right hr2 _) (by omega) (by omega) hne

lemma positive_tests {M : ℕ} (h6 : 6 ∣ M) (h5 : ¬5 ∣ M)
    (hgap : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ¬ (M+i).primeFactors ⊆ range 14)
    (hwin : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ω (M+i) ≤ 2) :
    M%5 = 4 ∧ M%7 ≠ 4 ∧ M%13 ≠ 9 ∧ M%13 ≠ 10 ∧ M%13 ≠ 12 := by
  have h (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) (p q : ℕ)
      (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp' : p < 14) (hq' : q < 14)
      (hd : p ∣ M+i) : ¬ q ∣ M+i :=
    pair_exclusion (by omega) (hwin i hi hi') (hgap i hi hi') hp hq hne hp' hq' hd
  have h25 := h 2 (by decide) (by decide) 2 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  have h35 := h 3 (by decide) (by decide) 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  have h45 := h 4 (by decide) (by decide) 2 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  have hn5 : M%5 ≠ 0 := mt Nat.dvd_of_mod_eq_zero h5
  have ha : M%5 ≠ 3 := by intro h; apply h25; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]
  have hb : M%5 ≠ 2 := by intro h; apply h35; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]
  have hc : M%5 ≠ 1 := by intro h; apply h45; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]
  have h5' : M%5 = 4 := by omega
  have h37 := h 3 (by decide) (by decide) 3 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  have h4' := h 4 (by decide) (by decide) 2 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  have h3' := h 3 (by decide) (by decide) 3 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  have h1' := h 1 (by decide) (by decide) 5 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  omega

lemma central_shape {M : ℕ} (hm : 0 < M) (h6 : 6 ∣ M) (hc : ω M ≤ 2) :
    M.primeFactors = {2,3} ∧ M = 2^(M.factorization 2)*3^(M.factorization 3) := by
  have hs := two_support hm hc Nat.prime_two Nat.prime_three (by decide) (by omega) (by omega)
  refine ⟨hs,?_⟩
  have := Nat.prod_primeFactors_pow_factorization hm.ne'
  simpa [hs] using this

lemma factors_square {M A B : ℕ} (hm : M = 2^A*3^B) (hev : Even A ∨ Even B)
    (h5 : M%5 = 1 ∨ M%5 = 4) :
    ∃ a b w : ℕ, M = 4^a*9^b ∧ M = w^2 ∧ A = 2*a ∧ B = 2*b := by
  rw [hm] at h5
  obtain ⟨he,hf⟩ := parity hev h5
  refine ⟨A/2,B/2,2^(A/2)*3^(B/2), ?_, ?_, by omega, by omega⟩
  · rw [show 4 = 2^2 by decide,show 9 = 3^2 by decide, ← pow_mul, ← pow_mul,
      show 2*(A/2) = A by omega,show 2*(B/2) = B by omega,hm]
  · rw [mul_pow, ← pow_mul, ← pow_mul,show A/2*2 = A by omega,show B/2*2 = B by omega,hm]

lemma square_exclusion {w M N : ℕ} (hN : 2 ≤ N) (hM : N^2 < M)
    (hs : M.primeFactors ⊆ range 14) (he : M = w^2) (hc : ω (M-1) ≤ 2)
    (hgap : ∀ v ≥ N, v.primeFactors ⊆ range 14 →
      ∀ z : ℕ, z ≠ v → v ≤ z+5 → z ≤ v+5 → ¬ z.primeFactors ⊆ range 14)
    (p : ℕ) (hp : p.Prime) (hb : p < 14) : M%p ≠ 1 := by
  have hw : N ≤ w := by
    by_contra! h
    exact not_le.mpr hM (he.trans_le (Nat.pow_le_pow_left h.le 2))
  have hw' : w.primeFactors ⊆ range 14 := by
    rw [he, Nat.primeFactors_pow _ (by decide)] at hs
    exact hs
  have hi := hgap w hw hw'
  rw [he] at hc
  have hdiv := minus_one (show 2 ≤ w by omega) hc (hi _ (by omega) (by omega) (by omega))
    (hi _ (by omega) (by omega) (by omega)) hp hb
  intro hz
  apply hdiv
  rw [← he]
  have hk := Nat.mod_add_div M p
  rw [hz] at hk
  exact ⟨M/p,by omega⟩

lemma squares_mod_seven (w : ℕ) : w^2%7 = 0 ∨ w^2%7 = 1 ∨ w^2%7 = 2 ∨ w^2%7 = 4 := by
  have h : ∀ r : Fin 7, r.val^2%7 = 0 ∨ r.val^2%7 = 1 ∨ r.val^2%7 = 2 ∨ r.val^2%7 = 4 := by
    decide
  simp only [Nat.pow_mod w 2 7]
  exact h ⟨w%7,by omega⟩

lemma remaining_tests {n M r : ℕ} (hn : 6 < n) (hm : n+r = M)
    (hr : r = 2 ∨ r = 4 ∨ r = 5) (h6 : 6 ∣ M)
    (hf : ∀ z ∈ Ico n (n+6), z ≠ M → ¬ z.primeFactors ⊆ range 14)
    (hw : ∀ z ∈ Ico n (n+6), ω z ≤ 2) (h5 : M%5 ≠ 0) :
    (M%5 = 1 ∨ M%5 = 4) ∧ (M%5 = 1 ∨ (M%7 ≠ 2 ∧ M%7 ≠ 4)) := by
  have ex (z : ℕ) (hz : z ∈ Ico n (n+6)) (hne : z ≠ M)
      (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hneq : p ≠ q) (hp' : p < 14)
      (hq' : q < 14) (hd : p ∣ z) : ¬ q ∣ z :=
    pair_exclusion (by have := mem_Ico.mp hz; omega) (hw z hz) (hf z hz hne)
      hp hq hneq hp' hq' hd
  have ez := ex (M-2) (mem_Ico.mpr (by omega)) (by omega) 2
  have e5 := ez 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  have e7 := ez 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  have hn2 : M%5 ≠ 2 := by omega
  have hm2 : M%7 ≠ 2 := by omega
  rcases hr with h2 | h45
  · have e52 := ex (M+2) (mem_Ico.mpr (by omega)) (by omega) 2 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    have e73 := ex (M+3) (mem_Ico.mpr (by omega)) (by omega) 3 7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    have hn3 : M%5 ≠ 3 := by omega
    have hm4 : M%7 ≠ 4 := by omega
    exact ⟨by omega,Or.inr ⟨hm2,hm4⟩⟩
  · have e53 := ex (M-3) (mem_Ico.mpr (by omega)) (by omega) 3 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    have e54 := ex (M-4) (mem_Ico.mpr (by omega)) (by omega) 2 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    have hn3 : M%5 ≠ 3 := by omega
    have hn4 : M%5 ≠ 4 := by omega
    have he : M%5 = 1 := by omega
    exact ⟨Or.inl he,Or.inl he⟩

/-- No large smooth x can have ω(4x⁴+1) ≤ 2 if 5 divides 4x⁴+1.
Each factor has the form 1 modulo x, and the LTE bound stops either
one from being a pure power of five. -/
lemma sophie_large {x M : ℕ} (hl : 240 ≤ x) (hs : x.primeFactors ⊆ {2,3})
    (hm : M = 4*x^4) (h5 : 5 ∣ M+1) (hw : ω (M+1) ≤ 2) : False := by
  let u := 2*x^2+1-2*x
  let v := 2*x^2+1+2*x
  have hu : u+2*x = 2*x^2+1 := Nat.sub_add_cancel (by nlinarith)
  have hv : v = 2*x^2+1+2*x := rfl
  have huv : M+1 = u*v := by
    rw [hv]
    have h := congrArg (fun z => z*(2*x^2+1+2*x)) hu
    nlinarith only [hm,h]
  have hu1 : 1 < u := by nlinarith
  have hv1 : 1 < v := by nlinarith
  have hnu : ∀ e : ℕ, u ≠ 5^e := by
    apply no_five hl hs hu1 (by nlinarith)
    have he : u-1+2*x = 2*x^2 := by omega
    have hd : x ∣ 2*x^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
    rw [← he] at hd
    exact (Nat.dvd_add_left (dvd_mul_left x 2)).mp hd
  have hnv : ∀ e : ℕ, v ≠ 5^e := by
    apply no_five hl hs hv1 (by nlinarith)
    have he : v-1 = 2*x^2+2*x := by omega
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) (dvd_mul_left x 2)
  refine split_factors (by omega) hw (show Nat.Prime 5 by decide) h5
    (by omega) (by omega) (by rw [huv]; exact dvd_mul_right _ _)
    (by rw [huv]; exact dvd_mul_left _ _) ?_ hnu hnv
  intro q hq hd hd'
  have he : v = u+4*x := by omega
  rw [he,Nat.dvd_add_right hd] at hd'
  have hmq : q ∣ M := by
    rw [hm,show 4*x^4 = 4*x*x^3 by ring]
    exact dvd_mul_of_dvd_left hd' _
  have := dvd_trans hd (show u ∣ M+1 by rw [huv]; exact dvd_mul_right _ _)
  exact hq.not_dvd_one ((Nat.dvd_add_right hmq).mp this)

lemma not_fourth {M a b : ℕ} (hlarge : 4*240^4 < M) (hs : M.primeFactors = {2,3})
    (h : M = 4^a*9^b) (h5 : M%5 = 4) (hc : ω (M+1) ≤ 2) :
    ¬ (a%2 = 1 ∧ b%2 = 0) := by
  rintro ⟨ha,hb⟩
  let x := 2^(a/2)*3^(b/2)
  have he : M = 4*x^4 := by
    calc
      M = 4^(2*(a/2)+1)*9^(2*(b/2)) := by
        rw [show 2*(a/2)+1 = a by omega,show 2*(b/2) = b by omega,h]
      _ = 4*x^4 := by
        dsimp only [x]
        rw [pow_succ 4,pow_mul 4, pow_mul 9, mul_pow,
          show (4:ℕ)^2 = 2^4 by decide, show (9:ℕ)^2 = 3^4 by decide,
          ← pow_mul,← pow_mul,← pow_mul,← pow_mul]
        ring_nf
  have hx : 240 ≤ x := by
    by_contra! hlt
    exact not_le.mpr hlarge (he.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt.le 4)))
  have hxd : x ∣ M := by rw [he]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have hxs : x.primeFactors ⊆ {2,3} := hs ▸ Nat.primeFactors_mono hxd (by omega)
  exact sophie_large hx hxs he (by rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,h5]) hc

lemma no_sixth {M N : ℕ} (hlarge : N^3 < M) (hN : 2 ≤ N)
    (hs : M.primeFactors ⊆ range 14) (hd : 6 ∣ M) (h5 : M%5 = 4)
    (hc : ω (M+1) ≤ 2)
    (hgap : ∀ v ≥ N, v.primeFactors ⊆ range 14 →
      ∀ z : ℕ, z ≠ v → v ≤ z+5 → z ≤ v+5 → ¬ z.primeFactors ⊆ range 14)
    {t : ℕ} (he : M = t^3) : False := by
  have ht : N ≤ t := by
    by_contra! hlt
    exact not_le.mpr hlarge (he.trans_le (Nat.pow_le_pow_left hlt.le 3))
  have hts : t.primeFactors ⊆ range 14 := by
    rw [he,Nat.primeFactors_pow _ (by decide)] at hs
    exact hs
  have ht3 : 3 ∣ t := Nat.prime_three.dvd_of_dvd_pow (n := 3) (by rw [← he]; omega)
  have ht5 : t%5 = 4 := by
    have htest : ∀ j : Fin 5, j.val^3%5 = 4 → j.val = 4 := by decide
    rw [he,Nat.pow_mod] at h5
    exact htest ⟨t%5,by omega⟩ h5
  let v := t^2+1-t
  have hv : v+t = t^2+1 := Nat.sub_add_cancel (by nlinarith)
  have hu1 : 1 < t+1 := by omega
  have hv1 : 1 < v := by nlinarith
  have heq : M+1 = (t+1)*v := by
    nlinarith only [he,hv,congrArg (fun z => t*z) hv]
  have hdu : ∀ e : ℕ, t+1 ≠ 5^e := by
    intro e h
    apply hgap t ht hts (t+1) (by omega) (by omega) (by omega)
    rw [h]
    by_cases h0 : e = 0
    · simp [h0]
    rw [Nat.primeFactors_pow _ h0,(show Nat.Prime 5 by decide).primeFactors]
    decide
  have hdv : ∀ e : ℕ, v ≠ 5^e := by
    have hsq : t^2%5 = 1 := by rw [Nat.pow_mod,ht5]
    rintro (_|e) h
    · rw [pow_zero] at h; omega
    · have hi : 5 ∣ v := by rw [h]; exact dvd_pow_self _ (by omega)
      omega
  have hp : 5 ∣ M+1 := by rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,h5]
  refine split_factors (by omega) hc (show Nat.Prime 5 by decide) hp
    (by omega) (by omega) (by rw [heq]; exact dvd_mul_right _ _)
    (by rw [heq]; exact dvd_mul_left _ _) ?_ hdu hdv
  intro q hq hqu hqv
  have heq' : v+(t+1) = (t-1)*(t+1)+3 := by
    have hh : t-1+1 = t := by omega
    nlinarith only [hv,hh,congrArg (fun z => z*t) hh]
  have hd' := dvd_add hqv hqu
  rw [heq',Nat.dvd_add_right (dvd_mul_of_dvd_right hqu _)] at hd'
  have : 3 = q := (Nat.prime_three.dvd_iff_eq hq.ne_one).mp hd'
  subst q
  omega

lemma residue_table {M a b : ℕ} (hm : M = 4^a*9^b) (h5 : M%5 = 4)
    (hn : ¬ (a%2 = 1 ∧ b%2 = 0)) :
    (M%7 ≠ 4 → M%13 ≠ 9 →
      (a%6 = 0 ∧ b%6 = 3) ∨ (a%6 = 2 ∧ b%6 = 3) ∨
      (a%6 = 4 ∧ (b%6 = 1 ∨ b%6 = 5) ∧ (M%7 = 1 ∨ M%13 = 1))) ∧
    (M%7 ≠ 1 → M%7 ≠ 2 → M%13 ≠ 1 → M%13 ≠ 3 → a%6 = 4 ∧ b%6 = 3) := by
  have ht : ∀ x y : Fin 6, let z : ℕ := 4^x.val * 9^y.val
      z%5 = 4 → ¬ (x.val%2 = 1 ∧ y.val%2 = 0) →
      (z%7 ≠ 4 → z%13 ≠ 9 →
        (x.val = 0 ∧ y.val = 3) ∨ (x.val = 2 ∧ y.val = 3) ∨
        (x.val = 4 ∧ (y.val = 1 ∨ y.val = 5) ∧ (z%7 = 1 ∨ z%13 = 1))) ∧
      (z%7 ≠ 1 → z%7 ≠ 2 → z%13 ≠ 1 → z%13 ≠ 3 → x.val = 4 ∧ y.val = 3) := by
    dsimp only
    intro x y
    fin_cases x <;> fin_cases y <;> simp +decide
  have h : M ≡ 4^(a%6) * 9^(b%6) [MOD 455] := hm ▸
    (pow_reduce (show 4^6 ≡ 1 [MOD 455] by decide) a).mul
      (pow_reduce (show 9^6 ≡ 1 [MOD 455] by decide) b)
  have h₅ := h.of_dvd (show 5 ∣ 455 by decide)
  have h₇ := h.of_dvd (show 7 ∣ 455 by decide)
  have h₁₃ := h.of_dvd (show 13 ∣ 455 by decide)
  unfold Nat.ModEq at h₅ h₇ h₁₃
  rw [h₅] at h5
  rw [h₇,h₁₃]
  exact ht ⟨a%6,by omega⟩ ⟨b%6,by omega⟩ h5 (by dsimp; omega)

lemma fourth_tests {n M : ℕ} (hn : 6 < n) (hm : n+3 = M) (h6 : 6 ∣ M)
    (hf : ∀ z ∈ Ico n (n+6), z ≠ M → ¬ z.primeFactors ⊆ range 14)
    (hw : ∀ z ∈ Ico n (n+6), ω z ≤ 2) (h5 : M%5 ≠ 0) :
    (M%5 = 1 ∨ M%5 = 4) ∧ M%7 ≠ 2 ∧ M%13 ≠ 3 := by
  have ex (z : ℕ) (hz : z ∈ Ico n (n+6)) (hne : z ≠ M)
      (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hneq : p ≠ q) (hp' : p < 14)
      (hq' : q < 14) (hd : p ∣ z) : ¬ q ∣ z :=
    pair_exclusion (by have := mem_Ico.mp hz; omega) (hw z hz) (hf z hz hne)
      hp hq hneq hp' hq' hd
  have ez := ex (M-2) (mem_Ico.mpr (by omega)) (by omega) 2
  have e5 := ez 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  have e7 := ez 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  have e53 := ex (M-3) (mem_Ico.mpr (by omega)) (by omega) 3 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  have e13 := ex (M-3) (mem_Ico.mpr (by omega)) (by omega) 3 13
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  have hn2 : M%5 ≠ 2 := by omega
  have hn3 : M%5 ≠ 3 := by omega
  have hm2 : M%7 ≠ 2 := by omega
  have hm3 : M%13 ≠ 3 := by omega
  exact ⟨by omega,hm2,hm3⟩

lemma cube_shape {a b M : ℕ} (hm : M = 4^a*9^b)
    (hb : b%6 = 3) :
    (a%6 = 0 → ∃ t : ℕ, M = t^3) ∧ (a%6 = 2 → ¬ ω (M+2) ≤ 2) := by
  constructor
  · intro h
    refine ⟨4^(a/3)*9^(b/3),?_⟩
    rw [mul_pow, ← pow_mul, ← pow_mul, show a/3*3 = a by omega, show b/3*3 = b by omega,hm]
  · intro h hw
    let u := 4^(a/6)*9^(b/6)
    have hu : 0 < u := by unfold u; positivity
    have he : M = 2*(18*u^2)^3 := by
      calc
        M = 4^(6*(a/6)+2)*9^(6*(b/6)+3) := by
          rw [show 6*(a/6)+2 = a by omega,show 6*(b/6)+3 = b by omega,hm]
        _ = 2*(18*u^2)^3 := by
          dsimp only [u]
          rw [pow_add,pow_add,mul_comm 6 (a/6),mul_comm 6 (b/6),pow_mul,pow_mul]
          ring
    exact cube_plus (dvd_mul_of_dvd_left (by decide) _)
      (by have := pow_pos hu 2; omega) he hw

/-- Necessary conditions on the two exponents in a bad interval. This
allows either valuation to be even at the outset. -/
theorem even_restriction (h1 : H1) : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r < 6 →
    let M := n+r
    6 ∣ M → (Even (M.factorization 2) ∨ Even (M.factorization 3)) →
    (∀ m ∈ Ico n (n+6), ω m ≤ 2) →
    M = 2^(M.factorization 2)*3^(M.factorization 3) ∧ M%5 = 4 ∧ M.factorization 2 % 12 = 8 ∧
    ((r = 0 ∧ (M.factorization 3 % 12 = 2 ∨ M.factorization 3 % 12 = 10)) ∨
      (r = 3 ∧ M.factorization 3 % 12 = 6)) := by
  obtain ⟨N,hN,hgap⟩ := separate h1
  filter_upwards [eventually_gt_atTop (N^3+N^2+N+4*240^4+6)] with n hn
  intro r hr M h6 hev hw
  have hc : n+r = M := rfl
  have hM : 0 < M := by omega
  have hm := hw M (mem_Ico.mpr (by omega))
  obtain ⟨hf,ha⟩ := central_shape hM h6 hm
  refine ⟨ha,?_⟩
  have hs : M.primeFactors ⊆ range 14 := by rw [hf]; decide
  have h5 : ¬ 5 ∣ M := by
    intro hd
    have : 5 ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,hd,hM.ne'⟩
    simp [hf] at this
  have h7 : M%7 ≠ 0 := by
    intro hd
    have : 7 ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,Nat.dvd_of_mod_eq_zero hd,hM.ne'⟩
    simp [hf] at this
  have hi : ∀ z ∈ Ico n (n+6), z ≠ M → ¬ z.primeFactors ⊆ range 14 := by
    intro z hz he
    obtain ⟨hl,hu⟩ := mem_Ico.mp hz
    exact hgap M (by omega) hs z he (by omega) (by omega)
  have hminus (hpos : 1 ≤ r) (w : ℕ) (he : M = w^2) :=
    square_exclusion hN (show N^2 < M by omega) hs he
      (hw (M-1) (mem_Ico.mpr (by omega))) hgap
  have hcases : r ≤ 1 ∨ r = 3 ∨ (r = 2 ∨ r = 4 ∨ r = 5) := by omega
  rcases hcases with h1 | h3 | hrest
  · have hgap' (i : ℕ) (hl : 1 ≤ i) (hu : i ≤ 4) :=
      hi (M+i) (mem_Ico.mpr (by omega)) (by omega)
    have hw' (i : ℕ) (hl : 1 ≤ i) (hu : i ≤ 4) := hw (M+i) (mem_Ico.mpr (by omega))
    obtain ⟨h5',h74,h139,_,_⟩ := positive_tests h6 h5 hgap' hw'
    obtain ⟨a,b,w,hpow,hsq,hA,hB⟩ := factors_square ha hev (Or.inr h5')
    have hn4 := not_fourth (by omega) hf hpow h5' (hw' 1 (by decide) (by decide))
    rcases (residue_table hpow h5' hn4).1 h74 h139 with ⟨ha0,hb⟩ | ⟨ha2,hb⟩ | ⟨ha4,hb,hex⟩
    · obtain ⟨t,ht⟩ := (cube_shape hpow hb).1 ha0
      exact (no_sixth (by omega) hN hs h6 h5' (hw' 1 (by decide) (by decide)) hgap ht).elim
    · exact ((cube_shape hpow hb).2 ha2 (hw' 2 (by decide) (by decide))).elim
    · have hr0 : r = 0 := by
        by_contra! hr0
        have hx := hminus (by omega) w hsq
        exact hex.elim (hx 7 (by decide) (by decide)) (hx 13 (by decide) (by decide))
      exact ⟨h5',by omega, Or.inl ⟨hr0,by omega⟩⟩
  · have hm3 : n+3 = M := by omega
    obtain ⟨h5s,h72,h133⟩ := fourth_tests (by omega) hm3 h6 hi hw (mt Nat.dvd_of_mod_eq_zero h5)
    obtain ⟨a,b,w,hpow,hsq,hA,hB⟩ := factors_square ha hev h5s
    have hx := hminus (by omega) w hsq
    have h54 := h5s.resolve_left (hx 5 (by decide) (by decide))
    have hn4 := not_fourth (by omega) hf hpow h54 (hw _ (mem_Ico.mpr (by omega)))
    obtain ⟨ha4,hb⟩ := (residue_table hpow h54 hn4).2
      (hx 7 (by decide) (by decide)) h72 (hx 13 (by decide) (by decide)) h133
    exact ⟨h54,by omega,Or.inr ⟨h3,by omega⟩⟩
  · obtain ⟨h5',hr'⟩ := remaining_tests (by omega) hc hrest h6 hi hw (mt Nat.dvd_of_mod_eq_zero h5)
    obtain ⟨a,b,w,_,hsq,_,_⟩ := factors_square ha hev h5'
    have hx := hminus (by omega) w hsq
    obtain ⟨h72,h74⟩ := hr'.resolve_left (hx 5 (by decide) (by decide))
    have h71 := hx 7 (by decide) (by decide)
    have hh := squares_mod_seven w
    rw [← hsq] at hh
    exact (hh.elim h7 (fun h => h.elim h71 (fun t => t.elim h72 h74))).elim


/-- A factor different from a prime already forced in the product must be
prime, once perfect powers have been excluded. -/
lemma cofactor_prime {z m p : ℕ} (hz : 1 < z) (hm : 0 < m)
    (hw : ω m ≤ 2) (hp : p.Prime) (hd : p ∣ m) (hnd : ¬p ∣ z) (hzm : z ∣ m)
    (hfree : ∀ q e : ℕ, 0 < q → 2 ≤ e → z ≠ q^e) : z.Prime := by
  obtain ⟨q,hq,hqz⟩ := Nat.exists_prime_and_dvd (ne_of_gt hz)
  have hpq : p ≠ q := fun h => hnd (h ▸ hqz)
  have hx : ∃ e : ℕ, z = q^e := by
    by_contra! h
    obtain ⟨r,hr,hrz,hqr⟩ := other_prime (show 0 < z by omega) h
    exact three hm hw hp hq hr hd (dvd_trans hqz hzm) (dvd_trans hrz hzm)
      hpq (fun h => hnd (h ▸ hrz)) hqr
  obtain ⟨e,he⟩ := hx
  have h1 : e = 1 := by
    have hn : e ≠ 0 := by intro h; rw [h,pow_zero] at he; omega
    by_contra h
    exact hfree q e hq.pos (by omega) he
  rwa [he,h1,pow_one]

/-- The two coprime factors w−1 and w+1 in the square case. -/
lemma flanking_primes {w : ℕ} (hw : 3 ≤ w) (he : 2 ∣ w) (hc : ω (w^2-1) ≤ 2)
    (hn : ∀ z : ℕ, Nat.dist w z = 1 → ∀ q e : ℕ, 0 < q → 2 ≤ e → z ≠ q^e) :
    (w-1).Prime ∧ (w+1).Prime := by
  have heq : w^2-1 = (w-1)*(w+1) := by
    have h : w-1+1 = w := by omega
    have h' : w^2 = (w-1)*(w+1)+1 := by nlinarith [congrArg (fun t => t*w) h]
    omega
  have hm : 0 < w^2-1 := Nat.sub_pos_of_lt (by nlinarith only [hw])
  have hsep (q : ℕ) (hq : q.Prime) (hl : q ∣ w-1) (hr : q ∣ w+1) : False := by
    have hdiv := Nat.dvd_sub hr hl
    rw [show w+1-(w-1) = 2 by omega] at hdiv
    have : 2 = q := (Nat.prime_two.dvd_iff_eq hq.ne_one).mp hdiv
    subst q
    omega
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show w+1 ≠ 1 by omega)
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (show w-1 ≠ 1 by omega)
  have hl : w-1 ∣ w^2-1 := by rw [heq]; exact dvd_mul_right _ _
  have hr : w+1 ∣ w^2-1 := by rw [heq]; exact dvd_mul_left _ _
  exact ⟨cofactor_prime (by omega) hm hc hp (dvd_trans hp' hr)
      (fun h => hsep p hp h hp') hl (hn _ (by unfold Nat.dist; omega)),
    cofactor_prime (by omega) hm hc hq (dvd_trans hq' hl)
      (hsep q hq hq') hr (hn _ (by unfold Nat.dist; omega))⟩

lemma at_five {M : ℕ} (h5 : 5 ∣ M+1) (hw : ω (M+1) ≤ 2)
    (hfree : ∀ b y e : ℕ, 0 < b → b.primeFactors ⊆ range 14 → 0 < y → 2 ≤ e →
      M+1 ≠ b*y^e) :
    ∃ e q : ℕ, 13 < q ∧ q.Prime ∧ M+1 = 5^e*q := by
  have hpf : 5 ∈ (M+1).primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,h5,by omega⟩
  have hh : (({2,5} : Finset ℕ).erase 2 ∪ (M+1).primeFactors).card ≤
      ({2,5} : Finset ℕ).card := by
    rw [show ({2,5} : Finset ℕ).erase 2 = {5} by decide,
      union_eq_right.mpr (singleton_subset_iff.mpr hpf),← prime_count]
    simpa using hw
  have hsub : ({2,5} : Finset ℕ) ∪ Icc 1 13 ⊆ range 14 := by decide
  obtain ⟨q,b,hq,hqp,hb,he⟩ := forced_prime (B := 13) (p := 2) (by decide)
    (show 0 < M+1 by omega) hh (fun b y e hb hs => hfree b y e hb (hs.trans hsub))
  have hbp : 0 < b := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at he; omega)
  have hb5 : ∃ e : ℕ, b = 5^e := by
    by_contra! h
    obtain ⟨r,hr,hrb,h5r⟩ := other_prime hbp h
    have hmem := hb (Nat.mem_primeFactors.mpr ⟨hr,hrb,hbp.ne'⟩)
    rw [show ({2,5} : Finset ℕ).erase 2 = {5} by decide,mem_singleton] at hmem
    exact h5r hmem.symm
  obtain ⟨e,rfl⟩ := hb5
  exact ⟨e,q,hq,hqp,he⟩

lemma odd_square {M t A B : ℕ} (hc : M = 6*t) (he : M = 2^A * 3^B)
    (ho : ¬ (Even A ∨ Even B)) : ∃ x : ℕ, t = x^2 := by
  rw [Nat.even_iff,Nat.even_iff] at ho
  refine ⟨2^(A/2)*3^(B/2),(Nat.mul_left_cancel (by decide : 0 < 6)) ?_⟩
  calc
    6*t = 2^(A/2*2+1)*3^(B/2*2+1) := by
      rw [show A/2*2+1 = A by omega, show B/2*2+1 = B by omega,← he,hc]
    _ = _ := by rw [pow_succ 2,pow_succ 3,pow_mul,pow_mul,mul_pow]; ring

lemma even_quotient (h1 : H1) (h3 : H3) :
    ∀ᶠ n : ℕ in atTop, ∀ r < 6, ∀ t : ℕ, n+r = 6*t →
    (∀ m ∈ Ico n (n+6), ω m ≤ 2) → ∃ x : ℕ, t = x^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (no_near_power h1 (S := {2,3}) (by intro p hp; simp at hp; omega) (range 14) 1)
  obtain ⟨K,hK⟩ := eventually_atTop.mp h3
  filter_upwards [even_restriction h1,eventually_gt_atTop (K+N^2+4*N+20)] with n hn hlarge
  intro r hr t ht hw
  let M := n+r
  have hM : M = n+r := rfl
  have hpM : 0 < M := by omega
  have h6 : 6 ∣ M := ⟨t,ht⟩
  obtain ⟨hf,he⟩ := central_shape hpM h6 (hw _ (mem_Ico.mpr (by omega)))
  by_cases hv : Even (M.factorization 2) ∨ Even (M.factorization 3)
  · exfalso
    obtain ⟨_,h5,ha,hb⟩ := hn r hr h6 hv hw
    have hb2 : 2 ≤ M.factorization 3 := by rw [hM]; omega
    have ha3 : 3 ≤ M.factorization 2 := by rw [hM]; omega
    have h72 : 72 ∣ M := by
      rw [he]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 ha3) (Nat.pow_dvd_pow 3 hb2)
    have hr' : r = 0 ∨ r = 3 := by omega
    have hfree (x z : ℕ) (hx : N ≤ x) (hxd : x ∣ M) (hz : Nat.dist x z = 1)
        (b y e : ℕ) (hb : 0 < b) (hs : b.primeFactors ⊆ range 14)
        (hy : 0 < y) (he : 2 ≤ e) : z ≠ b*y^e := by
      intro heq
      have hxs : x.primeFactors ⊆ {2,3} := hf ▸ Nat.primeFactors_mono hxd hpM.ne'
      apply hN x hx hxs b y e hb hs hy he
      rw [← heq,hz]
      exact mem_Icc.mpr ⟨le_rfl, le_rfl⟩
    have pure (x z : ℕ) (hx : N ≤ x) (hxd : x ∣ M) (hz : Nat.dist x z = 1)
        (q e : ℕ) (hq : 0 < q) (he : 2 ≤ e) : z ≠ q^e := by
      simpa using hfree x z hx hxd hz 1 q e (by decide) (by simp) hq he
    have htest (d p z : ℕ) (hd : d ∈ ({2,3,4} : Finset ℕ)) (hp : p.Prime)
        (hpd : p ∣ d) (hdz : d*z ∈ Ico n (n+6)) (hz : Nat.dist (M/d) z = 1)
        (hz' : 1 < z) (hnd : ¬p ∣ z) : z.Prime := by
      have hl : N ≤ M/d ∧ d ∣ M ∧ 0 < d := by
        simp only [mem_insert,mem_singleton] at hd
        rcases hd with rfl|rfl|rfl <;> omega
      exact cofactor_prime hz' (Nat.mul_pos hl.2.2 (by omega)) (hw _ hdz)
        hp (dvd_trans hpd (dvd_mul_right _ _)) hnd (dvd_mul_left _ _)
        (pure _ _ hl.1 (Nat.div_dvd_of_dvd hl.2.1) hz)
    have hp2 : (M/2+1).Prime :=
      htest 2 2 _ (by decide) Nat.prime_two (by decide) (mem_Ico.mpr (by omega))
        (by unfold Nat.dist; omega) (by omega) (by omega)
    have hfive := at_five (M := M) (by rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,h5])
      (hw _ (mem_Ico.mpr (by omega)))
      (hfree M _ (by omega) (dvd_refl M) (by unfold Nat.dist; omega))
    have hu := hK M (by omega) _ _ he ha hfive hp2
    rcases hb with ⟨h0,hB⟩ | ⟨h3',hB⟩
    · apply hu.1 hB
      exact ⟨htest 3 3 _ (by decide) Nat.prime_three (by decide) (mem_Ico.mpr (by omega))
          (by unfold Nat.dist; omega) (by omega) (by omega),
        htest 4 2 _ (by decide) Nat.prime_two (by decide) (mem_Ico.mpr (by omega))
          (by unfold Nat.dist; omega) (by omega) (by omega)⟩
    · obtain ⟨_,_,w,_,hsq,_,_⟩ := factors_square he hv (Or.inr h5)
      have hwN : N ≤ w := by
        by_contra! hlt
        have := hsq.trans_le (Nat.pow_le_pow_left hlt.le 2)
        omega
      have hw3 : 3 ≤ w := by
        by_contra! hlt
        have := hsq.trans_le (Nat.pow_le_pow_left (show w ≤ 2 by omega) 2)
        omega
      have hw2 : 2 ∣ w := Nat.prime_two.dvd_of_dvd_pow (n := 2) (by rw [← hsq]; omega)
      have hwd : w ∣ M := by rw [hsq]; exact dvd_pow_self _ (by decide)
      have hwc : ω (w^2-1) ≤ 2 := by rw [← hsq]; exact hw _ (mem_Ico.mpr (by omega))
      apply hu.2 hB w hsq
      exact ⟨htest 2 2 _ (by decide) Nat.prime_two (by decide) (mem_Ico.mpr (by omega))
          (by unfold Nat.dist; omega) (by omega) (by omega),
        htest 3 3 _ (by decide) Nat.prime_three (by decide) (mem_Ico.mpr (by omega))
          (by unfold Nat.dist; omega) (by omega) (by omega),
        flanking_primes hw3 hw2 hwc (fun z hz => pure w z hwN hwd hz)⟩
  · exact odd_square ht he hv

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Erdos891.erdos_891.R1.H1.lean#L7-L30 (via LTS Wiki)
theorem main : H1 → H2 → H3 → type_of% @Erdos891.erdos_891 := by
  intro h1 h2 h3 k hk
  let S := (range k).image (Nat.nth Nat.Prime)
  let P := ∏ q ∈ S, q
  have hi := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have hs : ∀ p ∈ S, p.Prime := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact Nat.prime_nth_prime i
  have hcard : S.card = k := by
    dsimp only [S]
    rw [card_image_of_injective _ hi, card_range]
  have hP : 0 < P := prod_pos fun p hp => (hs p hp).pos
  have hprod : P = ∏ i ∈ range k, Nat.nth Nat.Prime i := by
    dsimp only [P,S]
    rw [prod_image (fun _ _ _ _ e => hi e)]
  obtain ⟨B,_,hb⟩ := h2 k hk
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((pattern h1 S hs B).and hb)
  rw [← hprod]
  filter_upwards [eventually_gt_atTop (P*N), even_quotient h1 h3] with n hn hev
  obtain ⟨t,r,ht,hc,hr⟩ := multiples hP hn
  by_contra! hbad
  have hp := hN t ht.le
  obtain ⟨hts,hh⟩ := hp.1 n r hc hr (by rwa [hcard])
  apply hp.2 hts _ r hr hh
  intro heq
  have hp6 : P = 6 := by
    rw [hprod,heq]
    simp [prod_range_succ, Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three]
  rw [hp6] at hc hr hbad
  rw [heq] at hbad
  exact hev r hr t hc hbad

end OMA.R_Erdos891_erdos_891_R3
