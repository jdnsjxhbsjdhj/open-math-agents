import FormalConjectures.ErdosProblems.«769»

-- Reduction Erdos769.erdos_769.variants.growth_rate.R3 of Erdős Problem 769 — growth rate
-- Credit: @Ethant35
/-! # A bounded-index criterion for the cube cutoff

Author Ethan. Write d = (p-1)/gcd(n,p-1). This reduction is an
equivalence. The limit exists iff the two following families admit
small tiling increments not divisible by p, and then the limit is zero.

* d = 1. Ordinary grids of side less than p give no such increment.
* Each fixed d ≥ 2. Here an ordinary grid suffices if the least d-th
  power nonresidue is small. The hypothesis also allows other tilings.

A factorial estimate and a count of products show that small grids
already handle all larger indices uniformly. A descent on the modulus
lifts separate increments to all residues. For the converse we select
arbitrarily large prime dimensions congruent to one modulo a factorial.
No large prime can have bounded index in these dimensions.
-/

namespace OMA.R_Erdos769_erdos_769_variants_growth_rate_R3


open Erdos769 Finset Filter
open scoped Topology

/-- The Fermat case, including n = p-1. -/
def H1 : Prop :=
  ∀ r : ℕ, 0 < r → ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime →
    p-1 ∣ n → ∃ g : ℕ, g^r ≤ n^n ∧ Admissible n (1+g) ∧ ¬ p ∣ g

/-- A fixed nontrivial index, with the threshold allowed to depend on it. -/
def H2 : Prop :=
  ∀ r d : ℕ, 0 < r → 2 ≤ d → ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime →
    p-1 = d * n.gcd (p-1) → ∃ g : ℕ, g^r ≤ n^n ∧ Admissible n (1+g) ∧ ¬ p ∣ g

/-- Compare the multiplicity in a factorial to a count of multiples,
including when the two intervals have different lengths. -/
lemma factorialWeight {T p t : ℕ} (hp : p.Prime) (ht : p ≤ t) :
    (Nat.factorial T).factorization p * t ≤ 4*T*(t/p) := by
  let v := (Nat.factorial T).factorization p
  have hv : v * (p-1) ≤ T :=
    (Nat.mul_le_mul_right _ (Nat.factorization_factorial_le_div_pred hp T)).trans
      (Nat.div_mul_le_self _ _)
  have hv' : v*p ≤ 2*T := by
    calc
      _ ≤ v*(2*(p-1)) := Nat.mul_le_mul_left _ (by have := hp.two_le; omega)
      _ = 2*(v*(p-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hv
  have ht' : t ≤ 2*p*(t/p) := by
    have h := Nat.lt_mul_div_succ t hp.pos
    have h' := Nat.mul_le_mul_left p (Nat.one_le_div_iff hp.pos |>.mpr ht)
    rw [mul_add,mul_one] at h
    rw [mul_one] at h'
    rw [mul_assoc]
    omega
  apply Nat.le_of_mul_le_mul_right _ hp.pos
  calc
    _ = v*p*t := by unfold v; ring
    _ ≤ 2*T*(2*p*(t/p)) := Nat.mul_le_mul hv' ht'
    _ = _ := by ring

/-- Cover the small prime part of (B^16)! by copies of B!. -/
lemma smallPrimeWeight {B p : ℕ} (hp : p.Prime) (hpB : p ≤ B) :
    (Nat.factorial (B^16)).factorization p ≤
      4*B^15*(Nat.factorial B).factorization p := by
  have hdiv : B/p ≤ (Nat.factorial B).factorization p := by
    have hle : p * (B/p) ≤ B := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
    have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
      (Nat.factorial_ne_zero _)).mpr (Nat.factorial_dvd_factorial hle) p
    rw [Nat.factorization_factorial_mul hp] at h
    omega
  apply Nat.le_of_mul_le_mul_right _ (hp.pos.trans_le hpB)
  calc
    _ ≤ 4*B^16*(B/p) := factorialWeight hp hpB
    _ ≤ 4*B^16*(Nat.factorial B).factorization p := Nat.mul_le_mul_left _ hdiv
    _ = _ := by ring

/-- The factorial left over after absorbing all primes ≤ B is large. -/
lemma manyLargePrimes {B : ℕ} (hB : 1 < B) :
    B^16 ≤ 16 * ∑ p ∈ (Ioc B (B^16)).filter Nat.Prime,
      (Nat.factorial (B^16)).factorization p := by
  let T := B^16
  let v := (Nat.factorial T).factorization
  let Q := (Ioc B T).filter Nat.Prime
  let L := (Nat.factorial B)^(4*B^15)
  let R := ∏ p ∈ Q, p^(v p)
  have hpos : 0 < L*R := by
    apply Nat.mul_pos (pow_pos (Nat.factorial_pos _) _)
    exact Finset.prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  have hd : Nat.factorial T ∣ L*R := by
    apply (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) hpos.ne').mp
    intro p
    by_cases hp : p.Prime
    · rw [← hp.pow_dvd_iff_le_factorization hpos.ne']
      by_cases h : p ≤ B
      · apply dvd_mul_of_dvd_left
        rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _ (Nat.factorial_ne_zero _))]
        rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
        exact smallPrimeWeight hp h
      by_cases h' : p ≤ T
      · apply dvd_mul_of_dvd_right
        exact dvd_prod_of_mem (fun q => q^(v q)) (s := Q)
          (show p ∈ Q from mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,h'⟩,hp⟩)
      · rw [Nat.factorization_factorial_eq_zero_of_lt (lt_of_not_ge h'),pow_zero]
        exact one_dvd _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  have hlow : B^(7*T) ≤ Nat.factorial T := by
    have hhalf : 2*B^15 ≤ T := by
      unfold T
      rw [show B^16 = B*B^15 by ring]
      exact Nat.mul_le_mul_right _ hB
    calc
      _ ≤ B^(15*(T-B^15)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (B^15)^(T-B^15) := pow_mul _ _ _
      _ ≤ (Nat.factorial (B^15))*(B^15)^(T-B^15) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ _ := Nat.factorial_mul_pow_sub_le_factorial (by omega)
  have hL : L ≤ B^(4*T) := by
    calc
      _ ≤ (B^B)^(4*B^15) := Nat.pow_le_pow_left (Nat.factorial_le_pow B) _
      _ = _ := by rw [← pow_mul]; unfold T; congr 1; ring
  have hR : R ≤ B^(16*∑ p ∈ Q, v p) := by
    calc
      _ ≤ ∏ p ∈ Q, T^(v p) := Finset.prod_le_prod' fun p hp =>
        Nat.pow_le_pow_left (mem_Ioc.mp (mem_filter.mp hp).1).2 _
      _ = _ := by rw [prod_pow_eq_pow_sum,pow_mul]
  have hh := hlow.trans ((Nat.le_of_dvd hpos hd).trans (Nat.mul_le_mul hL hR))
  rw [← pow_add,pow_le_pow_iff_right₀ hB] at hh
  change T ≤ 16 * ∑ p ∈ Q, v p
  omega

lemma primeMass : ∃ C N : ℕ, 0 < C ∧ ∀ B ≥ N, ∀ t ≥ B^16,
    t ≤ C * ∑ q ∈ (Ioc B (B^16)).filter Nat.Prime, t / q := by
  refine ⟨64,2,by decide,?_⟩
  intro B hB t ht
  let T := B^16
  let v := (Nat.factorial T).factorization
  let Q := (Ioc B T).filter Nat.Prime
  apply Nat.le_of_mul_le_mul_left _ (show 0 < T by unfold T; positivity)
  calc
    _ ≤ (16 * ∑ p ∈ Q, v p) * t := Nat.mul_le_mul_right _ (manyLargePrimes hB)
    _ = 16 * ∑ p ∈ Q, v p * t := by rw [mul_assoc,sum_mul]
    _ ≤ 16 * ∑ p ∈ Q, 4*T*(t/p) := by
      refine Nat.mul_le_mul_left _ (sum_le_sum fun p h => factorialWeight
        (mem_filter.mp h).2 ((mem_Ioc.mp (mem_filter.mp h).1).2.trans ht))
    _ = _ := by rw [← mul_sum]; unfold Q T; ring

lemma fewLargeFactors {B L x : ℕ} (hB : 1 < B) (hx : 0 < x) (hle : x ≤ B^L)
    (Q : Finset ℕ) (hq : ∀ q ∈ Q, q.Prime ∧ B < q) :
    (Q.filter fun q => q ∣ x).card ≤ L := by
  let D := Q.filter fun q => q ∣ x
  have hd : (∏ q ∈ D, q) ∣ x := Finset.prod_primes_dvd x
    (fun q h => (hq q (mem_filter.mp h).1).1.prime) (fun q h => (mem_filter.mp h).2)
  apply (pow_le_pow_iff_right₀ hB).mp
  calc
    _ = ∏ _q ∈ D, B := by rw [prod_const]
    _ ≤ ∏ q ∈ D, q := prod_le_prod' fun q h => (hq q (mem_filter.mp h).1).2.le
    _ ≤ x := Nat.le_of_dvd hx hd
    _ ≤ _ := hle

/-- A set containing the initial segment and closed under multiplication
by its primes cannot be too sparse at any fixed power of B. -/
lemma productDensity {C B L : ℕ} (hC : 0 < C) (hB : 1 < B) (hL : 0 < L)
    (mass : ∀ t ≥ B^16, t ≤ C * ∑ q ∈ (Ioc B (B^16)).filter Nat.Prime, t / q)
    (P : ℕ → Prop) [DecidablePred P]
    (init : ∀ m : ℕ, 1 ≤ m → m ≤ B^16 → P m)
    (step : ∀ q x : ℕ, P q → P x → P (q*x)) :
    ∀ j ≤ L, ∀ t ≤ B^j, t ≤ (C*L)^j * ((Icc 1 t).filter P).card := by
  let R := fun t => (Icc 1 t).filter P
  have base : ∀ j t : ℕ, t ≤ B^16 → t ≤ (C*L)^j * (R t).card := by
    intro j t ht
    have he : R t = Icc 1 t := filter_true_of_mem fun m h =>
      init m (mem_Icc.mp h).1 ((mem_Icc.mp h).2.trans ht)
    rw [he,Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  intro j
  induction j with
  | zero =>
    intro _ t ht
    exact base 0 t (ht.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  | succ j ih =>
    intro hj t ht
    by_cases h : t ≤ B^16
    · exact base _ t h
    let Q := (Ioc B (B^16)).filter Nat.Prime
    have hq : ∀ q ∈ Q, q.Prime ∧ B < q := by
      intro q hq
      exact ⟨(mem_filter.mp hq).2, (mem_Ioc.mp (mem_filter.mp hq).1).1⟩
    have hrow : ∀ q ∈ Q, t / q ≤ (C*L)^j * ((R t).filter fun x => q ∣ x).card := by
      intro q ha
      have hb := (hq q ha).2
      have hle : t / q ≤ B^j := Nat.div_le_of_le_mul
        (ht.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hb.le))
      have hP := init q (by omega) (mem_Ioc.mp (mem_filter.mp ha).1).2
      apply (ih (by omega) (t/q) hle).trans
      apply Nat.mul_le_mul_left
      apply card_le_card_of_injOn (fun x => q*x)
      · intro x hx
        obtain ⟨hx, hPx⟩ := mem_filter.mp hx
        obtain ⟨hx₀,hx₁⟩ := mem_Icc.mp hx
        have hqt : q*x ≤ t := (Nat.mul_le_mul_left _ hx₁).trans
          (by rw [mul_comm]; exact Nat.div_mul_le_self _ _)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
          ⟨Nat.mul_pos (by omega) hx₀,hqt⟩,step _ _ hP hPx⟩,dvd_mul_right _ _⟩
      · intro x _ y _ he
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) he
    have hcol : (∑ q ∈ Q, ((R t).filter fun x => q ∣ x).card) ≤ L * (R t).card := by
      calc
        _ = ∑ x ∈ R t, (Q.filter fun q => q ∣ x).card := by
          simp only [Finset.card_filter]
          rw [sum_comm]
        _ ≤ ∑ _x ∈ R t, L := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨hx₀,hx₁⟩ := mem_Icc.mp (mem_filter.mp hx).1
          exact fewLargeFactors hB hx₀
            (hx₁.trans (ht.trans (Nat.pow_le_pow_right (by omega) hj))) Q hq
        _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
    calc
      _ ≤ C * ∑ q ∈ Q, t / q := mass t (le_of_not_ge h)
      _ ≤ C * ∑ q ∈ Q, (C*L)^j * ((R t).filter fun x => q ∣ x).card :=
        Nat.mul_le_mul_left _ (sum_le_sum hrow)
      _ = C * ((C*L)^j * ∑ q ∈ Q, ((R t).filter fun x => q ∣ x).card) := by rw [← mul_sum]
      _ ≤ C * ((C*L)^j * (L * (R t).card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcol)
      _ = (C*L)^(j+1) * (R t).card := by ring

lemma rootCount {p n t : ℕ} (hp : p.Prime) (hn : 0 < n) (ht : t < p) :
    ((Icc 1 t).filter fun x => x^n ≡ 1 [MOD p]).card ≤ n.gcd (p-1) := by
  have : Fact p.Prime := ⟨hp⟩
  let R := Polynomial.nthRootsFinset (n.gcd (p-1)) (1 : ZMod p)
  have hsize : R.card ≤ n.gcd (p-1) := by
    unfold R
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  apply le_trans _ hsize
  apply card_le_card_of_injOn (fun x : ℕ => (x : ZMod p))
  · intro x h
    obtain ⟨hx,he⟩ := mem_filter.mp h
    have hv : (x : ZMod p)^n = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr he
    have hne : (x : ZMod p) ≠ 0 := by
      intro hzero
      rw [hzero, zero_pow hn.ne'] at hv
      exact zero_ne_one hv
    exact (Polynomial.mem_nthRootsFinset (Nat.gcd_pos_of_pos_left _ hn) _).mpr
      (pow_gcd_eq_one.mpr ⟨hv,ZMod.pow_card_sub_one_eq_one hne⟩)
  · intro x hx y hy he
    have hx' := (mem_Icc.mp (mem_filter.mp hx).1).2.trans_lt ht
    have hy' := (mem_Icc.mp (mem_filter.mp hy).1).2.trans_lt ht
    have := (ZMod.natCast_eq_natCast_iff' _ _ p).mp he
    rwa [Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] at this


/-- If no small grid escapes p, the index of the subgroup of n-th roots
is bounded in terms of the power controlling the grid size. -/
lemma boundedIndex {C B L n p : ℕ} (hC : 0 < C) (hB : 1 < B) (hL : 0 < L)
    (hn : 0 < n) (hp : p.Prime) (hbig : (C*L)^L * n < B^L)
    (mass : ∀ t ≥ B^16, t ≤ C * ∑ q ∈ (Ioc B (B^16)).filter Nat.Prime, t / q)
    (hall : ∀ m : ℕ, 1 ≤ m → m ≤ B^16 → m^n ≡ 1 [MOD p]) :
    ∃ d : ℕ, 0 < d ∧ d ≤ (C*L)^L ∧ p-1 = d * n.gcd (p-1) := by
  let t := min (p-1) (B^L)
  let M := (C*L)^L
  have hpt := hp.two_le
  have hc := productDensity hC hB hL mass (fun x => x^n ≡ 1 [MOD p]) hall
    (fun q x hq hx => by simpa [mul_pow] using hq.mul hx) L le_rfl t (min_le_right _ _)
  have hcnt := rootCount hp hn (show t < p by unfold t; omega)
  have ht : t ≤ M * n.gcd (p-1) := hc.trans (Nat.mul_le_mul_left _ hcnt)
  have hlt : t < B^L := ht.trans_lt
    ((Nat.mul_le_mul_left M (Nat.gcd_le_left (p-1) hn)).trans_lt hbig)
  have heq : t = p-1 := by unfold t at *; omega
  rw [heq] at ht
  let u := (p-1) / n.gcd (p-1)
  have hue : u * n.gcd (p-1) = p-1 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hul : u ≤ M := Nat.le_of_mul_le_mul_right (hue.le.trans ht) (Nat.gcd_pos_of_pos_left _ hn)
  have hup : 0 < u := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at hue; omega
  exact ⟨u,hup,hul,hue.symm⟩

lemma rootWindow (r L : ℕ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∃ B : ℕ, L < B ∧ 1 < B ∧
      (B^16)^r ≤ n ∧ L * n < B^(32*r+1) := by
  let W := max (L+1) 2
  filter_upwards [eventually_ge_atTop (W^(16*r))] with n hn
  let P := fun b : ℕ => b^(16*r) ≤ n
  have hpow : ∀ m : ℕ, m ≤ m^(16*r) := fun m => Nat.le_self_pow (by positivity) _
  let B := Nat.findGreatest P n
  have hle : W ≤ n := (hpow W).trans hn
  have hgood : P B := Nat.findGreatest_spec hle (show P W from hn)
  have hw : W ≤ B := Nat.le_findGreatest hle (show P W from hn)
  have hB : 1 < B := by unfold W at hw; omega
  have hL : L < B := by unfold W at hw; omega
  have hnext : n < (B+1)^(16*r) := by
    by_contra! h
    have hle := (hpow (B+1)).trans h
    exact Nat.findGreatest_is_greatest (P:=P) (n:=n) (show B < B+1 by omega) hle h
  refine ⟨B,hL,hB,by rwa [← pow_mul],?_⟩
  have hn' : n < B^(32*r) := by
    calc
      _ < (B+1)^(16*r) := hnext
      _ ≤ (B^2)^(16*r) := Nat.pow_le_pow_left (by nlinarith) _
      _ = _ := by rw [← pow_mul, show 2*(16*r) = 32*r by omega]
  rw [pow_succ']
  exact (Nat.mul_le_mul_right n hL.le).trans_lt (Nat.mul_lt_mul_of_pos_left hn' (by omega))

lemma gridAlternative
    (hgrid : ∀ n m : ℕ, 0 < m → Admissible n (m^n))
    (r : ℕ) (hr : 0 < r) :
    ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime →
      (∃ g : ℕ, g^r ≤ n^n ∧ Admissible n (1+g) ∧ ¬ p ∣ g) ∨
      (∃ d : ℕ, 0 < d ∧ d ≤ M ∧ p-1 = d * n.gcd (p-1)) := by
  obtain ⟨C,N,hC,hM⟩ := primeMass
  let L := 32*r+1
  let A := (C*L)^L
  refine ⟨A,?_⟩
  filter_upwards [rootWindow r (max A N) hr,eventually_gt_atTop 0] with n hwin hn
  obtain ⟨B,hB₀,hB,hsize,hbig⟩ := hwin
  intro p hp
  by_cases h : ∀ m : ℕ, 1 ≤ m → m ≤ B^16 → m^n ≡ 1 [MOD p]
  · have hbig' : A * n < B^L := (Nat.mul_le_mul_right _ (le_max_left A N)).trans_lt hbig
    have hBN : N ≤ B := (le_max_right _ _).trans hB₀.le
    exact Or.inr (boundedIndex hC hB (by unfold L; omega : 0 < L) hn hp hbig' (hM B hBN) h)
  left
  push Not at h
  obtain ⟨m,hm,hm',hmod⟩ := h
  have hm1 : 1 ≤ m^n := Nat.one_le_pow _ _ hm
  refine ⟨m^n-1,?_,?_,?_⟩
  · calc
      _ ≤ (m^n)^r := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ = (m^r)^n := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left ((Nat.pow_le_pow_left hm' _).trans hsize) _
  · rw [Nat.add_sub_of_le hm1]
    exact hgrid n m hm
  · intro hd
    exact hmod ((Nat.modEq_iff_dvd' hm1).mpr hd).symm


lemma smallWitnesses (h₁ : H1) (h₂ : H2)
    (hgrid : ∀ n m : ℕ, 0 < m → Admissible n (m^n)) (r : ℕ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime →
      ∃ g : ℕ, g^r ≤ n^n ∧ Admissible n (1+g) ∧ ¬ p ∣ g := by
  obtain ⟨M,hM⟩ := gridAlternative hgrid r hr
  have hall : ∀ᶠ n : ℕ in atTop, ∀ d ∈ Icc 2 M, ∀ p : ℕ, p.Prime →
      p-1 = d * n.gcd (p-1) → ∃ g : ℕ, g^r ≤ n^n ∧ Admissible n (1+g) ∧ ¬ p ∣ g := by
    exact (eventually_all_finset _).mpr fun d hd => h₂ r d hr (mem_Icc.mp hd).1
  filter_upwards [hM,h₁ r hr,hall] with n hdim hf hg
  intro p hp
  rcases hdim p hp with he|⟨d,hd,hdM,heq⟩
  · exact he
  by_cases hd' : d = 1
  · rw [hd',one_mul] at heq
    exact hf p hp (heq.symm ▸ Nat.gcd_dvd_left n (p-1))
  exact hg d (mem_Icc.mpr ⟨by omega,hdM⟩) p hp heq

lemma liftResidue {d g x y : ℕ} (hd : 0 < d) (hg : 0 < g) (hy : y ≡ x [MOD d.gcd g]) :
    ∃ u < d, y + g*u ≡ x [MOD d] := by
  obtain ⟨z,hx,hz⟩ := Nat.chineseRemainder' hy.symm
  let w := d*g*y + z
  have hw : w ≡ z [MOD d*g] := Nat.ModEq.modulus_mul_add
  have hyw : y ≤ w := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hd hg)).trans
    (Nat.le_add_right _ _)
  have hg' := (hw.of_dvd (dvd_mul_left _ _)).trans hz
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hyw).mp hg'.symm
  refine ⟨t % d,Nat.mod_lt _ hd,?_⟩
  have hwd := (hw.of_dvd (dvd_mul_right _ _)).trans hx
  have heq : y + g*t = w := by omega
  have hmod := ((Nat.mod_modEq t d).mul_left g).add_left y
  rw [heq] at hmod
  exact hmod.trans hwd

lemma repeatAdd {A : ℕ → Prop} (hz : A 0) (ha : ∀ a b, A a → A b → A (a+b))
    {g : ℕ} (hg : A g) (t : ℕ) : A (g*t) := by
  induction t with
  | zero => simpa
  | succ t ih => rw [Nat.mul_succ]; exact ha _ _ ih hg

/-- Descent on the modulus. An increment escaping one prime factor
of d leaves only the smaller modulus gcd(d,g) to be handled first. -/
lemma residueBound {A : ℕ → Prop} (hz : A 0) (ha : ∀ a b, A a → A b → A (a+b))
    {m U : ℕ} (hm : 0 < m)
    (escape : ∀ p : ℕ, p.Prime → p ∣ m → ∃ g ≤ U, A g ∧ ¬ p ∣ g)
    (d : ℕ) (hdm : d ∣ m) (x : ℕ) :
    ∃ y ≤ d^2 * U, A y ∧ y ≡ x [MOD d] := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hd := Nat.pos_of_dvd_of_pos hdm hm
    by_cases h1 : d = 1
    · exact ⟨0,Nat.zero_le _,hz,by unfold Nat.ModEq; rw [h1,Nat.mod_one,Nat.mod_one]⟩
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨g,hg,hga,hpg⟩ := escape p hp (hpd.trans hdm)
    have hg₀ : 0 < g := Nat.pos_of_ne_zero fun h => hpg (by simp [h])
    have hlt : d.gcd g < d := by
      refine lt_of_le_of_ne (Nat.gcd_le_left _ hd) ?_
      intro he
      exact hpg (hpd.trans (he ▸ Nat.gcd_dvd_right d g))
    obtain ⟨y,hy,hya,hym⟩ := ih (d.gcd g) hlt ((Nat.gcd_dvd_left d g).trans hdm)
    obtain ⟨u,hu,hmod⟩ := liftResidue hd hg₀ hym
    refine ⟨y+g*u,?_,ha _ _ hya (repeatAdd hz ha hga u),hmod⟩
    calc
      _ ≤ (d.gcd g)^2*U + U*d := Nat.add_le_add hy (Nat.mul_le_mul hg hu.le)
      _ = ((d.gcd g)^2+d)*U := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)

lemma cutoffBound {n m U : ℕ} (hm : 0 < m)
    (hz : Admissible n 1) (hbase : Admissible n (1+m))
    (ha : ∀ a b, Admissible n (1+a) → Admissible n (1+b) → Admissible n (1+(a+b)))
    (escape : ∀ p : ℕ, p.Prime → p ∣ m →
      ∃ g ≤ U, Admissible n (1+g) ∧ ¬ p ∣ g) :
    ∃ c ≤ m^2*U+1, IsCutoff n c := by
  classical
  let A := fun a => Admissible n (1+a)
  have hzero : A 0 := hz
  have htail : ∀ k, m^2*U+1 ≤ k → Admissible n k := by
    intro k hk
    obtain ⟨y,hy,hya,hym⟩ := residueBound (A:=A) hzero ha hm escape m dvd_rfl (k-1)
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (show y ≤ k-1 by omega)).mp hym
    have h : A (y+m*t) := ha _ _ hya (repeatAdd (A:=A) hzero ha hbase t)
    change Admissible n (1+(y+m*t)) at h
    rwa [show 1+(y+m*t) = k by omega] at h
  have hex : ∃ c : ℕ, ∀ k, c ≤ k → Admissible n k := ⟨_,htail⟩
  refine ⟨Nat.find hex, Nat.find_min' hex htail, Nat.find_spec hex, ?_⟩
  by_cases h : Nat.find hex = 0
  · exact Or.inl h
  right
  intro hprev
  apply Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  intro k hk
  rcases eq_or_lt_of_le hk with he|he
  · rwa [← he]
  exact Nat.find_spec hex _ (by omega)


/-- Use an arbitrary finite index set while constructing a tiling. -/
lemma pack {n k : ℕ} {ι : Type} [Fintype ι] (Q : ι → Cube n)
    (hk : Fintype.card ι = k) (hin : ∀ i, (Q i).InsideUnit)
    (hc : ∀ x, InUnit x → ∃! i, (Q i).Mem x) : Admissible n k := by
  let e : Fin k ≃ ι := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨Q ∘ e, fun i => hin _, ?_⟩
  intro x hx
  obtain ⟨i,hi,hu⟩ := hc x hx
  refine ⟨e.symm i, by simpa using hi, ?_⟩
  exact fun j hj => e.injective ((hu _ hj).trans (e.apply_symm_apply i).symm)

lemma grid (n m : ℕ) (hm : 0 < m) : Admissible n (m^n) := by
  let Q : (Fin n → Fin m) → Cube n := fun i =>
    ⟨fun j => ((i j).val : ℝ) / m, 1/(m : ℝ)⟩
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  refine pack Q (by simp) ?_ ?_
  · intro i
    refine ⟨by change 0 < 1 / (m : ℝ); positivity, fun j => ?_⟩
    change 0 ≤ ((i j).val : ℝ) / m ∧ ((i j).val : ℝ) / m + 1 / (m : ℝ) ≤ 1
    refine ⟨by positivity, ?_⟩
    rw [← add_div, div_le_iff₀ hm',one_mul]
    exact_mod_cast (i j).isLt
  · intro x hx
    have hnon : ∀ j, 0 ≤ x j * m := fun j => mul_nonneg (hx j).1 hm'.le
    let i : Fin n → Fin m := fun j => ⟨⌊x j * m⌋₊, by
      rw [Nat.floor_lt (hnon j)]
      simpa using mul_lt_mul_of_pos_right (hx j).2 hm'⟩
    have hmem : ∀ t, (Q t).Mem x ↔ t = i := by
      intro t
      have he : (Q t).Mem x ↔ ∀ j, (i j).val = (t j).val := by
        change (∀ j, ((t j).val : ℝ) / m ≤ x j ∧
          x j < ((t j).val : ℝ) / m + 1 / (m : ℝ)) ↔ _
        apply forall_congr'
        intro j
        rw [div_le_iff₀ hm', ← add_div, lt_div_iff₀ hm']
        exact (Nat.floor_eq_iff (hnon j)).symm
      rw [he]
      exact ⟨fun h => funext fun j => Fin.ext (h j).symm, fun h j => by rw [h]⟩
    exact ⟨i,(hmem i).mpr rfl,fun t => (hmem t).mp⟩

/-- Replace tile zero in the first dissection by a scaled copy of the second. -/
lemma glue (n a b : ℕ) (ha : Admissible n (1+a)) (hb : Admissible n (1+b)) :
    Admissible n (1+(a+b)) := by
  rw [add_comm 1] at ha hb
  obtain ⟨A,hA,hcover⟩ := ha
  obtain ⟨B,hB,hfill⟩ := hb
  let q := A 0
  have hq : q.InsideUnit := hA 0
  have hs := hq.1
  let scaled := fun i : Fin (b+1) =>
    Cube.mk (fun j => q.lower j + (B i).lower j * q.side) ((B i).side * q.side)
  let Q : Fin a ⊕ Fin (b+1) → Cube n := Sum.elim (fun i => A i.succ) scaled
  let u := fun (x : Fin n → ℝ) j => (x j - q.lower j) / q.side
  have hunit : ∀ x, InUnit (u x) ↔ q.Mem x := by
    intro x
    apply forall_congr'
    intro j
    unfold u
    rw [le_div_iff₀ hs, div_lt_iff₀ hs]
    constructor <;> intro h <;> constructor <;> linarith
  have hmem : ∀ i x, (scaled i).Mem x ↔ (B i).Mem (u x) := by
    intro i x
    apply forall_congr'
    intro j
    dsimp [scaled,u]
    rw [le_div_iff₀ hs, div_lt_iff₀ hs]
    constructor <;> intro h <;> constructor <;> linarith
  have hout : ∀ i x, (scaled i).Mem x → q.Mem x := by
    intro i x hx
    apply (hunit x).mp
    intro j
    obtain ⟨hl,hr⟩ := (hmem i x).mp hx j
    exact ⟨((hB i).2 j).1.trans hl,hr.trans_le ((hB i).2 j).2⟩
  refine pack Q (by simp; omega) ?_ ?_
  · rintro (i|i)
    · exact hA _
    · change (scaled i).InsideUnit
      refine ⟨mul_pos (hB i).1 hs, fun j => ?_⟩
      dsimp [scaled]
      have h₁ := hq.2 j
      have h₂ := (hB i).2 j
      exact ⟨add_nonneg h₁.1 (mul_nonneg h₂.1 hs.le),
        by linarith [mul_le_mul_of_nonneg_right h₂.2 hs.le]⟩
  intro x hx
  obtain ⟨i,hi,hu⟩ := hcover x hx
  cases i using Fin.cases with
  | zero =>
    obtain ⟨j,hj,hv⟩ := hfill (u x) ((hunit x).mpr hi)
    refine ⟨Sum.inr j, (hmem j x).mpr hj, ?_⟩
    rintro (r|r) hr
    · exact (Fin.succ_ne_zero r (hu r.succ hr)).elim
    · exact congrArg Sum.inr (hv r ((hmem r x).mp hr))
  | succ j =>
    refine ⟨Sum.inl j,hi,?_⟩
    rintro (r|r) hr
    · exact congrArg Sum.inl (Fin.succ_injective _ (hu r.succ hr))
    · exact (Fin.succ_ne_zero j (hu 0 (hout r x hr)).symm).elim


lemma baseGrid (n : ℕ) (hn : 0 < n) :
    0 < 2^n-1 ∧ Admissible n (1+(2^n-1)) := by
  have h : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
  exact ⟨by omega,by rw [Nat.add_sub_of_le h.le]; exact grid n 2 (by decide)⟩

lemma oneTile (n : ℕ) : Admissible n 1 := by
  simpa using grid n 1 (by decide)

lemma cutoffExists (n : ℕ) (hn : 0 < n) : ∃ c : ℕ, IsCutoff n c := by
  · obtain ⟨hm,hbase⟩ := baseGrid n hn
    have escape : ∀ p : ℕ, p.Prime → p ∣ 2^n-1 →
        ∃ g ≤ (2^n)^n, Admissible n (1+g) ∧ ¬p ∣ g := by
      intro p hp hpd
      have hle : p ≤ 2^n := (Nat.le_of_dvd hm hpd).trans (Nat.sub_le _ _)
      have hpos : 1 ≤ p^n := Nat.one_le_pow _ _ hp.pos
      refine ⟨p^n-1,(Nat.sub_le _ _).trans (Nat.pow_le_pow_left hle _),?_,?_⟩
      · rw [Nat.add_sub_of_le hpos]
        exact grid _ _ hp.pos
      · intro hd
        have h : p ∣ p^n := dvd_pow_self p hn.ne'
        exact hp.not_dvd_one ((Nat.dvd_sub_iff_right hpos h).mp hd)
    obtain ⟨d,_,hd⟩ := cutoffBound hm (oneTile n) hbase (glue n) escape
    exact ⟨d,hd⟩

lemma growthPower (c : ℕ → ℕ) (hc : ∀ n, 0 < n → IsCutoff n (c n))
    (r : ℕ) (hr : 0 < r) (n : ℕ) (hn : 8^r ≤ n) (hn₀ : 0 < n)
    (he : ∀ p : ℕ, p.Prime → ∃ g : ℕ, g^r ≤ n^n ∧ Admissible n (1+g) ∧ ¬ p ∣ g) :
    (c n)^r ≤ n^(2*n) := by
  let P := fun u : ℕ => u^r ≤ n^n
  let U := Nat.findGreatest P (n^n)
  have hpos : 1 ≤ n^n := Nat.one_le_pow _ _ hn₀
  have h1 : P 1 := by simpa [P]
  have hU : P U := Nat.findGreatest_spec hpos h1
  have hU₀ : 1 ≤ U := Nat.le_findGreatest hpos h1
  obtain ⟨hm,hbase⟩ := baseGrid n hn₀
  have hes : ∀ p : ℕ, p.Prime → p ∣ 2^n-1 →
      ∃ g ≤ U, Admissible n (1+g) ∧ ¬p ∣ g := by
    intro p hp _
    obtain ⟨g,hg,hga,hpg⟩ := he p hp
    exact ⟨g,Nat.le_findGreatest ((Nat.le_self_pow hr.ne' _).trans hg)
      (show P g from hg),hga,hpg⟩
  obtain ⟨d,hd,hcut⟩ := cutoffBound hm (oneTile n) hbase (glue n) hes
  have hcd : c n ≤ d := by
    by_contra! hc'
    rcases (hc n hn₀).2 with h|h
    · omega
    · exact h (hcut.1 (c n-1) (by omega))
  have hpower : (2^n-1)^2 ≤ 4^n := by
    calc
      _ ≤ ((2:ℕ)^n)^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ = ((2:ℕ)^2)^n := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ = _ := by norm_num
  have hcn : c n ≤ 8^n*U := by
    calc
      _ ≤ (2^n-1)^2*U+1 := hcd.trans hd
      _ ≤ 4^n*U+1 := Nat.add_le_add (Nat.mul_le_mul_right U hpower) le_rfl
      _ ≤ 2*(4^n*U) := by
        have : 0 < 4^n*U := by positivity
        omega
      _ ≤ 2^n*(4^n*U) := Nat.mul_le_mul_right _ (Nat.le_self_pow hn₀.ne' _)
      _ = _ := by rw [← mul_assoc,← mul_pow]; norm_num
  calc
    _ ≤ (8^n*U)^r := Nat.pow_le_pow_left hcn _
    _ = (8^r)^n*U^r := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n]
    _ ≤ n^n*n^n := Nat.mul_le_mul (Nat.pow_le_pow_left hn _) hU
    _ = _ := by rw [two_mul,pow_add]

lemma ratioBound {c : ℕ → ℕ} {r n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hr : 2/ε < (r:ℝ)) (hn : 1 < n) (hpow : (c n)^r ≤ n^(2*n)) :
    dist (Real.log (c n) / (n * Real.log n)) 0 < ε := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hln := Real.log_pos hn'
  have hpos : 0 < (n:ℝ)*Real.log n := by positivity
  by_cases hzero : c n = 0
  · simpa [hzero] using hε
  have hcn : 1 ≤ (c n:ℝ) := by exact_mod_cast (show 1 ≤ c n by omega)
  have hcpos : 0 < (c n:ℝ) := by linarith
  have hlog := Real.log_le_log (by positivity : 0 < (c n:ℝ)^r)
    (show (c n:ℝ)^r ≤ (n:ℝ)^(2*n) by exact_mod_cast hpow)
  rw [Real.log_pow,Real.log_pow] at hlog
  push_cast at hlog
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Real.log_nonneg hcn) hpos.le),
    div_lt_iff₀ hpos]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (r:ℝ) by positivity)
  nlinarith only [hlog,mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hr) hpos]

lemma sufficient : H1 → H2 → type_of% @Erdos769.erdos_769.variants.growth_rate := by
  intro h₁ h₂
  choose! c hc using cutoffExists
  refine ⟨c,hc,0,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨r,hr⟩ := exists_nat_gt (2/ε)
  have hr₀ : 0 < r := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 2/ε) hr)
  filter_upwards [smallWitnesses h₁ h₂ grid r hr₀,eventually_ge_atTop (8^r),
    eventually_gt_atTop 1] with n he hn8 hn
  have hpow := growthPower c hc r hr₀ n hn8 (by omega) he
  exact ratioBound hε hr hn hpow

/-- For prime dimensions congruent to one modulo (M+1)!, bounded
index can occur only for primes at most M+1. -/
lemma specialPrime {n p M d : ℕ} (hn : n.Prime) (hp : p.Prime)
    (hmod : n ≡ 1 [MOD Nat.factorial (M+1)]) (hd : 0 < d) (hdM : d ≤ M)
    (he : p-1 = d * n.gcd (p-1)) : p ≤ M+1 := by
  have hp2 := hp.two_le
  have hn2 := hn.two_le
  rcases (Nat.dvd_prime hn).mp (Nat.gcd_dvd_left n (p-1)) with h|h
  · rw [h,mul_one] at he
    omega
  rw [h] at he
  have hdvd : d+1 ∣ n-1 := (Nat.dvd_factorial (by omega) (by omega : d+1 ≤ M+1)).trans
    ((Nat.modEq_iff_dvd' hn.pos).mp hmod.symm)
  have hp' : d+1 ∣ p := by
    have heq : p = d*(n-1)+(d+1) := by
      rw [Nat.mul_sub_left_distrib,mul_one]
      have hh := Nat.le_mul_of_pos_right d hn.pos
      omega
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right hdvd _) dvd_rfl
  rcases (Nat.dvd_prime hp).mp hp' with h'|h' <;> omega

/-- Arbitrarily large dimensions with a subpower cutoff, unconditionally. -/
lemma arbitrarilySmall (c : ℕ → ℕ) (hc : ∀ n, 0 < n → IsCutoff n (c n))
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, dist (Real.log (c n) / (n * Real.log n)) 0 < ε := by
  obtain ⟨r,hr⟩ := exists_nat_gt (2/ε)
  have hr₀ : 0 < r := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 2/ε) hr)
  obtain ⟨M,hM⟩ := gridAlternative grid r hr₀
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 hM
  obtain ⟨n,hn,hn₀,hmod⟩ := Nat.exists_prime_gt_modEq_one
    (N + N₀ + 8^r + (M+1)^r) (Nat.factorial_ne_zero (M+1))
  have hbig : N + N₀ + 8^r ≤ n := (Nat.le_add_right _ _).trans hn₀.le
  have hbig' : N + N₀ ≤ n := (Nat.le_add_right _ _).trans hbig
  refine ⟨n,(Nat.le_add_right _ _).trans hbig',ratioBound hε hr hn.two_le
    (growthPower c hc r hr₀ n ((Nat.le_add_left _ _).trans hbig) hn.pos ?_)⟩
  intro p hp
  rcases hN₀ n (by omega) p hp with he|⟨d,hd,hdM,he⟩
  · exact he
  have hple := specialPrime hn hp hmod hd hdM he
  have hpw : p^r ≤ n := (Nat.pow_le_pow_left hple _).trans
    ((Nat.le_add_left _ _).trans hn₀.le)
  have hpos : 1 ≤ p^n := Nat.one_le_pow _ _ hp.pos
  refine ⟨p^n-1,?_,?_,?_⟩
  · calc
      _ ≤ (p^n)^r := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ = (p^r)^n := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left hpw _
  · rw [Nat.add_sub_of_le hpos]
    exact grid _ _ hp.pos
  · intro h
    exact hp.not_dvd_one ((Nat.dvd_sub_iff_right hpos (dvd_pow_self p hn.ne_zero)).mp h)

lemma onlyLimit (c : ℕ → ℕ) (hc : ∀ n, 0 < n → IsCutoff n (c n)) (γ : ℝ)
    (ht : Tendsto (fun n : ℕ => Real.log (c n) / (n * Real.log n)) atTop (𝓝 γ)) :
    γ = 0 := by
  by_contra h
  have hd := dist_pos.mpr h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht (dist γ 0 / 2) (by positivity))
  obtain ⟨n,hn,hle⟩ := arbitrarilySmall c hc _ (half_pos hd) N
  have hne := hN n hn
  rw [dist_comm] at hne
  exact (lt_irrefl (dist γ 0)) (calc
    _ ≤ _ := dist_triangle γ (Real.log (c n) / (n * Real.log n)) 0
    _ < dist γ 0 / 2 + dist γ 0 / 2 := add_lt_add hne hle
    _ = _ := add_halves _)

lemma necessary (ht : type_of% @Erdos769.erdos_769.variants.growth_rate) : H1 ∧ H2 := by
  obtain ⟨c,hc,γ,hlim⟩ := ht
  rw [onlyLimit c hc γ hlim] at hlim
  have hall : ∀ r : ℕ, 0 < r → ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime →
      ∃ g : ℕ, g^r ≤ n^n ∧ Admissible n (1+g) ∧ ¬ p ∣ g := by
    intro r hr
    have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1 / r by positivity)),
      eventually_gt_atTop 1] with n hn hn₁
    have ha := (hc n (by omega)).1
    have hcn : 0 < c n := by
      by_contra! hz
      obtain ⟨T,_,hf⟩ := ha 0 hz
      obtain ⟨i,_⟩ := hf (fun _ => 0) (fun _ => ⟨le_rfl,zero_lt_one⟩)
      exact Fin.elim0 i
    have hn' : 1 < (n:ℝ) := by exact_mod_cast hn₁
    have hln := Real.log_pos hn'
    have hfrac := (div_lt_div_iff₀ (show 0 < (n:ℝ)*Real.log n by positivity) hr').mp hn
    have hpow : (c n)^r ≤ n^n := by
      have hreal : (c n:ℝ)^r < (n:ℝ)^n := by
        apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
        rw [Real.log_pow,Real.log_pow]
        nlinarith only [hfrac]
      exact_mod_cast hreal.le
    intro p hp
    by_cases hdiv : p ∣ c n
    · refine ⟨c n-1,(Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans hpow,
        by rw [Nat.add_sub_of_le hcn]; exact ha _ le_rfl,?_⟩
      exact fun h => hp.not_dvd_one ((Nat.dvd_sub_iff_right hcn hdiv).mp h)
    · exact ⟨c n,hpow,ha _ (by omega),hdiv⟩
  exact ⟨fun r hr => (hall r hr).mono fun _ h p hp _ => h p hp,
    fun r _ hr _ => (hall r hr).mono fun _ h p hp _ => h p hp⟩

lemma criterion : (type_of% @Erdos769.erdos_769.variants.growth_rate) ↔ H1 ∧ H2 :=
  ⟨necessary,fun h => sufficient h.1 h.2⟩

theorem main : H1 → H2 → type_of% @Erdos769.erdos_769.variants.growth_rate :=
  fun h₁ h₂ => criterion.mpr ⟨h₁,h₂⟩

end OMA.R_Erdos769_erdos_769_variants_growth_rate_R3
