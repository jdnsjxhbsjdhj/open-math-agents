import OMAReductions.R_Erdos855_erdos_855_R2

-- Credit: @kumagi
-- Credit: @perturbedmuffin (imported eventual logarithm bound)
/-!
Sieve the window first by the primes up to y. Its surviving offsets depend
only on x modulo the primorial of y. Every composite survivor has a unique
least prime p > y, so p strikes at most once, at the quotient ⌊x/p⌋+1.
Below (y+1)³ that quotient must itself be prime. Below (y+1)² there are
no strikes. This gives exact counts, including on the square diagonal.
-/

namespace OMA.R_Erdos855_erdos_855_R2_H2_R2
open Finset Filter
open scoped Nat.Prime

/-- Before the first possible composite survivor. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ x y : ℕ, N ≤ y → y ≤ x →
    (y : ℝ) * (Real.log ((x : ℝ)+2))^2 < x →
    x+y < (y+1)^2 →
    ((Icc 1 y).filter fun a => (x % primorial y + a).Coprime (primorial y)).card ≤ π y

/-- A lower bound on the number of prime pairs in a hyperbolic strip. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ x y : ℕ, N ≤ y →
    (y+1)^2 ≤ x+y → x+y < (y+1)^3 →
    ((Icc 1 y).filter fun a => (x % primorial y + a).Coprime (primorial y)).card - π y ≤
    ((Ioc y (x+y).sqrt).filter fun p =>
      p.Prime ∧ (x/p+1)*p ≤ x+y ∧ p ≤ x/p+1 ∧ (x/p+1).Prime).card

/-- Beyond the cube, count strikes only at their least prime. -/
def H3 : Prop :=
  ∃ N : ℕ, ∀ x y : ℕ, N ≤ y →
    (y+1)^3 ≤ x+y →
    ((Icc 1 y).filter fun a => (x % primorial y + a).Coprime (primorial y)).card - π y ≤
    ((Ioc y (x+y).sqrt).filter fun p =>
      p.Prime ∧ (x/p+1)*p ≤ x+y ∧ p ≤ (x/p+1).minFac).card

theorem survivor {n : ℕ} (hn : 1 < n) (y : ℕ) :
    n.Coprime (primorial y) ↔ y < n.minFac := by
  rw [Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro h
    by_contra! le
    have hp := Nat.minFac_prime hn.ne'
    have dv := Nat.dvd_gcd (Nat.minFac_dvd n) (hp.dvd_primorial_iff.mpr le)
    rw [h] at dv
    exact hp.ne_one (Nat.eq_one_of_dvd_one dv)
  · intro h
    by_contra ne
    have hp := Nat.minFac_prime ne
    have dv := Nat.minFac_dvd (n.gcd (primorial y))
    have lo := Nat.minFac_le_of_dvd hp.two_le (dv.trans (Nat.gcd_dvd_left _ _))
    have hi := hp.dvd_primorial_iff.mp (dv.trans (Nat.gcd_dvd_right _ _))
    omega

theorem sift {x y : ℕ} (hx : 1 ≤ x) :
    ((Icc 1 y).filter fun a => (x % primorial y + a).Coprime (primorial y)).card =
    ((Ioc x (x+y)).filter fun n => y < n.minFac).card := by
  have iff (a : ℕ) (ha : 1 ≤ a) :
      (x % primorial y + a).Coprime (primorial y) ↔ y < (x+a).minFac := by
    rw [← survivor (by omega : 1 < x+a), Nat.coprime_iff_gcd_eq_one,
      Nat.coprime_iff_gcd_eq_one, ((Nat.mod_modEq x (primorial y)).add_right a).gcd_eq]
  refine card_bij' (fun a _ => x+a) (fun n _ => n-x) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    obtain ⟨hl,hu⟩ := mem_Icc.mp ha
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(iff a hl).mp h⟩
  · intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      (iff _ (by omega)).mpr (by rwa [Nat.add_sub_of_le hl.le])⟩
  · intro a _; omega
  · intro n hn
    exact Nat.add_sub_of_le (mem_Ioc.mp (mem_filter.mp hn).1).1.le

theorem least {p q : ℕ} (hp : p.Prime) (hq0 : 0 < q) (hq : p ≤ q.minFac) :
    (q*p).minFac = p := by
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_left p q)) ?_
  have lq : p ≤ q := hq.trans (Nat.minFac_le hq0)
  have h := hp.two_le
  have hm : q*p ≠ 1 := by nlinarith
  have hd := Nat.minFac_prime hm
  rcases hd.dvd_mul.mp (Nat.minFac_dvd (q*p)) with d|d
  · exact hq.trans (Nat.minFac_le_of_dvd hd.two_le d)
  · exact (hp.eq_one_or_self_of_dvd _ d).resolve_left hd.ne_one |>.symm.le

/-- A prime above the window length has at most one multiple there. -/
theorem quotient {n x y p : ℕ} (lo : x < n) (hi : n ≤ x+y) (py : y < p)
    (dv : p ∣ n) : x/p+1 = n/p := by
  have hp : 0 < p := by omega
  have eq := Nat.div_mul_cancel dv
  have a : x/p < n/p := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have b : n/p < x/p + 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by
    have h := Nat.lt_div_mul_add (a:=x) hp
    rw [add_mul]; omega)
  omega

theorem strikes (x y : ℕ) (hx : 1 ≤ x) :
    (((Ioc x (x+y)).filter fun n => y < n.minFac).filter fun n => ¬ n.Prime).card =
    ((Ioc y (x+y).sqrt).filter fun p =>
      p.Prime ∧ (x/p+1)*p ≤ x+y ∧ p ≤ (x/p+1).minFac).card := by
  refine card_bij' (fun n _ => n.minFac) (fun p _ => (x/p+1)*p) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hr,np⟩ := mem_filter.mp hn
    obtain ⟨hn,hy⟩ := mem_filter.mp hr
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have dv := Nat.minFac_dvd n
    have mul := Nat.div_mul_cancel dv
    have sq := Nat.minFac_sq_le_self (by omega : 0 < n) np
    rw [pow_two] at sq
    rw [mem_filter,mem_Ioc,quotient lo hi hy dv,mul]
    refine ⟨⟨hy,Nat.le_sqrt.mpr (sq.trans hi)⟩,hp,hi,?_⟩
    have le := Nat.minFac_le_div (by omega : 0 < n) np
    have two := hp.two_le
    have hq := Nat.minFac_prime (by omega : n/n.minFac ≠ 1)
    have dq := (Nat.minFac_dvd (n/n.minFac)).trans (dvd_of_mul_right_eq _ mul)
    exact Nat.minFac_le_of_dvd hq.two_le dq
  · intro p h
    obtain ⟨i,hp,hi,hq⟩ := mem_filter.mp h
    have hy := (mem_Ioc.mp i).1
    have eq := least hp (Nat.succ_pos _) hq
    have lo := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self (x/p))
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,by rwa [eq]⟩,?_⟩
    intro pr
    have he := pr.minFac_eq.symm.trans eq
    have hq' := hq.trans (Nat.minFac_le (Nat.succ_pos _))
    have := hp.two_le
    nlinarith
  · intro n hn
    obtain ⟨i,hy⟩ := mem_filter.mp (mem_filter.mp hn).1
    obtain ⟨lo,hi⟩ := mem_Ioc.mp i
    rw [quotient lo hi hy (Nat.minFac_dvd n),Nat.div_mul_cancel (Nat.minFac_dvd n)]
  · intro p h
    obtain ⟨_,hp,_,hq⟩ := mem_filter.mp h
    exact least hp (Nat.succ_pos _) hq

/-- The survivor count is the prime count plus the exact strike count. -/
theorem buchstab {x y : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) :
    ((Icc 1 y).filter fun a => (x % primorial y + a).Coprime (primorial y)).card =
    ((Ioc x (x+y)).filter Nat.Prime).card +
    ((Ioc y (x+y).sqrt).filter fun p =>
      p.Prime ∧ (x/p+1)*p ≤ x+y ∧ p ≤ (x/p+1).minFac).card := by
  have prime : ((Ioc x (x+y)).filter fun n => y < n.minFac).filter Nat.Prime =
      (Ioc x (x+y)).filter Nat.Prime := by
    ext n
    simp only [mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1, by rw [h.2.minFac_eq]; exact hy.trans_lt h.1.1⟩,h.2⟩⟩
  rw [sift hx, ← strikes x y hx, ← prime,card_filter_add_card_filter_not]

theorem no_strikes {x y : ℕ} (h : x+y < (y+1)^2) :
    ((Ioc y (x+y).sqrt).filter fun p =>
      p.Prime ∧ (x/p+1)*p ≤ x+y ∧ p ≤ (x/p+1).minFac).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  have := Nat.le_sqrt.mp hi
  nlinarith

theorem semiprime_strikes {x y : ℕ} (h : x+y < (y+1)^3) :
    ((Ioc y (x+y).sqrt).filter fun p =>
      p.Prime ∧ (x/p+1)*p ≤ x+y ∧ p ≤ (x/p+1).minFac).card =
    ((Ioc y (x+y).sqrt).filter fun p =>
      p.Prime ∧ (x/p+1)*p ≤ x+y ∧ p ≤ x/p+1 ∧ (x/p+1).Prime).card := by
  congr 1
  ext p
  simp only [mem_filter,mem_Ioc]
  constructor
  · rintro ⟨⟨lo,hi⟩,hp,bd,fac⟩
    have hq := fac.trans (Nat.minFac_le (Nat.succ_pos _))
    refine ⟨⟨lo,hi⟩,hp,bd,hq,?_⟩
    by_contra np
    have sq := Nat.minFac_sq_le_self (Nat.succ_pos _) np
    have large : (y+1)^3 ≤ (x/p+1)*p := by
      rw [pow_succ]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_left (lo.trans_le fac : y+1 ≤ _) 2).trans sq) lo
    omega
  · rintro ⟨i,hp,bd,hq,pr⟩
    exact ⟨i,hp,bd,by rwa [pr.minFac_eq]⟩

theorem excess_iff {x y : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) :
    ((Ioc x (x+y)).filter Nat.Prime).card ≤ π y ↔
    ((Icc 1 y).filter fun a => (x % primorial y + a).Coprime (primorial y)).card - π y ≤
    ((Ioc y (x+y).sqrt).filter fun p =>
      p.Prime ∧ (x/p+1)*p ≤ x+y ∧ p ≤ (x/p+1).minFac).card := by
  rw [buchstab hx hy]
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos855_erdos_855_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨1+A+B+C,?_⟩
  intro x y hy hxy hw
  rw [excess_iff (by omega) hxy]
  by_cases small : x+y < (y+1)^2
  · rw [no_strikes small, Nat.sub_eq_zero_of_le (hA x y (by omega) hxy hw small)]
  by_cases mid : x+y < (y+1)^3
  · rw [semiprime_strikes mid]
    exact hB x y (by omega) (le_of_not_gt small) mid
  exact hC x y (by omega) (le_of_not_gt mid)

/-- The analytic cutoff is automatic throughout the two correction ranges. -/
theorem automatic_short {x y : ℕ} (sq : (y+1)^2 ≤ x+y)
    (lg : Real.log ((x : ℝ)+2) ^ 4 ≤ (x : ℝ)) :
    (y : ℝ) * (Real.log ((x : ℝ)+2))^2 < x := by
  have lt : y^2 < x := by nlinarith
  have ltr : (y : ℝ)^2 < x := by exact_mod_cast lt
  have pos : (0 : ℝ) < x := lt_of_le_of_lt (sq_nonneg _) ltr
  have strict := mul_lt_mul_of_pos_right ltr pos
  have weak := mul_le_mul_of_nonneg_left lg (sq_nonneg (y : ℝ))
  have z : ((y : ℝ) * (Real.log ((x : ℝ)+2))^2)^2 < (x : ℝ)^2 := by
    nlinarith only [strict,weak]
  nlinarith only [z,pos,sq_nonneg ((x:ℝ) - y * (Real.log ((x : ℝ)+2))^2)]

theorem exact_reduction : OMA.R_Erdos855_erdos_855_R2.H2 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,fun ⟨a,b,c⟩ => main a b c⟩
  rintro ⟨N,hN⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    OMA.R_Erdos855_erdos_855_R2.eventually_log_add_two_pow_four_le
  have corr (x y : ℕ) (hy : 1+M+N ≤ y) (sq : (y+1)^2 ≤ x+y) :=
    let xy : y ≤ x := by nlinarith
    (excess_iff (x:=x) (by omega) xy).mp
      (hN x y (by omega) xy (automatic_short sq (hM x (by omega))))
  refine ⟨⟨1+N,?_⟩,⟨1+M+N,?_⟩,⟨1+M+N,?_⟩⟩
  · intro x y hy hxy hw small
    rw [buchstab (by omega : 1 ≤ x) hxy,no_strikes small,add_zero]
    exact hN x y (by omega) hxy hw
  · intro x y hy sq cube
    rw [← semiprime_strikes cube]
    exact corr x y hy sq
  · intro x y hy cube
    exact corr x y hy ((Nat.pow_le_pow_right (by omega : 0 < y+1) (by decide : 2 ≤ 3)).trans cube)

/- The obstruction of Hensley and Richards (Primes in intervals, §1–2):
   https://matwbn.icm.edu.pl/ksiazki/aa/aa25/aa2548.pdf
   The qualitative prime tuples conjecture would already make the third
   estimate force a uniform bound on the sizes of admissible patterns.
   No tuples conjecture is used in main or exact_reduction. -/

theorem admissible_residues (y r : ℕ) (p : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, ∀ a ∈ (Icc 1 y).filter (fun a => (r+a).Coprime (primorial y)), ¬ p ∣ t+a := by
  by_cases py : p ≤ y
  · refine ⟨r,?_⟩
    intro a ha dv
    have hc := (mem_filter.mp ha).2
    have h := Nat.dvd_gcd dv (hp.dvd_primorial_iff.mpr py)
    rw [hc.gcd_eq_one] at h
    exact hp.ne_one (Nat.eq_one_of_dvd_one h)
  · refine ⟨0,?_⟩
    intro a ha dv
    obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp ha).1
    exact py ((Nat.le_of_dvd (by omega) dv).trans (by omega))

theorem capacity_of_tail
    (tuples : ∀ A : Finset ℕ, (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ a ∈ A, ¬ p ∣ t+a) →
      ∀ L : ℕ, ∃ x : ℕ, L ≤ x ∧ ∀ a ∈ A, (x+a).Prime)
    (h : H3) :
    ∃ N : ℕ, ∀ y : ℕ, N ≤ y → ∀ A : Finset ℕ, A ⊆ Icc 1 y →
      (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ a ∈ A, ¬ p ∣ t+a) → A.card ≤ π y := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  intro y hy A sub adm
  obtain ⟨x,hx,pr⟩ := tuples A adm ((y+1)^3 + y+1)
  have bound := (excess_iff (by omega : 1 ≤ x) (by omega : y ≤ x)).mpr
    (hN x y hy (by omega))
  apply le_trans _ bound
  refine card_le_card_of_injOn (fun a => x+a) ?_ ?_
  · intro a ha
    obtain ⟨lo,hi⟩ := mem_Icc.mp (sub ha)
    change x+a ∈ (Ioc x (x+y)).filter Nat.Prime
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,pr a ha⟩
  · intro a _ b _ h
    exact Nat.add_left_cancel h

/-- Conditional equivalence to a finite sieve test at each large length.
Only the forward implication needs prime tuples. -/
theorem tail_iff_capacity
    (tuples : ∀ A : Finset ℕ, (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ a ∈ A, ¬ p ∣ t+a) →
      ∀ L : ℕ, ∃ x : ℕ, L ≤ x ∧ ∀ a ∈ A, (x+a).Prime) :
    H3 ↔ ∃ N : ℕ, ∀ y : ℕ, N ≤ y → ∀ r < primorial y,
      ((Icc 1 y).filter fun a => (r+a).Coprime (primorial y)).card ≤ π y := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := capacity_of_tail tuples h
    exact ⟨N,fun y hy r _ => hN y hy _ (filter_subset _ _) (admissible_residues y r)⟩
  · rintro ⟨N,hN⟩
    refine ⟨N,?_⟩
    intro x y hy _
    rw [Nat.sub_eq_zero_of_le (hN y hy _ (Nat.mod_lt x (primorial_pos y)))]
    exact Nat.zero_le _

end OMA.R_Erdos855_erdos_855_R2_H2_R2
