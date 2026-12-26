import OMAStatements.S_mse_49627
import Mathlib

/-!
# Weak Fortune via two averaged proper-divisor sums

Each interval starts at p#+2 and ends at p#+p². Split the proper
divisors at the square root, with von Mangoldt weights. The two
hypotheses ask separately for a saving over half the logarithmic mass,
on average over prime indices in a dyadic block. Neither counts primes
in the windows. To recover genuine primes, we bound the contribution
of all higher prime powers unconditionally, using separation at each
exponent and the small log weight at large exponents.
-/
-- Credit: @erubboli
namespace OMA.R_mse_49627_R2
open Finset Filter ArithmeticFunction OMA.S_mse_49627

/-- Small proper divisors, on all sufficiently late dyadic blocks. -/
def H1 : Prop := ∀ᶠ y : ℕ in atTop,
  (∑ p ∈ (Ioc y (2*y)).filter Nat.Prime,
    ((p:ℝ)^2/8 + ∑ n ∈ Icc (primorial p + 2) (primorial p + p^2),
      (2 * (∑ d ∈ n.divisors.erase n with d^2 ≤ n, Λ d) - Real.log n))) ≤ 0

/-- Large proper divisors, on arbitrarily late dyadic blocks. -/
def H2 : Prop := ∃ᶠ y : ℕ in atTop,
  (∑ p ∈ (Ioc y (2*y)).filter Nat.Prime,
    ((p:ℝ)^2/8 + ∑ n ∈ Icc (primorial p + 2) (primorial p + p^2),
      (2 * (∑ d ∈ n.divisors.erase n with ¬ d^2 ≤ n, Λ d) - Real.log n))) ≤ 0

lemma bertrand_product (m k : ℕ) (hm : 0 < m) : m^k ≤ primorial (m*2^k) := by
  induction k with
  | zero => simpa using Nat.succ_le_of_lt (primorial_pos m)
  | succ k ih =>
    let t := m*2^k
    have mt : m ≤ t := Nat.le_mul_of_pos_right m (by positivity)
    obtain ⟨q,hq,gt,le⟩ := Nat.exists_prime_lt_and_le_two_mul t (by omega)
    have rel : q.Coprime (primorial t) := hq.coprime_iff_not_dvd.mpr
      (fun d => gt.not_ge (hq.dvd_primorial_iff.mp d))
    have div := rel.mul_dvd_of_dvd_of_dvd (hq.dvd_primorial_iff.mpr le)
      (primorial_dvd_primorial (show t ≤ 2*t by omega))
    rw [pow_succ,show m*2^(k+1) = 2*t by unfold t; ring,mul_comm (m^k)]
    exact (Nat.mul_le_mul (mt.trans gt.le) ih).trans (Nat.le_of_dvd (primorial_pos _) div)

lemma long (p : ℕ) (hp : 2097152 ≤ p) : p^4 ≤ primorial p := by
  let m := p / 64
  have hm : 128^2 ≤ m := by unfold m; omega
  have p2 : p^2 ≤ m^3 := calc
    _ ≤ (128*m)^2 := Nat.pow_le_pow_left (by unfold m; omega) _
    _ = m^2*128^2 := by ring
    _ ≤ m^2*m := Nat.mul_le_mul_left _ hm
    _ = _ := by ring
  calc
    _ = (p^2)^2 := by ring
    _ ≤ (m^3)^2 := Nat.pow_le_pow_left p2 _
    _ = m^6 := by ring
    _ ≤ primorial (m*2^6) := bertrand_product m 6 (by omega)
    _ ≤ primorial p := primorial_mono (by unfold m; omega)

lemma short (p n : ℕ) (hp : 0 < p) (hi : n ≤ primorial p + p^2) : n ≤ 2^(3*p) := by
  have h : p^2 ≤ 4^p := by
    have g := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := p)).le 2
    rw [← pow_mul,mul_comm p, pow_mul] at g
    exact g
  calc
    n ≤ 4^p+4^p := hi.trans (Nat.add_le_add (primorial_le_four_pow p) h)
    _ = 2^(p*2+1) := by rw [pow_succ,mul_comm p 2,pow_mul]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma separated (p k a b : ℕ) (hp : 2097152 ≤ p) (hk : 2 ≤ k) (lt : a < b)
    (ha : primorial p + 2 ≤ a^k) (hb : b^k ≤ primorial p + p^2) : False := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have ap : 0 < a := by by_contra! h; rw [show a = 0 by omega,zero_pow (by omega)] at ha; omega
  have lower := long p hp
  have gap : p^2 ≤ a^j := by
    by_contra! h
    have sq := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    rw [← pow_mul,← pow_mul] at sq
    have := Nat.pow_le_pow_right ap (show j+1 ≤ j*2 by omega)
    norm_num at sq
    omega
  have g : a^(j+1)+a^j ≤ b^(j+1) := calc
    _ = a^j*(a+1) := by ring
    _ ≤ b^j*b := Nat.mul_le_mul (Nat.pow_le_pow_left lt.le _) lt
    _ = _ := (pow_succ _ _).symm
  omega

lemma weight (p n q k : ℕ) (hp : 0 < p) (hn : n ≤ primorial p + p^2)
    (hq : q.Prime) (hk : 2 ≤ k) (eq : q^k = n) :
    k ≤ 3*p ∧ (k:ℝ)*Λ n ≤ 3*p := by
  have up := short p n hp hn
  subst n
  have exp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hq.two_le k).trans up)
  refine ⟨exp,?_⟩
  rw [vonMangoldt_apply_pow (by omega),vonMangoldt_apply_prime hq,← Real.log_pow]
  have qp := hq.pos
  have h := Real.log_le_log (by positivity : 0 < (q:ℝ)^k)
    (by exact_mod_cast up : (q:ℝ)^k ≤ 2^(3*p))
  rw [Real.log_pow 2,Nat.cast_mul,Nat.cast_ofNat] at h
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- Proper powers cannot by themselves supply a fixed fraction of the
window length. Use one representative per exponent, then split at 128. -/
lemma no_prime_mass (p : ℕ) (hp : 2097152 ≤ p)
    (none : ∀ n ∈ Icc (primorial p + 2) (primorial p + p^2), ¬ n.Prime) :
    (∑ n ∈ Icc (primorial p + 2) (primorial p + p^2), Λ n) < (p:ℝ)^2 / 8 := by
  classical
  let W := Icc (primorial p + 2) (primorial p + p^2)
  let F := W.filter IsPrimePow
  have split (n : ℕ) (h : n ∈ F) : ∃ q k : ℕ, q.Prime ∧ 2 ≤ k ∧ q^k=n := by
    obtain ⟨hn,pow⟩ := mem_filter.mp h
    obtain ⟨q,k,pr,pos,eq⟩ := (isPrimePow_nat_iff n).mp pow
    have ne : k ≠ 1 := by intro e; rw [e,pow_one] at eq; exact none n hn (eq ▸ pr)
    exact ⟨q,k,pr,by omega,eq⟩
  choose! q k hq hk eq using split
  have bounds (n) (h : n ∈ F) := weight p n (q n) (k n) (by omega)
    (mem_Icc.mp (mem_filter.mp h).1).2 (hq n h) (hk n h) (eq n h)
  have inj : Set.InjOn k ↑F := by
    intro x hx y hy same
    have ax := mem_Icc.mp (mem_filter.mp hx).1
    have ay := mem_Icc.mp (mem_filter.mp hy).1
    have px := eq x hx
    have py := eq y hy
    rw [← same] at py
    rw [← px] at ax
    rw [← py] at ay
    rcases lt_trichotomy (q x) (q y) with lt|e|lt
    · exact (separated p _ _ _ hp (hk x hx) lt ax.1 ay.2).elim
    · rw [e,py] at px; exact px.symm
    · exact (separated p _ _ _ hp (hk x hx) lt ay.1 ax.2).elim
  have card (G : Finset ℕ) (sub : G ⊆ F) (b : ℕ) (limit : ∀ n ∈ G, k n ≤ b) : G.card ≤ b := by
    have h : G.card ≤ (Icc 1 b).card := card_le_card_of_injOn k (by
      intro n hn
      exact mem_Icc.mpr ⟨(by have := hk n (sub hn); omega),limit n hn⟩) (inj.mono sub)
    simpa [Nat.card_Icc] using h
  have estimate (G : Finset ℕ) (sub : G ⊆ F) (b : ℕ) (cap : G.card ≤ b)
      (c : ℝ) (cp : 0 < c) (low : ∀ n ∈ G, c ≤ k n) :
      (∑ n ∈ G, Λ n) ≤ (b:ℝ)*(3*p/c) := by
    calc
      _ ≤ ∑ _n ∈ G, (3*(p:ℝ)/c) := by
        refine sum_le_sum fun n hn => (le_div_iff₀ cp).mpr ?_
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right (low n hn) vonMangoldt_nonneg).trans (bounds n (sub hn)).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity)
  have sma := filter_subset (fun n => k n ≤ 128) F
  have big := filter_subset (fun n => ¬ k n ≤ 128) F
  have first := estimate _ sma 128 (card _ sma 128 (fun _ hn => (mem_filter.mp hn).2))
    1 one_pos (fun n hn => by exact_mod_cast (show 1 ≤ k n by have := hk n (sma hn); omega))
  have last := estimate _ big (3*p) (card _ big (3*p) (fun n hn => (bounds n (big hn)).1))
    128 (by norm_num) (fun n hn => by exact_mod_cast (not_le.mp (mem_filter.mp hn).2).le)
  have pos : 2097152 ≤ (p:ℝ) := by exact_mod_cast hp
  have only : (∑ n ∈ W, Λ n) = ∑ n ∈ F, Λ n := by
    symm
    apply sum_subset (filter_subset ..)
    intro n hn no
    exact vonMangoldt_eq_zero_iff.mpr (fun e => no (mem_filter.mpr ⟨hn,e⟩))
  rw [only,← sum_filter_add_sum_filter_not F (fun n => k n ≤ 128)]
  push_cast at first last
  nlinarith only [first,last,pos]

lemma contrast (n : ℕ) (hn : 0 < n) :
    (2 * (∑ d ∈ n.divisors.erase n with d^2 ≤ n, Λ d) - Real.log n) +
    (2 * (∑ d ∈ n.divisors.erase n with ¬ d^2 ≤ n, Λ d) - Real.log n) = -2 * Λ n := by
  have h := sum_erase_add (s := n.divisors) (fun d => Λ d) (Nat.mem_divisors.mpr ⟨dvd_rfl,hn.ne'⟩)
  rw [vonMangoldt_sum] at h
  have halves := sum_filter_add_sum_filter_not (n.divisors.erase n) (fun d => d^2 ≤ n) (fun d => Λ d)
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9d86d24b1eeaa82fe42b749b3c606886efa048ee/reductions/mse-49627.R1.lean#L20-L46 (via LTS Wiki)
-- Credit: @bigdegenenergy
lemma bounded_gap_prime (p : ℕ) (hp : p.Prime) (hbound : N (primorial p + 2) - primorial p ≤ p^2) :
    (N (primorial p + 2) - primorial p).Prime := by
  let q := N (primorial p + 2)
  let d := q - primorial p
  change d ≤ p ^ 2 at hbound
  change d.Prime
  have hq : primorial p + 2 ≤ q ∧ q.Prime :=
    Nat.find_spec (Nat.exists_infinite_primes (primorial p + 2))
  have hpd : p ≤ primorial p := Nat.le_of_dvd (primorial_pos p) hp.dvd_primorial
  have hd : 2 ≤ d := by
    dsimp [d]
    omega
  by_contra hn
  have hfac : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hlarge : p < d.minFac := by
    by_contra! hsmall
    have hdiv : d.minFac ∣ primorial p := hfac.dvd_primorial_iff.mpr hsmall
    have hadd : d + primorial p = q := Nat.sub_add_cancel (by omega)
    have hdivq : d.minFac ∣ q := hadd ▸ dvd_add (Nat.minFac_dvd d) hdiv
    rcases (Nat.dvd_prime hq.2).mp hdivq with h | h
    · exact hfac.ne_one h
    · omega
  have hsq : p ^ 2 < d.minFac ^ 2 := by
    rw [pow_two, pow_two]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left p hlarge.le)
      (Nat.mul_lt_mul_of_pos_right hlarge hfac.pos)
  exact (not_lt_of_ge (le_trans (Nat.minFac_sq_le_self (by omega) hn) hbound)) hsq

theorem main : H1 → H2 → type_of% @OMA.S_mse_49627.main := by
  intro small large
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_contra! no
  obtain ⟨y,high,low,hy⟩ := (large.and_eventually (small.and (eventually_ge_atTop (M+2097152)))).exists
  let S := (Ioc y (2*y)).filter Nat.Prime
  have nonempty : S.Nonempty := by
    obtain ⟨p,pr,gt,le⟩ := Nat.exists_prime_lt_and_le_two_mul y (by omega)
    exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,le⟩,pr⟩⟩
  let W := fun p => Icc (primorial p + 2) (primorial p + p^2)
  let left := fun p : ℕ => (p:ℝ)^2/8 + ∑ n ∈ W p,
      (2 * (∑ d ∈ n.divisors.erase n with d^2 ≤ n, Λ d) - Real.log n)
  let right := fun p : ℕ => (p:ℝ)^2/8 + ∑ n ∈ W p,
      (2 * (∑ d ∈ n.divisors.erase n with ¬ d^2 ≤ n, Λ d) - Real.log n)
  have both (p : ℕ) (hp : p ∈ S) : 0 < left p + right p := by
    obtain ⟨range,prime⟩ := mem_filter.mp hp
    have gt := (mem_Ioc.mp range).1
    have none (n) (hn : n ∈ W p) : ¬ n.Prime := by
      intro pn
      obtain ⟨h1,h2⟩ := mem_Icc.mp hn
      have upper : N (primorial p + 2) ≤ n := Nat.find_min' (Nat.exists_infinite_primes _) ⟨h1,pn⟩
      have hit := bounded_gap_prime p prime (by omega)
      exact (no p ⟨prime,hit⟩).not_gt (by omega)
    have bound := no_prime_mass p (by omega) none
    unfold left right
    rw [add_add_add_comm,← sum_add_distrib]
    have e (n) (hn : n ∈ W p) := contrast n (by have := (mem_Icc.mp hn).1; omega)
    rw [sum_congr rfl e,← mul_sum]
    unfold W
    linarith
  have h := sum_lt_sum_of_nonempty nonempty both
  rw [sum_const_zero,sum_add_distrib] at h
  exact (not_le_of_gt h) (add_nonpos low high)

end OMA.R_mse_49627_R2
