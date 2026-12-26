import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H2.R1.H2.R1
-- Credit: @natejohn86nh
-- Reuses the unitary divisor-sum balance equation and the two-prime seed-quotient
-- binary-exponent bound (`binary_cap_with_two`) from merged reductions
-- Erdos1052.erdos_1052.R4 and Erdos1052.erdos_1052.R4.H1.R2.H2.R3 (Credit: @OortCloudd).

namespace Erdos1052_H1_Proof


-- The unitary divisor sum is multiplicative on coprime arguments.
theorem usig_mul_of_coprime {x y : ℕ} (hxy : Nat.Coprime x y) :
    (∑ d ∈ (x * y).divisors, if Nat.Coprime d (x * y / d) then d else 0) =
      (∑ d ∈ x.divisors, if Nat.Coprime d (x / d) then d else 0) *
        (∑ d ∈ y.divisors, if Nat.Coprime d (y / d) then d else 0) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image (fun u hu v hv huv =>
    hxy.mul_injOn_divisors hu hv huv), Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have hax := (Nat.mem_divisors.mp ha).1
  have hby := (Nat.mem_divisors.mp hb).1
  have e1 : Nat.Coprime a (y / b) :=
    (hxy.coprime_dvd_left hax).coprime_dvd_right (Nat.div_dvd_of_dvd hby)
  have e2 : Nat.Coprime b (x / a) :=
    (hxy.symm.coprime_dvd_left hby).coprime_dvd_right (Nat.div_dvd_of_dvd hax)
  have key : Nat.Coprime (a * b) (x * y / (a * b)) ↔
      Nat.Coprime a (x / a) ∧ Nat.Coprime b (y / b) := by
    rw [← Nat.div_mul_div_comm hax hby, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, e1⟩, ⟨e2, h.2⟩⟩⟩
  by_cases h1 : Nat.Coprime a (x / a) <;> by_cases h2 : Nat.Coprime b (y / b)
  · rw [if_pos (key.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2]
  · rw [if_neg (fun h => h2 (key.mp h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]

theorem usig_one : (∑ d ∈ (1 : ℕ).divisors, if Nat.Coprime d (1 / d) then d else 0) = 1 := by
  simp

-- On a prime power only the trivial divisors `1` and `p ^ k` are unitary.
theorem usig_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (∑ d ∈ (p ^ k).divisors, if Nat.Coprime d (p ^ k / d) then d else 0) = 1 + p ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∀ i ∈ Finset.range j,
      (if Nat.Coprime (p ^ (i + 1)) (p ^ (j + 1) / p ^ (i + 1)) then p ^ (i + 1) else 0) = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.pow_div (by omega) hp.pos, if_neg]
    rw [Nat.coprime_pow_left_iff (by omega), Nat.coprime_pow_right_iff (by omega), Nat.coprime_self]
    exact hp.one_lt.ne'
  rw [Finset.sum_congr rfl hmid, Nat.div_self (pow_pos hp.pos _)]
  simp

-- Product formula: the unitary divisor sum is the product of `1 + p ^ a` over `p ^ a ∥ n`.
theorem usig_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0) =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  refine (Nat.multiplicative_factorization
    (fun m => ∑ d ∈ m.divisors, if Nat.Coprime d (m / d) then d else 0)
    (fun x y hxy => usig_mul_of_coprime hxy) usig_one hn).trans ?_
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p hp => usig_prime_pow (Nat.prime_of_mem_primeFactors hp) ?_
  exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)

-- A unitary perfect number has unitary divisor sum `2 n`.
theorem usig_of_perfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hset : n.properDivisors.filter (fun d => Nat.Coprime d (n / d)) =
      Erdos1052.properUnitaryDivisors n := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_properDivisors, Erdos1052.properUnitaryDivisors,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, hlt⟩, hc⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, hlt⟩, hd, hc⟩
    · rintro ⟨⟨-, hlt⟩, hd, hc⟩
      exact ⟨⟨hd, hlt⟩, hc⟩
  rw [← Nat.insert_self_properDivisors hpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors,
    ← Finset.sum_filter, hset, hs,
    Nat.div_self hpos, if_pos (Nat.coprime_one_right n)]
  ring

-- The prime powers exactly dividing `n` multiply back to `n`.
theorem prod_ppow_eq {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hn

-- Balance equation: `∏ (1 + p ^ a) = 2 n` over `p ^ a ∥ n` for a unitary perfect `n`.
theorem balance_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← usig_eq_prod h.2.ne']
  exact usig_of_perfect h



private lemma injOn_ppow (n : ℕ) :
    Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
  intro p hp q hq hpq
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hfp : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)
  have h1 : p ∣ q ^ n.factorization q := by
    simp only at hpq
    rw [← hpq]; exact dvd_pow_self p hfp
  exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow h1)

private lemma inverse_product_loss (S : Finset ℕ) (w : ℕ → ℕ) :
    1 - (∑ p ∈ S, 1 / ((w p : ℚ) + 1)) ≤ ∏ p ∈ S, (w p : ℚ) / ((w p : ℚ) + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S np ih =>
    rw [Finset.sum_insert np, Finset.prod_insert np]
    let s := ∑ q ∈ S, 1 / ((w q : ℚ) + 1)
    have nn : 0 ≤ s := Finset.sum_nonneg (fun _ _ => by positivity)
    have z := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (w p : ℚ) / ((w p : ℚ) + 1))
    have r : (w p : ℚ) / ((w p : ℚ) + 1) = 1 - 1 / ((w p : ℚ) + 1) := by field_simp; ring
    apply le_trans _ z
    rw [r]
    change 1 - (1 / ((w p : ℚ) + 1) + s) ≤ _
    nlinarith [mul_nonneg nn (by positivity : 0 ≤ 1 / ((w p : ℚ) + 1))]

private lemma odd_inverse_product_bounds {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    let w := fun p : ℕ => p^n.factorization p
    let V := ∏ p∈n.primeFactors.erase 2,(w p:ℚ)/((w p:ℚ)+1)
    V ≤ (1+1/(2:ℚ)^n.factorization 2)/2 ∧ V≤3/4 := by
  classical
  let w := fun p : ℕ => p^n.factorization p
  let f := fun p : ℕ => (w p:ℚ)/((w p:ℚ)+1)
  let V := ∏ p∈n.primeFactors.erase 2,f p
  have num : (∏ p∈n.primeFactors,(w p:ℚ))=n := by
    exact_mod_cast prod_ppow_eq h.2.ne'
  have den : (∏ p∈n.primeFactors,((w p:ℚ)+1))=2*n := by
    simpa only [add_comm] using (show (∏p∈n.primeFactors,(1+(w p:ℚ)))=2*n by
      exact_mod_cast balance_eq h)
  have bal : (∏ p∈n.primeFactors,f p)=1/2 := by
    rw [show (∏ p∈n.primeFactors,f p)=(∏ p∈n.primeFactors,(w p:ℚ))/(∏ p∈n.primeFactors,((w p:ℚ)+1)) from Finset.prod_div_distrib ..,num,den]
    have nz : (n:ℚ)≠0 := by exact_mod_cast h.2.ne'
    field_simp
  change V ≤ _ ∧ V ≤ _
  by_cases h2 : 2∈n.primeFactors
  · have epos := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors h2)
    have wn : 2 ≤ w 2 := Nat.le_self_pow (by omega) _
    have wr : (2:ℚ) ≤ w 2 := by exact_mod_cast wn
    have wp : (0:ℚ)<w 2 := by linarith
    rw [←Finset.mul_prod_erase _ _ h2] at bal
    change (w 2:ℚ)/((w 2:ℚ)+1)*V = 1/2 at bal
    have veq : V=(1+1/(w 2:ℚ))/2 := by
      field_simp at bal ⊢
      linarith
    rw [veq]
    exact ⟨by simp [w],by have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2) wr; linarith⟩
  · have v : V=1/2 := by simpa [V,Finset.erase_eq_of_notMem h2] using bal
    rw [v]
    constructor
    · linarith [show 0≤1/(2:ℚ)^n.factorization 2 by positivity]
    · norm_num


private theorem odd_card_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := h.2
  have h1 := balance_eq h
  have hev : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  omega

private abbrev seedQuotient (n : ℕ) := n/(2^n.factorization 2*(2^n.factorization 2+1))
private abbrev oddBases (n : ℕ) := n.primeFactors.erase 2
private abbrev component (n p : ℕ) := p^n.factorization p
private abbrev shifted (n p : ℕ) := component n p+1

private lemma quotient_data {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 0<n.factorization 2) :
    let a := n.factorization 2
    let u := seedQuotient n
    n=2^a*(2^a+1)*u ∧ 0<u ∧ ¬2∣u ∧
      (∏p∈oddBases n,shifted n p)=2^(a+1)*u := by
  let a := n.factorization 2
  let u := seedQuotient n
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr ha,h.2.ne'⟩
  have bal : (∏p∈n.primeFactors,shifted n p)=2*n := by
    simpa only [shifted,component,add_comm] using balance_eq h
  rw [←Finset.mul_prod_erase _ _ two] at bal
  change (2^a+1)*(∏p∈oddBases n,shifted n p)=2*n at bal
  have even : 2∣2^a := dvd_pow_self _ (by omega)
  have co : (2^a+1).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have sd : 2^a+1∣n := co.dvd_of_dvd_mul_left (bal ▸ dvd_mul_right _ _)
  have both : 2^a*(2^a+1)∣n := (co.pow_right a).symm.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd ..) sd
  have form : n=2^a*(2^a+1)*u := (Nat.mul_div_cancel' both).symm
  have up : 0<u := by
    by_contra! z
    have zu : u=0 := by omega
    exact h.2.ne' (form.trans (by rw [zu,mul_zero]))
  have odd : ¬2∣u := by
    intro d
    have big : 2^(a+1)∣n := by
      rw [form,pow_succ]; exact Nat.mul_dvd_mul_left _ (d.trans (dvd_mul_left _ _)) |> fun z => by simpa [mul_assoc] using z
    have j := (Nat.prime_two.pow_dvd_iff_le_factorization h.2.ne').mp big
    change a+1 ≤ a at j; omega
  refine ⟨form,up,odd,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2^a))
  calc
    _ = 2*n := bal
    _ = 2*(2^a*(2^a+1)*u) := congrArg (2*·) form
    _ = (2^a+1)*(2^(a+1)*u) := by rw [pow_succ]; ring

private lemma seed_not_seven {p a : ℕ} (pp : p.Prime) (p2 : p≠2) (dv : p∣2^a+1) : p%8≠7 := by
  intro residue
  have : Fact p.Prime := ⟨pp⟩
  obtain ⟨x,eq⟩ := (ZMod.exists_sq_eq_two_iff p2).mpr (Or.inr residue)
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have sq : (x^a)^2=(-1:ZMod p) := by
    rw [eq,mul_pow] at z
    linear_combination z
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one sq (by omega)

private lemma shifted_weight_le {p e : ℕ} (po : Odd p) :
    (p^e+1).factorization 2 ≤ (p+1).factorization 2 := by
  have one : 1 ≤ (p+1).factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : p+1≠0)).mp
    (by obtain ⟨i,hi⟩ := po; omega)
  rcases Nat.even_or_odd' e with ⟨k,eq|eq⟩
  · have od := po.pow (n:=k)
    obtain ⟨j,hj⟩ := od
    have not4 : ¬4∣p^e+1 := by
      rw [eq,pow_mul',pow_two,hj]
      intro d; rcases d with ⟨t,ht⟩
      have h2 : 4*(j*j+j)+2=4*t := by nlinarith only [ht]
      omega
    have bound : (p^e+1).factorization 2<2 := by
      by_contra! high
      exact not4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p^e+1≠0)).mpr high)
    omega
  · have oddFactor (k : ℕ) : ∃t, p^(2*k+1)+1=(p+1)*(2*t+1) := by
      induction k with
      | zero => exact ⟨0,by simp⟩
      | succ k ih =>
        obtain ⟨t,ht⟩ := ih
        obtain ⟨j,hj⟩ := po
        refine ⟨t+p^(2*k+1)*j,?_⟩
        rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
        nlinarith only [ht,congrArg (fun x : ℕ => p^(2*k+1)*(p+1)*x) hj]
    obtain ⟨t,ht⟩ := oddFactor k
    rw [eq,ht,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣2*t+1),add_zero]

private lemma seed_weight_le_two {p a e : ℕ} (pp : p.Prime) (p2 : p≠2) (dv : p∣2^a+1) :
    (p^e+1).factorization 2 ≤ 2 := by
  apply (shifted_weight_le (pp.odd_of_ne_two p2)).trans
  by_contra! high
  have d := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr
    (show 3 ≤ (p+1).factorization 2 by omega)
  have x := seed_not_seven pp p2 dv
  norm_num at d; omega

private lemma shift_series (D : Finset ℕ) {s : ℕ} (hs : 3 ≤ s)
    (shape : ∀x∈D, ∃j : ℕ, x=2*s^(j+1) ∨ x=4*s^(j+1)) :
    (∑x∈D,(1:ℚ)/x) ≤ 3/(4*((s:ℚ)-1)) := by
  classical
  let M := D.sup id+1
  let row (b : ℕ) := (Finset.range M).image (fun j => b*s^(j+1))
  have inside : D⊆row 2 ∪ row 4 := by
    intro x xm
    obtain ⟨j,eq⟩ := shape x xm
    have jlt : j<s^(j+1) := (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega : 2 ≤ s) j)).trans_le
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ j))
    have cut : x ≤ D.sup id := Finset.le_sup (f:=id) xm
    have jmem : j∈Finset.range M := Finset.mem_range.mpr (by dsimp [M]; rcases eq with t|t <;> omega)
    rcases eq with t|t
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,jmem,t.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,jmem,t.symm⟩)
  have sr : 1<(s:ℚ) := by exact_mod_cast (show 1<s by omega)
  have geom (b : ℕ) (bp : 0<b) : (∑x∈row b,(1:ℚ)/x) ≤ 1/((b:ℚ)*(s-1)) := by
    have br : 0<(b:ℚ) := by exact_mod_cast bp
    have calcSum (N : ℕ) : (∑j∈Finset.range N,(1:ℚ)/((b:ℚ)*s^(j+1))) =
        (1-1/(s:ℚ)^N)/((b:ℚ)*(s-1)) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ,ih,pow_succ]
        field_simp [ne_of_gt br,ne_of_gt (lt_trans zero_lt_one sr),ne_of_gt (sub_pos.mpr sr)]
        ring
    dsimp only [row]
    rw [Finset.sum_image (fun i _ j _ eq => by
      have := (Nat.pow_right_injective (by omega : 2 ≤ s)) (Nat.eq_of_mul_eq_mul_left bp eq)
      omega)]
    push_cast
    rw [calcSum]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
  have a := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x : ℕ => (1:ℚ)/x) inside (fun _ _ _ => by positivity)
  have b := Finset.sum_union_inter (s₁:=row 2) (s₂:=row 4) (f:=fun x : ℕ => (1:ℚ)/x)
  have pos := Finset.sum_nonneg (s:=row 2∩row 4) (f:=fun x : ℕ => (1:ℚ)/x) (fun _ _ => by positivity)
  have num : (1:ℚ)/((2:ℚ)*(s-1))+1/(4*(s-1))=3/(4*(s-1)) := by
    field_simp; ring
  have bound := add_le_add (geom 2 (by decide)) (geom 4 (by decide))
  norm_num only [Nat.cast_ofNat] at bound
  linarith

private lemma oddbase_data {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pm : p∈oddBases n) :
    p.Prime ∧ p≠2 ∧ p ≤ component n p ∧ Odd (component n p) := by
  obtain ⟨p2,pf⟩ := Finset.mem_erase.mp pm
  have pp := Nat.prime_of_mem_primeFactors pf
  have pos := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)
  exact ⟨pp,p2,Nat.le_self_pow pos.ne' _,(pp.odd_of_ne_two p2).pow⟩

private lemma oddbase_seed {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 0<n.factorization 2)
    (pm : p∈oddBases n) (outside : p∉(seedQuotient n).primeFactors) : p∣2^n.factorization 2+1 := by
  have pp := (oddbase_data h pm).1
  have p2 := (Finset.mem_erase.mp pm).1
  obtain ⟨eq,up,_,_⟩ := quotient_data h ha
  have d := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp pm).2
  rw [eq] at d
  rcases pp.dvd_mul.mp d with b|q
  · exact (pp.dvd_mul.mp b).resolve_left (fun u => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow u)))
  · exact (outside (Nat.mem_primeFactors.mpr ⟨pp,q,up.ne'⟩)).elim

private lemma small_shift_shape {n s : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0<n.factorization 2) (L : ℕ) (small : ∀q∈(seedQuotient n).primeFactors, q<L → q=s)
    {p : ℕ} (pm : p∈oddBases n) (ns : p≠s) (n3 : p≠3) (cut : shifted n p<L) :
    (∃j : ℕ, shifted n p=2*s^(j+1) ∨ shifted n p=4*s^(j+1)) ∧ p∣2^n.factorization 2+1 := by
  let w := component n p
  let t := w+1
  let d := ordCompl[2] t
  obtain ⟨pp,p2,le,odd⟩ := oddbase_data h pm
  have outside : p∉(seedQuotient n).primeFactors := fun m => ns (small p m (by change w+1<L at cut; change p ≤ w at le; omega))
  have seed := oddbase_seed h ha pm outside
  have order : t.factorization 2 ≤ 2 := seed_weight_le_two pp p2 seed
  have pos : 1 ≤ t.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero w)).mp
    (by obtain ⟨v,hv⟩ := odd; change w=2*v+1 at hv; change 2∣w+1; omega)
  have hform : t=2^t.factorization 2*d := (Nat.ordProj_mul_ordCompl_eq_self t 2).symm
  have tDiv : t∣2^(n.factorization 2+1)*seedQuotient n := by
    rw [←(quotient_data h ha).2.2.2]; exact Finset.dvd_prod_of_mem (shifted n) pm
  have dvs : d∣seedQuotient n := ((Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero w)).symm.pow_right _).dvd_of_dvd_mul_left
    ((hform ▸ dvd_mul_left d _).trans tDiv)
  have dp : 0<d := Nat.ordCompl_pos _ (Nat.succ_ne_zero w)
  have pow : d=s^d.factorization s := by
    apply Nat.eq_pow_of_factorization_eq_single dp.ne'
    ext q
    by_cases same : s=q
    · subst q; simp
    · rw [Finsupp.single_eq_of_ne' same]
      by_contra nonzero
      have f : q∈d.primeFactors := Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr nonzero
      have qr := Nat.prime_of_mem_primeFactors f
      have qd := Nat.dvd_of_mem_primeFactors f
      have mem := Nat.mem_primeFactors.mpr ⟨qr,qd.trans dvs,(quotient_data h ha).2.1.ne'⟩
      have lt := (Nat.le_of_dvd dp qd).trans (Nat.ordCompl_le t 2)
      exact same (small q mem (lt.trans_lt cut)).symm
  have ep : 0<d.factorization s := by
    by_contra! zero
    have eq : d.factorization s=0 := by omega
    rw [eq,pow_zero] at pow
    have tr : t=2 ∨ t=4 := by interval_cases t.factorization 2 <;> simp_all
    have pmin := pp.two_le
    change p ≤ w at le
    dsimp [t] at tr
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  have finish : t=2*s^(j+1) ∨ t=4*s^(j+1) := by
    have z : t=2^t.factorization 2*s^(j+1) := by calc
      _ = _ := hform
      _ = _ := congrArg (2^t.factorization 2*·) (pow.trans (by rw [hj]))
    interval_cases t.factorization 2
    · exact Or.inl (by simpa using z)
    · exact Or.inr (by simpa using z)
  exact ⟨⟨j,finish⟩,seed⟩

private lemma five_eleven_incompatible (a : ℕ) : ¬(5∣2^a+1 ∧ 11∣2^a+1) := by
  rintro ⟨f,g⟩
  by_cases even : Even a
  · obtain ⟨k,hk⟩ := even
    have z := (ZMod.natCast_eq_zero_iff _ 11).mpr g
    rw [hk,pow_add] at z
    push_cast at z
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (y:=(2:ZMod 11)^k) (by linear_combination z) (by decide)
  · have mod : (2:ZMod 5)^a+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ 5).mpr f
    have cut := Nat.mod_add_div a 4
    have red : (2:ZMod 5)^a=(2:ZMod 5)^(a%4) := by
      nth_rw 1 [←cut]; rw [pow_add,pow_mul,show (2:ZMod 5)^4=1 by decide,one_pow,mul_one]
    rw [red] at mod
    have odd := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp even)
    have alt : a%4=1 ∨ a%4=3 := by omega
    rcases alt with h|h
    · rw [h] at mod; exact (by decide : (2:ZMod 5)^1+1≠0) mod
    · rw [h] at mod; exact (by decide : (2:ZMod 5)^3+1≠0) mod

private lemma small_cofactor_contradiction {n s : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 8 ≤ n.factorization 2) (sp : s.Prime) (s2 : s≠2)
    (small : ∀q∈(seedQuotient n).primeFactors, q<128*(n.factorization 2+1) → q=s) : False := by
  classical
  let a := n.factorization 2
  let O := oddBases n
  let f := fun p : ℕ => ((component n p:ℕ):ℚ)/((component n p:ℕ)+1)
  let C := O.filter (fun p => p=3 ∨ p=s)
  let R := O.filter (fun p => ¬(p=3 ∨ p=s))
  let B := R.filter (fun p => 128*(a+1) ≤ shifted n p)
  let G := R.filter (fun p => ¬128*(a+1) ≤ shifted n p)
  let D := G.image (shifted n)
  have ss : 3 ≤ s := by have := sp.two_le; omega
  have aa : 0<(a:ℚ)+1 := by positivity
  have csub : C⊆{3,s} := by intro p m; simpa using (Finset.mem_filter.mp m).2
  let g := fun p : ℕ => (p:ℚ)/((p:ℚ)+1)
  have factors : (∏p∈({3,s}:Finset ℕ),g p) ≤ ∏p∈C,f p := by
    apply (Finset.prod_le_prod_of_subset_of_le_one (f:=g) csub (fun p _ => by dsimp [g]; positivity)
      (fun p _ _ => by dsimp [g]; apply (div_le_one (by positivity)).mpr; linarith)).trans
    apply Finset.prod_le_prod (fun p _ => by dsimp [g]; positivity)
    intro p m
    have lb : (p:ℚ) ≤ component n p := by exact_mod_cast (oddbase_data h (Finset.mem_filter.mp m).1).2.2.1
    apply (div_le_div_iff₀ (by positivity : (0:ℚ)<p+1) (by positivity : (0:ℚ)<(component n p:ℚ)+1)).mpr
    linarith
  have rc : R.card ≤ a+1 := by
    have count := odd_card_bound h
    rw [←Nat.factorization_def n Nat.prime_two] at count
    have sub : R⊆n.primeFactors.filter (fun p => p≠2) := by
      intro p m; have e := Finset.mem_erase.mp (Finset.mem_filter.mp m).1
      exact Finset.mem_filter.mpr ⟨e.2,e.1⟩
    exact (Finset.card_le_card sub).trans count
  have big : (∑p∈B,(1:ℚ)/shifted n p) ≤ 1/128 := calc
    _ ≤ ∑_p∈B,(1:ℚ)/(128*(a+1)) := Finset.sum_le_sum fun p m => one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast (Finset.mem_filter.mp m).2)
    _ = (B.card:ℚ)/(128*(a+1)) := by simp [div_eq_mul_inv]
    _ ≤ ((a:ℚ)+1)/(128*(a+1)) := div_le_div_of_nonneg_right
      (by exact_mod_cast (Finset.card_filter_le ..).trans rc) (by positivity)
    _ = _ := by field_simp
  have onG {p : ℕ} (m : p∈G) := small_shift_shape h (by omega) _ small
    (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
    (fun x => (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2 (Or.inr x))
    (fun x => (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2 (Or.inl x))
    (lt_of_not_ge (Finset.mem_filter.mp m).2)
  have shapes (x : ℕ) (m : x∈D) : ∃j : ℕ, x=2*s^(j+1) ∨ x=4*s^(j+1) := by
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp m; exact (onG pm).1
  have gm {p : ℕ} (m : p∈G) : p∈n.primeFactors :=
    (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1).2
  have inj : Set.InjOn (shifted n) (G:Set ℕ) := fun p pm q qm eq =>
    injOn_ppow n (gm pm) (gm qm) (Nat.add_right_cancel eq)
  have sumD : (∑x∈D,(1:ℚ)/x)=(∑p∈G,(1:ℚ)/shifted n p) := Finset.sum_image inj
  have sumR : (∑p∈B,(1:ℚ)/shifted n p)+(∑p∈G,(1:ℚ)/shifted n p)=∑p∈R,(1:ℚ)/shifted n p :=
    Finset.sum_filter_add_sum_filter_not ..
  have loss := inverse_product_loss R (component n)
  have lower : 1-(∑p∈R,(1:ℚ)/shifted n p) ≤ ∏p∈R,f p := by
    simpa only [shifted,Nat.cast_add,Nat.cast_one] using loss
  have upper := (odd_inverse_product_bounds h).1
  change (∏p∈O,f p) ≤ (1+1/(2:ℚ)^a)/2 at upper
  have cap := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<256)
    (show (256:ℚ) ≤ 2^a from (by norm_num : (256:ℚ)=2^8) ▸ pow_le_pow_right₀ (by norm_num) ha)
  have eqprod : (∏p∈C,f p)*(∏p∈R,f p)=∏p∈O,f p := Finset.prod_filter_mul_prod_filter_not ..
  have rn : 0 ≤ ∏p∈R,f p := Finset.prod_nonneg (fun p _ => by dsimp [f]; positivity)
  by_cases s3 : s=3
  · subst s
    have cm : (3:ℚ)/4 ≤ ∏p∈C,f p := by norm_num [g] at factors ⊢; exact factors
    have missed : 6∉D ∨ 12∉D := by
      by_contra! both
      have seedFrom {t : ℕ} (pr : t.Prime) (m : t+1∈D) : t∣2^a+1 := by
        obtain ⟨p,pm,eq⟩ := Finset.mem_image.mp m
        have val : component n p=t := Nat.add_right_cancel eq
        have pp := Nat.prime_of_mem_primeFactors (gm pm)
        have pow := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors (gm pm))
        have dd : p∣t := val ▸ dvd_pow_self p pow.ne'
        have same := (Nat.prime_dvd_prime_iff_eq pp pr).mp dd
        exact same ▸ (onG pm).2
      exact five_eleven_incompatible a ⟨seedFrom (by decide : Nat.Prime 5) both.1,
        seedFrom (by decide : Nat.Prime 11) both.2⟩
    have gap {x : ℕ} (notin : x∉D) (forme : x=6 ∨ x=12) : (∑x∈D,(1:ℚ)/x) ≤ 7/24 := by
      have sh := shift_series (insert x D) (s:=3) (by decide) (fun z m => by
        rcases Finset.mem_insert.mp m with rfl|mm
        · exact ⟨0,by simpa using forme⟩
        · exact shapes z mm)
      rw [Finset.sum_insert notin] at sh
      rcases forme with rfl|rfl <;> norm_num [one_div] at sh ⊢ <;> linarith
    have gd := missed.elim (fun m => gap m (Or.inl rfl)) (fun m => gap m (Or.inr rfl))
    have rest : (1:ℚ)-1/128-7/24 ≤ ∏p∈R,f p := by linarith
    have endp := mul_le_mul_of_nonneg_right cm rn
    rw [eqprod] at endp
    linarith
  · have sf : 5 ≤ s := by
      by_contra! up; interval_cases s <;> first | decide | contradiction
    have cf : (5:ℚ)/8 ≤ ∏p∈C,f p := by
      apply le_trans _ factors
      rw [Finset.prod_pair (Ne.symm s3)]
      dsimp [g]
      have z : (5:ℚ) ≤ s := by exact_mod_cast sf
      have val : (5:ℚ)/6 ≤ (s:ℚ)/(s+1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      norm_num; linarith
    have z : (5:ℚ) ≤ s := by exact_mod_cast sf
    have den : (16:ℚ) ≤ 4*((s:ℚ)-1) := by linarith
    have gd := (shift_series D ss shapes).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℚ)<16) den)
    have rest : (1:ℚ)-1/128-3/16 ≤ ∏p∈R,f p := by linarith
    have endp := mul_le_mul_of_nonneg_right cf rn
    rw [eqprod] at endp
    linarith

/-- Once the binary exponent is at least eight, the quotient of the odd part
by the binary seed has two distinct prime divisors below 128(a+1). -/
theorem two_small_primes_in_seed_quotient {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 8 ≤ n.factorization 2) :
    2 ≤ ((seedQuotient n).primeFactors.filter (fun p => p<128*(n.factorization 2+1))).card := by
  classical
  let S := (seedQuotient n).primeFactors.filter (fun p => p<128*(n.factorization 2+1))
  change 2 ≤ S.card
  by_contra! few
  have not2 := (quotient_data h (by omega)).2.2.1
  by_cases someS : S.Nonempty
  · obtain ⟨s,sm⟩ := someS
    have sf := (Finset.mem_filter.mp sm).1
    apply small_cofactor_contradiction h ha (Nat.prime_of_mem_primeFactors sf)
      (fun eq => not2 (eq ▸ Nat.dvd_of_mem_primeFactors sf))
    intro p pf range
    exact Finset.card_le_one.mp (by omega : S.card ≤ 1) _ (Finset.mem_filter.mpr ⟨pf,range⟩) _ sm
  · exact small_cofactor_contradiction h ha (s:=3) (by decide) (by decide)
      (fun p pf range => (someS ⟨p,Finset.mem_filter.mpr ⟨pf,range⟩⟩).elim)

private lemma odd_weight_identity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 0<n.factorization 2) :
    (∑p∈oddBases n,(shifted n p).factorization 2)=n.factorization 2+1 := by
  obtain ⟨_,up,no2,eq⟩ := quotient_data h ha
  have weight := congrArg (fun m : ℕ => m.factorization 2) eq
  rw [Nat.factorization_prod (fun p _ => Nat.succ_ne_zero (component n p)),Finsupp.finsetSum_apply,
    Nat.factorization_mul (pow_ne_zero _ (by decide)) up.ne',Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd no2,add_zero] at weight
  exact weight

/-- Seed primes contribute at most two each to the binary exponent. Every
other contribution is bounded by the valuation of p+1 at a prime of the
odd cofactor. All multiplicities in n are allowed. -/
theorem binary_weight_from_seed_quotient {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0<n.factorization 2) :
    n.factorization 2+1 ≤ 2*(2^n.factorization 2+1:ℕ).primeFactors.card+
      ∑p∈(seedQuotient n).primeFactors,(p+1).factorization 2 := by
  let a := n.factorization 2
  let O := oddBases n
  let U := (seedQuotient n).primeFactors
  let I := O.filter (fun p => p∉U)
  let J := O.filter (fun p => ¬p∉U)
  let b := fun p => (shifted n p).factorization 2
  have weight := odd_weight_identity h ha
  have split : (∑p∈I,b p)+(∑p∈J,b p)=∑p∈O,b p := Finset.sum_filter_add_sum_filter_not ..
  have sub : I⊆(2^a+1:ℕ).primeFactors := by
    intro p m; obtain ⟨pm,nm⟩ := Finset.mem_filter.mp m
    exact Nat.mem_primeFactors.mpr ⟨(oddbase_data h pm).1,oddbase_seed h ha pm nm,Nat.succ_ne_zero _⟩
  have left : (∑p∈I,b p) ≤ 2*(2^a+1:ℕ).primeFactors.card := calc
    _ ≤ ∑_p∈I,2 := Finset.sum_le_sum fun p m => by
      obtain ⟨pm,nm⟩ := Finset.mem_filter.mp m
      exact seed_weight_le_two (oddbase_data h pm).1 (oddbase_data h pm).2.1 (oddbase_seed h ha pm nm)
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right 2 (Finset.card_le_card sub)
  have right : (∑p∈J,b p) ≤ ∑p∈U,(p+1).factorization 2 := calc
    _ ≤ ∑p∈J,(p+1).factorization 2 := Finset.sum_le_sum fun p m => by
      have pm := (Finset.mem_filter.mp m).1
      exact shifted_weight_le ((oddbase_data h pm).1.odd_of_ne_two (oddbase_data h pm).2.1)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun p m => not_not.mp (Finset.mem_filter.mp m).2) (fun _ _ _ => Nat.zero_le _)
  change (∑p∈O,b p)=a+1 at weight
  exact (split.trans weight) ▸ Nat.add_le_add left right

private lemma seed_prime_count {a : ℕ} (ha : 0<a) :
    (2^a+1:ℕ).primeFactors.card ≤ 5+(a+1)/4 := by
  let S := (2^a+1:ℕ).primeFactors
  let L := S.filter (fun p => 16 ≤ p)
  let B := S.filter (fun p => ¬16 ≤ p)
  have even : 2∣2^a := dvd_pow_self 2 ha.ne'
  have sub : B⊆({3,5,7,11,13}:Finset ℕ) := by
    intro p m; obtain ⟨f,no⟩ := Finset.mem_filter.mp m
    have pr := Nat.prime_of_mem_primeFactors f
    have dv := Nat.dvd_of_mem_primeFactors f
    change p∣2^a+1 at dv
    have p2 : p≠2 := by rintro rfl; omega
    interval_cases p <;> first | decide | contradiction
  have bc := (Finset.card_le_card sub).trans (by decide : ({3,5,7,11,13}:Finset ℕ).card ≤ 5)
  have dd := Finset.prod_primes_dvd (2^a+1) (s:=L) (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
    (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  have low : 2^(4*L.card) ≤ 2^a+1 := calc
    _ = ∏_p∈L,16 := by rw [pow_mul,Finset.prod_const]; norm_num
    _ ≤ ∏p∈L,p := Finset.prod_le_prod' fun p m => (Finset.mem_filter.mp m).2
    _ ≤ _ := Nat.le_of_dvd (Nat.succ_pos _) dd
  have top : 2^a+1 ≤ 2^(a+1) := by rw [pow_succ]; have := Nat.one_le_pow a 2 (by decide); omega
  have ex := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (low.trans top)
  have count : L.card+B.card=S.card := Finset.card_filter_add_card_filter_not ..
  change S.card ≤ _
  omega

private lemma exp_dominates_cut {a : ℕ} (ha : 160 ≤ a) : 128*(a+1) ≤ 2^(a/8) := by
  have aux (k : ℕ) (hk : 20 ≤ k) : 128*(8*k+8) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  exact (show 128*(a+1) ≤ 128*(8*(a/8)+8) by omega).trans (aux _ (by omega))

private lemma binary_cap_with_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (few : (seedQuotient n).primeFactors.card ≤ 2) : n.factorization 2 ≤ 75 := by
  let a := n.factorization 2
  let U := (seedQuotient n).primeFactors
  by_cases ha : 8 ≤ a
  · have count := two_small_primes_in_seed_quotient h ha
    have all : U.filter (fun p => p<128*(a+1))=U := Finset.eq_of_subset_of_card_le (Finset.filter_subset ..) (few.trans count)
    have small (p : ℕ) (m : p∈U) : p+1 ≤ 128*(a+1) := (Finset.mem_filter.mp (show p∈U.filter (fun q => q<128*(a+1)) by rw [all]; exact m)).2
    have seed := seed_prime_count (a:=a) (by omega)
    have budget := binary_weight_from_seed_quotient h (show 0<a by omega)
    change a+1 ≤ 2*(2^a+1:ℕ).primeFactors.card+∑p∈U,(p+1).factorization 2 at budget
    have sum (k : ℕ) (bk : ∀p∈U, (p+1).factorization 2 ≤ k) : (∑p∈U,(p+1).factorization 2) ≤ 2*k := by
      apply (Finset.sum_le_sum bk).trans
      simpa using Nat.mul_le_mul_right k few
    have pow (p : ℕ) : 2^((p+1).factorization 2) ≤ p+1 := Nat.le_of_dvd (Nat.succ_pos p) (Nat.ordProj_dvd ..)
    have below : a<160 := by
      by_contra! big
      have cap := sum (a/8) (fun p pm => (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
        ((pow p).trans ((small p pm).trans (exp_dominates_cut big))))
      omega
    have cap := sum 14 (fun p pm => by
      have lt : 2^((p+1).factorization 2)<2^15 := (pow p).trans_lt ((small p pm).trans_lt (by norm_num; omega))
      have v := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
      omega)
    change a ≤ 75
    omega
  · change a ≤ 75; omega


end Erdos1052_H1_Proof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  refine ⟨75, fun n h _ _ _ hfew => ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValNat 2 n = n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
  rw [hval]
  rw [hval] at hfew
  exact Erdos1052_H1_Proof.binary_cap_with_two h hfew
