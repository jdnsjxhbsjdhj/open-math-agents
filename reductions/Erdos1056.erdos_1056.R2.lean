import FormalConjectures.ErdosProblems.«1056»
import Mathlib

/-
# A mixed moment criterion for Erdős problem 1056
Reduction Erdos1056.erdos_1056.R2. Credit: @Ethant35.

Let A(n) be the complete homogeneous symmetric polynomial of degree n
evaluated at 1!, ..., n!, with A(0) = 1. This is one fixed sequence of
integers. The arithmetic input H2 only asks for nondivisibility of a mixed
power sum sampled on an arithmetic progression. H1 is finite difference
orthogonality, proved here in the lemma orthogonality.

For p prime, put L = p−1. Above index L the sequence modulo p is given by
the coefficients of the reciprocal of D = ∏_{1 ≤ i ≤ L} (1−i! X).
If each residue occurs at most k times among the positive factorial indices,
then D divides (1−X^L)^k. Consequently every subsequence f(j) = A(r+jL)
with r ≥ L has vanishing kth forward difference. The mixed moment of
f(j)^d and f(j+i) then vanishes modulo p whenever k(d+1) < p−1.

The converse is included to show that the criterion loses no generality.
A maximal multiplicity a+1 yields some start r with exact difference
degree a, by simplicity of the roots of 1−X^L. Take d = floor(L/a).
Multiplying f^d by a difference of f gives exact degree L. The top
difference at zero equals the sum over the field, so some shift of f
gives a nonzero mixed moment. The forward construction uses only positive
factorial indices and therefore starts the first block at least at two.
-/
namespace OMA.R_Erdos1056_erdos_1056_R2
open Finset Polynomial Erdos1056

lemma zero_higher {p a b : ℕ} {f : ℕ → ZMod p} (h : (fwdDiff 1)^[a] f = 0)
    (hab : a ≤ b) : (fwdDiff 1)^[b] f = 0 := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b _ ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    simp [fwdDiff]

lemma zero_product {p : ℕ} (a b : ℕ) (f g : ℕ → ZMod p)
    (hf : (fwdDiff 1)^[a] f = 0) (hg : (fwdDiff 1)^[b] g = 0) :
    (fwdDiff 1)^[a+b] (f*g) = 0 := by
  induction a generalizing b f g with
  | zero =>
    change f = 0 at hf
    rw [hf,zero_mul]
    exact zero_higher (a:=0) (f:=0) rfl (Nat.zero_le _)
  | succ a iha =>
    induction b generalizing g with
    | zero =>
      change g = 0 at hg
      rw [hg,mul_zero]
      exact zero_higher (a:=0) (f:=0) rfl (Nat.zero_le _)
    | succ b ihb =>
      have hprod : fwdDiff 1 (f*g) =
          fwdDiff 1 f * (fun x => g (x+1)) + f * fwdDiff 1 g := by
        ext x
        simp only [fwdDiff, Pi.mul_apply,Pi.add_apply]
        ring
      have hshift : (fwdDiff 1)^[b+1] (fun x => g (x+1)) = 0 := by
        ext x
        rw [fwdDiff_iter_comp_add, hg]
        rfl
      have hdf : (fwdDiff 1)^[a] (fwdDiff 1 f) = 0 := by rwa [← Function.iterate_succ_apply]
      have hdg : (fwdDiff 1)^[b] (fwdDiff 1 g) = 0 := by rwa [← Function.iterate_succ_apply]
      have h1 := iha (b+1) _ _ hdf hshift
      have h2 := ihb _ hdg
      rw [show a.succ+b.succ = (a+(b+1)).succ by omega,
        Function.iterate_succ_apply, hprod, fwdDiff_iter_add, h1,zero_add]
      rw [show a + (b+1) = a.succ+b by omega]
      exact h2

lemma zero_power {p k : ℕ} (f : ℕ → ZMod p) (hf : (fwdDiff 1)^[k] f = 0)
    (d : ℕ) (hd : 1 ≤ d) : (fwdDiff 1)^[k*d] (f^d) = 0 := by
  induction d, hd using Nat.le_induction with
  | base => simpa using hf
  | succ d _ ih =>
    rw [Nat.mul_succ,pow_succ]
    exact zero_product _ _ _ _ ih hf

lemma sum_eq_top_difference {p : ℕ} (hp : p.Prime) (f : ℕ → ZMod p) :
    ∑ j ∈ range p, f j = (fwdDiff 1)^[p-1] f 0 := by
  let s (i : ℕ) := ∑ j ∈ range i, f j
  have hd : fwdDiff 1 s = f := by ext i; simp [fwdDiff,s,sum_range_succ]
  have hsp : (fwdDiff 1)^[p] s = (fwdDiff 1)^[p-1] f := by
    have he : (fwdDiff 1)^[p-1+1] s = (fwdDiff 1)^[p-1] f := by
      rw [Function.iterate_succ_apply,hd]
    rwa [Nat.sub_add_cancel hp.pos] at he
  have h := shift_eq_sum_fwdDiff_iter (1:ℕ) s p 0
  rw [sum_eq_single p] at h
  · rw [hsp] at h
    simpa [s] using h
  · intro i hi hne
    have hi' := mem_range.mp hi
    by_cases hz : i=0
    · subst i; simp [s]
    rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self hz (by omega)), zero_mul]
  · simp

lemma total_zero {p : ℕ} (hp : p.Prime) (f : ℕ → ZMod p)
    (hf : (fwdDiff 1)^[p-1] f = 0) : (∑ j ∈ range p, f j) = 0 := by
  rw [sum_eq_top_difference hp,hf]
  rfl

lemma linear_coprime {K : Type*} [Field K] {a b : K} (hne : a ≠ b) :
    IsCoprime (1-C a * X) (1-C b * X) := by
  have hinv : C (b-a)⁻¹*(C b-C a) = (1:K[X]) := by
    rw [← map_sub,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm),map_one]
  refine ⟨C (b-a)⁻¹ * C b,-(C (b-a)⁻¹ * C a),?_⟩
  linear_combination hinv

lemma linear_degree {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    (1-C a * X).natDegree = 1 := by
  rw [natDegree_sub_eq_right_of_natDegree_lt,natDegree_C_mul_X _ ha]
  rw [natDegree_one,natDegree_C_mul_X _ ha]
  decide

lemma linear_divides {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    1-C a*X ∣ (1-X^(p-1) : (ZMod p)[X]) := by
  have hd : 1-C a*X ∣ X-C a⁻¹ := by
    refine ⟨-C a⁻¹,?_⟩
    have h : C a*C a⁻¹ = (1:(ZMod p)[X]) := by
      rw [← map_mul,mul_inv_cancel₀ ha,map_one]
    linear_combination -X*h
  apply hd.trans
  rw [dvd_iff_isRoot, IsRoot.def,eval_sub,eval_one,eval_pow,eval_X,
    ZMod.pow_card_sub_one_eq_one (inv_ne_zero ha),sub_self]

lemma denominator_dvd {p : ℕ} [Fact p.Prime] {k : ℕ} (S : Finset ℕ) (a : ℕ → ZMod p)
    (ha : ∀ i ∈ S, a i ≠ 0) (hk : ∀ r : ZMod p, (S.filter fun i => a i = r).card ≤ k) :
    (∏ i ∈ S, (1-C (a i)*X)) ∣ (1-X^(p-1) : (ZMod p)[X])^k := by
  let T := S.image a
  let F (r : ZMod p) := (1-C r*X : (ZMod p)[X])
  have he (r : ZMod p) (hr : r ∈ T) : r ≠ 0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact ha i hi
  have hf : ∀ i ∈ S, a i ∈ T := fun i hi => mem_image_of_mem a hi
  have hd : (∏ r ∈ T, F r) ∣ (1-X^(p-1) : (ZMod p)[X]) := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ hxy
      exact linear_coprime hxy
    · exact fun x hx => linear_divides (he x hx)
  refine dvd_trans ?_ (pow_dvd_pow_of_dvd hd k)
  rw [← prod_pow,← prod_fiberwise_of_maps_to hf]
  refine prod_dvd_prod_of_dvd _ _ fun r _ => ?_
  have hrow : (∏ i ∈ S.filter (fun i => a i = r), (1 - C (a i)*X)) =
      F r ^ (S.filter fun i => a i = r).card := by
    rw [← prod_const]
    refine prod_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  rw [hrow]
  exact pow_dvd_pow _ (hk r)

lemma denominator_degree {p : ℕ} [Fact p.Prime] (S : Finset ℕ) (a : ℕ → ZMod p)
    (ha : ∀ i ∈ S, a i ≠ 0) :
    (∏ i ∈ S, (1-C (a i)*X)).natDegree = S.card := by
  have hnn (i : ℕ) (hi : i ∈ S) : 1-C (a i)*X ≠ 0 :=
    ne_zero_of_natDegree_gt (by rw [linear_degree (ha i hi)]; exact Nat.zero_lt_one)
  rw [natDegree_prod _ _ hnn]
  calc
    _ = ∑ _i ∈ S, 1 := sum_congr rfl fun i hi => linear_degree (ha i hi)
    _ = _ := by simp

lemma geometric_mul {R : Type*} [CommRing R] (a : R) :
    ((1-Polynomial.C a*Polynomial.X : Polynomial R) : PowerSeries R) *
      PowerSeries.mk (fun i => a^i) = 1 := by
  rw [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,
    Polynomial.coe_C,Polynomial.coe_X,sub_mul,one_mul,mul_assoc]
  ext d
  cases d with
  | zero =>
    rw [map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_mk,PowerSeries.coeff_one]
    simp
  | succ d =>
    rw [map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk,PowerSeries.coeff_mk,PowerSeries.coeff_one]
    simp [pow_succ']

lemma product_inverse {R : Type*} [CommRing R] (S : Finset ℕ) (a : ℕ → R) :
    ((∏ i ∈ S, (1-Polynomial.C (a i)*Polynomial.X) : Polynomial R) : PowerSeries R) *
      (∏ i ∈ S, PowerSeries.mk (fun j => a i ^ j)) = 1 := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply,map_prod,← prod_mul_distrib]
  exact prod_eq_one fun i _ => geometric_mul (a i)

lemma factorial_series_mod {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : p ≤ n) :
    (PowerSeries.mk (fun j => (n.factorial : ZMod p)^j)) = 1 := by
  have h0 : (n.factorial : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial hp.pos hn)
  ext i
  rw [PowerSeries.coeff_mk,PowerSeries.coeff_one,h0]
  cases i <;> simp

lemma coefficient_reduction {p : ℕ} (hp : p.Prime) {n : ℕ} (hpn : p-1 ≤ n) :
    ((PowerSeries.coeff n (∏ i ∈ Icc 1 n, PowerSeries.mk fun r => i.factorial^r) : ℕ) : ZMod p) =
      PowerSeries.coeff n
        (∏ i ∈ Icc 1 (p-1), PowerSeries.mk fun r => (i.factorial : ZMod p)^r) := by
  let F := Nat.castRingHom (ZMod p)
  have hmap (i : ℕ) : PowerSeries.map F (PowerSeries.mk fun r => i.factorial^r) =
      PowerSeries.mk fun r => (i.factorial : ZMod p)^r := by
    ext r
    rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk,map_pow]
    rfl
  change F _ = _
  rw [← PowerSeries.coeff_map,map_prod]
  simp_rw [hmap]
  congr 1
  symm
  refine prod_subset (fun i hi => ?_) ?_
  · obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨h1,h2.trans hpn⟩
  · intro i hi hnot
    have h1 := (mem_Icc.mp hi).1
    exact factorial_series_mod hp i (by rw [mem_Icc] at hnot; omega)

lemma sampled_difference {R : Type*} [CommRing R] (S : PowerSeries R) (r L k j : ℕ) :
    (fwdDiff 1)^[k] (fun m => PowerSeries.coeff (r+m*L) S) j =
      PowerSeries.coeff (r+(j+k)*L) ((1-PowerSeries.X^L)^k * S) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',fwdDiff,ih,ih,pow_succ' _ k,
      mul_assoc,sub_mul,one_mul,map_sub]
    rw [show j+1+k = j+k.succ by omega]
    congr 1
    rw [show r+(j+k.succ)*L = (r+(j+k)*L)+L by rw [Nat.succ_eq_add_one]; ring,PowerSeries.coeff_X_pow_mul]

lemma factorial_nonzero {p i : ℕ} (hp : p.Prime) (hi : i < p) :
    (i.factorial : ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro hd
  apply hp.not_dvd_one
  rw [← (hp.coprime_factorial_of_lt hi).gcd_eq_one]
  exact Nat.dvd_gcd (dvd_refl _) hd

/-- In the absence of a fiber of size k+1 the sampled series satisfies
a finite difference equation of order k. -/
lemma sampled_kill {p k : ℕ} (hp : p.Prime) (r : ℕ) (hr : p-1 ≤ r)
    (hk : ∀ r : ZMod p, ((Icc 1 (p-1)).filter fun i => (i.factorial : ZMod p) = r).card ≤ k) :
    let A (n : ℕ) := PowerSeries.coeff n
      (∏ i ∈ Icc 1 n, PowerSeries.mk fun r => i.factorial^r)
    (fwdDiff 1)^[k] (fun j : ℕ => (A (r+j*(p-1)) : ZMod p)) = 0 := by
  intro A
  let : Fact p.Prime := ⟨hp⟩
  let L := p-1
  let S := Icc 1 L
  let a (i : ℕ) := (i.factorial : ZMod p)
  let D : (ZMod p)[X] := ∏ i ∈ S, (1-C (a i)*X)
  let Q : (ZMod p)[X] := 1-X^L
  let F : PowerSeries (ZMod p) := ∏ i ∈ S, PowerSeries.mk fun r => (a i)^r
  have hL : 0 < L := Nat.sub_pos_of_lt hp.one_lt
  have ha (i : ℕ) (hi : i ∈ S) : a i ≠ 0 := by
    obtain ⟨_,h⟩ := mem_Icc.mp hi
    exact factorial_nonzero hp (by unfold L at h; omega)
  have hD : D.natDegree = L :=
    (denominator_degree S a ha).trans (by unfold S; rw [Nat.card_Icc]; omega)
  have hQ : Q.natDegree = L := by
    unfold Q
    rw [natDegree_sub_eq_right_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_one,natDegree_X_pow]
    exact hL
  have hD0 : D ≠ 0 := ne_zero_of_natDegree_gt (hL.trans_eq hD.symm)
  have hQ0 : Q ≠ 0 := ne_zero_of_natDegree_gt (hL.trans_eq hQ.symm)
  have hd : D ∣ Q^k := denominator_dvd S a ha hk
  obtain ⟨G,hG⟩ := hd
  have hG0 : G ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hG
    exact pow_ne_zero k hQ0 hG
  have hdeg : G.natDegree < k*L := by
    have h := congrArg natDegree hG
    rw [natDegree_pow,hQ,natDegree_mul hD0 hG0,hD] at h
    omega
  have hDF : (D : PowerSeries (ZMod p))*F=1 := product_inverse S a
  have hGF : (1-PowerSeries.X^L)^k * F = (G : PowerSeries (ZMod p)) := by
    calc
      _ = ((Q^k : (ZMod p)[X]) : PowerSeries (ZMod p)) * F := by
        rw [Polynomial.coe_pow]
        unfold Q
        rw [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_X]
      _ = _ := by rw [hG, Polynomial.coe_mul, mul_right_comm,hDF,one_mul]
  have hseq : (fun j : ℕ => (A (r+j*(p-1)) : ZMod p)) =
      (fun j : ℕ => PowerSeries.coeff (r+j*L) F) := funext fun j => coefficient_reduction hp (hr.trans (Nat.le_add_right _ _))
  rw [hseq]
  ext j
  rw [sampled_difference,hGF,Polynomial.coeff_coe]
  exact coeff_eq_zero_of_natDegree_lt
    (hdeg.trans_le ((Nat.mul_le_mul_right _ (Nat.le_add_left k j)).trans (Nat.le_add_left _ r)))

lemma top_product {p : ℕ} (a b : ℕ) (f g : ℕ → ZMod p) (x y : ZMod p)
    (hf : (fwdDiff 1)^[a] f = fun _ => x) (hg : (fwdDiff 1)^[b] g = fun _ => y) :
    (fwdDiff 1)^[a+b] (f*g) = fun _ => ((a+b).choose a : ZMod p)*x*y := by
  induction a generalizing b f g with
  | zero =>
    change f = (fun _ => x) at hf
    rw [hf,zero_add]
    change (fwdDiff 1)^[b] (x • g) = _
    rw [fwdDiff_iter_const_smul,hg]
    ext i; simp
  | succ a iha =>
    induction b generalizing g with
    | zero =>
      change g = (fun _ => y) at hg
      rw [hg,add_zero,mul_comm f]
      change (fwdDiff 1)^[a+1] (y • f) = _
      rw [fwdDiff_iter_const_smul,hf]
      ext i; simp [mul_comm]
    | succ b ihb =>
      have hprod : fwdDiff 1 (f*g) =
          fwdDiff 1 f * (fun i => g (i+1)) + f * fwdDiff 1 g := by
        ext i; simp only [fwdDiff,Pi.mul_apply,Pi.add_apply]; ring
      have hshift : (fwdDiff 1)^[b+1] (fun i => g (i+1)) = (fun _ => y) := by
        ext i; rw [fwdDiff_iter_comp_add,hg]
      have hdf : (fwdDiff 1)^[a] (fwdDiff 1 f) = (fun _ => x) := by
        rwa [← Function.iterate_succ_apply]
      have hdg : (fwdDiff 1)^[b] (fwdDiff 1 g) = (fun _ => y) := by
        rwa [← Function.iterate_succ_apply]
      have h1 := iha (b+1) _ _ hdf hshift
      have h2 := ihb _ hdg
      rw [show a.succ+b.succ = (a+(b+1)).succ by omega,
        Function.iterate_succ_apply, hprod, fwdDiff_iter_add, h1]
      rw [show a.succ+b = a+(b+1) by omega] at h2
      rw [h2, Nat.choose_succ_succ]
      ext i; simp only [Pi.add_apply,Nat.cast_add]; ring

lemma choose_ne_zero {p a b : ℕ} (hp : p.Prime) (h : a+b < p) :
    ((a+b).choose a : ZMod p) ≠ 0 := by
  have hm := Nat.choose_mul_factorial_mul_factorial (show a ≤ a+b by omega)
  have hh := congrArg (fun n : ℕ => (n : ZMod p)) hm
  push_cast at hh
  intro hz
  rw [hz,zero_mul,zero_mul] at hh
  exact factorial_nonzero hp h hh.symm

lemma top_power {p a : ℕ} (hp : p.Prime) (f : ℕ → ZMod p) (x : ZMod p)
    (hx : x ≠ 0) (hf : (fwdDiff 1)^[a] f = fun _ => x) (d : ℕ) (hd : a*d < p) :
    ∃ z : ZMod p, z ≠ 0 ∧ (fwdDiff 1)^[a*d] (f^d) = fun _ => z := by
  let : Fact p.Prime := ⟨hp⟩
  induction d with
  | zero => exact ⟨1,one_ne_zero,by simp; rfl⟩
  | succ d ih =>
    rw [Nat.mul_succ] at hd ⊢
    obtain ⟨z,hz,ht⟩ := ih (by omega)
    rw [pow_succ]
    exact ⟨_,mul_ne_zero (mul_ne_zero (choose_ne_zero hp hd) hz) hx,top_product _ _ _ _ z x ht hf⟩

lemma shifted_sums_vanish {p : ℕ} (f g : ℕ → ZMod p)
    (h : ∀ i : ℕ, ∑ j ∈ range p, f j * g (j+i) = 0) (e i : ℕ) :
    ∑ j ∈ range p, f j * (fwdDiff 1)^[e] g (j+i) = 0 := by
  induction e generalizing i with
  | zero => exact h i
  | succ e ih =>
    rw [Function.iterate_succ_apply']
    simp only [fwdDiff, mul_sub, sum_sub_distrib, add_assoc, ih, sub_self]

lemma exact_rank_signal {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (f : ℕ → ZMod p) (x : ZMod p) (hx : x ≠ 0)
    (hf : (fwdDiff 1)^[a] f = fun _ => x) :
    let d := (p-1)/a
    ∃ i : ℕ, (∑ j ∈ range p, (f j)^d * f (j+i)) ≠ 0 := by
  intro d
  let : Fact p.Prime := ⟨hp⟩
  let e := (p-1)%a
  have hde : a*d + e = p-1 := Nat.div_add_mod _ _
  have he : e < a := Nat.mod_lt _ ha
  have ht := hp.pos
  obtain ⟨z,hz,hd⟩ := top_power hp f x hx hf d (by omega)
  let g := (fwdDiff 1)^[a-e] f
  have hg : (fwdDiff 1)^[e] g = fun _ => x := by
    unfold g
    rw [← Function.iterate_add_apply,show e+(a-e)=a by omega,hf]
  have htop := top_product _ _ _ _ z x hd hg
  have hne := mul_ne_zero (mul_ne_zero (choose_ne_zero hp (show a*d+e < p by omega)) hz) hx
  rw [hde] at htop hne
  have hnonzero : (∑ j ∈ range p, (f^d*g) j) ≠ 0 := by
    rw [sum_eq_top_difference hp,htop]; exact hne
  by_contra! h
  exact hnonzero (shifted_sums_vanish (f^d) f h (a-e) 0)

lemma power_multiplicity {K : Type*} [Field K] (x : K) (Q : K[X]) (hq : Q ≠ 0) (k : ℕ) :
    rootMultiplicity x (Q^k) = k * rootMultiplicity x Q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq),ih,Nat.succ_mul]

lemma simple_order {p : ℕ} [Fact p.Prime] (hp : p.Prime) {r : ZMod p} (hr : r ≠ 0)
    {m k : ℕ} (hd : (1-C r*X)^m ∣ (1-X^(p-1) : (ZMod p)[X])^k) : m ≤ k := by
  let Q : (ZMod p)[X] := 1-X^(p-1)
  have ht := hp.one_lt
  have hq0 : Q ≠ 0 := by
    apply ne_zero_of_natDegree_gt (n:=0)
    unfold Q
    rw [natDegree_sub_eq_right_of_natDegree_lt,natDegree_X_pow]
    · omega
    · rw [natDegree_one,natDegree_X_pow]; omega
  have h1 : X-C r⁻¹ ∣ 1-C r*X := by
    rw [dvd_iff_isRoot, IsRoot.def,eval_sub,eval_one,eval_mul,eval_C,eval_X,
      mul_inv_cancel₀ hr,sub_self]
  have hh : m ≤ rootMultiplicity r⁻¹ (Q^k) :=
    (le_rootMultiplicity_iff (pow_ne_zero k hq0)).mpr ((pow_dvd_pow_of_dvd h1 m).trans hd)
  have hsmall : rootMultiplicity r⁻¹ Q ≤ 1 := by
    by_contra! h
    have hroot := ((one_lt_rootMultiplicity_iff_isRoot hq0).mp h).2
    have hn : ((p-1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      intro he
      have := Nat.le_of_dvd (by omega : 0 < p-1) he
      omega
    unfold Q at hroot
    rw [IsRoot.def,derivative_sub,derivative_one,derivative_X_pow, eval_sub,eval_zero,eval_mul,
      eval_C,eval_pow,eval_X,zero_sub,neg_eq_zero] at hroot
    exact (mul_ne_zero hn (pow_ne_zero _ (inv_ne_zero hr))) hroot
  rw [power_multiplicity _ _ hq0] at hh
  exact hh.trans ((Nat.mul_le_mul_left k hsmall).trans (by simp))

lemma multiplicity_bound {p k : ℕ} [Fact p.Prime] (hp : p.Prime)
    (S : Finset ℕ) (a : ℕ → ZMod p) (ha : ∀ i ∈ S, a i ≠ 0)
    (hd : (∏ i ∈ S, (1-C (a i)*X)) ∣ (1-X^(p-1) : (ZMod p)[X])^k) (r : ZMod p) :
    (S.filter fun i => a i = r).card ≤ k := by
  let T := S.filter fun i => a i = r
  by_cases hh : T.Nonempty
  · obtain ⟨i,hi⟩ := hh
    obtain ⟨hiS,hri⟩ := mem_filter.mp hi
    have hr : r ≠ 0 := hri ▸ ha i hiS
    have hsub : T ⊆ S := filter_subset _ _
    apply simple_order hp hr
    refine dvd_trans ?_ hd
    have he : (∏ j ∈ T, (1-C (a j)*X)) = (1-C r*X)^T.card := by
      rw [← prod_const]
      exact prod_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
    change (1-C r*X)^T.card ∣ _
    rw [← he]
    exact ⟨∏ j ∈ S \ T, (1-C (a j)*X),by rw [mul_comm,prod_sdiff hsub]⟩
  · change T.card ≤ k
    rw [not_nonempty_iff_eq_empty.mp hh, card_empty]
    exact Nat.zero_le _

lemma polynomial_of_tail_zero {R : Type*} [CommRing R] (F : PowerSeries R)
    (N : ℕ) (h : ∀ n : ℕ, N ≤ n → PowerSeries.coeff n F = 0) :
    ((PowerSeries.trunc N F : Polynomial R) : PowerSeries R) = F := by
  ext n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hn
  · rfl
  · exact (h n (le_of_not_gt hn)).symm

lemma converse_kill {p k : ℕ} (hp : p.Prime)
    (h : ∀ r : ℕ, p-1 ≤ r →
      let A (n : ℕ) := PowerSeries.coeff n
        (∏ i ∈ Icc 1 n, PowerSeries.mk fun e => i.factorial^e)
      (fwdDiff 1)^[k] (fun j : ℕ => (A (r+j*(p-1)) : ZMod p)) 0 = 0)
    (x : ZMod p) :
    ((Icc 1 (p-1)).filter fun i => (i.factorial : ZMod p) = x).card ≤ k := by
  let : Fact p.Prime := ⟨hp⟩
  let L := p-1
  let S := Icc 1 L
  let a (i : ℕ) := (i.factorial : ZMod p)
  let D : (ZMod p)[X] := ∏ i ∈ S, (1-C (a i)*X)
  let Q : (ZMod p)[X] := 1-X^L
  let F : PowerSeries (ZMod p) := ∏ i ∈ S, PowerSeries.mk fun e => (a i)^e
  let G := (1-PowerSeries.X^L)^k * F
  let N := L+k*L
  have ha (i : ℕ) (hi : i ∈ S) : a i ≠ 0 := by
    have hile : i ≤ p-1 := (mem_Icc.mp hi).2
    exact factorial_nonzero (i:=i) hp (by have := hp.pos; omega)
  have htail (n : ℕ) (hn : N ≤ n) : PowerSeries.coeff n G = 0 := by
    let r := n-k*L
    have hr : L ≤ r := by unfold r; unfold N at hn; omega
    let A (m : ℕ) := PowerSeries.coeff m
      (∏ i ∈ Icc 1 m, PowerSeries.mk fun e => i.factorial^e)
    have hseq : (fun j : ℕ => (A (r+j*L) : ZMod p)) =
        (fun j : ℕ => PowerSeries.coeff (r+j*L) F) := funext fun j =>
      coefficient_reduction hp (hr.trans (Nat.le_add_right _ _))
    have hz : (fwdDiff 1)^[k] (fun j : ℕ => (A (r+j*L) : ZMod p)) 0 = 0 := h r hr
    rw [hseq,sampled_difference,show r+(0+k)*L=n by rw [zero_add]; unfold r; unfold N at hn; omega] at hz
    exact hz
  have hg := polynomial_of_tail_zero G N htail
  have hDF : (D : PowerSeries (ZMod p))*F=1 := product_inverse S a
  refine multiplicity_bound (k:=k) hp S a ha ?_ x
  change D ∣ Q^k
  refine ⟨PowerSeries.trunc N G,Polynomial.coe_injective _ ?_⟩
  rw [Polynomial.coe_pow,Polynomial.coe_mul,hg]
  unfold G Q
  rw [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_X,
    mul_left_comm,hDF,mul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91/reductions/Erdos1056.erdos_1056.R1.H3.R2.lean#L24-L55 (via LTS Wiki)
/-- Adapted to use only positive factorial indices. In particular the first
block starts at least at two. -/
lemma blocks_of_fiber {k p : ℕ} (hp : p.Prime) (r : ZMod p)
    (hr : k < ((Icc 1 (p-1)).filter fun n => (n.factorial : ZMod p) = r).card) :
    ∃ b : Fin (k+1) → ℕ, StrictMono b ∧ 2 ≤ b 0 ∧ AllModProdEqualsOne p b := by
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (show k+1 ≤ _ from hr)
  let q := s.orderEmbOfFin hc
  have info (i : Fin (k+1)) : (1 ≤ q i ∧ q i ≤ p-1) ∧ ((q i).factorial : ZMod p) = r := by
    simpa only [mem_filter,mem_Icc] using hs (s.orderEmbOfFin_mem hc i)
  refine ⟨fun i => q i+1,fun _ _ h => Nat.succ_lt_succ (q.strictMono h),
    Nat.succ_le_succ (info 0).1.1,?_⟩
  intro i
  have hi : i.castSucc < i.castSucc + 1 := by
    rw [Fin.lt_def, Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)]
    exact Nat.lt_succ_self _
  have hq := q.strictMono hi
  have he : (q (i.castSucc+1)).factorial ≡ (q i.castSucc).factorial [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp ((info _).2.trans (info _).2.symm)
  have hlt : q i.castSucc < p := by have := (info i.castSucc).1; omega
  apply Nat.ModEq.cancel_left_of_coprime (hp.coprime_factorial_of_lt hlt)
  rw [mul_one, ← Finset.prod_Ico_id_eq_factorial,
    Finset.prod_Ico_consecutive _ (by omega) (Nat.succ_le_succ hq.le),
    Finset.prod_Ico_id_eq_factorial,Finset.prod_Ico_id_eq_factorial]
  exact he

lemma cumulative {k p : ℕ} {b : Fin (k+1) → ℕ} (hb : StrictMono b)
    (hp : AllModProdEqualsOne p b) (i : Fin (k+1)) :
    (∏ a ∈ Ico (b 0) (b i), a) ≡ 1 [MOD p] := by
  induction i using Fin.induction with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    have he : i.castSucc + 1 = i.succ := by
      apply Fin.ext
      rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last i), Fin.val_succ, Fin.val_castSucc]
    have hh := hp i
    rw [he] at hh
    have h := ih.mul hh
    rw [prod_Ico_consecutive _ (hb.monotone (Fin.zero_le _))
      (hb.monotone Fin.castSucc_lt_succ.le),one_mul] at h
    exact h

lemma shifted_interval {p a l u : ℕ} (ha : p ∣ a) (hlo : a < l)
    (hhi : l ≤ u) (he : (∏ x ∈ Ico l u, x) ≡ 1 [MOD p]) :
    (u-1-a).factorial ≡ (l-1-a).factorial [MOD p] := by
  have hshift : (∏ x ∈ Ico (l-1-a+1) (u-1-a+1), (x : ZMod p)) =
      ∏ x ∈ Ico l u, (x : ZMod p) := by
    refine prod_bij' (fun x _ => x+a) (fun y _ => y-a) ?_ ?_ ?_ ?_ ?_
    · intro x hx; rw [mem_Ico] at *; omega
    · intro y hy; rw [mem_Ico] at *; omega
    · intro x _; omega
    · intro y hy; rw [mem_Ico] at hy; omega
    · intro x _
      rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr ha,add_zero]
  rw [← Nat.cast_prod,← Nat.cast_prod] at hshift
  have hs := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hshift).trans he
  have hh := (Nat.ModEq.refl (n:=p) (l-1-a).factorial).mul hs
  rw [mul_one,← prod_Ico_id_eq_factorial,prod_Ico_consecutive _ (by omega) (by omega),
    prod_Ico_id_eq_factorial,prod_Ico_id_eq_factorial] at hh
  exact hh

/-- All the blocks lie before the next multiple of p. Discarding the first endpoint
ensures the remaining factorial indices are positive. -/
lemma fiber_of_blocks {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (b : Fin (k+1) → ℕ) (hb : StrictMono b) (h : AllModProdEqualsOne p b) :
    ∃ x : ZMod p, k ≤ ((Icc 1 (p-1)).filter fun i => (i.factorial : ZMod p) = x).card := by
  have hlo : b 0 < b (Fin.last k) := hb (by rw [Fin.lt_def]; simp; omega)
  have hfull := cumulative hb h (Fin.last k)
  have avoid (x : ℕ) (h1 : b 0 ≤ x) (h2 : x < b (Fin.last k)) (hd : p ∣ x) : False := by
    have hv := hd.trans (dvd_prod_of_mem (fun n : ℕ => n) (mem_Ico.mpr ⟨h1,h2⟩))
    have hz : (∏ n ∈ Ico (b 0) (b (Fin.last k)), n) % p = 0 := Nat.mod_eq_zero_of_dvd hv
    have he : (∏ n ∈ Ico (b 0) (b (Fin.last k)), n) % p = 1 % p := hfull
    rw [hz,Nat.mod_eq_of_lt hp.one_lt] at he
    omega
  have hpos : 0 < b 0 := by
    by_contra! h0
    exact avoid 0 h0 (by omega) (dvd_zero _)
  let a := p*((b 0-1)/p)
  have ha : p ∣ a := dvd_mul_right _ _
  have ha0 : a < b 0 := by have := Nat.mul_div_le (b 0-1) p; unfold a; omega
  have hnext : b 0 ≤ a+p := by
    have := Nat.lt_mul_div_succ (b 0-1) hp.pos
    rw [Nat.mul_succ] at this
    unfold a; omega
  have hlast : b (Fin.last k) ≤ a+p := by
    by_contra! hgt
    exact avoid (a+p) hnext hgt (dvd_add ha (dvd_refl _))
  let q (i : Fin k) := b i.succ - 1 - a
  have hq (i : Fin k) : b 0 < b i.succ := hb (Fin.succ_pos _)
  have hinj : Function.Injective q := by
    intro i j he
    have h1 := hq i
    have h2 := hq j
    unfold q at he
    have hh : b i.succ = b j.succ := by omega
    exact Fin.succ_injective _ (hb.injective hh)
  refine ⟨((b 0-1-a).factorial : ZMod p),?_⟩
  have hcard : (univ.image q).card = k := by rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
  refine hcard.ge.trans (card_le_card ?_)
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  refine mem_filter.mpr ⟨mem_Icc.mpr ?_,(ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (shifted_interval ha ha0 (hq i).le (cumulative hb h _))⟩
  have h1 := hq i
  have h2 := hb.monotone (Fin.le_last i.succ)
  unfold q
  omega

lemma constant_of_next {p m : ℕ} (f : ℕ → ZMod p) (h : (fwdDiff 1)^[m+1] f = 0) :
    (fwdDiff 1)^[m] f = fun _ => (fwdDiff 1)^[m] f 0 := by
  rw [Function.iterate_succ_apply'] at h
  ext n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := congrFun h n
    change (fwdDiff 1)^[m] f (n+1) - (fwdDiff 1)^[m] f n = 0 at hh
    exact (sub_eq_zero.mp hh).trans ih

lemma exact_rank {p a : ℕ} (hp : p.Prime) (x : ZMod p)
    (hx : a < ((Icc 1 (p-1)).filter fun i => (i.factorial : ZMod p) = x).card)
    (hm : ∀ y : ZMod p, ((Icc 1 (p-1)).filter fun i => (i.factorial : ZMod p) = y).card ≤ a+1) :
    let A (n : ℕ) := PowerSeries.coeff n
      (∏ i ∈ Icc 1 n, PowerSeries.mk fun e => i.factorial^e)
    ∃ r : ℕ, p-1 ≤ r ∧ ∃ z : ZMod p, z ≠ 0 ∧
      (fwdDiff 1)^[a] (fun j : ℕ => (A (r+j*(p-1)) : ZMod p)) = fun _ => z := by
  intro A
  have h : ∃ r : ℕ, p-1 ≤ r ∧
      (fwdDiff 1)^[a] (fun j : ℕ => (A (r+j*(p-1)) : ZMod p)) 0 ≠ 0 := by
    by_contra! hh
    exact hx.not_ge (converse_kill hp hh x)
  obtain ⟨r,hr,hz⟩ := h
  exact ⟨r,hr,_,hz,constant_of_next _ (sampled_kill hp r hr hm)⟩

lemma store_moment {p r d i : ℕ} (A : ℕ → ℕ) :
    (¬p ∣ ∑ j ∈ range p, A (r+j*(p-1))^d * A (r+(j+i)*(p-1))) ↔
      (∑ j ∈ range p, (A (r+j*(p-1)) : ZMod p)^d * (A (r+(j+i)*(p-1)) : ZMod p)) ≠ 0 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rfl

/-- Finite difference orthogonality for a mixed moment, proved below. -/
def H1 : Prop :=
  ∀ (p k d : ℕ), p.Prime → 1 ≤ d → k*(d+1) < p-1 →
    ∀ f g : ℕ → ZMod p, (fwdDiff 1)^[k] f = 0 → (fwdDiff 1)^[k] g = 0 →
      (∑ j ∈ range p, (f j)^d * g j) = 0

/-- A nondivisibility question about a fixed integer sequence of
complete homogeneous symmetric functions, independent of the prime. -/
def H2 : Prop :=
  let A (n : ℕ) := PowerSeries.coeff n
    (∏ i ∈ Icc 1 n, PowerSeries.mk fun e => i.factorial^e)
  ∀ k : ℕ, 2 ≤ k → ∃ p r d i : ℕ, p.Prime ∧ p-1 ≤ r ∧ 1 ≤ d ∧ k*(d+1) < p-1 ∧
    ¬p ∣ ∑ j ∈ range p, A (r+j*(p-1))^d * A (r+(j+i)*(p-1))

lemma orthogonality : H1 := by
  intro p k d hp hd hkd f g hf hg
  have ht := zero_product _ _ _ _ (zero_power f hf d hd) hg
  rw [Nat.mul_succ] at hkd
  have h := total_zero hp (f^d*g) (zero_higher ht hkd.le)
  exact h

lemma positive_blocks (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 2 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ ∃ b : Fin (k+1) → ℕ, StrictMono b ∧ 2 ≤ b 0 ∧
      AllModProdEqualsOne p b := by
  let A (n : ℕ) := PowerSeries.coeff n
    (∏ i ∈ Icc 1 n, PowerSeries.mk fun e => i.factorial^e)
  obtain ⟨p,r,d,i,hp,hr,hd,hkd,hn⟩ := h₂ k hk
  have hbig : ∃ x : ZMod p, k < ((Icc 1 (p-1)).filter fun l =>
      (l.factorial : ZMod p) = x).card := by
    by_contra! hm
    let f (j : ℕ) := (A (r+j*(p-1)) : ZMod p)
    let g (j : ℕ) := f (j+i)
    have hf : (fwdDiff 1)^[k] f = 0 := sampled_kill hp r hr hm
    have hg : (fwdDiff 1)^[k] g = 0 := by
      ext j
      unfold g
      rw [fwdDiff_iter_comp_add,hf]
      rfl
    exact ((store_moment (p:=p) (r:=r) (d:=d) (i:=i) A).mp hn) (h₁ p k d hp hd hkd f g hf hg)
  obtain ⟨x,hx⟩ := hbig
  exact ⟨p,hp,blocks_of_fiber hp x hx⟩

/-- The nondivisibility input does not require any extra distribution
conjecture. A sufficiently large factorial fiber implies such a moment. -/
lemma converse (h : type_of% @Erdos1056.erdos_1056) : H2 := by
  let A (n : ℕ) := PowerSeries.coeff n
    (∏ i ∈ Icc 1 n, PowerSeries.mk fun e => i.factorial^e)
  intro k hk
  obtain ⟨p,hp,b,hb,hprod⟩ := h (2*k+2) (by omega)
  obtain ⟨x,hx⟩ := fiber_of_blocks (by omega) hp b hb hprod
  let : Fact p.Prime := ⟨hp⟩
  let count (y : ZMod p) := ((Icc 1 (p-1)).filter fun i =>
    (i.factorial : ZMod p) = y).card
  obtain ⟨y,_,hy⟩ := exists_max_image univ count (univ_nonempty : (univ : Finset (ZMod p)).Nonempty)
  have hxy : count x ≤ count y := hy x (mem_univ _)
  change 2*k+2 ≤ count x at hx
  have hyc : count y ≤ p-1 := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]; omega
  let a := count y - 1
  have ha : 2*k < a := by unfold a; omega
  have hap : a ≤ p-1 := by unfold a; omega
  have ham (u : ZMod p) : count u ≤ a+1 :=
    (hy u (mem_univ _)).trans (by unfold a; omega)
  obtain ⟨r,hr,z,hz,hf⟩ := exact_rank hp y (show a < count y by unfold a; omega) ham
  let f (j : ℕ) := (A (r+j*(p-1)) : ZMod p)
  let d := (p-1)/a
  have ha0 : 0 < a := by omega
  obtain ⟨i,hi⟩ := exact_rank_signal hp ha0 f z hz hf
  have hd : 1 ≤ d := Nat.div_pos hap ha0
  have hkd : k*(d+1) < p-1 := by
    have h1 := Nat.mul_lt_mul_of_pos_right ha hd
    have h2 : a*d ≤ p-1 := Nat.mul_div_le _ _
    have h3 : k ≤ k*d := Nat.le_mul_of_pos_right _ hd
    linarith
  exact ⟨p,r,d,i,hp,hr,hd,hkd,(store_moment A).mpr hi⟩

theorem main : H1 → H2 → type_of% @Erdos1056.erdos_1056 := by
  intro h₁ h₂ k hk
  obtain ⟨p,hp,b,hb,_,hw⟩ := positive_blocks h₁ h₂ k hk
  exact ⟨p,hp,b,hb,hw⟩

end OMA.R_Erdos1056_erdos_1056_R2
