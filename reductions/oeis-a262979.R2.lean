import OMAStatements.S_oeis_a262979
import Mathlib

-- Credit: @Ethant35
/-!
# Two estimates for Sun's quartic, totient and pentagonal problem

On the shell q² ≤ n < 4q², q = 2^k, use the frequency group of
order 80q². The x, y and z sums are separate. The box is large
enough for a positive density on average, but small enough to
prevent modular wraparound. We use both signs of z.

The reference term is not the zero frequency alone. For example,
n = 4 mod 5 forces the totient term to be nonzero mod 5. Instead we
retain all frequencies of order dividing 5q. Their sum is exactly
the mass obtained by counting only a mod 5 condition on each x,y,j:
writing z = j + 10u - 5q, 0 ≤ j < 10, the q possible u give each
residue modulo q exactly once. This is proved below.

The first estimate concerns orders dividing 5q times 2^(k/2) but
not 5q, with integer division of k. The second is a one-sided
bound on the remaining frequencies. Both are relative to the local
mass. The permitted relative loss tends to one, allowing a logarithmic
loss in the resulting pointwise lower bound. These estimates are
open hypotheses, not estimates inferred from the computations.
-/

namespace OMA.R_oeis_a262979_R2
open OMA.S_oeis_a262979
open scoped Classical

/-- Absolute discrepancy for the intermediate orders. -/
def H1 : Prop :=
  ∀ k n : ℕ, let q := 2^k
  q^2 ≤ n → n < 4*q^2 →
    let m := 80*q^2
    letI : NeZero m := ⟨by dsimp [m,q]; positivity⟩
    let e := fun (a : ZMod m) (t : ℤ) => ZMod.stdAddChar (a * (t : ZMod m))
    let z := fun v : Fin 10 × Fin q => (v.1.val : ℤ) + 10*v.2.val - 5*q
    let F := fun a : ZMod m =>
      (∑ x : Fin ((2*q-1).sqrt+1), e a ((x.val : ℤ)^4)) *
      (∑ y : Fin (3*q), e a (((y.val+1)^2).totient : ℤ)) *
      (∑ v : Fin 10 × Fin q, e a (z v * (3*z v-1)/2)) * e a (-(n : ℤ))
    let U := Finset.univ.filter fun a : ZMod m => ((5*q : ℕ) : ZMod m)*a = 0
    let V := Finset.univ.filter fun a : ZMod m => ((5*q*2^(k/2) : ℕ) : ZMod m)*a = 0
    ((k : ℝ)+3) * ‖∑ a ∈ V \ U, F a‖ ≤ 2 * (∑ a ∈ U, F a).re

/-- Only negative contributions matter for the high orders. -/
def H2 : Prop :=
  ∀ k n : ℕ, let q := 2^k
  q^2 ≤ n → n < 4*q^2 →
    let m := 80*q^2
    letI : NeZero m := ⟨by dsimp [m,q]; positivity⟩
    let e := fun (a : ZMod m) (t : ℤ) => ZMod.stdAddChar (a * (t : ZMod m))
    let z := fun v : Fin 10 × Fin q => (v.1.val : ℤ) + 10*v.2.val - 5*q
    let F := fun a : ZMod m =>
      (∑ x : Fin ((2*q-1).sqrt+1), e a ((x.val : ℤ)^4)) *
      (∑ y : Fin (3*q), e a (((y.val+1)^2).totient : ℤ)) *
      (∑ v : Fin 10 × Fin q, e a (z v * (3*z v-1)/2)) * e a (-(n : ℤ))
    let U := Finset.univ.filter fun a : ZMod m => ((5*q : ℕ) : ZMod m)*a = 0
    let V := Finset.univ.filter fun a : ZMod m => ((5*q*2^(k/2) : ℕ) : ZMod m)*a = 0
    (-(k : ℝ)) * (∑ a ∈ U, F a).re ≤ ((k : ℝ)+3) * (∑ a ∈ Vᶜ, F a).re

lemma pent_double (z : ℤ) :
    2 * (z * (3*z-1) / 2) = z * (3*z-1) := by
  obtain ⟨b,h⟩ : 2 ∣ z * (3*z-1) := by
    by_cases hz : z % 2 = 0
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hz) _
    · exact dvd_mul_of_dvd_right (by omega) _
  omega

/-- Varying the last coordinate inside one of the ten columns is a
permutation modulo every power of two. Subtract the two pentagonal
values; after removing the difference of the inputs the factor is odd. -/
lemma dyadic_permutation (k : ℕ) (b : ℤ) :
    let q := 2^k
    let p := fun i : Fin q => let z := b + 10*(i.val : ℤ)
      z * (3*z-1) / 2
    ∀ t : ℤ, ∃! i : Fin q, (q : ℤ) ∣ p i - t := by
  intro q p
  have hq : (0 : ℤ) < q := by dsimp [q]; positivity
  let f := fun i : Fin q => ((p i : ℤ) : ZMod q)
  have : NeZero q := ⟨by omega⟩
  have inj : Function.Injective f := by
    intro i j he
    have diff : (q : ℤ) ∣ p j - p i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    let u := b + 10*(i.val : ℤ)
    let v := b + 10*(j.val : ℤ)
    have fw : p j - p i = ((j.val : ℤ)-i.val) * (5*(3*(v+u)-1)) := by
      have hu : 2*p i = u*(3*u-1) := pent_double u
      have hv : 2*p j = v*(3*v-1) := pent_double v
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
      rw [mul_sub,hv,hu]
      dsimp [v,u]
      ring
    rw [fw] at diff
    have cp : IsCoprime (q : ℤ) (5*(3*(v+u)-1)) := by
      dsimp only [q]
      rw [Nat.cast_pow,Nat.cast_ofNat]
      apply IsCoprime.pow_left
      refine ⟨-((5*(3*(v+u)-1)-1)/2),1,?_⟩
      dsimp [u,v]
      omega
    have div := cp.dvd_of_dvd_mul_right diff
    have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (by omega)
    exact Fin.ext (by omega)
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [ZMod.card]⟩
  intro t
  obtain ⟨i,hi⟩ := bij.2 (t : ZMod q)
  refine ⟨i,(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi.symm,?_⟩
  intro j hj
  exact inj ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hj |>.symm.trans hi.symm)


/-- The residue mod 5 of the pentagonal value only depends on the
column index. This works with signed inputs as well. -/
lemma pent_five (z j : ℤ) (h : 5 ∣ z-j) :
    5 ∣ z*(3*z-1)/2 - j*(3*j-1)/2 := by
  have hd := dvd_mul_of_dvd_left h (3*(z+j)-1)
  rw [show (z-j)*(3*(z+j)-1) = z*(3*z-1)-j*(3*j-1) by ring] at hd
  have hz := pent_double z
  have hj := pent_double j
  omega

/-- Count the exact number of lifts of the mod 5 congruence in a
fixed column. The entire dyadic part disappears. -/
lemma column_mass (k : ℕ) (j t : ℤ) :
    let q := 2^k
    let z := fun i : Fin q => j + 10*(i.val : ℤ) - 5*q
    (∑ i : Fin q, if 5*(q : ℤ) ∣ z i*(3*z i-1)/2 - t then (1 : ℝ) else 0)
     = if 5 ∣ j*(3*j-1)/2 - t then 1 else 0 := by
  intro q z
  let p := fun i : Fin q => z i * (3*z i-1)/2
  have cp : IsCoprime (5 : ℤ) (q : ℤ) := by
    dsimp [q]
    exact IsCoprime.pow_right (show IsCoprime (5 : ℤ) 2 from ⟨1,-2,by norm_num⟩)
  have hu : ∃! i : Fin q, (q : ℤ) ∣ p i - t := by
    have h := dyadic_permutation k (j-5*q) t
    have hz (i : Fin q) : j - 5*(q : ℤ) + 10*(i.val : ℤ) = z i := by dsimp [z]; ring
    change ∃! i : Fin q, (q : ℤ) ∣
      (j-5*q+10*(i.val : ℤ))*(3*(j-5*q+10*(i.val : ℤ))-1)/2 - t at h
    simp only [hz] at h
    exact h
  obtain ⟨u,hu,unique⟩ := hu
  have iff (i : Fin q) :
      5*(q : ℤ) ∣ p i - t ↔ (i = u ∧ 5 ∣ j*(3*j-1)/2 - t) := by
    have five : 5 ∣ p i - j*(3*j-1)/2 := pent_five _ _ (by dsimp [z]; omega)
    constructor
    · intro h
      have f := dvd_of_mul_right_dvd h
      exact ⟨unique _ (dvd_of_mul_left_dvd h),by omega⟩
    · rintro ⟨rfl,h⟩
      exact cp.mul_dvd (by omega) hu
  change (∑ i : Fin q, if 5*(q : ℤ) ∣ p i - t then (1 : ℝ) else 0) = _
  simp only [iff,ite_and]
  rw [Fintype.sum_ite_eq']

/-- A residue obstruction for any exact witness. -/
lemma five_obstruction {n x y : ℕ} {z : ℤ} (rep : P n x y z) (hn : n%5 = 4) :
    ¬5 ∣ (y^2).totient := by
  intro h
  have hx : (x : ℤ)^4 % 5 = 0 ∨ (x : ℤ)^4 % 5 = 1 := by
    have hx' : ∀ a : Fin 5, (a.val : ℤ)^4 % 5 = 0 ∨ (a.val : ℤ)^4 % 5 = 1 := by decide
    have hx := hx' ⟨x%5,by omega⟩
    have hx1 : (x : ℤ)%5 ≡ x [ZMOD 5] := by simp [Int.ModEq]
    have hx4 := hx1.pow 4
    unfold Int.ModEq at hx4
    rw [← hx4]
    simpa only [Int.natCast_emod,Nat.cast_ofNat] using hx
  have rep' := rep.2
  have hmod : 5 ∣ z*(3*z-1)/2 - (z%5)*(3*(z%5)-1)/2 := pent_five z (z%5) (by omega)
  have lo := Int.emod_nonneg z (by decide : (5 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 5)
  interval_cases hz : z%5 <;> norm_num [hz] at hmod <;> omega

/-- Count the frequencies of order dividing d in the cyclic group
of order m, using multiples of m/d. -/
lemma annihilator_size {m d h : ℕ} [NeZero m] (hm : m = d*h) :
    (Finset.univ.filter (fun a : ZMod m => (d : ZMod m)*a = 0)).card = d := by
  have md : 0 < d := Nat.pos_of_ne_zero (by
    intro e
    exact NeZero.ne m (by rw [hm,e,zero_mul]))
  have mh : 0 < h := Nat.pos_of_ne_zero (by
    intro e
    exact NeZero.ne m (by rw [hm,e,mul_zero]))
  have bd (x : ℕ) (hx : x ∈ Finset.range d) : x*h < m :=
    hm ▸ Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hx) mh
  symm
  conv_lhs => rw [← Finset.card_range d]
  refine Finset.card_bij (fun x _ => ((x*h : ℕ) : ZMod m)) ?_ ?_ ?_
  · intro x _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact ⟨x,by rw [hm]; ring⟩
  · intro x hx y hy eq
    have vals := congrArg ZMod.val eq
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (bd _ hx),
      Nat.mod_eq_of_lt (bd _ hy)] at vals
    exact Nat.eq_of_mul_eq_mul_right mh vals
  · intro a ha
    have div : m ∣ d*a.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul,ZMod.natCast_zmod_val]
      exact (Finset.mem_filter.mp ha).2
    have div2 : d*h ∣ d*a.val := by rw [← hm]; exact div
    obtain ⟨b,hb⟩ := Nat.dvd_of_mul_dvd_mul_left md div2
    have lt : a.val < d*h := a.val_lt.trans_eq hm
    rw [hb,mul_comm h] at lt
    refine ⟨b,Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_right lt),?_⟩
    rw [mul_comm,← hb,ZMod.natCast_zmod_val]

/-- Orthogonality over the subgroup of frequencies killed by d. -/
lemma annihilator_sum {m d h : ℕ} [NeZero m] (hm : m = d*h) (t : ℤ) :
    (∑ a ∈ Finset.univ.filter (fun a : ZMod m => (d : ZMod m)*a = 0),
      ZMod.stdAddChar (a * (t : ZMod m))) = if (d : ℤ) ∣ t then (d : ℂ) else 0 := by
  let S := Finset.univ.filter (fun a : ZMod m => (d : ZMod m)*a = 0)
  let e := fun a : ZMod m => ZMod.stdAddChar (a * (t : ZMod m))
  change ∑ a ∈ S, e a = _
  by_cases div : (d : ℤ) ∣ t
  · rw [if_pos div]
    obtain ⟨b,rfl⟩ := div
    have eq (a : ZMod m) (ha : a ∈ S) : e a = 1 := by
      have hda := (Finset.mem_filter.mp ha).2
      dsimp [e]
      rw [Int.cast_mul,Int.cast_natCast,← mul_assoc,mul_comm a,hda,zero_mul,
        AddChar.map_zero_eq_one]
    rw [Finset.sum_congr rfl eq,Finset.sum_const,show S.card = d from annihilator_size hm,
      nsmul_eq_mul,mul_one]
  rw [if_neg div]
  let b : ZMod m := h
  have hb : (d : ZMod m)*b = 0 := by
    unfold b
    rw [← Nat.cast_mul,← hm,ZMod.natCast_self]
  have ne : e b ≠ 1 := by
    intro he
    have zero : b * (t : ZMod m) = 0 :=
      ZMod.injective_stdAddChar (he.trans ZMod.stdAddChar.map_zero_eq_one.symm)
    have dv : (m : ℤ) ∣ t*h := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,Int.cast_natCast,mul_comm]
      exact zero
    rw [hm,Nat.cast_mul] at dv
    exact div (Int.dvd_of_mul_dvd_mul_right (by
      have hpos : h ≠ 0 := by intro he; exact NeZero.ne m (by rw [hm,he,mul_zero])
      omega) dv)
  have perm : (∑ a ∈ S, e a) * e b = ∑ a ∈ S, e a := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij' (fun a _ => a+b) (fun a _ => a-b) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [mul_add,hb,(Finset.mem_filter.mp ha).2,zero_add]⟩
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [mul_sub,hb,(Finset.mem_filter.mp ha).2,sub_zero]⟩
    · intro a _
      exact add_sub_cancel_right _ _
    · intro a _
      exact sub_add_cancel _ _
    · intro a _
      dsimp [e]
      rw [add_mul,AddChar.map_add_eq_mul]
  by_contra hn
  exact ne (mul_left_cancel₀ hn (perm.trans (mul_one _).symm))

/-- A conductor-restricted convolution identity. It applies to three
arbitrary finite lists of integers, including lists with repetitions. -/
lemma conductor_mass {m d h : ℕ} [NeZero m] (hm : m = d*h)
    {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (X : ι → ℤ) (Y : κ → ℤ) (Z : ν → ℤ) (n : ℕ) :
    let e := fun (a : ZMod m) (t : ℤ) => ZMod.stdAddChar (a * (t : ZMod m))
    let F := fun a : ZMod m =>
      (∑ x, e a (X x)) * (∑ y, e a (Y y)) * (∑ v, e a (Z v)) * e a (-(n : ℤ))
    (∑ a ∈ Finset.univ.filter (fun a : ZMod m => (d : ZMod m)*a = 0), F a) =
      (d : ℂ) * ∑ x, ∑ y, ∑ v,
        if (d : ℤ) ∣ X x + Y y + Z v + (-(n : ℤ)) then (1 : ℂ) else 0 := by
  intro e F
  let S := Finset.univ.filter (fun a : ZMod m => (d : ZMod m)*a = 0)
  have expand (a : ZMod m) :
      F a = ∑ x, ∑ y, ∑ v, e a (X x + Y y + Z v + (-(n : ℤ))) := by
    unfold F
    rw [Finset.sum_mul_sum,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul_sum,Finset.sum_mul]
    simp only [e,Finset.sum_mul,Int.cast_add,mul_add,AddChar.map_add_eq_mul]
  change ∑ a ∈ S, F a = _
  simp only [expand]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show (∑ a ∈ S, e a (X x + Y y + Z v + (-(n : ℤ)))) = _
    from annihilator_sum hm (X x + Y y + Z v + (-(n : ℤ)))]
  split_ifs <;> simp

/-- The three frequency blocks together dominate the entire local
reference mass after paying the factor k+3. -/
lemma three_blocks {m : ℕ} [NeZero m] (k : ℕ) (F : ZMod m → ℂ)
    (U V : Finset (ZMod m)) (sub : U ⊆ V)
    (middle : ((k : ℝ)+3) * ‖∑ a ∈ V \ U, F a‖ ≤ 2 * (∑ a ∈ U, F a).re)
    (high : (-(k : ℝ)) * (∑ a ∈ U, F a).re ≤ ((k : ℝ)+3) * (∑ a ∈ Vᶜ, F a).re) :
    (∑ a ∈ U, F a).re ≤ ((k : ℝ)+3) * (∑ a, F a).re := by
  have sum := Finset.sum_sdiff (f:=F) sub
  have total := Finset.sum_add_sum_compl V F
  rw [← total,← sum, Complex.add_re,Complex.add_re]
  have h := (abs_le.mp (Complex.abs_re_le_norm (∑ a ∈ V \ U, F a))).1
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ (k : ℝ)+3 by positivity)
  linarith

/-- The exact mod 5 count of the low frequency block. -/
lemma local_mass {k q m : ℕ} [NeZero m] (hq : q = 2^k) (hm : m = 80*q^2)
    {ι κ : Type} [Fintype ι] [Fintype κ] (X : ι → ℤ) (Y : κ → ℤ) (n : ℕ) :
    let e := fun (a : ZMod m) (t : ℤ) => ZMod.stdAddChar (a * (t : ZMod m))
    let z := fun v : Fin 10 × Fin q => (v.1.val : ℤ) + 10*v.2.val - 5*q
    let F := fun a : ZMod m =>
      (∑ x, e a (X x)) * (∑ y, e a (Y y)) *
      (∑ v : Fin 10 × Fin q, e a (z v * (3*z v-1)/2)) * e a (-(n : ℤ))
    let U := Finset.univ.filter fun a : ZMod m => ((5*q : ℕ) : ZMod m)*a = 0
    (∑ a ∈ U, F a).re =
      (5*(q : ℝ)) * ∑ x, ∑ y, ∑ j : Fin 10,
        if (5 : ℤ) ∣ (j.val : ℤ)*(3*j.val-1)/2 - (n-X x-Y y) then (1 : ℝ) else 0 := by
  intro e z F U
  have fact : m = (5*q)*(16*q) := by rw [hm]; ring
  have eq := conductor_mass fact X Y (fun v => z v * (3*z v-1)/2) n
  change (∑ a ∈ U, F a) = _ at eq
  rw [eq]
  rw [Complex.mul_re, Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  simp only [Complex.re_sum,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  subst q
  have col := column_mass k j.val (n-X x-Y y)
  refine Eq.trans ?_ col
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp [z]
  simp only [show ∀ w : ℤ, X x + Y y + w + -(n : ℤ) = w - (n-X x-Y y) by intro w; ring]
  split_ifs <;> simp only [Complex.one_re,Complex.zero_re]

/-- Every class mod 5 occurs with x ≤ 1 and y ≤ 2. -/
lemma small_five (n : ℕ) :
    ∃ x : Fin 2, ∃ y : Fin 2, ∃ j : Fin 10, (5 : ℤ) ∣
      (j.val : ℤ)*(3*j.val-1)/2 -
        (n - (x.val : ℤ)^4 - (((y.val+1)^2).totient : ℤ)) := by
  have table : ∀ r : Fin 5, ∃ x : Fin 2, ∃ y : Fin 2, ∃ j : Fin 10, (5 : ℤ) ∣
      (j.val : ℤ)*(3*j.val-1)/2 -
        (r.val - (x.val : ℤ)^4 - (((y.val+1)^2).totient : ℤ)) := by decide
  obtain ⟨x,y,j,eq⟩ := table ⟨n%5,by omega⟩
  refine ⟨x,y,j,?_⟩
  simp only [Int.natCast_emod,Nat.cast_ofNat] at eq
  omega

lemma base_pos (n q : ℕ) (hq : 0 < q) :
    0 < ∑ x : Fin ((2*q-1).sqrt+1), ∑ y : Fin (3*q), ∑ j : Fin 10,
        if (5 : ℤ) ∣ (j.val : ℤ)*(3*j.val-1)/2 -
          (n - (x.val : ℤ)^4 - (((y.val+1)^2).totient : ℤ)) then (1 : ℝ) else 0 := by
  obtain ⟨x,y,j,hit⟩ := small_five n
  have root : 1 ≤ (2*q-1).sqrt := Nat.le_sqrt.mpr (by omega)
  let x' : Fin ((2*q-1).sqrt+1) := ⟨x.val,by omega⟩
  let y' : Fin (3*q) := ⟨y.val,by omega⟩
  refine Finset.sum_pos' ?_ ⟨x',Finset.mem_univ _,?_⟩
  · intro a _
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  refine Finset.sum_pos' ?_ ⟨y',Finset.mem_univ _,?_⟩
  · intro a _
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  refine Finset.sum_pos' (fun _ _ => by split_ifs <;> norm_num) ⟨j,Finset.mem_univ _,?_⟩
  exact (if_pos hit).symm ▸ one_pos
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/oeis-a262979.R1.H1.lean#L66-L97 (via LTS Wiki)
private lemma totient_sq_ge : ∀ y : ℕ, 0 < y → y ≤ Nat.totient (y ^ 2) := by
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro hy
    by_cases hy1 : y = 1
    · subst hy1; simp
    · set p := y.minFac
      set q := y / p
      have hp : p.Prime := Nat.minFac_prime hy1
      have hpd : p ∣ y := Nat.minFac_dvd y
      have hpq : p * q = y := Nat.mul_div_cancel' hpd
      have hqpos : 0 < q := by
        match hq0 : q with
        | 0 => rw [mul_zero] at hpq; omega
        | _ + 1 => exact Nat.succ_pos _
      have hqlt : q < y := by
        have := hp.two_le; nlinarith
      have hih : q ≤ (q ^ 2).totient := ih q hqlt hqpos
      have hy2 : y ^ 2 = p * (p * q ^ 2) := by rw [← hpq]; ring
      have h1 : (y ^ 2).totient = p * (p * q ^ 2).totient := by
        rw [hy2, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p (q ^ 2))]
      have h2 : (q ^ 2).totient ≤ (p * q ^ 2).totient := by
        by_cases hd : p ∣ q ^ 2
        · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
          exact Nat.le_mul_of_pos_left _ hp.pos
        · have hcop : Nat.Coprime p (q ^ 2) := hp.coprime_iff_not_dvd.mpr hd
          rw [Nat.totient_mul hcop, Nat.totient_prime hp]
          have : 1 ≤ p - 1 := by have := hp.two_le; omega
          exact Nat.le_mul_of_pos_left _ (by omega)
      rw [h1, ← hpq]
      nlinarith
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/oeis-a262979.R1.H1.lean#L101-L149 (via LTS Wiki)
lemma finite_reps (n : ℕ) : {t : ℕ × ℕ × ℤ | P n t.1 t.2.1 t.2.2}.Finite := by
    refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Icc (-(n + 1 : ℤ)) (n + 1)))).subset ?_
    rintro ⟨a, b, c⟩ hab
    simp only [Set.mem_ofPred_eq, OMA.S_oeis_a262979.P] at hab
    rcases hab with ⟨hb0, hsum⟩
    have hc_nonneg : 0 ≤ c * (3 * c - 1) / 2 := by
      have h0 : 0 ≤ c * (3 * c - 1) := by
        by_cases hc1 : c ≤ 0
        · nlinarith
        · nlinarith
      omega
    have ha_le : a ≤ n := by
      have ha4 : (a : ℤ) ^ 4 ≤ (n : ℤ) := by omega
      by_contra hgt_a
      have : (n + 1 : ℤ) ≤ (a : ℤ) := by omega
      have h1 : (a : ℤ) ≤ (a : ℤ) ^ 4 := by
        have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
        nlinarith [sq_nonneg ((a : ℤ) - 1), sq_nonneg (a : ℤ)]
      omega
    have hb_le : b ≤ n := by
      have hbt : (Nat.totient (b ^ 2) : ℤ) ≤ (n : ℤ) := by
        have : (0 : ℤ) ≤ (a : ℤ) ^ 4 := by positivity
        omega
      have hbg := totient_sq_ge b hb0
      omega
    have hc_bd : -(n + 1 : ℤ) ≤ c ∧ c ≤ (n + 1 : ℤ) := by
      have hcp : c * (3 * c - 1) / 2 ≤ (n : ℤ) := by
        have : (0 : ℤ) ≤ (a : ℤ) ^ 4 := by positivity
        omega
      have hcp2 : c * (3 * c - 1) ≤ 2 * (n : ℤ) + 1 := by omega
      constructor
      · by_contra hlt; nlinarith
      · by_contra hgt_c; nlinarith
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_Icc]
    exact ⟨ha_le, hb_le, hc_bd⟩


/-- In this box congruence at the last modulus is equality. -/
lemma no_wrap {q n x y : ℕ} {z : ℤ} (hq : 0 < q) (hn : n < 4*q^2)
    (hx : x ≤ (2*q-1).sqrt) (hy : y ≤ 3*q)
    (hz : -5*(q : ℤ) ≤ z ∧ z < 5*q)
    (hd : ((80*q^2 : ℕ) : ℤ) ∣
      (x : ℤ)^4 + ((y^2).totient : ℤ) + z*(3*z-1)/2 + (-(n : ℤ))) :
    (x : ℤ)^4 + ((y^2).totient : ℤ) + z*(3*z-1)/2 = n := by
  have xs : x*x ≤ 2*q := (Nat.le_sqrt.mp hx).trans (by omega)
  have x4 : (x : ℤ)^4 ≤ 4*(q : ℤ)^2 := by
    exact_mod_cast (show x^4 ≤ 4*q^2 by
      calc
        x^4 = (x*x)^2 := by ring
        _ ≤ (2*q)^2 := Nat.pow_le_pow_left xs 2
        _ = 4*q^2 := by ring)
  have yf : ((y^2).totient : ℤ) ≤ 9*(q : ℤ)^2 := by
    exact_mod_cast (show (y^2).totient ≤ 9*q^2 from
      (Nat.totient_le _).trans ((Nat.pow_le_pow_left hy 2).trans (by ring_nf; exact le_rfl)))
  have q1 : (q : ℤ) ≤ (q : ℤ)^2 := by nlinarith
  have z2 : z^2 ≤ 25*(q : ℤ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2.le)]
  have zup : z*(3*z-1)/2 ≤ 40*(q : ℤ)^2 := by
    have eq : z*(3*z-1) = 3*z^2-z := by ring
    omega
  have zlo : 0 ≤ z*(3*z-1)/2 := by
    have : 0 ≤ z*(3*z-1) := by by_cases hz0 : z ≤ 0 <;> nlinarith
    omega
  have nlt : (n : ℤ) < 4*(q : ℤ)^2 := by exact_mod_cast hn
  have xlo : 0 ≤ (x : ℤ)^4 := by positivity
  have full : ((80*q^2 : ℕ) : ℤ) = 80*(q : ℤ)^2 := by push_cast; rfl
  rw [full] at hd
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

/-- Convert the finite box count into an actual lower bound for the
number of ordered triples. No multiplicity is lost from column indexing. -/
lemma box_bound {q n : ℕ} (hq : 0 < q) (hn : n < 4*q^2) :
    let z := fun v : Fin 10 × Fin q => (v.1.val : ℤ) + 10*v.2.val - 5*q
    let S := Finset.univ.filter fun u : Fin ((2*q-1).sqrt+1) × Fin (3*q) × Fin 10 × Fin q =>
      ((80*q^2 : ℕ) : ℤ) ∣
        (u.1.val : ℤ)^4 + (((u.2.1.val+1)^2).totient : ℤ) +
        z u.2.2 * (3*z u.2.2-1)/2 + (-(n : ℤ))
    S.card ≤ a n := by
  intro z S
  let enc := fun u : Fin ((2*q-1).sqrt+1) × Fin (3*q) × Fin 10 × Fin q =>
    (u.1.val,u.2.1.val+1,z u.2.2)
  have inj : Function.Injective enc := by
    rintro ⟨x,y,j,v⟩ ⟨x',y',j',v'⟩ he
    simp only [enc,z,Prod.mk.injEq] at he
    simp only [Prod.mk.injEq, Fin.ext_iff]
    omega
  have inc : (↑(S.image enc) : Set (ℕ × ℕ × ℤ)) ⊆
      {t : ℕ × ℕ × ℤ | P n t.1 t.2.1 t.2.2} := by
    intro t ht
    obtain ⟨⟨x,y,j,v⟩,mem,rfl⟩ := Finset.mem_image.mp ht
    have hd := (Finset.mem_filter.mp mem).2
    refine ⟨Nat.succ_pos _,no_wrap hq hn (x:=x.val) (y:=y.val+1) (z:=z (j,v)) ?_ ?_ ?_ hd⟩
    · omega
    · omega
    · dsimp [z]
      omega
  rw [← Finset.card_image_of_injective S inj, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard inc (finite_reps n)

/-- The full Fourier sum counts only genuine representations. -/
lemma global_mass {q m n : ℕ} [NeZero m] (hq : 0 < q) (hm : m = 80*q^2)
    (hn : n < 4*q^2) :
    let e := fun (a : ZMod m) (t : ℤ) => ZMod.stdAddChar (a * (t : ZMod m))
    let z := fun v : Fin 10 × Fin q => (v.1.val : ℤ) + 10*v.2.val - 5*q
    let F := fun a : ZMod m =>
      (∑ x : Fin ((2*q-1).sqrt+1), e a ((x.val : ℤ)^4)) *
      (∑ y : Fin (3*q), e a (((y.val+1)^2).totient : ℤ)) *
      (∑ v : Fin 10 × Fin q, e a (z v * (3*z v-1)/2)) * e a (-(n : ℤ))
    (∑ a, F a).re ≤ (m : ℝ) * (a n : ℝ) := by
  intro e z F
  let X := fun x : Fin ((2*q-1).sqrt+1) => (x.val : ℤ)^4
  let Y := fun y : Fin (3*q) => (((y.val+1)^2).totient : ℤ)
  let Z := fun v : Fin 10 × Fin q => z v * (3*z v-1)/2
  let S := Finset.univ.filter fun u : Fin ((2*q-1).sqrt+1) × Fin (3*q) × Fin 10 × Fin q =>
    (m : ℤ) ∣ X u.1 + Y u.2.1 + Z u.2.2 + (-(n : ℤ))
  have eq := conductor_mass (show m = m*1 by simp) X Y Z n
  have un : Finset.univ.filter (fun a : ZMod m => (m : ZMod m)*a = 0) = Finset.univ := by
    simp
  change (∑ a ∈ Finset.univ.filter (fun a : ZMod m => (m : ZMod m)*a = 0), F a) = _ at eq
  rw [un] at eq
  have num : (S.card : ℂ) =
      ∑ x, ∑ y, ∑ v, if (m : ℤ) ∣ X x + Y y + Z v + (-(n : ℤ)) then (1 : ℂ) else 0 := by
    simp only [S,Finset.card_filter,Nat.cast_sum,Fintype.sum_prod_type,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero]
  have bd : S.card ≤ a n := by
    dsimp only [S]
    subst m
    exact box_bound hq hn
  rw [eq,← num,Complex.mul_re,Complex.natCast_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast bd) (by positivity)

/- An explicit quantitative consequence of the two analytic estimates.
Only an elementary mod 5 condition remains in the numerator. -/
set_option maxHeartbeats 1800000 in
lemma count_lower (h₁ : H1) (h₂ : H2) (k q n : ℕ)
    (hq : q = 2^k) (hlo : q^2 ≤ n) (hhi : n < 4*q^2) :
    (∑ x : Fin ((2*q-1).sqrt+1), ∑ y : Fin (3*q), ∑ j : Fin 10,
        if (5 : ℤ) ∣ (j.val : ℤ)*(3*j.val-1)/2 -
          (n - (x.val : ℤ)^4 - (((y.val+1)^2).totient : ℤ)) then (1 : ℝ) else 0)
      ≤ 16*(q : ℝ)*((k : ℝ)+3)*(a n : ℝ) := by
  subst q
  let q := 2^k
  have qp : 0 < q := by unfold q; positivity
  let m := 80*q^2
  have : NeZero m := ⟨by dsimp [m]; positivity⟩
  let e := fun (a : ZMod m) (t : ℤ) => ZMod.stdAddChar (a * (t : ZMod m))
  let z := fun v : Fin 10 × Fin q => (v.1.val : ℤ) + 10*v.2.val - 5*q
  let X := fun x : Fin ((2*q-1).sqrt+1) => (x.val : ℤ)^4
  let Y := fun y : Fin (3*q) => (((y.val+1)^2).totient : ℤ)
  let F := fun a : ZMod m =>
    (∑ x, e a (X x)) * (∑ y, e a (Y y)) *
    (∑ v : Fin 10 × Fin q, e a (z v * (3*z v-1)/2)) * e a (-(n : ℤ))
  let U := Finset.univ.filter fun a : ZMod m => ((5*q : ℕ) : ZMod m)*a = 0
  let V := Finset.univ.filter fun a : ZMod m => ((5*q*2^(k/2) : ℕ) : ZMod m)*a = 0
  have sub : U ⊆ V := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [mul_comm (5*q),Nat.cast_mul,mul_assoc,(Finset.mem_filter.mp ha).2,mul_zero]
  have lo := local_mass (k:=k) (q:=q) (m:=m) rfl rfl X Y n
  change (∑ a ∈ U, F a).re = _ at lo
  have hi := global_mass (m:=m) qp rfl (n:=n) hhi
  change (∑ a, F a).re ≤ (m : ℝ)*(a n : ℝ) at hi
  have comparison := three_blocks k F U V sub (h₁ k n hlo hhi) (h₂ k n hlo hhi)
  rw [lo] at comparison
  have big := comparison.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < 5*(q : ℝ) by positivity)
  refine big.trans_eq ?_
  change ((k : ℝ)+3) * (((80*q^2 : ℕ) : ℝ) * (a n : ℝ)) =
    5*(q : ℝ)*(16*(q : ℝ)*((k : ℝ)+3)*(a n : ℝ))
  push_cast
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262979.main := by
  intro h₁ h₂ n hn
  let k := Nat.log 4 n
  let q := 2^k
  have hp : 0 < q := by dsimp [q]; positivity
  have eq : q^2 = 4^k := by rw [show q = 2^k from rfl,← pow_mul,mul_comm,pow_mul]; norm_num
  have hlo : q^2 ≤ n := eq ▸ Nat.pow_log_le_self 4 hn.ne'
  have hhi : n < 4*q^2 := by
    rw [eq,mul_comm,← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 4) n
  have gt := lt_of_lt_of_le (base_pos n q hp) (count_lower h₁ h₂ k q n rfl hlo hhi)
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero,mul_zero] at gt
  exact (lt_irrefl _) gt

end OMA.R_oeis_a262979_R2
