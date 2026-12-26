import OMAReductions.R_oeis_a220848_R2
import Mathlib

/-!
A220848. From the four-divisor inverse test to two families of irreducible curves.

Credit: @qma951654-ctrl
The definition is due to @mradon1337. The four-divisor inverse test in
PR 142105 is due to @intellicoins1. Its product-square and comparison lemmas
credit @tongjingqi (PR 103238). The local argument below uses these results.

For even divisor count 2d, the polynomial has degree d, and the input
is its argument. For odd divisor count d, the input is a square and the
argument is its square root. In both families only the first half of
the divisor list is needed to construct the polynomial. The constant g
is the smaller prime of the four-divisor partner. The larger factor q
does not occur in the polynomial. Irreducibility is proved here, including
even degrees, via the first two high coefficients and the constant term
modulo powers of two. Both prime-constrained point exclusions remain open.
-/

namespace OMA.R_oeis_a220848_R2_H2_R1
open Polynomial Finset OMA.S_oeis_a220848

section
variable {A B : ℤ[X]} {d : ℕ}

/-- The coefficient immediately below the leading term in a product of
    two equal positive degrees. -/
lemma before (ha : A.natDegree=d) (hb : B.natDegree=d) (hd : 0 < d) :
    (A*B).coeff (d+d-1)=A.leadingCoeff*B.coeff (d-1)+A.coeff (d-1)*B.leadingCoeff := by
  let S : Finset (ℕ × ℕ) := {(d,d-1),(d-1,d)}
  have hs : S ⊆ antidiagonal (d+d-1) := by
    intro x hx
    simp only [S,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> rw [HasAntidiagonal.mem_antidiagonal] <;> dsimp only <;> omega
  rw [coeff_mul]
  have hv : ((d,d-1) : ℕ × ℕ)∉({(d-1,d)} : Finset (ℕ × ℕ)) := by
    simp only [mem_singleton,Prod.mk.injEq];omega
  rw [←Finset.sum_subset hs]
  · unfold S
    rw [sum_insert hv,sum_singleton,leadingCoeff,leadingCoeff,ha,hb]
  rintro ⟨i,j⟩ hij hn
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  simp only [S,mem_insert,mem_singleton,Prod.mk.injEq] at hn
  dsimp only at hij ⊢
  rcases (show A.natDegree < i ∨ B.natDegree < j by omega) with h|h
  · rw [coeff_eq_zero_of_natDegree_lt h,zero_mul]
  rw [coeff_eq_zero_of_natDegree_lt h,mul_zero]

/-- A primitive polynomial with odd constant term, leading coefficient
    four, and all nonconstant coefficients divisible by four is irreducible
    if its degree is odd or its penultimate coefficient is not a multiple
    of eight. Here the degree is at least three. -/
lemma irreducible_four {f : ℤ[X]} (h0 : Odd (f.coeff 0)) (h4 : f.leadingCoeff=4)
    (hdeg : 3 ≤ f.natDegree) (hp : ∀ i, 0 < i → 4 ∣ f.coeff i)
    (ht : Odd f.natDegree ∨ ¬8∣f.coeff (f.natDegree-1)) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hn : f≠0 := by intro he; simp [he] at h4
  have hprim : f.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hd
    have ha := (C_dvd_iff_dvd_coeff _ _).mp hd f.natDegree
    rw [←leadingCoeff,h4] at ha
    have hb := (C_dvd_iff_dvd_coeff _ _).mp hd 0
    have hx : ¬2∣f.coeff 0 := by rw [←even_iff_two_dvd];exact Int.not_even_iff_odd.mpr h0
    have ho : ¬2∣r := fun he => hx (he.trans hb)
    have hc : IsCoprime r (2:ℤ) := by
      obtain ⟨s,hs⟩ : Odd r := Int.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
      exact ⟨1,-s,by omega⟩
    exact hc.pow_right.isUnit_of_dvd (show r∣(2:ℤ)^2 from ha)
  have hf : f.map (Int.castRingHom (ZMod 2))=1 := by
    ext i
    rw [coeff_map,Int.coe_castRingHom,coeff_one]
    cases i with
    | zero =>
      obtain ⟨z,hz⟩ := h0
      simp only [if_true]
      rw [hz,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one]
      rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
    | succ i =>
      rw [if_neg (by omega),ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (by decide : (↑(2:ℕ):ℤ)∣4).trans (hp _ (Nat.succ_pos i))
  have ha (p : ℤ[X]) (hd : p∣f) (hu : ¬IsUnit p) :
      0 < p.natDegree ∧ Odd (p.coeff 0) ∧ ∀ i, 0 < i → 2∣p.coeff i := by
    obtain ⟨q,hq⟩ := hd
    have H : IsUnit (p.map (Int.castRingHom (ZMod 2))*q.map (Int.castRingHom (ZMod 2))) :=
      by rw [←Polynomial.map_mul,←hq,hf];exact isUnit_one
    have hh := natDegree_eq_zero_of_isUnit (isUnit_of_mul_isUnit_left H)
    refine ⟨?_,?_,?_⟩
    · by_contra! hz
      have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)
      have H0 := isPrimitive_iff_isUnit_of_C_dvd.mp hprim (p.coeff 0)
        (by rw [←eq];exact ⟨q,hq⟩)
      exact hu (eq.symm ▸ isUnit_C.mpr H0)
    · have low := h0
      rw [hq] at low
      simp [coeff_mul] at low
      exact Int.not_even_iff_odd.mp (fun h => Int.not_even_iff_odd.mpr low (h.mul_right _))
    intro i hi
    have hz := coeff_eq_zero_of_natDegree_lt (hh.trans_lt hi)
    rw [coeff_map,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    exact hz
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  refine ⟨fun hu => ?_,?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  intro A B hAB
  by_contra! bad
  obtain ⟨hA,hAo,hA2⟩ := ha A ⟨B,hAB⟩ bad.1
  obtain ⟨hB,hBo,hB2⟩ := ha B ⟨A,hAB.trans (mul_comm _ _)⟩ bad.2
  have same (j : ℕ) (hj : 0 < j) : 4 ∣ A.coeff j+B.coeff j := by
    let g := fun x : ℕ × ℕ => A.coeff x.1*B.coeff x.2
    let s := antidiagonal j
    have hm : ((j,0) : ℕ × ℕ)∈s := by simp [s]
    have hq : ((0,j) : ℕ × ℕ)∈s.erase (j,0) := by simp [s,show j≠0 by omega]
    have hd := hp j hj
    rw [hAB,coeff_mul] at hd
    change 4∣∑ x∈s,g x at hd
    rw [←add_sum_erase s g hm,←add_sum_erase _ g hq,←add_assoc] at hd
    have hl : 4∣∑ x∈(s.erase (j,0)).erase (0,j),g x := by
      apply dvd_sum
      rintro ⟨u,v⟩ huv
      simp only [s,mem_erase,ne_eq,Prod.mk.injEq,HasAntidiagonal.mem_antidiagonal] at huv
      exact mul_dvd_mul (hA2 u (by omega)) (hB2 v (by omega))
    have hx : 4∣A.coeff j*B.coeff 0+A.coeff 0*B.coeff j := (dvd_add_left hl).mp hd
    obtain ⟨a,ha0⟩ := hAo
    obtain ⟨b,hb0⟩ := hBo
    obtain ⟨u,hu⟩ := hA2 j hj
    obtain ⟨v,hv⟩ := hB2 j hj
    obtain ⟨k,hk⟩ := hx
    rw [ha0,hb0,hu,hv] at hk
    rw [hu,hv]
    exact ⟨k-u*b-a*v,by linear_combination hk⟩
  obtain ⟨r,hr⟩ : (2:ℤ)∣A.leadingCoeff := hA2 _ hA
  obtain ⟨s,hs⟩ : (2:ℤ)∣B.leadingCoeff := hB2 _ hB
  rw [hAB,leadingCoeff_mul,hr,hs] at h4
  have hh : r*s=1 := by linarith
  have hh1 := Int.isUnit_iff.mp (isUnit_of_dvd_one (show r∣1 from ⟨_,hh.symm⟩))
  have heq : s=r := by rcases hh1 with hr1|hr1 <;> rw [hr1] at hh ⊢ <;> linarith
  rw [heq] at hs
  have he : B.natDegree=A.natDegree := by
    rcases lt_trichotomy B.natDegree A.natDegree with h|h|h
    · have hv := same _ hA
      rw [coeff_eq_zero_of_natDegree_lt h,add_zero,←leadingCoeff,hr] at hv
      omega
    · exact h
    have hv := same _ hB
    rw [coeff_eq_zero_of_natDegree_lt h,zero_add,←leadingCoeff,hs] at hv
    omega
  rw [hAB] at hn ht hdeg
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),he] at ht hdeg
  rcases ht with ⟨j,hj⟩|ht
  · omega
  obtain ⟨v,hv⟩ := same (A.natDegree-1) (by omega)
  exact ht (by rw [before rfl he hA,hr,hs];exact ⟨r*v,by linear_combination 2*r*hv⟩)
end

/-- Pairing complementary divisors recovers the second half of the
    ordered products, including the case of an odd list length. -/
lemma prefix_pair (m : ℕ) (hm : 0 < m) :
    let D := m.divisors.card
    let L := fun j : ℕ => if hj : j < D then m.divisors.orderEmbOfFin rfl ⟨j,hj⟩ else 0
    let P := fun i : ℕ => ∏ j∈range i, L j
    P 0=1 ∧ P 1=1 ∧ a m=∑ i∈range D, P (i+1) ∧
      ∀ i≤ D, P (D-i)*m^i=(∏ d∈m.divisors,d)*P i := by
  intro D L P
  have h1 := Nat.one_mem_divisors.mpr hm.ne'
  have h0 : 0<D := card_pos.mpr ⟨1,h1⟩
  have mem {i : ℕ} (hi : i < D) : L i∈m.divisors := by
    unfold L;rw [dif_pos hi];exact orderEmbOfFin_mem _ _ _
  have strict {i j : ℕ} (hj : j < D) (hij : i < j) : L i<L j := by
    unfold L;rw [dif_pos (hij.trans hj),dif_pos hj]
    exact (m.divisors.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
  have hz : L 0=1 := by
    apply le_antisymm _ (Nat.pos_of_mem_divisors (mem h0))
    unfold L
    rw [dif_pos h0,orderEmbOfFin_zero]
    exact min'_le _ _ h1
  have inj : Set.InjOn L ↑(range D) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact ((strict (mem_range.mp hj) h).ne he).elim
    · exact h
    exact ((strict (mem_range.mp hi) h).ne he.symm).elim
  have cover : (range D).image L=m.divisors := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact mem (mem_range.mp hi)
    rw [card_image_of_injOn inj,card_range]
  have hp0 : P 0=1 := by simp [P]
  have hpD : P D=∏ d∈m.divisors,d := by
    rw [←cover,prod_image inj]
  have succP (i : ℕ) : P (i+1)=P i*L i := prod_range_succ _ _
  refine ⟨hp0,by rw [succP,hz,hp0,one_mul],?_,?_⟩
  · unfold a
    rw [←cover,sum_image inj]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hh : ((range D).image L).filter (· ≤ L i)=(range (i+1)).image L := by
      ext v
      rw [mem_filter,mem_image,mem_image]
      constructor
      · rintro ⟨⟨j,hj,rfl⟩,hv⟩
        have hj' := mem_range.mp hj
        exact ⟨j,mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt
          (fun h => (strict hj' h).not_ge hv))),rfl⟩
      rintro ⟨j,hj,rfl⟩
      have hj' := mem_range.mp hj
      refine ⟨⟨j,mem_range.mpr (by omega),rfl⟩,?_⟩
      rcases (show j ≤ i by omega).eq_or_lt with e|e
      · rw [e]
      exact (strict hi' e).le
    have hl : Set.InjOn L ↑(range (i+1)) := inj.mono (by
      intro j hj;exact mem_range.mpr ((mem_range.mp hj).trans_le hi'))
    rw [hh,prod_image hl]
  have paired (i : ℕ) (hi : i<D) : L i * L (D-1-i)=m := by
    let f := m.divisors.orderEmbOfFin rfl
    let rev (a : Fin D) := (⟨D-1-a.val,by have := a.isLt;omega⟩ : Fin D)
    let g (a : Fin D) := m / f (rev a)
    have hmem (a : Fin D) : f (rev a)∈m.divisors := orderEmbOfFin_mem _ _ _
    have he (a : Fin D) : g a*f (rev a)=m :=
      Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (hmem a))
    have hgm (a : Fin D) : g a∈m.divisors := Nat.mem_divisors.mpr ⟨⟨_,(he a).symm⟩,hm.ne'⟩
    have hmo : StrictMono g := by
      intro a b hab
      have hr : rev b < rev a := by
        apply Fin.mk_lt_mk.mpr
        have ha := a.isLt
        have hb := b.isLt
        change a.val < b.val at hab
        omega
      have hf := f.strictMono hr
      by_contra! hge
      have hA := Nat.mul_lt_mul_of_pos_left hf (Nat.pos_of_mem_divisors (hgm b))
      have hB := Nat.mul_le_mul_right (f (rev a)) hge
      exact (not_lt_of_ge ((he a).le.trans (he b).ge)) (hA.trans_le hB)
    have hgf : g=⇑f := orderEmbOfFin_unique rfl hgm hmo
    have hq := he ⟨i,hi⟩
    rw [hgf] at hq
    unfold L
    rw [dif_pos hi,dif_pos (by omega : D-1-i<D)]
    exact hq
  intro i hi
  induction i with
  | zero => simp [hp0,hpD]
  | succ i ih =>
    have hh := ih (by omega)
    rw [show D-i=D-1-i+1 by omega,succP] at hh
    rw [pow_succ,succP,show D-(i+1)=D-1-i by omega]
    calc
      _ = P (D-1-i)*m^i*(L i*L (D-1-i)) := by rw [paired i hi];ring
      _ = _ := by linarith only [congrArg (· * L i) hh]

/-- The first half yields a monic polynomial. The coefficient after the
    leading coefficient is one for the consecutive-exponent case. -/
lemma half_curve (m x d r h g : ℕ) (hm : 0 < m) (hx : 0 < x)
    (hr : r=1 ∨ r=2) (hx0 : m=x^r) (hd : 3≤ d)
    (hs : 2*d=r*m.divisors.card) (hh : h=m.divisors.card-m.divisors.card/2)
    (ho : r=1 ∨ Odd d) :
    let D := m.divisors.card
    let L := fun j : ℕ => if hj : j < D then m.divisors.orderEmbOfFin rfl ⟨j,hj⟩ else 0
    let P := fun i : ℕ => ∏ j∈range i, L j
    let H := ∑ i∈range (D-h), P (i+1)
    let B : ℤ[X] := ∑ i∈range h, C (P i:ℤ)*X^(d-r*i)
    let f := C (4:ℤ)*B+C (4*(H:ℤ)-4*g-3)
    f.natDegree=d ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧
      f.eval (x:ℤ)=4*(a m:ℤ)-4*g-3 := by
  intro D L P H B f
  obtain ⟨hp0,hp1,ht,hrev⟩ := prefix_pair m hm
  change P 0=1 at hp0
  change P 1=1 at hp1
  change a m=∑ i∈range D, P (i+1) at ht
  change ∀ i ≤ D, P (D-i)*m^i=(∏ j∈m.divisors,j)*P i at hrev
  change 2*d=r*D at hs
  change h=D-D/2 at hh
  have hc : 2≤ h ∧ h≤ D := by rcases hr with h|h <;> rw [h] at hs <;> omega
  have hi {i : ℕ} (hI : i < h) : r*i < d := by rcases hr with h|h <;> rw [h] at hs ⊢ <;> omega
  have hp : (∏ j∈m.divisors,j)=x^d := by
    have hf := OMA.T67Bounds.product_square m
    change _=m^D at hf
    rw [show m^D=x^(r*D) by rw [pow_mul,←hx0],←hs,mul_comm 2 d,pow_mul] at hf
    exact Nat.mul_self_inj.mp (by simpa only [sq] using hf)
  have pair {i : ℕ} (hI : i < h) : P (D-i)=P i*x^(d-r*i) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < x^(r*i) by positivity)
    have hv : m^i=x^(r*i) := by rw [hx0,pow_mul]
    rw [←hv,hrev i (by omega),hp,hv,mul_assoc,←pow_add,Nat.sub_add_cancel (hi hI).le,mul_comm]
  have hf : a m=H+∑ i∈range h,P i*x^(d-r*i) := by
    have he : (∑ i∈range D,P (i+1)) =
        H+∑ i∈range h,P (D-h+i+1) := by
      have hu := sum_range_add (fun i => P (i+1)) (D-h) h
      rw [Nat.sub_add_cancel hc.2] at hu
      exact hu
    rw [ht,he,←sum_range_reflect (fun i => P (D-h+i+1))]
    congr 1
    apply sum_congr rfl
    intro i hit
    have hi' := mem_range.mp hit
    rw [show D-h+(h-1-i)+1=D-i by omega,pair hi']
  have coeffAt {i : ℕ} (hI : i < h) : B.coeff (d-r*i)=P i := by
    unfold B
    rw [finsetSum_coeff,sum_eq_single i]
    · simp
    · intro j hj hne
      have hj' := hi (mem_range.mp hj)
      have ha := hi hI
      have hn : d-r*i ≠ d-r*j := by
        have hr' : 0<r := by omega
        exact fun heq => hne (Nat.eq_of_mul_eq_mul_left hr' (by omega))
      simp [hn]
    exact fun hn => (hn (mem_range.mpr hI)).elim
  have fc {i : ℕ} (hu : 0 < i) : f.coeff i = 4*B.coeff i := by
    rw [show f=C (4:ℤ)*B+C (4*(H:ℤ)-4*g-3) by rfl,coeff_add,coeff_C_mul,coeff_C,
        if_neg hu.ne',add_zero]
  have htop : f.coeff d=4 := by
    have hh0 := coeffAt (i:=0) (by omega)
    simp only [mul_zero,tsub_zero,hp0,Nat.cast_one] at hh0
    rw [fc (by omega),hh0,mul_one]
  have hdeg : f.natDegree=d := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_) ?_
    · intro i hij
      rw [fc (by omega)]
      unfold B;rw [finsetSum_coeff]
      convert mul_zero (4:ℤ) using 2
      refine sum_eq_zero (fun j _ => ?_)
      rw [coeff_C_mul_X_pow,if_neg (by omega)]
    rw [htop];decide
  refine ⟨hdeg,irreducible_four ?_ ?_ ?_ ?_ ?_,?_⟩
  · rw [show f=C (4:ℤ)*B+C (4*(H:ℤ)-4*g-3) by rfl,coeff_add,coeff_C_mul,coeff_C,if_pos rfl]
    exact ⟨2*B.coeff 0+2*(H:ℤ)-2*g-2,by omega⟩
  · rw [leadingCoeff,hdeg,htop]
  · omega
  · intro i hit
    rw [fc hit]
    exact dvd_mul_right _ _
  · rw [hdeg]
    rcases ho with hr1|ht1
    · right
      have hi1 := coeffAt (i:=1) (by omega)
      rw [hr1,one_mul,hp1,Nat.cast_one] at hi1
      rw [fc (by omega),hi1]
      decide
    exact Or.inl ht1
  have hi1 : B.eval (x:ℤ)=(∑ i∈range h,P i*x^(d-r*i):ℕ) := by
    unfold B
    simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    push_cast;rfl
  rw [show f=C (4:ℤ)*B+C (4*(H:ℤ)-4*g-3) by rfl,eval_add,eval_mul,eval_C,eval_C,hi1,hf]
  push_cast;ring

/-- The even divisor-count case. -/
def H1 : Prop :=
  ∀ m d g q : ℕ, 1024 < m → 3 ≤ d → m.divisors.card = 2*d →
    g.Prime → ((q.Prime ∧ g < q) ∨ q=g^2) → m < g*q →
    let D := m.divisors.card
    let h := D-D/2
    let L := fun j : ℕ => if hj : j < D then m.divisors.orderEmbOfFin rfl ⟨j,hj⟩ else 0
    let P := fun i : ℕ => ∏ j∈range i, L j
    let H := ∑ i∈range (D-h), P (i+1)
    let B : ℤ[X] := ∑ i∈range h, C (P i:ℤ)*X^(d-1*i)
    let f := C (4:ℤ)*B+C (4*(H:ℤ)-4*g-3)
    f.natDegree=d → Irreducible (f.map (Int.castRingHom ℚ)) →
      f.eval (m:ℤ) ≠ (2*(g*q:ℤ)+1)^2

/-- The odd divisor-count case. The smaller input has the form x squared. -/
def H2 : Prop :=
  ∀ x d g q : ℕ, 1024 < x^2 → 5 ≤ d → Odd d → (x^2).divisors.card = d →
    let m := x^2
    g.Prime → ((q.Prime ∧ g < q) ∨ q=g^2) → m < g*q →
    let D := m.divisors.card
    let h := D-D/2
    let L := fun j : ℕ => if hj : j < D then m.divisors.orderEmbOfFin rfl ⟨j,hj⟩ else 0
    let P := fun i : ℕ => ∏ j∈range i, L j
    let H := ∑ i∈range (D-h), P (i+1)
    let B : ℤ[X] := ∑ i∈range h, C (P i:ℤ)*X^(d-2*i)
    let f := C (4:ℤ)*B+C (4*(H:ℤ)-4*g-3)
    f.natDegree=d → Irreducible (f.map (Int.castRingHom ℚ)) →
      f.eval (x:ℤ) ≠ (2*(g*q:ℤ)+1)^2

theorem main : H1 → H2 → OMA.R_oeis_a220848_R2.H2 := by
  intro hEven hOdd m hm
  let N := a m
  let g := N-(N.sqrt^2+N.sqrt+1)
  let q := N.sqrt/g
  change m<N.sqrt → g.Prime → g*q=N.sqrt → ¬((q.Prime ∧ g<q) ∨ q=g^2)
  intro hl hg he hq
  have hN := (OMA.T67Four.four_preimage_iff N).mpr ⟨hg,he,hq⟩
  obtain ⟨n,hn,hv⟩ := hN
  have hi := OMA.T67Four.invert_four hn hv
  have hmn : m<n := hl.trans_eq hi.1
  have hcard : 5 ≤ m.divisors.card := by
    by_contra! hc
    exact (OMA.T67Bounds.increasing m n (by omega) hmn (by omega)).ne hv.symm
  have hbig : m < g*q := by rw [he];exact hl
  have hy : 4*(a m:ℤ)-4*g-3=(2*(g*q:ℤ)+1)^2 := by
    have hnval : a m=1+g+n+n^2 := by
      rw [show g=n.minFac from hi.2,←show a n=a m from hv,OMA.T67Four.value_four hn]
    have hgn : g*q=n := he.trans hi.1
    rw [hnval,←Nat.cast_mul,hgn];push_cast;ring
  rcases Nat.even_or_odd m.divisors.card with h|h
  · obtain ⟨d,hd⟩ := h
    have hc : m.divisors.card=2*d := by omega
    obtain ⟨hdeg,hir,hev⟩ := half_curve m m d 1 (m.divisors.card-m.divisors.card/2)
        g (by omega) (by omega) (Or.inl rfl) (pow_one m).symm (by omega) (by omega)
        rfl (Or.inl rfl)
    exact hEven m d g q hm (by omega) hc hg hq hbig hdeg hir (hev.trans hy)
  have hsq : ∃ x : ℕ, m=x^2 := by
    obtain ⟨u,hu⟩ := h
    have hh := OMA.T67Bounds.product_square m
    rw [hu,pow_succ m (2*u),mul_comm 2 u,pow_mul] at hh
    have hv0 : m^u ∣ ∏ d∈m.divisors,d := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
      (by rw [hh]; exact dvd_mul_right _ _)
    obtain ⟨x,hx⟩ := hv0
    rw [hx,mul_pow] at hh
    have hm0 : 0 < m := by omega
    exact ⟨x,(Nat.eq_of_mul_eq_mul_left (show 0<(m^u)^2 by positivity) hh).symm⟩
  obtain ⟨x,hx⟩ := hsq
  have hx0 : 0 < x := Nat.pos_of_ne_zero fun hz => by rw [hz] at hx;norm_num at hx;omega
  subst m
  obtain ⟨hdeg,hir,hev⟩ := half_curve (x^2) x (x^2).divisors.card 2
      ((x^2).divisors.card-(x^2).divisors.card/2) g (by omega) hx0 (Or.inr rfl)
      rfl (by omega) rfl rfl (Or.inr h)
  exact hOdd x _ g q hm hcard h rfl hg hq hbig hdeg hir (hev.trans hy)

end OMA.R_oeis_a220848_R2_H2_R1
