import OMAStatements.S_mo_99687
import Mathlib

-- Problem: mo-99687
-- Upstream: https://mathoverflow.net/questions/99687
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_99687
open OMA.S_mo_99687
variable {A : GDGA}

instance : Ring A.Carrier :=
  @Ring.ofMinimalAxioms _ ⟨A.add⟩ ⟨A.mul⟩ ⟨A.neg⟩ ⟨A.zero⟩ ⟨A.one⟩ A.add_assoc A.zero_add
    (fun a => (A.add_comm _ _).trans (A.add_neg a)) A.mul_assoc A.one_mul A.mul_one
    A.left_distrib A.right_distrib

def D (A : GDGA) : A.Carrier →+ A.Carrier :=
  .mk' A.d A.d_add
def I (A : GDGA) : A.Carrier →+ A.Carrier :=
  .mk' A.iota A.iota_add
def E (A : GDGA) : A.Carrier →+ A.Carrier :=
  .mk' A.eps A.eps_add

lemma dd (x : A.Carrier) : D A (D A x) = 0 := A.d_d x
lemma ii (x : A.Carrier) : I A (I A x) = 0 := A.iota_iota x
lemma dm (x y : A.Carrier) : D A (x*y) = D A x*y + E A x*D A y := A.d_leibniz x y
lemma im (x y : A.Carrier) : I A (x*y) = I A x*y + E A x*I A y := A.iota_leibniz x y
lemma e1 (A : GDGA) : E A 1 = 1 := A.eps_one
lemma d1 (A : GDGA) : D A 1 = 0 := by
  simpa [e1] using (dm (1 : A.Carrier) 1).symm
lemma i1 (A : GDGA) : I A 1 = 0 := by
  simpa [e1] using (im (1 : A.Carrier) 1).symm

lemma inv (x : A.Carrier) : IsInv A x ↔ D A (I A x) + I A (D A x) = 0 := Iff.rfl
lemma di {x : A.Carrier} (h : IsInv A x) : D A (I A x) = -I A (D A x) :=
  eq_neg_of_add_eq_zero_left h
lemma vd {x : A.Carrier} (h : IsInv A x) : IsInv A (D A x) := by
  simpa [inv, dd] using congrArg (D A) ((inv x).1 h)
lemma vi {x : A.Carrier} (h : IsInv A x) : IsInv A (I A x) := by
  simp [inv, ii, di h]
lemma vs {x y : A.Carrier} (h : IsInv A x) (g : IsInv A y) : IsInv A (x-y) := by
  simp [inv, di h, di g]
lemma bd {x : A.Carrier} (h : IsBasic A x) : IsBasic A (D A x) :=
  ⟨(by simpa [inv, show I A x = 0 from h.1] using (show IsInv A x from h.2) : I A (D A x) = 0), vd h.2⟩

lemma c0 (p : Poly A) : (cartanDiff A p).coeff 0 = D A (p.coeff 0) := rfl
lemma cs (p : Poly A) (n : ℕ) : (cartanDiff A p).coeff (n+1) =
    D A (p.coeff (n+1)) - I A (p.coeff n) := rfl
lemma van (p : Poly A) (n : ℕ) (h : p.deg ≤ n) : p.coeff n = 0 := p.vanish n h
lemma incl (w : A.Carrier) (n : ℕ) :
    (cartanIncl A w).coeff (n+1) = 0 := rfl
lemma incl0 (w : A.Carrier) : (cartanIncl A w).coeff 0 = w := rfl
lemma cv (p : Poly A) (h : IsInvPoly A p) : IsInvPoly A (cartanDiff A p) := by
  rintro (_|n)
  · exact vd (h 0)
  exact vs (vd (h _)) (vi (h _))
lemma cc (p : Poly A) (h : IsInvPoly A p) (n : ℕ) :
    (cartanDiff A (cartanDiff A p)).coeff n = 0 := by
  match n with
  | 0 => exact dd _
  | 1 => simp [cs, c0, dd, di (h 0)]
  | n+2 => simp [cs, dd, ii, di (h (n+1))]

variable {t : A.Carrier}
lemma et (h : IsConnection A t) : E A t = -t := h.1
lemma it (h : IsConnection A t) : I A t = 1 := h.2.1
lemma fi (h : IsConnection A t) : I A (D A t) = 0 := by
  simpa [inv, it h, d1] using (show IsInv A t from h.2.2)
lemma ef (h : IsConnection A t) : E A (D A t) = D A t := by
  rw [show E A (D A t) = -D A (E A t) from A.eps_d t, et h, map_neg, neg_neg]
lemma fc (h : IsConnection A t) (x : A.Carrier) : D A t*x = x*D A t :=
  A.even_comm _ _ (ef h)
lemma vt (h : IsConnection A t) {x : A.Carrier} (g : IsInv A x) : IsInv A (t*x) := by
  simp only [inv, dm, im, et h, it h, fi h, map_add, map_neg, di g, ef h, one_mul, zero_mul, zero_add, neg_mul, mul_neg]
  abel
lemma hb (h : IsConnection A t) {x : A.Carrier} (g : IsInv A x) : IsBasic A (horiz A t x) :=
  ⟨(by simp [im, it h, ii] : I A (x - t*I A x) = 0), vs g (vt h (vi g))⟩

open Finset
def T (t : A.Carrier) (p : Poly A) (m : ℕ) :=
  ∑ j ∈ range p.deg, p.coeff (m+j) * D A t ^ j

lemma dp (t : A.Carrier) (j : ℕ) : D A (D A t ^ j) = 0 := by
  induction j <;> simp [pow_succ, dm, d1, dd, *]
lemma ip (h : IsConnection A t) (j : ℕ) : I A (D A t ^ j) = 0 := by
  induction j <;> simp [pow_succ, im, i1, fi h, *]
lemma tv (h : IsConnection A t) {p : Poly A} (g : IsInvPoly A p) (m : ℕ) :
    IsInv A (T t p m) := by
  simp [inv, T, im, ip h, dm, dp, di (g _)]

lemma ts (t : A.Carrier) (p : Poly A) (m : ℕ) :
    T t p m = p.coeff m + T t p (m+1)*D A t := by
  have e := sum_range_succ' (fun j => p.coeff (m+j)*D A t ^ j) p.deg
  rw [sum_range_succ, van p (m+p.deg) (by omega), zero_mul, add_zero] at e
  unfold T
  rw [e, sum_mul, add_comm]
  simp [pow_succ, mul_assoc, Nat.add_assoc, Nat.add_comm 1]

lemma td (h : IsConnection A t) (p : Poly A) (m : ℕ) :
    T t (cartanDiff A p) (m+1) = D A (T t p (m+1)) - I A (T t p m) := by
  unfold T
  rw [show (cartanDiff A p).deg = p.deg+1 from rfl, sum_range_succ,
    van (cartanDiff A p) _ (by change p.deg+1 ≤ _; omega), zero_mul, add_zero]
  simp only [map_sum, dm, im, dp, ip h, mul_zero, add_zero, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [show m+1+j = m+j+1 by omega, cs, sub_mul]

lemma td0 (h : IsConnection A t) (p : Poly A) :
    T t (cartanDiff A p) 0 = D A (T t p 0) - I A (T t p 0)*D A t := by
  rw [ts t (cartanDiff A p), c0, td h, ts t p 0]
  simp [dm, dd, im, fi h, sub_mul, add_mul]
  abel

lemma sn (n : ℕ) (f : ℕ → A.Carrier) : sumNat A n f = ∑ j ∈ range n, f j := by
  induction n <;> simp [sumNat, sum_range_succ, *] <;> rfl
lemma pa (x : A.Carrier) (n : ℕ) : powA A x n = x^n := by
  induction n <;> simp [powA, pow_succ, *] <;> rfl
lemma rt (h : IsConnection A t) (p : Poly A) :
    cartanRetract A t p = T t p 0 - t*I A (T t p 0) := by
  unfold cartanRetract T
  rw [sn]
  simp only [map_sum, mul_sum, ← sum_sub_distrib, im, ip h, mul_zero, add_zero, Nat.zero_add]
  apply sum_congr rfl
  intro j _
  rw [pa]
  change (p.coeff j - t*I A (p.coeff j))*D A t ^ j = _
  rw [sub_mul, mul_assoc]
lemma kt (t : A.Carrier) (p : Poly A) (m : ℕ) :
    (cartanHomotopy A t p).coeff m = t*T t p (m+1) := by
  unfold cartanHomotopy T
  dsimp only
  split
  · rw [sn, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pa]
    exact mul_assoc ..
  · rw [sum_eq_zero (fun j _ => by rw [van p _ (by omega), zero_mul]), mul_zero]
    rfl

lemma chain (h : IsConnection A t) {p : Poly A} (g : IsInvPoly A p) :
    D A (cartanRetract A t p) = cartanRetract A t (cartanDiff A p) := by
  rw [rt h, rt h, td0 h]
  simp [dm, et h, di (tv h g 0), im, ii, fi h, fc h]
  abel

lemma hom (h : IsConnection A t) (p : Poly A) (m : ℕ) :
    (cartanDiff A (cartanHomotopy A t p)).coeff m +
    (cartanHomotopy A t (cartanDiff A p)).coeff m =
    (cartanIncl A (cartanRetract A t p)).coeff m - p.coeff m := by
  cases m with
  | zero =>
    rw [c0, kt, kt, incl0, rt h, show 1 = 0+1 from rfl, td h, dm, et h,
      neg_mul, fc h, mul_sub, ts t p 0]
    abel
  | succ m =>
    rw [cs, kt, kt, kt, td h, dm, im, et h, it h, one_mul, neg_mul, neg_mul,
      fc h, mul_sub, incl, ts t p (m+1)]
    abel


end OMA.Aux_mo_99687

open OMA.S_mo_99687 OMA.Aux_mo_99687 in
theorem OMA.solution : type_of% @OMA.S_mo_99687.main := by
  refine ⟨fun A => ⟨@vd A, @bd A, cv, cc⟩, ?_, ?_, ?_, ?_⟩
  · intro A w h
    have hw : I A w = 0 := h.1
    constructor
    · rintro (_|n)
      · exact h.2
      simp [incl, inv]
    · intro k
      change _ = (cartanIncl A (D A w)).coeff k
      match k with
      | 0 => rfl
      | 1 => simp [cs, incl, incl0, hw]
      | n+2 => simp [cs, incl]
  · intro A t h
    refine ⟨⟨fi h, vd h.2.2⟩, dd t, @hb _ _ h, ?_, @chain _ _ h, ?_, ?_, fun p _ => hom h p⟩
    · intro p g
      rw [rt h]
      exact hb h (tv h g 0)
    · intro w g
      have hw : I A w = 0 := g.1
      rw [rt h]
      simp [T, show (cartanIncl A w).deg = 1 from rfl, incl0, hw]
    · intro p g m
      rw [kt]
      exact vt h (tv h g _)
  · intro A hi hd
    have iz (x : A.Carrier) : I A x = 0 := hi x
    refine ⟨fun ⟨t, h⟩ => hd A.zero ((map_zero (D A)).trans ((iz t).symm.trans (it h))), ?_, ?_, ?_⟩
    · intro k
      simp [inv, iz]
    · have du (k : ℕ) : D A ((uPoly A).coeff k) = 0 := by
        change D A (if k = 1 then 1 else 0) = 0
        split <;> simp [d1]
      rintro (_|n)
      · exact du 0
      change _ = (0 : A.Carrier)
      rw [cs, du, iz, sub_zero]
    · intro w q _ _ e
      have eq := e 1
      change (1 : A.Carrier) = (0 : A.Carrier) + (cartanDiff A q).coeff (0+1) at eq
      rw [zero_add, cs, iz, sub_zero] at eq
      exact hd _ eq.symm
  · refine' ⟨.mk ℤ 0 1 (·+·) (-·) (·*·) id 0 0 .., _, _⟩ <;> intros <;> first | simp | ring
