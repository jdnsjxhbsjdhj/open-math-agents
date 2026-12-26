import OMAReductions.R_oeis_a239066_R1_H3_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Removing the interpolation table in A239066

Reduction oeis-a239066.R1.H3.R1.H2.R1 of oeis-a239066.R1.H3.R1.H2.
Credit: @kimihiro64. Uses the table of @lastguru-net in #290378,
the bound of @Air-crypto and the formulation of @gawydion.

Scale every row by all five differences of its nodes. This produces
an integer recurrence starting at 1, independent of the constant C.
The upper left input C and the final corner 1 force C to be the
quotient of the accumulated product by the last computed entry.
-/

namespace OMA.R_oeis_a239066_R1_H3_R1_H2_R1

open Finset

/-- A fraction-free row update. The five entries may have repeated
nodes within a row or within a column. Only cross differences matter. -/
lemma update (N : ℤ) (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (A B : ℕ → ℤ)
    (p q r d e : ℤ)
    (prev : t.1 ≠ 0 ∧
    N*t.2.1 = t.1*A 1 ∧
    N*t.2.2.1 = t.1*A 2 ∧
    N*t.2.2.2.1 = t.1*A 3 ∧
    N*t.2.2.2.2.1 = t.1*A 4 ∧
    N*t.2.2.2.2.2 = t.1*A 5)
    (nz : p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0)
    (a : p*B 1 = A 1)
    (b : q*B 2 = A 2 - B 1)
    (c : r*B 3 = A 3 - B 2)
    (f : d*B 4 = A 4 - B 3)
    (g : e*B 5 = A 5 - B 4) :
    let u : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
      let h := t.2.1
      let j := p*t.2.2.1-h
      let k := p*q*t.2.2.2.1-j
      let l := p*q*r*t.2.2.2.2.1-k
      (t.1*p*q*r*d*e,h*q*r*d*e,j*r*d*e,k*d*e,l*e,p*q*r*d*t.2.2.2.2.2-l)
    u.1 ≠ 0 ∧
    N*u.2.1 = u.1*B 1 ∧
    N*u.2.2.1 = u.1*B 2 ∧
    N*u.2.2.2.1 = u.1*B 3 ∧
    N*u.2.2.2.2.1 = u.1*B 4 ∧
    N*u.2.2.2.2.2 = u.1*B 5 := by
  obtain ⟨ne,h1,h2,h3,h4,h5⟩ := prev
  obtain ⟨np,nq,nr,nd,ne'⟩ := nz
  have U : N*t.2.1 = t.1*p*B 1 := by rw [mul_assoc, a, h1]
  have V : N*(p*t.2.2.1-t.2.1) = t.1*p*q*B 2 := by
    linear_combination p*h2 - U - t.1*p*b
  have W : N*(p*q*t.2.2.2.1-(p*t.2.2.1-t.2.1)) = t.1*p*q*r*B 3 := by
    linear_combination p*q*h3 - V - t.1*p*q*c
  have X : N*(p*q*r*t.2.2.2.2.1-(p*q*t.2.2.2.1-(p*t.2.2.1-t.2.1))) = t.1*p*q*r*d*B 4 := by
    linear_combination p*q*r*h4 - W - t.1*p*q*r*f
  dsimp only
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ne np) nq) nr) nd) ne',
    ?_,?_,?_,?_,?_⟩
  · linear_combination q*r*d*e*U
  · linear_combination r*d*e*V
  · linear_combination d*e*W
  · linear_combination e*X
  · linear_combination p*q*r*d*h5 - X - t.1*p*q*r*d*g

lemma five {α : Type} (step : α → ℕ → α) (ok : ℕ → α → Prop)
    (x y s i : ℕ) (init : α)
    (start : ok 0 init)
    (adv : ∀ (r : ℕ) (hr : r < 5), ∀ t, ok r t →
      ok (r+1) (step t ((![0,x,y,s,i] : Fin 5 → ℕ) ⟨r,hr⟩))) :
    ok 5 (([0,x,y,s,i] : List ℕ).foldl step init) := by
  simpa [List.foldl] using adv 4 (by decide) _ (adv 3 (by decide) _ (adv 2 (by decide) _
    (adv 1 (by decide) _ (adv 0 (by decide) _ start))))

set_option maxHeartbeats 1000000 in
lemma normalized (L C a b x y w z s i : ℕ)
    (T : ℕ → ℕ → ℤ) (t0 : ∀ j, T j 0 = 0) (t1 : T 0 1 = C)
    (t2 : ∀ j, 2 ≤ j → j ≤ 5 → T 0 j = 0)
    (grid : ∀ (r c : ℕ) (hr : r < 5) (hc : c < 5),
      (((![a,b,w,z,L] : Fin 5 → ℕ) ⟨c,hc⟩ : ℤ) - (![0,x,y,s,i] : Fin 5 → ℕ) ⟨r,hr⟩) *
        T (r+1) (c+1) = T r (c+1) - T (r+1) c)
    (top : T 5 5 = 1)
    (ord : 0 < a ∧ a ≤ b ∧ b < x ∧ x ≤ y ∧ y < w ∧ w ≤ z ∧ z < s ∧ s ≤ i ∧ i < L) :
    let step := fun (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (u : ℕ) =>
      let p := (a:ℤ)-u
      let q := (b:ℤ)-u
      let r := (w:ℤ)-u
      let d := (z:ℤ)-u
      let e := (L:ℤ)-u
      let h := t.2.1
      let j := p*t.2.2.1-h
      let k := p*q*t.2.2.2.1-j
      let l := p*q*r*t.2.2.2.2.1-k
      (t.1*p*q*r*d*e,h*q*r*d*e,j*r*d*e,k*d*e,l*e,p*q*r*d*t.2.2.2.2.2-l)
    let A := ([0,x,y,s,i] : List ℕ).foldl step (1,1,0,0,0,0)
    let D := A.2.2.2.2.2
    let P := fun t : ℤ =>
      T 5 1 + (t-a)*(T 5 2 + (t-b)*(T 5 3 + (t-w)*(T 5 4 + (t-z))))
    let F := fun t : ℤ =>
      A.2.1 + (t-a)*(A.2.2.1 + (t-b)*(A.2.2.2.1 + (t-w)*(A.2.2.2.2.1 + (t-z)*A.2.2.2.2.2)))
    D ≠ 0 ∧ (C:ℤ)*D = A.1 ∧ (A.1/D).toNat = C ∧
      ∀ t, P t = 0 → F t = 0 := by
  intro step A D P F
  let ok := fun (r : ℕ) (u : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) =>
    u.1 ≠ 0 ∧
    (C:ℤ)*u.2.1 = u.1*(T r) 1 ∧
    (C:ℤ)*u.2.2.1 = u.1*(T r) 2 ∧
    (C:ℤ)*u.2.2.2.1 = u.1*(T r) 3 ∧
    (C:ℤ)*u.2.2.2.2.1 = u.1*(T r) 4 ∧
    (C:ℤ)*u.2.2.2.2.2 = u.1*(T r) 5
  have start : ok 0 (1,1,0,0,0,0) := by
    simp [ok,t1,t2 2 (by decide) (by decide),t2 3 (by decide) (by decide),
      t2 4 (by decide) (by decide), t2 5 (by decide) (by decide)]
  have adv (r : ℕ) (hr : r < 5) (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (good : ok r t) :
      ok (r+1) (step t ((![0,x,y,s,i] : Fin 5 → ℕ) ⟨r,hr⟩)) := by
    let u := (![0,x,y,s,i] : Fin 5 → ℕ) ⟨r,hr⟩
    have sep : u = 0 ∨ u = x ∨ u = y ∨ u = s ∨ u = i := by
      unfold u
      interval_cases r <;> simp
    have e := grid r 0 hr (by decide)
    rw [t0,sub_zero] at e
    exact update C t (T r) (T (r+1)) ((a:ℤ)-u) ((b:ℤ)-u) ((w:ℤ)-u) ((z:ℤ)-u) ((L:ℤ)-u)
      good (by omega) (by simpa [u] using e) (by simpa [u] using grid r 1 hr (by decide)) (by simpa [u] using grid r 2 hr (by decide))
      (by simpa [u] using grid r 3 hr (by decide)) (by simpa [u] using grid r 4 hr (by decide))
  have done : ok 5 A := five step ok x y s i _ start adv
  obtain ⟨ne,h1,h2,h3,h4,h5⟩ := done
  rw [top,mul_one] at h5
  change (C:ℤ)*D = A.1 at h5
  have dn : D ≠ 0 := by
    intro dz
    rw [dz,mul_zero] at h5
    exact ne h5.symm
  refine ⟨dn,h5,?_,?_⟩
  · rw [Int.ediv_eq_of_eq_mul_left dn h5.symm]
    simp
  intro t ht
  have eq : (C:ℤ)*F t = A.1*P t := by
    unfold F P
    unfold D at h5
    linear_combination h1 + (t-a)*h2 + (t-a)*(t-b)*h3 + (t-a)*(t-b)*(t-w)*h4 +
      (t-a)*(t-b)*(t-w)*(t-z)*h5
  rw [ht,mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (fun h => ne (by rw [← h5,h,zero_mul]))

lemma compose {M A B C r s : ℤ} (h : M ∣ A-r*B) (k : M ∣ B-s*C) :
    M ∣ A-r*s*C := by
  rw [show A-r*s*C = (A-r*B) + r*(B-s*C) by ring]
  exact dvd_add h (dvd_mul_of_dvd_right k _)

/- The table yields a polynomial congruence at every integer. It gives
ten divisibility tests before the search for the two interior zeros. -/
set_option maxHeartbeats 800000 in
lemma identity (L C a b x y w z s i : ℕ)
    (T : ℕ → ℕ → ℤ) (t0 : ∀ j, T j 0 = 0) (t1 : T 0 1 = C)
    (t2 : ∀ j, 2 ≤ j → j ≤ 5 → T 0 j = 0)
    (grid : ∀ (r c : ℕ) (hr : r < 5) (hc : c < 5),
      (((![a,b,w,z,L] : Fin 5 → ℕ) ⟨c,hc⟩ : ℤ) - (![0,x,y,s,i] : Fin 5 → ℕ) ⟨r,hr⟩) *
        T (r+1) (c+1) = T r (c+1) - T (r+1) c)
    (top : T 5 5 = 1) :
    let P := fun t : ℤ =>
      T 5 1 + (t-a)*(T 5 2 + (t-b)*(T 5 3 + (t-w)*(T 5 4 + (t-z))))
    let U := fun t : ℤ => t*(t-x)*(t-y)*(t-s)*(t-i)
    let V := fun t : ℤ => (t-a)*(t-b)*(t-w)*(t-z)*(t-L)
    ∀ t, V t ∣ (C:ℤ) - U t * P t := by
  intro P U V t
  let h (j : ℕ) := T j 1 + (t-a)*(T j 2 + (t-b)*(T j 3 +
      (t-w)*(T j 4 + (t-z)*T j 5)))
  have row (j : ℕ) (hj : j < 5) :
      V t ∣ h j - (t - (![0,x,y,s,i] : Fin 5 → ℕ) ⟨j,hj⟩) * h (j+1) := by
    have a1 := grid j 0 hj (by decide)
    have a2 := grid j 1 hj (by decide)
    have a3 := grid j 2 hj (by decide)
    have a4 := grid j 3 hj (by decide)
    have a5 := grid j 4 hj (by decide)
    simp [t0] at a1 a2 a3 a4 a5
    refine ⟨-T (j+1) 5,?_⟩
    unfold h V
    linear_combination -a1 - (t-a)*a2 - (t-a)*(t-b)*a3 -
      (t-a)*(t-b)*(t-w)*a4 - (t-a)*(t-b)*(t-w)*(t-z)*a5
  have a0 : V t ∣ h 0 - t*h 1 := by simpa using row 0 (by decide)
  have ax : V t ∣ h 1 - (t-x)*h 2 := by simpa using row 1 (by decide)
  have ay : V t ∣ h 2 - (t-y)*h 3 := by simpa using row 2 (by decide)
  have ar : V t ∣ h 3 - (t-s)*h 4 := by simpa using row 3 (by decide)
  have ai : V t ∣ h 4 - (t-i)*h 5 := by simpa using row 4 (by decide)
  have q := compose (compose (compose (compose a0 ax) ay) ar) ai
  have zero : h 0 = C := by
    simp [h,t1,t2 2 (by decide) (by decide),t2 3 (by decide) (by decide),
      t2 4 (by decide) (by decide), t2 5 (by decide) (by decide)]
  have last : h 5 = P t := by simp [h,P,top]
  rw [zero,last] at q
  exact q

lemma filters (L C a b x y w z s i : ℕ) (P : ℤ → ℤ) :
    let U := fun t : ℤ => t*(t-x)*(t-y)*(t-s)*(t-i)
    let V := fun t : ℤ => (t-a)*(t-b)*(t-w)*(t-z)*(t-L)
    (∀ t, V t ∣ (C:ℤ) - U t * P t) →
    (∀ t ∈ ([0,x,y,s,i] : List ℕ), V t ∣ (C:ℤ)) ∧
    (∀ t ∈ ([a,b,w,z,L] : List ℕ), U t ∣ (C:ℤ)) ∧
    ∀ t : ℤ, P t = 0 → V t ∣ (C:ℤ) := by
  intro U V h
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have eq : U t = 0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> simp [U]
    simpa only [eq,zero_mul,sub_zero] using h t
  · intro t ht
    have eq : V t = 0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> simp [V]
    have rel := h t
    rw [eq,zero_dvd_iff,sub_eq_zero] at rel
    exact ⟨P t,rel⟩
  · intro t ht
    simpa only [ht,mul_zero,sub_zero] using h t

/-- At least one pair of equal nodes. -/
def H1 : Prop :=
  ∀ L a b x y w z s i : ℕ,
    (a = b ∨ x = y ∨ w = z ∨ s = i) →
    let step := fun (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (u : ℕ) =>
      let p := (a:ℤ)-u
      let q := (b:ℤ)-u
      let r := (w:ℤ)-u
      let d := (z:ℤ)-u
      let e := (L:ℤ)-u
      let h := t.2.1
      let j := p*t.2.2.1-h
      let k := p*q*t.2.2.2.1-j
      let l := p*q*r*t.2.2.2.2.1-k
      (t.1*p*q*r*d*e,h*q*r*d*e,j*r*d*e,k*d*e,l*e,p*q*r*d*t.2.2.2.2.2-l)
    let A := ([0,x,y,s,i] : List ℕ).foldl step (1,1,0,0,0,0)
    let D := A.2.2.2.2.2
    let C := (A.1 / D).toNat
    let good := fun L C a b x y : ℕ =>
      let r := (x-a)*(x-b)
      0 < a ∧ a ≤ b ∧ b < x ∧ x ≤ y ∧
      r*(7*r)^7 ≤ (7*r+x*(2*x-a-b))^7*(a*b) ∧
      a*b*L^7 ≤ r*(L-x)^7 ∧
      a*b*L^7 ≤ (y-a)*(y-b)*(L-y)^7 ∧
      a*b*L*(y+1)^6 ≤ C ∧
      a*(x-a)*(y-a)*(L-a)^6 ≤ b*(x-b)*(y-b)*(L-b)^6
    L ≤ 197 → 0 < C → 605404800 ∣ C → 65536*C ≤ L^9 →
    good L C a b x y → good L C (L-i) (L-s) (L-z) (L-w) →
    y+5 ≤ w → w ≤ z → z < s → s ≤ i → i < L →
    D ≠ 0 → (C:ℤ)*D = A.1 →
    let U := fun t : ℤ => t*(t-x)*(t-y)*(t-s)*(t-i)
    let V := fun t : ℤ => (t-a)*(t-b)*(t-w)*(t-z)*(t-L)
    (∀ t ∈ ([0,x,y,s,i] : List ℕ), V t ∣ (C:ℤ)) →
    (∀ t ∈ ([a,b,w,z,L] : List ℕ), U t ∣ (C:ℤ)) →
    let F := fun t : ℤ =>
      A.2.1 + (t-a)*(A.2.2.1 + (t-b)*(A.2.2.2.1 + (t-w)*(A.2.2.2.2.1 + (t-z)*A.2.2.2.2.2)))
    ((Ioo y w).filter fun t : ℕ => V t ∣ (C:ℤ) ∧ F t = 0).card ≤ 1

/-- All ten nodes are distinct. -/
def H2 : Prop :=
  ∀ L a b x y w z s i : ℕ,
    (a < b ∧ x < y ∧ w < z ∧ s < i) →
    let step := fun (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (u : ℕ) =>
      let p := (a:ℤ)-u
      let q := (b:ℤ)-u
      let r := (w:ℤ)-u
      let d := (z:ℤ)-u
      let e := (L:ℤ)-u
      let h := t.2.1
      let j := p*t.2.2.1-h
      let k := p*q*t.2.2.2.1-j
      let l := p*q*r*t.2.2.2.2.1-k
      (t.1*p*q*r*d*e,h*q*r*d*e,j*r*d*e,k*d*e,l*e,p*q*r*d*t.2.2.2.2.2-l)
    let A := ([0,x,y,s,i] : List ℕ).foldl step (1,1,0,0,0,0)
    let D := A.2.2.2.2.2
    let C := (A.1 / D).toNat
    let good := fun L C a b x y : ℕ =>
      let r := (x-a)*(x-b)
      0 < a ∧ a ≤ b ∧ b < x ∧ x ≤ y ∧
      r*(7*r)^7 ≤ (7*r+x*(2*x-a-b))^7*(a*b) ∧
      a*b*L^7 ≤ r*(L-x)^7 ∧
      a*b*L^7 ≤ (y-a)*(y-b)*(L-y)^7 ∧
      a*b*L*(y+1)^6 ≤ C ∧
      a*(x-a)*(y-a)*(L-a)^6 ≤ b*(x-b)*(y-b)*(L-b)^6
    L ≤ 197 → 0 < C → 605404800 ∣ C → 65536*C ≤ L^9 →
    good L C a b x y → good L C (L-i) (L-s) (L-z) (L-w) →
    y+5 ≤ w → w ≤ z → z < s → s ≤ i → i < L →
    D ≠ 0 → (C:ℤ)*D = A.1 →
    let U := fun t : ℤ => t*(t-x)*(t-y)*(t-s)*(t-i)
    let V := fun t : ℤ => (t-a)*(t-b)*(t-w)*(t-z)*(t-L)
    (∀ t ∈ ([0,x,y,s,i] : List ℕ), V t ∣ (C:ℤ)) →
    (∀ t ∈ ([a,b,w,z,L] : List ℕ), U t ∣ (C:ℤ)) →
    let F := fun t : ℤ =>
      A.2.1 + (t-a)*(A.2.2.1 + (t-b)*(A.2.2.2.1 + (t-w)*(A.2.2.2.2.1 + (t-z)*A.2.2.2.2.2)))
    ((Ioo y w).filter fun t : ℕ => V t ∣ (C:ℤ) ∧ F t = 0).card ≤ 1

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a239066_R1_H3_R1.H2 := by
  intro h1 h2 L C a b x y w z s i good hL pos dv cap left right gap wz zs si il
    U0 V0 T h0 hc ht grid top P u v yu uv vw pu pv
  have ord : 0 < a ∧ a ≤ b ∧ b < x ∧ x ≤ y ∧ y < w ∧ w ≤ z ∧ z < s ∧ s ≤ i ∧ i < L :=
    ⟨left.1,left.2.1,left.2.2.1,left.2.2.2.1,by omega,wz,zs,si,il⟩
  have h := normalized L C a b x y w z s i T h0 hc ht grid top ord
  have rel := identity L C a b x y w z s i T h0 hc ht grid top
  let step := fun (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (u : ℕ) =>
    let p := (a:ℤ)-u
    let q := (b:ℤ)-u
    let r := (w:ℤ)-u
    let d := (z:ℤ)-u
    let e := (L:ℤ)-u
    let h := t.2.1
    let j := p*t.2.2.1-h
    let k := p*q*t.2.2.2.1-j
    let l := p*q*r*t.2.2.2.2.1-k
    (t.1*p*q*r*d*e,h*q*r*d*e,j*r*d*e,k*d*e,l*e,p*q*r*d*t.2.2.2.2.2-l)
  let A := ([0,x,y,s,i] : List ℕ).foldl step (1,1,0,0,0,0)
  let D := A.2.2.2.2.2
  let F := fun t : ℤ =>
    A.2.1 + (t-a)*(A.2.2.1 + (t-b)*(A.2.2.2.1 + (t-w)*(A.2.2.2.2.1 + (t-z)*A.2.2.2.2.2)))
  let U := fun t : ℤ => t*(t-x)*(t-y)*(t-s)*(t-i)
  let V := fun t : ℤ => (t-a)*(t-b)*(t-w)*(t-z)*(t-L)
  change D ≠ 0 ∧ (C:ℤ)*D = A.1 ∧ (A.1/D).toNat = C ∧ ∀ t, P t = 0 → F t = 0 at h
  obtain ⟨dn,mul,recover,zero⟩ := h
  obtain ⟨ru,rv,atroot⟩ := filters L C a b x y w z s i P rel
  let R := (Ioo y w).filter fun t : ℕ => V t ∣ (C:ℤ) ∧ F t = 0
  have finish (X : ℕ) (eq : X = C) (hh : L ≤ 197 → 0 < X → 605404800 ∣ X → 65536*X ≤ L^9 →
      good L X a b x y → good L X (L-i) (L-s) (L-z) (L-w) →
      y+5 ≤ w → w ≤ z → z < s → s ≤ i → i < L →
      D ≠ 0 → (X:ℤ)*D = A.1 →
      (∀ t ∈ ([0,x,y,s,i] : List ℕ), V t ∣ (X:ℤ)) →
      (∀ t ∈ ([a,b,w,z,L] : List ℕ), U t ∣ (X:ℤ)) →
      ((Ioo y w).filter fun t : ℕ => V t ∣ (X:ℤ) ∧ F t = 0).card ≤ 1) :
      R.card ≤ 1 := by
    subst X
    exact hh hL pos dv cap left right gap wz zs si il dn mul ru rv
  have bound : R.card ≤ 1 := by
    by_cases rep : a = b ∨ x = y ∨ w = z ∨ s = i
    · exact finish _ recover (h1 L a b x y w z s i rep)
    · have strict : a < b ∧ x < y ∧ w < z ∧ s < i := by omega
      exact finish _ recover (h2 L a b x y w z s i strict)
  exact uv.ne (card_le_one.mp bound u
    (mem_filter.mpr ⟨mem_Ioo.mpr ⟨yu,uv.trans vw⟩,atroot u pu,zero u pu⟩) v
    (mem_filter.mpr ⟨mem_Ioo.mpr ⟨yu.trans uv,vw⟩,atroot v pv,zero v pv⟩))

end OMA.R_oeis_a239066_R1_H3_R1_H2_R1
