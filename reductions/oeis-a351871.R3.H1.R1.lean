import OMAReductions.R_oeis_a351871_R3

-- Reduction oeis-a351871.R3.H1.R1 of step oeis-a351871.R3.H1
-- Credit: @cngilliland

/-!
# Reconstructing one missing gcd and the starting pair

Write d for the first gcd. A word of n subsequent gcds gives an affine
map (y,z) ↦ ((a*y+b*z+c)/q, (r*y+s*z+t)/q). The word does not contain
d. On a return the two outputs must be x and y, with d*z=x+y+d².
When s*c differs from b*t, the possible d are divisors of the absolute
difference. When they coincide, the ratio x/y is determined, and the
gcd normalization gives at most one d. Both tests reconstruct the
starting values before checking the word against the real trajectory.
-/

namespace OMA.R_oeis_a351871_R3_H1_R1

open OMA.S_oeis_a351871

theorem scaled_gcd (x y k l : Nat) (h : k*x=l*y) :
    k*Nat.gcd x y = Nat.gcd k l*y := by
  rw [← Nat.gcd_mul_left, h, Nat.gcd_mul_right, Nat.gcd_comm l k]

theorem fixed_pair (x y l m u r e v : Nat)
    (hv : 0 < v) (hm : 0 < m)
    (xx : l*x=m*y+u) (yy : r*y=e*x+v) :
    let w := l*r-m*e
    0 < w ∧ x=(r*u+m*v)/w ∧ y=(l*v+e*u)/w := by
  have h1 : (l*r)*x = (m*e)*x + (r*u+m*v) := by
    have p := congrArg (fun a => r*a) xx
    have q := congrArg (fun a => m*a) yy
    grind only
  have h2 : (l*r)*y = (m*e)*y + (l*v+e*u) := by
    have p := congrArg (fun a => l*a) yy
    have q := congrArg (fun a => e*a) xx
    grind only
  have hp : m*e < l*r := by
    have mv := Nat.mul_pos hm hv
    by_cases h : l*r ≤ m*e
    · have g := Nat.mul_le_mul_right x h
      omega
    · omega
  have hw : 0 < l*r-m*e := by omega
  refine ⟨hw, Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt hw) ?_,
    Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt hw) ?_⟩
  · rw [Nat.sub_mul, h1]
    omega
  · rw [Nat.sub_mul, h2]
    omega

theorem affine_tail (y z n : Nat) (hy : 0 < y) (hz : 0 < z) :
    let g := fun i => Nat.gcd (st y z i).1 (st y z i).2
    let (q,a,b,c,r,s,t) := Nat.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat × Nat)
      (1,1,0,0,0,1,0) (fun i m =>
        let (q,a,b,c,r,s,t) := m
        let v := g i
        (q*v, r*v, s*v, t*v, a+r, b+s, c+t+q*v*v)) n
    0 < q ∧ 0 < (st y z n).1 ∧ 0 < (st y z n).2 ∧
    0 < s ∧ (0 < n → 0 < b ∧ 0 < t) ∧
    q*(st y z n).1 = a*y+b*z+c ∧ q*(st y z n).2 = r*y+s*z+t := by
  let g := fun i => Nat.gcd (st y z i).1 (st y z i).2
  let m := fun n => Nat.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat × Nat)
      (1,1,0,0,0,1,0) (fun i m =>
        let (q,a,b,c,r,s,t) := m
        let v := g i
        (q*v, r*v, s*v, t*v, a+r, b+s, c+t+q*v*v)) n
  induction n with
  | zero => simp [st, hy, hz]
  | succ n ih =>
    obtain ⟨q,a,b,c,r,s,t,eq⟩ : ∃ q a b c r s t, m n = (q,a,b,c,r,s,t) := by
      obtain ⟨q,a,b,c,r,s,t⟩ := m n
      exact ⟨q,a,b,c,r,s,t,rfl⟩
    dsimp only [g, m] at eq
    simp only [eq] at ih ⊢
    obtain ⟨pq,px,py,ps,_,ex,ey⟩ := ih
    let X := (st y z n).1
    let Y := (st y z n).2
    have pg : 0 < g n := Nat.gcd_pos_of_pos_left _ px
    have den : g n * ((X+Y)/g n) = X+Y :=
      Nat.mul_div_cancel' (Nat.dvd_add (Nat.gcd_dvd_left X Y) (Nat.gcd_dvd_right X Y))
    change 0 < q*g n ∧ 0 < Y ∧ 0 < g n + (X+Y)/g n ∧ 0 < b+s ∧
      (0 < n+1 → 0 < s*g n ∧ 0 < c+t+q*g n*g n) ∧
      q*g n*Y = r*g n*y+s*g n*z+t*g n ∧
      q*g n*(g n+(X+Y)/g n) = (a+r)*y+(b+s)*z+(c+t+q*g n*g n)
    change q*X = _ at ex
    change q*Y = _ at ey
    have pos := Nat.mul_pos pq pg
    have pos' := Nat.mul_pos pos pg
    refine ⟨pos,py,Nat.add_pos_left pg _,by omega,fun _ => ⟨Nat.mul_pos ps pg, by omega⟩,?_,?_⟩
    · rw [Nat.mul_right_comm, ey]
      grind only
    · rw [Nat.mul_assoc, Nat.mul_add, den]
      grind only

theorem ratio_case (x y d q a b r s t : Nat)
    (hd : 0 < d) (hq : 0 < q) (hs : 0 < s) (ht : 0 < t)
    (gd : Nat.gcd x y = d)
    (rel : s*q*x+b*r*y=(s*a+b*q)*y)
    (row : d*q*y=(d*r+s)*y+s*x+(s*d*d+d*t)) :
    let k := s*q
    let l := s*a+b*q-b*r
    let j := Nat.gcd k l
    let v := (s*(k+l)+t*j)/(q*k-(r*k+s*j))
    d=v ∧ x=l*v/j ∧ y=k*v/j := by
  intro k l j v
  have pk : 0 < k := Nat.mul_pos hs hq
  have pj : 0 < j := Nat.gcd_pos_of_pos_left _ pk
  have kl : k*x=l*y := by
    unfold k l
    rw [Nat.sub_mul, ← rel]
    omega
  have u : k*d=j*y := by rw [← gd]; exact scaled_gcd x y k l kl
  have w : l*d=j*x := by
    rw [← gd, Nat.gcd_comm x y, scaled_gcd y x l k kl.symm, Nat.gcd_comm l k]
  have lin : q*k*d = (r*k+s*j)*d + (s*(k+l)+t*j) := by
    apply Nat.eq_of_mul_eq_mul_left hd
    have rw1 := congrArg (fun z => j*z) row
    calc
      _ = d*q*(k*d) := by grind only
      _ = (d*r+s)*(k*d)+s*(l*d)+(s*d*d+d*t)*j := by
        rw [u,w]
        grind only
      _ = _ := by grind only
  have vv : d=v := by
    have hi : r*k+s*j < q*k := by
      have p := Nat.mul_pos ht pj
      by_cases hh : q*k ≤ r*k+s*j
      · have n := Nat.mul_le_mul_right d hh
        omega
      · omega
    apply Nat.eq_div_of_mul_eq_right (show q*k-(r*k+s*j) ≠ 0 by omega)
    rw [Nat.sub_mul, lin]
    omega
  rw [← vv]
  exact ⟨rfl, Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt pj) w.symm,
    Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt pj) u.symm⟩

theorem divisor_case (x y d q a b r s c t : Nat)
    (gd : Nat.gcd x y = d)
    (rel : s*q*x+b*r*y+b*t=(s*a+b*q)*y+s*c) :
    d ∣ (s*c-b*t)+(b*t-s*c) := by
  have dx : d ∣ x := gd ▸ Nat.gcd_dvd_left x y
  have dy : d ∣ y := gd ▸ Nat.gcd_dvd_right x y
  have p := Nat.dvd_add (Nat.dvd_mul_left_of_dvd dx (s*q)) (Nat.dvd_mul_left_of_dvd dy (b*r))
  have q' := Nat.dvd_mul_left_of_dvd dy (s*a+b*q)
  rw [show s*c-b*t = (s*q*x+b*r*y)-(s*a+b*q)*y by omega,
      show b*t-s*c = (s*a+b*q)*y-(s*q*x+b*r*y) by omega]
  exact Nat.dvd_add (Nat.dvd_sub p q') (Nat.dvd_sub q' p)


theorem step_limit (x y B i : Nat) (hx : 0 < x) (hy : 0 < y)
    (xb : x ≤ B) (yb : y ≤ B) :
    let (a,b) := st x y i
    0 < a ∧ 0 < b ∧ a ≤ B*3^i ∧ b ≤ B*3^i := by
  induction i with
  | zero => simpa [st] using And.intro hx (And.intro hy (And.intro xb yb))
  | succ i ih =>
    simp only [st, Nat.pow_succ, ← Nat.mul_assoc]
    let a := (st x y i).1
    let b := (st x y i).2
    have h : 0 < a ∧ 0 < b ∧ a ≤ B*3^i ∧ b ≤ B*3^i := ih
    have pos := Nat.gcd_pos_of_pos_left b h.1
    have ub := Nat.le_of_dvd h.1 (Nat.gcd_dvd_left a b)
    have dv := Nat.div_le_self (a+b) (a.gcd b)
    refine ⟨h.2.1,Nat.add_pos_left pos _,by omega,?_⟩
    change a.gcd b+(a+b)/(a.gcd b) ≤ B*3^i*3
    omega

theorem restart (x y n : Nat) :
    st y (Nat.gcd x y + (x+y)/Nat.gcd x y) n = st x y (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [st, ih]

theorem reconstruct (x y d q a b r s c t : Nat)
    (hd : 0 < d) (hb : 0 < b) (ht : 0 < t)
    (row1 : d*q*x=b*x+(d*a+b)*y+(b*d*d+d*c))
    (row2 : d*q*y=(d*r+s)*y+s*x+(s*d*d+d*t)) :
    let l := d*q-b
    let m := d*a+b
    let h := d*q-(d*r+s)
    let u := b*d*d+d*c
    let v := s*d*d+d*t
    let w := l*h-m*s
    0 < w ∧ x=(h*u+m*v)/w ∧ y=(l*v+s*u)/w := by
  intro l m h u v w
  have xx : l*x=m*y+u := by
    unfold l m u
    rw [Nat.sub_mul, row1]
    omega
  have yy : h*y=s*x+v := by
    unfold h v
    rw [Nat.sub_mul, row2]
    omega
  exact fixed_pair x y l m u h s v (Nat.add_pos_right _ (Nat.mul_pos hd ht))
    (by unfold m; omega) xx yy

theorem equations (x y z d q a b r s c t : Nat)
    (first : d*z=d*d+x+y)
    (xx : q*x=a*y+b*z+c) (yy : q*y=r*y+s*z+t) :
    d*q*x=b*x+(d*a+b)*y+(b*d*d+d*c) ∧
    d*q*y=(d*r+s)*y+s*x+(s*d*d+d*t) ∧
    s*q*x+b*r*y+b*t=(s*a+b*q)*y+s*c := by
  have u := congrArg (fun k => b*k) first
  have v := congrArg (fun k => s*k) first
  simp only [Nat.mul_assoc d q, Nat.mul_assoc s q, xx, yy]
  grind only

/-- Nonzero minor. Each positive divisor produces at most one pair. -/
def H1 : Prop :=
  ∀ n : Nat, 0 < n → ∀ g : Nat → Nat,
    (∀ i < n, 0 < g i ∧ g i ≤ 256^(2^(n+1)*3)*3^(i+1)) →
    let (q,a,b,c,r,s,t) := Nat.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat × Nat)
      (1,1,0,0,0,1,0) (fun i m =>
        let (q,a,b,c,r,s,t) := m
        let v := g i
        (q*v, r*v, s*v, t*v, a+r, b+s, c+t+q*v*v)) n
    s*c ≠ b*t → ∀ d : Nat, 0 < d → d ∣ (s*c-b*t)+(b*t-s*c) →
    let l := d*q-b
    let m := d*a+b
    let h := d*q-(d*r+s)
    let u := b*d*d+d*c
    let v := s*d*d+d*t
    let w := l*h-m*s
    let x := (h*u+m*v)/w
    let y := (l*v+s*u)/w
    0 < w → x ≤ 256^(2^(n+1)*3) → y ≤ x → Odd x → Odd y → Nat.gcd x y = d →
    (∀ i < n, g i = Nat.gcd (st x y (i+1)).1 (st x y (i+1)).2) →
    st x y (n+1) ≠ (x,y)

/-- Zero minor. The word gives just one candidate, with no divisor search. -/
def H2 : Prop :=
  ∀ n : Nat, 0 < n → ∀ g : Nat → Nat,
    (∀ i < n, 0 < g i ∧ g i ≤ 256^(2^(n+1)*3)*3^(i+1)) →
    let (q,a,b,c,r,s,t) := Nat.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat × Nat)
      (1,1,0,0,0,1,0) (fun i m =>
        let (q,a,b,c,r,s,t) := m
        let v := g i
        (q*v, r*v, s*v, t*v, a+r, b+s, c+t+q*v*v)) n
    s*c = b*t →
    let k := s*q
    let l := s*a+b*q-b*r
    let j := Nat.gcd k l
    let d := (s*(k+l)+t*j)/(q*k-(r*k+s*j))
    let x := l*d/j
    let y := k*d/j
    0 < d → x ≤ 256^(2^(n+1)*3) → y ≤ x → Odd x → Odd y → Nat.gcd x y = d →
    (∀ i < n, g i = Nat.gcd (st x y (i+1)).1 (st x y (i+1)).2) →
    st x y (n+1) ≠ (x,y)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_oeis_a351871_R3.H1 := by
  intro one two p hp x xb y yx ox oy close
  have hx : 0 < x := by obtain ⟨k,hk⟩ := ox; omega
  have hy : 0 < y := by obtain ⟨k,hk⟩ := oy; omega
  cases p with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by
      cases n with
      | zero =>
        have e : y=x := congrArg Prod.fst close
        subst y
        have bad : Nat.gcd x x + (x+x)/Nat.gcd x x = x := congrArg Prod.snd close
        rw [Nat.gcd_self, ← Nat.two_mul, Nat.mul_div_cancel _ hx] at bad
        omega
      | succ n => omega
    let d := Nat.gcd x y
    let z := d+(x+y)/d
    have hd : 0 < d := Nat.gcd_pos_of_pos_left y hx
    have hz : 0 < z := Nat.add_pos_left hd _
    have first : d*z=d*d+x+y := by
      have dv : d ∣ x+y := Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
      unfold z
      rw [Nat.mul_add, Nat.mul_div_cancel' dv, Nat.add_assoc]
    let g := fun i => Nat.gcd (st y z i).1 (st y z i).2
    have same (i : Nat) : st y z i = st x y (i+1) := restart x y i
    have word (i : Nat) (_ : i < n) : g i = Nat.gcd (st x y (i+1)).1 (st x y (i+1)).2 := by
      unfold g
      rw [same]
    have box (i : Nat) (hi : i < n) : 0 < g i ∧ g i ≤ 256^(2^(n+1)*3)*3^(i+1) := by
      rw [word i hi]
      have bound := step_limit x y _ (i+1) hx hy xb (Nat.le_trans yx xb)
      exact ⟨Nat.gcd_pos_of_pos_left _ bound.1,
        Nat.le_trans (Nat.le_of_dvd bound.1 (Nat.gcd_dvd_left _ _)) bound.2.2.1⟩
    have tail := affine_tail y z n hy hz
    have ca := one n hn g box
    have cb := two n hn g box
    let M := Nat.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat × Nat)
        (1,1,0,0,0,1,0) (fun i m =>
          let (q,a,b,c,r,s,t) := m
          let v := g i
          (q*v, r*v, s*v, t*v, a+r, b+s, c+t+q*v*v)) n
    obtain ⟨q,a,b,c,r,s,t,eq⟩ : ∃ q a b c r s t, M=(q,a,b,c,r,s,t) := by
      obtain ⟨q,a,b,c,r,s,t⟩ := M
      exact ⟨q,a,b,c,r,s,t,rfl⟩
    dsimp only [M, g] at eq
    dsimp only [g] at ca cb
    simp only [eq] at ca cb tail
    rw [same n, close] at tail
    obtain ⟨hq,_,_,hs,hbt,xx,yy⟩ := tail
    obtain ⟨hb,ht⟩ := hbt hn
    obtain ⟨row1,row2,rel⟩ := equations x y z d q a b r s c t first xx yy
    by_cases eqm : s*c=b*t
    · have ratio : s*q*x+b*r*y=(s*a+b*q)*y := by omega
      obtain ⟨ed,ex,ey⟩ := ratio_case x y d q a b r s t hd hq hs ht rfl ratio row2
      have bad := cb eqm
      rw [← ex, ← ey, ← ed] at bad
      exact bad hd xb yx ox oy rfl word close
    · have dvd := divisor_case x y d q a b r s c t rfl rel
      obtain ⟨hw,ex,ey⟩ := reconstruct x y d q a b r s c t hd hb ht row1 row2
      have bad := ca eqm d hd dvd
      rw [← ex, ← ey] at bad
      exact bad hw xb yx ox oy rfl word close

end OMA.R_oeis_a351871_R3_H1_R1
