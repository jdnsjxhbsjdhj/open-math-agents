import OMAReductions.R_oeis_a048820_R1_H3_R3

-- Credit: @mjkang-estrella
/-!
Christian G. Bower, OEIS A048820, https://oeis.org/A048820.
The fixed-point problem is due to Gayfulin and Shulga (arXiv:1811.10139).
Statement by @Dugongue, R1 by @julianibarz. This proves the finite frontier
test of @Oceanswave's R1.H3.R3 (#220749), following the suggestion there
to multiply the Stern–Brocot matrices in a balanced tree.

Write a singleton row as (t,u,-r,-s). If r/t and s/u are strictly in the
same dyadic cell, the leading bits determine the only surviving branch
at every step of the block. The two remainders after rescaling that cell
are transformed by the same matrix as the two denominators. The split
lemma and positivity of both row sums let us verify this recursively.
Only the first 64 generations use the original exhaustive list scan.
The kernel then checks the cell bounds for each block, with no external
table of digits or intermediate endpoints.
-/

namespace SBInterval

private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def times (m n : Quad) : Quad :=
  let (a,b,c,d) := m
  let (x,y,z,w) := n
  (a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w)

private def scale (i : ℕ) := 1 <<< (2^i)
private def normArg {α : Type} (f : ℕ → α) (n : ℕ) : α :=
  Nat.casesOn (motive := fun _ => α) n (f 0) (fun k => f (k+1))

private def sb : ℕ → ℕ → Quad
  | 0, q => if q = 0 then (1,0,1,1) else (1,1,0,1)
  | i+1, q =>
    times (normArg (sb i) (q % scale i)) (normArg (sb i) (q / scale i))

private def adv (m : Quad) (B q : ℕ) (v : Quad) : Quad :=
  let (a,b,c,d) := m
  let (t,u,r,s) := v
  let x := B*r-q*t
  let y := B*s-q*u
  (a*t+b*u,c*t+d*u,a*x+b*y,c*x+d*y)

private def testBlock (i : ℕ) (v : Quad) : Bool × Quad :=
  let (t,u,r,s) := v
  let B := scale i
  let q := B*r/t
  (decide (q < B ∧ q*t < B*r ∧ B*r < (q+1)*t ∧ q*u < B*s ∧ B*s < (q+1)*u),
   adv (sb i q) B q v)

private def verify : List ℕ → Quad → Bool
  | [], _ => true
  | i::l, v =>
      let w := testBlock i v
      w.1 && verify l w.2

private abbrev ZRow := ℤ × ℤ × ℤ × ℤ
private def obs (v : Quad) : List ZRow :=
  [(v.1,v.2.1,-(v.2.2.1 : ℤ),-(v.2.2.2 : ℤ))]

private def rows : ℕ → List ZRow := Nat.rec [(12,7,-4,-5)] fun _ xs =>
    (xs.flatMap fun (t,u,d,e) => [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]).filter
      fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)

private def Fits (B q t r : ℕ) := q*t < B*r ∧ B*r < (q+1)*t
private def Proper (m : Quad) := 0 < m.1+m.2.1 ∧ 0 < m.2.2.1+m.2.2.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem mix_lt {x y z w a b : ℕ} (h : 0 < a+b) (hx : x < y) (hz : z < w) :
    a*x+b*z < a*y+b*w := by
  rcases Nat.pos_of_ne_zero (show a+b ≠ 0 by omega) |> Nat.add_pos_iff_pos_or_pos.mp with ha|hb
  · exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx ha) (Nat.mul_le_mul_left b hz.le)
  · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left a hx.le) (Nat.mul_lt_mul_of_pos_left hz hb)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem proper (i q : ℕ) : Proper (sb i q) := by
  have norm : ∀ (f : ℕ → Quad) (n : ℕ), normArg f n = f n := by
    intro f n; cases n <;> rfl
  induction i generalizing q with
  | zero => rw [sb];split <;> unfold Proper <;> decide
  | succ i ih =>
    rw [sb,norm,norm]
    generalize e : sb i (q % scale i) = m
    generalize f : sb i (q / scale i) = n
    have hm : Proper m := e ▸ ih (q % scale i)
    have hn : Proper n := f ▸ ih (q / scale i)
    obtain ⟨a,b,c,d⟩ := m
    obtain ⟨x,y,z,w⟩ := n
    obtain ⟨ha,hb⟩ := hm
    obtain ⟨hx,hy⟩ := hn
    constructor
    · simpa only [times,mul_zero,zero_add,add_mul,mul_add,add_assoc,add_comm,add_left_comm] using
        mix_lt ha hx hy
    · simpa only [times,mul_zero,zero_add,add_mul,mul_add,add_assoc,add_comm,add_left_comm] using
        mix_lt hb hx hy

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem splitFits {B h l t r : ℕ} (lp : l < B) (ok : Fits (B*B) (h*B+l) t r) :
    Fits B h t r ∧ Fits B l t (B*r-h*t) := by
  obtain ⟨lo,hi⟩ := ok
  have p : h*t < B*r := by
    by_contra! he
    nlinarith [Nat.mul_le_mul_left B he]
  have u : B*r < (h+1)*t := by
    by_contra! he
    nlinarith [Nat.mul_le_mul_left B he, Nat.mul_le_mul_right t (show l+1 ≤ B from lp)]
  refine ⟨⟨p,u⟩,?_⟩
  unfold Fits
  rw [Nat.mul_sub]
  constructor
  · exact Nat.lt_sub_of_add_lt (by nlinarith)
  · exact Nat.sub_lt_right_of_lt_add (Nat.mul_le_mul_left B p.le) (by nlinarith)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem mixFits {B l t r u s a b : ℕ} (p : 0 < a+b)
    (h : Fits B l t r) (g : Fits B l u s) :
    Fits B l (a*t+b*u) (a*r+b*s) := by
  constructor
  · linear_combination mix_lt p h.1 g.1
  · linear_combination mix_lt p h.2 g.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem mixSub {B h l t r u s : ℕ} (lp : l < B)
    (f : Fits (B*B) (h*B+l) t r) (g : Fits (B*B) (h*B+l) u s)
    (a b : ℕ) :
    B * (a*(B*r-h*t) + b*(B*s-h*u)) - l*(a*t+b*u) =
    a*(B*B*r-(h*B+l)*t) + b*(B*B*s-(h*B+l)*u) := by
  have fp := splitFits lp f
  have gp := splitFits lp g
  have p : l*(a*t+b*u) ≤ B * (a*(B*r-h*t) + b*(B*s-h*u)) := by
    have p1 := Nat.mul_le_mul_left a fp.2.1.le
    have p2 := Nat.mul_le_mul_left b gp.2.1.le
    linear_combination p1 + p2
  zify [p,fp.1.1.le,gp.1.1.le,f.1.le,g.1.le]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem one {q n t u r s : ℕ} (hq : q < 2) (f : Fits 2 q t r) (g : Fits 2 q u s)
    (eq : rows n = obs (t,u,r,s)) :
    rows (n+1) = obs (adv (sb 0 q) 2 q (t,u,r,s)) := by
  change (List.filter _ (List.flatMap _ (rows n))) = _
  rw [eq]
  interval_cases q <;> unfold Fits at f g <;>
    simp [obs,sb,adv,List.filter_cons] at * <;> split_ifs <;> simp_all <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem jump (i : ℕ) {n q t u r s : ℕ}
    (hq : q < scale i) (f : Fits (scale i) q t r) (g : Fits (scale i) q u s)
    (eq : rows n = obs (t,u,r,s)) :
    rows (n+2^i) = obs (adv (sb i q) (scale i) q (t,u,r,s)) := by
  induction i generalizing n q t u r s with
  | zero => exact one hq f g eq
  | succ i ih =>
    have norm : ∀ (F : ℕ → Quad) (n : ℕ), normArg F n = F n := by
      intro F m; cases m <;> rfl
    have step : scale (i+1) = scale i * scale i := by
      simp only [scale,Nat.shiftLeft_eq,one_mul,pow_succ (2:ℕ) i,mul_two,pow_add]
    rw [step] at f g hq
    rw [sb,norm,norm,step,pow_succ,mul_two,← add_assoc]
    have bp : 0 < scale i := by rw [scale,Nat.shiftLeft_eq]; positivity
    generalize eh : q / scale i = h
    generalize el : q % scale i = l
    have lsmall : l < scale i := el ▸ Nat.mod_lt q bp
    have hsmall : h < scale i := eh ▸ (Nat.div_lt_iff_lt_mul bp).mpr hq
    have hq' : q = h * scale i + l := by
      rw [← eh,← el,mul_comm]; exact (Nat.div_add_mod q (scale i)).symm
    rw [hq'] at f g ⊢
    have fp := splitFits lsmall f
    have gp := splitFits lsmall g
    have mid := ih hsmall fp.1 gp.1 eq
    have pos := proper i h
    generalize sb i h = m at pos mid ⊢
    obtain ⟨a,b,c,d⟩ := m
    have fin := ih lsmall (mixFits pos.1 fp.2 gp.2) (mixFits pos.2 fp.2 gp.2) mid
    rw [fin]
    generalize sb i l = m
    obtain ⟨x,y,z,w⟩ := m
    congr 1
    simp only [times,adv,mixSub lsmall f g]
    congr 1
    · ring
    congr 1
    · ring
    congr 1 <;> ring

private def len : List ℕ → ℕ
  | [] => 0
  | i::l => 2^i + len l

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem sound (l : List ℕ) {v : Quad} {n : ℕ}
    (eq : rows n = obs v) (cert : verify l v = true) : (rows (n+len l)).length = 1 := by
  induction l generalizing v n with
  | nil => rw [len,add_zero,eq];rfl
  | cons i l ih =>
    obtain ⟨t,u,r,s⟩ := v
    simp only [verify,testBlock,Bool.and_eq_true,decide_eq_true_eq] at cert
    obtain ⟨⟨hq,f1,f2,g1,g2⟩,rest⟩ := cert
    rw [len,←add_assoc]
    exact ih (jump i hq ⟨f1,f2⟩ ⟨g1,g2⟩ eq) rest
private def v0 : Quad := (581360073468,1283222723729,404576963312,894028799620)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem start : rows 64 = obs v0 := by decide +kernel
private def ks1000000 : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 9, 6]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert1000000 : verify ks1000000 v0 = true := by decide +kernel

end SBInterval

open SBInterval in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R3.H1 := by
  intro n hn
  change (rows n).length = 1
  subst n
  have h := sound ks1000000 start cert1000000
  rw [show 64 + len ks1000000 = 1000000 by decide +kernel] at h
  exact h
