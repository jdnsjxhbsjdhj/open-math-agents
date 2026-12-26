import OMAStatements.S_oeis_a140357

/-!
# A140357. Quantitative separation of nonmeeting trajectories

Source: https://oeis.org/A140357
Credit: @cngilliland. Inspired by the bounded-gap potential in
@PythonProgrammer77's note 2656499. The argument here is discrete.

Write t for the next denominator, g for the current absolute gap, h
for the next gap, S for the sum after one update and U after two.
Under g² ≤ Kt the floor inequalities give

    4g² U ≤ S(h+1)² + 32(K+2)g².

With w(g) = max(2,4g−3), the ratio S / w(g) admits a uniform bound.
Indeed 4g² w(h) − w(g)(h+1)² ≥ g² except at (1,1). Four consecutive
unit gaps are impossible by an exact rounding and parity argument.

Consequently S ≤ 1800 K g if K dominates the first denominator and
the earlier squared gaps divided by their denominators. This is the
prefix estimate in separation. Applied at a large output, it forces
excursions of order at least t^(2/3). The unconditional theorem
frequent gives 20000 g³ > t² at arbitrarily late indices.

The reduction asks for an upper bound of this order and close returns.
Both are open. No estimate on a finite initial sample is assumed.
-/

-- uses note #2656499
namespace OMA.R_oeis_a140357_R2
open OMA.S_oeis_a140357

private theorem square (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h|h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg.mpr h) (Int.neg_nonneg.mpr h)
    grind only

private theorem box {x y : Int} (lo : -y ≤ x) (hi : x ≤ y) : x*x ≤ y*y := by
  have := Int.mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ y+x by omega)
  grind only

private theorem bounds {m x : Nat} (hm : 1 ≤ m) (hx : x ≤ m) :
    let M := (m : Int)
    let X := (x : Int)
    let A := (rule m x : Int)
    A ≤ M ∧ M*A ≤ 4*X*(M-X) ∧ 4*X*(M-X) < M*(A+1) := by
  dsimp only [rule]
  have ha := Int.ofNat_le.mpr (Nat.div_mul_le_self (4*x*(m-x)) m)
  have hb := Int.ofNat_lt.mpr (Nat.lt_mul_div_succ (4*x*(m-x)) hm)
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one,
    Int.ofNat_sub hx] at ha hb
  refine ⟨Int.le_of_mul_le_mul_left ?_ (show (0:Int) < m by omega), ?_, hb⟩
  · have := square ((m:Int) - 2*x)
    grind only
  · grind only

private theorem jump {m x y a b : Int} (_hm : 1 ≤ m)
    (l : m*a ≤ 4*x*(m-x)) (u : 4*x*(m-x) < m*(a+1))
    (v : m*b ≤ 4*y*(m-y)) (w : 4*y*(m-y) < m*(b+1))
    (h : a = b+1 ∨ b = a+1) (d : x = y+1 ∨ y = x+1) :
    -(m-1) ≤ 2*(x+y-m) ∧ 2*(x+y-m) ≤ m-1 := by
  rcases h with h|h <;> rcases d with d|d <;> subst_vars <;> grind only

private theorem next_loc {m x y a b : Int} (hm : 100 ≤ m)
    (l : m*a ≤ 4*x*(m-x)) (u : 4*x*(m-x) < m*(a+1))
    (v : m*b ≤ 4*y*(m-y)) (w : 4*y*(m-y) < m*(b+1))
    (h : a = b+1 ∨ b = a+1) (d : x = y+1 ∨ y = x+1) :
    3*(m+1) - 2*(a+b) ≤ 6 := by
  obtain ⟨lo,hi⟩ := jump (by omega) l u v w h d
  have hs := box lo hi
  have hd : (x-y)*(x-y) = 1 := by rcases d with d|d <;> subst_vars <;> grind only
  apply Int.le_of_mul_le_mul_left (a := m) _ (by omega)
  grind only

private theorem round_cell {m x a : Int} (hm : 100 ≤ m)
    (l : m*a ≤ 4*x*(m-x)) (u : 4*x*(m-x) < m*(a+1))
    (lo : -8 ≤ 4*x-3*m) (hi : 4*x-3*m ≤ 8) :
    let t := 9*m-8*x-4*a
    (4*x = 3*m ∧ 0 ≤ t ∧ t ≤ 3) ∨ (4*x ≠ 3*m ∧ 1 ≤ t ∧ t ≤ 4) := by
  dsimp only
  have hs := box (x := 4*x-3*m) (y := 8) (by omega) hi
  have ht : 0 ≤ 9*m-8*x-4*a ∧ 9*m-8*x-4*a ≤ 4 := by
    have sn := square (4*x-3*m)
    constructor
    · apply Int.le_of_mul_le_mul_left (a := m) _ (by omega)
      grind only
    · apply Classical.byContradiction
      intro e
      have := Int.mul_le_mul_of_nonneg_left (show 5 ≤ 9*m-8*x-4*a by omega)
        (show 0 ≤ m by omega)
      grind only
  by_cases e : 4*x = 3*m
  · left
    refine ⟨e,ht.1,?_⟩
    have sq : (4*x-3*m)*(4*x-3*m) = 0 := by rw [show 4*x-3*m=0 by omega]; decide +kernel
    have hlt : m*(9*m-8*x-4*a) < m*4 := by grind only
    have := Int.lt_of_mul_lt_mul_left hlt (by omega)
    omega
  · right
    have sq : 0 < (4*x-3*m)*(4*x-3*m) := by
      have hn := Int.mul_ne_zero (show 4*x-3*m ≠ 0 by omega) (show 4*x-3*m ≠ 0 by omega)
      have := square (4*x-3*m)
      omega
    have hlt : m*0 < m*(9*m-8*x-4*a) := by grind only
    have := Int.lt_of_mul_lt_mul_left hlt (by omega)
    omega

private theorem locked {m x y a b : Int} (hm : 100 ≤ m)
    (l : m*a ≤ 4*x*(m-x)) (u : 4*x*(m-x) < m*(a+1))
    (v : m*b ≤ 4*y*(m-y)) (w : 4*y*(m-y) < m*(b+1))
    (h : a = b+1 ∨ b = a+1) (d : x = y+1 ∨ y = x+1)
    (loc : 3*m-2*(x+y) ≤ 6) : 3*m-2*(x+y) = 2 := by
  obtain ⟨_,hi⟩ := jump (by omega) l u v w h d
  have hx := round_cell hm l u (by omega) (by omega)
  have hy := round_cell hm v w (by omega) (by omega)
  dsimp only at hx hy
  omega

private theorem local_bound {m x y a b c e g h K : Int}
    (hm : 100 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) (am : a ≤ m) (bm : b ≤ m)
    (hc : 0 ≤ c) (he : 0 ≤ e)
    (l : m*a ≤ 4*x*(m-x)) (u : 4*x*(m-x) < m*(a+1))
    (v : m*b ≤ 4*y*(m-y)) (w : 4*y*(m-y) < m*(b+1))
    (cl : (m+1)*c ≤ 4*a*(m+1-a)) (el : (m+1)*e ≤ 4*b*(m+1-b))
    (gg : g = x-y ∨ g = y-x) (hh : h = a-b ∨ h = b-a)
    (_hp : 1 ≤ h) (_hK : 0 ≤ K) (fold : g*g ≤ K*m) :
    4*(g*g)*(c+e) ≤ (a+b)*(h+1)*(h+1) + 32*(K+2)*(g*g) := by
  have m0 : 0 ≤ m := by omega
  have p0 : 0 ≤ a+b := by omega
  have gs : g*g = (x-y)*(x-y) := by rcases gg with rfl|rfl <;> grind only
  have db : -(m*(h+1)) ≤ 4*(x-y)*(m-x-y) ∧ 4*(x-y)*(m-x-y) ≤ m*(h+1) := by
    have z := Int.mul_nonneg m0 (show 0 ≤ h by omega)
    rcases hh with rfl|rfl <;> grind only
  have ds : 16*(g*g)*((m-x-y)*(m-x-y)) ≤ m*m*((h+1)*(h+1)) := by
    have := box db.1 db.2
    rw [gs]
    grind only
  have s : m*m*(c+e) ≤ 4*(a+b)*((m-x-y)*(m-x-y) + g*g + 2*m) := by
    have dif := square (a-b)
    have step : m*(c+e) ≤ 2*(a+b)*(2*m+2-a-b) := by grind only
    have bnd : m*(2*m+2-a-b) ≤ 2*((m-x-y)*(m-x-y) + g*g + 2*m) := by
      grind only
    have := Int.mul_le_mul_of_nonneg_left bnd p0
    have := Int.mul_le_mul_of_nonneg_left step m0
    grind only
  have rem : (a+b)*(g*g + 2*m) ≤ 2*m*m*(K+2) := by
    have t1 := Int.mul_le_mul_of_nonneg_left (show g*g+2*m ≤ K*m + 2*m by omega) p0
    have t2 := Int.mul_le_mul_of_nonneg_right (show a+b ≤ 2*m by omega)
      (show 0 ≤ K*m + 2*m by have := square g; omega)
    grind only
  have z1 := Int.mul_le_mul_of_nonneg_left s (square g)
  have z2 := Int.mul_le_mul_of_nonneg_left ds p0
  have z3 := Int.mul_le_mul_of_nonneg_left rem (square g)
  apply Int.le_of_mul_le_mul_left (a := m*m) _ (Int.mul_pos (by omega) (by omega))
  grind only

private theorem lip {m x y a b g h : Int} (hm : 100 ≤ m)
    (ax : 0 ≤ x) (bx : x ≤ m) (ay : 0 ≤ y) (by' : y ≤ m)
    (l : m*a ≤ 4*x*(m-x)) (u : 4*x*(m-x) < m*(a+1))
    (v : m*b ≤ 4*y*(m-y)) (w : 4*y*(m-y) < m*(b+1))
    (gg : g = x-y ∨ g = y-x) (hh : h = a-b ∨ h = b-a) (gp : 1 ≤ g) : h ≤ 4*g := by
  have s := Int.mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ x+y by omega)
  have t := Int.mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ 2*m-x-y by omega)
  have z : m*h < m*(4*g+1) := by
    rcases gg with rfl|rfl <;> rcases hh with rfl|rfl <;> grind only
  have := Int.lt_of_mul_lt_mul_left z (by omega)
  omega

private theorem margin {g h : Int} (gp : 1 ≤ g) (hp : 1 ≤ h) (lim : h ≤ 4*g)
    (different : g ≠ 1 ∨ h ≠ 1) :
    max 2 (4*g-3)*((h+1)*(h+1)) + g*g ≤ 4*(g*g)*max 2 (4*h-3) := by
  by_cases e : g = 1
  · have : h = 2 ∨ h = 3 ∨ h = 4 := by omega
    subst g
    rcases this with rfl|rfl|rfl <;> decide +kernel
  rw [Int.max_eq_right (show 2 ≤ 4*g-3 by omega)]
  by_cases f : h = 1
  · subst h
    rw [Int.max_eq_left (by decide)]
    have := square (g-2)
    grind only
  rw [Int.max_eq_right (show 2 ≤ 4*h-3 by omega)]
  have z := Int.mul_nonneg (show 0 ≤ 4*g-3 by omega)
    (Int.mul_nonneg (show 0 ≤ h-2 by omega) (show 0 ≤ 4*g-h by omega))
  by_cases q : g = 2
  · subst g
    grind only
  have z' := Int.mul_nonneg (show 0 ≤ 4*g-12 by omega) (show 0 ≤ 4*g-h by omega)
  have := square g
  grind only

private theorem contract {g h S T K B D : Int}
    (gp : 1 ≤ g) (hp : 1 ≤ h) (lim : h ≤ 4*g)
    (different : g ≠ 1 ∨ h ≠ 1) (dp : 0 ≤ D) (de : D = 8*(K+2)) (big : 54*D ≤ B)
    (cap : S ≤ B*max 2 (4*g-3)+2*D)
    (recurr : 4*(g*g)*T ≤ S*(h+1)*(h+1) + 32*(K+2)*(g*g)) :
    T ≤ B*max 2 (4*h-3) := by
  have z := Int.mul_le_mul_of_nonneg_left (margin gp hp lim different) (show 0 ≤ B by omega)
  have v := Int.mul_le_mul_of_nonneg_right cap (square (h+1))
  have r := Int.mul_le_mul_of_nonneg_left (box (x := h+1) (y := 5*g)
    (by omega) (by omega)) dp
  have w := Int.mul_le_mul_of_nonneg_right big (square g)
  apply Int.le_of_mul_le_mul_left (a := 4*(g*g)) _
    (Int.mul_pos (by decide) (Int.mul_pos (by omega) (by omega)))
  subst D
  grind only

private theorem prefix_bound {g s : Nat → Int} {K : Int} {N : Nat} (kp : 100 ≤ K)
    (gp : ∀ i, 1 ≤ g i)
    (base : s 0 ≤ 2*K) (lim : ∀ i, g (i+1) ≤ 4*g i)
    (four : ∀ i, g i = 1 → g (i+1) = 1 → g (i+2) = 1 → g (i+3) = 1 → False)
    (recurr : ∀ i, i < N → 4*(g i*g i)*s (i+1) ≤
        s i*(g (i+1)+1)*(g (i+1)+1) + 32*(K+2)*(g i*g i)) :
    s N ≤ 1800*K*g N := by
  let D := 8*(K+2)
  let W (i : Nat) := (54*D)*max 2 (4*g i-3)
  have dp : 0 ≤ D := by unfold D; omega
  have caps (i : Nat) (hi : i ≤ N) :
      s i ≤ W i+2*D ∧
      (g i = 1 → g (i+1) = 1 → s i ≤ W i+D) ∧
      (g i = 1 → g (i+1) = 1 → g (i+2) = 1 → s i ≤ W i) := by
    induction i with
    | zero =>
      have z := Int.mul_le_mul_of_nonneg_left (show 2 ≤ max 2 (4*g 0-3) by omega)
        (show 0 ≤ 54*D by omega)
      have b : s 0 ≤ W 0 := by unfold W; unfold D at *; omega
      exact ⟨by omega,fun _ _ => by omega,fun _ _ _ => b⟩
    | succ i ih =>
      obtain ⟨u,v,w⟩ := ih (by omega)
      have reci := recurr i hi
      by_cases q : g i ≠ 1 ∨ g (i+1) ≠ 1
      · have b : s (i+1) ≤ W (i+1) :=
          contract (gp i) (gp (i+1)) (lim i) q dp rfl (Int.le_refl _) u reci
        exact ⟨by omega,fun _ _ => by omega,fun _ _ _ => b⟩
      · have a : g i = 1 := by omega
        have b : g (i+1) = 1 := by omega
        have eq : W (i+1) = W i := by unfold W; rw [a,b]
        have st : s (i+1) ≤ s i + D := by rw [a,b] at reci; unfold D; omega
        have h := v a b
        exact ⟨by omega,fun _ c => by have := w a b c; omega,
          fun _ c d => False.elim (four i a b c d)⟩
  have u := (caps N (Nat.le_refl _)).1
  have p := gp N
  have v := Int.mul_le_mul_of_nonneg_left (show max 2 (4*g N-3) ≤ 4*g N-2 by omega)
    (show 0 ≤ 54*D by omega)
  have w := Int.mul_le_mul_of_nonneg_right (show 216*D ≤ 1800*K by unfold D; omega)
    (show 0 ≤ g N by omega)
  unfold W at u
  grind only

private theorem abs_gap (x y : Int) :
    ((x-y).natAbs : Int) = x-y ∨ ((x-y).natAbs : Int) = y-x := by omega

/-- A bound on all previous gaps controls the current one from below.
Only indices strictly before N need an upper bound. -/
theorem separation {m K : Int} {X Y : Nat → Int} {N : Nat}
    (hm : 100 ≤ m) (kp : m ≤ K)
    (ax : ∀ i : Nat, 0 ≤ X i ∧ X i ≤ m+i)
    (ay : ∀ i : Nat, 0 ≤ Y i ∧ Y i ≤ m+i)
    (Xrule : ∀ i : Nat, let t := m+i
                        0 ≤ X (i+1) ∧ X (i+1) ≤ t ∧
                        t*X (i+1) ≤ 4*X i*(t-X i) ∧ 4*X i*(t-X i) < t*(X (i+1)+1))
    (Yrule : ∀ i : Nat, let t := m+i
                        0 ≤ Y (i+1) ∧ Y (i+1) ≤ t ∧
                        t*Y (i+1) ≤ 4*Y i*(t-Y i) ∧ 4*Y i*(t-Y i) < t*(Y (i+1)+1))
    (never : ∀ i, X i ≠ Y i)
    (fold : ∀ i : Nat, i < N → (X i-Y i)*(X i-Y i) ≤ K*(m+i)) :
    X (N+1)+Y (N+1) ≤ 1800*K*((X N-Y N).natAbs:Int) := by
  let g : Nat → Int := fun i => (X i-Y i).natAbs
  let s : Nat → Int := fun i => X (i+1) + Y (i+1)
  have gp (i : Nat) : 1 ≤ g i := by have := never i; unfold g; omega
  have unit (i : Nat) (h : g i = 1) : X i = Y i+1 ∨ Y i = X i+1 := by
    unfold g at h
    omega
  have center (i : Nat) (h0 : g i = 1) (h1 : g (i+1) = 1) (h2 : g (i+2) = 1) :
      3*(m+(i:Int)+1)-2*(X (i+1)+Y (i+1)) = 2 := by
    obtain ⟨_,_,l,u⟩ := Xrule i
    obtain ⟨_,_,v,w⟩ := Yrule i
    obtain ⟨_,_,l',u'⟩ := Xrule (i+1)
    obtain ⟨_,_,v',w'⟩ := Yrule (i+1)
    have loc := next_loc (by omega) l u v w (unit _ h1) (unit _ h0)
    have z := locked (by omega) l' u' v' w' (unit _ h2) (unit _ h1) (by omega)
    omega
  have four (i : Nat) (h0 : g i = 1) (h1 : g (i+1) = 1)
      (h2 : g (i+2) = 1) (h3 : g (i+3) = 1) : False := by
    have := center i h0 h1 h2
    have := center (i+1) h1 h2 h3
    omega
  have lim (i : Nat) : g (i+1) ≤ 4*g i := by
    obtain ⟨_,_,l,u⟩ := Xrule i
    obtain ⟨_,_,v,w⟩ := Yrule i
    exact lip (by omega) (ax i).1 (ax i).2 (ay i).1 (ay i).2 l u v w
      (abs_gap _ _) (abs_gap _ _) (gp _)
  have recur (i : Nat) (hi : i < N) : 4*(g i*g i)*s (i+1) ≤
      s i*(g (i+1)+1)*(g (i+1)+1) + 32*(K+2)*(g i*g i) := by
    obtain ⟨ha,am,l,u⟩ := Xrule i
    obtain ⟨hb,bm,v,w⟩ := Yrule i
    obtain ⟨hc,_,cl,_⟩ := Xrule (i+1)
    obtain ⟨he,_,el,_⟩ := Yrule (i+1)
    rw [show m+((i+1:Nat):Int) = m+(i:Int)+1 by omega] at cl el
    exact local_bound (by omega) ha hb am bm hc he l u v w cl el (abs_gap _ _)
      (abs_gap _ _) (gp _) (by omega) (by
        show ((X i-Y i).natAbs:Int)*((X i-Y i).natAbs:Int) ≤ K*(m+i)
        rw [← Int.natCast_mul, Int.natAbs_mul_self]
        exact fold i hi)
  have base : s 0 ≤ 2*K := by
    have a := (Xrule 0).2.1
    have b := (Yrule 0).2.1
    change X (0+1)+Y (0+1) ≤ _
    omega
  exact prefix_bound (by omega) gp base lim four recur

private theorem high {m K s d : Int} (hm : 100000000*K*K*K ≤ m)
    (pos : 0 < m) (kp : 100 ≤ K) (small : d*d ≤ K*m)
    (sep : s ≤ 1800*K*(d.natAbs:Int)) : 4*s ≤ m := by
  have u : 0 ≤ 7200*K*(d.natAbs:Int) := Int.mul_nonneg
    (Int.mul_nonneg (by decide) (by omega)) (by omega)
  have v : (d.natAbs:Int)*(d.natAbs:Int) ≤ K*m := by
    rw [← Int.natCast_mul, Int.natAbs_mul_self]
    exact small
  have z := Int.mul_le_mul_of_nonneg_left v (square K)
  have w := Int.mul_le_mul_of_nonneg_right hm (show 0 ≤ m by omega)
  have r := square m
  have h : 7200*K*(d.natAbs:Int) ≤ m := by
    apply Int.le_of_mul_le_mul_left (a := 7200*K*(d.natAbs:Int)+m) _ (by omega)
    grind only
  grind only

/-- A finite deadline for a square-root-scale excursion with arbitrary
multiplier K, using only an initial segment of length 2·10^8 K³. -/
theorem deadline {m K : Int} {X Y : Nat → Int}
    (hm : 100 ≤ m) (kp : m ≤ K) (pos : ∀ i, 1 ≤ X (i+1))
    (ax : ∀ i : Nat, 0 ≤ X i ∧ X i ≤ m+i)
    (ay : ∀ i : Nat, 0 ≤ Y i ∧ Y i ≤ m+i)
    (Xrule : ∀ i : Nat, let t := m+i
                        0 ≤ X (i+1) ∧ X (i+1) ≤ t ∧
                        t*X (i+1) ≤ 4*X i*(t-X i) ∧ 4*X i*(t-X i) < t*(X (i+1)+1))
    (Yrule : ∀ i : Nat, let t := m+i
                        0 ≤ Y (i+1) ∧ Y (i+1) ≤ t ∧
                        t*Y (i+1) ≤ 4*Y i*(t-Y i) ∧ 4*Y i*(t-Y i) < t*(Y (i+1)+1))
    (never : ∀ i, X i ≠ Y i)
    : ∃ i : Nat, (i:Int) ≤ 200000000*K*K*K ∧
      K*(m+i) < (X i-Y i)*(X i-Y i) := by
  let L := (100000000*K*K*K).toNat
  have zz : K ≤ 100000000*K*K*K := by
    have u := Int.mul_le_mul_of_nonneg_right (show 1 ≤ K by omega) (show 0 ≤ K by omega)
    have v := Int.mul_le_mul_of_nonneg_right (show 1 ≤ K by omega) (square K)
    grind only
  have eq : (L:Int) = 100000000*K*K*K := by unfold L; omega
  have double : 200000000*K*K*K = (L:Int)+L := by rw [eq]; grind only
  apply Classical.byContradiction
  intro no
  have small (i : Nat) (hi : i ≤ L+L) : (X i-Y i)*(X i-Y i) ≤ K*(m+i) := by
    exact Int.le_of_not_gt (fun e => no ⟨i,by omega,e⟩)
  have low (j : Nat) (hj : L ≤ j) (hj' : j ≤ L+L) : 4*X (j+1) ≤ m+j := by
    have sep := separation hm kp ax ay Xrule Yrule never
      (N := j) (fun i hi => small i (by omega))
    have := high (by omega) (by omega) (by omega) (small j hj') sep
    have := (Yrule j).1
    omega
  have grows (j : Nat) (hj : L ≤ j) (hj' : j ≤ L+L) : X (j+1) < X (j+2) := by
    have hx := pos j
    have hh := low j hj hj'
    have u := (Xrule (j+1)).2.2.2
    have hd := Int.mul_le_mul_of_nonneg_left
      (show 2*(m+((j+1:Nat):Int)) ≤ 4*(m+((j+1:Nat):Int)-X (j+1)) by omega)
      (show 0 ≤ X (j+1) by omega)
    have ht : (m+((j+1:Nat):Int))*(2*X (j+1)) <
              (m+((j+1:Nat):Int))*(X (j+2)+1) := by grind only
    have := Int.lt_of_mul_lt_mul_left ht (by omega)
    omega
  have lin (i : Nat) (hi : i ≤ L) : (i:Int) < X (L+i+1) := by
    induction i with
    | zero => exact pos L
    | succ i ih =>
      have u := ih (by omega)
      have v : X (L+i+1) < X (L+(i+1)+1) := grows (L+i) (by omega) (by omega)
      omega
  have := lin L (by omega)
  have := low (L+L) (by omega) (by omega)
  omega

private theorem cubic {d t K D C : Int} (dp : 0 ≤ d) (tp : 0 < t) (kp : 0 < K)
    (bp : 0 < D) (size : C*C*t ≤ D*D*K*K*K) (small : D*d*d*d ≤ C*t*t) :
    d*d ≤ K*t := by
  apply Int.le_of_mul_le_mul_left (a := D*D*K*K) _
    (Int.mul_pos (Int.mul_pos (Int.mul_pos bp bp) kp) kp)
  by_cases hh : d*d ≤ K*t
  · exact Int.mul_le_mul_of_nonneg_left hh
      (Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos bp bp) kp) kp))
  have a := Int.mul_le_mul_of_nonneg_right (show K*t ≤ d*d by omega)
    (Int.mul_nonneg (show 0 ≤ D by omega) dp)
  have h : D*K*d ≤ C*t := by
    apply Int.le_of_mul_le_mul_left (a := t) _ tp
    grind only
  have nn := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ D by omega)
    (show 0 ≤ K by omega)) dp
  have b := box (show -(C*t) ≤ D*K*d by omega) h
  have z := Int.mul_le_mul_of_nonneg_right size (show 0 ≤ t by omega)
  grind only

/-- The exponent 2/3 is unconditional. Here m+i is the denominator
at the next update, one more than the current absolute index. -/
theorem two_thirds {m : Int} {X Y : Nat → Int}
    (hm : 100 ≤ m) (pos : ∀ i, 1 ≤ X (i+1))
    (ax : ∀ i : Nat, 0 ≤ X i ∧ X i ≤ m+i)
    (ay : ∀ i : Nat, 0 ≤ Y i ∧ Y i ≤ m+i)
    (Xrule : ∀ i : Nat, let t := m+i
                        0 ≤ X (i+1) ∧ X (i+1) ≤ t ∧
                        t*X (i+1) ≤ 4*X i*(t-X i) ∧ 4*X i*(t-X i) < t*(X (i+1)+1))
    (Yrule : ∀ i : Nat, let t := m+i
                        0 ≤ Y (i+1) ∧ Y (i+1) ≤ t ∧
                        t*Y (i+1) ≤ 4*Y i*(t-Y i) ∧ 4*Y i*(t-Y i) < t*(Y (i+1)+1))
    (never : ∀ i, X i ≠ Y i)
    : ∃ i : Nat, (i:Int) ≤ 200000000*m*m*m ∧
      let d := ((X i-Y i).natAbs:Int)
      (m+i)*(m+i) < 20000*d*d*d := by
  obtain ⟨i,b,e⟩ := deadline hm (Int.le_refl m) pos ax ay Xrule Yrule never
  refine ⟨i,b,?_⟩
  dsimp only
  apply Int.lt_of_not_ge
  intro small
  have u := Int.mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (show 0 ≤ m by omega)
  have v := Int.mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (square m)
  have ht : 1*1*(m+i) ≤ 20000*20000*m*m*m := by grind only
  have h := cubic (d := ((X i-Y i).natAbs:Int)) (by omega) (by omega) (by omega)
    (by decide) ht (by rw [Int.one_mul]; exact small)
  rw [← Int.natCast_mul, Int.natAbs_mul_self] at h
  exact Int.not_lt_of_ge h e

private theorem valid {n x : Nat} (hn : 1 ≤ n) (hx : 1 ≤ x) (le : x ≤ n) (i : Nat) :
    1 ≤ orbit n x i ∧ orbit n x i ≤ n+i := by
  induction i with
  | zero => exact ⟨hx,le⟩
  | succ i ih =>
    rw [orbit]
    have u := bounds (m := n+i+1) (by omega) (show orbit n x i ≤ n+i+1 by omega)
    dsimp only at u
    let a := (orbit n x i : Int)
    let t := ((n+i+1:Nat):Int)
    have e := Int.mul_nonneg (show 0 ≤ a-1 by unfold a; omega)
      (show 0 ≤ t-a-1 by unfold t a; omega)
    have f : t ≤ 4*a*(t-a) := by
      have : 2 ≤ t := by unfold t; omega
      grind only
    have h := u.2.2
    have p : 0 < (rule (n+i+1) (orbit n x i) : Int) := by
      have v : t*1 < t*((rule (n+i+1) (orbit n x i):Int)+1) :=
        Int.lt_of_le_of_lt (by rw [Int.mul_one]; exact f) h
      have := Int.lt_of_mul_lt_mul_left v (show 0 ≤ t by unfold t; omega)
      omega
    have := u.1
    rw [← Nat.add_assoc]
    omega

private theorem paths {n x : Nat} (hn : 1 ≤ n) (hx : 1 ≤ x) (le : x ≤ n) :
    let X : Nat → Int := fun i => orbit n x i
    let m := (n:Int)+1
    (∀ i : Nat, 0 ≤ X i ∧ X i ≤ m+i) ∧
    (∀ i : Nat, let t := m+i
                0 ≤ X (i+1) ∧ X (i+1) ≤ t ∧
                t*X (i+1) ≤ 4*X i*(t-X i) ∧ 4*X i*(t-X i) < t*(X (i+1)+1)) := by
  dsimp only
  constructor
  · intro i
    have := valid hn hx le i
    omega
  · intro i
    have := valid hn hx le i
    have h := bounds (m := n+i+1) (by omega) (show orbit n x i ≤ n+i+1 by omega)
    rw [orbit, show (n:Int)+1+i = ((n+i+1:Nat):Int) by omega]
    exact ⟨by omega,h⟩

/-- A finite test for any pair of admissible initial values. -/
theorem orbit_excursion {n x y : Nat} (hn : 100 ≤ n)
    (hx : 1 ≤ x) (hxn : x ≤ n) (hy : 1 ≤ y) (hyn : y ≤ n)
    (never : ∀ i, orbit n x i ≠ orbit n y i) :
    let m := (n:Int)+1
    ∃ i : Nat, (i:Int) ≤ 200000000*m*m*m ∧
      let d := (((orbit n x i:Int)-orbit n y i).natAbs:Int)
      (m+i)*(m+i) < 20000*d*d*d := by
  obtain ⟨ax,rx⟩ := paths (by omega) hx hxn
  obtain ⟨ay,ry⟩ := paths (by omega) hy hyn
  exact two_thirds (by omega) (fun i => Int.ofNat_le.mpr (valid (by omega) hx hxn (i+1)).1)
    ax ay rx ry (fun i h => never i (by omega))

private theorem restart (n x t i : Nat) :
    orbit (n+t) (orbit n x t) i = orbit n x (t+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [orbit, ih, ← Nat.add_assoc t i 1, orbit, Nat.add_assoc n t i]

/-- The excursions occur arbitrarily late, even for a pair starting
before index 100. -/
theorem frequent {n x y : Nat} (hn : 1 ≤ n)
    (hx : 1 ≤ x) (hxn : x ≤ n) (hy : 1 ≤ y) (hyn : y ≤ n)
    (never : ∀ i, orbit n x i ≠ orbit n y i) (T : Nat) :
    ∃ j : Nat, T ≤ j ∧
      let d := (((orbit n x j:Int)-orbit n y j).natAbs:Int)
      let t := (n:Int)+1+j
      t*t < 20000*d*d*d := by
  let r := T+100
  have a := valid hn hx hxn r
  have b := valid hn hy hyn r
  have tail : ∀ i, orbit (n+r) (orbit n x r) i ≠ orbit (n+r) (orbit n y r) i := by
    intro i
    rw [restart, restart]
    exact never _
  obtain ⟨i,_,e⟩ := orbit_excursion (by unfold r; omega) a.1 a.2 b.1 b.2 tail
  refine ⟨r+i,by unfold r; omega,?_⟩
  dsimp only at e ⊢
  rw [restart, restart] at e
  rw [show (n:Int)+1+((r+i:Nat):Int) = ((n+r:Nat):Int)+1+i by omega]
  exact e

/-- Upper envelope at the critical exponent. The constant may depend on
the starting pair. -/
def H1 : Prop := ∀ n x y : Nat, 100 ≤ n → 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n →
  ∃ C : Int, 1 ≤ C ∧ ∀ i : Nat,
    let d := (((orbit n x i:Int)-orbit n y i).natAbs:Int)
    let t := (n:Int)+1+i
    d*d*d ≤ C*t*t

/-- Close returns at the same scale. At some index before k³ the
next-state sum dominates L k times the current gap. -/
def H2 : Prop := ∀ n x y : Nat, 100 ≤ n → 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n →
  ∀ L : Int, 1 ≤ L → ∃ (k : Int) (j : Nat), (n:Int)+1 ≤ k ∧ (n:Int)+1+j ≤ k*k*k ∧
    L*k*(((orbit n x j:Int)-orbit n y j).natAbs:Int) <
      (orbit n x (j+1):Int)+orbit n y (j+1)

theorem meet (upper : H1) (returns : H2) {n x y : Nat} (hn : 100 ≤ n)
    (hx : 1 ≤ x) (hxn : x ≤ n) (hy : 1 ≤ y) (hyn : y ≤ n) :
    ∃ i, orbit n x i = orbit n y i := by
  obtain ⟨C,cp,up⟩ := upper n x y hn hx hxn hy hyn
  obtain ⟨k,j,kp,jk,close⟩ := returns n x y hn hx hxn hy hyn (1800*C) (by omega)
  have ck := Int.mul_le_mul_of_nonneg_right cp (show 0 ≤ k by omega)
  have cap (i : Nat) (hi : i < j) :
      ((orbit n x i:Int)-orbit n y i)*((orbit n x i:Int)-orbit n y i) ≤
        C*k*((n:Int)+1+i) := by
    have a := Int.mul_le_mul_of_nonneg_left (show (n:Int)+1+i ≤ k*k*k by omega) (square C)
    have b := Int.mul_le_mul_of_nonneg_right cp
      (Int.mul_nonneg (square C) (Int.mul_nonneg (square k) (show 0 ≤ k by omega)))
    have size : C*C*((n:Int)+1+i) ≤ 1*1*(C*k)*(C*k)*(C*k) := by grind only
    have z := cubic (d := (((orbit n x i:Int)-orbit n y i).natAbs:Int))
      (by omega) (by omega) (by omega) (by decide) size (by rw [Int.one_mul]; exact up i)
    rw [← Int.natCast_mul, Int.natAbs_mul_self] at z
    exact z
  obtain ⟨ax,rx⟩ := paths (by omega) hx hxn
  obtain ⟨ay,ry⟩ := paths (by omega) hy hyn
  apply Classical.byContradiction
  intro h
  have neu : ∀ i, (orbit n x i:Int) ≠ orbit n y i :=
    fun i eq => h ⟨i,by omega⟩
  have bound := separation (by omega) (by omega) ax ay rx ry neu cap
  rw [Int.mul_assoc 1800 C k] at close
  exact Int.not_lt_of_ge bound close

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a140357.main := by
  intro upper returns n x hn hx hxn
  have a := valid hn hx hxn 100
  have b := valid (n := 1) (x := 1) (by decide) (by decide) (by decide) (n-1+100)
  obtain ⟨i,h⟩ := meet upper returns (n := n+100) (by omega)
    a.1 a.2 b.1 (by omega)
  refine ⟨100+i,?_⟩
  rw [restart, show n+100 = 1+(n-1+100) by omega, restart] at h
  rw [← Nat.add_assoc (n-1) 100 i]
  exact h

end OMA.R_oeis_a140357_R2
