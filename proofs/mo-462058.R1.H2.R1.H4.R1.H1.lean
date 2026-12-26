import OMAReductions.R_mo_462058_R1_H2_R1_H4_R1

-- Credit: @a458312

/-!
# Detecting relative orientations by a single second moment modulo eight

Credit: @a458312. Source: GSofer's MathOverflow question 462058.
The first block is the polarization from @chenyangsu's H2, including
the recursions for mixed moments, with the original credit below.

For two sites x,y let G(x,y) count walks in the quadrant. Work modulo
two. After reflecting the grid and setting boundary values to zero,
2^k steps reduce to four translations. If m lies just before a dyadic
time Q, the last nonzero coefficient looking backwards from Q can be
determined by the shortest path to a reflected site. For the corner to
(a,b) with a>b, the deficit is at most a-b+2. The extreme coefficient
is choose(a+1,b) modulo two, once Q is large. For two bounded sites
the simpler deficit bound a+c+2 detects equality of the other coordinates.

A mixed second moment with disjoint supports is a sum of products of
three Green functions with the two visits marked in either order. The
two orders agree. Reflection supplies a further factor two. In the
remaining product, at length 8P-D for P a power of two greater than
the sum D of three deficit bounds, three powers must add to a number
in (7P,8P]. Only 4P+2P+2P is possible. Its three permutations are odd
in number. Thus all three deficits attain their bounds. This singles
out the two specified sites even with arbitrary other markings inside
the prescribed regions. Cropping justifies the local version.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-462058.R1.H2.R1.H2.lean (via LTS Wiki)
-- Step mo-462058.R1.H2.R1.H2: hypothesis H2 of reduction mo-462058.R1.H2.R1
-- Credit: @chenyangsu

namespace OMA.Sol_mo_462058_R1_H2_R1_H2

open OMA.S_mo_462058 (Vertex neighbors walkSums)

/-- Number of walks of length m from v to the corner. -/
def N : ℕ → Vertex → ℤ
  | 0, v => if v = (0,0) then 1 else 0
  | m+1, v => ((neighbors v).map (N m)).sum

/-- First moment of the walk sums for an integer weight h. -/
def T (h : Vertex → ℤ) : ℕ → Vertex → ℤ
  | 0, v => if v = (0,0) then h v else 0
  | m+1, v => ((neighbors v).map (fun w => h v * N m w + T h m w)).sum

/-- Polarized second moment of the walk sums. -/
def B (h k : Vertex → ℤ) : ℕ → Vertex → ℤ
  | 0, v => if v = (0,0) then h v * k v else 0
  | m+1, v => ((neighbors v).map (fun w =>
      h v * k v * N m w + h v * T k m w + k v * T h m w + B h k m w)).sum

theorem lsum_lin (l : List Vertex) (F G : Vertex → ℤ) (a b : ℤ) :
    (l.map (fun w => a * F w + b * G w)).sum = a * (l.map F).sum + b * (l.map G).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]; ring

theorem T_lin (h1 h2 : Vertex → ℤ) (a b : ℤ) (m : ℕ) (v : Vertex) :
    T (fun x => a * h1 x + b * h2 x) m v = a * T h1 m v + b * T h2 m v := by
  induction m generalizing v with
  | zero => simp only [T]; split_ifs <;> ring
  | succ m ih =>
    simp only [T, ih]
    rw [← lsum_lin]
    congr 1
    apply List.map_congr_left
    intro w _
    ring

theorem B_lin (h1 h2 k : Vertex → ℤ) (a b : ℤ) (m : ℕ) (v : Vertex) :
    B (fun x => a * h1 x + b * h2 x) k m v = a * B h1 k m v + b * B h2 k m v := by
  induction m generalizing v with
  | zero => simp only [B]; split_ifs <;> ring
  | succ m ih =>
    simp only [B, ih, T_lin]
    rw [← lsum_lin]
    congr 1
    apply List.map_congr_left
    intro w _
    ring

theorem B_symm (h k : Vertex → ℤ) (m : ℕ) (v : Vertex) : B h k m v = B k h m v := by
  induction m generalizing v with
  | zero => simp only [B]; split_ifs <;> ring
  | succ m ih =>
    simp only [B, ih]
    congr 1
    apply List.map_congr_left
    intro w _
    ring

theorem nb_swap_sum (F : Vertex → ℤ) (v : Vertex) :
    ((neighbors v.swap).map F).sum = ((neighbors v).map (fun w => F w.swap)).sum := by
  have eq : (↑(neighbors v.swap) : Multiset Vertex) =
      (↑(neighbors v) : Multiset Vertex).map Prod.swap := by
    obtain ⟨x,y⟩ := v
    by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [neighbors,hx,hy]
    · exact .swap _ _ _
    · exact .swap _ _ _
    · exact .swap _ _ _
    · exact (List.Perm.swap _ _ _).trans (.cons _ (.cons _ (.swap _ _ _)))
  rw [← Multiset.sum_coe, ← Multiset.map_coe, eq, Multiset.map_map, ← Multiset.sum_coe,
    ← Multiset.map_coe]
  rfl

theorem N_swap (m : ℕ) (v : Vertex) : N m v.swap = N m v := by
  induction m generalizing v with
  | zero => obtain ⟨x,y⟩ := v; simp [N, and_comm]
  | succ m ih =>
    simp only [N]
    rw [nb_swap_sum]
    congr 1
    apply List.map_congr_left
    intro w _
    exact ih w

theorem T_swap (h : Vertex → ℤ) (m : ℕ) (v : Vertex) :
    T (fun x => h x.swap) m v = T h m v.swap := by
  induction m generalizing v with
  | zero => obtain ⟨x,y⟩ := v; simp [T, and_comm]
  | succ m ih =>
    simp only [T]
    rw [nb_swap_sum]
    congr 1
    apply List.map_congr_left
    intro w _
    rw [ih, N_swap]

theorem B_swap (h k : Vertex → ℤ) (m : ℕ) (v : Vertex) :
    B (fun x => h x.swap) (fun x => k x.swap) m v = B h k m v.swap := by
  induction m generalizing v with
  | zero => obtain ⟨x,y⟩ := v; simp [B, and_comm]
  | succ m ih =>
    simp only [B]
    rw [nb_swap_sum]
    congr 1
    apply List.map_congr_left
    intro w _
    rw [ih, N_swap, T_swap, T_swap]

theorem shift1 (W : Multiset ℕ) (c : ℕ) :
    (W.map (fun s : ℕ => (((c + s : ℕ)) : ℤ))).sum = (c : ℤ) * W.card + (W.map (fun s : ℕ => (s : ℤ))).sum := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    push_cast
    ring

theorem shift2 (W : Multiset ℕ) (c : ℕ) :
    (W.map (fun s : ℕ => (((c + s : ℕ)) : ℤ)^2)).sum =
      (c : ℤ)^2 * W.card + 2 * c * (W.map (fun s : ℕ => (s : ℤ))).sum +
        (W.map (fun s : ℕ => (s : ℤ)^2)).sum := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    push_cast
    ring

theorem card_ws (h : Vertex → Bool) (m : ℕ) (v : Vertex) :
    ((walkSums h m v).card : ℤ) = N m v := by
  induction m generalizing v with
  | zero => by_cases hv : v = (0,0) <;> simp [walkSums, N, hv]
  | succ m ih =>
    simp only [walkSums, N, Multiset.card_map, Multiset.card_bind]
    rw [Nat.cast_multiset_sum, Multiset.map_map, ← Multiset.sum_coe, ← Multiset.map_coe]
    congr 1
    apply Multiset.map_congr rfl
    intro w _
    exact ih w

theorem sum_ws (h : Vertex → Bool) (m : ℕ) (v : Vertex) :
    ((walkSums h m v).map (fun x : ℕ => (x : ℤ))).sum = T (fun x => ((h x).toNat : ℤ)) m v := by
  induction m generalizing v with
  | zero => by_cases hv : v = (0,0) <;> simp [walkSums, T, hv]
  | succ m ih =>
    simp only [walkSums, T, Multiset.map_map, Multiset.map_bind, Multiset.sum_bind]
    rw [← Multiset.sum_coe, ← Multiset.map_coe]
    congr 1
    apply Multiset.map_congr rfl
    intro w _
    have := shift1 (walkSums h m w) (h v).toNat
    simp only [Function.comp_def] at this ⊢
    rw [this, ih, card_ws]

theorem sq_ws (h : Vertex → Bool) (m : ℕ) (v : Vertex) :
    ((walkSums h m v).map (fun x : ℕ => (x : ℤ)^2)).sum =
      B (fun x => ((h x).toNat : ℤ)) (fun x => ((h x).toNat : ℤ)) m v := by
  induction m generalizing v with
  | zero => by_cases hv : v = (0,0) <;> simp [walkSums, B, hv]; ring
  | succ m ih =>
    simp only [walkSums, B, Multiset.map_map, Multiset.map_bind, Multiset.sum_bind]
    rw [← Multiset.sum_coe, ← Multiset.map_coe]
    congr 1
    apply Multiset.map_congr rfl
    intro w _
    have := shift2 (walkSums h m w) (h v).toNat
    simp only [Function.comp_def] at this ⊢
    rw [this, ih, card_ws, sum_ws]
    ring

theorem B_sub1 (h1 h2 k : Vertex → ℤ) (m : ℕ) (v : Vertex) :
    B (fun x => h1 x - h2 x) k m v = B h1 k m v - B h2 k m v := by
  have e : (fun x => h1 x - h2 x) = (fun x => 1 * h1 x + (-1) * h2 x) := funext fun x => by ring
  rw [e, B_lin]; ring

theorem B_add2 (h k1 k2 : Vertex → ℤ) (m : ℕ) (v : Vertex) :
    B h (fun x => k1 x + k2 x) m v = B h k1 m v + B h k2 m v := by
  have e : (fun x => k1 x + k2 x) = (fun x => 1 * k1 x + 1 * k2 x) := funext fun x => by ring
  rw [B_symm, e, B_lin, B_symm k1, B_symm k2]; ring

theorem moment_diff (F G : Vertex → ℤ) (hFG : ∀ x, F x + F x.swap = G x + G x.swap) (m : ℕ) :
    B F F m (0,0) - B G G m (0,0) =
      B (fun x => F x - G x) (fun x => G x - F x.swap) m (0,0) := by
  have L1 : B (fun x => F x - G x) (fun x => F x + G x) m (0,0) =
      B F F m (0,0) - B G G m (0,0) := by
    rw [B_sub1, B_add2, B_add2, B_symm G F]; ring
  have e : (fun x => F x + G x) = (fun x => (F x + F x.swap) + (G x - F x.swap)) :=
    funext fun x => by ring
  have L3 : B (fun x => F x - G x) (fun x => F x + F x.swap) m (0,0) = 0 := by
    have h := B_swap (fun x => F x - G x) (fun x => F x + F x.swap) m (0,0)
    have e1 : (fun x : Vertex => F x.swap - G x.swap) = (fun x => (-1) * (F x - G x) + 0 * (F x - G x)) :=
      funext fun x => by have := hFG x; linarith
    have e2 : (fun x : Vertex => F x.swap + F x.swap.swap) = (fun x => F x + F x.swap) :=
      funext fun x => by rw [Prod.swap_swap]; ring
    simp only [e1, e2] at h
    rw [B_lin] at h
    have h0 : ((0:ℕ), (0:ℕ)).swap = ((0:ℕ), (0:ℕ)) := rfl
    rw [h0] at h
    linarith
  rw [← L1, e, B_add2, L3]; ring

end OMA.Sol_mo_462058_R1_H2_R1_H2

namespace Quarter
open OMA.S_mo_462058

variable {R : Type} [CommSemiring R]

lemma flip (u v : Vertex) : u ∈ neighbors v ↔ v ∈ neighbors u := by
  rcases u with ⟨i,j⟩
  rcases v with ⟨k,l⟩
  unfold neighbors
  dsimp only
  split_ifs <;> simp <;> omega

lemma once (u : Vertex) : (neighbors u).Nodup := by
  rcases u with ⟨i,j⟩
  unfold neighbors
  dsimp only
  split_ifs <;> simp <;> omega

lemma diag_test (l : List Vertex) (b : Vertex) (q : R) (h : l.Nodup) :
    (l.map (fun x => if x=b then q else 0)).sum = if b ∈ l then q else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    by_cases ha : a=b
    · subst b
      simp [ih ht,hn]
    · simp [ha,Ne.symm ha,ih ht]

lemma exchange (l k : List Vertex) (a : Vertex → Vertex → R) :
    (l.map (fun x => (k.map (a x)).sum)).sum =
    (k.map (fun y => (l.map (fun x => a x y)).sum)).sum := by
  induction l with
  | nil => simp
  | cons x t ih => simp only [List.map_cons,List.sum_cons,ih,List.sum_map_add]

/-- Green kernel at a fixed length, with a weight at both endpoints. -/
def mass (p : Vertex → R) : ℕ → Vertex → Vertex → R
  | 0, u, v => if u=v then p v else 0
  | n+1, u, v => p u * ((neighbors u).map (fun x => mass p n x v)).sum

lemma around (p : Vertex → R) (n : ℕ)
    (h₀ : ∀ u v, mass p n u v = mass p n v u)
    (h₁ : ∀ u v, mass p (n+1) u v = mass p (n+1) v u)
    (u v : Vertex) :
    mass p (n+2) u v = (p u * p v) *
      ((neighbors u).map (fun x => ((neighbors v).map (mass p n x)).sum)).sum := by
  rw [mass]
  have he (x : Vertex) : mass p (n+1) x v =
      p v * ((neighbors v).map (mass p n x)).sum := by
    rw [h₁ x v,mass]
    congr 2
    exact List.map_congr_left fun y _ => h₀ y x
  simp only [he,List.sum_map_mul_left,mul_assoc]

lemma reversible (p : Vertex → R) (n : ℕ) (u v : Vertex) :
    mass p n u v = mass p n v u := by
  induction n using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    match n with
    | 0 =>
      by_cases h : u=v
      · rw [h]
      · simp [mass,h,Ne.symm h]
    | 1 =>
      simp only [mass,diag_test _ _ _ (once _)]
      simp only [flip u v]
      split_ifs <;> simp [mul_comm]
    | n+2 =>
      have h₀ := ih n (by omega)
      have h₁ := ih (n+1) (by omega)
      rw [around p n h₀ h₁,around p n h₀ h₁,mul_comm (p u) (p v),exchange]
      congr 2
      refine List.map_congr_left ?_
      intro y _
      exact congrArg List.sum (List.map_congr_left (fun x _ => h₀ x y))

def step (h : Vertex → ZMod 2) (u : Vertex) : ZMod 2 :=
  ((neighbors u).map h).sum

end Quarter

namespace Quarter
open OMA.S_mo_462058

/-- Even extension with a zero at the wall. The two reflected
neighbors cancel there over ZMod 2. -/
def liftLine (h : ℕ → ZMod 2) (x : ℤ) : ZMod 2 :=
  if x = 0 then 0 else h (x.natAbs-1)

lemma lift_even (h : ℕ → ZMod 2) (x : ℤ) : liftLine h (-x) = liftLine h x := by
  simp [liftLine]

lemma lift_pos (h : ℕ → ZMod 2) (x : ℕ) :
    liftLine h ((x : ℤ)+1) = h x := by
  have he : (x : ℤ)+1 ≠ 0 := by omega
  rw [liftLine,if_neg he,show ((x : ℤ)+1).natAbs-1 = x by omega]

lemma along {x : ℤ} (hx : x ≠ 0) (h : ℕ → ZMod 2) :
    liftLine h (x+1) + liftLine h (x-1) =
      h (x.natAbs-1+1) + if x.natAbs-1=0 then 0 else h (x.natAbs-1-1) := by
  have pos (i : ℕ) :
      liftLine h ((i : ℤ)+1+1) + liftLine h ((i : ℤ)+1-1) =
        h (i+1) + if i=0 then 0 else h (i-1) := by
    rw [show (i : ℤ)+1+1 = ((i+1 : ℕ) : ℤ)+1 by omega,lift_pos,add_sub_cancel_right]
    simp [liftLine]
  rcases show x = ((x.natAbs-1 : ℕ) : ℤ)+1 ∨ -x = ((x.natAbs-1 : ℕ) : ℤ)+1 by omega with h₁|h₁
  · have H := pos (x.natAbs-1)
    rw [← h₁] at H
    exact H
  · have H := pos (x.natAbs-1)
    rw [← h₁,show -x+1 = -(x-1) by omega,show -x-1 = -(x+1) by omega,
      lift_even,lift_even,add_comm] at H
    exact H

def extend (h : Vertex → ZMod 2) (x y : ℤ) : ZMod 2 :=
  if x=0 ∨ y=0 then 0 else h (x.natAbs-1,y.natAbs-1)

def plane (g : ℤ → ℤ → ZMod 2) (x y : ℤ) : ZMod 2 :=
  g (x+1) y + g (x-1) y + (g x (y+1) + g x (y-1))

lemma step_eq (f : Vertex → ZMod 2) (i j : ℕ) :
    step f (i,j) =
      f (i+1,j) + (if i=0 then 0 else f (i-1,j)) +
      (f (i,j+1) + if j=0 then 0 else f (i,j-1)) := by
  simp only [step,neighbors]
  split_ifs <;> simp <;> abel

lemma extend_step (h : Vertex → ZMod 2) : extend (step h) = plane (extend h) := by
  funext x y
  by_cases hx : x=0
  · subst x
    simp [plane,extend,CharTwo.add_self_eq_zero]
  by_cases hy : y=0
  · subst y
    simp [plane,extend,CharTwo.add_self_eq_zero]
  have hor (i : ℤ) : extend h i y = liftLine (fun k => h (k,y.natAbs-1)) i := by
    simp [extend,liftLine,hy]
  have ver (i : ℤ) : extend h x i = liftLine (fun k => h (x.natAbs-1,k)) i := by
    simp [extend,liftLine,hx]
  rw [plane,hor,hor,ver,ver,along hx,along hy]
  simp only [extend, hx, hy, or_self, if_false,step_eq]

lemma extend_iter (h : Vertex → ZMod 2) (n : ℕ) :
    extend (step^[n] h) = plane^[n] (extend h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' plane,extend_step,ih]

end Quarter

namespace Quarter
open OMA.S_mo_462058

private lemma vanish (a b c d e f g h k : ZMod 2) :
    (a + k + (b + c)) + (k + d + (e + f)) +
      ((b + e + (g + k)) + (c + f + (k + h))) =
    a + d + (g + h) := by
  calc
    _ = a + d + (g + h) + (b+b) + (c+c) + (e+e) + (f+f) + (k+k) + (k+k) := by abel
    _ = _ := by simp [CharTwo.add_self_eq_zero]

/-- At every dyadic time the full-plane walk operator is the sum
of just four translations. -/
theorem plane_pow (g : ℤ → ℤ → ZMod 2) (r : ℕ) (x y : ℤ) :
    (plane^[2^r] g) x y =
      g (x+2^r) y + g (x-2^r) y + (g x (y+2^r) + g x (y-2^r)) := by
  induction r generalizing g x y with
  | zero => simp [plane]
  | succ r ih =>
    rw [pow_succ, Nat.mul_two,Function.iterate_add_apply,ih]
    simp only [ih,pow_succ,mul_two,← add_assoc x,← add_assoc y,← sub_sub,
      add_sub_cancel_right,sub_add_cancel]
    exact vanish _ _ _ _ _ _ _ _ _

end Quarter

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

def K (n : ℕ) (u v : Vertex) : ℤ := mass (fun _ => 1) n u v

lemma K_zero (x y : Vertex) : K 0 x y = if x=y then 1 else 0 := by
  simp [K,mass]

lemma K_succ (n : ℕ) (x y : Vertex) :
    K (n+1) x y = ((neighbors x).map fun u => K n u y).sum := by
  simp [K,mass]

lemma K_symm (n : ℕ) (x y : Vertex) : K n x y = K n y x :=
  reversible (fun _ => (1:ℤ)) n x y

lemma K_swap (n : ℕ) (x y : Vertex) : K n x.swap y.swap = K n x y := by
  induction n generalizing x with
  | zero => simp [K_zero,Prod.swap_inj]
  | succ n ih =>
    rw [K_succ,K_succ,nb_swap_sum]
    simp only [ih]

lemma K_out (n : ℕ) (x : Vertex) : K n x (0,0) = N n x := by
  induction n generalizing x with
  | zero => rw [K_zero,N]
  | succ n ih => simp only [K_succ,N,ih]

lemma K_mod (n : ℕ) (x y : Vertex) :
    (K n x y : ZMod 2) = (step^[n] (fun v => (K 0 v y : ZMod 2))) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',step,K_succ,Int.cast_list_sum,List.map_map]
    simp only [Function.comp_def,ih]

lemma K_near {n : ℕ} {u v : Vertex} (h : K n u v ≠ 0) :
    (u.1-v.1)+(v.1-u.1)+(u.2-v.2)+(v.2-u.2) ≤ n := by
  induction n generalizing u with
  | zero =>
    have he : u=v := by by_contra hn;simp [K_zero,hn] at h
    simp [he]
  | succ n ih =>
    have hb : ∃ t ∈ neighbors u, K n t v ≠ 0 := by
      by_contra! h'
      apply h
      rw [K_succ]
      have he := List.map_congr_left (l:=neighbors u) (f:=fun t => K n t v)
        (g:=fun _ => (0:ℤ)) h'
      simp [he]
    obtain ⟨t,ht,hk⟩ := hb
    have d := ih hk
    have g : (u.1=t.1+1 ∨ t.1=u.1+1) ∧ u.2=t.2 ∨
        (u.2=t.2+1 ∨ t.2=u.2+1) ∧ u.1=t.1 := by
      obtain ⟨i,j⟩ := u
      obtain ⟨k,l⟩ := t
      simp only [neighbors] at ht ⊢
      split_ifs at ht <;> simp at ht <;> omega
    rcases g with ⟨_|_,h⟩|⟨_|_,h⟩ <;> omega

lemma too_far (n : ℕ) (x y : Vertex) (h : n + y.1 < x.1) : K n x y = 0 := by
  by_contra hn
  have := K_near hn
  omega

lemma straight (n a b : ℕ) : K n (n+a,b) (a,b) = 1 := by
  induction n with
  | zero => simp [K_zero]
  | succ n ih =>
    rw [show n+1+a = n+a+1 by omega,K_succ]
    have h₁ := too_far n (n+a+1+1,b) (a,b) (by dsimp;omega)
    have h₂ := too_far n (n+a+1,b+1) (a,b) (by dsimp;omega)
    have h₃ := too_far n (n+a+1,b-1) (a,b) (by dsimp;omega)
    by_cases h : b=0
    · subst b; simp [neighbors,h₁,h₂,ih]
    · simp [neighbors,h,h₁,h₂,h₃,ih]

end Wedge

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

lemma step_power {k t : ℕ} (ht : t = 2^k) (n a b c d : ℕ)
    (hx : a+2 ≤ t) (hy : b+2 ≤ t) :
    (K (t+n) (a,b) (c,d) : ZMod 2) =
      (K n (a+t,b) (c,d) : ZMod 2) + (K n (t-a-2,b) (c,d) : ZMod 2) +
      ((K n (a,b+t) (c,d) : ZMod 2) + (K n (a,t-b-2) (c,d) : ZMod 2)) := by
  let h := step^[n] (fun v => (K 0 v (c,d) : ZMod 2))
  have ev : (K (t+n) (a,b) (c,d) : ZMod 2) =
      extend (step^[t] h) ((a:ℤ)+1) ((b:ℤ)+1) := by
    rw [K_mod,Function.iterate_add_apply]
    have hn : (a:ℤ)+1 ≠ 0 := by omega
    have hm : (b:ℤ)+1 ≠ 0 := by omega
    simp [extend,hn,hm,h,show ((a:ℤ)+1).natAbs-1 = a by omega,
      show ((b:ℤ)+1).natAbs-1 = b by omega]
  have tt : (2:ℤ)^k=t := by exact_mod_cast ht.symm
  have E (i j : ℤ) (hi : i≠0) (hj : j≠0) :
      extend h i j = (K n (i.natAbs-1,j.natAbs-1) (c,d) : ZMod 2) := by
    rw [K_mod];simp [extend,h,hi,hj]
  rw [ev,extend_iter,show t=2^k from ht,plane_pow,tt]
  rw [E _ _ (by omega) (by omega), E _ _ (by omega) (by omega),
    E _ _ (by omega) (by omega), E _ _ (by omega) (by omega)]
  rw [show ((a:ℤ)+1+t).natAbs-1 = a+t by omega,
      show ((b:ℤ)+1+t).natAbs-1 = b+t by omega,
      show ((a:ℤ)+1-t).natAbs-1 = t-a-2 by omega,
      show ((b:ℤ)+1-t).natAbs-1 = t-b-2 by omega,
      show ((a:ℤ)+1).natAbs-1 = a by omega, show ((b:ℤ)+1).natAbs-1 = b by omega]
  rw [←ht]

lemma reach (n x b c d : ℕ) (h : n+c ≤ x) :
    (K n (x,b) (c,d) : ZMod 2) = if x = n+c ∧ b=d then 1 else 0 := by
  split_ifs with he
  · rcases he with ⟨rfl,rfl⟩
    rw [straight,Int.cast_one]
  have z : K n (x,b) (c,d) = 0 := by
    by_contra hn
    have := K_near hn
    simp only at this
    omega
  rw [z,Int.cast_zero]

lemma shift (n a b c d t : ℕ) (h : n+a+c+2 ≤ t) :
    (K n (a+t,b) (c,d) : ZMod 2) +
      (K n (t-a-2,b) (c,d) : ZMod 2) =
    if n+a+c+2 = t ∧ b=d then 1 else 0 := by
  rw [reach _ _ _ _ _ (by omega),reach _ _ _ _ _ (by omega)]
  split_ifs <;> first | omega | simp_all

lemma jump {k t : ℕ} (ht : t = 2^k) (n a b c d : ℕ)
    (hx : n+a+c+2 ≤ t) (hy : n+b+d+2 ≤ t) :
    (K (t+n) (a,b) (c,d) : ZMod 2) =
      (if n+a+c+2=t ∧ b=d then 1 else 0) +
      (if n+b+d+2=t ∧ a=c then 1 else 0) := by
  rw [step_power ht n a b c d (by omega) (by omega)]
  rw [shift n a b c d t hx,← K_swap n (a,b+t) (c,d),← K_swap n (a,t-b-2) (c,d)]
  exact congrArg (fun z : ZMod 2 => (if n+a+c+2=t ∧ b=d then 1 else 0)+z) (shift n b a d c t hy)

end Wedge

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

noncomputable def G (x y : Vertex) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => K n x y)

noncomputable def bit (F : PowerSeries ℤ) (m : ℕ) : ZMod 2 :=
  (PowerSeries.coeff m F : ℤ)

lemma bit_G (x y : Vertex) (m : ℕ) : bit (G x y) m = (K m x y : ZMod 2) := by
  simp [bit,G]

structure Peak (F : PowerSeries ℤ) (d : ℕ) (u : ZMod 2) : Prop where
  pos : 0 < d
  loc : ∀ n : ℕ, bit F n ≠ 0 → ∃ k : ℕ, n < 2^k ∧ 2^k ≤ n+d
  top : ∀ (k n : ℕ), d ≤ 2^k → n+d = 2^(k+1) → bit F n = u

lemma edge {a b c d B : ℕ} (h : a+c+2 ≤ B) (h' : b+d+2 ≤ B) :
    Peak (G (a,b) (c,d)) B
      ((if a+c+2=B ∧ b=d then 1 else 0) +
       (if b+d+2=B ∧ a=c then 1 else 0)) := by
  refine ⟨by omega,?_,?_⟩
  · intro m hm
    rw [bit_G] at hm
    by_cases hz : m = 0
    · exact ⟨0,by simp [hz],by simp only [pow_zero]; omega⟩
    let k := Nat.log 2 m
    have le : 2^k ≤ m := Nat.pow_log_le_self _ hz
    have lt : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    refine ⟨k+1,lt,?_⟩
    rw [pow_succ]
    by_contra! hmax
    let n := m-2^k
    have he : m=2^k+n := by unfold n;omega
    have hx : n+a+c+2 < 2^k := by omega
    have hy : n+b+d+2 < 2^k := by omega
    rw [he,jump (k:=k) rfl n a b c d hx.le hy.le] at hm
    simp [hx.ne,hy.ne] at hm
  intro k m le he
  rw [pow_succ] at he
  let n := m-2^k
  have em : m=2^k+n := by unfold n;omega
  rw [bit_G,em,jump (k:=k) rfl n a b c d (by omega) (by omega)]
  simp only [show n+a+c+2=2^k ↔ a+c+2=B by omega,
    show n+b+d+2=2^k ↔ b+d+2=B by omega]

lemma dyadic {k a b c : ℕ} (h : 7 * 2^k < 2^a+2^b+2^c)
    (H : 2^a+2^b+2^c ≤ 8 * 2^k) :
    (2^a = 4*2^k ∧ 2^b = 2*2^k ∧ 2^c = 2*2^k) ∨
    (2^a = 2*2^k ∧ 2^b = 4*2^k ∧ 2^c = 2*2^k) ∨
    (2^a = 2*2^k ∧ 2^b = 2*2^k ∧ 2^c = 4*2^k) := by
  have pa : 0 < 2^a := by positivity
  have pb : 0 < 2^b := by positivity
  have pc : 0 < 2^c := by positivity
  have cases (j : ℕ) (hj : 2^j < 8 * 2^k) :
      2^j ≤ 2^k ∨ 2^j = 2*2^k ∨ 2^j = 4*2^k := by
    rcases le_or_gt j k with e|e
    · exact Or.inl (Nat.pow_le_pow_right (by decide) e)
    have r : j < k+3 := by
      by_contra! he
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) he
      rw [pow_add] at hh
      omega
    have : j=k+1 ∨ j=k+2 := by omega
    rcases this with rfl|rfl <;> simp only [pow_add] <;> omega
  have ha := cases a (by omega)
  have hb := cases b (by omega)
  have hc := cases c (by omega)
  omega

end Wedge

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

open PowerSeries
variable {F H J : PowerSeries ℤ} {u v w : ZMod 2} {a b c k n : ℕ}

lemma bit_mul (F H : PowerSeries ℤ) (n : ℕ) :
    bit (F * H) n = ∑ i ∈ range (n+1), bit F i * bit H (n-i) := by
  unfold bit
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i F * coeff j H)]
  simp

lemma Peak.at_two (h : Peak F a u) (ha : a ≤ 2^k) (e : n+a = 2*2^k) :
    bit F n = u := h.top k n ha (by rw [pow_succ];omega)

lemma Peak.at_four (h : Peak F a u) (ha : a ≤ 2^k) (e : n+a = 4*2^k) :
    bit F n = u := h.top (k+1) n (by rw [pow_succ];omega) (by rw [pow_succ,pow_succ];omega)

lemma dot (i j : ℕ) (h : i+j ≤ n) (z : ZMod 2) :
    (∑ x ∈ range (n+1), ∑ y ∈ range (n-x+1),
      if x=i ∧ y=j then z else 0) = z := by
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · simp [show j < n-i+1 by omega]
  intro b _ hn
  simp [hn]

end Wedge

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

open PowerSeries

lemma G_symm (x y : Vertex) : G x y = G y x := by
  ext n
  simp only [G,coeff_mk,K_symm n x y]

lemma G_swap (x y : Vertex) : G x.swap y.swap = G x y := by
  ext n
  simp only [G,coeff_mk,K_swap]

lemma G_expand (x p : Vertex) :
    G x p = (if x=p then 1 else 0) +
      X * ∑ z ∈ (neighbors x).toFinset, G z p := by
  ext n
  rw [map_add]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul]
    by_cases h : x=p <;> simp [h,G,K_zero]
  | succ n =>
    rw [coeff_succ_X_mul,map_sum]
    simp only [G,coeff_mk,K_succ,List.sum_toFinset _ (once _)]
    split_ifs <;> simp

noncomputable def pot (S : Finset Vertex) (V : Vertex → PowerSeries ℤ) (x : Vertex) :=
  ∑ p ∈ S, G x p * V p

theorem pot_expand (S : Finset Vertex) (V : Vertex → PowerSeries ℤ)
    (hv : ∀ p, p ∉ S → V p = 0) (x : Vertex) :
    pot S V x = V x + X * ∑ z ∈ (neighbors x).toFinset, pot S V z := by
  have he : ∑ p ∈ S, (if x=p then (1:PowerSeries ℤ) else 0) * V p = V x := by
    by_cases h : x∈S
    · simp [ite_mul,h]
    · simp [ite_mul,h,hv x h]
  unfold pot
  conv_lhs =>
    enter [2,p]
    rw [G_expand,add_mul,mul_assoc,Finset.sum_mul]
  rw [sum_add_distrib,he,←Finset.mul_sum,sum_comm (s:=S)]

lemma pot_zero (S : Finset Vertex) (V : Vertex → PowerSeries ℤ)
    (hv : ∀ p, p ∉ S → V p = 0) (x : Vertex) :
    coeff 0 (pot S V x) = coeff 0 (V x) := by
  rw [pot_expand S V hv x,map_add,coeff_zero_X_mul,add_zero]

lemma pot_succ (S : Finset Vertex) (V : Vertex → PowerSeries ℤ)
    (hv : ∀ p, p ∉ S → V p = 0) (x : Vertex) (m : ℕ) :
    coeff (m+1) (pot S V x) = coeff (m+1) (V x) +
      ((neighbors x).map fun z => coeff m (pot S V z)).sum := by
  rw [pot_expand S V hv x,map_add,coeff_succ_X_mul,map_sum,List.sum_toFinset _ (once _)]

noncomputable def marks (h : Vertex → ℤ) (p : Vertex) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => T h n p)

theorem one_visit (S : Finset Vertex) (h : Vertex → ℤ) (hs : ∀ p, p ∉ S → h p = 0)
    (u : Vertex) :
    marks h u = pot S (fun p => C (h p) * G p (0,0)) u := by
  let V := fun p => C (h p) * G p (0,0)
  have hv : ∀ p, p ∉ S → V p = 0 := by intro p hp;simp [V,hs p hp]
  ext n
  change coeff n (marks h u) = coeff n (pot S V u)
  induction n generalizing u with
  | zero =>
    rw [pot_zero S V hv]
    simp only [marks,coeff_mk,T,V,coeff_C_mul,G,K_zero]
    split <;> simp
  | succ n ih =>
    rw [pot_succ S V hv]
    have eq (z : Vertex) : coeff n (pot S V z) = T h n z := by
      rw [← ih,marks,coeff_mk]
    simp only [eq]
    simp only [marks,V,coeff_C_mul,G,coeff_mk,K_out]
    rw [T,N,List.sum_map_add,List.sum_map_mul_left]

end Wedge

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

noncomputable def piece (p q : Vertex) :=
  G (0,0) p * (G p q * G q (0,0))

end Wedge

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

open PowerSeries
variable {h j : Vertex → ℤ}

lemma B_rec (hd : ∀ p, h p * j p = 0) (n : ℕ) (u : Vertex) :
    B h j (n+1) u = h u * T j (n+1) u + j u * T h (n+1) u +
      ((neighbors u).map (B h j n)).sum := by
  rw [B,T,T]
  simp only [hd u,zero_mul,zero_add,List.sum_map_add,List.sum_map_mul_left]
  have z (x : ℤ) : h u * (j u * x) = 0 := by rw [←mul_assoc,hd,zero_mul]
  have y (x : ℤ) : j u * (h u * x) = 0 := by rw [←mul_assoc,mul_comm (j u),hd,zero_mul]
  rw [mul_add,mul_add (j u),z,y,zero_add,zero_add]

noncomputable def ordered (A : Finset Vertex) (f g : Vertex → ℤ) :=
  pot A (fun p => C (f p) * marks g p)

lemma ordered_zero (A : Finset Vertex) (hf : ∀ p, p ∉ A → h p = 0)
    (hd : ∀ p, h p * j p = 0) (u : Vertex) :
    coeff 0 (ordered A h j u) = 0 := by
  rw [ordered,pot_zero _ _ (by intro p hp;simp [hf p hp]),coeff_C_mul,marks,coeff_mk,T]
  split <;> simp [hd]

lemma ordered_succ (A : Finset Vertex) (hf : ∀ p, p ∉ A → h p = 0)
    (j : Vertex → ℤ) (n : ℕ) (u : Vertex) :
    coeff (n+1) (ordered A h j u) = h u * T j (n+1) u +
      ((neighbors u).map fun v => coeff n (ordered A h j v)).sum := by
  unfold ordered
  rw [pot_succ _ _ (by intro p hp;simp [hf p hp]),coeff_C_mul,marks,coeff_mk]

theorem two_orders (A D : Finset Vertex) (hf : ∀ p, p ∉ A → h p = 0)
    (hg : ∀ p, p ∉ D → j p = 0) (hd : ∀ p, h p * j p = 0) (n : ℕ) (u : Vertex) :
    B h j n u = coeff n (ordered A h j u) + coeff n (ordered D j h u) := by
  induction n generalizing u with
  | zero =>
    rw [ordered_zero A hf hd,ordered_zero D hg (fun p => (mul_comm _ _).trans (hd p))]
    simp [B,hd]
  | succ n ih =>
    rw [B_rec hd,ordered_succ _ hf,ordered_succ _ hg]
    conv_lhs =>
      arg 2
      rw [show B h j n = _ from funext ih,List.sum_map_add]
    ring

noncomputable def pair (p q : Vertex) (h j : Vertex → ℤ) :=
  C (h p * j q) * piece p q

lemma ordered_full (A D : Finset Vertex) (h : Vertex → ℤ) (hg : ∀ p, p ∉ D → j p = 0) :
    ordered A h j (0,0) = ∑ p ∈ A, ∑ q ∈ D, pair p q h j := by
  rw [ordered,pot]
  refine sum_congr rfl fun p _ => ?_
  rw [one_visit D j hg,pot,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [pair,piece,map_mul]
  ring

lemma pair_rev (p q : Vertex) (h j : Vertex → ℤ) : pair p q h j = pair q p j h := by
  unfold pair piece
  rw [G_symm p q,G_symm (0,0) p,G_symm (0,0) q,mul_comm (h p)]
  ring

theorem polarized (A D : Finset Vertex) (hf : ∀ p, p ∉ A → h p = 0)
    (hg : ∀ p, p ∉ D → j p = 0) (hd : ∀ p, h p * j p = 0) (n : ℕ) :
    B h j n (0,0) = 2 * ∑ p ∈ A, ∑ q ∈ D, coeff n (pair p q h j) := by
  have eq : ordered D j h (0,0) = ordered A h j (0,0) := by
    rw [ordered_full D A j hf,ordered_full A D h hg,sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => pair_rev q p j h
  rw [two_orders A D hf hg hd,eq,ordered_full A D h hg,two_mul]
  simp only [map_sum]

end Wedge

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

open PowerSeries
variable {h j : Vertex → ℤ}

lemma turn (r : ℕ) (f : Vertex → ℤ) :
    (∑ p ∈ Iic (r,r), f p.swap) = ∑ p ∈ Iic (r,r), f p := by
  have act (p : Vertex) (hp : p ∈ Iic (r,r)) : p.swap ∈ Iic (r,r) := by
    obtain ⟨a,b⟩ : p.1 ≤ r ∧ p.2 ≤ r := mem_Iic.mp hp
    exact mem_Iic.mpr ⟨b,a⟩
  exact sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) act act
    (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p) (fun _ _ => rfl)

lemma halve (r : ℕ) (f : Vertex → ℤ) (hs : ∀ p : Vertex, f p.swap = f p)
    (hz : ∀ p : Vertex, p.1=p.2 → f p=0) :
    (∑ p ∈ Iic (r,r), f p) = 2 * ∑ p ∈ Iic (r,r) with p.2 < p.1, f p := by
  let H := fun p : Vertex => if p.2 < p.1 then f p else 0
  rw [sum_filter,two_mul]
  change _ = (∑ p ∈ Iic (r,r), H p) + ∑ p ∈ Iic (r,r), H p
  conv_rhs => arg 2; rw [←turn r H]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [H,Prod.fst_swap,Prod.snd_swap,hs]
  rcases lt_trichotomy p.1 p.2 with l|e|g
  · simp [l,l.not_gt]
  · simp [hz p e]
  · simp [g,g.not_gt]

lemma turn_pair (ha : ∀ p : Vertex, h p.swap = -h p)
    (hb : ∀ p : Vertex, j p.swap = -j p) (p q : Vertex) :
    pair p.swap q.swap h j = pair p q h j := by
  have l := G_swap (0,0) p
  have r := G_swap q (0,0)
  rw [show ((0,0):Vertex).swap = (0,0) from rfl] at l r
  rw [pair,pair,piece,piece,ha,hb,neg_mul_neg,l,r,G_swap]

theorem folded {r s : ℕ} (hf : ∀ p, p ∉ Iic (r,r) → h p = 0)
    (hg : ∀ p, p ∉ Iic (s,s) → j p = 0) (hd : ∀ p, h p * j p = 0)
    (ha : ∀ p : Vertex, h p.swap = -h p) (hb : ∀ p : Vertex, j p.swap = -j p)
    (n : ℕ) : B h j n (0,0) =
    4 * ∑ p ∈ Iic (r,r) with p.2 < p.1, ∑ q ∈ Iic (s,s), coeff n (pair p q h j) := by
  let f := fun p => ∑ q ∈ Iic (s,s), coeff n (pair p q h j)
  have ss (p : Vertex) : f p.swap = f p := by
    unfold f
    rw [←turn s (fun q => coeff n (pair p.swap q h j))]
    simp only [turn_pair ha hb]
  have z (p : Vertex) (hp : p.1=p.2) : f p=0 := by
    have e : p.swap=p := Prod.ext hp.symm hp
    have hh := ha p
    rw [e] at hh
    have hz : h p = 0 := by omega
    simp [f,pair,hz]
  rw [polarized _ _ hf hg hd]
  change 2 * ∑ p ∈ Iic (r,r), f p = _
  rw [halve r f ss z,←mul_assoc]
  rfl

end Wedge

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

def second (f : Vertex → Bool) (n : ℕ) :=
  ((walkSums f n (0,0)).map (fun x : ℕ => (x:ℤ)^2)).sum

lemma unequal_bit (a b : Bool) (h : a ≠ b) :
    (((a.toNat:ℤ)-b.toNat:ℤ) : ZMod 2) = 1 := by
  cases a <;> cases b <;> first | exact (h rfl).elim | decide

lemma disjoint (a b c d : Bool)
    (e : a.toNat+b.toNat=c.toNat+d.toNat) :
    ((a.toNat:ℤ)-c.toNat) * ((c.toNat:ℤ)-b.toNat) = 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

lemma residue {x z : ℤ} (he : x=4*z) (ho : (z : ZMod 2) = 1) :
    ∃ t : ℤ, x = 8*t+4 := by
  have hr : ((z-1:ℤ) : ZMod 2)=0 := by simp [ho]
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr
  norm_num at ht
  exact ⟨t,by omega⟩

end Wedge

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

lemma adj_bound {u v : Vertex} (h : u ∈ neighbors v) :
    u.1+u.2 ≤ v.1+v.2+1 ∧ v.1+v.2 ≤ u.1+u.2+1 := by
  obtain ⟨i,j⟩ := u
  obtain ⟨a,b⟩ := v
  simp only [neighbors] at h ⊢
  split_ifs at h <;> simp at h <;> omega

lemma no_return (f : Vertex → Bool) (m : ℕ) (u : Vertex) (hu : m < u.1+u.2) :
    walkSums f m u = 0 := by
  induction m generalizing u with
  | zero =>
    have hn : u ≠ (0,0) := by rintro rfl;simp at hu
    simp [walkSums,hn]
  | succ m ih =>
    rw [walkSums]
    have eq : ((neighbors u : List Vertex) : Multiset Vertex).bind (walkSums f m) =
        ((neighbors u : List Vertex) : Multiset Vertex).bind (fun _ => (0 : Multiset ℕ)) := by
      apply Multiset.bind_congr
      intro v hv
      have := adj_bound (show v ∈ neighbors u from Multiset.mem_coe.mp hv)
      exact ih v (by omega)
    rw [eq]
    simp

lemma local_walk {f g : Vertex → Bool} {r : ℕ}
    (h : ∀ p : Vertex, p.1+p.2 ≤ r → f p=g p) (m : ℕ) (u : Vertex)
    (hu : m + (u.1+u.2) ≤ 2*r) : walkSums f m u = walkSums g m u := by
  induction m generalizing u with
  | zero =>
    by_cases hz : u=(0,0)
    · subst u; rw [walkSums,walkSums,h _ (by simp)]
    · simp [walkSums,hz]
  | succ m ih =>
    by_cases hr : u.1+u.2 ≤ r
    · rw [walkSums,walkSums,h _ hr]
      congr 1
      apply Multiset.bind_congr
      intro v hv
      have := adj_bound (show v ∈ neighbors u from Multiset.mem_coe.mp hv)
      exact ih v (by omega)
    · rw [no_return f _ _ (by omega),no_return g _ _ (by omega)]

def crop (f : Vertex → Bool) (n : ℕ) (p : Vertex) :=
  if p.1+p.2 ≤ n then f p else false

lemma crop_eq (f : Vertex → Bool) (n : ℕ) :
    second (crop f n) (2*n) = second f (2*n) := by
  unfold second
  rw [local_walk (g:=f) (r:=n) (f:=crop f n) (by intro p hp;simp [crop,hp])
    (2*n) (0,0) (by simp)]

end Wedge

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

lemma choose_wrap (k i c : ℕ) (hi : i < 2^k) (hc : c ≤ 2^k) :
    (((2^k-c).choose i : ℕ) : ZMod 2) = ((c+i-1).choose i : ZMod 2) := by
  induction i generalizing c with
  | zero => simp
  | succ i ih =>
    induction c with
    | zero =>
      rw [Nat.zero_add,Nat.add_sub_cancel,Nat.choose_eq_zero_of_lt (by omega : i < i+1),
        Nat.sub_zero,Nat.cast_zero]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr
        (Nat.prime_two.dvd_choose_pow (by omega) hi.ne)
    | succ c ihc =>
      have u := ihc (by omega)
      have v := ih (c+1) (by omega) hc
      rw [show 2^k-c=2^k-(c+1)+1 by omega,Nat.choose_succ_succ,Nat.cast_add] at u
      rw [show c+1+(i+1)-1=(c+i)+1 by omega,Nat.choose_succ_succ,Nat.cast_add]
      rw [show c+(i+1)-1=c+i by omega] at u
      rw [show c+1+i-1=c+i by omega] at v
      rw [←u,←v,←add_assoc,CharTwo.add_self_eq_zero,zero_add]

lemma left_short (n b c : ℕ) :
    K (n+b) (n+c,0) (c,b) = ((n+b).choose b : ℤ) := by
  suffices ∀ m n b, n+b=m → ∀ t, K m (n+c,t) (c,t+b) = (m.choose b : ℤ) by
    simpa using this (n+b) n b rfl 0
  intro m
  induction m with
  | zero =>
    intro i j h t
    obtain rfl : i=0 := by omega
    obtain rfl : j=0 := by omega
    simp [K_zero]
  | succ m ih =>
    intro i j h t
    have z (x y : ℕ) (hx : m < x-c+(c-x)+(y-(t+j))+(t+j-y)) :
        K m (x,y) (c,t+j) = 0 := by
      by_contra hn
      have := K_near hn
      simp only at this
      omega
    have e₁ := z (i+c+1) t (by omega)
    have e₂ (ht : t≠0) := z (i+c) (t-1) (by omega)
    have leg : (if i+c=0 then (0:ℤ) else K m (i+c-1,t) (c,t+j)) =
        (m.choose j : ℤ) := by
      cases i with
      | zero =>
        rw [Nat.choose_eq_zero_of_lt (by omega : m < j),Nat.cast_zero]
        split
        · rfl
        exact z _ _ (by omega)
      | succ i =>
        rw [if_neg (by omega),show i+1+c-1=i+c by omega]
        exact ih i j (by omega) t
    have stepup : K m (i+c,t+1) (c,t+j) =
        if j=0 then 0 else (m.choose (j-1) : ℤ) := by
      cases j with
      | zero => simp only [if_true];exact z _ _ (by omega)
      | succ j =>
        rw [if_neg (by omega),show t+(j+1)=t+1+j by omega,Nat.add_sub_cancel]
        exact ih i j (by omega) (t+1)
    have recur : ((m+1).choose j : ℤ) =
        (if j=0 then 0 else (m.choose (j-1) : ℤ)) + (m.choose j : ℤ) := by
      cases j <;> simp [Nat.choose_succ_succ]
    have line : K (m+1) (i+c,t) (c,t+j) =
        K m (i+c+1,t) (c,t+j) + K m (i+c,t+1) (c,t+j) +
        (if i+c=0 then 0 else K m (i+c-1,t) (c,t+j)) +
        (if t=0 then 0 else K m (i+c,t-1) (c,t+j)) := by
      rw [K_succ]
      simp only [neighbors]
      split_ifs <;> simp <;> ring
    rw [line,e₁,leg,stepup,zero_add,recur]
    split_ifs <;> simp_all only [add_zero] <;> first | rfl | rw [e₂ (by assumption),add_zero]

end Wedge

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

open PowerSeries
variable {F H J : PowerSeries ℤ} {u v w : ZMod 2} {a b c k n : ℕ}

structure Gate (F : PowerSeries ℤ) (d k : ℕ) (u : ZMod 2) : Prop where
  loc : ∀ n : ℕ, bit F n ≠ 0 → ∃ j : ℕ, n < 2^j ∧ 2^j ≤ n+d
  at_two : ∀ {n}, d ≤ 2^k → n+d = 2*2^k → bit F n = u
  at_four : ∀ {n}, d ≤ 2^k → n+d = 4*2^k → bit F n = u

lemma Peak.gate (h : Peak F a u) (k : ℕ) : Gate F a k u :=
  ⟨h.loc,fun ha he => h.at_two ha he, fun ha he => h.at_four ha he⟩

namespace Gate

lemma only_three (hF : Gate F a k u) (hH : Gate H b k v) (hJ : Gate J c k w)
    (hs : a+b+c < 2^k) {i j l : ℕ} (he : i+j+l+a+b+c = 8*2^k)
    (hn : bit F i * bit H j * bit J l ≠ 0) :
    (i+a = 4*2^k ∧ j+b = 2*2^k) ∨ (i+a = 2*2^k ∧ j+b = 4*2^k) ∨
    (i+a = 2*2^k ∧ j+b = 2*2^k) := by
  obtain ⟨r,hr,hr'⟩ := hF.loc i (fun e => hn (by rw [e];ring))
  obtain ⟨s,hs₁,hs'⟩ := hH.loc j (fun e => hn (by rw [e];ring))
  obtain ⟨t,ht,ht'⟩ := hJ.loc l (fun e => hn (by rw [e];ring))
  have hd := dyadic (k:=k) (a:=r) (b:=s) (c:=t) (by omega) (by omega)
  omega

lemma entries (hF : Gate F a k u) (hH : Gate H b k v) (hJ : Gate J c k w)
    (hs : a+b+c < 2^k) {i j l : ℕ} (he : i+j+l+a+b+c = 8*2^k) :
    bit F i * bit H j * bit J l =
      (if i=4*2^k-a ∧ j=2*2^k-b then u*v*w else 0) +
      (if i=2*2^k-a ∧ j=4*2^k-b then u*v*w else 0) +
      (if i=2*2^k-a ∧ j=2*2^k-b then u*v*w else 0) := by
  have ha : a ≤ 2^k := by omega
  have hb : b ≤ 2^k := by omega
  have hc : c ≤ 2^k := by omega
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇ <;> try omega
  · rw [hF.at_four ha (by omega),hH.at_two hb (by omega),hJ.at_two hc (by omega)]
    simp
  · rw [hF.at_two ha (by omega),hH.at_four hb (by omega),hJ.at_two hc (by omega)]
    simp
  · rw [hF.at_two ha (by omega),hH.at_two hb (by omega),hJ.at_four hc (by omega)]
    simp
  · simp only [add_zero]
    by_contra hn
    have := only_three hF hH hJ hs he hn
    omega

theorem three (hF : Gate F a k u) (hH : Gate H b k v) (hJ : Gate J c k w)
    (hs : a+b+c < 2^k) (he : n+a+b+c = 8*2^k) :
    bit (F * (H * J)) n = u*v*w := by
  rw [bit_mul]
  simp only [bit_mul,Finset.mul_sum,←mul_assoc]
  have e : (∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1),
      bit F i * bit H j * bit J (n-i-j)) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1),
        ((if i=4*2^k-a ∧ j=2*2^k-b then u*v*w else 0) +
         (if i=2*2^k-a ∧ j=4*2^k-b then u*v*w else 0) +
         (if i=2*2^k-a ∧ j=2*2^k-b then u*v*w else 0)) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hi hj
    exact entries hF hH hJ hs (by omega)
  rw [e]
  simp only [Finset.sum_add_distrib]
  rw [dot _ _ (by omega),dot _ _ (by omega),dot _ _ (by omega)]
  simp [CharTwo.add_self_eq_zero]

end Gate

end Wedge

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

lemma ruled_out (n a b c d : ℕ)
    (h : n < a-c+(c-a)+(b-d)+(d-b)) : K n (a,b) (c,d) = 0 := by
  by_contra hn
  have hh := K_near hn
  simp only at hh
  omega

lemma ray {a b k n t : ℕ} (ht : t=2^k) (hab : b<a) (h : n+(a-b+2) ≤ t) :
    (K (t+n) (0,0) (a,b) : ZMod 2) = (K n (t-2,0) (a,b) : ZMod 2) := by
  rw [step_power ht n 0 0 a b (by omega) (by omega)]
  simp only [zero_add,Nat.sub_zero]
  rw [ruled_out n t 0 a b (by omega),ruled_out n 0 t a b (by omega),
    ruled_out n 0 (t-2) a b (by omega)]
  simp

lemma ray_top {a b m k L : ℕ} (hab : b<a) (hl : a-b+2 ≤ L)
    (ht : a+2 ≤ 2^k) (hd : L ≤ 2^k) (he : m+L=2*2^k) :
    bit (G (0,0) (a,b)) m =
      if a-b+2=L then ((a+1).choose b : ZMod 2) else 0 := by
  let n := m-2^k
  have em : m=2^k+n := by unfold n;omega
  rw [bit_G,em,ray (k:=k) rfl hab (by omega)]
  split_ifs with h
  · have ee : K n (2^k-2,0) (a,b) = (n.choose b : ℤ) := by
      convert left_short (2^k-2-a) b a using 2 <;> first | omega | (congr 1; omega)
    rw [ee,Int.cast_natCast,show n = 2^k-L by omega,
      choose_wrap k b L (by omega) hd,show L+b-1=a+1 by omega]
  rw [ruled_out _ _ _ _ _ (by omega),Int.cast_zero]

lemma ray_gate (a b k L : ℕ) (hab : b<a) (hl : a-b+2 ≤ L)
    (ht : a+2 ≤ 2^k) :
    Gate (G (0,0) (a,b)) L k
      (if a-b+2=L then ((a+1).choose b : ZMod 2) else 0) := by
  refine ⟨?_,fun hd he => ray_top hab hl ht hd he,?_⟩
  · intro m hm
    rw [bit_G] at hm
    by_cases hz : m = 0
    · exact ⟨0,by simp [hz],by simp only [pow_zero]; omega⟩
    let j := Nat.log 2 m
    have le : 2^j ≤ m := Nat.pow_log_le_self _ hz
    have lt : m < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    refine ⟨j+1,lt,?_⟩
    rw [pow_succ]
    by_contra! hmax
    let n := m-2^j
    have em : m=2^j+n := by unfold n;omega
    rw [em,ray (k:=j) rfl hab (by omega),ruled_out _ _ _ _ _ (by omega),Int.cast_zero] at hm
    exact hm rfl
  intro m hd he
  exact ray_top (k:=k+1) hab hl (by rw [pow_succ];omega) (by rw [pow_succ];omega)
    (by rw [pow_succ];omega)

end Wedge

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

def zone (r b : ℕ) (p : Vertex) :=
  max p.1 p.2 ≤ r ∧ max p.1 p.2 + b ≤ r + min p.1 p.2

lemma oblique {r s b n k : ℕ} (p q : Vertex)
    (hr : b<r) (hs : b < s) (hp : zone r b p) (hq : zone s b q)
    (hx : p.2 < p.1) (hy : q.2 ≠ q.1)
    (hu : ((r+1).choose b : ZMod 2) = 1) (hv : ((s+1).choose b : ZMod 2) = 1)
    (h : 2*(r+s+3-b) < 2^k) (e : n+2*(r+s+3-b) = 8*2^k) :
    bit (piece p q) n = if p=(r,b) ∧ q=(s,b) then 1 else 0 := by
  obtain ⟨a,y⟩ := p
  obtain ⟨c,d⟩ := q
  simp only [zone] at hp hq
  change y<a at hx
  change d ≠ c at hy
  let L := r-b+2
  let M := s-b+2
  let J := r+s+2
  have P := ray_gate a y k L hx (by unfold L;omega) (by omega)
  have Q := (edge (a:=a) (b:=y) (c:=c) (d:=d) (B:=J) (by unfold J;omega)
    (by unfold J;omega)).gate k
  have DJ : ¬(y+d+2=J ∧ a=c) := by unfold J; omega
  rw [if_neg DJ,add_zero] at Q
  have E : n+L+J+M=8*2^k := by unfold L J M;omega
  have S : L+J+M < 2^k := by unfold L J M;omega
  rw [piece,G_symm (c,d) (0,0)]
  rcases lt_or_gt_of_ne hy with hdc|hdc
  · have R := ray_gate c d k M hdc (by unfold M;omega) (by omega)
    rw [Gate.three P Q R S E]
    simp only [Prod.mk.injEq]
    by_cases h₁ : a=r ∧ y=b ∧ c=s ∧ d=b
    · rcases h₁ with ⟨rfl,rfl,rfl,rfl⟩
      simp [L,M,J,hu,hv]
    rw [if_neg (show ¬((a=r ∧ y=b) ∧ c=s ∧ d=b) by tauto)]
    by_cases h₂ : a+c+2=J ∧ y=d
    · have h₃ : ¬(a-y+2=L) := by unfold J at h₂;unfold L;omega
      rw [if_neg h₃,zero_mul,zero_mul]
    rw [if_neg h₂,mul_zero,zero_mul]
  · have R := ray_gate d c k M hdc (by unfold M;omega) (by omega)
    have sw := G_swap (0,0) (c,d)
    change G (0,0) (d,c) = G (0,0) (c,d) at sw
    rw [sw] at R
    rw [Gate.three P Q R S E]
    have hn : ¬ (a+c+2=J ∧ y=d) := by unfold J;omega
    have hc : (c,d) ≠ (s,b) := by simp;omega
    rw [if_neg hn,mul_zero,zero_mul]
    simp [hc]

end Wedge

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

open PowerSeries
variable {h j : Vertex → ℤ}

lemma in_square {r b : ℕ} {u : Vertex} (hf : ∀ p, ¬zone r b p → h p = 0)
    (hu : u ∉ Iic (r,r)) : h u = 0 :=
  hf u (fun hp => hu (mem_Iic.mpr (max_le_iff.mp hp.1)))

theorem oblique_signal {r s b k n : ℕ} (hr : b<r) (hs : b < s)
    (hf : ∀ p, ¬zone r b p → h p = 0)
    (hg : ∀ p, ¬zone s b p → j p = 0) (hd : ∀ p, h p * j p = 0)
    (ha : ∀ p : Vertex, h p.swap = -h p) (hb : ∀ p : Vertex, j p.swap = -j p)
    (hl : (h (r,b) : ZMod 2) = 1) (hm : (j (s,b) : ZMod 2) = 1)
    (hu : ((r+1).choose b : ZMod 2) = 1) (hv : ((s+1).choose b : ZMod 2) = 1)
    (big : 2*(r+s+3-b) < 2^k) (eq : n+2*(r+s+3-b)=8*2^k) :
    ∃ z : ℤ, B h j n (0,0) = 4*z ∧ (z : ZMod 2)=1 := by
  refine ⟨_,folded (r:=r) (s:=s) (fun _ => in_square hf) (fun _ => in_square hg)
    hd ha hb n,?_⟩
  rw [Int.cast_sum]
  have entry (p q : Vertex) (lt : p.2 < p.1) :
      ((coeff n (pair p q h j) : ℤ) : ZMod 2) =
      if p=(r,b) ∧ q=(s,b) then 1 else 0 := by
    have H (hp : h p=0) : p≠(r,b) := by
      rintro rfl
      simp [hp] at hl
    have J (hq : j q=0) : q≠(s,b) := by
      rintro rfl
      simp [hq] at hm
    by_cases ph : h p=0
    · simp [pair,ph,H ph]
    by_cases qh : j q=0
    · simp [pair,qh,J qh]
    have hn : q.2 ≠ q.1 := by
      intro he
      have hh := hb q
      rw [show q.swap=q from Prod.ext he he.symm] at hh
      omega
    rw [pair,coeff_C_mul,Int.cast_mul,Int.cast_mul,←bit,oblique p q hr hs
      (by by_contra ht;exact ph (hf p ht)) (by by_contra ht;exact qh (hg q ht)) lt hn hu hv big eq]
    split_ifs with h
    · rw [h.1,h.2,hl,hm,one_mul,one_mul]
    rw [mul_zero]
  have he : ((r,b):Vertex) ∈ (Iic (r,r)).filter (fun p => p.2 < p.1) :=
    mem_filter.mpr ⟨mem_Iic.mpr ⟨le_rfl,hr.le⟩,hr⟩
  have he' : ((s,b):Vertex) ∈ Iic (s,s) := mem_Iic.mpr ⟨le_rfl,hs.le⟩
  rw [sum_eq_single_of_mem (r,b) he]
  · rw [Int.cast_sum]
    simp_rw [entry (r,b) _ hr]
    simp [he']
  intro p hp hn
  rw [Int.cast_sum]
  exact sum_eq_zero fun q _ => by rw [entry _ _ (mem_filter.mp hp).2];simp [hn]

end Wedge

namespace Wedge
open OMA.S_mo_462058 Quarter OMA.Sol_mo_462058_R1_H2_R1_H2
open Finset

theorem bent_signal (f g : Vertex → Bool)
    (h : ∀ p : Vertex, (f p).toNat + (f p.swap).toNat =
      (g p).toNat + (g p.swap).toNat)
    {r s b n k : ℕ} (hr : b < r) (hs : b < s)
    (hx : f (r,b) ≠ g (r,b)) (hy : g (s,b) ≠ f (b,s))
    (hf : ∀ p : Vertex, ¬zone r b p → f p=g p)
    (hg : ∀ p : Vertex, ¬zone s b p → g p=f p.swap)
    (hu' : ((r+1).choose b : ZMod 2) = 1) (hv' : ((s+1).choose b : ZMod 2) = 1)
    (big : 2*(r+s+3-b) < 2^k) (eq : n+(2*(r+s+3-b))=8*2^k) :
    ∃ z : ℤ, second f n - second g n = 4*z ∧ (z : ZMod 2) = 1 := by
  let F := fun p => ((f p).toNat : ℤ)
  let J := fun p => ((g p).toNat : ℤ)
  have he (v : Vertex) : F v + F v.swap = J v + J v.swap := by
    unfold F J
    exact_mod_cast h v
  rw [second,second,sq_ws,sq_ws,moment_diff F J he]
  refine oblique_signal hr hs ?_ ?_ ?_ ?_ ?_ (unequal_bit _ _ hx) (unequal_bit _ _ hy) hu' hv' big eq
  · intro p hp
    have hh := hf p hp
    simp [F,J,hh]
  · intro p hp
    have hh := hg p hp
    simp [F,J,hh]
  · exact fun p => disjoint _ _ _ _ (h p)
  · intro p; have := he p;omega
  · intro p; rw [Prod.swap_swap];have := he p;omega

theorem large_signal (f g : Vertex → Bool) {r s b n k : ℕ}
    (h : ∀ p : Vertex, p.1+p.2 ≤ n → (f p).toNat + (f p.swap).toNat =
      (g p).toNat + (g p.swap).toNat)
    (hr : b < r) (hs : b < s)
    (hx : f (r,b) ≠ g (r,b)) (hy : g (s,b) ≠ f (b,s))
    (hf : ∀ p : Vertex, p.1+p.2 ≤ n → ¬zone r b p → f p=g p)
    (hg : ∀ p : Vertex, p.1+p.2 ≤ n → ¬zone s b p → g p=f p.swap)
    (hu' : ((r+1).choose b : ZMod 2) = 1) (hv' : ((s+1).choose b : ZMod 2) = 1)
    (big : 2*(r+s+3-b) < 2^k) (eq : 2*n+(2*(r+s+3-b))=8*2^k) :
    ∃ t : ℤ, second f (2*n) - second g (2*n) = 8*t+4 := by
  have hc (p : Vertex) : (crop f n p).toNat + (crop f n p.swap).toNat =
      (crop g n p).toNat + (crop g n p.swap).toNat := by
    by_cases hp : p.1+p.2 ≤ n
    · simpa only [crop,Prod.fst_swap,Prod.snd_swap,add_comm p.2 p.1,if_pos hp] using h p hp
    · simp [crop,add_comm p.2 p.1,hp]
  have F (p : Vertex) (hp : ¬zone r b p) : crop f n p = crop g n p := by
    unfold crop
    split
    · exact hf p (by assumption) hp
    rfl
  have H (p : Vertex) (hp : ¬zone s b p) : crop g n p = crop f n p.swap := by
    by_cases he : p.1+p.2 ≤ n
    · simp [crop,add_comm p.2 p.1,he,hg p he hp]
    · simp [crop,add_comm p.2 p.1,he]
  have hu : crop f n (r,b) ≠ crop g n (r,b) := by simpa [crop,show r+b ≤ n by omega] using hx
  have hv : crop g n (s,b) ≠ crop f n (b,s) := by simpa [crop,show s+b ≤ n by omega,show b+s ≤ n by omega] using hy
  obtain ⟨z,hz,hodd⟩ := bent_signal _ _ hc hr hs hu hv F H hu' hv' big eq
  rw [crop_eq,crop_eq] at hz
  exact residue hz hodd

end Wedge

theorem Wedge.detect : OMA.R_mo_462058_R1_H2_R1_H4_R1.H1 := by
  intro f g r s b n k h hr hs hx hy hf hg hu hv big eq
  apply Wedge.large_signal f g h hr hs hx hy _ _ hu hv big eq
  · intro p hp hz
    by_contra hn
    exact hz (hf p hp hn)
  · intro p hp hz
    by_contra hn
    exact hz (hg p hp hn)

theorem OMA.solution : OMA.R_mo_462058_R1_H2_R1_H4_R1.H1 := Wedge.detect
