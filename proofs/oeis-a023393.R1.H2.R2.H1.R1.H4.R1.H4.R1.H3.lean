import OMAReductions.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Piecewise
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Fin.Rev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.NormNum

/-!
Antipodal 28-unit-disk packing, seven saturated outer pairs.
This proves only the high radial subband [3.793,3.796), by an exact radial
split tree and signed angular cycle certificates for all matching charts.
Credit: @science-prince (Dot / Deeper, GPT-6.2 Sol max), the exact parent
reductions #362208 and #360655, and the original OEIS A023393 problem.
-/



namespace A023393ClippedCorner
noncomputable section
open Set

def g (k t : ℝ) : ℝ := Real.exp t + k * Real.exp (-t)

theorem neg_exp_deriv (x : ℝ) :
    HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
  have he : Real.exp ∘ (fun t : ℝ => -t) = (fun t : ℝ => Real.exp (-t)) := rfl
  have hh := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg' (x := x))
  rw [he,mul_neg_one] at hh
  exact hh

theorem g_deriv (k x : ℝ) :
    HasDerivAt (g k) (Real.exp x-k*Real.exp (-x)) x := by
  have he : Real.exp + (fun t : ℝ => k*Real.exp (-t)) = g k := rfl
  have hh := (Real.hasDerivAt_exp x).add ((neg_exp_deriv x).const_mul k)
  rw [he,mul_neg,← sub_eq_add_neg] at hh
  exact hh

theorem g_deriv2 (k x : ℝ) :
    HasDerivAt (fun t => Real.exp t-k*Real.exp (-t)) (g k x) x := by
  have he : Real.exp - (fun t : ℝ => k*Real.exp (-t)) =
      (fun t : ℝ => Real.exp t-k*Real.exp (-t)) := rfl
  have hh := (Real.hasDerivAt_exp x).sub ((neg_exp_deriv x).const_mul k)
  rw [he,mul_neg,sub_neg_eq_add] at hh
  exact hh

theorem g_convex {s : Set ℝ} (k : ℝ) (hs : Convex ℝ s)
    (hg : ∀ x ∈ s, 0 ≤ g k x) : ConvexOn ℝ s (g k) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun t => Real.exp t-k*Real.exp (-t)) (f'' := g k) hs
    (fun x _ => (g_deriv k x).continuousAt.continuousWithinAt)
    (fun x _ => (g_deriv k x).hasDerivWithinAt)
    (fun x _ => (g_deriv2 k x).hasDerivWithinAt)
    (fun x hx => hg x (interior_subset hx))

theorem g_mul_exp (k t : ℝ) : g k t * Real.exp t = (Real.exp t)^2+k := by
  have ht : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  rw [g,Real.exp_neg]
  field_simp [ht]

theorem clip_g_convex (k : ℝ) : ConvexOn ℝ univ (fun x => max 0 (g k x)) := by
  by_cases hk : 0 ≤ k
  · have hpos (x : ℝ) : 0 ≤ g k x :=
      add_nonneg (Real.exp_pos x).le (mul_nonneg hk (Real.exp_pos _).le)
    exact (g_convex k convex_univ (fun x _ => hpos x)).congr
      (fun x _ => (max_eq_right (hpos x)).symm)
  · have hk' : 0 < -k := neg_pos.mpr (lt_of_not_ge hk)
    let r := Real.sqrt (-k)
    let e := Real.log r
    have hr : 0 < r := Real.sqrt_pos.2 hk'
    have hr2 : r^2 = -k := Real.sq_sqrt hk'.le
    have he : Real.exp e = r := Real.exp_log hr
    have hl (x : ℝ) (hxe : x ≤ e) : g k x ≤ 0 := by
      have hh : Real.exp x ≤ r := by rw [← he]; exact Real.exp_le_exp.2 hxe
      have h2 := (sq_le_sq₀ (Real.exp_pos x).le hr.le).2 hh
      apply nonpos_of_mul_nonpos_left _ (Real.exp_pos x)
      rw [g_mul_exp]
      linarith only [hr2,h2]
    have hu (x : ℝ) (hex : e ≤ x) : 0 ≤ g k x := by
      have hh : r ≤ Real.exp x := by rw [← he]; exact Real.exp_le_exp.2 hex
      have h2 := (sq_le_sq₀ hr.le (Real.exp_pos x).le).2 hh
      apply nonneg_of_mul_nonneg_left _ (Real.exp_pos x)
      rw [g_mul_exp]
      linarith only [hr2,h2]
    have hm : Monotone (g k) := by
      intro x y hxy
      exact add_le_add (Real.exp_le_exp.2 hxy)
        (mul_le_mul_of_nonpos_left (Real.exp_le_exp.2 (neg_le_neg hxy)) (le_of_not_ge hk))
    have H := convexOn_univ_piecewise_Iic_of_antitoneOn_Iic_monotoneOn_Ici
      (e := e) (f := fun _ : ℝ => (0 : ℝ)) (g := g k)
      (convexOn_const 0 (convex_Iic e))
      (g_convex k (convex_Ici e) hu)
      (fun _ _ _ _ _ => le_rfl)
      (hm.monotoneOn _)
      (le_antisymm (hu e le_rfl) (hl e le_rfl))
    refine H.congr ?_
    intro x _
    by_cases hx : x ≤ e
    · simp [Set.piecewise,hx,max_eq_left (hl x hx)]
    · simp [Set.piecewise,hx,max_eq_right (hu x (le_of_not_ge hx))]

theorem arccos_half_range {x : ℝ} (hx : 0 ≤ x) :
    Real.arccos x ∈ Icc (0:ℝ) (Real.pi/2) :=
  ⟨Real.arccos_nonneg x, by rw [←Real.arccos_zero]; exact Real.arccos_le_arccos hx⟩

theorem concave_arccos01 : ConcaveOn ℝ (Icc (0:ℝ) 1) Real.arccos := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy u v hu hv huv
  have xI := arccos_half_range hx.1
  have yI := arccos_half_range hy.1
  have zI := (convex_Icc (0:ℝ) 1) hx hy hu hv huv
  have wI := (convex_Icc (0:ℝ) (Real.pi/2)) xI yI hu hv huv
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) (Real.pi/2)) : t ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans ht.1, ht.2⟩
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) (Real.pi/2)) : t ∈ Icc (0:ℝ) Real.pi :=
    ⟨ht.1, ht.2.trans (by linarith only [Real.pi_pos])⟩
  have hc := strictConcaveOn_cos_Icc.concaveOn.2
    (ha _ xI) (ha _ yI) hu hv huv
  rw [Real.cos_arccos (by linarith only [hx.1]) hx.2,
    Real.cos_arccos (by linarith only [hy.1]) hy.2] at hc
  apply (Real.strictAntiOn_cos.le_iff_ge (hb _ (arccos_half_range zI.1)) (hb _ wI)).1
  rw [Real.cos_arccos (by linarith only [zI.1]) zI.2]
  exact hc

def cosarg (a b : ℝ) : ℝ := (a^2+b^2-4)/(2*a*b)

def angular (a b : ℝ) : ℝ := Real.arccos (max 0 (cosarg a b))

theorem angular_symm (a b : ℝ) : angular a b = angular b a := by
  have H : cosarg a b = cosarg b a := by
    unfold cosarg
    rw [add_comm (a^2) (b^2),mul_assoc 2 a b,mul_assoc 2 b a,mul_comm a b]
  simp only [angular,H]

theorem angular_lower (a b : ℝ) : angular a b ≤ Real.arccos (cosarg a b) :=
  Real.arccos_le_arccos (le_max_right _ _)

theorem angular_log_concave {s : Set ℝ} {b : ℝ} (hb : 0 < b) (hs : Convex ℝ s)
    (hband : ∀ t ∈ s, |Real.exp t-b| ≤ 2) :
    ConcaveOn ℝ s (fun x => angular (Real.exp x) b) := by
  let c : ℝ → ℝ := fun x => max 0 (cosarg (Real.exp x) b)
  have hb' : b ≠ 0 := hb.ne'
  have c0 : 0 ≤ (1:ℝ)/(2*b) := by positivity
  have H : ConvexOn ℝ univ (fun t => (1/(2*b))*max 0 (g (b^2-4) t)) := by
    simpa only [smul_eq_mul] using (clip_g_convex (b^2-4)).smul c0
  have eq (t : ℝ) : (1/(2*b))*max 0 (g (b^2-4) t) = c t := by
    have G : (1/(2*b))*g (b^2-4) t = cosarg (Real.exp t) b := by
      have ht : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      rw [g,cosarg,Real.exp_neg]
      field_simp [hb',ht]
      ring
    unfold c
    by_cases hs' : 0 ≤ g (b^2-4) t
    · rw [max_eq_right hs',←G,max_eq_right (mul_nonneg c0 hs')]
    · have hn := le_of_not_ge hs'
      rw [max_eq_left hn,←G,max_eq_left (mul_nonpos_of_nonneg_of_nonpos c0 hn),mul_zero]
  have hcv : ConvexOn ℝ s c := (H.congr (fun t _ => eq t)).subset (subset_univ _) hs
  have mem (t : ℝ) (ht : t ∈ s) : c t ∈ Icc (0:ℝ) 1 := by
    have hg := hband t ht
    have hp : 0 < 2*Real.exp t*b := by positivity
    have Q : (Real.exp t-b)^2 ≤ (2:ℝ)^2 :=
      sq_le_sq.mpr (by simpa using hg)
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    unfold cosarg
    refine (div_le_iff₀ hp).2 ?_
    nlinarith only [Q]
  refine ⟨hs, ?_⟩
  intro x hx y hy u v hu hv huv
  exact (concave_arccos01.2 (mem x hx) (mem y hy) hu hv huv).trans
    (Real.arccos_le_arccos (hcv.2 hx hy hu hv huv))

/-- Coordinate-wise concavity suffices: no joint concavity assumption is made. -/
theorem lower_corner {ι : Type} [DecidableEq ι] (F : (ι → ℝ) → ℝ) (l h x : ι → ℝ)
    (hx : ∀ i, x i ∈ Icc (l i) (h i))
    (hstep : ∀ (i : ι) (y : ι → ℝ), (∀ j, y j ∈ Icc (l j) (h j)) →
      ConcaveOn ℝ (Icc (l i) (h i)) (fun t => F (Function.update y i t)))
    (s : Finset ι) :
    ∃ y : ι → ℝ, (∀ j, y j ∈ Icc (l j) (h j)) ∧
      (∀ i ∈ s, y i = l i ∨ y i = h i) ∧ F y ≤ F x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x, hx, by simp, le_rfl⟩
  | @insert i s hi ih =>
    obtain ⟨z, hz, hzcorner, hzle⟩ := ih
    have hli : l i ≤ h i := (hx i).1.trans (hx i).2
    have hl0 : l i ∈ Icc (l i) (h i) := ⟨le_rfl,hli⟩
    have hh0 : h i ∈ Icc (l i) (h i) := ⟨hli,le_rfl⟩
    have H := (hstep i z hz).min_le_of_mem_Icc hl0 hh0 (hz i)
    simp only [Function.update_eq_self] at H
    have V : ∃ v, (v = l i ∨ v = h i) ∧ F (Function.update z i v) ≤ F z := by
      rcases le_total (F (Function.update z i (l i))) (F (Function.update z i (h i))) with hc | hc
      · exact ⟨l i, Or.inl rfl, (min_eq_left hc) ▸ H⟩
      · exact ⟨h i, Or.inr rfl, (min_eq_right hc) ▸ H⟩
    obtain ⟨v,hv,hvle⟩ := V
    refine ⟨Function.update z i v, ?_, ?_, hvle.trans hzle⟩
    · intro j
      by_cases e : j = i
      · subst j
        rw [Function.update_self]
        rcases hv with rfl | rfl
        · exact hl0
        · exact hh0
      · rw [Function.update_of_ne e]
        exact hz j
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [Function.update_self] using hv
      · have hn : j ≠ i := fun e => hi (e ▸ hj)
        rw [Function.update_of_ne hn]
        exact hzcorner j hj

end
end A023393ClippedCorner

namespace A023393HighestRecipeBridge

/-- Consecutive lower bounds propagate along a finite indexed chain. -/
theorem chain_lower (a : ℕ → ℝ) (n : ℕ) (d : ℝ)
    (hstep : ∀ k< n, d ≤ a (k+1)-a k) :
    ∀ j≤ n, ∀ i≤ j, ((j:ℝ)-(i:ℝ))*d ≤ a j-a i := by
  intro j
  induction j with
  | zero =>
    intro _ i hi
    obtain rfl : i=0 := Nat.eq_zero_of_le_zero hi
    simp
  | succ j ih =>
    intro hj i hi
    by_cases he : i=j+1
    · subst i
      simp
    · have hi' : i≤ j := by omega
      have hj' : j≤ n := by omega
      have H := ih hj' i hi'
      have J := hstep j (by omega)
      rw [Nat.cast_succ]
      nlinarith only [H,J]

/-- Real interval chart for one interior phase in ordinary slot k. -/
theorem slot_bounds (s : Fin 7 → ℝ) (k : Fin 6) (x h d u K δ : ℝ)
    (hδ : δ=K-6*d-2*h)
    (hs0 : 0≤ s k.castSucc) (hs1 : s k.succ ≤ δ)
    (hleft : h+(k.val:ℝ)*d+s k.castSucc+u≤ x)
    (hright : x≤ h+(k.succ.val:ℝ)*d+s k.succ-u) :
    (k.val:ℝ)*d+h+u≤ x ∧ (5-(k.val:ℝ))*d+h+u-K ≤ -x := by
  have hk : (k.succ.val:ℝ)=(k.val:ℝ)+1 := by norm_num [Fin.val_succ]
  rw [hk] at hright
  constructor
  · linarith only [hs0,hleft]
  · nlinarith only [hs1,hright,hδ]

/-- Between two distinct occupied ordinary slots the slack terms have
the right order, giving one cross edge whose coefficients are positive. -/
theorem slot_cross (s : Fin 7 → ℝ) (hs : Monotone s)
    (k l : Fin 6) (hkl : k.val+1≤ l.val) (x y h d u v : ℝ)
    (hx : x≤ h+(k.succ.val:ℝ)*d+s k.succ-u)
    (hy : h+(l.val:ℝ)*d+s l.castSucc+v≤ y) :
    ((l.val:ℝ)-(k.val:ℝ)-1)*d+u+v≤ y-x := by
  have hm : k.succ≤ l.castSucc := by
    change k.val+1≤ l.val
    exact hkl
  have hk : (k.succ.val:ℝ)=(k.val:ℝ)+1 := by norm_num [Fin.val_succ]
  rw [hk] at hx
  nlinarith only [hx,hy,hs hm]

/-- Eliminating one or both low phase variables is just telescoping
existing signed difference inequalities; validity does not require
testing feasibility of the projected system. -/
theorem through_one {x y z a b : ℝ} (ha : a≤ y-x) (hb : b≤ z-y) : a+b≤ z-x :=
  by linarith only [ha,hb]

theorem through_two {x y z t a b c : ℝ}
    (ha : a≤ y-x) (hb : b≤ z-y) (hc : c≤ t-z) : a+b+c≤ t-x :=
  by linarith only [ha,hb,hc]

/-- A list of lower-bound edges with their endpoints. -/
inductive LowerWalk {ι : Type} (t : ι → ℝ) : ι → ι → List ℝ → Prop
  | nil (i : ι) : LowerWalk t i i []
  | cons {i j k : ι} {u : ℝ} {w : List ℝ} :
      u ≤ t j-t i → LowerWalk t j k w → LowerWalk t i k (u::w)

theorem LowerWalk.sum_le {ι : Type} {t : ι → ℝ} {i j : ι} {w : List ℝ}
    (h : LowerWalk t i j w) : w.sum ≤ t j-t i := by
  induction h with
  | nil => simp
  | cons hlo _ ih =>
    rw [List.sum_cons]
    linarith only [hlo,ih]

theorem no_pos_loop {ι : Type} {t : ι → ℝ} {i : ι} {w : List ℝ}
    (h : LowerWalk t i i w) (hp : 0< w.sum) : False :=
  by linarith only [h.sum_le,hp]

/-- Any circular directed edge validates a forward and a wrap edge. -/
theorem oriented_pair_edges {K x y a : ℝ}
    (h₁ : a≤ y-x) (h₂ : a≤ K-(y-x)) : a≤ y-x ∧ a-K≤ x-y :=
  ⟨h₁,by linarith only [h₂]⟩

end A023393HighestRecipeBridge

namespace A023393HighestCornerBridge
noncomputable section
open Set A023393ClippedCorner

inductive Piece (ι : Type)
  | constant (v : ℝ)
  | chord (a b : ι)

def Piece.value {ι : Type} (p : Piece ι) (x : ι → ℝ) : ℝ :=
  match p with
  | .constant v => v
  | .chord a b => angular (Real.exp (x a)) (Real.exp (x b))

def InBox {ι : Type} (l h x : ι → ℝ) : Prop := ∀ j, x j ∈ Icc (l j) (h j)

def Piece.Valid {ι : Type} (p : Piece ι) (l h : ι → ℝ) : Prop :=
  match p with
  | .constant _ => True
  | .chord a b => a ≠ b ∧ ∀ x, InBox l h x → |Real.exp (x a)-Real.exp (x b)|≤2

private theorem mem_update {ι : Type} [DecidableEq ι] {l h y : ι → ℝ}
    (hy : InBox l h y) {i : ι} {v : ℝ} (hv : v ∈ Icc (l i) (h i)) :
    InBox l h (Function.update y i v) := by
  intro j
  by_cases hji : j=i
  · subst j
    simpa only [Function.update_self] using hv
  · simpa only [Function.update_of_ne hji] using hy j

private theorem piece_step {ι : Type} [DecidableEq ι] (p : Piece ι)
    {l h y : ι → ℝ} (hp : p.Valid l h) (hy : InBox l h y) (i : ι) :
    ConcaveOn ℝ (Icc (l i) (h i))
      (fun t => p.value (Function.update y i t)) := by
  cases p with
  | constant v =>
    exact concaveOn_const v (convex_Icc _ _)
  | chord a b =>
    change a ≠ b ∧ (∀ x, InBox l h x → |Real.exp (x a)-Real.exp (x b)|≤2) at hp
    by_cases hia : i=a
    · subst i
      have hb : b≠ a := Ne.symm hp.1
      have hg : ∀ t∈Icc (l a) (h a), |Real.exp t-Real.exp (y b)|≤2 := by
        intro t ht
        simpa only [Function.update_self,Function.update_of_ne hb] using
          hp.2 (Function.update y a t) (mem_update hy ht)
      simpa only [Piece.value,Function.update_self,Function.update_of_ne hb] using
        angular_log_concave (Real.exp_pos (y b)) (convex_Icc (l a) (h a)) hg
    · by_cases hib : i=b
      · subst i
        have ha : a≠ b := hp.1
        have hg : ∀ t∈Icc (l b) (h b), |Real.exp t-Real.exp (y a)|≤2 := by
          intro t ht
          have H := hp.2 (Function.update y b t) (mem_update hy ht)
          simpa only [Function.update_self,Function.update_of_ne ha,abs_sub_comm] using H
        refine (angular_log_concave (Real.exp_pos (y a)) (convex_Icc (l b) (h b)) hg).congr ?_
        intro t _
        simp only [Piece.value,Function.update_self,Function.update_of_ne ha]
        exact angular_symm _ _
      · simpa only [Piece.value,Function.update_of_ne (Ne.symm hia),
          Function.update_of_ne (Ne.symm hib)] using
          concaveOn_const (angular (Real.exp (y a)) (Real.exp (y b))) (convex_Icc (l i) (h i))

private theorem pieces_step {ι : Type} [DecidableEq ι] (ps : List (Piece ι))
    {l h y : ι → ℝ} (hv : ∀ p∈ps, p.Valid l h) (hy : InBox l h y) (i : ι) :
    ConcaveOn ℝ (Icc (l i) (h i))
      (fun t => (ps.map (fun p => p.value (Function.update y i t))).sum) := by
  induction ps with
  | nil => exact concaveOn_const 0 (convex_Icc _ _)
  | cons p ps ih =>
    have a := piece_step p (hv p (List.mem_cons_self ..)) hy i
    have b := ih (fun z hz => hv z (List.mem_cons_of_mem p hz))
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx z hz u v hu hv huv
    have ha := a.2 hx hz hu hv huv
    have hb := b.2 hx hz hu hv huv
    simp only [List.map_cons,List.sum_cons,smul_eq_mul]
    simp only [smul_eq_mul] at ha hb
    nlinarith only [ha,hb]

def score {ι : Type} (offset : ℝ) (ps : List (Piece ι)) (y : ι → ℝ) : ℝ :=
  offset + (ps.map (fun p => p.value y)).sum

/-- Validity only requires separate log-radius concavity. Integer
certificate ticks can provide the all-corners premise. -/
theorem positive_of_corners {ι : Type} [Fintype ι] [DecidableEq ι]
    (ps : List (Piece ι)) (c : ℝ) (l h x : ι → ℝ)
    (hx : InBox l h x) (hv : ∀ p ∈ ps, p.Valid l h)
    (hc : ∀ y, InBox l h y → (∀ i, y i=l i ∨ y i=h i) → 0< score c ps y) :
    0 < score c ps x := by
  have hstep (i : ι) (y : ι → ℝ) (hy : InBox l h y) :
      ConcaveOn ℝ (Icc (l i) (h i)) (fun t => score c ps (Function.update y i t)) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro a ha b hb u v hu hv' huv
    have H := (pieces_step ps hv hy i).2 ha hb hu hv' huv
    have E : u*c+v*c=c := by rw [←add_mul,huv,one_mul]
    simp only [score,smul_eq_mul]
    simp only [smul_eq_mul] at H
    nlinarith only [H,E]
  obtain ⟨y,hy,hY,hyx⟩ :=
    lower_corner (score c ps) l h x hx hstep (Finset.univ : Finset ι)
  exact (hc y hy (fun i => hY i (Finset.mem_univ _))).trans_le hyx

theorem stable_of_bounds {a b l₁ u₁ l₂ u₂ : ℝ}
    (ha : l₁≤ a ∧ a≤ u₁) (hb : l₂≤ b ∧ b≤ u₂)
    (hleft : l₂-u₁ ≥ -2) (hright : l₁-u₂ ≥ -2) : |a-b|≤2 := by
  exact abs_le.mpr ⟨by linarith only [ha.1,hb.2,hright],
    by linarith only [ha.2,hb.1,hleft]⟩

end
end A023393HighestCornerBridge

namespace A023393ProjectiveNormalize
noncomputable section

def rotate (a x : ℝ) : ℝ := if x< a then x-a+Real.pi else x-a

def reflect (x : ℝ) : ℝ := if x=0 then 0 else Real.pi-x

theorem rotate_range {a x : ℝ}
    (ha : 0≤ a ∧ a≤ Real.pi) (hx : 0≤ x ∧ x≤ Real.pi) :
    0≤ rotate a x ∧ rotate a x≤ Real.pi := by
  by_cases h : x< a
  · simp only [rotate, if_pos h]
    exact ⟨by linarith only [hx.1,ha.2], by linarith only [h]⟩
  · simp only [rotate, if_neg h]
    exact ⟨sub_nonneg.mpr (le_of_not_gt h), by linarith only [ha.1,hx.2]⟩

theorem reflect_range {x : ℝ} (hx : 0≤ x ∧ x≤ Real.pi) :
    0≤ reflect x ∧ reflect x≤ Real.pi := by
  by_cases h : x=0
  · simp only [reflect,if_pos h]
    exact ⟨le_rfl,Real.pi_pos.le⟩
  · simp only [reflect,if_neg h]
    exact ⟨sub_nonneg.mpr hx.2,by linarith only [hx.1]⟩

theorem rotate_anchor (a : ℝ) : rotate a a=0 := by simp [rotate]

theorem reflect_anchor : reflect 0=0 := by simp [reflect]

theorem rotate_cos (a x y : ℝ) :
    Real.cos (rotate a y-rotate a x)=Real.cos (y-x) ∨
      Real.cos (rotate a y-rotate a x)=(-Real.cos (y-x)) := by
  by_cases hx : x< a <;> by_cases hy : y< a
  · left
    simp only [rotate,if_pos hx,if_pos hy]
    congr 1
    ring
  · right
    simp only [rotate,if_pos hx,if_neg hy]
    rw [show (y-a)-(x-a+Real.pi) = (y-x)-Real.pi by ring,Real.cos_sub_pi]
  · right
    simp only [rotate,if_neg hx,if_pos hy]
    rw [show (y-a+Real.pi)-(x-a) = (y-x)+Real.pi by ring,Real.cos_add_pi]
  · left
    simp only [rotate,if_neg hx,if_neg hy]
    congr 1
    ring

theorem reflect_cos (x y : ℝ) :
    Real.cos (reflect y-reflect x)=Real.cos (y-x) ∨
      Real.cos (reflect y-reflect x)=(-Real.cos (y-x)) := by
  by_cases hx : x=0 <;> by_cases hy : y=0
  · subst x y
    left
    simp only [reflect_anchor]
  · subst x
    right
    have E : reflect y = Real.pi-y := if_neg hy
    simp only [reflect_anchor,E,sub_zero,Real.cos_pi_sub]
  · subst y
    right
    have E : reflect x = Real.pi-x := if_neg hx
    simp only [reflect_anchor,E,zero_sub,Real.cos_neg,Real.cos_pi_sub]
  · left
    simp only [reflect,if_neg hx,if_neg hy]
    rw [show (Real.pi-y)-(Real.pi-x)=(-(y-x)) by ring,Real.cos_neg]

theorem keep_signed {a b z z' : ℝ}
    (H : 4≤ a^2+b^2-2*a*b*z ∧ 4≤ a^2+b^2-2*a*b*(-z))
    (h : z'=z ∨ z'=(-z)) :
    4≤ a^2+b^2-2*a*b*z' ∧ 4≤ a^2+b^2-2*a*b*(-z') := by
  rcases h with rfl | rfl
  · exact H
  · rw [neg_neg]
    exact H.symm

theorem reflect_strict {x y : ℝ} (hx : 0< x) (hy : 0< y) (hxy : x< y) :
    reflect y < reflect x := by
  simp only [reflect,if_neg hx.ne',if_neg hy.ne']
  linarith only [hxy]

end
end A023393ProjectiveNormalize

namespace A023393OrdinarySlot

/-- Six ordinary slots lie between seven ordered outer axes. -/
theorem bracket {a : Fin 7 → ℝ} {x : ℝ}
    (h0 : a 0≤ x) (h6 : x≤ a 6) :
    ∃ k : Fin 6, a k.castSucc≤ x ∧ x≤ a k.succ := by
  by_cases h1 : x≤ a 1
  · exact ⟨0,h0,h1⟩
  by_cases h2 : x≤ a 2
  · exact ⟨1,le_of_not_ge h1,h2⟩
  by_cases h3 : x≤ a 3
  · exact ⟨2,le_of_not_ge h2,h3⟩
  by_cases h4 : x≤ a 4
  · exact ⟨3,le_of_not_ge h3,h4⟩
  by_cases h5 : x≤ a 5
  · exact ⟨4,le_of_not_ge h4,h5⟩
  · exact ⟨5,le_of_not_ge h5,h6⟩

/-- One marked ray fixes two short outer portions. A chord too large
to fit in either marked-side interval forces an ordinary slot. -/
theorem inside_chain {a b x K h d t : ℝ}
    (ha : a≤ K-6*d-h) (hb : K-b≤ K-6*d-h)
    (hl : t≤ x) (hr : t≤ K-x) (ht : K-6*d-h< t) :
    a≤ x ∧ x≤ b := by
  exact ⟨by linarith only [ha,hl,ht],by linarith only [hb,hr,ht]⟩

theorem slot_increasing {a : Fin 7 → ℝ} (H : Monotone a)
    {i j : Fin 6} {x y : ℝ} (hx : a i.castSucc≤ x)
    (hy : y≤ a j.succ) (hxy : x< y) : i≤ j := by
  by_contra! h
  have hef : j.succ ≤ i.castSucc := by
    change j.val + 1 ≤ i.val
    have Hn : j.val < i.val := h
    omega
  exact (not_lt_of_ge ((hy.trans (H hef)).trans hx)) hxy

theorem span_two {a b x y u v w cap : ℝ} (hlo : a+u≤ x)
    (hmid : w≤ y-x) (hhi : y≤ b-v) (hcap : b-a≤ cap) :
    u+w+v≤ cap := by linarith only [hlo,hmid,hhi,hcap]

theorem span_three {a b x y z u v w₀ w₁ cap : ℝ}
    (hlo : a+u≤ x) (h₀ : w₀≤ y-x) (h₁ : w₁≤ z-y)
    (hhi : z≤ b-v) (hcap : b-a≤ cap) :
    u+w₀+w₁+v≤ cap := by linarith only [hlo,h₀,h₁,hhi,hcap]

end A023393OrdinarySlot

namespace A023393CertifiedHighAngles
noncomputable section
def tick (k : Int) : ℝ := (k:ℝ)*(Real.pi/1000000)

theorem tick_pos {k : Int} (hk : 0< k) : 0< tick k := by
  have h : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  exact mul_pos h (div_pos Real.pi_pos (by norm_num))

end
end A023393CertifiedHighAngles

namespace A023393Cos6
noncomputable section

theorem function_from_nonnegative_derivative {f fp : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (fp x) x) (h0 : f 0 = 0)
    (hp : ∀ x, 0 ≤ x → 0 ≤ fp x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hall : Differentiable ℝ f := fun y => (hf y).differentiableAt
  have hg : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hall.continuous.continuousOn hall.differentiableOn (by
      intro y hy
      rw [(hf y).deriv]
      exact hp y (interior_subset hy))
  have hi0 : (0:ℝ) ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr le_rfl
  have hix : x ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr hx
  have hs := hg hi0 hix hx
  rw [h0] at hs
  exact hs

theorem sin_cubic_lower {x : ℝ} (hx : 0 ≤ x) : x-x^3/6 ≤ Real.sin x := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => Real.sin y-(y-y^3/6)) (fp:=fun y => Real.cos y-(1-y^2/2)) ?_
    (by simp) ?_ hx
  · intro y
    convert (Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)) using 1
    all_goals first | rfl | ring
  · exact fun y _ => sub_nonneg.mpr (Real.one_sub_sq_div_two_le_cos (x:=y))

theorem cos_quartic_upper {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1-x^2/2+x^4/24 := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => (1-y^2/2+y^4/24)-Real.cos y) (fp:=fun y => Real.sin y-(y-y^3/6)) ?_
    (by simp) ?_ hx
  · intro y
    convert (((hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y) using 1
    all_goals first | rfl | ring
  · exact fun y hy => sub_nonneg.mpr (sin_cubic_lower hy)

theorem sin_quintic_upper {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x-x^3/6+x^5/120 := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => (y-y^3/6+y^5/120)-Real.sin y)
    (fp := fun y => (1-y^2/2+y^4/24)-Real.cos y) ?_ (by simp) ?_ hx
  · intro y
    convert (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
      ((hasDerivAt_pow 5 y).div_const 120)).sub (Real.hasDerivAt_sin y) using 1
    all_goals first | rfl | ring
  · exact fun y hy => sub_nonneg.mpr (cos_quartic_upper hy)

def P6 (x : ℝ) : ℝ := 1-x^2/2+x^4/24-x^6/720

theorem cos_sextic_lower {x : ℝ} (hx : 0 ≤ x) : P6 x ≤ Real.cos x := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => Real.cos y-P6 y)
    (fp := fun y => (y-y^3/6+y^5/120)-Real.sin y) ?_ (by simp [P6]) ?_ hx
  · intro y
    convert (Real.hasDerivAt_cos y).sub ((((hasDerivAt_const y (1:ℝ)).sub
      ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 6 y).div_const 720)) using 1
    all_goals first | rfl | ring
  · exact fun y hy => sub_nonneg.mpr (sin_quintic_upper hy)

theorem P6_derivative (x : ℝ) : HasDerivAt P6 (-x+x^3/6-x^5/120) x := by
  unfold P6
  convert (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
    ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720) using 1
  all_goals first | rfl | ring

theorem P6_antitone : AntitoneOn P6 (Set.Ici 0) := by
  have h : Differentiable ℝ P6 := fun x => (P6_derivative x).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) h.continuous.continuousOn h.differentiableOn ?_
  intro x hx
  rw [(P6_derivative x).deriv]
  have h₀ : x ∈ Set.Ici (0:ℝ) := interior_subset hx
  have hx₀ : 0 ≤ x := h₀
  have hq : 0 ≤ x * ((x^2-10)^2+20) :=
    mul_nonneg hx₀ (by nlinarith only [sq_nonneg (x^2-10)])
  nlinarith only [hq]

end
end A023393Cos6

namespace A023393AngleTick6
noncomputable section

def D (a b z : ℝ) : ℝ := a^2+b^2-2*a*b*z
def gamma (k : ℕ) : ℝ := A023393Cos6.P6 ((k:ℝ)*(3141592654/1000000000000000))

/-- If a ≤ b, then increasing only b does not reduce the squared chord at fixed cosine. -/
theorem increase_larger {a b H z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hH : b ≤ H) (hz : z ≤ 1) :
    D a b z ≤ D a H z := by
  have h₁ := mul_nonneg ha (sub_nonneg.mpr hz)
  have ht : 0 ≤ H+b-2*a*z := by nlinarith only [hab,hH,h₁]
  have h₂ := mul_nonneg (sub_nonneg.mpr hH) ht
  unfold D
  nlinarith only [h₂]

/-- The squared chord is convex in the smaller radius at fixed larger radius and cosine. -/
theorem radial_endpoints {A B a H z : ℝ} (ha : A ≤ a ∧ a ≤ B)
    (h₀ : D A H z ≤ 4) (h₁ : D B H z ≤ 4) : D a H z ≤ 4 := by
  rcases eq_or_lt_of_le (ha.1.trans ha.2) with h | h
  · have he : a = A := le_antisymm (ha.2.trans_eq h.symm) ha.1
    simpa only [he] using h₀
  · let t := (a-A)/(B-A)
    have hp : 0 < B-A := sub_pos.mpr h
    have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha.1) hp.le
    have ht₁ : t ≤ 1 := (div_le_one₀ hp).mpr (by linarith only [ha.2])
    have he : t*(B-A) = a-A := div_mul_cancel₀ _ hp.ne'
    have hq := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ha.1)
    have hE : (1-t)*D A H z + t*D B H z = D a H z + (B-a)*(a-A) := by
      calc
        _ = D A H z + (t*(B-A))*(B+A-2*H*z) := by unfold D; ring
        _ = _ := by rw [he]; unfold D; ring
    have ht := mul_nonneg ht₀ (sub_nonneg.mpr h₁)
    have hs := mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr h₀)
    nlinarith only [hE,hq,ht,hs]

theorem tick_cosine (k : ℕ) : gamma k ≤ Real.cos ((k:ℝ)*Real.pi/1000000) := by
  let x : ℝ := (k:ℝ)*(3141592654/1000000000000000)
  let d : ℝ := (k:ℝ)*Real.pi/1000000
  have hp : Real.pi < (3141592654/1000000000 : ℝ) := by
    have ha := Real.pi_lt_d20
    linarith only [ha]
  have hd : d ≤ x := by
    have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg _
    have hm := mul_nonneg hk (show 0 ≤ (3141592654/1000000000 : ℝ)-Real.pi by linarith only [hp])
    dsimp only [d,x]
    nlinarith only [hm]
  have hd0 : 0 ≤ d := by
    dsimp only [d]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  have hxd : x ∈ Set.Ici (0:ℝ) := hd0.trans hd
  have hdd : d ∈ Set.Ici (0:ℝ) := hd0
  calc
    gamma k ≤ A023393Cos6.P6 d := A023393Cos6.P6_antitone hdd hxd hd
    _ ≤ _ := A023393Cos6.cos_sextic_lower hd0

theorem gamma_le_one (k : ℕ) : gamma k ≤ 1 := by

  have hA : (0:ℝ) ≤ (3141592654/1000000000000000 : ℝ) := by norm_num
  have hx : (k:ℝ)*(3141592654/1000000000000000 : ℝ) ∈ Set.Ici (0:ℝ) :=
    Set.mem_Ici.mpr (mul_nonneg (Nat.cast_nonneg _) hA)
  have hz : (0:ℝ) ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr le_rfl
  have h := A023393Cos6.P6_antitone hz hx hx
  have h0 : A023393Cos6.P6 0 = 1 := by norm_num [A023393Cos6.P6]
  exact h.trans_eq h0

/-- A two-endpoint numerical certificate transfers to both circular gaps. -/
theorem ordered_box_gaps {A B H a b δ : ℝ} {k : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbH : b ≤ H) (haBox : A ≤ a ∧ a ≤ B)
    (hδ : 0 ≤ δ ∧ δ ≤ Real.pi) (hk : k ≤ 1000000)
    (h0 : D A H (gamma k) ≤ 4) (h1 : D B H (gamma k) ≤ 4)
    (hs : 4 ≤ D a b (Real.cos δ) ∧ 4 ≤ D a b (-Real.cos δ)) :
    (k:ℝ)*Real.pi/1000000 ≤ δ ∧ δ ≤ Real.pi-(k:ℝ)*Real.pi/1000000 := by
  let x := (k:ℝ)*Real.pi/1000000
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  have hxπ : x ≤ Real.pi := by
    have hk' : (k:ℝ) ≤ 1000000 := by exact_mod_cast hk
    have hm := mul_nonneg (sub_nonneg.mpr hk') Real.pi_pos.le
    dsimp only [x]
    nlinarith only [hm]
  have hg := gamma_le_one k
  have dh : D a b (gamma k) ≤ 4 := (increase_larger ha.le hab hbH hg).trans
    (radial_endpoints haBox h0 h1)
  have stop (z : ℝ) (hd : 4 ≤ D a b z) : z ≤ gamma k := by
    by_contra! hz
    have hb := ha.trans_le hab
    have he := mul_pos (mul_pos ha hb) (sub_pos.mpr hz)
    unfold D at hd dh
    nlinarith only [hd,dh,he]
  have f : gamma k ≤ Real.cos x := tick_cosine k
  change x ≤ δ ∧ δ ≤ Real.pi-x
  constructor
  · by_contra! h
    have hl := Real.cos_lt_cos_of_nonneg_of_le_pi hδ.1 hxπ h
    exact (not_lt_of_ge ((stop _ hs.1).trans f)) hl
  · by_contra! h
    have hl : Real.pi-δ < x := by linarith only [h]
    have hnon : 0 ≤ Real.pi-δ := sub_nonneg.mpr hδ.2
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi hnon hxπ hl
    rw [Real.cos_pi_sub] at hh
    exact (not_lt_of_ge ((stop _ hs.2).trans f)) hh

end
end A023393AngleTick6

namespace A023393Assignment
noncomputable section
open scoped BigOperators

/-- An arbitrary finite list of angles can be sorted, with ties retained. -/
theorem sorted_enumeration {ι : Type} [Fintype ι] (θ : ι → ℝ) (m : ℕ)
    (hm : Fintype.card ι = m) :
    ∃ e : Fin m ≃ ι, Monotone (fun i => θ (e i)) := by
  classical
  let l := (Finset.univ : Finset ι).toList
  let le (i j : ι) := decide (θ i ≤ θ j)
  let s := l.mergeSort le
  have hs : s.Perm l := List.mergeSort_perm _ _
  have hn : s.length = m := hs.length_eq.trans
    ((Finset.length_toList _).trans (Finset.card_univ.trans hm))
  have hnd : s.Nodup := hs.nodup_iff.mpr (Finset.nodup_toList _)
  let f (i : Fin m) := s.get (Fin.cast hn.symm i)
  have hf : Function.Injective f := (List.nodup_iff_injective_get.mp hnd).comp (Fin.cast_injective hn.symm)
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf,by simpa only [Fintype.card_fin] using hm.symm⟩
  refine ⟨Equiv.ofBijective f hb,?_⟩
  have htrans (a b c : ι) : le a b → le b c → le a c := by
    simp only [le,decide_eq_true_eq]
    exact le_trans
  have htotal (a b : ι) : le a b || le b a := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  have hsorted : s.Pairwise (fun i j => le i j) := List.pairwise_mergeSort htrans htotal l
  intro i j hji
  rcases Fin.eq_or_lt_of_le hji with h | h
  · exact h ▸ le_rfl
  · have hc : Fin.cast hn.symm i < Fin.cast hn.symm j := h
    have hj := hsorted.rel_get_of_lt hc
    exact of_decide_eq_true hj

/-- Certified assignment duals lower-bound every cyclic angle order, not just one chosen order. -/
theorem circular_assignment {n : ℕ} (θ : Fin (n+2) → ℝ) (C : ℝ)
    (u v : Fin (n+2) → ℝ)
    (hd : ∀ i j, i≠ j → θ i ≤ θ j →
      u i+v j ≤ θ j-θ i ∧ u j+v i ≤ C-(θ j-θ i)) :
    (∑ i, u i) + (∑ i, v i) ≤ C := by
  classical
  obtain ⟨e,he⟩ := sorted_enumeration θ (n+2) (Fintype.card_fin _)
  let p := finRotate (n+2)
  let wrap (i : Fin (n+2)) := if i = Fin.last (n+1) then C else 0
  have hi (i : Fin (n+2)) :
      u (e i) + v (e (p i)) ≤ θ (e (p i)) - θ (e i) + wrap i := by
    by_cases hh : i = Fin.last (n+1)
    · have h0 : p i = 0 := by rw [hh]; exact finRotate_last
      have hz : (0 : Fin (n+2)) < i := by
        rw [hh]
        apply Fin.mk_lt_mk.mpr
        change 0 < n+1
        omega
      have hj := (hd (e 0) (e i) (fun hn => (ne_of_lt hz) (e.injective hn)) (he hz.le)).2
      rw [h0]
      simp only [wrap,if_pos hh]
      linarith only [hj]
    · have hz : i.val < n+1 := by
        by_contra! h
        apply hh
        apply Fin.ext
        change i.val = n+1
        have h' := i.isLt
        omega
      have h0 : p i = ⟨i.val+1,by omega⟩ := finRotate_of_lt hz
      have hn : i < p i := by rw [h0]; exact Fin.mk_lt_mk.mpr (by omega)
      have h := (hd (e i) (e (p i)) (fun hE => (ne_of_lt hn) (e.injective hE)) (he hn.le)).1
      simpa only [wrap,if_neg hh,add_zero] using h
  have hsum :
      (∑ i, (u (e i)+v (e (p i)))) ≤ (∑ i, (θ (e (p i))-θ (e i)+wrap i)) :=
    Finset.sum_le_sum (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,Finset.sum_sub_distrib] at hsum
  have hu := e.sum_comp u
  have hv := (p.trans e).sum_comp v
  have hθ := Equiv.sum_comp p (fun i => θ (e i))
  have hw : ∑ i, wrap i = C := by simp [wrap]
  change (∑ i, u (e i))+(∑ i, v (e (p i))) ≤
    (∑ i, θ (e (p i)))-(∑ i, θ (e i))+(∑ i, wrap i) at hsum
  rw [hu] at hsum
  change (∑ i, v (e (p i))) = ∑ i, v i at hv
  rw [hv,hθ,hw] at hsum
  simpa using hsum

end
end A023393Assignment

namespace A023393M5
noncomputable section
open scoped BigOperators
open A023393AngleTick6

def rad (k : ℕ) : ℝ := (k:ℝ)/1000

structure TickRow where
  a : ℕ
  b : ℕ
  k : ℕ

def TickRow.OK (e : TickRow) : Prop :=
  let d : ℕ := 1000000000000000
  let y : ℕ := e.k * 3141592654
  e.a ≤ e.b ∧ e.k ≤ 1000000 ∧
    360*d^6*(e.b-e.a)^2 + 360*d^4*y^2*(e.a*e.b) + y^6*(e.a*e.b) ≤
      360*d^6*4000000 + 30*d^2*y^4*(e.a*e.b)

instance (e : TickRow) : Decidable e.OK := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

inductive TickTable where
  | empty
  | node (key : TickRow) (left right : TickTable)

def tableOK : TickTable → Bool
  | .empty => true
  | .node e l r => decide e.OK && (tableOK l && tableOK r)

def look (T : TickTable) (a b : ℕ) : ℕ :=
  match T with
  | .empty => 0
  | .node e l r =>
    if e.a = a ∧ e.b = b then e.k
    else if a < e.a ∨ a = e.a ∧ b < e.b then look l a b else look r a b

theorem look_found {T : TickTable} {a b : ℕ} (hc : tableOK T = true) :
    look T a b = 0 ∨ (TickRow.mk a b (look T a b)).OK := by
  induction T with
  | empty => exact Or.inl rfl
  | node e l r ihl ihr =>
    have hh : decide e.OK = true ∧ tableOK l = true ∧ tableOK r = true := by
      simpa only [tableOK,Bool.and_eq_true] using hc
    by_cases h : e.a = a ∧ e.b = b
    · rcases e with ⟨x,y,k⟩
      change x=a ∧ y=b at h
      rcases h with ⟨rfl,rfl⟩
      exact Or.inr (by simpa [look] using of_decide_eq_true hh.1)
    · by_cases hg : a < e.a ∨ a = e.a ∧ b < e.b
      · simpa only [look,if_neg h,if_pos hg] using ihl hh.2.1
      · simpa only [look,if_neg h,if_neg hg] using ihr hh.2.2

theorem row_to_chord {a b k : ℕ} (h : (TickRow.mk a b k).OK) :
    D (rad a) (rad b) (gamma k) ≤ 4 := by
  rcases h with ⟨hab,_,hh⟩
  let y : ℝ := (k:ℝ)*3141592654
  let d : ℝ := 1000000000000000
  have hr : 360*d^6*((b:ℝ)-(a:ℝ))^2 + 360*d^4*y^2*((a:ℝ)*(b:ℝ)) + y^6*((a:ℝ)*(b:ℝ)) ≤
      360*d^6*4000000 + 30*d^2*y^4*((a:ℝ)*(b:ℝ)) := by
    dsimp only [d,y]
    exact_mod_cast hh
  have he : (360*d^6*1000000)*(D (rad a) (rad b) (gamma k)-4) =
      360*d^6*((b:ℝ)-(a:ℝ))^2 + 360*d^4*y^2*((a:ℝ)*(b:ℝ)) + y^6*((a:ℝ)*(b:ℝ)) -
        (360*d^6*4000000 + 30*d^2*y^4*((a:ℝ)*(b:ℝ))) := by
    unfold D rad gamma A023393Cos6.P6
    dsimp only [d,y]
    ring
  have hs : (360*d^6*1000000)*(D (rad a) (rad b) (gamma k)-4) ≤ 0 := by
    rw [he]
    linarith only [hr]
  have hpd : 0 < 360*d^6*1000000 := by norm_num [d]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hs hpd)

theorem gamma_antitone {i j : ℕ} (h : i ≤ j) : gamma j ≤ gamma i := by
  have h₀ : (0:ℝ) ≤ 3141592654/1000000000000000 := by norm_num
  have hi : (i:ℝ)*(3141592654/1000000000000000 : ℝ) ∈ Set.Ici (0:ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) h₀
  have hj : (j:ℝ)*(3141592654/1000000000000000 : ℝ) ∈ Set.Ici (0:ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) h₀
  have hm := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ j by exact_mod_cast h) h₀
  exact A023393Cos6.P6_antitone hi hj hm

theorem read_bound {T : TickTable} {a b k : ℕ} (hT : tableOK T = true)
    (hk : 0 < k) (hle : k ≤ look T a b) :
    k ≤ 1000000 ∧ D (rad a) (rad b) (gamma k) ≤ 4 := by
  rcases look_found (a:=a) (b:=b) hT with h | h
  · omega
  · have hb := row_to_chord h
    have hs := gamma_antitone hle
    have h1 : 0 ≤ rad a := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have h2 : 0 ≤ rad b := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hh := mul_nonneg (mul_nonneg h1 h2) (sub_nonneg.mpr hs)
    constructor
    · exact hle.trans h.2.1
    · unfold D at *
      nlinarith only [hb,hh]

structure Box where
  L : Fin 14 → ℕ
  H : Fin 14 → ℕ

def Box.Holds (b : Box) (r : Fin 14 → ℝ) : Prop :=
  ∀ i, rad (b.L i) ≤ r i ∧ r i ≤ rad (b.H i)

def goLeft (B : Box) (i : Fin 14) (p : ℕ) : Box :=
  ⟨B.L,fun j => if j ≤ i then min (B.H j) p else B.H j⟩

def goRight (B : Box) (i : Fin 14) (p : ℕ) : Box :=
  ⟨fun j => if i ≤ j then max (B.L j) p else B.L j,B.H⟩

theorem rad_mono : Monotone rad := by
  intro a b h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem rad_min (a b : ℕ) : rad (min a b) = min (rad a) (rad b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,min_eq_left (rad_mono h)]
  · rw [min_eq_right h,min_eq_right (rad_mono h)]

theorem rad_max (a b : ℕ) : rad (max a b) = max (rad a) (rad b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,max_eq_right (rad_mono h)]
  · rw [max_eq_left h,max_eq_left (rad_mono h)]

theorem left_holds {B : Box} {r : Fin 14 → ℝ} (h : B.Holds r) (hm : Monotone r)
    (i : Fin 14) (p : ℕ) (hp : r i ≤ rad p) : (goLeft B i p).Holds r := by
  intro j
  refine ⟨(h j).1,?_⟩
  by_cases hj : j ≤ i
  · change r j ≤ rad (if j ≤ i then min (B.H j) p else B.H j)
    rw [if_pos hj,rad_min]
    exact le_min (h j).2 ((hm hj).trans hp)
  · simpa only [goLeft,if_neg hj] using (h j).2

theorem right_holds {B : Box} {r : Fin 14 → ℝ} (h : B.Holds r) (hm : Monotone r)
    (i : Fin 14) (p : ℕ) (hp : rad p ≤ r i) : (goRight B i p).Holds r := by
  intro j
  refine ⟨?_,(h j).2⟩
  by_cases hj : i ≤ j
  · change rad (if i ≤ j then max (B.L j) p else B.L j) ≤ r j
    rw [if_pos hj,rad_max]
    exact max_le (h j).1 (hp.trans (hm hj))
  · simpa only [goRight,if_neg hj] using (h j).1

def rawW (T : TickTable) (B : Box) (i j : Fin 14) : ℕ :=
  min (look T (B.L i) (B.H j)) (look T (min (B.H i) (B.H j)) (B.H j))

def w (T : TickTable) (B : Box) (i j : Fin 14) : ℕ :=
  if i ≤ j then rawW T B i j else rawW T B j i

theorem rawW_valid {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T = true) (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i≤ Real.pi) (i j : Fin 14) (hij : i ≤ j)
    (hd : 4 ≤ D (r i) (r j) (Real.cos |θ j-θ i|) ∧
      4 ≤ D (r i) (r j) (-Real.cos |θ j-θ i|)) :
    (rawW T B i j : ℝ)*Real.pi/1000000 ≤ |θ j-θ i| ∧
      |θ j-θ i|≤ Real.pi-(rawW T B i j : ℝ)*Real.pi/1000000 := by
  let k := rawW T B i j
  have hth : 0 ≤ |θ j-θ i| ∧ |θ j-θ i| ≤ Real.pi := by
    refine ⟨abs_nonneg _,abs_le.mpr ?_⟩
    have hi := hθ i
    have hj := hθ j
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
  change (k:ℝ)*Real.pi/1000000 ≤ |θ j-θ i| ∧ |θ j-θ i|≤ Real.pi-(k:ℝ)*Real.pi/1000000
  by_cases hk : k=0
  · simpa only [hk,Nat.cast_zero,zero_mul,zero_div,sub_zero] using hth
  · have hpos := Nat.pos_of_ne_zero hk
    have hr0 := read_bound hT hpos (min_le_left _ _)
    have hr1 := read_bound hT hpos (min_le_right _ _)
    have hab := hm hij
    have hL := (hB i).1
    have hU : r i ≤ rad (min (B.H i) (B.H j)) := by
      rw [rad_min]
      exact le_min (hB i).2 (hab.trans (hB j).2)
    exact ordered_box_gaps (lt_of_lt_of_le (by norm_num) (hR i)) hab (hB j).2 ⟨hL,hU⟩
      hth hr0.1 hr0.2 hr1.2 hd

theorem absolute_cos_gap (x : ℝ) : Real.cos |x| = Real.cos x := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h),Real.cos_neg]

theorem D_swap (a b z : ℝ) : D a b z = D b a z := by unfold D; ring

theorem w_valid {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T = true) (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i≤ Real.pi)
    (hD : ∀ i j, i≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (i j : Fin 14) (hij : i≠ j) (hijθ : θ i ≤ θ j) :
    (w T B i j : ℝ)*Real.pi/1000000 ≤ θ j-θ i ∧
      θ j-θ i≤ Real.pi-(w T B i j : ℝ)*Real.pi/1000000 := by
  have he : |θ j-θ i| = θ j-θ i := abs_of_nonneg (sub_nonneg.mpr hijθ)
  by_cases h : i ≤ j
  · have h' := rawW_valid hT hB hR hm hθ i j h (by rw [absolute_cos_gap]; exact hD i j hij)
    simpa only [w,if_pos h,he] using h'
  · have hji := (le_of_lt (lt_of_not_ge h))
    have h' := rawW_valid hT hB hR hm hθ j i hji (by rw [absolute_cos_gap]; exact hD j i hij.symm)
    rw [abs_sub_comm (θ i) (θ j),he] at h'
    simpa only [w,if_neg h] using h'

end
end A023393M5

namespace A023393CertifiedHighAngles
noncomputable section
open A023393AngleTick6 A023393M5 A023393ClippedCorner

theorem tick_zero : tick 0 = 0 := by simp [tick]
theorem tick_add (a b : Int) : tick (a+b) = tick a+tick b := by
  simp only [tick,Int.cast_add,add_mul]
theorem tick_pi : tick 1000000 = Real.pi := by
  norm_num [tick]
  ring
theorem tick_half : tick 500000 = Real.pi/2 := by
  norm_num [tick]
  ring
theorem tick_nat (k : Nat) : tick (k:Int) = (k:ℝ)*Real.pi/1000000 := by
  simp only [tick,Int.cast_natCast]
  ring

theorem tick_mono : Monotone tick := by
  intro a b hab
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab)
    (div_nonneg Real.pi_pos.le (by norm_num))

theorem tick_sum (s : List Int) : tick s.sum = (s.map tick).sum := by
  induction s with
  | nil => exact tick_zero
  | cons a s ih => simp only [List.sum_cons,List.map_cons,tick_add,ih]

theorem chord_upper {a b z : ℝ} (ha : 0< a) (hb : 0< b)
    (h : D a b z ≤ 4) : cosarg a b ≤ z := by
  unfold cosarg
  refine (div_le_iff₀ (by positivity)).2 ?_
  unfold D at h
  nlinarith only [h]

theorem chord_lower {a b z : ℝ} (ha : 0< a) (hb : 0< b)
    (h : 4 ≤ D a b z) : z ≤ cosarg a b := by
  unfold cosarg
  refine (le_div_iff₀ (by positivity)).2 ?_
  unfold D at h
  nlinarith only [h]

theorem clipped_from_tick {a b : ℝ} {k : Nat} (ha : 0< a) (hb : 0< b)
    (hk : k ≤ 500000) (h : D a b (gamma k) ≤ 4) :
    tick (k:Int)≤ angular a b := by
  have h0 : 0≤ tick (k:Int) := by
    simpa only [tick_zero] using tick_mono (show (0:Int) ≤ (k:Int) by positivity)
  have hhalf : tick (k:Int)≤ Real.pi/2 := by
    rw [←tick_half]
    exact tick_mono (by exact_mod_cast hk)
  have hπ : tick (k:Int)≤ Real.pi := hhalf.trans (by nlinarith only [Real.pi_pos])
  have hcos : 0≤ Real.cos (tick (k:Int)) := by
    apply Real.cos_nonneg_of_mem_Icc
    change -(Real.pi/2)≤ tick (k:Int) ∧ tick (k:Int)≤ Real.pi/2
    exact ⟨by nlinarith only [Real.pi_pos,h0],hhalf⟩
  have hg : gamma k≤ Real.cos (tick (k:Int)) := by
    rw [tick_nat]
    exact tick_cosine k
  rw [←Real.arccos_cos h0 hπ]
  exact Real.arccos_le_arccos (max_le hcos ((chord_upper ha hb h).trans hg))

theorem clipped_flat_half {a b : Nat} (ha : 0< a) (hb : 0< b)
    (h : a*a+b*b ≤ 4000000) :
    tick 500000≤ angular (rad a) (rad b) := by
  have h' : (a:ℝ)*(a:ℝ)+(b:ℝ)*(b:ℝ) ≤ 4000000 := by exact_mod_cast h
  have hp : 0 < 2*rad a*rad b := by
    unfold rad
    positivity
  have hq : cosarg (rad a) (rad b) ≤ 0 := by
    unfold cosarg
    refine div_nonpos_of_nonpos_of_nonneg ?_ hp.le
    unfold rad
    nlinarith only [h']
  rw [tick_half,angular,max_eq_left hq,Real.arccos_zero]

theorem clipped_gap {a b δ : ℝ} (ha : 0< a) (hb : 0< b)
    (hδ : 0 ≤ δ ∧ δ≤ Real.pi)
    (h : 4≤ D a b (Real.cos δ) ∧ 4≤ D a b (-Real.cos δ)) :
    angular a b ≤ δ ∧ angular a b≤ Real.pi-δ := by
  have hd' : 0≤ Real.pi-δ ∧ Real.pi-δ≤ Real.pi :=
    ⟨sub_nonneg.mpr hδ.2,sub_le_self _ hδ.1⟩
  constructor
  · exact (angular_lower _ _).trans
      ((Real.arccos_le_arccos (chord_lower ha hb h.1)).trans_eq
        (Real.arccos_cos hδ.1 hδ.2))
  · have hh := chord_lower ha hb h.2
    rw [←Real.cos_pi_sub] at hh
    exact (angular_lower _ _).trans
      ((Real.arccos_le_arccos hh).trans_eq (Real.arccos_cos hd'.1 hd'.2))

theorem sorted_bound {T : TickTable} {a b k : Nat} (hT : tableOK T=true)
    (hk : 0< k) (hb : k≤ look T (min a b) (max a b)) :
    k ≤ 1000000 ∧ D (rad a) (rad b) (gamma k) ≤ 4 := by
  have h := read_bound hT hk hb
  rcases le_total a b with ab | ba
  · simpa only [min_eq_left ab,max_eq_right ab] using h
  · rw [min_eq_right ba,max_eq_left ba] at h
    rw [D_swap]
    exact h

theorem corner_value_ge {T : TickTable} {a b : Nat} (hT : tableOK T=true)
    (ha : 0< a) (hb : 0< b) :
    tick ((if a*a+b*b ≤ 4000000 then 500000 else
      min 500000 (look T (min a b) (max a b))) : Nat) ≤ angular (rad a) (rad b) := by
  by_cases h : a*a+b*b ≤ 4000000
  · rw [if_pos h]
    exact clipped_flat_half ha hb h
  · rw [if_neg h]
    let k := min 500000 (look T (min a b) (max a b))
    change tick (k:Int)≤ angular (rad a) (rad b)
    by_cases hk : k=0
    · simpa only [hk,Nat.cast_zero,tick_zero,angular] using
        Real.arccos_nonneg (max 0 (cosarg (rad a) (rad b)))
    · have H := sorted_bound hT (Nat.pos_of_ne_zero hk) (min_le_right 500000 (look T (min a b) (max a b)))
      apply clipped_from_tick (by unfold rad; positivity) (by unfold rad; positivity)
        (min_le_left _ _) H.2

theorem flat_gap {T : TickTable} {L U H k : Nat} {a b δ : ℝ}
    (hT : tableOK T=true) (ha : 0< a) (hab : a≤ b)
    (hA : rad L≤ a ∧ a≤ rad U) (hB : b≤ rad H)
    (hδ : 0 ≤ δ ∧ δ≤ Real.pi)
    (h : 4≤ D a b (Real.cos δ) ∧ 4≤ D a b (-Real.cos δ))
    (h₀ : k≤ look T (min L H) (max L H))
    (h₁ : k≤ look T (min (min U H) H) (max (min U H) H)) :
    tick (k:Int) ≤ δ ∧ tick (k:Int)≤ Real.pi-δ := by
  by_cases hk : k=0
  · have hh : 0≤ Real.pi-δ := sub_nonneg.mpr hδ.2
    simpa only [hk,Nat.cast_zero,tick_zero] using And.intro hδ.1 hh
  · have R0 := sorted_bound hT (Nat.pos_of_ne_zero hk) h₀
    have R1 := sorted_bound hT (Nat.pos_of_ne_zero hk) h₁
    have hU : a≤ rad (min U H) := by
      rw [rad_min]
      exact le_min hA.2 (hab.trans hB)
    have G := ordered_box_gaps ha hab hB ⟨hA.1,hU⟩ hδ R0.1 R0.2 R1.2 h
    rw [tick_nat]
    exact ⟨G.1,by linarith only [G.2]⟩

end
end A023393CertifiedHighAngles

namespace A023393HighestChartCosts
open A023393CertifiedHighAngles
noncomputable section
open scoped BigOperators

abbrev Recipe := Int × List Nat

def pair (a b : Nat) : Nat := 8*min a b+max a b
def turn (b : Bool) : Int := if b then 1000000 else 0
def step (n : Nat) : Int := (n:Int)*127850
def atom (c : Int) (l : List Nat) : Recipe :=
  (c,l.mergeSort (fun a b => decide (a≤ b)))
def value (w : Nat→ℝ) (p : Recipe) : ℝ := tick p.1 + (p.2.map w).sum

theorem tick_turn (b : Bool) : tick (turn b) = if b then Real.pi else 0 := by
  cases b <;> simp [turn,tick_zero,tick_pi]

theorem tick_neg (k : Int) : tick (-k) = -tick k := by
  simp only [tick,Int.cast_neg,neg_mul]
theorem tick_sub (a b : Int) : tick (a-b) = tick a-tick b := by
  rw [sub_eq_add_neg, tick_add,tick_neg,sub_eq_add_neg]
theorem tick_mono_weight {L : List Nat} {w w' : Nat→ℝ}
    (h : ∀ i∈L,w i≤ w' i) : (L.map w).sum ≤ (L.map w').sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun i hi => h i (List.mem_cons_of_mem a hi))

theorem atom_value (w : Nat→ℝ) (c : Int) (l : List Nat) :
    value w (atom c l) = tick c+(l.map w).sum := by
  unfold value atom
  exact congrArg (tick c+·) ((List.mergeSort_perm _ _).map w).sum_eq

def direct (b : Nat→Nat) (i j : Nat) : Recipe :=
  if i=j then atom 0 []
  else atom (-(turn (decide (j< i)))) [pair (b i) (b j)]

def fromAnchor (b s : Nat→Nat) (j : Nat) : Recipe :=
  atom (step (s j)) [pair 6 7,pair (b j) 7]
def toAnchor (b s : Nat→Nat) (i : Nat) : Recipe :=
  atom (step (5-s i)-1000000) [pair 6 7,pair (b i) 7]
def cross (b s : Nat→Nat) (i j : Nat) : Recipe :=
  atom (step (s j-s i-1)) [pair (b i) 7,pair (b j) 7]

def detour (b g : Nat→Nat) (i j a c : Nat) : Recipe :=
  atom (-(turn (decide (g a< i)) + turn (decide (j≤ g c)) + turn (decide (g c< g a))))
    ([pair (b i) a,pair c (b j)] ++ if a=c then [] else [pair a c])

def admissible (b s : Nat→Nat) (G : Option (Nat→Nat)) (i j : Nat) : List Recipe :=
  [direct b i j] ++
  ((if i=0 ∧ 0 < j then [fromAnchor b s j] else []) ++
  ((if j=0 ∧ 0 < i then [toAnchor b s i] else []) ++
  ((if 0 < i ∧ 0 < j ∧ s i < s j then [cross b s i j] else []) ++
  (match G with
   | none => []
   | some g => (List.range 2).flatMap (fun a => (List.range 2).map (detour b g i j a))))))

/-- Only one-way consequences of actual angles are needed. The inner
phase at index zero is the marked ray; the other four phases are in order. -/
structure Core (b s : Nat→Nat) (w t : Nat→ℝ) : Prop where
  chord : ∀ i j, i < 5 → j < 5 → i≠ j →
    w (pair (b i) (b j)) ≤ t j-t i+tick (turn (decide (j< i)))
  bracketStart : ∀ j, 0< j → j < 5 →
    tick (step (s j))+w (pair 6 7)+w (pair (b j) 7)≤ t j-t 0
  bracketStop : ∀ i, 0< i → i < 5 →
    tick (step (5-s i))+w (pair 6 7)+w (pair (b i) 7)≤ t 0-t i+Real.pi
  crossing : ∀ i j, 0< i → i < 5 → 0< j → j < 5 → s i< s j →
    tick (step (s j-s i-1))+w (pair (b i) 7)+w (pair (b j) 7)≤ t j-t i

structure Low (b g : Nat→Nat) (w t u : Nat→ℝ) : Prop where
  fromHigh : ∀ i a, i < 5 → a < 2 →
    w (pair (b i) a) ≤ u a-t i+tick (turn (decide (g a< i)))
  toHigh : ∀ j c, j < 5 → c < 2 →
    w (pair c (b j)) ≤ t j-u c+tick (turn (decide (j≤ g c)))
  inside : ∀ a c, a < 2 → c < 2 → a≠ c →
    w (pair a c) ≤ u c-u a+tick (turn (decide (g c< g a)))

theorem direct_le {b s : Nat→Nat} {w t : Nat→ℝ} (H : Core b s w t)
    {i j : Nat} (hi : i < 5) (hj : j < 5) :
    value w (direct b i j)≤ t j-t i := by
  by_cases E : i=j
  · subst j
    simp [direct,atom_value,tick_zero]
  · have h := H.chord i j hi hj E
    simp only [direct,if_neg E,atom_value,tick_neg,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    linarith only [h]

theorem detour_le {b g : Nat→Nat} {w t u : Nat→ℝ} (H : Low b g w t u)
    {i j a c : Nat} (hi : i < 5) (hj : j < 5) (ha : a < 2) (hc : c < 2) :
    value w (detour b g i j a c)≤ t j-t i := by
  by_cases E : a=c
  · subst c
    have h := H.fromHigh i a hi ha
    have h' := H.toHigh j a hj ha
    have hz : tick (turn false)=0 := by rw [show turn false=0 from rfl,tick_zero]
    have nilTail : (if a=a then ([] : List Nat) else [pair a a])=[] := if_pos rfl
    unfold detour
    rw [nilTail,List.append_nil,atom_value]
    simp [tick_neg,tick_add]
    linarith only [h,h',hz]
  · have h := H.fromHigh i a hi ha
    have h' := H.toHigh j c hj hc
    have h'' := H.inside a c ha hc E
    simp only [detour,if_neg E,atom_value,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,tick_neg,tick_add]
    linarith only [h,h',h'']

theorem admissible_le {b s : Nat→Nat} {G : Option (Nat→Nat)} {w t : Nat→ℝ}
    (H : Core b s w t)
    (L : ∀ g,G=some g → ∃ u,Low b g w t u)
    {i j : Nat} (hi : i < 5) (hj : j < 5) {p : Recipe}
    (hp : p∈admissible b s G i j) : value w p≤ t j-t i := by
  simp only [admissible,List.mem_append,List.mem_singleton] at hp
  rcases hp with h | (h | (h | (h | h)))
  · rw [h]
    exact direct_le H hi hj
  · by_cases hpos : i=0 ∧ 0< j
    · simp only [if_pos hpos,List.mem_singleton] at h
      rcases hpos with ⟨rfl,hj0⟩
      rw [h,fromAnchor,atom_value]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      linarith only [H.bracketStart j hj0 hj]
    · simp only [if_neg hpos,List.not_mem_nil] at h
  · by_cases hpos : j=0 ∧ 0< i
    · simp only [if_pos hpos,List.mem_singleton] at h
      rcases hpos with ⟨rfl,hi0⟩
      rw [h,toAnchor,atom_value,tick_sub,tick_pi]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      linarith only [H.bracketStop i hi0 hi]
    · simp only [if_neg hpos,List.not_mem_nil] at h
  · by_cases hpos : 0< i ∧ 0< j ∧ s i< s j
    · simp only [if_pos hpos,List.mem_singleton] at h
      rw [h,cross,atom_value]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      linarith only [H.crossing i j hpos.1 hi hpos.2.1 hj hpos.2.2]
    · simp only [if_neg hpos,List.not_mem_nil] at h
  · cases G with
    | none => simp only [List.not_mem_nil] at h
    | some g =>
      obtain ⟨u,Hu⟩ := L g rfl
      obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp h
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
      exact detour_le Hu hi hj (List.mem_range.mp ha) (List.mem_range.mp hc)

/-- The names of the intermediate vertices need not be distinct. -/
inductive Walk (b s : Nat→Nat) (G : Option (Nat→Nat)) : Nat→Nat→List Recipe→Prop
  | nil (i : Nat) : Walk b s G i i []
  | cons {i j k : Nat} {p : Recipe} {w : List Recipe} :
      i < 5 → j < 5 → p∈admissible b s G i j →
      Walk b s G j k w → Walk b s G i k (p::w)

theorem walk_le {b s : Nat→Nat} {G : Option (Nat→Nat)} {w t : Nat→ℝ}
    (H : Core b s w t) (L : ∀ g,G=some g → ∃ u,Low b g w t u)
    {i j : Nat} {p : List Recipe} (hp : Walk b s G i j p) :
    (p.map (value w)).sum≤ t j-t i := by
  induction hp with
  | nil i => simp
  | cons hi hj hp _ ih =>
    simp only [List.map_cons,List.sum_cons]
    have h := admissible_le H L hi hj hp
    linarith only [h,ih]

theorem cycle_impossible {b s : Nat→Nat} {G : Option (Nat→Nat)} {w t : Nat→ℝ}
    (H : Core b s w t) (L : ∀ g,G=some g → ∃ u,Low b g w t u)
    {i : Nat} {p : List Recipe} (hp : Walk b s G i i p)
    (pos : 0 < (p.map (value w)).sum) : False := by
  have h := walk_le H L hp
  linarith only [h,pos]

end
end A023393HighestChartCosts

namespace A023393HighestSimpleGates
open A023393CertifiedHighAngles
open scoped BigOperators

theorem tick_finset {ι : Type} (u : ι→Int) (S : Finset ι) :
    tick (∑ i∈S,u i) = ∑ i∈S,tick (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tick_zero]
  | @insert a S h ih => simp only [Finset.sum_insert h,tick_add,ih]

theorem tick_strict : StrictMono tick := by
  intro a b hab
  have h : (a:ℝ) < (b:ℝ) := by exact_mod_cast hab
  exact mul_lt_mul_of_pos_right h (div_pos Real.pi_pos (by norm_num))

theorem assignment_ticks {n : Nat} (θ : Fin (n+2)→ℝ) (u : Fin (n+2)→Int)
    (G : ∀ i j,i ≠ j → θ i ≤ θ j →
      tick (u i+u j) ≤ θ j-θ i ∧ tick (u i+u j) ≤ Real.pi-(θ j-θ i)) :
    2*(∑ i,u i) ≤ 1000000 := by
  have h := A023393Assignment.circular_assignment θ Real.pi
    (fun i => tick (u i)) (fun i => tick (u i)) (by
      intro i j he hl
      have E := G i j he hl
      rw [tick_add] at E
      exact ⟨E.1,by linarith only [E.2]⟩)
  simp only [←tick_finset,←tick_add,←tick_pi] at h
  have h' := tick_strict.le_iff_le.mp h
  linarith only [h']

def sixDual (i : Fin 6) : Int := if i=5 then -8903 else 101791
def sixRequired (i j : Fin 6) : Int := if i=5 ∨ j=5 then 92888 else 203583

theorem six_radius1_gate (θ : Fin 6→ℝ)
    (G : ∀ i j,i ≠ j → θ i ≤ θ j →
      tick (sixRequired i j) ≤ θ j-θ i ∧
      tick (sixRequired i j) ≤ Real.pi-(θ j-θ i)) : False := by
  have H : ∀ i j : Fin 6, sixDual i+sixDual j ≤ sixRequired i j := by decide +kernel
  have H' := assignment_ticks (n:=4) θ sixDual (fun i j he hl =>
    ⟨(tick_mono (H i j)).trans (G i j he hl).1,(tick_mono (H i j)).trans (G i j he hl).2⟩)
  have Q : (1000000:Int) < 2*(∑ i : Fin 6,sixDual i) := by decide +kernel
  exact (not_lt_of_ge H') Q

def fourDual (i : Fin 4) : Int := if i=0 then 110898 else if i=1 then 149160 else 120000

/-- Entries are for distinct indices among two lows and two observed large axes. -/
def fourRequired (i j : Fin 4) : Int :=
  if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then 340844
  else if i=0 ∨ j=0 then 230898
  else if i=1 ∨ j=1 then 269160
  else 247811

theorem four_radius3_gate (θ : Fin 4→ℝ)
    (G : ∀ i j,i ≠ j → θ i ≤ θ j →
      tick (fourRequired i j) ≤ θ j-θ i ∧
      tick (fourRequired i j) ≤ Real.pi-(θ j-θ i)) : False := by
  have H : ∀ (i j : Fin 4), i ≠ j →
      fourDual i+fourDual j ≤ fourRequired i j := by decide +kernel
  have H' := assignment_ticks (n:=2) θ fourDual (fun i j he hl =>
    ⟨(tick_mono (H i j he)).trans (G i j he hl).1,(tick_mono (H i j he)).trans (G i j he hl).2⟩)
  have Q : (1000000:Int) < 2*(∑ i : Fin 4,fourDual i) := by decide +kernel
  exact (not_lt_of_ge H') Q

/-- One low gap can have different lower bounds on its left and right end. -/
theorem no_four_of_three_asym
    (slot : Fin 4→Fin 3) (x u v : Fin 4→ℝ) (W : Fin 4→Fin 4→ℝ)
    (lo hi cap : Fin 3→ℝ)
    (hc : ∀ k,hi k-lo k ≤ cap k)
    (hx : ∀ i,lo (slot i)+u i ≤ x i ∧ x i ≤ hi (slot i)-v i)
    (hW : ∀ i j,i ≠ j → x i ≤ x j → W i j ≤ x j-x i)
    (hover : ∀ i j,i ≠ j → slot i=slot j → cap (slot i)< u i+W i j+v j) : False := by
  have collide : ∀ i j,i ≠ j → slot i=slot j → x i ≤ x j → False := by
    intro i j he hs hxy
    have hlo := (hx i).1
    have hhi := (hx j).2
    rw [←hs] at hhi
    linarith only [hlo,hhi,hc (slot i),hW i j he hxy,hover i j he hs]
  have inj : Function.Injective slot := by
    intro i j hs
    by_contra H
    rcases le_total (x i) (x j) with Q | Q
    · exact collide i j H hs Q
    · exact collide j i (Ne.symm H) hs.symm Q
  have h := Fintype.card_le_of_injective slot inj
  norm_num at h

end A023393HighestSimpleGates

namespace A023393HighestCertificateCorners

def samples (lo hi : Nat→Nat) : List Nat→List (Nat→Nat)
  | [] => [lo]
  | i::is => (samples lo hi is).flatMap (fun x =>
      [Function.update x i (lo i),Function.update x i (hi i)])

theorem all_choices (lo hi z : Nat→Nat) (I : List Nat)
    (hz : ∀ i∈I,z i=lo i ∨ z i=hi i) :
    ∃ x∈samples lo hi I, ∀ i∈I,x i=z i := by
  induction I with
  | nil => exact ⟨lo,List.mem_cons_self ..,by simp⟩
  | cons i I ih =>
    obtain ⟨x,hx,h⟩ := ih (fun j hj => hz j (List.mem_cons_of_mem i hj))
    obtain hr | hr := hz i (List.mem_cons_self ..)
    · refine ⟨Function.update x i (lo i),List.mem_flatMap.mpr ⟨x,hx,by simp⟩,?_⟩
      intro j hj
      by_cases e : j=i
      · subst j
        simpa only [Function.update_self] using hr.symm
      · rw [Function.update_of_ne e]
        exact h _ ((List.mem_cons.mp hj).resolve_left e)
    · refine ⟨Function.update x i (hi i),List.mem_flatMap.mpr ⟨x,hx,by simp⟩,?_⟩
      intro j hj
      by_cases e : j=i
      · subst j
        simpa only [Function.update_self] using hr.symm
      · rw [Function.update_of_ne e]
        exact h _ ((List.mem_cons.mp hj).resolve_left e)

theorem endpoints_of_sample (lo hi : Nat→Nat) (I : List Nat) {x : Nat→Nat}
    (hx : x∈samples lo hi I) (i : Nat) : x i=lo i ∨ x i=hi i := by
  induction I generalizing x with
  | nil =>
    have e : x=lo := List.mem_singleton.mp hx
    rw [e]
    exact Or.inl rfl
  | cons j I ih =>
    obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
    by_cases e : i=j
    · subst i
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp only [Function.update_self,true_or]
      · rw [List.mem_singleton] at hx'
        subst x
        simp only [Function.update_self,or_true]
    · rcases List.mem_cons.mp hx with rfl | hx'
      · simpa only [Function.update_of_ne e] using ih hy
      · rw [List.mem_singleton] at hx'
        subst x
        simpa only [Function.update_of_ne e] using ih hy

end A023393HighestCertificateCorners

namespace A023393HighestCertificateData
def edgeBook : Array (Int × Array Nat) := #[(0,#[20]),(0,#[2,3]),(0,#[29]),((-1000000),#[12,13]),(0,#[19]),(127850,#[31,47])]
def cycleBook : Array (Array Nat × Array Nat) := #[(#[1,2,3,4,1,2,3,4,1,2,3,4,1,2,3,4,1,2,3,4,1,2,3,4,1,2,3,4],#[0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,4,5,3,0,4,5,3,0,4,5,3])]
def lowBook : Array (Array Int) := #[]
def leafBook : Array (Array Int) := #[]
def nodes : Array (Array Nat) := #[]
end A023393HighestCertificateData

namespace A023393HighestIntegerEvaluator
open A023393M5 A023393HighestCertificateData
open A023393HighestCertificateCorners

structure RadialBox where
  lo : Nat → Nat
  hi : Nat → Nat

def first (k : Nat) : Nat := k/8
def second (k : Nat) : Nat := k%8

def sortedTick (T : TickTable) (a b : Nat) : Nat :=
  look T (min a b) (max a b)

def flatTick (T : TickTable) (B : RadialBox) (p : Nat) : Nat :=
  let a := first p
  let b := second p
  let hi := B.hi b
  min (sortedTick T (B.lo a) hi) (sortedTick T (min (B.hi a) hi) hi)

def near (a b : Nat) : Bool := decide (a ≤ b+2000 ∧ b ≤ a+2000)

def stable (B : RadialBox) (p : Nat) : Bool :=
  near (B.lo (first p)) (B.hi (second p)) &&
    near (B.hi (first p)) (B.lo (second p))

def atCorner (T : TickTable) (B : RadialBox) (x : Nat → Nat) (p : Nat) : Nat :=
  if stable B p then
    let a := x (first p)
    let b := x (second p)
    if a*a+b*b ≤ 4000000 then 500000 else min 500000 (sortedTick T a b)
  else flatTick T B p

def recipe (weight : Nat → Nat) (i : Nat) : Int :=
  let e := edgeBook[i]?.getD (0,#[])
  e.1 + (e.2.toList.map fun k => (weight k : Int)).sum

def edgesOf (i : Nat) : Array Nat :=
  (cycleBook[i]?.getD (#[],#[])).2

def cycleCost (weight : Nat → Nat) (i : Nat) : Int :=
  ((edgesOf i).toList.map (recipe weight)).sum

def support (B : RadialBox) (i : Nat) : List Nat :=
  let terms := (edgesOf i).toList.flatMap (fun j => (edgeBook[j]?.getD (0,#[])).2.toList)
  let variableTerms := terms.filter (stable B)
  let coords := variableTerms.flatMap (fun p => [first p,second p])
  (coords.filter (fun k => decide (B.lo k ≠ B.hi k))).eraseDups

def checkedFlat (T : TickTable) (B : RadialBox) (i : Nat) : Bool :=
  decide (0 < cycleCost (flatTick T B) i)

def checkedCorner (T : TickTable) (B : RadialBox) (i : Nat) : Bool :=
  (samples B.lo B.hi (support B i)).all (fun x =>
    decide (0 < cycleCost (atCorner T B x) i))

/-- A low-case row uses positive references for flat, negative
references for corner. Zero is invalid. -/
def checkedLow (T : TickTable) (B : RadialBox) (code : Int) : Bool :=
  if code > 0 then checkedFlat T B (code.natAbs-1)
  else if code < 0 then checkedCorner T B (code.natAbs-1)
  else false

/-- The zero cases are geometric adjacency gates and must be
checked by the separate shape guard, not by this arithmetic layer. -/
def costChecks (T : TickTable) (B : RadialBox) (i : Nat) : Bool :=
  (leafBook[i]?.getD #[]).toList.all (fun c =>
    if c > 0 then checkedFlat T B (c.natAbs-1)
    else if c < 0 then
      (lowBook[c.natAbs-1]?.getD #[]).toList.all (checkedLow T B)
    else true)

end A023393HighestIntegerEvaluator

namespace A023393HighestPackedSoundness
open A023393HighestCertificateData A023393HighestIntegerEvaluator
open A023393HighestChartCosts A023393CertifiedHighAngles

def readRecipe (i : Nat) : Recipe :=
  let e := edgeBook[i]?.getD (0,#[])
  (e.1,e.2.toList)

def readCycle (i : Nat) : List Recipe :=
  ((cycleBook[i]?.getD (#[],#[])).2.toList).map readRecipe

def goodPair (p : Nat) : Bool := decide (p/8 < p%8 ∧ p/8 < 8)

def checkOne (b s : Nat→Nat) (G : Option (Nat→Nat)) (i j e : Nat) : Bool :=
  decide (i < 5 ∧ j < 5 ∧ e< edgeBook.size) &&
    (readRecipe e).2.all goodPair &&
    (admissible b s G i j).any (fun q => decide (readRecipe e=q))

def checkPath (b s : Nat→Nat) (G : Option (Nat→Nat)) (v : Nat) :
    Nat→List Nat→List Nat→Bool
  | u, [], [] => decide (u=v)
  | u, j::js, e::es => checkOne b s G u j e && checkPath b s G v j js es
  | _, _, _ => false

def checkCycle (b s : Nat→Nat) (G : Option (Nat→Nat)) (i : Nat) : Bool :=
  match cycleBook[i]? with
  | none => false
  | some (vs,es) =>
    match vs.toList with
    | [] => false
    | v::js => checkPath b s G v v (js++[v]) es.toList

theorem checkOne_valid {b s : Nat→Nat} {G : Option (Nat→Nat)} {i j e : Nat}
    (h : checkOne b s G i j e=true) :
    i < 5 ∧ j < 5 ∧ e< edgeBook.size ∧
    (∀ p∈(readRecipe e).2, p/8< p%8 ∧ p/8 < 8) ∧
    readRecipe e∈admissible b s G i j := by
  simp only [checkOne,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh : ∃ q∈admissible b s G i j, (decide (readRecipe e=q))=true :=
    List.any_eq_true.mp h.2
  obtain ⟨q,hq,eq⟩ := hh
  have E : readRecipe e=q := of_decide_eq_true eq
  exact ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2,
    fun p hp => of_decide_eq_true ((List.all_eq_true.mp h.1.2) p hp),E.symm ▸ hq⟩

theorem checkPath_valid {b s : Nat→Nat} {G : Option (Nat→Nat)} {v : Nat}
    (js es : List Nat) {u : Nat} (h : checkPath b s G v u js es=true) :
    Walk b s G u v (es.map readRecipe) ∧
      ∀ q∈es.map readRecipe, ∀ p∈q.2, p/8< p%8 ∧ p/8 < 8 := by
  induction js generalizing es u with
  | nil =>
    cases es with
    | nil =>
      have hu : u=v := of_decide_eq_true h
      subst u
      exact ⟨Walk.nil _,by simp⟩
    | cons e es => simp [checkPath] at h
  | cons j js ih =>
    cases es with
    | nil => simp [checkPath] at h
    | cons e es =>
      have hh : checkOne b s G u j e=true ∧ checkPath b s G v j js es=true := by
        simpa only [checkPath,Bool.and_eq_true] using h
      have h0 := checkOne_valid hh.1
      have h1 := ih es hh.2
      refine ⟨Walk.cons h0.1 h0.2.1 h0.2.2.2.2 h1.1,?_⟩
      intro q hq p hp
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h0.2.2.2.1 p hp
      · exact h1.2 q hq p hp

theorem checkCycle_valid {b s : Nat→Nat} {G : Option (Nat→Nat)} {i : Nat}
    (h : checkCycle b s G i=true) :
    (∃ v, Walk b s G v v (readCycle i)) ∧
      ∀ q∈readCycle i,∀ p∈q.2,p/8< p%8 ∧ p/8 < 8 := by
  cases he : cycleBook[i]? with
  | none => simp only [checkCycle,he,Bool.false_eq_true] at h
  | some C =>
    cases C with
    | mk a e =>
      cases ha : a.toList with
      | nil => simp only [checkCycle,he,ha,Bool.false_eq_true] at h
      | cons v js =>
        have hp := checkPath_valid (js++[v]) e.toList (show checkPath b s G v v (js++[v]) e.toList=true by
          simpa only [checkCycle,he,ha] using h)
        simpa [readCycle,he] using And.intro (show ∃ p, Walk b s G p p (e.toList.map readRecipe) from ⟨v,hp.1⟩) hp.2

theorem one_raw_value (z : Nat→Nat) (r : Recipe) :
    value (fun i => tick (z i:Int)) r =
      tick (r.1+(r.2.map (fun i => (z i:Int))).sum) := by
  simp only [value,tick_add,tick_sum,List.map_map,Function.comp_def]

theorem raw_total (z : Nat→Nat) (r : List Recipe) :
    (r.map (value (fun i => tick (z i:Int)))).sum =
      tick ((r.map (fun e => e.1+(e.2.map (fun j => (z j:Int))).sum)).sum) := by
  induction r with
  | nil => simp only [List.map_nil,List.sum_nil,tick_zero]
  | cons e r ih => simp only [List.map_cons,List.sum_cons,tick_add,one_raw_value,ih]

theorem cost_is_raw (z : Nat→Nat) (i : Nat) :
    (readCycle i |>.map (value (fun p => tick (z p:Int)))).sum =
      tick (cycleCost z i) := by
  rw [raw_total]
  unfold readCycle cycleCost edgesOf
  rw [List.map_map]
  apply congrArg tick
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rfl

theorem valid_positive_flat {b s : Nat→Nat} {G : Option (Nat→Nat)} (z : Nat→Nat) (i : Nat)
    (hc : checkCycle b s G i=true) (hp : 0< cycleCost z i)
    {t : Nat→ℝ}
    (H : Core b s (fun p => tick (z p:Int)) t)
    (L : ∀ g,G=some g → ∃ u, Low b g (fun p => tick (z p:Int)) t u) : False := by
  obtain ⟨⟨v,hv⟩,_⟩ := checkCycle_valid hc
  apply cycle_impossible H L hv
  rw [cost_is_raw]
  exact tick_pos hp

end A023393HighestPackedSoundness

namespace A023393HighestPersistentCuts
open A023393HighestCertificateData A023393HighestIntegerEvaluator
open A023393HighestPackedSoundness A023393HighestChartCosts A023393CertifiedHighAngles
open A023393HighestCornerBridge A023393HighestCertificateCorners
open A023393ClippedCorner A023393M5
noncomputable section
open Set

def fstIdx (p : Nat) : Fin 8 := ⟨p/8%8,Nat.mod_lt _ (by decide)⟩
def sndIdx (p : Nat) : Fin 8 := ⟨p%8,Nat.mod_lt _ (by decide)⟩

theorem fst_value {p : Nat} (hp : p/8 < 8) : (fstIdx p).val=p/8 :=
  Nat.mod_eq_of_lt hp
theorem snd_value (p : Nat) : (sndIdx p).val=p%8 := rfl

def loLog (B : RadialBox) (j : Fin 8) : ℝ := Real.log (rad (B.lo j.val))
def hiLog (B : RadialBox) (j : Fin 8) : ℝ := Real.log (rad (B.hi j.val))

def piece (T : TickTable) (B : RadialBox) (p : Nat) : Piece (Fin 8) :=
  if stable B p then .chord (fstIdx p) (sndIdx p) else .constant (tick (flatTick T B p:Int))

def pieces (T : TickTable) (B : RadialBox) (ds : List Recipe) : List (Piece (Fin 8)) :=
  ds.flatMap (fun q => q.2.map (piece T B))

def constant (ds : List Recipe) : ℝ := tick ((ds.map Prod.fst).sum)

theorem score_exact (T : TickTable) (B : RadialBox) (ds : List Recipe) (y : Fin 8→ℝ) :
    score (constant ds) (pieces T B ds) y =
      (ds.map (value (fun p => (piece T B p).value y))).sum := by
  induction ds with
  | nil => simp only [score,constant,pieces,List.map_nil,List.flatMap_nil,List.sum_nil,tick_zero,zero_add]
  | cons a ds ih =>
    simp only [score,constant,pieces,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.map_append,List.sum_append,List.map_map,Function.comp_def,tick_add,value] at ih ⊢
    linarith only [ih]

theorem radius_pos_of_box {B : RadialBox}
    (P : ∀ i < 8,0 < B.lo i ∧ B.lo i ≤ B.hi i) (i : Fin 8) :
    0 < rad (B.lo i.val) ∧ 0 < rad (B.hi i.val) := by
  have h := P i.val i.isLt
  have h' := h.1.trans_le h.2
  have hl : (0:ℝ) < (B.lo i.val:ℝ) := by exact_mod_cast h.1
  have hh : (0:ℝ) < (B.hi i.val:ℝ) := by exact_mod_cast h'
  unfold rad
  exact ⟨div_pos hl (by norm_num),div_pos hh (by norm_num)⟩

theorem log_box_values {B : RadialBox} (P : ∀ i < 8,0 < B.lo i ∧ B.lo i ≤ B.hi i)
    {y : Fin 8→ℝ} (hy : InBox (loLog B) (hiLog B) y) (i : Fin 8) :
    rad (B.lo i.val) ≤ Real.exp (y i) ∧ Real.exp (y i) ≤ rad (B.hi i.val) := by
  have h := hy i
  have p := radius_pos_of_box P i
  change Real.log (rad (B.lo i.val)) ≤ y i ∧ y i ≤ Real.log (rad (B.hi i.val)) at h
  exact ⟨by simpa only [Real.exp_log p.1] using Real.exp_le_exp.mpr h.1,
    by simpa only [Real.exp_log p.2] using Real.exp_le_exp.mpr h.2⟩

theorem from_log_valid {B : RadialBox} {T : TickTable}
    (P : ∀ i < 8,0 < B.lo i ∧ B.lo i ≤ B.hi i) (p : Nat)
    (pg : p/8 < p%8 ∧ p/8 < 8) :
    (piece T B p).Valid (loLog B) (hiLog B) := by
  by_cases hp : stable B p=true
  · simp only [piece,if_pos hp,Piece.Valid]
    constructor
    · intro h
      have H := congrArg Fin.val h
      rw [fst_value pg.2,snd_value] at H
      exact (ne_of_lt pg.1) H
    · intro y hy
      have C := hp
      simp only [stable,near,Bool.and_eq_true,first,second] at C
      have C₀ := of_decide_eq_true C.1
      have C₁ := of_decide_eq_true C.2
      apply stable_of_bounds (log_box_values P hy _) (log_box_values P hy _)
      · simp only [fst_value pg.2,snd_value,rad]
        have H : (B.hi (p/8):ℝ) ≤ (B.lo (p%8):ℝ)+2000 := by exact_mod_cast C₁.1
        linarith only [H]
      · simp only [fst_value pg.2,snd_value,rad]
        have H : (B.hi (p%8):ℝ) ≤ (B.lo (p/8):ℝ)+2000 := by exact_mod_cast C₀.2
        linarith only [H]
  · simp only [piece,if_neg hp,Piece.Valid]

theorem support_tracks {B : RadialBox} {i : Nat} {e : Recipe} {p k : Nat}
    (he : e∈readCycle i) (hp : p∈e.2) (hs : stable B p=true)
    (hk : k=p/8 ∨ k=p%8) (H : B.lo k ≠ B.hi k) : k∈support B i := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  have hJ : j ∈ (edgesOf i).toList := hj
  have hP : p∈((edgesOf i).toList.flatMap (fun j => (edgeBook[j]?.getD (0,#[])).2.toList)) :=
    List.mem_flatMap.mpr ⟨j,hJ,hp⟩
  unfold support
  apply List.mem_eraseDups.mpr
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨hP,hs⟩,?_⟩,decide_eq_true H⟩
  simpa [first,second] using hk

theorem endpoint_matches {B : RadialBox} {i : Nat} {e : Recipe} {p k : Nat}
    (he : e∈readCycle i) (hp : p∈e.2) (hs : stable B p=true)
    (hk : k=p/8 ∨ k=p%8) {x z : Nat→Nat}
    (hxy : ∀ j∈support B i,x j=z j)
    (hx : x k=B.lo k ∨ x k=B.hi k) (hz : z k=B.lo k ∨ z k=B.hi k) :
    x k=z k := by
  by_cases H : B.lo k=B.hi k
  · rcases hx with X | X <;> rcases hz with Z | Z <;> rw [X,Z] <;> first | rfl | exact H | exact H.symm
  · exact hxy k (support_tracks he hp hs hk H)

theorem lift_recipe_pointwise {w w' : Nat→ℝ} {q : Recipe}
    (h : ∀ p∈q.2,w p ≤ w' p) : value w q ≤ value w' q :=
  add_le_add (le_refl _) (tick_mono_weight h)

theorem lift_full_score {w w' : Nat→ℝ} {ds : List Recipe}
    (h : ∀ q∈ds,∀ p∈q.2,w p ≤ w' p) :
    (ds.map (value w)).sum ≤ (ds.map (value w')).sum := by
  induction ds with
  | nil => simp
  | cons q ds ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (lift_recipe_pointwise (h q (List.mem_cons_self ..)))
      (ih fun e he => h e (List.mem_cons_of_mem q he))

theorem certify_corner_positive {T : TickTable} {B : RadialBox} {i : Nat}
    (ht : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i ≤ B.hi i)
    (hg : ∀ e∈readCycle i,∀ p∈e.2,p/8 < p%8 ∧ p/8 < 8)
    (hc : checkedCorner T B i=true)
    {y : Fin 8→ℝ} (hy : InBox (loLog B) (hiLog B) y) :
    0 < (readCycle i |>.map (value (fun p => (piece T B p).value y))).sum := by
  rw [←score_exact]
  apply positive_of_corners _ _ _ _ _ hy ?_ ?_
  · intro e he
    obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact from_log_valid P p (hg q hq p hp)
  · intro Y _ corner
    let z (j : Nat) : Nat :=
      if hj : j < 8 then
        if Y ⟨j,hj⟩=loLog B ⟨j,hj⟩ then B.lo j else B.hi j
      else B.lo j
    have hz (j : Nat) : z j=B.lo j ∨ z j=B.hi j := by
      unfold z
      split
      · split
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact Or.inl rfl
    have eqZ (j : Fin 8) : Real.exp (Y j)=rad (z j.val) := by
      have hj := radius_pos_of_box P j
      dsimp only [z]
      rw [dif_pos j.isLt]
      by_cases e : Y j=loLog B j
      · rw [if_pos e,e,loLog,Real.exp_log hj.1]
      · have e' := (corner j).resolve_left e
        rw [if_neg e,e',hiLog,Real.exp_log hj.2]
    obtain ⟨x,hx,hxZ⟩ := all_choices B.lo B.hi z (support B i) (fun j _ => hz j)
    have hc' : decide (0 < cycleCost (atCorner T B x) i)=true := by
      exact (List.all_eq_true.mp hc) _ hx
    have h0 := tick_pos (of_decide_eq_true hc')
    rw [←cost_is_raw] at h0
    rw [score_exact]
    refine h0.trans_le (lift_full_score ?_)
    intro e he p hp
    by_cases hStable : stable B p=true
    · have pp := hg e he p hp
      have H0 : x (p/8)=z (p/8) := endpoint_matches he hp hStable (Or.inl rfl)
        hxZ (endpoints_of_sample _ _ _ hx _) (hz _)
      have H1 : x (p%8)=z (p%8) := endpoint_matches he hp hStable (Or.inr rfl)
        hxZ (endpoints_of_sample _ _ _ hx _) (hz _)
      simp only [atCorner,piece,if_pos hStable,Piece.value,eqZ,fst_value pp.2,snd_value,
        first,second,H0,H1]
      have zp (k : Nat) (hk : k < 8) : 0 < z k := by
        rcases hz k with Q | Q
        · rw [Q]
          exact (P k hk).1
        · rw [Q]
          exact (P k hk).1.trans_le (P k hk).2
      exact corner_value_ge ht (zp _ pp.2) (zp _ (Nat.mod_lt _ (by decide)))
    · simp only [atCorner,piece,if_neg hStable,Piece.value,le_refl]

end
end A023393HighestPersistentCuts

namespace A023393HighPhysicalWeights
open A023393M5 A023393AngleTick6 A023393CertifiedHighAngles
open A023393HighestIntegerEvaluator A023393HighestPersistentCuts
open A023393HighestCornerBridge A023393HighestChartCosts
noncomputable section
open Set

/-- A table and real log-radii box certify the actual physical chord
bound for every valid pair address, flat or separately concave. -/
theorem piece_le_signed_arcs {T : TickTable} {B : RadialBox} {y : Fin 8→ℝ}
    (hT : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i≤ B.hi i)
    (hy : InBox (loLog B) (hiLog B) y) {p : Nat}
    (pg : p/8 < p%8 ∧ p/8 < 8)
    (hm : Real.exp (y (fstIdx p))≤ Real.exp (y (sndIdx p))) {δ : ℝ}
    (hδ : 0≤ δ ∧ δ≤ Real.pi)
    (hD : 4≤ D (Real.exp (y (fstIdx p))) (Real.exp (y (sndIdx p))) (Real.cos δ) ∧
      4≤ D (Real.exp (y (fstIdx p))) (Real.exp (y (sndIdx p))) (-Real.cos δ)) :
    (piece T B p).value y≤ δ ∧ (piece T B p).value y≤ Real.pi-δ := by
  by_cases hS : stable B p=true
  · simp only [piece,if_pos hS,Piece.value]
    exact clipped_gap (Real.exp_pos _) (Real.exp_pos _) hδ hD
  · have A : rad (B.lo (first p))≤ Real.exp (y (fstIdx p)) ∧
        Real.exp (y (fstIdx p))≤ rad (B.hi (first p)) := by
      simpa only [fst_value pg.2,first] using log_box_values P hy (fstIdx p)
    have C : Real.exp (y (sndIdx p))≤ rad (B.hi (second p)) := by
      simpa only [snd_value,second] using (log_box_values P hy (sndIdx p)).2
    simp only [piece,if_neg hS,Piece.value]
    exact flat_gap (L:=B.lo (first p)) (U:=B.hi (first p)) (H:=B.hi (second p))
      (k:=flatTick T B p) hT (Real.exp_pos _) hm A C hδ hD
      (min_le_left _ _) (min_le_right _ _)

theorem pair_decode (i j : Fin 8) :
    (pair i.val j.val)/8=min i.val j.val ∧ (pair i.val j.val)%8=max i.val j.val := by
  have H : max i.val j.val < 8 := max_lt_iff.mpr ⟨i.isLt,j.isLt⟩
  unfold pair
  constructor <;> omega

theorem ordered_pair_indices {i j : Fin 8} (h : i < j) :
    (pair i.val j.val)/8 < (pair i.val j.val)%8 ∧ (pair i.val j.val)/8 < 8 ∧
      fstIdx (pair i.val j.val)=i ∧ sndIdx (pair i.val j.val)=j := by
  have hh : i.val < j.val := h
  have A := (pair_decode i j).1
  have B := (pair_decode i j).2
  rw [min_eq_left hh.le] at A
  rw [max_eq_right hh.le] at B
  have U : (pair i.val j.val)/8 < 8 := by simpa only [A] using i.isLt
  refine ⟨by simpa only [A,B] using hh,U,?_,?_⟩
  · exact Fin.ext ((fst_value U).trans A)
  · exact Fin.ext ((snd_value _).trans B)

def shift (wrap : Bool) (u v : ℝ) : ℝ :=
  v-u+tick (turn wrap)

structure SignedRays (y θ : Fin 8→ℝ) : Prop where
  ordered : Monotone (fun i => Real.exp (y i))
  range : ∀ i,θ i∈Icc 0 Real.pi
  signed : ∀ i j,i ≠ j →
    4≤ D (Real.exp (y i)) (Real.exp (y j)) (Real.cos (θ j-θ i)) ∧
      4≤ D (Real.exp (y i)) (Real.exp (y j)) (-Real.cos (θ j-θ i))

theorem cos_symmetric_pair {a b z : ℝ} : D a b z=D b a z := by
  unfold D
  ring

theorem signed_shift {y θ : Fin 8→ℝ} (S : SignedRays y θ)
    {i j k l : Fin 8} (hne : i ≠ j)
    (order : (k=i ∧ l=j) ∨ (k=j ∧ l=i))
    (wrap : Bool) :
    4≤ D (Real.exp (y k)) (Real.exp (y l)) (Real.cos (shift wrap (θ i) (θ j))) ∧
      4≤ D (Real.exp (y k)) (Real.exp (y l)) (-Real.cos (shift wrap (θ i) (θ j))) := by
  have H := S.signed i j hne
  rcases order with ⟨hk,hl⟩ | ⟨hk,hl⟩
  · rw [hk,hl]
    cases wrap
    · simpa [shift,tick_turn] using H
    · simpa [shift,tick_turn,Real.cos_add_pi] using H.symm
  · rw [hk,hl]
    have H' :
      4≤ D (Real.exp (y j)) (Real.exp (y i)) (Real.cos (θ j-θ i)) ∧
        4≤ D (Real.exp (y j)) (Real.exp (y i)) (-Real.cos (θ j-θ i)) := by
      constructor
      · rw [cos_symmetric_pair]
        exact H.1
      · rw [cos_symmetric_pair]
        exact H.2
    cases wrap
    · simpa [shift,tick_turn] using H'
    · simpa [shift,tick_turn,Real.cos_add_pi] using H'.symm

theorem shift_in_range {u v : ℝ} (hu : u∈Icc 0 Real.pi) (hv : v∈Icc 0 Real.pi)
    (wrap : Bool) (h : if wrap then v≤ u else u≤ v) :
    0≤ shift wrap u v ∧ shift wrap u v≤ Real.pi := by
  cases wrap
  · have ho : u≤ v := h
    have q : 0≤ v-u ∧ v-u≤ Real.pi :=
      ⟨sub_nonneg.mpr ho,by linarith only [hu.1,hv.2]⟩
    simpa [shift,tick_turn] using q
  · have ho : v≤ u := h
    have q : 0≤ v-u+Real.pi ∧ v-u+Real.pi≤ Real.pi :=
      ⟨by linarith only [hu.2,hv.1],by linarith only [ho]⟩
    simpa [shift,tick_turn] using q

theorem chord_bound {T : TickTable} {B : RadialBox} {y θ : Fin 8→ℝ}
    (hT : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i≤ B.hi i)
    (hy : InBox (loLog B) (hiLog B) y) (S : SignedRays y θ)
    {i j : Fin 8} (hne : i≠ j) (wrap : Bool)
    (hOrder : if wrap then θ j≤ θ i else θ i≤ θ j) :
    (piece T B (pair i.val j.val)).value y≤ shift wrap (θ i) (θ j) := by
  have hR := shift_in_range (S.range i) (S.range j) wrap hOrder
  rcases lt_or_gt_of_ne hne with h | h
  · have C := ordered_pair_indices h
    have HM : Real.exp (y (fstIdx (pair i.val j.val)))≤
          Real.exp (y (sndIdx (pair i.val j.val))) := by
      simpa only [C.2.2.1,C.2.2.2] using S.ordered h.le
    have HS : 4≤ D (Real.exp (y (fstIdx (pair i.val j.val))))
          (Real.exp (y (sndIdx (pair i.val j.val)))) (Real.cos (shift wrap (θ i) (θ j))) ∧
        4≤ D (Real.exp (y (fstIdx (pair i.val j.val))))
          (Real.exp (y (sndIdx (pair i.val j.val)))) (-Real.cos (shift wrap (θ i) (θ j))) := by
      simpa only [C.2.2.1,C.2.2.2] using signed_shift S hne (k:=i) (l:=j)
        (Or.inl ⟨rfl,rfl⟩) wrap
    exact (piece_le_signed_arcs hT P hy ⟨C.1,C.2.1⟩ HM hR HS).1
  · have EQ : pair i.val j.val=pair j.val i.val := by unfold pair; rw [min_comm,max_comm]
    rw [EQ]
    have C := ordered_pair_indices h
    have HM : Real.exp (y (fstIdx (pair j.val i.val)))≤
          Real.exp (y (sndIdx (pair j.val i.val))) := by
      simpa only [C.2.2.1,C.2.2.2] using S.ordered h.le
    have HS : 4≤ D (Real.exp (y (fstIdx (pair j.val i.val))))
          (Real.exp (y (sndIdx (pair j.val i.val)))) (Real.cos (shift wrap (θ i) (θ j))) ∧
        4≤ D (Real.exp (y (fstIdx (pair j.val i.val))))
          (Real.exp (y (sndIdx (pair j.val i.val)))) (-Real.cos (shift wrap (θ i) (θ j))) := by
      simpa only [C.2.2.1,C.2.2.2] using signed_shift S hne (k:=j) (l:=i)
        (Or.inr ⟨rfl,rfl⟩) wrap
    exact (piece_le_signed_arcs hT P hy ⟨C.1,C.2.1⟩ HM hR HS).1

end
end A023393HighPhysicalWeights

namespace A023393ShortWordPerimeter
open A023393HighestChartCosts A023393CertifiedHighAngles
noncomputable section

/-- A chronological subsequence of real phases. Intermediate deleted
rays are not used in any lower bound. -/
inductive ArcPath (θ : Fin 8→ℝ) : Fin 8→Fin 8→List Nat→Prop
  | nil (start : Fin 8) : ArcPath θ start start []
  | step {i j k : Fin 8} {R : List Nat} : i ≠ j → θ i≤ θ j →
      ArcPath θ j k R → ArcPath θ i k (pair i.val j.val::R)

def tailEnd (a : Fin 8) : List (Fin 8)→Fin 8
  | [] => a
  | b::R => tailEnd b R

def tailPairs (a : Fin 8) : List (Fin 8)→List Nat
  | [] => []
  | b::R => pair a.val b.val :: tailPairs b R

theorem arcPath_of_word (θ : Fin 8→ℝ) (a : Fin 8) (tail : List (Fin 8))
    (distinct : (a::tail).Nodup)
    (ordered : (a::tail).Pairwise (fun i j => θ i≤ θ j)) :
    ArcPath θ a (tailEnd a tail) (tailPairs a tail) := by
  induction tail generalizing a with
  | nil => exact ArcPath.nil _
  | cons b R ih =>
    have ab : a≠ b := by
      intro E
      have h := (List.nodup_cons.mp distinct).1
      apply h
      rw [E]
      exact List.mem_cons_self ..
    have ht : θ a≤ θ b := (List.pairwise_cons.mp ordered).1 _ (List.mem_cons_self ..)
    exact ArcPath.step ab ht
      (ih b (List.nodup_cons.mp distinct).2 (List.pairwise_cons.mp ordered).2)

theorem arcPath_of_subword (θ : Fin 8→ℝ) (a : Fin 8) (tail host : List (Fin 8))
    (selected : (a::tail).Sublist host) (hostDist : host.Nodup)
    (hostOrd : host.Pairwise (fun i j => θ i≤ θ j)) :
    ArcPath θ a (tailEnd a tail) (tailPairs a tail) :=
  arcPath_of_word θ a tail (List.Nodup.sublist selected hostDist) (List.Pairwise.sublist selected hostOrd)

theorem path_telescopes {θ : Fin 8→ℝ} {w : Nat→ℝ} {i j : Fin 8} {R : List Nat}
    (P : ArcPath θ i j R)
    (chord : ∀ a b,a ≠ b → θ a≤ θ b → w (pair a.val b.val)≤ θ b-θ a) :
    (R.map w).sum≤ θ j-θ i := by
  induction P with
  | nil i => simp
  | step ne ord _ ih =>
    simp only [List.map_cons,List.sum_cons]
    linarith only [chord _ _ ne ord,ih]

theorem perimeter_le_pi {θ : Fin 8→ℝ} {w : Nat→ℝ} {i j : Fin 8} {R : List Nat}
    (P : ArcPath θ i j R)
    (chord : ∀ a b,a ≠ b → θ a≤ θ b → w (pair a.val b.val)≤ θ b-θ a)
    (wrapBound : w (pair j.val i.val)≤ θ i-θ j+Real.pi) :
    (R.map w).sum+w (pair j.val i.val)≤ Real.pi := by
  have H := path_telescopes P chord
  linarith only [H,wrapBound]

theorem positive_tick_word_impossible {θ : Fin 8→ℝ} {i j : Fin 8} {R : List Nat}
    (z : Nat→Nat) (P : ArcPath θ i j R)
    (chord : ∀ a b,a ≠ b → θ a≤ θ b → tick (z (pair a.val b.val):Int)≤ θ b-θ a)
    (wrapBound : tick (z (pair j.val i.val):Int)≤ θ i-θ j+Real.pi)
    (Z : 1000000 < (R.map z).sum+z (pair j.val i.val)) : False := by
  have H := perimeter_le_pi (w:=fun p => tick (z p:Int)) P chord wrapBound
  have E : ∀ (L : List Nat), (L.map (fun x => tick (z x:Int))).sum =
      tick ((L.map (fun x => (z x:Int))).sum) := by
    intro L
    induction L with
    | nil => simp only [List.map_nil,List.sum_nil,tick_zero]
    | cons a L ih => simp only [List.map_cons,List.sum_cons,ih,tick_add]
  have S (L : List Nat) : (L.map (fun x => (z x:Int))).sum=((L.map z).sum:Int) := by
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
  rw [E,S,←tick_add,←tick_pi] at H
  have M : (1000000:Int)< ((R.map z).sum:Int)+z (pair j.val i.val) := by exact_mod_cast Z
  have Q := tick_pos (sub_pos.mpr M)
  rw [tick_sub] at Q
  linarith only [H,Q]

end
end A023393ShortWordPerimeter

namespace A023393PhysicalFlatArc
open A023393M5 A023393AngleTick6 A023393CertifiedHighAngles
open A023393HighestIntegerEvaluator A023393HighestPersistentCuts A023393HighestCornerBridge
open A023393HighestChartCosts A023393HighPhysicalWeights
noncomputable section

theorem piece_flat_bound {T : TickTable} {B : RadialBox} {y : Fin 8→ℝ}
    (hT : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i≤ B.hi i)
    (hy : InBox (loLog B) (hiLog B) y) {p : Nat} (hp : p/8 < 8)
    (hm : Real.exp (y (fstIdx p))≤ Real.exp (y (sndIdx p))) {δ : ℝ}
    (hδ : 0≤ δ ∧ δ≤ Real.pi)
    (hD : 4≤ D (Real.exp (y (fstIdx p))) (Real.exp (y (sndIdx p))) (Real.cos δ) ∧
      4≤ D (Real.exp (y (fstIdx p))) (Real.exp (y (sndIdx p))) (-Real.cos δ)) :
    tick (flatTick T B p:Int)≤ δ ∧ tick (flatTick T B p:Int)≤ Real.pi-δ := by
  have A : rad (B.lo (first p))≤ Real.exp (y (fstIdx p)) ∧
      Real.exp (y (fstIdx p))≤ rad (B.hi (first p)) := by
    simpa only [fst_value hp,first] using log_box_values P hy (fstIdx p)
  have C : Real.exp (y (sndIdx p))≤ rad (B.hi (second p)) := by
    simpa only [snd_value,second] using (log_box_values P hy (sndIdx p)).2
  exact flat_gap (L:=B.lo (first p)) (U:=B.hi (first p)) (H:=B.hi (second p))
    (k:=flatTick T B p) hT (Real.exp_pos _) hm A C hδ hD
    (min_le_left _ _) (min_le_right _ _)

theorem flat_arc {T : TickTable} {B : RadialBox} {y θ : Fin 8→ℝ}
    (hT : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i≤ B.hi i)
    (hy : InBox (loLog B) (hiLog B) y) (S : SignedRays y θ)
    {i j : Fin 8} (hne : i≠ j) (wrap : Bool)
    (hOrder : if wrap then θ j≤ θ i else θ i≤ θ j) :
    tick (flatTick T B (pair i.val j.val):Int)≤ shift wrap (θ i) (θ j) := by
  have hR := shift_in_range (S.range i) (S.range j) wrap hOrder
  rcases lt_or_gt_of_ne hne with h | h
  · have C := ordered_pair_indices h
    have HM : Real.exp (y (fstIdx (pair i.val j.val)))≤
          Real.exp (y (sndIdx (pair i.val j.val))) := by
      simpa only [C.2.2.1,C.2.2.2] using S.ordered h.le
    have HS : 4≤ D (Real.exp (y (fstIdx (pair i.val j.val))))
          (Real.exp (y (sndIdx (pair i.val j.val)))) (Real.cos (shift wrap (θ i) (θ j))) ∧
        4≤ D (Real.exp (y (fstIdx (pair i.val j.val))))
          (Real.exp (y (sndIdx (pair i.val j.val)))) (-Real.cos (shift wrap (θ i) (θ j))) := by
      simpa only [C.2.2.1,C.2.2.2] using signed_shift S hne (k:=i) (l:=j)
        (Or.inl ⟨rfl,rfl⟩) wrap
    exact (piece_flat_bound hT P hy C.2.1 HM hR HS).1
  · have EQ : pair i.val j.val=pair j.val i.val := by unfold pair; rw [min_comm,max_comm]
    rw [EQ]
    have C := ordered_pair_indices h
    have HM : Real.exp (y (fstIdx (pair j.val i.val)))≤
          Real.exp (y (sndIdx (pair j.val i.val))) := by
      simpa only [C.2.2.1,C.2.2.2] using S.ordered h.le
    have HS : 4≤ D (Real.exp (y (fstIdx (pair j.val i.val))))
          (Real.exp (y (sndIdx (pair j.val i.val)))) (Real.cos (shift wrap (θ i) (θ j))) ∧
        4≤ D (Real.exp (y (fstIdx (pair j.val i.val))))
          (Real.exp (y (sndIdx (pair j.val i.val)))) (-Real.cos (shift wrap (θ i) (θ j))) := by
      simpa only [C.2.2.1,C.2.2.2] using signed_shift S hne (k:=j) (l:=i)
        (Or.inr ⟨rfl,rfl⟩) wrap
    exact (piece_flat_bound hT P hy C.2.1 HM hR HS).1

end
end A023393PhysicalFlatArc

namespace A023393LowChartPhysicalOrder
open A023393HighestChartCosts A023393CertifiedHighAngles
noncomputable section

structure Placement (g : Nat→Nat) (t u : Nat→ℝ) : Prop where
  bounds : ∀ a < 2,g a < 5
  separate : ∀ a c,a < 2 → c < 2 → a ≠ c → g a ≠ g c
  previous : ∀ a i,a < 2 → i < 5 → i ≤ g a → t i ≤ u a
  following : ∀ a i,a < 2 → i < 5 → g a < i → u a ≤ t i

theorem order_of_low_gaps {g : Nat→Nat} {t u : Nat→ℝ} (D : Placement g t u)
    {a c : Nat} (ha : a < 2) (hc : c < 2) (h : g a < g c) : u a ≤ u c :=
  (D.following a (g c) ha (D.bounds c hc) h).trans
    (D.previous c (g c) hc (D.bounds c hc) le_rfl)

/-- This is the real chronology behind the three direction flags in
an admissible low-ray detour. In particular different low gaps
guarantee the correct direction for the low-to-low chord. -/
theorem chart_low {b g : Nat→Nat} {w t u : Nat→ℝ} (D : Placement g t u)
    (HL : ∀ i a,i < 5 → a < 2 → ∀ f : Bool,
      (if f then u a ≤ t i else t i ≤ u a) →
      w (pair (b i) a) ≤ u a-t i+tick (turn f))
    (LH : ∀ j c,j < 5 → c < 2 → ∀ f : Bool,
      (if f then t j ≤ u c else u c ≤ t j) →
      w (pair c (b j)) ≤ t j-u c+tick (turn f))
    (LL : ∀ a c,a < 2 → c < 2 → a ≠ c → ∀ f : Bool,
      (if f then u c ≤ u a else u a ≤ u c) →
      w (pair a c) ≤ u c-u a+tick (turn f)) : Low b g w t u := by
  refine ⟨?_,?_,?_⟩
  · intro i a hi ha
    apply HL i a hi ha (decide (g a < i))
    by_cases H : g a < i
    · simpa [H] using D.following a i ha hi H
    · simpa [H] using D.previous a i ha hi (Nat.le_of_not_gt H)
  · intro j c hj hc
    apply LH j c hj hc (decide (j ≤ g c))
    by_cases H : j ≤ g c
    · simpa [H] using D.previous c j hc hj H
    · simpa [H] using D.following c j hc hj (Nat.lt_of_not_ge H)
  · intro a c ha hc hn
    apply LL a c ha hc hn (decide (g c < g a))
    by_cases H : g c < g a
    · simpa [H] using order_of_low_gaps D hc ha H
    · have W : g a < g c := lt_of_le_of_ne (Nat.le_of_not_gt H) (D.separate a c ha hc hn)
      simpa [H] using order_of_low_gaps D ha hc W

end
end A023393LowChartPhysicalOrder

namespace A023393UniformCoreFromOuter
open A023393HighestChartCosts A023393CertifiedHighAngles
noncomputable section

/-- The six ordinary slots lie between seven sorted saturated axes.
The high marked ray is represented by t 0 outside the ordinary slots. -/
structure Frame (a t : Nat→ℝ) (s : Nat→Nat) : Prop where
  span : ∀ i j,j ≤ 6 → i ≤ j → tick (step (j-i)) ≤ a j-a i
  slot : ∀ i,0 < i → i < 5 → s i < 6
  prior : ∀ i,0 < i → i < 5 → a (s i) ≤ t i
  after : ∀ i,0 < i → i < 5 → t i ≤ a (s i+1)
  first : t 0 ≤ a 0
  last : t 0 ≤ a 6

/-- A single physical bound for a spoke, valid at every saturated cut,
suffices to construct the full graph Core for the chosen weight model. -/
structure Spokes (b : Nat→Nat) (w a t : Nat→ℝ) : Prop where
  after : ∀ i c,i < 5 → c ≤ 6 → a c ≤ t i →
    w (pair (b i) 7) ≤ t i-a c
  before : ∀ i c,i < 5 → c ≤ 6 → t i ≤ a c →
    w (pair (b i) 7) ≤ a c-t i
  markWrap : w (pair (b 0) 7) ≤ t 0-a 6+Real.pi

theorem core_of_frame {a t : Nat→ℝ} {b s : Nat→Nat} {w : Nat→ℝ}
    (F : Frame a t s) (P : Spokes b w a t) (mark : b 0=6)
    (D : ∀ i j,i < 5 → j < 5 → i ≠ j →
      w (pair (b i) (b j)) ≤ t j-t i+tick (turn (decide (j < i)))) :
    Core b s w t := by
  refine ⟨D,?_,?_,?_⟩
  · intro j hj0 hj
    have H₁ := P.before 0 0 (by decide) (by decide) F.first
    have H₂ := P.after j (s j) hj ((F.slot j hj0 hj).le)
      (F.prior j hj0 hj)
    have G := F.span 0 (s j) (F.slot j hj0 hj).le (Nat.zero_le _)
    rw [mark] at H₁
    simp only [Nat.sub_zero] at G
    linarith only [H₁,H₂,G]
  · intro i hi0 hi
    have s6 : s i+1 ≤ 6 := F.slot i hi0 hi
    have H₁ := P.before i (s i+1) hi s6 (F.after i hi0 hi)
    have H₂ := P.markWrap
    have G := F.span (s i+1) 6 (by decide) s6
    have E : 6-(s i+1)=5-s i := by omega
    rw [mark] at H₂
    rw [E] at G
    linarith only [H₁,H₂,G]
  · intro i j hi0 hi hj0 hj hij
    have i6 : s i+1 ≤ 6 := F.slot i hi0 hi
    have j6 : s j ≤ 6 := (F.slot j hj0 hj).le
    have H₁ := P.before i (s i+1) hi i6 (F.after i hi0 hi)
    have H₂ := P.after j (s j) hj j6 (F.prior j hj0 hj)
    have G := F.span (s i+1) (s j) j6 hij
    have E : s j-(s i+1)=s j-s i-1 := by omega
    rw [E] at G
    linarith only [H₁,H₂,G]

end
end A023393UniformCoreFromOuter

namespace A023393UniformRealWeightBridge
open A023393HighestChartCosts A023393CertifiedHighAngles
open A023393HighestIntegerEvaluator A023393HighestPersistentCuts A023393HighestCornerBridge
open A023393HighPhysicalWeights A023393PhysicalFlatArc A023393M5 A023393AngleTick6
open A023393UniformCoreFromOuter
noncomputable section
open Set

structure AllOuterSigned (y θ : Fin 8→ℝ) (a : Fin 7→ℝ) : Prop where
  base : SignedRays y θ
  cutIn : ∀ k,a k∈Icc 0 Real.pi
  toCut : ∀ (i : Fin 8),i ≠ 7 → ∀ k : Fin 7,
    4 ≤ D (Real.exp (y i)) (Real.exp (y 7)) (Real.cos (a k-θ i)) ∧
    4 ≤ D (Real.exp (y i)) (Real.exp (y 7)) (-Real.cos (a k-θ i))

def refiber (θ : Fin 8→ℝ) (x : ℝ) (i : Fin 8) : ℝ :=
  if i=7 then x else θ i

/-- All saturated outer rays have the reserved weight's same radius.
The weight proof transfers to the angle of whichever cut is needed. -/
theorem refiber_signed {y θ : Fin 8→ℝ} {a : Fin 7→ℝ}
    (A : AllOuterSigned y θ a) (k : Fin 7) : SignedRays y (refiber θ (a k)) := by
  refine ⟨A.base.ordered,?_,?_⟩
  · intro i
    by_cases E : i=7
    · simpa only [refiber,if_pos E] using A.cutIn k
    · simpa only [refiber,if_neg E] using A.base.range i
  · intro i j h
    by_cases I : i=7
    · subst i
      have J : j ≠ 7 := h.symm
      have T₀ : refiber θ (a k) 7 = a k := if_pos rfl
      have T₁ : refiber θ (a k) j = θ j := if_neg J
      have W : θ j-a k=-(a k-θ j) := by ring
      rw [T₀,T₁,W,Real.cos_neg]
      have B := A.toCut j J k
      constructor
      · rw [cos_symmetric_pair]
        exact B.1
      · rw [cos_symmetric_pair]
        exact B.2
    · by_cases J : j=7
      · subst j
        have T₀ : refiber θ (a k) i = θ i := if_neg I
        have T₁ : refiber θ (a k) 7 = a k := if_pos rfl
        rw [T₀,T₁]
        exact A.toCut i I k
      · simpa only [refiber,if_neg I,if_neg J] using A.base.signed i j h

def cut (a : Fin 7→ℝ) (i : Nat) : ℝ := a ⟨i%7,Nat.mod_lt _ (by decide)⟩

theorem cut_value (a : Fin 7→ℝ) {i : Nat} (h : i ≤ 6) :
    cut a i=a ⟨i,Nat.lt_succ_of_le h⟩ := by
  unfold cut
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

def phase (θ : Fin 8→ℝ) (b : Nat→Fin 8) (i : Nat) : ℝ := θ (b i)
def labels (b : Nat→Fin 8) (i : Nat) : Nat := (b i).val

def Window (y : Fin 8→ℝ) (w : Nat→ℝ) : Prop :=
  ∀ φ : Fin 8→ℝ,SignedRays y φ → ∀ (i j : Fin 8),i ≠ j →
    ∀ f : Bool,(if f then φ j≤ φ i else φ i≤ φ j) →
      w (pair i.val j.val) ≤ shift f (φ i) (φ j)

theorem window_corner {T : TickTable} {B : RadialBox} {y : Fin 8→ℝ}
    (hT : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i≤ B.hi i)
    (hy : InBox (loLog B) (hiLog B) y) : Window y (fun p => (piece T B p).value y) :=
  fun _ F _ _ h f O => chord_bound hT P hy F h f O

theorem window_flat {T : TickTable} {B : RadialBox} {y : Fin 8→ℝ}
    (hT : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i≤ B.hi i)
    (hy : InBox (loLog B) (hiLog B) y) : Window y (fun p => tick (flatTick T B p:Int)) :=
  fun _ F _ _ h f O => flat_arc hT P hy F h f O

theorem chord_from_window {y θ : Fin 8→ℝ} {b : Nat→Fin 8} {w : Nat→ℝ}
    (H : SignedRays y θ) (W : Window y w)
    (B : ∀ i j,i < 5 → j < 5 → i ≠ j → b i≠ b j)
    (order : ∀ i j,i < 5 → j < 5 → i ≤ j → phase θ b i ≤ phase θ b j) :
    ∀ i j,i < 5 → j < 5 → i ≠ j →
      w (pair (labels b i) (labels b j)) ≤
       phase θ b j-phase θ b i+tick (turn (decide (j < i))) := by
  intro i j hi hj h
  by_cases q : j < i
  · have P := order j i hj hi q.le
    have L := W θ H (b i) (b j) (B i j hi hj h) true P
    simpa only [labels,phase,shift,decide_eq_true q] using L
  · have P := order i j hi hj (Nat.le_of_not_gt q)
    have L := W θ H (b i) (b j) (B i j hi hj h) false P
    simpa only [labels,phase,shift,decide_eq_false q] using L

theorem spokes_from_window {y θ : Fin 8→ℝ} {a : Fin 7→ℝ} {b : Nat→Fin 8} {w : Nat→ℝ}
    (A : AllOuterSigned y θ a) (W : Window y w) (B : ∀ i < 5,b i ≠ 7)
    (last : phase θ b 0≤ cut a 6) : Spokes (labels b) w (cut a) (phase θ b) := by
  have beforeCut (i c : Nat) (hi : i < 5) (hc : c ≤ 6) (f : Bool)
      (ho : if f then cut a c ≤ phase θ b i else phase θ b i ≤ cut a c) :
      w (pair (labels b i) 7) ≤ shift f (phase θ b i) (cut a c) := by
    let k : Fin 7 := ⟨c,Nat.lt_succ_of_le hc⟩
    let φ := refiber θ (a k)
    have H : SignedRays y φ := refiber_signed A k
    have U : φ (b i)=phase θ b i := if_neg (B i hi)
    have V : φ 7=cut a c := by
      change refiber θ (a k) 7=cut a c
      rw [refiber,if_pos rfl,cut_value a hc]
    have q : if f then φ 7 ≤ φ (b i) else φ (b i) ≤ φ 7 := by simpa only [U,V] using ho
    have P := W φ H (b i) 7 (B i hi) f q
    change w (pair (labels b i) 7) ≤ shift f (φ (b i)) (φ 7) at P
    rw [U,V] at P
    exact P
  have afterCut (i c : Nat) (hi : i < 5) (hc : c ≤ 6) (f : Bool)
      (ho : if f then phase θ b i ≤ cut a c else cut a c ≤ phase θ b i) :
      w (pair (labels b i) 7) ≤ shift f (cut a c) (phase θ b i) := by
    let k : Fin 7 := ⟨c,Nat.lt_succ_of_le hc⟩
    let φ := refiber θ (a k)
    have H : SignedRays y φ := refiber_signed A k
    have U : φ (b i)=phase θ b i := if_neg (B i hi)
    have V : φ 7=cut a c := by
      change refiber θ (a k) 7=cut a c
      rw [refiber,if_pos rfl,cut_value a hc]
    have q : if f then φ (b i) ≤ φ 7 else φ 7 ≤ φ (b i) := by simpa only [U,V] using ho
    have P := W φ H 7 (b i) (B i hi).symm f q
    have E : pair (7:Fin 8).val (b i).val=pair (labels b i) 7 := by
      unfold pair labels
      change 8*min 7 (b i).val+max 7 (b i).val=8*min (b i).val 7+max (b i).val 7
      rw [min_comm 7,max_comm 7]
    simpa only [E,U,V] using P
  have noWrap (u v : ℝ) : shift false u v = v-u := by
    change v-u+tick 0=v-u
    rw [tick_zero,add_zero]
  have doWrap (u v : ℝ) : shift true u v = v-u+Real.pi := by
    change v-u+tick 1000000=v-u+Real.pi
    rw [tick_pi]
  refine ⟨?_,?_,?_⟩
  · intro i c hi hc h
    simpa only [noWrap] using afterCut i c hi hc false h
  · intro i c hi hc h
    simpa only [noWrap] using beforeCut i c hi hc false h
  · simpa only [doWrap] using afterCut 0 6 (by decide) (by decide) true last

theorem real_core_uniform {y θ : Fin 8→ℝ} {a : Fin 7→ℝ} {b : Nat→Fin 8}
    {s : Nat→Nat} {w : Nat→ℝ}
    (A : AllOuterSigned y θ a) (W : Window y w)
    (F : Frame (cut a) (phase θ b) s) (m : labels b 0=6)
    (B : ∀ i < 5,b i ≠ 7)
    (N : ∀ i j,i < 5 → j < 5 → i ≠ j → b i≠ b j)
    (O : ∀ i j,i < 5 → j < 5 → i ≤ j → phase θ b i ≤ phase θ b j) :
    Core (labels b) s w (phase θ b) :=
  core_of_frame F (spokes_from_window A W B F.last) m (chord_from_window A.base W N O)

end
end A023393UniformRealWeightBridge

namespace A023393UniformRealWeightBridge
open A023393HighestChartCosts A023393CertifiedHighAngles
open A023393HighPhysicalWeights A023393LowChartPhysicalOrder
noncomputable section

def lowIndex (i : Nat) : Fin 8 := if i=0 then 0 else 1

theorem low_value {i : Nat} (h : i < 2) : (lowIndex i).val=i := by
  have H : i=0 ∨ i=1 := by omega
  rcases H with rfl|rfl <;> rfl

def lowPhase (θ : Fin 8→ℝ) (i : Nat) : ℝ := θ (lowIndex i)

theorem low_injective {i j : Nat} (hi : i < 2) (hj : j < 2) (h : i ≠ j) :
    lowIndex i ≠ lowIndex j := by
  intro q
  exact h (by simpa only [low_value hi,low_value hj] using congrArg Fin.val q)

theorem real_low_uniform {y θ : Fin 8→ℝ} {b : Nat→Fin 8} {g : Nat→Nat} {w : Nat→ℝ}
    (A : SignedRays y θ) (W : Window y w)
    (P : Placement g (phase θ b) (lowPhase θ))
    (distinct : ∀ i a,i < 5 → a < 2 → b i ≠ lowIndex a) :
    Low (labels b) g w (phase θ b) (lowPhase θ) := by
  apply chart_low P
  · intro i a hi ha f H
    have U := W θ A (b i) (lowIndex a) (distinct i a hi ha) f H
    simpa only [phase,lowPhase,labels,shift,low_value ha] using U
  · intro j c hj hc f H
    have U := W θ A (lowIndex c) (b j) (distinct j c hj hc).symm f H
    simpa only [phase,lowPhase,labels,shift,low_value hc] using U
  · intro a c ha hc N f H
    have U := W θ A (lowIndex a) (lowIndex c) (low_injective ha hc N) f H
    simpa only [lowPhase,shift,low_value ha,low_value hc] using U

end
end A023393UniformRealWeightBridge

namespace A023393PriorCos6
noncomputable section

theorem function_from_nonnegative_derivative {f fp : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (fp x) x) (h0 : f 0 = 0)
    (hp : ∀ x, 0 ≤ x → 0 ≤ fp x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hall : Differentiable ℝ f := fun y => (hf y).differentiableAt
  have hg : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hall.continuous.continuousOn hall.differentiableOn (by
      intro y hy
      rw [(hf y).deriv]
      exact hp y (interior_subset hy))
  have hi0 : (0:ℝ) ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr le_rfl
  have hix : x ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr hx
  have hs := hg hi0 hix hx
  rw [h0] at hs
  exact hs

theorem sin_cubic_lower {x : ℝ} (hx : 0 ≤ x) : x-x^3/6 ≤ Real.sin x := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => Real.sin y-(y-y^3/6)) (fp:=fun y => Real.cos y-(1-y^2/2)) ?_
    (by simp) ?_ hx
  · intro y
    convert (Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)) using 1
    all_goals first | rfl | ring
  · exact fun y _ => sub_nonneg.mpr (Real.one_sub_sq_div_two_le_cos (x:=y))

theorem cos_quartic_upper {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1-x^2/2+x^4/24 := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => (1-y^2/2+y^4/24)-Real.cos y) (fp:=fun y => Real.sin y-(y-y^3/6)) ?_
    (by simp) ?_ hx
  · intro y
    convert (((hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y) using 1
    all_goals first | rfl | ring
  · exact fun y hy => sub_nonneg.mpr (sin_cubic_lower hy)

theorem sin_quintic_upper {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x-x^3/6+x^5/120 := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => (y-y^3/6+y^5/120)-Real.sin y)
    (fp := fun y => (1-y^2/2+y^4/24)-Real.cos y) ?_ (by simp) ?_ hx
  · intro y
    convert (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
      ((hasDerivAt_pow 5 y).div_const 120)).sub (Real.hasDerivAt_sin y) using 1
    all_goals first | rfl | ring
  · exact fun y hy => sub_nonneg.mpr (cos_quartic_upper hy)

def P6 (x : ℝ) : ℝ := 1-x^2/2+x^4/24-x^6/720

theorem cos_sextic_lower {x : ℝ} (hx : 0 ≤ x) : P6 x ≤ Real.cos x := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => Real.cos y-P6 y)
    (fp := fun y => (y-y^3/6+y^5/120)-Real.sin y) ?_ (by simp [P6]) ?_ hx
  · intro y
    convert (Real.hasDerivAt_cos y).sub ((((hasDerivAt_const y (1:ℝ)).sub
      ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 6 y).div_const 720)) using 1
    all_goals first | rfl | ring
  · exact fun y hy => sub_nonneg.mpr (sin_quintic_upper hy)

theorem P6_derivative (x : ℝ) : HasDerivAt P6 (-x+x^3/6-x^5/120) x := by
  unfold P6
  convert (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
    ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720) using 1
  all_goals first | rfl | ring

theorem P6_antitone : AntitoneOn P6 (Set.Ici 0) := by
  have h : Differentiable ℝ P6 := fun x => (P6_derivative x).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) h.continuous.continuousOn h.differentiableOn ?_
  intro x hx
  rw [(P6_derivative x).deriv]
  have h₀ : x ∈ Set.Ici (0:ℝ) := interior_subset hx
  have hx₀ : 0 ≤ x := h₀
  have hq : 0 ≤ x * ((x^2-10)^2+20) :=
    mul_nonneg hx₀ (by nlinarith only [sq_nonneg (x^2-10)])
  nlinarith only [hq]

end
end A023393PriorCos6

namespace A023393PriorAngleTick6
noncomputable section

def D (a b z : ℝ) : ℝ := a^2+b^2-2*a*b*z
def gamma (k : ℕ) : ℝ := A023393PriorCos6.P6 ((k:ℝ)*(3141592654/1000000000000000))

/-- If a ≤ b, then increasing only b does not reduce the squared chord at fixed cosine. -/
theorem increase_larger {a b H z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hH : b ≤ H) (hz : z ≤ 1) :
    D a b z ≤ D a H z := by
  have h₁ := mul_nonneg ha (sub_nonneg.mpr hz)
  have ht : 0 ≤ H+b-2*a*z := by nlinarith only [hab,hH,h₁]
  have h₂ := mul_nonneg (sub_nonneg.mpr hH) ht
  unfold D
  nlinarith only [h₂]

/-- The squared chord is convex in the smaller radius at fixed larger radius and cosine. -/
theorem radial_endpoints {A B a H z : ℝ} (ha : A ≤ a ∧ a ≤ B)
    (h₀ : D A H z ≤ 4) (h₁ : D B H z ≤ 4) : D a H z ≤ 4 := by
  rcases eq_or_lt_of_le (ha.1.trans ha.2) with h | h
  · have he : a = A := le_antisymm (ha.2.trans_eq h.symm) ha.1
    simpa only [he] using h₀
  · let t := (a-A)/(B-A)
    have hp : 0 < B-A := sub_pos.mpr h
    have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha.1) hp.le
    have ht₁ : t ≤ 1 := (div_le_one₀ hp).mpr (by linarith only [ha.2])
    have he : t*(B-A) = a-A := div_mul_cancel₀ _ hp.ne'
    have hq := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ha.1)
    have hE : (1-t)*D A H z + t*D B H z = D a H z + (B-a)*(a-A) := by
      calc
        _ = D A H z + (t*(B-A))*(B+A-2*H*z) := by unfold D; ring
        _ = _ := by rw [he]; unfold D; ring
    have ht := mul_nonneg ht₀ (sub_nonneg.mpr h₁)
    have hs := mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr h₀)
    nlinarith only [hE,hq,ht,hs]

theorem tick_cosine (k : ℕ) : gamma k ≤ Real.cos ((k:ℝ)*Real.pi/1000000) := by
  let x : ℝ := (k:ℝ)*(3141592654/1000000000000000)
  let d : ℝ := (k:ℝ)*Real.pi/1000000
  have hp : Real.pi < (3141592654/1000000000 : ℝ) := by
    have ha := Real.pi_lt_d20
    linarith only [ha]
  have hd : d ≤ x := by
    have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg _
    have hm := mul_nonneg hk (show 0 ≤ (3141592654/1000000000 : ℝ)-Real.pi by linarith only [hp])
    dsimp only [d,x]
    nlinarith only [hm]
  have hd0 : 0 ≤ d := by
    dsimp only [d]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  have hxd : x ∈ Set.Ici (0:ℝ) := hd0.trans hd
  have hdd : d ∈ Set.Ici (0:ℝ) := hd0
  calc
    gamma k ≤ A023393PriorCos6.P6 d := A023393PriorCos6.P6_antitone hdd hxd hd
    _ ≤ _ := A023393PriorCos6.cos_sextic_lower hd0

theorem gamma_le_one (k : ℕ) : gamma k ≤ 1 := by

  have hA : (0:ℝ) ≤ (3141592654/1000000000000000 : ℝ) := by norm_num
  have hx : (k:ℝ)*(3141592654/1000000000000000 : ℝ) ∈ Set.Ici (0:ℝ) :=
    Set.mem_Ici.mpr (mul_nonneg (Nat.cast_nonneg _) hA)
  have hz : (0:ℝ) ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr le_rfl
  have h := A023393PriorCos6.P6_antitone hz hx hx
  have h0 : A023393PriorCos6.P6 0 = 1 := by norm_num [A023393PriorCos6.P6]
  exact h.trans_eq h0

/-- A two-endpoint numerical certificate transfers to both circular gaps. -/
theorem ordered_box_gaps {A B H a b δ : ℝ} {k : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbH : b ≤ H) (haBox : A ≤ a ∧ a ≤ B)
    (hδ : 0 ≤ δ ∧ δ ≤ Real.pi) (hk : k ≤ 1000000)
    (h0 : D A H (gamma k) ≤ 4) (h1 : D B H (gamma k) ≤ 4)
    (hs : 4 ≤ D a b (Real.cos δ) ∧ 4 ≤ D a b (-Real.cos δ)) :
    (k:ℝ)*Real.pi/1000000 ≤ δ ∧ δ ≤ Real.pi-(k:ℝ)*Real.pi/1000000 := by
  let x := (k:ℝ)*Real.pi/1000000
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  have hxπ : x ≤ Real.pi := by
    have hk' : (k:ℝ) ≤ 1000000 := by exact_mod_cast hk
    have hm := mul_nonneg (sub_nonneg.mpr hk') Real.pi_pos.le
    dsimp only [x]
    nlinarith only [hm]
  have hg := gamma_le_one k
  have dh : D a b (gamma k) ≤ 4 := (increase_larger ha.le hab hbH hg).trans
    (radial_endpoints haBox h0 h1)
  have stop (z : ℝ) (hd : 4 ≤ D a b z) : z ≤ gamma k := by
    by_contra! hz
    have hb := ha.trans_le hab
    have he := mul_pos (mul_pos ha hb) (sub_pos.mpr hz)
    unfold D at hd dh
    nlinarith only [hd,dh,he]
  have f : gamma k ≤ Real.cos x := tick_cosine k
  change x ≤ δ ∧ δ ≤ Real.pi-x
  constructor
  · by_contra! h
    have hl := Real.cos_lt_cos_of_nonneg_of_le_pi hδ.1 hxπ h
    exact (not_lt_of_ge ((stop _ hs.1).trans f)) hl
  · by_contra! h
    have hl : Real.pi-δ < x := by linarith only [h]
    have hnon : 0 ≤ Real.pi-δ := sub_nonneg.mpr hδ.2
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi hnon hxπ hl
    rw [Real.cos_pi_sub] at hh
    exact (not_lt_of_ge ((stop _ hs.2).trans f)) hh

end
end A023393PriorAngleTick6

namespace A023393PriorAssignment
noncomputable section
theorem sorted_enumeration {ι : Type} [Fintype ι] (θ : ι → ℝ) (m : ℕ)
    (hm : Fintype.card ι = m) :
    ∃ e : Fin m ≃ ι, Monotone (fun i => θ (e i)) := by
  classical
  let l := (Finset.univ : Finset ι).toList
  let le (i j : ι) := decide (θ i ≤ θ j)
  let s := l.mergeSort le
  have hs : s.Perm l := List.mergeSort_perm _ _
  have hn : s.length = m := hs.length_eq.trans
    ((Finset.length_toList _).trans (Finset.card_univ.trans hm))
  have hnd : s.Nodup := hs.nodup_iff.mpr (Finset.nodup_toList _)
  let f (i : Fin m) := s.get (Fin.cast hn.symm i)
  have hf : Function.Injective f := (List.nodup_iff_injective_get.mp hnd).comp (Fin.cast_injective hn.symm)
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf,by simpa only [Fintype.card_fin] using hm.symm⟩
  refine ⟨Equiv.ofBijective f hb,?_⟩
  have htrans (a b c : ι) : le a b → le b c → le a c := by
    simp only [le,decide_eq_true_eq]
    exact le_trans
  have htotal (a b : ι) : le a b || le b a := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  have hsorted : s.Pairwise (fun i j => le i j) := List.pairwise_mergeSort htrans htotal l
  intro i j hji
  rcases Fin.eq_or_lt_of_le hji with h | h
  · exact h ▸ le_rfl
  · have hc : Fin.cast hn.symm i < Fin.cast hn.symm j := h
    have hj := hsorted.rel_get_of_lt hc
    exact of_decide_eq_true hj

end
end A023393PriorAssignment

namespace A023393PriorM5
noncomputable section
open A023393PriorAngleTick6
def rad (k : ℕ) : ℝ := (k:ℝ)/1000

structure TickRow where
  a : ℕ
  b : ℕ
  k : ℕ

def TickRow.OK (e : TickRow) : Prop :=
  let d : ℕ := 1000000000000000
  let y : ℕ := e.k * 3141592654
  e.a ≤ e.b ∧ e.k ≤ 1000000 ∧
    360*d^6*(e.b-e.a)^2 + 360*d^4*y^2*(e.a*e.b) + y^6*(e.a*e.b) ≤
      360*d^6*4000000 + 30*d^2*y^4*(e.a*e.b)

instance (e : TickRow) : Decidable e.OK := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem row_to_chord {a b k : ℕ} (h : (TickRow.mk a b k).OK) :
    D (rad a) (rad b) (gamma k) ≤ 4 := by
  rcases h with ⟨hab,_,hh⟩
  let y : ℝ := (k:ℝ)*3141592654
  let d : ℝ := 1000000000000000
  have hr : 360*d^6*((b:ℝ)-(a:ℝ))^2 + 360*d^4*y^2*((a:ℝ)*(b:ℝ)) + y^6*((a:ℝ)*(b:ℝ)) ≤
      360*d^6*4000000 + 30*d^2*y^4*((a:ℝ)*(b:ℝ)) := by
    dsimp only [d,y]
    exact_mod_cast hh
  have he : (360*d^6*1000000)*(D (rad a) (rad b) (gamma k)-4) =
      360*d^6*((b:ℝ)-(a:ℝ))^2 + 360*d^4*y^2*((a:ℝ)*(b:ℝ)) + y^6*((a:ℝ)*(b:ℝ)) -
        (360*d^6*4000000 + 30*d^2*y^4*((a:ℝ)*(b:ℝ))) := by
    unfold D rad gamma A023393PriorCos6.P6
    dsimp only [d,y]
    ring
  have hs : (360*d^6*1000000)*(D (rad a) (rad b) (gamma k)-4) ≤ 0 := by
    rw [he]
    linarith only [hr]
  have hpd : 0 < 360*d^6*1000000 := by norm_num [d]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hs hpd)

end
end A023393PriorM5

namespace A023393PriorCycles
variable {ι : Type}
def Admits (W : ι → ι → ℤ) (t : ι → ℝ) : Prop :=
  ∀ i j, (W i j : ℝ) ≤ t j - t i

def walkCost (W : ι → ι → ℤ) : ι → List ι → ℤ
  | _, [] => 0
  | a, b :: ws => W a b + walkCost W b ws

def endpoint : ι → List ι → ι
  | a, [] => a
  | _, b :: ws => endpoint b ws

theorem walk_sound {W : ι → ι → ℤ} {t : ι → ℝ} (a : ι) (ws : List ι)
    (h : Admits W t) : (walkCost W a ws : ℝ) ≤ t (endpoint a ws)-t a := by
  induction ws generalizing a with
  | nil => simp [walkCost,endpoint]
  | cons b ws ih =>
    have hd := h a b
    have he := ih b
    simp only [walkCost,endpoint,Int.cast_add]
    linarith only [hd,he]

theorem reject_if_walk_pos (W : ι → ι → ℤ) (a : ι) (ws : List ι)
    (hc : endpoint a ws = a) (hp : 0 < walkCost W a ws) :
    ¬ ∃ t, Admits W t := by
  rintro ⟨t,h⟩
  have h0 := walk_sound a ws h
  rw [hc,sub_self] at h0
  have hg : (0:ℝ) < (walkCost W a ws : ℝ) := by exact_mod_cast hp
  exact not_le_of_gt hg h0

end A023393PriorCycles

namespace A023393PriorOrders
open A023393PriorCycles
variable {ι : Type}
def orderedW (W : ι → ι → ℤ) (C : ℤ) (l : List ι) (i j : Fin l.length) : ℤ :=
  if i.val = j.val then 0 else W (l.get i) (l.get j) - if j.val < i.val then C else 0

def Good (W : ι → ι → ℤ) (C : ℤ) (l : List ι) : Prop :=
  ∃ t, Admits (orderedW W C l) t

theorem exists_insert_sublist [BEq ι] [LawfulBEq ι] {p l : List ι}
    (hp : p.Sublist l) (x : ι) (hc : p.count x < l.count x) :
    ∃ i, i ≤ p.length ∧ (p.insertIdx i x).Sublist l := by
  induction hp with
  | slnil => simp at hc
  | @cons l₁ l₂ a hs ih =>
    by_cases h : a=x
    · subst a
      exact ⟨0,Nat.zero_le _,by simpa only [List.insertIdx_zero] using hs.cons_cons x⟩
    · rw [List.count_cons_of_ne h] at hc
      obtain ⟨i,hI,hi⟩ := ih hc
      exact ⟨i,hI,hi.cons a⟩
  | @cons_cons l₁ l₂ a hs ih =>
    by_cases h : a=x
    · subst a
      simp only [List.count_cons_self,Nat.add_lt_add_iff_right] at hc
      obtain ⟨i,hI,hi⟩ := ih hc
      exact ⟨i+1,Nat.succ_le_succ hI,by
        simpa only [List.insertIdx_succ_cons] using hi.cons_cons x⟩
    · simp only [List.count_cons_of_ne h] at hc
      obtain ⟨i,hI,hi⟩ := ih hc
      exact ⟨i+1,Nat.succ_le_succ hI,by
        simpa only [List.insertIdx_succ_cons] using hi.cons_cons a⟩

theorem sublist_embedding {p l : List ι} (h : p.Sublist l) :
    ∃ e : Fin p.length → Fin l.length, StrictMono e ∧ ∀ i, l.get (e i) = p.get i := by
  induction h with
  | slnil =>
    exact ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | @cons l₁ l₂ a h ih =>
    obtain ⟨e,hs,hg⟩ := ih
    refine ⟨fun i => (e i).succ,?_ ,?_⟩
    · intro i j h
      exact Fin.succ_lt_succ_iff.mpr (hs h)
    · intro i
      exact hg i
  | @cons_cons l₁ l₂ a h ih =>
    obtain ⟨e,hs,hg⟩ := ih
    refine ⟨Fin.cases 0 (fun i => (e i).succ),?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro h; exact (not_lt_of_ge le_rfl h).elim
        · intro _; exact Fin.succ_pos _
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro h; exact (not_lt_of_ge (Fin.zero_le _) h).elim
        · intro h; exact Fin.succ_lt_succ_iff.mpr (hs (Fin.succ_lt_succ_iff.mp h))
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp
      · exact hg k

theorem good_sublist (W : ι → ι → ℤ) (C : ℤ) {p l : List ι} (h : p.Sublist l) :
    Good W C l → Good W C p := by
  rintro ⟨t,ht⟩
  obtain ⟨e,hs,hg⟩ := sublist_embedding h
  refine ⟨t ∘ e,?_⟩
  intro i j
  have hEq : (e i).val = (e j).val ↔ i.val = j.val := by
    constructor
    · intro h
      exact congrArg Fin.val (hs.injective (Fin.ext h))
    · intro h
      exact congrArg (fun v => (e v).val) (Fin.ext h)
  have hLt : (e j).val < (e i).val ↔ j.val < i.val := hs.lt_iff_lt
  have hh : orderedW W C l (e i) (e j) = orderedW W C p i j := by
    simp only [orderedW,hEq,hLt,hg]
  rw [← hh]
  exact ht (e i) (e j)

theorem ordered_index_gaps_admit {W : ι → ι → ℤ} {C : ℤ}
    (l : List ι) (θ : Fin l.length → ℝ)
    (hW : ∀ i j : Fin l.length, i < j →
      (W (l.get i) (l.get j) : ℝ) ≤ θ j-θ i ∧
      (W (l.get j) (l.get i) : ℝ) ≤ (C:ℝ)-(θ j-θ i)) : Good W C l := by
  refine ⟨θ,?_⟩
  intro i j
  unfold orderedW
  by_cases h : i.val=j.val
  · have h' : i=j := Fin.ext h
    subst j
    simp
  · rw [if_neg h]
    rcases lt_or_gt_of_ne h with h' | h'
    · have hW' := (hW i j h').1
      simpa only [if_neg (not_lt_of_gt h'),sub_zero] using hW'
    · rw [if_pos h',Int.cast_sub]
      have hW' := (hW j i h').2
      linarith only [hW']

end A023393PriorOrders

namespace A023393PriorFast
open A023393PriorCycles A023393PriorOrders
theorem good_rotate {ι : Type} (W : ι → ι → ℤ) (C : ℤ) (p s : List ι) :
    Good W C (p++s) → Good W C (s++p) := by
  rintro ⟨t,ht⟩
  let e (i : Fin (s++p).length) : Fin (p++s).length :=
    if hi : i.val < s.length then ⟨p.length+i.val, by simp only [List.length_append]; omega⟩
    else ⟨i.val-s.length, by have hi' := i.isLt; simp only [List.length_append] at *; omega⟩
  let w (i : Fin (s++p).length) : ℤ := if i.val < s.length then 0 else C
  have get_eq (i : Fin (s++p).length) : (p++s).get (e i) = (s++p).get i := by
    by_cases hi : i.val < s.length
    · simp only [e,dif_pos hi,List.get_eq_getElem]
      rw [List.getElem_append_right (by omega),List.getElem_append_left hi]
      simp
    · simp only [e,dif_neg hi,List.get_eq_getElem]
      have hy := i.isLt
      simp only [List.length_append] at hy
      rw [List.getElem_append_left (by omega),List.getElem_append_right (by omega)]
  have val_left (i : Fin (s++p).length) (hi : i.val < s.length) :
      (e i).val = p.length+i.val := by simp [e,hi]
  have val_right (i : Fin (s++p).length) (hi : ¬ i.val < s.length) :
      (e i).val = i.val-s.length := by simp [e,hi]
  have balance (i j : Fin (s++p).length) :
      orderedW W C (s++p) i j = orderedW W C (p++s) (e i) (e j) + w j - w i := by
    unfold orderedW
    rw [get_eq,get_eq]
    by_cases hi : i.val < s.length <;> by_cases hj : j.val < s.length
    · rw [val_left i hi,val_left j hj]
      have he : p.length+i.val = p.length+j.val ↔ i.val=j.val := by omega
      have hl : p.length+j.val < p.length+i.val ↔ j.val < i.val := by omega
      simp [hl,w,hi,hj]
    · rw [val_left i hi,val_right j hj]
      have hy := j.isLt
      simp only [List.length_append] at hy
      have e1 : i.val ≠ j.val := by omega
      have e2 : p.length+i.val ≠ j.val-s.length := by omega
      have l1 : ¬ j.val < i.val := by omega
      have l2 : j.val-s.length < p.length+i.val := by omega
      simp only [e1,e2,l1,l2,if_false,if_true,w,hi,hj,sub_zero]
      omega
    · rw [val_right i hi,val_left j hj]
      have hy := i.isLt
      simp only [List.length_append] at hy
      have e1 : i.val ≠ j.val := by omega
      have e2 : i.val-s.length ≠ p.length+j.val := by omega
      have l1 : j.val < i.val := by omega
      have l2 : ¬ p.length+j.val < i.val-s.length := by omega
      simp only [e1,e2,l1,l2,if_false,if_true,w,hi,hj,sub_zero,add_zero]
    · rw [val_right i hi,val_right j hj]
      have he : i.val-s.length = j.val-s.length ↔ i.val=j.val := by omega
      have hl : j.val-s.length < i.val-s.length ↔ j.val < i.val := by omega
      simp [he,hl,w,hi,hj]
  refine ⟨fun i => t (e i)+(w i:ℝ),?_⟩
  intro i j
  rw [balance,Int.cast_sub,Int.cast_add]
  have h := ht (e i) (e j)
  linarith only [h]

end A023393PriorFast

namespace A023393PriorTrace
open A023393PriorCycles A023393PriorOrders A023393PriorFast

def decode (s : String) : List ℕ := s.toList.map fun c => c.toNat-65

theorem endpoint_self_at_end {ι : Type} (a v : ι) (l : List ι) :
    endpoint a (l++[v])=v := by
  induction l generalizing a with
  | nil => rfl
  | cons z zs ih =>
    exact ih z

def cutOK {ι : Type} (W : ι → ι → ℤ) (C : ℤ) (p : List ι) : List ℕ → Bool
  | [] => false
  | a::qs =>
    if h : 0 < p.length then
      let f (k : ℕ) : Fin p.length := ⟨k%p.length,Nat.mod_lt _ h⟩
      decide (0 < walkCost (orderedW W C p) (f a) (qs.map f++[f a]))
    else false

theorem cutOK_sound {ι : Type} {W : ι → ι → ℤ} {C : ℤ} {p : List ι}
    {path : List ℕ} (hc : cutOK W C p path = true) : ¬ Good W C p := by
  cases path with
  | nil => simp [cutOK] at hc
  | cons a qs =>
    by_cases h : 0 < p.length
    · simp only [cutOK,dif_pos h,decide_eq_true_eq] at hc
      let f (k : ℕ) : Fin p.length := ⟨k%p.length,Nat.mod_lt _ h⟩
      exact reject_if_walk_pos (orderedW W C p) (f a) (qs.map f++[f a])
        (endpoint_self_at_end _ _ _) hc
    · simp [cutOK,h] at hc

def cutTail {ι : Type} (W : ι → ι → ℤ) (C : ℤ) (p : List ι) : List ℕ → Option (List ℕ)
  | [] => none
  | n::bs =>
    if cutOK W C p (bs.take n) then some (bs.drop n) else none

theorem cutTail_sound {ι : Type} {W : ι → ι → ℤ} {C : ℤ} {p : List ι}
    {bs rest : List ℕ} (hc : cutTail W C p bs = some rest) : ¬ Good W C p := by
  cases bs with
  | nil => simp [cutTail] at hc
  | cons n bs =>
    cases hk : cutOK W C p (bs.take n) with
    | false => simp [cutTail,hk] at hc
    | true => exact cutOK_sound hk

def replay {ι : Type} [BEq ι] (W : ι → ι → ℤ) (C : ℤ) (a : ι) :
    List ι → List ι → List ℕ → Option (List ℕ)
  | [], p, bs => cutTail W C (a::p) bs
  | _::_, _, [] => none
  | x::xs, p, n::bs =>
    if n=0 then
      ((List.range (p.length+1)).map (fun i => p.insertIdx i x)).eraseDups.foldlM
        (fun tail q => replay W C a xs q tail) bs
    else cutTail W C (a::p) (n::bs)

theorem has_foldlM_some {α σ : Type} (f : σ → α → Option σ) (l : List α)
    (s out : σ) (x : α) (hm : x ∈ l) (hc : l.foldlM f s = some out) :
    ∃ a b, f a x = some b := by
  induction l generalizing s with
  | nil => simp at hm
  | cons y l ih =>
    rw [List.foldlM_cons] at hc
    cases h : f s y with
    | none => simp [h] at hc
    | some t =>
      rcases List.mem_cons.mp hm with he | hm
      · exact ⟨s,t,he.symm ▸ h⟩
      · apply ih t hm
        rw [h] at hc
        exact hc

theorem replay_sound {ι : Type} [BEq ι] [LawfulBEq ι]
    (W : ι → ι → ℤ) (C : ℤ) (a : ι)
    (todo p l : List ι) (hp : p.Sublist l) (hP : (p++todo).Perm l)
    (bs out : List ℕ) (hc : replay W C a todo p bs = some out) :
    ¬ Good W C (a::l) := by
  induction todo generalizing p l bs out with
  | nil =>
    intro hg
    exact (cutTail_sound hc) (good_sublist W C (hp.cons_cons a) hg)
  | cons x todo ih =>
    cases bs with
    | nil => simp [replay] at hc
    | cons n bs =>
      by_cases h : n=0
      · simp only [replay,if_pos h] at hc
        have hcnt : p.count x < l.count x := by
          rw [← hP.count_eq x,List.count_append,List.count_cons_self]
          omega
        obtain ⟨idx,hi,hs⟩ := exists_insert_sublist hp x hcnt
        let q := p.insertIdx idx x
        have he : (q++todo).Perm l := by
          have hq := (List.perm_insertIdx x p hi).append_right todo
          exact hq.trans ((List.perm_middle (a:=x) (l₁:=p) (l₂:=todo)).symm.trans hP)
        have hq : q ∈ ((List.range (p.length+1)).map (fun i => p.insertIdx i x)).eraseDups :=
          List.mem_eraseDups.mpr (List.mem_map.mpr ⟨idx,List.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)
        obtain ⟨in0,out0,hcert⟩ := has_foldlM_some _ _ _ _ _ hq hc
        exact ih q l hs he in0 out0 hcert
      · simp only [replay,if_neg h] at hc
        intro hg
        exact (cutTail_sound hc) (good_sublist W C (hp.cons_cons a) hg)

end A023393PriorTrace

namespace A023393PriorTrace
open A023393PriorOrders
def Part {ι : Type} (W : ι → ι → ℤ) (C : ℤ) (a : ι) (todo p : List ι) : Prop :=
  ∀ l, p.Sublist l → (p++todo).Perm l → ¬ Good W C (a::l)

def children {ι : Type} [BEq ι] (p : List ι) (x : ι) : List (List ι) :=
  ((List.range (p.length+1)).map (fun i => p.insertIdx i x)).eraseDups

theorem part_from_replay {ι : Type} [BEq ι] [LawfulBEq ι]
    (W : ι → ι → ℤ) (C : ℤ) (a : ι) (todo p : List ι) (bs : List ℕ)
    (hc : replay W C a todo p bs = some []) : Part W C a todo p := by
  intro l hs he
  exact replay_sound W C a todo p l hs he bs [] hc

theorem part_branch {ι : Type} [BEq ι] [LawfulBEq ι]
    {W : ι → ι → ℤ} {C : ℤ} {a : ι} {x : ι} {todo p : List ι} (qs : List (List ι))
    (hout : children p x = qs)
    (hh : ∀ q ∈ qs, Part W C a todo q) : Part W C a (x::todo) p := by
  intro l hp hP
  have hcnt : p.count x < l.count x := by
    rw [← hP.count_eq x,List.count_append,List.count_cons_self]
    omega
  obtain ⟨idx,hi,hs⟩ := exists_insert_sublist hp x hcnt
  let q := p.insertIdx idx x
  have he : (q++todo).Perm l := by
    have hq := (List.perm_insertIdx x p hi).append_right todo
    exact hq.trans ((List.perm_middle (a:=x) (l₁:=p) (l₂:=todo)).symm.trans hP)
  have hq : q ∈ children p x :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨idx,List.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)
  rw [hout] at hq
  exact hh q hq l hs he

theorem anchored_part_excludes {ι : Type} [BEq ι] [LawfulBEq ι]
    (W : ι → ι → ℤ) (C : ℤ) (a : ι) (todo l : List ι)
    (ht : (a::todo).Perm l) (hc : Part W C a todo []) : ¬ Good W C l := by
  intro hg
  have ha : a ∈ l := ht.mem_iff.mp (by simp)
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp ha
  have hh : Good W C (a::(q++p)) := A023393PriorFast.good_rotate W C p (a::q) hg
  have hg' : (a::todo).Perm (a::(q++p)) := ht.trans List.perm_append_comm
  exact hc (q++p) (List.nil_sublist _) hg'.cons_inv hh

end A023393PriorTrace

namespace A023393PriorTrace

theorem split_last_occurrence {α : Type} [DecidableEq α] {x : α} {l : List α} (h : x ∈ l) :
    ∃ p q : List α, l = p ++ x::q ∧ x ∉ q := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases h' : x ∈ l
    · obtain ⟨p,q,hp,hq⟩ := ih h'
      exact ⟨a::p,q,by simp only [List.cons_append,hp],hq⟩
    · have he := (List.mem_cons.mp h).resolve_right h'
      subst a
      exact ⟨[],l,rfl,h'⟩

/-- The uniquely tagged H (one may tag it independently of its weight row)
can be placed directly in the first gap of the unlabelled outer O seed,
after a cyclic rotation. The omitted interior points are still free. -/
theorem anchored_outer_seed {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (W : α → α → ℤ) (C : ℤ) (o h : α) (m : ℕ) (rest l : List α)
    (hne : o ≠ h) (ht : (o :: (h :: List.replicate m o) ++ rest).Perm l)
    (hs : Part W C o rest (h :: List.replicate m o)) : ¬ A023393PriorOrders.Good W C l := by
  intro hg
  have hMem : h ∈ l := ht.mem_iff.mp (by simp)
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hMem
  have h0 : A023393PriorOrders.Good W C (h :: (v++u)) :=
    A023393PriorFast.good_rotate W C u (h::v) hg
  have p0 : (o :: (h :: List.replicate m o) ++ rest).Perm (h :: (v++u)) :=
    ht.trans List.perm_append_comm
  have ho : o ∈ v++u := (List.mem_cons.mp (p0.mem_iff.mp (by simp))).resolve_left hne
  obtain ⟨p,q,hpq,hq⟩ := split_last_occurrence ho
  rw [hpq] at h0 p0
  have hn : m+1 ≤ (o :: (h :: List.replicate m o) ++ rest).count o := by
    simp only [List.cons_append,List.count_cons_self,List.count_cons_of_ne hne.symm,List.count_append,
      List.count_replicate_self]
    omega
  have hcnt := p0.count_eq o
  have hRight : (h :: (p ++ (o::q))).count o = p.count o + 1 := by
    simp only [List.count_cons_of_ne hne.symm,List.count_append,List.count_cons_self,
      List.count_eq_zero_of_not_mem hq,Nat.zero_add]
  rw [hRight] at hcnt
  have hp : m ≤ p.count o := by omega
  change A023393PriorOrders.Good W C ((h::p)++(o::q)) at h0
  change (o :: (h :: List.replicate m o) ++ rest).Perm ((h::p)++(o::q)) at p0
  have h1 : A023393PriorOrders.Good W C (o :: (q++(h::p))) :=
    A023393PriorFast.good_rotate W C (h::p) (o::q) h0
  have p1 : (o :: (h :: List.replicate m o) ++ rest).Perm (o::(q++(h::p))) :=
    p0.trans List.perm_append_comm
  have p2 : (List.replicate m o).Sublist p := List.replicate_sublist_iff.mpr hp
  have sub : (h :: List.replicate m o).Sublist (q++(h::p)) :=
    (p2.cons_cons h).trans (List.sublist_append_right _ _)
  exact hs (q++(h::p)) sub p1.cons_inv h1

theorem part_todo_transport {α : Type}
    {W : α → α → ℤ} {C : ℤ} {a : α} {p todo todo' : List α}
    (hp : todo.Perm todo') (h : Part W C a todo' p) : Part W C a todo p := by
  intro l hl hc
  exact h l hl ((hp.append_left p).symm.trans hc)

end A023393PriorTrace

namespace A023393PriorGapCert
open A023393PriorTrace A023393PriorOrders

inductive Node
  | cut (path : List Nat)
  | split (x : Nat) (cuts : List (List Nat)) (kids : List (Nat × Node))

def liftInsert (idx old : Nat) : Nat := if old < idx then old else old+1

def expandPath (idx : Nat) (path : List Nat) : List Nat :=
  idx :: path.map (liftInsert idx)

def localCut (W : ℕ → ℕ → ℤ) (C : ℤ) (a : Nat) (p : List Nat)
    (x i : Nat) (path : List Nat) : Bool :=
  cutOK W C (a::p.insertIdx i x) (expandPath (i+1) path)

def check (W : ℕ → ℕ → ℤ) (C : ℤ) (a : Nat) :
    Nat → List Nat → List Nat → Node → Bool
  | 0,_,_,_ => false
  | _+1,p,_,.cut path => cutOK W C (a::p) path
  | f+1,p,todo,.split x cuts kids =>
    todo.contains x &&
      (List.range (p.length+1)).all (fun i =>
        cuts.any (localCut W C a p x i) ||
          match (kids.find? fun kv => kv.1 == i) with
          | none => false
          | some kv => check W C a f (p.insertIdx i x) (todo.erase x) kv.2)

theorem part_all_inserts {W : ℕ → ℕ → ℤ} {C : ℤ} {a x : Nat} {p todo : List Nat}
    (h : ∀ i, i ≤ p.length → Part W C a todo (p.insertIdx i x)) :
    Part W C a (x::todo) p := by
  intro l hs he
  have hcnt : p.count x < l.count x := by
    rw [← he.count_eq x,List.count_append,List.count_cons_self]
    omega
  obtain ⟨i,hi,hsub⟩ := A023393PriorOrders.exists_insert_sublist hs x hcnt
  have hq := (List.perm_insertIdx x p hi).append_right todo
  have hperm : ((p.insertIdx i x)++todo).Perm l :=
    hq.trans ((List.perm_middle (a:=x) (l₁:=p) (l₂:=todo)).symm.trans he)
  exact h i hi l hsub hperm

theorem check_sound (W : ℕ → ℕ → ℤ) (C : ℤ) (a : Nat)
    (fuel : Nat) (p todo : List Nat) (N : Node)
    (h : check W C a fuel p todo N = true) : Part W C a todo p := by
  induction fuel generalizing p todo N with
  | zero => simp [check] at h
  | succ f ih =>
    cases N with
    | cut path =>
      intro l hp _ hg
      have qc : cutOK W C (a::p) path = true := by simpa only [check] using h
      exact (cutOK_sound qc) (A023393PriorOrders.good_sublist W C (hp.cons_cons a) hg)
    | split x cuts kids =>
      simp only [check,Bool.and_eq_true] at h
      have hx : x ∈ todo := List.contains_iff_mem.mp h.1
      have hperm : todo.Perm (x::todo.erase x) := List.perm_cons_erase hx
      apply A023393PriorTrace.part_todo_transport hperm
      apply part_all_inserts
      intro i hi
      have hv := List.all_eq_true.mp h.2 i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
      rcases Bool.or_eq_true_iff.mp hv with ht | hu
      · obtain ⟨path,_,hpath⟩ := List.any_eq_true.mp ht
        have hcut : ¬ A023393PriorOrders.Good W C (a::p.insertIdx i x) := cutOK_sound hpath
        intro l hP _ hGood
        exact hcut (A023393PriorOrders.good_sublist W C (hP.cons_cons a) hGood)
      · split at hu
        · simp at hu
        · exact ih _ _ _ hu

end A023393PriorGapCert

namespace A023393PriorGapCert

def layerCheck (W : Nat → Nat → ℤ) (C : ℤ) (a : Nat)
    (p todo : List Nat) (x : Nat) (cuts : List (List Nat)) (live : List Nat) : Bool :=
  todo.contains x &&
    (List.range (p.length+1)).all (fun i =>
      live.contains i || cuts.any (localCut W C a p x i))

theorem layer_sound (W : Nat → Nat → ℤ) (C : ℤ) (a : Nat) (p todo : List Nat)
    (x : Nat) (cuts : List (List Nat)) (live : List Nat)
    (h : layerCheck W C a p todo x cuts live = true)
    (hp : ∀ i ∈ live, A023393PriorTrace.Part W C a (todo.erase x) (p.insertIdx i x)) :
    A023393PriorTrace.Part W C a todo p := by
  simp only [layerCheck,Bool.and_eq_true] at h
  have hx : x ∈ todo := List.contains_iff_mem.mp h.1
  apply A023393PriorTrace.part_todo_transport (List.perm_cons_erase hx)
  apply part_all_inserts
  intro i hi
  have hv := List.all_eq_true.mp h.2 i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  rcases Bool.or_eq_true_iff.mp hv with ht | ht
  · exact hp i (List.contains_iff_mem.mp ht)
  · obtain ⟨path,_,hpath⟩ := List.any_eq_true.mp ht
    have hn : ¬ A023393PriorOrders.Good W C (a::p.insertIdx i x) :=
      A023393PriorTrace.cutOK_sound hpath
    intro l hl _ hg
    exact hn (A023393PriorOrders.good_sublist W C (hl.cons_cons a) hg)

end A023393PriorGapCert

namespace A023393PriorProjectionSmall
open A023393PriorOrders A023393PriorTrace A023393PriorAngleTick6 A023393PriorM5
noncomputable section

structure Rays {n : ℕ} (r θ : Fin n → ℝ) : Prop where
  ru : Monotone r
  unit : ∀ i, 1 ≤ r i
  angle : ∀ i, θ i ∈ Set.Icc 0 Real.pi
  pair : ∀ i j, i ≠ j →
    4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
    4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))

structure Chart (n : ℕ) where
  lo : Fin n → Nat
  hi : Fin n → Nat
  tag : Fin n → Nat
  W : Nat → Nat → Nat

def chartReal {n : ℕ} (B : Chart n) (x y : Nat) : ℤ := B.W x y

def In {n : ℕ} (B : Chart n) (r : Fin n → ℝ) : Prop :=
  ∀ i, rad (B.lo i) ≤ r i ∧ r i ≤ rad (B.hi i)

def MatrixOK {n : ℕ} (B : Chart n) : Prop :=
  (∀ i j : Fin n, B.W (B.tag i) (B.tag j) = B.W (B.tag j) (B.tag i)) ∧
  ∀ i j : Fin n, i < j →
    let k := B.W (B.tag i) (B.tag j)
    k=0 ∨ ((TickRow.mk (B.lo i) (B.hi j) k).OK ∧
      (TickRow.mk (min (B.hi i) (B.hi j)) (B.hi j) k).OK)

theorem smallD_sym (a b c : ℝ) : D a b c = D b a c := by unfold D; ring

theorem gapAB {n : ℕ} (B : Chart n) (hB : MatrixOK B)
    {r θ : Fin n → ℝ} (P : Rays r θ) (hr : In B r) (i j : Fin n) (hij : i < j)
    {δ : ℝ} (hd : 0 ≤ δ ∧ δ ≤ Real.pi)
    (hD : 4 ≤ D (r i) (r j) (Real.cos δ) ∧ 4 ≤ D (r i) (r j) (-Real.cos δ)) :
    (B.W (B.tag i) (B.tag j) : ℝ)*Real.pi/1000000 ≤ δ ∧
      δ ≤ Real.pi-(B.W (B.tag i) (B.tag j) : ℝ)*Real.pi/1000000 := by
  rcases hB.2 i j hij with hz | ⟨hA,hZ⟩
  · simpa only [hz,Nat.cast_zero,zero_mul,zero_div,sub_zero] using hd
  · have hs : r i ≤ rad (min (B.hi i) (B.hi j)) := by
      rcases le_total (B.hi i) (B.hi j) with h | h
      · simpa only [min_eq_left h] using (hr i).2
      · rw [min_eq_right h]
        exact (P.ru hij.le).trans (hr j).2
    have hp : 0 < r i := (by norm_num : (0:ℝ) < 1).trans_le (P.unit i)
    exact ordered_box_gaps hp (P.ru hij.le) (hr j).2 ⟨(hr i).1,hs⟩ hd
      hA.2.1 (row_to_chord hA) (row_to_chord hZ) hD

theorem gapAny {n : ℕ} (B : Chart n) (hB : MatrixOK B)
    {r θ : Fin n → ℝ} (P : Rays r θ) (hr : In B r) (i j : Fin n) (hij : i ≠ j)
    {δ : ℝ} (hd : 0 ≤ δ ∧ δ ≤ Real.pi)
    (hD : 4 ≤ D (r i) (r j) (Real.cos δ) ∧ 4 ≤ D (r i) (r j) (-Real.cos δ)) :
    (B.W (B.tag i) (B.tag j) : ℝ)*Real.pi/1000000 ≤ δ ∧
      δ ≤ Real.pi-(B.W (B.tag i) (B.tag j) : ℝ)*Real.pi/1000000 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact gapAB B hB P hr i j h hd hD
  · have hX : 4 ≤ D (r j) (r i) (Real.cos δ) ∧ 4 ≤ D (r j) (r i) (-Real.cos δ) := by
      simpa only [smallD_sym (r j) (r i)] using hD
    rw [hB.1 i j]
    exact gapAB B hB P hr j i h hd hX

theorem word_good {n : ℕ} (B : Chart n) (hB : MatrixOK B)
    {r θ : Fin n → ℝ} (P : Rays r θ) (hr : In B r) :
    ∃ l : List Nat, (List.ofFn B.tag).Perm l ∧ Good (chartReal B) 1000000 l := by
  obtain ⟨e,he⟩ := A023393PriorAssignment.sorted_enumeration θ n (Fintype.card_fin _)
  let l := List.ofFn (B.tag ∘ e)
  have hl : l.length=n := List.length_ofFn
  let f (i : Fin l.length) := e (Fin.cast hl i)
  let θt (i : Fin l.length) := θ (f i)
  have ht : Monotone θt := fun _ _ h => he h
  let K : ℝ := 1000000/Real.pi
  have hK : 0 < K := div_pos (by norm_num) Real.pi_pos
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  have cancel (z : ℝ) : z*Real.pi/1000000*K=z := by dsimp [K];field_simp [hp]
  have scalePi : Real.pi*K=1000000 := by dsimp [K];field_simp [hp]
  have hlabel (i : Fin l.length) : l.get i=B.tag (f i) := by
    change (List.ofFn (B.tag ∘ e))[i.val]'_ = B.tag (e ⟨i.val,by simpa only [hl] using i.isLt⟩)
    simp only [List.getElem_ofFn,Function.comp_apply]
  refine ⟨l,(Equiv.Perm.ofFn_comp_perm e B.tag).symm,?_⟩
  apply ordered_index_gaps_admit l (fun i => θt i*K)
  intro i j hij
  have hf : Function.Injective f := e.injective.comp (Fin.cast_injective hl)
  have hne : f i ≠ f j := fun h => (ne_of_lt hij) (hf h)
  have hs : 0 ≤ θt j-θt i ∧ θt j-θt i ≤ Real.pi :=
    ⟨sub_nonneg.mpr (ht hij.le),by linarith only [(P.angle (f i)).1,(P.angle (f j)).2]⟩
  have hD := P.pair (f i) (f j) hne
  have hh := gapAny B hB P hr (f i) (f j) hne hs hD
  have hU : (B.W (B.tag (f i)) (B.tag (f j)) : ℝ)*Real.pi/1000000 ≤ Real.pi-(θt j-θt i) := by
    linarith only [hh.2]
  have hA := mul_le_mul_of_nonneg_right hh.1 hK.le
  have hZ := mul_le_mul_of_nonneg_right hU hK.le
  rw [cancel,sub_mul] at hA
  rw [cancel,sub_mul,sub_mul,scalePi] at hZ
  rw [hlabel,hlabel]
  have hC : ((1000000 : ℤ) : ℝ) = (1000000 : ℝ) := by norm_num
  simpa only [chartReal,Int.cast_natCast,hC,hB.1 (f j) (f i)] using And.intro hA hZ

theorem chart_excludes {n : ℕ} (B : Chart n) (hB : MatrixOK B)
    (hn : ∀ l, (List.ofFn B.tag).Perm l → ¬ Good (chartReal B) 1000000 l)
    {r θ : Fin n → ℝ} (P : Rays r θ) (hr : In B r) : False := by
  obtain ⟨l,hp,hg⟩ := word_good B hB P hr
  exact (hn l hp) hg

theorem sq_pair {n : ℕ} {r θ : Fin n → ℝ} (P : Rays r θ) {i j : Fin n} (hij : i ≠ j) :
    4 ≤ (r i)^2+(r j)^2 := by
  have hh := P.pair i j hij
  simp only [D] at hh
  linarith only [hh.1,hh.2]

theorem safePush {r s V c : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hRV : r ≤ V) (hSV : s ≤ V)
    (hcut : V^2-4 ≤ r*V) (hD : 4 ≤ D r s c) : 4 ≤ D V s c := by
  have hsq : s^2 ≤ V^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hSV) (add_nonneg hs (hs.trans hSV))]
  have hD' : 4 ≤ r^2+s^2-2*r*s*c := hD
  have hb : 2*s*c ≤ V+r := by
    by_contra! h
    nlinarith only [hsq,hcut,hD',mul_pos hr (sub_pos.mpr h)]
  unfold D
  nlinarith only [hD',mul_nonneg (sub_nonneg.mpr hRV) (sub_nonneg.mpr hb)]

def sat (J V x : ℝ) : ℝ := if J ≤ x then V else x

theorem sat_unit {J V x : ℝ} (hx : 1 ≤ x) (hV : x ≤ V) : 1 ≤ sat J V x := by
  unfold sat
  split
  · exact hx.trans hV
  · exact hx

theorem sat_upper {J V x : ℝ} (hV : x ≤ V) : sat J V x ≤ V := by unfold sat; split <;> first | exact le_rfl | exact hV

theorem sat_pair {J V x y c : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hX : x ≤ V) (hY : y ≤ V)
    (hcut : V^2-4 ≤ J*V) (hD : 4 ≤ D x y c) : 4 ≤ D (sat J V x) (sat J V y) c := by
  have hV := hx.trans hX
  have hD' : 4 ≤ D (sat J V x) y c := by
    unfold sat
    split
    · rename_i h
      exact safePush (by linarith only [hx]) (by linarith only [hy]) hX hY
        (hcut.trans (mul_le_mul_of_nonneg_right h (by linarith only [hV]))) hD
    · exact hD
  rw [smallD_sym]
  rw [smallD_sym] at hD'
  unfold sat
  by_cases hyJ : J ≤ y
  · rw [if_pos hyJ]
    exact safePush (by linarith only [hy]) (by
      have h := sat_unit (J:=J) hx hX
      unfold sat at h
      linarith only [h]) hY (sat_upper (J:=J) hX)
      (hcut.trans (mul_le_mul_of_nonneg_right hyJ (by linarith only [hV]))) hD'
  · rw [if_neg hyJ]
    exact hD'

end
end A023393PriorProjectionSmall

namespace A023393PriorProjectionSmall
open A023393PriorOrders A023393PriorTrace A023393PriorAngleTick6 A023393PriorM5
noncomputable section

theorem continuously_sorted_sat {J V : ℝ} {n : Nat} {r θ : Fin n → ℝ}
    (P : Rays r θ) (hv : ∀ i, r i ≤ V) (hcut : V^2-4 ≤ J*V) :
    Rays (sat J V ∘ r) θ := by
  refine ⟨?_,fun i => sat_unit (P.unit i) (hv i),P.angle,?_⟩
  · intro i j hij
    change sat J V (r i) ≤ sat J V (r j)
    by_cases h : J ≤ r j
    · simpa only [sat,if_pos h] using sat_upper (J:=J) (hv i)
    · have hi : ¬ J ≤ r i := fun h0 => h (h0.trans (P.ru hij))
      simp only [sat,if_neg hi,if_neg h]
      exact P.ru hij
  · intro i j hij
    have hD := P.pair i j hij
    exact ⟨sat_pair (P.unit i) (P.unit j) (hv i) (hv j) hcut hD.1,
      sat_pair (P.unit i) (P.unit j) (hv i) (hv j) hcut hD.2⟩

theorem sat_nonouter {J V x : ℝ} (hx : sat J V x ≠ V) : sat J V x < J := by
  by_cases h : J ≤ x
  · exact False.elim (hx (if_pos h))
  · simpa only [sat,if_neg h] using lt_of_not_ge h

def fromTables (n : Nat) (L H G : List Nat) (W : Nat→Nat→Nat) : Chart n :=
  ⟨fun i=>L.getD i.val 0,fun i=>H.getD i.val 0,fun i=>G.getD i.val 0,W⟩

def uniform (n : Nat) (L H W : Nat) : Chart n :=
  ⟨fun _=>L,fun _=>H,fun _=>0,fun _ _=>W⟩

def offset (m n a : Nat) (ha : a+m ≤ n) (i : Fin m) : Fin n :=
  ⟨a+i.val,by have h := i.isLt;omega⟩

theorem offset_strict (m n a : Nat) (ha : a+m ≤ n) : StrictMono (offset m n a ha) := by
  intro i j h
  change a+i.val < a+j.val
  exact Nat.add_lt_add_left h _

theorem vertical_subset {m n : Nat} {e : Fin m → Fin n} (he : StrictMono e)
    {r θ : Fin n → ℝ} (P : Rays r θ) : Rays (r∘e) (θ∘e) :=
  ⟨P.ru.comp he.monotone,fun i=>P.unit (e i),fun i=>P.angle (e i),
    fun i j hij=>P.pair (e i) (e j) (fun h=>hij (he.injective h))⟩

theorem sq_small (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) : a^2 ≤ b^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha (ha.trans h))]

theorem pair_lowers {n : Nat} {r θ : Fin n→ℝ} (P : Rays r θ)
    {i j : Fin n} (hne : i ≠ j) {a b : ℝ} (hb : r j ≤ b)
    (h : a^2+b^2 ≤ 4) : a ≤ r i := by
  by_contra! ha
  have hr : 0 ≤ r i := (by norm_num : (0:ℝ) ≤ 1).trans (P.unit i)
  have hq : 0 ≤ r j := (by norm_num : (0:ℝ) ≤ 1).trans (P.unit j)
  have hs : (r i)^2 < a^2 := by
    nlinarith only [mul_pos (sub_pos.mpr ha) (by linarith only [ha,hr] : 0 < r i+a)]
  exact (not_le_of_gt (add_lt_add_of_lt_of_le hs (sq_small _ _ hq hb))) (h.trans (sq_pair P hne))

theorem two_small_absurd {n : Nat} {r θ : Fin n→ℝ} (P : Rays r θ)
    {i j : Fin n} (hne : i ≠ j) {J : ℝ} (hi : r i ≤ J) (hj : r j ≤ J) (hJ : 2*J^2 < 4) : False := by
  have h0 : 0 ≤ r i := (by norm_num : (0:ℝ) ≤ 1).trans (P.unit i)
  have h1 : 0 ≤ r j := (by norm_num : (0:ℝ) ≤ 1).trans (P.unit j)
  nlinarith only [sq_pair P hne,sq_small _ _ h0 hi,sq_small _ _ h1 hj,hJ]

theorem uniform_block {n L H d : Nat} (B : MatrixOK (uniform n L H d))
    (h : ∀ l, (List.replicate n (0:Nat)).Perm l → ¬ Good (fun _ _ => (d:ℤ)) 1000000 l)
    {r θ : Fin n→ℝ} (P : Rays r θ) (hR : ∀ i, rad L ≤ r i ∧ r i ≤ rad H) : False := by
  apply chart_excludes (uniform n L H d) B _ P hR
  intro l hp
  have hp' : (List.replicate n (0:Nat)).Perm l := by
    simpa only [uniform,List.ofFn_const] using hp
  exact h l hp'

end
end A023393PriorProjectionSmall

namespace A023393PriorSmallProjectionWords

private def cutChoices : List (List Nat) :=
  [[1,2,3,4],[2,3,4,1],[3,4,0,1],[4,0,1,2,3]]

/-- The seven-axis prefix check has five insertion locations.  Split
the arithmetic by location so each literal stays within default limits. -/
private theorem split_small_projection (w : Nat→Nat→Int)
    (H : ∀ i : Fin 5,cutChoices.any
      (A023393PriorGapCert.localCut w 1000000 0 [2,0,0,0] 1 i.val)=true) :
    A023393PriorTrace.Part w 1000000 0 [1] [2,0,0,0] := by
  apply A023393PriorGapCert.part_all_inserts (x:=1)
  intro i I
  have Q := H ⟨i,Nat.lt_succ_of_le I⟩
  obtain ⟨path,_,E⟩ := List.any_eq_true.mp Q
  have G : ¬ A023393PriorOrders.Good w 1000000 (0::([2,0,0,0]:List Nat).insertIdx i 1) :=
    A023393PriorTrace.cutOK_sound E
  intro l L _ C
  exact G (A023393PriorOrders.good_sublist w 1000000 (L.cons_cons 0) C)

namespace M8
def matrix : List (List Nat) := [[252766,247355],[247355,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
theorem part : A023393PriorTrace.Part W 1000000 0 [] [1,0,0] := by
  apply A023393PriorGapCert.check_sound W 1000000 0 6 _ _ (.cut [1,2,3,0])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (1 :: List.replicate 2 0) ++ []).Perm l) :
    ¬ A023393PriorOrders.Good W 1000000 l := by
  exact A023393PriorTrace.anchored_outer_seed W 1000000 0 1 2 [] l (by decide) hp part
end M8

namespace M10
def matrix : List (List Nat) := [[230088,155118],[155118,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
theorem part : A023393PriorTrace.Part W 1000000 0 [] [1,0,0,0] := by
  apply A023393PriorGapCert.check_sound W 1000000 0 6 _ _ (.cut [1,2,3,4,0])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (1 :: List.replicate 3 0) ++ []).Perm l) :
    ¬ A023393PriorOrders.Good W 1000000 l := by
  exact A023393PriorTrace.anchored_outer_seed W 1000000 0 1 3 [] l (by decide) hp part
end M10

namespace M120
def matrix : List (List Nat) := [[208193,0,187738],[0,0,368240],[187738,368240,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
theorem part : A023393PriorTrace.Part W 1000000 0 [1] [2,0,0,0] := by
  apply A023393PriorGapCert.check_sound W 1000000 0 6 _ _ (.cut [1,2,3,4,0])
  decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 3 0) ++ [1]).Perm l) :
    ¬ A023393PriorOrders.Good W 1000000 l := by
  exact A023393PriorTrace.anchored_outer_seed W 1000000 0 2 3 [1] l (by decide) hp part
end M120

namespace M121
def matrix : List (List Nat) := [[208193,105015,186799],[105015,0,368240],[186799,368240,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
theorem part : A023393PriorTrace.Part W 1000000 0 [1] [2,0,0,0] := by
  apply split_small_projection W
  intro i
  fin_cases i <;> decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 3 0) ++ [1]).Perm l) :
    ¬ A023393PriorOrders.Good W 1000000 l := by
  exact A023393PriorTrace.anchored_outer_seed W 1000000 0 2 3 [1] l (by decide) hp part
end M121

namespace M122
def matrix : List (List Nat) := [[208193,109355,182564],[109355,0,368240],[182564,368240,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
theorem part : A023393PriorTrace.Part W 1000000 0 [1] [2,0,0,0] := by
  apply split_small_projection W
  intro i
  fin_cases i <;> decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 3 0) ++ [1]).Perm l) :
    ¬ A023393PriorOrders.Good W 1000000 l := by
  exact A023393PriorTrace.anchored_outer_seed W 1000000 0 2 3 [1] l (by decide) hp part
end M122

namespace M123
def matrix : List (List Nat) := [[208193,125489,166482],[125489,0,368240],[166482,368240,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
theorem part : A023393PriorTrace.Part W 1000000 0 [1] [2,0,0,0] := by
  apply split_small_projection W
  intro i
  fin_cases i <;> decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 3 0) ++ [1]).Perm l) :
    ¬ A023393PriorOrders.Good W 1000000 l := by
  exact A023393PriorTrace.anchored_outer_seed W 1000000 0 2 3 [1] l (by decide) hp part
end M123

namespace M124
def matrix : List (List Nat) := [[208193,156559,156559],[156559,0,368240],[156559,368240,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
theorem part : A023393PriorTrace.Part W 1000000 0 [1] [2,0,0,0] := by
  apply split_small_projection W
  intro i
  fin_cases i <;> decide +kernel
theorem no_order (l : List Nat)
    (hp : (0 :: (2 :: List.replicate 3 0) ++ [1]).Perm l) :
    ¬ A023393PriorOrders.Good W 1000000 l := by
  exact A023393PriorTrace.anchored_outer_seed W 1000000 0 2 3 [1] l (by decide) hp part
end M124

theorem EightOuter (l : List Nat) (h : (List.replicate 4 0).Perm l) :
    ¬ A023393PriorOrders.Good (fun _ _ => 252766) 1000000 l := by
  have hh := List.replicate_perm.mp h
  rw [← hh]
  apply A023393PriorTrace.cutOK_sound (path:=[0,1,2,3])
  decide +kernel

theorem TenOuter (l : List Nat) (h : (List.replicate 5 0).Perm l) :
    ¬ A023393PriorOrders.Good (fun _ _ => 230088) 1000000 l := by
  have hh := List.replicate_perm.mp h
  rw [← hh]
  apply A023393PriorTrace.cutOK_sound (path:=[0,1,2,3,4])
  decide +kernel

theorem TwelveOuter (l : List Nat) (h : (List.replicate 5 0).Perm l) :
    ¬ A023393PriorOrders.Good (fun _ _ => 208193) 1000000 l := by
  have hh := List.replicate_perm.mp h
  rw [← hh]
  apply A023393PriorTrace.cutOK_sound (path:=[0,1,2,3,4])
  decide +kernel

theorem TwelveInner (l : List Nat) (h : (List.replicate 3 0).Perm l) :
    ¬ A023393PriorOrders.Good (fun _ _ => 368240) 1000000 l := by
  have hh := List.replicate_perm.mp h
  rw [← hh]
  apply A023393PriorTrace.cutOK_sound (path:=[0,1,2])
  decide +kernel

end A023393PriorSmallProjectionWords

namespace A023393PriorProjectionThresholds
open A023393PriorProjectionSmall A023393PriorM5 A023393PriorOrders A023393PriorTrace A023393PriorSmallProjectionWords
noncomputable section

theorem no8 {r θ : Fin 4→ℝ} (P : Rays r θ) (hr : ∀ i,r i ≤ rad 2586) : False := by
  let q : Fin 4→ℝ := sat (rad 1040) (rad 2586) ∘ r
  have Q : Rays q θ := continuously_sorted_sat P hr (by norm_num [rad])
  have hV (i : Fin 4) : q i ≤ rad 2586 := sat_upper (J:=rad 1040) (hr i)
  have h0 : q 0 ≠ rad 2586 := by
    intro hzero
    have hout (i : Fin 4) : q i=rad 2586 := by
      refine le_antisymm (hV i) ?_
      rw [← hzero]
      exact Q.ru (Fin.zero_le _)
    apply uniform_block (n:=4) (L:=2586) (H:=2586) (d:=252766) ?_ EightOuter Q ?_
    · unfold MatrixOK uniform
      decide +kernel
    · intro i; rw [hout i]
      exact ⟨le_rfl,le_rfl⟩
  have h1 : q 1=rad 2586 := by
    by_contra h
    exact two_small_absurd Q (i:=0) (j:=1) (by decide) (sat_nonouter h0).le (sat_nonouter h).le
      (by norm_num [rad])
  have hO (i : Fin 4) (hi : (1:Fin 4) ≤ i) : q i=rad 2586 := by
    refine le_antisymm (hV i) ?_
    rw [← h1]
    exact Q.ru hi
  let B := fromTables 4 [1000,2586,2586,2586] [1040,2586,2586,2586] [1,0,0,0] M8.WN
  apply chart_excludes B ?_ ?_ Q ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    exact M8.no_order l ((by decide : (0::(1::List.replicate 2 0)++[]).Perm (List.ofFn B.tag)).trans hp)
  · intro i
    fin_cases i
    · exact ⟨(by norm_num [rad] : rad 1000 ≤ 1).trans (Q.unit 0),(sat_nonouter h0).le⟩
    · change rad 2586 ≤ q 1 ∧ q 1 ≤ rad 2586
      rw [hO 1 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 2586 ≤ q 2 ∧ q 2 ≤ rad 2586
      rw [hO 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 2586 ≤ q 3 ∧ q 3 ≤ rad 2586
      rw [hO 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem no10 {r θ : Fin 5→ℝ} (P : Rays r θ) (hr : ∀ i,r i ≤ rad 2828) : False := by
  let q : Fin 5→ℝ := sat (rad 1414) (rad 2828) ∘ r
  have Q : Rays q θ := continuously_sorted_sat P hr (by norm_num [rad])
  have hV (i : Fin 5) : q i ≤ rad 2828 := sat_upper (J:=rad 1414) (hr i)
  have h0 : q 0 ≠ rad 2828 := by
    intro hzero
    have hout (i : Fin 5) : q i=rad 2828 := by
      refine le_antisymm (hV i) ?_
      rw [← hzero]
      exact Q.ru (Fin.zero_le _)
    apply uniform_block (n:=5) (L:=2828) (H:=2828) (d:=230088) ?_ TenOuter Q ?_
    · unfold MatrixOK uniform
      decide +kernel
    · intro i; rw [hout i]
      exact ⟨le_rfl,le_rfl⟩
  have h1 : q 1=rad 2828 := by
    by_contra h
    exact two_small_absurd Q (i:=0) (j:=1) (by decide) (sat_nonouter h0).le (sat_nonouter h).le
      (by norm_num [rad])
  have hO (i : Fin 5) (hi : (1:Fin 5) ≤ i) : q i=rad 2828 := by
    refine le_antisymm (hV i) ?_
    rw [← h1]
    exact Q.ru hi
  let B := fromTables 5 [1000,2828,2828,2828,2828] [1414,2828,2828,2828,2828] [1,0,0,0,0] M10.WN
  apply chart_excludes B ?_ ?_ Q ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    exact M10.no_order l ((by decide : (0::(1::List.replicate 3 0)++[]).Perm (List.ofFn B.tag)).trans hp)
  · intro i
    fin_cases i
    · exact ⟨(by norm_num [rad] : rad 1000 ≤ 1).trans (Q.unit 0),(sat_nonouter h0).le⟩
    · change rad 2828 ≤ q 1 ∧ q 1 ≤ rad 2828
      rw [hO 1 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 2828 ≤ q 2 ∧ q 2 ≤ rad 2828
      rw [hO 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 2828 ≤ q 3 ∧ q 3 ≤ rad 2828
      rw [hO 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 2828 ≤ q 4 ∧ q 4 ≤ rad 2828
      rw [hO 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem finish12_0 {r θ : Fin 6→ℝ} (P : Rays r θ)
    (h0L : rad 1000 ≤ r 0) (h0H : r 0 ≤ rad 1218)
    (h1L : rad 1586 ≤ r 1) (h1H : r 1 ≤ rad 1829)
    (hout : ∀ i : Fin 6, (2:Fin 6) ≤ i → r i=rad 3113) : False := by
  let B := fromTables 6 [1000,1586,3113,3113,3113,3113] [1218,1829,3113,3113,3113,3113]
    [1,2,0,0,0,0] M120.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 3 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M120.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨h0L,h0H⟩
    · exact ⟨h1L,h1H⟩
    · change rad 3113 ≤ r 2 ∧ r 2 ≤ rad 3113
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113 ≤ r 3 ∧ r 3 ≤ rad 3113
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113 ≤ r 4 ∧ r 4 ≤ rad 3113
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113 ≤ r 5 ∧ r 5 ≤ rad 3113
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem finish12_1 {r θ : Fin 6→ℝ} (P : Rays r θ)
    (h0L : rad 1218 ≤ r 0) (h0H : r 0 ≤ rad 1228)
    (h1L : rad 1578 ≤ r 1) (h1H : r 1 ≤ rad 1829)
    (hout : ∀ i : Fin 6, (2:Fin 6) ≤ i → r i=rad 3113) : False := by
  let B := fromTables 6 [1218,1578,3113,3113,3113,3113] [1228,1829,3113,3113,3113,3113]
    [1,2,0,0,0,0] M121.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 3 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M121.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨h0L,h0H⟩
    · exact ⟨h1L,h1H⟩
    · change rad 3113 ≤ r 2 ∧ r 2 ≤ rad 3113
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113 ≤ r 3 ∧ r 3 ≤ rad 3113
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113 ≤ r 4 ∧ r 4 ≤ rad 3113
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113 ≤ r 5 ∧ r 5 ≤ rad 3113
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem finish12_2 {r θ : Fin 6→ℝ} (P : Rays r θ)
    (h0L : rad 1228 ≤ r 0) (h0H : r 0 ≤ rad 1271)
    (h1L : rad 1544 ≤ r 1) (h1H : r 1 ≤ rad 1829)
    (hout : ∀ i : Fin 6, (2:Fin 6) ≤ i → r i=rad 3113) : False := by
  let B := fromTables 6 [1228,1544,3113,3113,3113,3113] [1271,1829,3113,3113,3113,3113]
    [1,2,0,0,0,0] M122.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 3 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M122.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨h0L,h0H⟩
    · exact ⟨h1L,h1H⟩
    · change rad 3113 ≤ r 2 ∧ r 2 ≤ rad 3113
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113 ≤ r 3 ∧ r 3 ≤ rad 3113
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113 ≤ r 4 ∧ r 4 ≤ rad 3113
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113 ≤ r 5 ∧ r 5 ≤ rad 3113
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem finish12_3 {r θ : Fin 6→ℝ} (P : Rays r θ)
    (h0L : rad 1271 ≤ r 0) (h0H : r 0 ≤ rad 1388)
    (h1L : rad 1439 ≤ r 1) (h1H : r 1 ≤ rad 1829)
    (hout : ∀ i : Fin 6, (2:Fin 6) ≤ i → r i=rad 3113) : False := by
  let B := fromTables 6 [1271,1439,3113,3113,3113,3113] [1388,1829,3113,3113,3113,3113]
    [1,2,0,0,0,0] M123.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 3 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M123.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨h0L,h0H⟩
    · exact ⟨h1L,h1H⟩
    · change rad 3113 ≤ r 2 ∧ r 2 ≤ rad 3113
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113 ≤ r 3 ∧ r 3 ≤ rad 3113
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113 ≤ r 4 ∧ r 4 ≤ rad 3113
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113 ≤ r 5 ∧ r 5 ≤ rad 3113
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem finish12_4 {r θ : Fin 6→ℝ} (P : Rays r θ)
    (h0L : rad 1388 ≤ r 0) (h0H : r 0 ≤ rad 1829)
    (h1L : rad 1388 ≤ r 1) (h1H : r 1 ≤ rad 1829)
    (hout : ∀ i : Fin 6, (2:Fin 6) ≤ i → r i=rad 3113) : False := by
  let B := fromTables 6 [1388,1388,3113,3113,3113,3113] [1829,1829,3113,3113,3113,3113]
    [1,2,0,0,0,0] M124.WN
  apply chart_excludes B ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    have hP : (0::(2::List.replicate 3 0)++[1]).Perm (List.ofFn B.tag) := by decide +kernel
    exact M124.no_order l (hP.trans hp)
  · intro i
    fin_cases i
    · exact ⟨h0L,h0H⟩
    · exact ⟨h1L,h1H⟩
    · change rad 3113 ≤ r 2 ∧ r 2 ≤ rad 3113
      rw [hout 2 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113 ≤ r 3 ∧ r 3 ≤ rad 3113
      rw [hout 3 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113 ≤ r 4 ∧ r 4 ≤ rad 3113
      rw [hout 4 (by decide)]
      exact ⟨le_rfl,le_rfl⟩
    · change rad 3113 ≤ r 5 ∧ r 5 ≤ rad 3113
      rw [hout 5 (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem no12 {r θ : Fin 6→ℝ} (P : Rays r θ) (hr : ∀ i,r i ≤ rad 3113) : False := by
  let q : Fin 6→ℝ := sat (rad 1829) (rad 3113) ∘ r
  have Q : Rays q θ := continuously_sorted_sat P hr (by norm_num [rad])
  have hV (i : Fin 6) : q i ≤ rad 3113 := sat_upper (J:=rad 1829) (hr i)
  have h1 : q 1 ≠ rad 3113 := by
    intro hh
    let f := offset 5 6 1 (by decide)
    have HP : Rays (q∘f) (θ∘f) := vertical_subset (offset_strict 5 6 1 (by decide)) Q
    apply uniform_block (n:=5) (L:=3113) (H:=3113) (d:=208193) ?_ TwelveOuter HP ?_
    · unfold MatrixOK uniform
      decide +kernel
    · intro i
      have hi : (1:Fin 6) ≤ f i := by
        change 1 ≤ 1+i.val
        omega
      have hq : q (f i)=rad 3113 := by
        refine le_antisymm (hV (f i)) ?_
        rw [←hh]
        exact Q.ru hi
      change rad 3113 ≤ q (f i) ∧ q (f i) ≤ rad 3113
      rw [hq]
      exact ⟨le_rfl,le_rfl⟩
  have h2 : q 2=rad 3113 := by
    by_contra h
    let f := offset 3 6 0 (by decide)
    have HP : Rays (q∘f) (θ∘f) := vertical_subset (offset_strict 3 6 0 (by decide)) Q
    have h2J : q 2 < rad 1829 := sat_nonouter (J:=rad 1829) (V:=rad 3113) (x:=r 2) h
    apply uniform_block (n:=3) (L:=1000) (H:=1829) (d:=368240) ?_ TwelveInner HP ?_
    · unfold MatrixOK uniform
      decide +kernel
    · intro i
      have hi : f i ≤ (2:Fin 6) := by
        change 0+i.val ≤ 2
        have h := i.isLt
        omega
      exact ⟨(by norm_num [rad] : rad 1000 ≤ 1).trans (Q.unit (f i)),
        (Q.ru hi).trans h2J.le⟩
  have he (i : Fin 6) (hi : (2:Fin 6) ≤ i) : q i=rad 3113 := by
    refine le_antisymm (hV i) ?_
    rw [←h2]
    exact Q.ru hi
  have h0L : rad 1000 ≤ q 0 := (by norm_num [rad] : rad 1000 ≤ 1).trans (Q.unit 0)
  have h1U : q 1 ≤ rad 1829 := (sat_nonouter (J:=rad 1829) (V:=rad 3113) (x:=r 1) h1).le
  have h0U : q 0 ≤ rad 1829 := (Q.ru (by decide : (0:Fin 6) ≤ 1)).trans h1U
  by_cases A : q 0 ≤ rad 1218
  · exact finish12_0 Q h0L A (pair_lowers Q (i:=1) (j:=0) (by decide) A (by norm_num [rad])) h1U he
  · have A' : rad 1218 ≤ q 0 := (lt_of_not_ge A).le
    by_cases B : q 0 ≤ rad 1228
    · exact finish12_1 Q A' B (pair_lowers Q (i:=1) (j:=0) (by decide) B (by norm_num [rad])) h1U he
    · have B' : rad 1228 ≤ q 0 := (lt_of_not_ge B).le
      by_cases C : q 0 ≤ rad 1271
      · exact finish12_2 Q B' C (pair_lowers Q (i:=1) (j:=0) (by decide) C (by norm_num [rad])) h1U he
      · have C' : rad 1271 ≤ q 0 := (lt_of_not_ge C).le
        by_cases E : q 0 ≤ rad 1388
        · exact finish12_3 Q C' E (pair_lowers Q (i:=1) (j:=0) (by decide) E (by norm_num [rad])) h1U he
        · have E' : rad 1388 ≤ q 0 := (lt_of_not_ge E).le
          exact finish12_4 Q E' h0U (E'.trans (Q.ru (by decide : (0:Fin 6) ≤ 1))) h1U he

end
end A023393PriorProjectionThresholds

namespace A023393PriorLowSeven
open A023393PriorProjectionSmall A023393PriorM5 A023393PriorProjectionThresholds
noncomputable section

theorem prefix_lower_normalized {r θ : Fin 14→ℝ} (P : Rays r θ) :
    rad 2586 ≤ r 3 ∧ rad 2828 ≤ r 4 ∧ rad 3113 ≤ r 5 := by
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    let f := offset 4 14 0 (by decide)
    apply no8 (vertical_subset (offset_strict 4 14 0 (by decide)) P)
    intro i
    have hi : f i ≤ (3:Fin 14) := by change 0+i.val ≤ 3; omega
    exact (P.ru hi).trans h.le
  · by_contra! h
    let f := offset 5 14 0 (by decide)
    apply no10 (vertical_subset (offset_strict 5 14 0 (by decide)) P)
    intro i
    have hi : f i ≤ (4:Fin 14) := by change 0+i.val ≤ 4; omega
    exact (P.ru hi).trans h.le
  · by_contra! h
    let f := offset 6 14 0 (by decide)
    apply no12 (vertical_subset (offset_strict 6 14 0 (by decide)) P)
    intro i
    have hi : f i ≤ (5:Fin 14) := by change 0+i.val ≤ 5; omega
    exact (P.ru hi).trans h.le

end
end A023393PriorLowSeven

namespace A023393SaturatedFrameRails
open A023393HighestChartCosts A023393CertifiedHighAngles A023393HighestSimpleGates
noncomputable section

structure Chain (a : Nat→ℝ) (h : ℝ) : Prop where
  gap : ∀ i j,j ≤ 6 → i ≤ j → tick (step (j-i)) ≤ a j-a i
  beginGap : h≤ a 0
  endGap : h≤ Real.pi-a 6

private theorem steps_add (a b : Nat) : step a+step b=step (a+b) := by
  simp [step,Nat.cast_add,Int.add_mul]

theorem spare (a : Nat→ℝ) (h : ℝ) (F : Chain a h)
    {l u : Nat} (LU : l ≤ u) (U : u ≤ 6) :
    a u-a l ≤ Real.pi-h-h-tick (step (6-(u-l))) := by
  have A := F.gap 0 l (LU.trans U) (Nat.zero_le _)
  have B := F.gap u 6 (by decide) U
  have K : l+(6-u)=6-(u-l) := by omega
  have X : tick (step l)+tick (step (6-u))=tick (step (6-(u-l))) := by
    rw [←tick_add,steps_add,K]
  simp only [Nat.sub_zero] at A
  exact by linarith only [F.beginGap,F.endGap,A,B,X]

theorem marked_side_length {a : Nat→ℝ} {h : ℝ} (F : Chain a h) :
    a 0 ≤ Real.pi-tick (step 6)-h ∧ Real.pi-a 6 ≤ Real.pi-tick (step 6)-h := by
  have B := F.gap 0 6 (by decide) (by decide)
  constructor
  · linarith only [B,F.endGap]
  · linarith only [B,F.beginGap]

private theorem ordinary_scalar :
    Real.pi < tick (step 6)+tick 114006+tick 125000 := by
  simp only [←tick_add,←tick_pi]
  exact tick_strict (by decide +kernel)

theorem must_use_ordinary_slot {a : Nat→ℝ} {h x : ℝ}
    (F : Chain a h) (hh : tick 114006 ≤ h)
    (hl : tick 125000 ≤ x) (hr : tick 125000 ≤ Real.pi-x) :
    ∃ i : Fin 6,a i.val≤ x ∧ x≤ a (i.val+1) := by
  have H := marked_side_length F
  have L : a 0 ≤ x := by linarith only [H.1,hl,hh,ordinary_scalar]
  have R : x ≤ a 6 := by linarith only [H.2,hr,hh,ordinary_scalar]
  exact A023393OrdinarySlot.bracket (a:=fun i => a i.val) L R

private theorem one_slot_scalar :
    Real.pi < tick 114006+tick 114006+tick (step 5)+tick 200000 := by
  simp only [←tick_add,←tick_pi]
  exact tick_strict (by decide +kernel)

theorem two_cannot_share {a : Nat→ℝ} {h x y : ℝ} (F : Chain a h)
    (hh : tick 114006 ≤ h) {i : Nat} (hi : i < 6)
    (L : a i≤ x) (U : y≤ a (i+1)) (D : tick 200000 ≤ y-x) : False := by
  have X := spare a h F (Nat.le_succ i) (Nat.succ_le_iff.mpr hi)
  have H : 6-(i+1-i)=5 := by omega
  rw [H] at X
  linarith only [X,L,U,D,hh,one_slot_scalar]

private theorem triple_scalar :
    Real.pi < tick 114006+tick 114006+tick (step 3)+tick 200000+tick 200000 := by
  simp only [←tick_add,←tick_pi]
  exact tick_strict (by decide +kernel)

theorem no_three_consecutive {a : Nat→ℝ} {h x y z : ℝ} (F : Chain a h)
    (hh : tick 114006 ≤ h) {i : Nat} (hi : i+3 ≤ 6)
    (L : a i≤ x) (U : z≤ a (i+3))
    (D : tick 200000 ≤ y-x) (E : tick 200000 ≤ z-y) : False := by
  have X := spare a h F (show i ≤ i+3 by omega) hi
  have H : 6-(i+3-i)=3 := by omega
  rw [H] at X
  linarith only [X,L,U,D,E,hh,triple_scalar]

def marks (i : Fin 3) : Int := if i=0 then 114006 else if i=1 then 115997 else 116333
def capRay (i : Fin 3) : Int := if i=0 then 66421 else if i=1 then 64409 else 64064

theorem cap_scalar (i : Fin 3) :
    Real.pi < tick (marks i)+tick (marks i)+tick (step 5)+tick (capRay i)+tick (capRay i) := by
  simp only [←tick_add,←tick_pi]
  have H : ∀ k : Fin 3,(1000000:Int) < marks k+marks k+step 5+capRay k+capRay k := by
    decide +kernel
  exact tick_strict (H i)

theorem cap_ray_cannot_fit {a : Nat→ℝ} {h x : ℝ} (F : Chain a h)
    (band : Fin 3) (Hh : tick (marks band)≤ h) {k : Nat} (K : k < 6)
    (L : tick (capRay band)≤ x-a k) (R : tick (capRay band)≤ a (k+1)-x) : False := by
  have X := spare a h F (show k ≤ k+1 by omega) K
  have E : 6-(k+1-k)=5 := by omega
  rw [E] at X
  linarith only [X,L,R,Hh,cap_scalar band]

end
end A023393SaturatedFrameRails

namespace A023393ActualOuterChain
open A023393HighestChartCosts A023393CertifiedHighAngles A023393M5 A023393AngleTick6
open A023393ProjectiveNormalize A023393SaturatedFrameRails
open A023393PriorProjectionSmall
noncomputable section
open Set

def outerIndex (i : Fin 7) : Fin 14 := ⟨7+i.val,by have h:=i.isLt; omega⟩
def innerIndex (i : Fin 8) : Fin 14 := ⟨i.val,by have h:=i.isLt; omega⟩

theorem outer_index_inj : Function.Injective outerIndex := by
  intro i j h
  apply Fin.ext
  have T := congrArg Fin.val h
  change 7+i.val=7+j.val at T
  omega

def θrotate (θ : Fin 14→ℝ) (i : Fin 14) : ℝ :=
  rotate (θ 6) (θ i)

theorem rotate_rays {r θ : Fin 14→ℝ} (P : Rays r θ) : Rays r (θrotate θ) := by
  refine ⟨P.ru,P.unit,fun i => rotate_range (P.angle 6) (P.angle i),?_⟩
  intro i j h
  exact keep_signed (P.pair i j h) (rotate_cos (θ 6) (θ i) (θ j))

def θreflect (θ : Fin 14→ℝ) (i : Fin 14) : ℝ := reflect (θ i)

theorem reflect_rays {r θ : Fin 14→ℝ} (P : Rays r θ) : Rays r (θreflect θ) := by
  refine ⟨P.ru,P.unit,fun i => reflect_range (P.angle i),?_⟩
  intro i j h
  exact keep_signed (P.pair i j h) (reflect_cos (θ i) (θ j))

def smallLog (r : Fin 14→ℝ) (i : Fin 8) : ℝ := Real.log (r (innerIndex i))
def projectPhase (θ : Fin 14→ℝ) (i : Fin 8) : ℝ := θ (innerIndex i)
def sortedOuter (θ : Fin 14→ℝ) (e : Fin 7 ≃ Fin 7) (i : Fin 7) : ℝ := θ (outerIndex (e i))

theorem real_radius_from_log {r θ : Fin 14→ℝ} (P : Rays r θ) (i : Fin 8) :
    Real.exp (smallLog r i)=r (innerIndex i) :=
  Real.exp_log ((by norm_num : (0:ℝ) < 1).trans_le (P.unit (innerIndex i)))

theorem all_cuts_signed {r θ : Fin 14→ℝ} (P : Rays r θ)
    (outerRadius : ∀ i : Fin 14,7 ≤ i → r i=rad 5013) (e : Fin 7 ≃ Fin 7) :
    A023393UniformRealWeightBridge.AllOuterSigned (smallLog r) (projectPhase θ) (sortedOuter θ e) := by
  refine ⟨⟨?_,fun i => P.angle (innerIndex i),?_⟩,fun k => P.angle (outerIndex (e k)),?_⟩
  · intro i j H
    have H' : innerIndex i ≤ innerIndex j := H
    simpa only [real_radius_from_log P] using P.ru H'
  · intro i j h
    have E : innerIndex i ≠ innerIndex j := by
      intro Q
      apply h
      apply Fin.ext
      exact congrArg (fun u : Fin 14 => u.val) Q
    simpa only [real_radius_from_log P,projectPhase,A023393AngleTick6.D,A023393PriorAngleTick6.D] using
      P.pair (innerIndex i) (innerIndex j) E
  · intro i hi j
    have hI : i.val < 7 := by
      have H := i.isLt
      by_contra! G
      exact hi (Fin.ext (by change i.val=7; omega))
    have O : (7:Fin 14)≤ outerIndex (e j) := by change 7 ≤ 7+(e j).val; omega
    have E : innerIndex i ≠ outerIndex (e j) := by
      intro N
      have V := congrArg Fin.val N
      change i.val=7+(e j).val at V
      omega
    have R : r (outerIndex (e j))=r (innerIndex 7) :=
      (outerRadius _ O).trans (outerRadius _ (by decide)).symm
    simpa only [real_radius_from_log P,sortedOuter,projectPhase,R,A023393AngleTick6.D,
      A023393PriorAngleTick6.D] using P.pair (innerIndex i) (outerIndex (e j)) E

def railTick : TickTable := .node ⟨3195,5013,66421⟩ (.node ⟨3181,5013,64064⟩ (.node ⟨2193,3796,125000⟩ (.node ⟨2193,3195,200000⟩ .empty .empty) (.node ⟨3113,3796,160000⟩ .empty .empty)) (.node ⟨3195,3195,200000⟩ (.node ⟨3183,5013,64409⟩ .empty .empty) (.node ⟨3195,3796,125000⟩ .empty .empty))) (.node ⟨3796,3796,160000⟩ (.node ⟨3785,5013,115997⟩ (.node ⟨3740,5013,114006⟩ .empty .empty) (.node ⟨3793,5013,116333⟩ .empty .empty)) (.node ⟨5013,5013,127850⟩ (.node ⟨3796,5013,116458⟩ .empty .empty) .empty))

theorem scalar_rails_ok : tableOK railTick=true := by decide +kernel

theorem cut_distance {r θ : Fin 14→ℝ} (P : Rays r θ)
    (outerRadius : ∀ i : Fin 14,7 ≤ i → r i=rad 5013)
    {i j : Fin 14} (I : 7 ≤ i) (J : 7 ≤ j) (E : i ≠ j) (H : θ i ≤ θ j) :
    tick 127850 ≤ θ j-θ i := by
  have R := P.pair i j E
  rw [outerRadius i I,outerRadius j J] at R
  have A := P.angle i
  have B := P.angle j
  exact (flat_gap (L:=5013) (U:=5013) (H:=5013) (k:=127850) scalar_rails_ok
    (by norm_num [rad]) (le_rfl) ⟨le_rfl,le_rfl⟩ (le_rfl)
    ⟨sub_nonneg.mpr H,by linarith only [A.1,B.2]⟩ R (by decide +kernel) (by decide +kernel)).1

theorem span_from_steps (a : Nat→ℝ) (A : ∀ i < 6,tick (step 1)≤ a (i+1)-a i)
    {i j : Nat} (H : i ≤ j) (J : j ≤ 6) : tick (step (j-i))≤ a j-a i := by
  induction j generalizing i with
  | zero =>
    have I : i=0 := Nat.le_zero.mp H
    subst i
    simp [step,tick_zero]
  | succ j ih =>
    by_cases E : i=j+1
    · subst i
      simp [step,tick_zero]
    · have I : i ≤ j := by omega
      have q := ih I (by omega)
      have p := A j (by omega)
      have hNat : j+1-i=(j-i)+1 := by omega
      have E' : tick (step (j+1-i))=tick (step (j-i))+tick (step 1) := by
        rw [hNat,←tick_add]
        have B : step (j-i)+step 1=step (j-i+1) := by
          simp [step,Nat.cast_add,Int.add_mul]
        exact congrArg tick B.symm
      rw [E']
      linarith only [q,p]

end
end A023393ActualOuterChain

namespace A023393ActualOuterChain
open A023393HighestChartCosts A023393CertifiedHighAngles A023393M5 A023393AngleTick6
open A023393SaturatedFrameRails A023393PriorProjectionSmall
noncomputable section
open Set

def bandLo (i : Fin 3) : Nat := if i=0 then 3740 else if i=1 then 3785 else 3793
def bandHi (i : Fin 3) : Nat := if i=0 then 3785 else if i=1 then 3793 else 3796
def radius5Cap (i : Fin 3) : Nat := if i=0 then 3195 else if i=1 then 3183 else 3181
def hk (i : Fin 3) : Nat := if i=0 then 114006 else if i=1 then 115997 else 116333
def qk (i : Fin 3) : Nat := if i=0 then 66421 else if i=1 then 64409 else 64064

private theorem band_h_rows : ∀ i : Fin 3,
    hk i ≤ look railTick (min (bandLo i) 5013) (max (bandLo i) 5013) ∧
    hk i ≤ look railTick (min (min (bandHi i) 5013) 5013) (max (min (bandHi i) 5013) 5013) := by
  decide +kernel
private theorem band_q_rows : ∀ i : Fin 3,
    qk i ≤ look railTick (min (radius5Cap i) 5013) (max (radius5Cap i) 5013) ∧
    qk i ≤ look railTick (min (min 3796 5013) 5013) (max (min 3796 5013) 5013) := by
  decide +kernel
private theorem h_id : ∀ i : Fin 3,(hk i:Int)=marks i := by decide +kernel
private theorem q_id : ∀ i : Fin 3,(qk i:Int)=capRay i := by decide +kernel
private theorem h_min : ∀ i : Fin 3,(114006:Int) ≤ marks i := by decide +kernel

theorem mark_cut_distance {r θ : Fin 14→ℝ} (P : Rays r θ)
    (outerRadius : ∀ i : Fin 14,7 ≤ i → r i=rad 5013) (anchor : θ 6=0)
    (b : Fin 3) (rb : rad (bandLo b) ≤ r 6 ∧ r 6 ≤ rad (bandHi b))
    {j : Fin 14} (J : 7 ≤ j) :
    tick (marks b) ≤ θ j ∧ tick (marks b) ≤ Real.pi-θ j := by
  have E : (6:Fin 14) ≠ j := by
    intro N
    have V := congrArg Fin.val N
    change 6=j.val at V
    have h : 7 ≤ j.val := J
    omega
  have R := P.pair 6 j E
  have OR := outerRadius j J
  rw [OR,anchor,sub_zero] at R
  rw [←h_id b]
  exact flat_gap scalar_rails_ok (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (P.unit 6))
    (by simpa only [OR] using P.ru ((show (6:Fin 14) ≤ 7 by decide).trans J))
    rb (le_rfl) (P.angle j) R (band_h_rows b).1 (band_h_rows b).2

theorem sorted_phase_chain {r θ : Fin 14→ℝ} (P : Rays r θ)
    (outerRadius : ∀ i : Fin 14,7 ≤ i → r i=rad 5013) (anchor : θ 6=0)
    (b : Fin 3) (rb : rad (bandLo b) ≤ r 6 ∧ r 6 ≤ rad (bandHi b)) :
    ∃ e : Fin 7 ≃ Fin 7,
      Monotone (sortedOuter θ e) ∧ Chain (A023393UniformRealWeightBridge.cut (sortedOuter θ e)) (tick (marks b)) := by
  obtain ⟨e,S⟩ := A023393Assignment.sorted_enumeration (fun i : Fin 7 => θ (outerIndex i)) 7 (by simp)
  let a := sortedOuter θ e
  have O : Monotone a := S
  let A := A023393UniformRealWeightBridge.cut a
  have orderedGap (i : Nat) (hi : i < 6) : tick (step 1)≤ A (i+1)-A i := by
    let l : Fin 7 := ⟨i,by omega⟩
    let u : Fin 7 := ⟨i+1,by omega⟩
    have L : 7 ≤ outerIndex (e l) := by change 7 ≤ 7+(e l).val; omega
    have U : 7 ≤ outerIndex (e u) := by change 7 ≤ 7+(e u).val; omega
    have Lne : l ≠ u := by
      intro h
      have q := congrArg Fin.val h
      change i=i+1 at q
      omega
    have R := cut_distance P outerRadius L U (fun h => Lne (e.injective (outer_index_inj h)))
      (O (show l ≤ u from Nat.le_succ i))
    change tick 127850 ≤ a u-a l at R
    have B₀ : A i=a l := A023393UniformRealWeightBridge.cut_value a (by omega)
    have B₁ : A (i+1)=a u := A023393UniformRealWeightBridge.cut_value a (by omega)
    have S₁ : step 1=127850 := by decide +kernel
    rw [B₀,B₁,S₁]
    exact R
  have Ol : 7 ≤ outerIndex (e 0) := by change 7 ≤ 7+(e 0).val; omega
  have Or : 7 ≤ outerIndex (e 6) := by change 7 ≤ 7+(e 6).val; omega
  exact ⟨e,O,⟨fun i j hj hi => span_from_steps A orderedGap hi hj,
    (mark_cut_distance P outerRadius anchor b rb Ol).1,
    (mark_cut_distance P outerRadius anchor b rb Or).2⟩⟩

theorem fifth_radius_in_ordinary {r θ : Fin 14→ℝ} (P : Rays r θ)
    (anchor : θ 6=0) (h5 : rad 3113 ≤ r 5) (h6 : r 6 ≤ rad 3796)
    (a : Nat→ℝ) {h : ℝ} (F : Chain a h) (H : tick 114006 ≤ h) :
    ∃ i : Fin 6,a i.val ≤ θ 5 ∧ θ 5 ≤ a (i.val+1) := by
  have O : r 5 ≤ r 6 := P.ru (by decide)
  have B := P.pair 5 6 (by decide)
  rw [anchor,zero_sub,Real.cos_neg] at B
  have G := flat_gap (L:=3113) (U:=3796) (H:=3796) (k:=160000) scalar_rails_ok
    ((by norm_num : (0:ℝ) < 1).trans_le (P.unit 5)) O ⟨h5,O.trans h6⟩ h6 (P.angle 5)
    B (by decide +kernel) (by decide +kernel)
  have Q : tick 125000 ≤ tick 160000 := tick_mono (by decide)
  exact must_use_ordinary_slot F H (Q.trans G.1) (Q.trans G.2)

theorem fifth_radius_cap {r θ : Fin 14→ℝ} (P : Rays r θ)
    (outerRadius : ∀ i : Fin 14,7 ≤ i → r i=rad 5013) (anchor : θ 6=0)
    (b : Fin 3) (B : rad (bandLo b) ≤ r 6 ∧ r 6 ≤ rad (bandHi b))
    (h5 : rad 3113 ≤ r 5) : r 5 < rad (radius5Cap b) := by
  by_contra! bad
  obtain ⟨e,_,F⟩ := sorted_phase_chain P outerRadius anchor b B
  let a := sortedOuter θ e
  let A := A023393UniformRealWeightBridge.cut a
  have r6U : r 6 ≤ rad 3796 := B.2.trans (by
    have V : ∀ i : Fin 3,bandHi i ≤ 3796 := by decide +kernel
    have H : bandHi b ≤ 3796 := V b
    unfold rad
    exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 1000)).mpr (by exact_mod_cast H))
  have hMin : tick 114006 ≤ tick (marks b) := tick_mono (h_min b)
  obtain ⟨i,IL,IR⟩ := fifth_radius_in_ordinary P anchor h5 r6U A F hMin
  let j := outerIndex (e i.castSucc)
  let k := outerIndex (e i.succ)
  have j7 : (7:Fin 14) ≤ j := by change 7 ≤ 7+(e i.castSucc).val; omega
  have k7 : (7:Fin 14) ≤ k := by change 7 ≤ 7+(e i.succ).val; omega
  have spoke (c : Fin 14) (hc : 7 ≤ c) {d : ℝ}
      (range : 0 ≤ d ∧ d ≤ Real.pi)
      (signed : 4 ≤ D (r 5) (r c) (Real.cos d) ∧ 4 ≤ D (r 5) (r c) (-Real.cos d)) :
      tick (capRay b) ≤ d := by
    have OR := outerRadius c hc
    have O : r 5 ≤ rad 5013 := by
      simpa only [OR] using P.ru ((show (5:Fin 14) ≤ 7 by decide).trans hc)
    rw [OR] at signed
    rw [←q_id b]
    exact (flat_gap scalar_rails_ok ((by norm_num : (0:ℝ) < 1).trans_le (P.unit 5))
      O ⟨bad,(P.ru (by decide : (5:Fin 14) ≤ 6)).trans r6U⟩ (le_rfl)
      range signed (band_q_rows b).1 (band_q_rows b).2).1
  have prove_ne (c : Fin 14) (hc : 7 ≤ c) : (5:Fin 14) ≠ c := by
    intro H
    rw [←H] at hc
    exact (by decide : ¬(7:Fin 14) ≤ 5) hc
  have E₀ : A i.val=θ j := A023393UniformRealWeightBridge.cut_value a (by omega)
  have E₁ : A (i.val+1)=θ k := A023393UniformRealWeightBridge.cut_value a (by omega)
  have ML := P.pair 5 j (prove_ne j j7)
  have MR := P.pair 5 k (prove_ne k k7)
  have ML' : 4 ≤ D (r 5) (r j) (Real.cos (θ 5-θ j)) ∧
      4 ≤ D (r 5) (r j) (-Real.cos (θ 5-θ j)) := by
    rwa [show θ 5-θ j=-(θ j-θ 5) by ring,Real.cos_neg]
  have L := spoke j j7 (d:=θ 5-θ j) ⟨by linarith only [IL,E₀],by linarith only [(P.angle j).1,(P.angle 5).2]⟩ ML'
  have R := spoke k k7 (d:=θ k-θ 5) ⟨by linarith only [IR,E₁],by linarith only [(P.angle 5).1,(P.angle k).2]⟩ MR
  refine cap_ray_cannot_fit (a:=A) (x:=θ 5) F b le_rfl i.isLt ?_ ?_
  · rw [E₀]
    exact L
  · rw [E₁]
    exact R

end
end A023393ActualOuterChain

namespace A023393FurtherPrefixRailAngles
open scoped BigOperators
noncomputable section

def chargeSix (normal marked : ℝ) (i : Fin 6) : ℝ :=
  if i=5 then marked-normal/2 else normal/2

def capSix (normal marked : ℝ) (i j : Fin 6) : ℝ :=
  if i=5 ∨ j=5 then marked else normal

theorem no_six_with_one_mark (θ : Fin 6→ℝ) (normal marked : ℝ)
    (G : ∀ i j,i ≠ j → θ i≤ θ j →
      capSix normal marked i j ≤ θ j-θ i ∧
      capSix normal marked i j ≤ Real.pi-(θ j-θ i))
    (large : Real.pi < 4*normal+2*marked) : False := by
  let q := chargeSix normal marked
  have fit (i j : Fin 6) (h : i ≠ j) : q i+q j ≤ capSix normal marked i j := by
    by_cases I : i=5
    · have J : j ≠ 5 := fun E => h (I.trans E.symm)
      simp only [q,chargeSix,capSix,I,J,if_true,if_false,true_or]
      linarith
    · by_cases J : j=5
      · simp only [q,chargeSix,capSix,I,J,if_true,if_false,false_or]
        linarith
      · simp only [q,chargeSix,capSix,I,J,if_false,false_or]
        linarith
  have Q := A023393Assignment.circular_assignment (n:=4) θ Real.pi q q (fun i j h o =>
    ⟨(fit i j h).trans (G i j h o).1,(by rw [add_comm]; exact (fit i j h).trans (G i j h o).2)⟩)
  have T : (∑ i : Fin 6, q i)+(∑ i : Fin 6, q i)=4*normal+2*marked := by
    simp [Fin.sum_univ_succ,q,chargeSix]
    ring
  exact (not_le_of_gt large) (T ▸ Q)

end
end A023393FurtherPrefixRailAngles

namespace A023393HighestPrefixRails
open A023393PriorProjectionSmall
open A023393M5 A023393CertifiedHighAngles A023393HighestSimpleGates A023393ActualOuterChain
open A023393FurtherPrefixRailAngles
noncomputable section

def nCost (i : Fin 3) : Nat := if i=0 then 202660 else if i=1 then 203451 else 203583
def mCost (i : Fin 3) : Nat := if i=0 then 95977 else if i=1 then 93740 else 92888

def sixChart (b : Fin 3) : Chart 6 :=
  ⟨fun i => if i=5 then bandLo b else 1960,
    fun i => if i=5 then bandHi b else radius5Cap b,
    Fin.val, fun i j => if i=5 ∨ j=5 then mCost b else nCost b⟩

private theorem six_matrix : ∀ b : Fin 3, MatrixOK (sixChart b) := by
  unfold MatrixOK
  decide +kernel

private theorem six_value : ∀ (b : Fin 3) (i j : Fin 6),
    ((sixChart b).W i.val j.val:Int)=(if i=5 ∨ j=5 then (mCost b:Int) else (nCost b:Int)) := by
  decide +kernel

private theorem six_large (b : Fin 3) : Real.pi < 4*tick (nCost b:Int)+2*tick (mCost b:Int) := by
  have Q : ∀ b : Fin 3,(1000000:Int) < 4*(nCost b:Int)+2*(mCost b:Int) := by decide +kernel
  have X := tick_strict (Q b)
  have E : tick (4*(nCost b:Int)+2*(mCost b:Int))=4*tick (nCost b:Int)+2*tick (mCost b:Int) := by
    simp [tick]
    ring
  rw [tick_pi,E] at X
  exact X

private theorem tick_nat (k : Nat) : tick (k:Int)=(k:ℝ)*Real.pi/1000000 := by
  simp only [tick,Int.cast_natCast]
  ring

theorem first_low_upper {r θ : Fin 14→ℝ} (P : Rays r θ) (b : Fin 3)
    (h6 : rad (bandLo b) ≤ r 6 ∧ r 6 ≤ rad (bandHi b))
    (h5 : r 5 ≤ rad (radius5Cap b)) : r 1 < rad 1960 := by
  by_contra! H
  let f := offset 6 14 1 (by decide)
  let x := r ∘ f
  let t := θ ∘ f
  have A : Rays x t := vertical_subset (offset_strict 6 14 1 (by decide)) P
  have I : In (sixChart b) x := by
    intro i
    by_cases E : i=5
    · subst i
      exact h6
    · have J : i.val < 5 := by
        have K := i.isLt
        by_contra! X
        exact E (Fin.ext (by change i.val=5; omega))
      have L : (1:Fin 14) ≤ f i := by change 1 ≤ 1+i.val; omega
      have U : f i≤ (5:Fin 14) := by change 1+i.val ≤ 5; omega
      change A023393PriorM5.rad (if i=5 then bandLo b else 1960) ≤ x i ∧
        x i ≤ A023393PriorM5.rad (if i=5 then bandHi b else radius5Cap b)
      simp only [if_neg E]
      exact ⟨H.trans (P.ru L),(P.ru U).trans h5⟩
  apply no_six_with_one_mark t _ _ _ (six_large b)
  intro i j D H
  have X : 0 ≤ t j-t i ∧ t j-t i ≤ Real.pi := ⟨sub_nonneg.mpr H,
    by linarith only [(A.angle i).1,(A.angle j).2]⟩
  have G := gapAny (sixChart b) (six_matrix b) A I i j D X (A.pair i j D)
  let k := (sixChart b).W i.val j.val
  have E : capSix (tick (nCost b:Int)) (tick (mCost b:Int)) i j=tick (k:Int) := by
    change _ = tick (((sixChart b).W i.val j.val:Nat):Int)
    rw [six_value]
    unfold capSix
    split_ifs <;> rfl
  have G' : (k:ℝ)*Real.pi/1000000 ≤ t j-t i ∧
      t j-t i ≤ Real.pi-(k:ℝ)*Real.pi/1000000 := G
  rw [E,tick_nat]
  exact ⟨G'.1,by linarith only [G'.2]⟩

def fourW (i j : Nat) : Nat :=
  if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then 340844
  else if i=0 ∨ j=0 then 230898
  else if i=1 ∨ j=1 then 269160
  else 247811

def fourChart : Chart 4 := A023393PriorProjectionSmall.fromTables
  4 [1000,1414,2193,2193] [1960,1960,2635,2635] [0,1,2,3] fourW

private theorem four_matrix : MatrixOK fourChart := by
  unfold MatrixOK
  decide +kernel

private theorem four_value : ∀ (i j : Fin 4),
    (fourChart.W (fourChart.tag i) (fourChart.tag j):Int)=fourRequired i j := by decide +kernel

theorem first_low_lower {r θ : Fin 14→ℝ} (P : Rays r θ) : rad 1414 ≤ r 1 := by
  by_contra! H
  exact two_small_absurd P (i:=0) (j:=1) (by decide)
    ((P.ru (by decide : (0:Fin 14) ≤ 1)).trans H.le) H.le (by norm_num [rad])

theorem third_index_tight {r θ : Fin 14→ℝ} (P : Rays r θ)
    (h1 : r 1 ≤ rad 1960) (h2 : rad 2193 ≤ r 2) : rad 2635 ≤ r 3 := by
  by_contra! H
  let f := offset 4 14 0 (by decide)
  let x := r ∘ f
  let t := θ ∘ f
  have A : Rays x t := vertical_subset (offset_strict 4 14 0 (by decide)) P
  have I : In fourChart x := by
    intro i
    fin_cases i
    · change rad 1000 ≤ r 0 ∧ r 0 ≤ rad 1960
      have E : rad 1000 = 1 := by norm_num [rad]
      rw [E]
      exact ⟨P.unit 0,(P.ru (by decide : (0:Fin 14) ≤ 1)).trans h1⟩
    · exact ⟨first_low_lower P,h1⟩
    · exact ⟨h2,(P.ru (by decide : (2:Fin 14) ≤ 3)).trans H.le⟩
    · exact ⟨h2.trans (P.ru (by decide : (2:Fin 14) ≤ 3)),H.le⟩
  apply four_radius3_gate t
  intro i j D O
  have B : 0 ≤ t j-t i ∧ t j-t i ≤ Real.pi := ⟨sub_nonneg.mpr O,
    by linarith only [(A.angle i).1,(A.angle j).2]⟩
  have G := gapAny fourChart four_matrix A I i j D B (A.pair i j D)
  rw [←four_value i j,tick_nat]
  exact ⟨G.1,by linarith only [G.2]⟩

end
end A023393HighestPrefixRails

namespace A023393OrdinaryHighActualArcs
open A023393PriorProjectionSmall A023393M5 A023393CertifiedHighAngles
open A023393ActualOuterChain A023393ProjectiveNormalize
noncomputable section

def ordinaryIndex (i : Fin 4) : Fin 14 := offset 4 14 2 (by decide) i

theorem ordinary_index_inj : Function.Injective ordinaryIndex :=
  (offset_strict 4 14 2 (by decide)).injective

theorem ordinary_index_range (i : Fin 4) :
    (2:Fin 14) ≤ ordinaryIndex i ∧ ordinaryIndex i ≤ 5 := by
  change 2 ≤ 2+i.val ∧ 2+i.val ≤ 5
  have I := i.isLt
  omega

theorem ordinary_radial {r θ : Fin 14→ℝ} (P : Rays r θ) {i : Fin 14}
    (I : 2 ≤ i) (J : i ≤ 5) (L : rad 2193 ≤ r 2) (U : r 5 ≤ rad 3195) :
    rad 2193 ≤ r i ∧ r i ≤ rad 3195 :=
  ⟨L.trans (P.ru I),(P.ru J).trans U⟩

private theorem abs_cos (u : ℝ) : Real.cos |u| = Real.cos u := by
  by_cases H : 0 ≤ u
  · rw [abs_of_nonneg H]
  · rw [abs_of_nonpos (le_of_lt (lt_of_not_ge H)),Real.cos_neg]

theorem high_high_abs {r θ : Fin 14→ℝ} (P : Rays r θ)
    (L : rad 2193 ≤ r 2) (U : r 5 ≤ rad 3195)
    {i j : Fin 14} (I : 2 ≤ i) (I' : i ≤ 5) (J : 2 ≤ j) (J' : j ≤ 5) (D : i ≠ j) :
    tick 200000 ≤ |θ j-θ i| ∧ tick 200000 ≤ Real.pi-|θ j-θ i| := by
  let δ := |θ j-θ i|
  have Q : 0 ≤ δ ∧ δ ≤ Real.pi := ⟨abs_nonneg _,abs_le.mpr
    ⟨by linarith only [(P.angle j).1,(P.angle i).2],
      by linarith only [(P.angle i).1,(P.angle j).2]⟩⟩
  have T := P.pair i j D
  have CE : Real.cos δ=Real.cos (θ j-θ i) := abs_cos _
  rw [←CE] at T
  have Xi := ordinary_radial P I I' L U
  have Xj := ordinary_radial P J J' L U
  by_cases O : i ≤ j
  · exact flat_gap (L:=2193) (U:=3195) (H:=3195) (k:=200000) scalar_rails_ok
      ((by norm_num : (0:ℝ) < 1).trans_le (P.unit i)) (P.ru O) Xi Xj.2 Q T
      (by decide +kernel) (by decide +kernel)
  · have T' : 4 ≤ A023393PriorAngleTick6.D (r j) (r i) (Real.cos δ) ∧
        4 ≤ A023393PriorAngleTick6.D (r j) (r i) (-Real.cos δ) := by
      exact ⟨by rw [smallD_sym (r j) (r i) (Real.cos δ)]; exact T.1,
        by rw [smallD_sym (r j) (r i) (-Real.cos δ)]; exact T.2⟩
    exact flat_gap (L:=2193) (U:=3195) (H:=3195) (k:=200000) scalar_rails_ok
      ((by norm_num : (0:ℝ) < 1).trans_le (P.unit j)) (P.ru (le_of_not_ge O)) Xj Xi.2 Q T'
      (by decide +kernel) (by decide +kernel)

theorem ordinary_mark_distance {r θ : Fin 14→ℝ} (P : Rays r θ)
    (anchor : θ 6=0) (L : rad 2193 ≤ r 2) (U : r 5 ≤ rad 3195) (H : r 6 ≤ rad 3796)
    {i : Fin 14} (I : 2 ≤ i) (J : i ≤ 5) :
    tick 125000 ≤ θ i ∧ tick 125000 ≤ Real.pi-θ i := by
  have K : i < (6:Fin 14) := J.trans_lt (by decide)
  have B := P.pair i 6 K.ne
  rw [anchor,zero_sub,Real.cos_neg] at B
  exact flat_gap (L:=2193) (U:=3195) (H:=3796) (k:=125000) scalar_rails_ok
    ((by norm_num : (0:ℝ) < 1).trans_le (P.unit i)) (P.ru K.le)
    (ordinary_radial P I J L U) H (P.angle i) B (by decide +kernel) (by decide +kernel)

theorem normalize_ordinaries {r θ : Fin 14→ℝ} (P : Rays r θ)
    (L : rad 2193 ≤ r 2) (U : r 5 ≤ rad 3195) (H : r 6 ≤ rad 3796) :
    ∃ φ : Fin 14→ℝ, Rays r φ ∧ φ 6=0 ∧ φ 2 < φ 5 := by
  let ψ := θrotate θ
  have Q : Rays r ψ := rotate_rays P
  have ψ0 : ψ 6=0 := rotate_anchor (θ 6)
  have Hp : 0 < tick 125000 := by
    rw [←tick_zero]
    exact A023393HighestSimpleGates.tick_strict (by decide +kernel)
  have Kp : 0 < tick 200000 := by
    rw [←tick_zero]
    exact A023393HighestSimpleGates.tick_strict (by decide +kernel)
  have P₂ : 0 < ψ 2 := Hp.trans_le (ordinary_mark_distance Q ψ0 L U H (i:=2) (by decide) (by decide)).1
  have P₅ : 0 < ψ 5 := Hp.trans_le (ordinary_mark_distance Q ψ0 L U H (i:=5) (by decide) (by decide)).1
  by_cases E : ψ 2 < ψ 5
  · exact ⟨ψ,Q,ψ0,E⟩
  · have G := (high_high_abs Q L U
        (i:=2) (j:=5) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have N : ψ 5 ≠ ψ 2 := by
      intro EQ
      rw [EQ,sub_self,abs_zero] at G
      exact (not_le_of_gt Kp) G
    have O : ψ 5 < ψ 2 := lt_of_le_of_ne (le_of_not_gt E) N
    refine ⟨θreflect ψ,reflect_rays Q,?_,?_⟩
    · change reflect (ψ 6)=0
      rw [ψ0,reflect_anchor]
    · change reflect (ψ 2) < reflect (ψ 5)
      have E₂ : reflect (ψ 2)=Real.pi-ψ 2 := if_neg P₂.ne'
      have E₅ : reflect (ψ 5)=Real.pi-ψ 5 := if_neg P₅.ne'
      rw [E₂,E₅]
      exact sub_lt_sub_left O Real.pi

end
end A023393OrdinaryHighActualArcs

namespace A023393OrdinaryShapeExtraction
open A023393PriorProjectionSmall A023393M5 A023393CertifiedHighAngles
open A023393ActualOuterChain A023393SaturatedFrameRails A023393OrdinaryHighActualArcs
open A023393UniformRealWeightBridge
noncomputable section

structure FourSlots (a : Fin 7→ℝ) (t : Fin 4→ℝ) where
  order : Fin 4 ≃ Fin 4
  slots : Fin 4→Fin 6
  phaseOrder : Monotone (t ∘ order)
  slotOrder : StrictMono slots
  bounds : ∀ i,a (slots i).castSucc ≤ t (order i) ∧ t (order i) ≤ a (slots i).succ
  noTriple : ∀ i j k,i < j → j < k →
    (slots j).val ≠ (slots i).val+1 ∨ (slots k).val ≠ (slots j).val+1

theorem find_slots {r θ : Fin 14→ℝ} (P : Rays r θ) (anchor : θ 6=0)
    {a : Fin 7→ℝ} (A : Monotone a) {h : ℝ} (F : Chain (cut a) h) (H : tick 114006 ≤ h)
    (r2 : rad 2193 ≤ r 2) (r5 : r 5 ≤ rad 3195) (r6 : r 6 ≤ rad 3796) :
    Nonempty (FourSlots a (θ ∘ ordinaryIndex)) := by
  let t := θ ∘ ordinaryIndex
  obtain ⟨o,O⟩ := A023393Assignment.sorted_enumeration t 4 (Fintype.card_fin _)
  have W (i : Fin 4) : ∃ p : Fin 6,
      cut a p.val ≤ t (o i) ∧ t (o i) ≤ cut a (p.val+1) := by
    have R := ordinary_index_range (o i)
    have G := ordinary_mark_distance P anchor r2 r5 r6 R.1 R.2
    exact must_use_ordinary_slot F H G.1 G.2
  choose p B using W
  have cutsL (k : Fin 6) : cut a k.val=a k.castSucc :=
    cut_value a (Nat.le_of_lt k.isLt)
  have cutsR (k : Fin 6) : cut a (k.val+1)=a k.succ :=
    cut_value a (Nat.succ_le_iff.mpr k.isLt)
  have BI (i : Fin 4) : a (p i).castSucc ≤ t (o i) ∧ t (o i) ≤ a (p i).succ := by
    simpa only [cutsL,cutsR] using B i
  have G (i j : Fin 4) (D : i < j) : tick 200000 ≤ t (o j)-t (o i) := by
    have I := ordinary_index_range (o i)
    have J := ordinary_index_range (o j)
    have N : ordinaryIndex (o i) ≠ ordinaryIndex (o j) :=
      fun e => D.ne (o.injective (ordinary_index_inj e))
    have U := (high_high_abs P r2 r5 I.1 I.2 J.1 J.2 N).1
    have Q : 0 ≤ θ (ordinaryIndex (o j))-θ (ordinaryIndex (o i)) :=
      sub_nonneg.mpr (O D.le)
    rw [abs_of_nonneg Q] at U
    exact U
  have T : 0 < tick 200000 := by
    rw [←tick_zero]
    exact A023393HighestSimpleGates.tick_strict (by decide +kernel)
  have SP : StrictMono p := by
    intro i j D
    have E : t (o i) < t (o j) := sub_pos.mp (T.trans_le (G i j D))
    have L := A023393OrdinarySlot.slot_increasing A (BI i).1 (BI j).2 E
    refine lt_of_le_of_ne L ?_
    intro Z
    have U : t (o j) ≤ cut a ((p i).val+1) := by rw [Z]; exact (B j).2
    exact two_cannot_share F H (p i).isLt (B i).1 U (G i j D)
  refine ⟨⟨o,p,O,SP,BI,?_⟩⟩
  intro i j k D E
  by_cases J : (p j).val=(p i).val+1
  · right
    intro K
    have C : (p k).val+1=(p i).val+3 := by omega
    have P' : (p i).val+3 ≤ 6 := by
      have S := (p k).isLt
      omega
    have U : t (o k) ≤ cut a ((p i).val+3) := by rw [←C]; exact (B k).2
    exact no_three_consecutive F H P' (B i).1 U (G i j D) (G j k E)
  · exact Or.inl J

theorem exists_adjacent_slots {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) :
    ∃ i j : Fin 4,i ≠ j ∧ (C.slots i).val+1=(C.slots j).val := by
  by_contra H
  have h01 : (C.slots 0).val < (C.slots 1).val := C.slotOrder (by decide : (0:Fin 4) < 1)
  have h12 : (C.slots 1).val < (C.slots 2).val := C.slotOrder (by decide : (1:Fin 4) < 2)
  have h23 : (C.slots 2).val < (C.slots 3).val := C.slotOrder (by decide : (2:Fin 4) < 3)
  have t01 : (C.slots 0).val+1 ≠ (C.slots 1).val := fun E => H ⟨0,1,by decide,E⟩
  have t12 : (C.slots 1).val+1 ≠ (C.slots 2).val := fun E => H ⟨1,2,by decide,E⟩
  have t23 : (C.slots 2).val+1 ≠ (C.slots 3).val := fun E => H ⟨2,3,by decide,E⟩
  have B := (C.slots 3).isLt
  omega

def position (i : Fin 4) : Nat := i.val+1

def item (j : Nat) : Fin 4 := ⟨(j-1)%4,Nat.mod_lt _ (by decide)⟩

theorem item_pos (i : Fin 4) : item (position i)=i := by
  apply Fin.ext
  change (i.val+1-1)%4=i.val
  have H : i.val+1-1=i.val := by omega
  rw [H,Nat.mod_eq_of_lt i.isLt]

def label {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) (i : Nat) : Fin 14 :=
  if i=0 then 6 else if i < 5 then ordinaryIndex (C.order (item i)) else 0

def slot {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) (i : Nat) : Nat :=
  if i=0 then 0 else if i < 5 then (C.slots (item i)).val else 0

theorem label_value {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) {i : Nat}
    (H : 0 < i) (I : i < 5) : label C i=ordinaryIndex (C.order (item i)) := by
  unfold label
  rw [if_neg (ne_of_gt H),if_pos I]

theorem slot_value {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) {i : Nat}
    (H : 0 < i) (I : i < 5) : slot C i=(C.slots (item i)).val := by
  unfold slot
  rw [if_neg (ne_of_gt H),if_pos I]

private theorem position_below_five (i : Fin 4) : position i < 5 := by
  unfold position
  have H := i.isLt
  omega

theorem label_at {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) (i : Fin 4) :
    label C (position i)=ordinaryIndex (C.order i) := by
  have E : 0 < position i := Nat.succ_pos _
  rw [label_value C (i:=position i) E (position_below_five i),item_pos]

theorem slot_at {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) (i : Fin 4) :
    slot C (position i)=(C.slots i).val := by
  have E : 0 < position i := Nat.succ_pos _
  rw [slot_value C (i:=position i) E (position_below_five i),item_pos]

theorem label_distinct_at {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) {i j : Fin 4}
    (N : i ≠ j) : label C (position i) ≠ label C (position j) := by
  rw [label_at C i,label_at C j]
  exact fun h => N (C.order.injective (ordinary_index_inj h))

theorem label_in_four {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) {i : Nat}
    (H : 0 < i) (I : i < 5) : (2:Fin 14) ≤ label C i ∧ label C i < 6 := by
  rw [label_value C H I]
  have Q := ordinary_index_range (C.order (item i))
  exact ⟨Q.1,Q.2.trans_lt (by decide)⟩

end
end A023393OrdinaryShapeExtraction

namespace A023393PhysicalOrdinaryFrame
open A023393PriorProjectionSmall A023393CertifiedHighAngles A023393M5
open A023393ActualOuterChain A023393SaturatedFrameRails A023393OrdinaryHighActualArcs
open A023393OrdinaryShapeExtraction A023393UniformCoreFromOuter A023393UniformRealWeightBridge
noncomputable section

def outIndex (e : Fin 7 ≃ Fin 7) (i : Nat) : Fin 14 :=
  outerIndex (e ⟨i%7,Nat.mod_lt _ (by decide)⟩)

theorem out_saturated (e : Fin 7 ≃ Fin 7) (i : Nat) : (7:Fin 14) ≤ outIndex e i := by
  change 7 ≤ 7+(e ⟨i%7,Nat.mod_lt _ (by decide)⟩).val
  omega

theorem frame_on_true_cuts {r θ : Fin 14→ℝ} (P : Rays r θ) (anchor : θ 6=0)
    (e : Fin 7 ≃ Fin 7) {h : ℝ} (F : Chain (cut (sortedOuter θ e)) h)
    (C : FourSlots (sortedOuter θ e) (θ ∘ ordinaryIndex)) :
    Frame (θ ∘ outIndex e) (θ ∘ label C) (slot C) := by
  refine ⟨F.gap,?_,?_,?_,?_,?_⟩
  · intro i h0 h5
    rw [slot_value C h0 h5]
    exact (C.slots (item i)).isLt
  · intro i h0 h5
    change cut (sortedOuter θ e) (slot C i) ≤ θ (label C i)
    rw [slot_value C h0 h5,label_value C h0 h5]
    rw [cut_value (sortedOuter θ e) (Nat.le_of_lt (C.slots (item i)).isLt)]
    exact (C.bounds (item i)).1
  · intro i h0 h5
    change θ (label C i) ≤ cut (sortedOuter θ e) (slot C i+1)
    rw [slot_value C h0 h5,label_value C h0 h5]
    rw [cut_value (sortedOuter θ e) (Nat.succ_le_iff.mpr (C.slots (item i)).isLt)]
    exact (C.bounds (item i)).2
  · change θ 6 ≤ θ (outIndex e 0)
    rw [anchor]
    exact (P.angle _).1
  · change θ 6 ≤ θ (outIndex e 6)
    rw [anchor]
    exact (P.angle _).1

def finLabel {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) (i : Nat) : Fin 8 :=
  ⟨(label C i).val,by
    by_cases H : i=0
    · subst i
      change 6 < 8
      decide
    · by_cases J : i < 5
      · rw [label_value C (Nat.pos_of_ne_zero H) J]
        have M := (ordinary_index_range (C.order (item i))).2
        change (ordinaryIndex (C.order (item i))).val ≤ 5 at M
        omega
      · unfold label
        rw [if_neg H,if_neg J]
        decide⟩

theorem finLabel_original {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) (i : Nat) :
    innerIndex (finLabel C i)=label C i := Fin.ext rfl

theorem phase_original {θ : Fin 14→ℝ} {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t)
    (i : Nat) : phase (projectPhase θ) (finLabel C) i=θ (label C i) := by
  change θ (innerIndex (finLabel C i))=θ (label C i)
  rw [finLabel_original]

theorem frame_for_refiber {r θ : Fin 14→ℝ} (P : Rays r θ) (anchor : θ 6=0)
    (e : Fin 7 ≃ Fin 7) {h : ℝ} (F : Chain (cut (sortedOuter θ e)) h)
    (C : FourSlots (sortedOuter θ e) (θ ∘ ordinaryIndex)) :
    Frame (cut (sortedOuter θ e)) (phase (projectPhase θ) (finLabel C)) (slot C) := by
  have E : phase (projectPhase θ) (finLabel C)=θ ∘ label C :=
    funext (phase_original C)
  rw [E]
  exact frame_on_true_cuts P anchor e F C

theorem real_high_order {r θ : Fin 14→ℝ} (P : Rays r θ) (anchor : θ 6=0)
    {a : Fin 7→ℝ} (C : FourSlots a (θ ∘ ordinaryIndex)) :
    ∀ i j,i < 5 → j < 5 → i ≤ j →
      phase (projectPhase θ) (finLabel C) i ≤ phase (projectPhase θ) (finLabel C) j := by
  intro i j I J O
  rw [phase_original C i,phase_original C j]
  by_cases E : i=0
  · subst i
    change θ 6 ≤ θ (label C j)
    rw [anchor]
    exact (P.angle _).1
  · have Z : j ≠ 0 := by omega
    have K : item i ≤ item j := by
      change (i-1)%4 ≤ (j-1)%4
      rw [Nat.mod_eq_of_lt (show i-1 < 4 by omega),Nat.mod_eq_of_lt (show j-1 < 4 by omega)]
      omega
    rw [label_value C (Nat.pos_of_ne_zero E) I,label_value C (Nat.pos_of_ne_zero Z) J]
    exact C.phaseOrder K

theorem no_reserved_label {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) {i : Nat} (I : i < 5) :
    finLabel C i ≠ 7 := by
  intro N
  have H := congrArg Fin.val N
  change (label C i).val=7 at H
  by_cases E : i=0
  · subst i
    exact (by decide : (6:Nat) ≠ 7) H
  · have U := (label_in_four C (Nat.pos_of_ne_zero E) I).2
    change (label C i).val < 6 at U
    omega

theorem high_label_distinct {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t)
    {i j : Nat} (I : i < 5) (J : j < 5) (N : i ≠ j) : finLabel C i ≠ finLabel C j := by
  intro Eq
  have V := congrArg innerIndex Eq
  rw [finLabel_original C i,finLabel_original C j] at V
  by_cases E : i=0
  · subst i
    have Q := (label_in_four C (by omega : 0 < j) J).2
    have W : (6:Fin 14)=label C j := V
    rw [←W] at Q
    exact (lt_irrefl _ Q)
  · by_cases Z : j=0
    · subst j
      have Q := (label_in_four C (Nat.pos_of_ne_zero E) I).2
      have W : label C i=(6:Fin 14) := V
      rw [W] at Q
      exact (lt_irrefl _ Q)
    · rw [label_value C (Nat.pos_of_ne_zero E) I,label_value C (Nat.pos_of_ne_zero Z) J] at V
      have G := congrArg Fin.val (C.order.injective (ordinary_index_inj V))
      change (i-1)%4=(j-1)%4 at G
      rw [Nat.mod_eq_of_lt (show i-1 < 4 by omega),Nat.mod_eq_of_lt (show j-1 < 4 by omega)] at G
      omega

theorem high_low_distinct {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t)
    {i j : Nat} (I : i < 5) (J : j < 2) : finLabel C i ≠ lowIndex j := by
  intro Eq
  have E : (label C i).val=j := by
    have H := congrArg Fin.val Eq
    rw [low_value J] at H
    exact H
  by_cases Z : i=0
  · subst i
    change 6=j at E
    omega
  · have R : 2 ≤ (label C i).val := (label_in_four C (Nat.pos_of_ne_zero Z) I).1
    omega

end
end A023393PhysicalOrdinaryFrame

namespace A023393FastPackedGraph
open A023393HighestChartCosts

def atomFast (c : Int) (l : List Nat) : Recipe :=
  (c,l.insertionSort (fun a b => a≤ b))

theorem atomFast_eq (c : Int) (l : List Nat) : atomFast c l=atom c l := by
  unfold atomFast atom
  rw [List.mergeSort_eq_insertionSort (fun a b : Nat => a≤ b)]

def directFast (b : Nat→Nat) (i j : Nat) : Recipe :=
  if i=j then atomFast 0 []
  else atomFast (-(turn (decide (j< i)))) [pair (b i) (b j)]

def fromAnchorFast (b s : Nat→Nat) (j : Nat) : Recipe :=
  atomFast (step (s j)) [pair 6 7,pair (b j) 7]
def toAnchorFast (b s : Nat→Nat) (i : Nat) : Recipe :=
  atomFast (step (5-s i)-1000000) [pair 6 7,pair (b i) 7]
def crossFast (b s : Nat→Nat) (i j : Nat) : Recipe :=
  atomFast (step (s j-s i-1)) [pair (b i) 7,pair (b j) 7]

def detourFast (b g : Nat→Nat) (i j a c : Nat) : Recipe :=
  atomFast (-(turn (decide (g a< i)) + turn (decide (j≤ g c)) + turn (decide (g c< g a))))
    ([pair (b i) a,pair c (b j)] ++ if a=c then [] else [pair a c])

def admissibleFast (b s : Nat→Nat) (G : Option (Nat→Nat)) (i j : Nat) : List Recipe :=
  [directFast b i j] ++
  ((if i=0 ∧ 0 < j then [fromAnchorFast b s j] else []) ++
  ((if j=0 ∧ 0 < i then [toAnchorFast b s i] else []) ++
  ((if 0 < i ∧ 0 < j ∧ s i < s j then [crossFast b s i j] else []) ++
  (match G with
   | none => []
   | some g => (List.range 2).flatMap (fun a => (List.range 2).map (detourFast b g i j a))))))

theorem directFast_eq (b : Nat→Nat) (i j : Nat) : directFast b i j=direct b i j := by
  simp only [directFast,direct,atomFast_eq]
theorem fromAnchorFast_eq (b s : Nat→Nat) (j : Nat) : fromAnchorFast b s j=fromAnchor b s j := by
  simp only [fromAnchorFast,fromAnchor,atomFast_eq]
theorem toAnchorFast_eq (b s : Nat→Nat) (i : Nat) : toAnchorFast b s i=toAnchor b s i := by
  simp only [toAnchorFast,toAnchor,atomFast_eq]
theorem crossFast_eq (b s : Nat→Nat) (i j : Nat) : crossFast b s i j=cross b s i j := by
  simp only [crossFast,cross,atomFast_eq]
theorem detourFast_eq (b g : Nat→Nat) (i j a c : Nat) : detourFast b g i j a c=detour b g i j a c := by
  simp only [detourFast,detour,atomFast_eq]

theorem admissibleFast_eq (b s : Nat→Nat) (G : Option (Nat→Nat)) (i j : Nat) :
    admissibleFast b s G i j=admissible b s G i j := by
  cases G with
  | none => simp only [admissibleFast,admissible,directFast_eq,fromAnchorFast_eq,toAnchorFast_eq,crossFast_eq]
  | some g =>
    have H : (List.range 2).flatMap
          (fun a => (List.range 2).map (detourFast b g i j a)) =
        (List.range 2).flatMap
          (fun a => (List.range 2).map (detour b g i j a)) :=
      List.flatMap_congr (fun a _ => List.map_congr_left (fun c _ => detourFast_eq b g i j a c))
    simp only [admissibleFast,admissible,directFast_eq,fromAnchorFast_eq,toAnchorFast_eq,crossFast_eq,H]

end A023393FastPackedGraph

namespace A023393SortedAtlas

/-- Four strictly ordered ordinary slots, no three consecutive, and
one occupied slot isolated. An isolated slot forces at least one of
the two outer separations to be at least two. -/
theorem only_three {a b c d : Nat} (hab : a< b) (hbc : b< c) (hcd : c< d)
    (hd : d< 6) (n₁ : b≠ a+1 ∨ c≠ b+1) (n₂ : c≠ b+1 ∨ d≠ c+1)
    (iso : a+1< b ∨ c+1< d) :
    [a,b,c,d]=[0,1,3,5] ∨ [a,b,c,d]=[0,2,3,5] ∨ [a,b,c,d]=[0,2,4,5] := by
  have H : (a=0 ∧ b=1 ∧ c=3 ∧ d=5) ∨ (a=0 ∧ b=2 ∧ c=3 ∧ d=5) ∨
      (a=0 ∧ b=2 ∧ c=4 ∧ d=5) := by omega
  rcases H with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem outer_separation_from_isolation {a b c d : Nat}
    (I : a+1< b ∨ (a+1< b ∧ b+1< c) ∨ (b+1< c ∧ c+1< d) ∨ c+1< d) :
    a+1< b ∨ c+1< d := by omega

def shapeAtlas : List (List Nat × List Nat) :=
  [
    ([6,2,3,4,5],[0,0,1,3,5]),([6,2,3,4,5],[0,0,2,3,5]),
    ([6,2,3,5,4],[0,0,1,3,5]),([6,2,4,3,5],[0,0,1,3,5]),
    ([6,2,4,3,5],[0,0,2,3,5]),([6,2,4,5,3],[0,0,1,3,5]),
    ([6,2,5,3,4],[0,0,2,4,5]),([6,2,5,4,3],[0,0,2,4,5]),
    ([6,3,2,4,5],[0,0,1,3,5]),([6,3,2,4,5],[0,0,2,3,5]),
    ([6,3,2,5,4],[0,0,1,3,5]),([6,3,4,2,5],[0,0,1,3,5]),
    ([6,3,4,2,5],[0,0,2,3,5]),([6,4,2,3,5],[0,0,1,3,5]),
    ([6,4,2,3,5],[0,0,2,3,5]),([6,4,2,5,3],[0,0,1,3,5]),
    ([6,4,3,2,5],[0,0,1,3,5]),([6,4,3,2,5],[0,0,2,3,5])]

def labels (a b c d : Fin 4) : List Nat := [a.val+2,b.val+2,c.val+2,d.val+2]
def neighbor (a b : Nat) : Bool := decide (a+1=b ∨ b+1=a)

def eligible (slots p : List Nat) : Bool :=
  let j := p.idxOf 5
  decide (p.Nodup ∧ p.idxOf 2< j) &&
    (List.range 4).all (fun k => if k=j then true else
      !(neighbor (slots[k]?.getD 0) (slots[j]?.getD 0)))

theorem atlas_A : ∀ a b c d : Fin 4,
    eligible [0,1,3,5] (labels a b c d)=true →
      (6::labels a b c d,[0,0,1,3,5])∈shapeAtlas := by decide +kernel
theorem atlas_B : ∀ a b c d : Fin 4,
    eligible [0,2,3,5] (labels a b c d)=true →
      (6::labels a b c d,[0,0,2,3,5])∈shapeAtlas := by decide +kernel
theorem atlas_C : ∀ a b c d : Fin 4,
    eligible [0,2,4,5] (labels a b c d)=true →
      (6::labels a b c d,[0,0,2,4,5])∈shapeAtlas := by decide +kernel

theorem covered {slots : List Nat} (a b c d : Fin 4)
    (shape : slots=[0,1,3,5] ∨ slots=[0,2,3,5] ∨ slots=[0,2,4,5])
    (h : eligible slots (labels a b c d)=true) :
    (6::labels a b c d,0::slots)∈shapeAtlas := by
  rcases shape with H | H | H
  · subst slots
    exact atlas_A a b c d h
  · subst slots
    exact atlas_B a b c d h
  · subst slots
    exact atlas_C a b c d h

def lowAtlas : List (Nat × Nat) :=
  [(0,2),(0,3),(1,0),(1,3),(1,4),(2,0),(2,4),(3,0),(3,1),(3,4),(4,1),(4,2)]

theorem atlas_counts : shapeAtlas.length=18 ∧ shapeAtlas.Nodup ∧ lowAtlas.length=12 ∧ lowAtlas.Nodup :=
  by decide +kernel

end A023393SortedAtlas

namespace A023393SelectedEdgeWalk
open A023393HighestChartCosts A023393FastPackedGraph A023393HighestPackedSoundness

/-- Little-endian base-64 tokens followed by a leading sentinel 1.
Each token 8*v+k chooses the kth canonical edge leaving v. A small
fuel bound is checked, so no malformed token can produce a proof. -/
def tokens (p : Nat) : Nat → Option (List Nat)
  | 0 => if p = 1 then some [] else none
  | f+1 => if p = 1 then some [] else (tokens (p/64) f).map (fun xs => p%64::xs)

def select (b s : Nat→Nat) (G : Option (Nat→Nat)) (i j k : Nat) : Option Recipe :=
  if i < 5 ∧ j < 5 then
    match (admissibleFast b s G i j)[k]? with
    | none => none
    | some e => if e.2.all goodPair then some e else none
  else none

def readTail (b s : Nat→Nat) (G : Option (Nat→Nat)) (v : Nat) :
    Nat → List Nat → Option (List Recipe)
  | u, [] => (select b s G (u/8) v (u%8)).map (fun e => [e])
  | u, j::js => (select b s G (u/8) (j/8) (u%8)).bind (fun e =>
      (readTail b s G v j js).map (fun es => e::es))

def read (b s : Nat→Nat) (G : Option (Nat→Nat)) (z : Nat) : Option (List Recipe) :=
  match tokens z 8 with
  | some (u::us) => readTail b s G (u/8) u us
  | _ => none

theorem select_valid {b s : Nat→Nat} {G : Option (Nat→Nat)} {i j k : Nat} {e : Recipe}
    (H : select b s G i j k=some e) :
    i < 5 ∧ j < 5 ∧ e∈admissible b s G i j ∧
      ∀ p∈e.2,p/8 < p%8 ∧ p/8 < 8 := by
  by_cases h : i < 5 ∧ j < 5
  · cases he : (admissibleFast b s G i j)[k]? with
    | none => simp only [select,if_pos h,he,reduceCtorEq] at H
    | some r =>
      by_cases hr : r.2.all goodPair=true
      · have E : r=e := Option.some.inj (by simpa only [select,he,if_pos h,if_pos hr] using H)
        subst r
        obtain ⟨hk,eq⟩ := List.getElem?_eq_some_iff.mp he
        have member : e∈admissibleFast b s G i j := eq ▸ List.getElem_mem hk
        rw [admissibleFast_eq] at member
        exact ⟨h.1,h.2,member,fun p hp => of_decide_eq_true (List.all_eq_true.mp hr p hp)⟩
      · simp only [select,if_pos h,he,if_neg hr,reduceCtorEq] at H
  · simp only [select,if_neg h,reduceCtorEq] at H

theorem readTail_valid {b s : Nat→Nat} {G : Option (Nat→Nat)} {v : Nat} (js : List Nat)
    {u : Nat} {es : List Recipe} (H : readTail b s G v u js=some es) :
    Walk b s G (u/8) v es ∧ ∀ e∈es,∀ p∈e.2,p/8 < p%8 ∧ p/8 < 8 := by
  induction js generalizing u es with
  | nil =>
    change (select b s G (u/8) v (u%8)).map (fun e => [e])=some es at H
    obtain ⟨e,U,rfl⟩ := Option.map_eq_some_iff.mp H
    have A := select_valid U
    refine ⟨Walk.cons A.1 A.2.1 A.2.2.1 (Walk.nil _),?_⟩
    intro x hx
    have X := List.mem_singleton.mp hx
    subst x
    exact A.2.2.2
  | cons j js ih =>
    change (select b s G (u/8) (j/8) (u%8)).bind
      (fun e => (readTail b s G v j js).map (fun es => e::es))=some es at H
    obtain ⟨e,U,V⟩ := Option.bind_eq_some_iff.mp H
    obtain ⟨as,T,rfl⟩ := Option.map_eq_some_iff.mp V
    have A := select_valid U
    have B := ih T
    refine ⟨Walk.cons A.1 A.2.1 A.2.2.1 B.1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact A.2.2.2
    · exact B.2 _ hx

theorem read_valid {b s : Nat→Nat} {G : Option (Nat→Nat)} {z : Nat} {es : List Recipe}
    (H : read b s G z=some es) :
    (∃ v,Walk b s G v v es) ∧ ∀ e∈es,∀ p∈e.2,p/8 < p%8 ∧ p/8 < 8 := by
  cases E : tokens z 8 with
  | none => simp only [read,E,reduceCtorEq] at H
  | some xs =>
    cases xs with
    | nil => simp only [read,E,reduceCtorEq] at H
    | cons u us =>
      have Q := readTail_valid us (show readTail b s G (u/8) u us=some es by
        simpa only [read,E] using H)
      exact ⟨⟨u/8,Q.1⟩,Q.2⟩

def rawCost (w : Nat→Nat) (ds : List Recipe) : Int :=
  (ds.map (fun d => d.1+(d.2.map (fun p => (w p:Int))).sum)).sum

theorem checked_flat {b s : Nat→Nat} {G : Option (Nat→Nat)} {z : Nat} {es : List Recipe}
    (H : read b s G z=some es) (ticks : Nat→Nat) (pos : 0 < rawCost ticks es)
    {t : Nat→ℝ} (C : Core b s (fun i => A023393CertifiedHighAngles.tick (ticks i:Int)) t)
    (L : ∀ g,G=some g → ∃ u,Low b g (fun i => A023393CertifiedHighAngles.tick (ticks i:Int)) t u) : False := by
  obtain ⟨⟨v,W⟩,_⟩ := read_valid H
  apply cycle_impossible C L W
  rw [raw_total]
  exact A023393CertifiedHighAngles.tick_pos pos

end A023393SelectedEdgeWalk

namespace A023393SelectedCornerWalk
open A023393HighestChartCosts A023393CertifiedHighAngles A023393HighestIntegerEvaluator
open A023393HighestCertificateCorners A023393HighestPackedSoundness
open A023393HighestPersistentCuts A023393SelectedEdgeWalk A023393ClippedCorner
open A023393M5 A023393HighestCornerBridge
noncomputable section

def supportFor (B : RadialBox) (es : List Recipe) : List Nat :=
  let terms := es.flatMap Prod.snd
  let variableTerms := terms.filter (stable B)
  let coords := variableTerms.flatMap (fun p => [first p,second p])
  (coords.filter (fun k => decide (B.lo k ≠ B.hi k))).eraseDups

def checksCorners (T : TickTable) (B : RadialBox) (es : List Recipe) : Bool :=
  (samples B.lo B.hi (supportFor B es)).all (fun x =>
    decide (0 < rawCost (atCorner T B x) es))

theorem support_tracks_recipe {B : RadialBox} {es : List Recipe} {e : Recipe} {p k : Nat}
    (he : e∈es) (hp : p∈e.2) (hs : stable B p=true)
    (hk : k=p/8 ∨ k=p%8) (H : B.lo k ≠ B.hi k) : k∈supportFor B es := by
  have hP : p∈es.flatMap Prod.snd := List.mem_flatMap.mpr ⟨e,he,hp⟩
  unfold supportFor
  apply List.mem_eraseDups.mpr
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨hP,hs⟩,?_⟩,decide_eq_true H⟩
  simpa [first,second] using hk

theorem endpoint_matches {B : RadialBox} {es : List Recipe} {e : Recipe} {p k : Nat}
    (he : e∈es) (hp : p∈e.2) (hs : stable B p=true)
    (hk : k=p/8 ∨ k=p%8) {x z : Nat→Nat}
    (hxy : ∀ j∈supportFor B es,x j=z j)
    (hx : x k=B.lo k ∨ x k=B.hi k) (hz : z k=B.lo k ∨ z k=B.hi k) :
    x k=z k := by
  by_cases H : B.lo k=B.hi k
  · rcases hx with X | X <;> rcases hz with Z | Z <;> rw [X,Z] <;> first | rfl | exact H | exact H.symm
  · exact hxy k (support_tracks_recipe he hp hs hk H)

theorem certify_corner_positive {T : TickTable} {B : RadialBox} {es : List Recipe}
    (ht : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i ≤ B.hi i)
    (hg : ∀ e∈es,∀ p∈e.2,p/8 < p%8 ∧ p/8 < 8)
    (hc : checksCorners T B es=true)
    {y : Fin 8→ℝ} (hy : InBox (loLog B) (hiLog B) y) :
    0 < (es |>.map (value (fun p => (piece T B p).value y))).sum := by
  rw [←score_exact]
  apply positive_of_corners _ _ _ _ _ hy ?_ ?_
  · intro e he
    obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact from_log_valid P p (hg q hq p hp)
  · intro Y _ corner
    let z (j : Nat) : Nat :=
      if hj : j < 8 then
        if Y ⟨j,hj⟩=loLog B ⟨j,hj⟩ then B.lo j else B.hi j
      else B.lo j
    have hz (j : Nat) : z j=B.lo j ∨ z j=B.hi j := by
      unfold z
      split
      · split
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact Or.inl rfl
    have eqZ (j : Fin 8) : Real.exp (Y j)=rad (z j.val) := by
      have hj := radius_pos_of_box P j
      dsimp only [z]
      rw [dif_pos j.isLt]
      by_cases e : Y j=loLog B j
      · rw [if_pos e,e,loLog,Real.exp_log hj.1]
      · have e' := (corner j).resolve_left e
        rw [if_neg e,e',hiLog,Real.exp_log hj.2]
    obtain ⟨x,hx,hxZ⟩ := all_choices B.lo B.hi z (supportFor B es) (fun j _ => hz j)
    have hc' : decide (0 < rawCost (atCorner T B x) es)=true := by
      exact (List.all_eq_true.mp hc) _ hx
    have h0 := tick_pos (of_decide_eq_true hc')
    unfold A023393SelectedEdgeWalk.rawCost at h0
    rw [←raw_total] at h0
    rw [score_exact]
    refine h0.trans_le (lift_full_score ?_)
    intro e he p hp
    by_cases hStable : stable B p=true
    · have pp := hg e he p hp
      have H0 : x (p/8)=z (p/8) := endpoint_matches he hp hStable (Or.inl rfl)
        hxZ (endpoints_of_sample _ _ _ hx _) (hz _)
      have H1 : x (p%8)=z (p%8) := endpoint_matches he hp hStable (Or.inr rfl)
        hxZ (endpoints_of_sample _ _ _ hx _) (hz _)
      simp only [atCorner,piece,if_pos hStable,Piece.value,eqZ,fst_value pp.2,snd_value,
        first,second,H0,H1]
      have zp (k : Nat) (hk : k < 8) : 0 < z k := by
        rcases hz k with Q | Q
        · rw [Q]
          exact (P k hk).1
        · rw [Q]
          exact (P k hk).1.trans_le (P k hk).2
      exact corner_value_ge ht (zp _ pp.2) (zp _ (Nat.mod_lt _ (by decide)))
    · simp only [atCorner,piece,if_neg hStable,Piece.value,le_refl]

end
end A023393SelectedCornerWalk

namespace A023393HighestPackedAtlas
def boxBook : Array (Array Nat × Array Nat) := #[
(#[1000,1414,2193,2635,2828,3113,3793,5013],#[1480,1960,2603,3013,3181,3181,3796,5013]),
(#[1074,1414,2603,2635,2828,3113,3793,5013],#[1480,1687,2808,3013,3181,3181,3796,5013]),
(#[1074,1539,2808,2808,2828,3113,3793,5013],#[1277,1687,3004,3004,3004,3181,3796,5013]),
(#[1074,1539,2808,2808,3004,3113,3793,5013],#[1277,1687,2910,3013,3181,3181,3796,5013]),
(#[1074,1618,2910,2910,3004,3113,3793,5013],#[1175,1687,3013,3013,3092,3181,3796,5013]),
(#[1074,1618,2910,2910,3092,3113,3793,5013],#[1175,1687,2961,3013,3181,3181,3796,5013]),
(#[1074,1654,2961,2961,3092,3113,3793,5013],#[1124,1687,3013,3013,3136,3181,3796,5013]),
(#[1074,1654,2961,2961,3136,3136,3793,5013],#[1124,1687,3013,3013,3181,3181,3796,5013]),
(#[1124,1618,2961,2961,3092,3113,3793,5013],#[1175,1687,3013,3013,3181,3181,3796,5013]),
(#[1175,1539,2910,2910,3004,3113,3793,5013],#[1277,1687,3013,3013,3181,3181,3796,5013]),
(#[1277,1414,2808,2808,2828,3113,3793,5013],#[1480,1687,3013,3013,3181,3181,3796,5013]),
(#[1000,1687,2603,2635,2828,3113,3793,5013],#[1480,1960,3013,3013,3181,3181,3796,5013]),
(#[1480,1480,2193,2635,2828,3113,3793,5013],#[1960,1960,3013,3013,3181,3181,3796,5013]),
(#[1000,1414,2193,3013,3013,3113,3793,5013],#[1480,1960,2603,3087,3181,3181,3796,5013]),
(#[1074,1414,2603,3013,3013,3113,3793,5013],#[1480,1687,2808,3087,3181,3181,3796,5013]),
(#[1074,1539,2808,3013,3013,3113,3793,5013],#[1277,1687,2910,3087,3181,3181,3796,5013]),
(#[1074,1618,2910,3013,3013,3113,3793,5013],#[1175,1687,3013,3087,3097,3181,3796,5013]),
(#[1074,1618,2910,3013,3097,3113,3793,5013],#[1175,1687,2961,3087,3181,3181,3796,5013]),
(#[1074,1654,2961,3013,3097,3113,3793,5013],#[1124,1687,3013,3087,3139,3181,3796,5013]),
(#[1074,1654,2961,3013,3139,3139,3793,5013],#[1124,1687,3013,3087,3181,3181,3796,5013]),
(#[1127,1618,2961,3013,3097,3113,3793,5013],#[1175,1652,3013,3050,3139,3181,3796,5013]),
(#[1124,1652,2961,3013,3097,3113,3793,5013],#[1175,1687,3013,3050,3139,3181,3796,5013]),
(#[1124,1618,2961,3050,3097,3113,3793,5013],#[1175,1687,3013,3087,3139,3181,3796,5013]),
(#[1127,1618,2961,3013,3139,3139,3793,5013],#[1175,1652,3013,3050,3181,3181,3796,5013]),
(#[1124,1652,2961,3013,3139,3139,3793,5013],#[1175,1687,2987,3050,3181,3181,3796,5013]),
(#[1124,1652,2987,3013,3139,3139,3793,5013],#[1149,1687,3013,3050,3160,3160,3796,5013]),
(#[1124,1652,2987,3013,3139,3160,3793,5013],#[1149,1687,3013,3031,3160,3181,3796,5013]),
(#[1124,1652,2987,3031,3139,3160,3793,5013],#[1149,1687,3013,3050,3160,3181,3796,5013]),
(#[1124,1652,2987,3013,3160,3160,3793,5013],#[1149,1669,3013,3031,3181,3181,3796,5013]),
(#[1124,1669,2987,3013,3160,3160,3793,5013],#[1149,1687,3013,3031,3181,3181,3796,5013]),
(#[1124,1652,2987,3031,3160,3160,3793,5013],#[1149,1687,3013,3050,3181,3181,3796,5013]),
(#[1149,1652,2987,3013,3139,3139,3793,5013],#[1175,1687,3013,3050,3181,3181,3796,5013]),
(#[1124,1618,2961,3050,3139,3139,3793,5013],#[1175,1687,3013,3087,3181,3181,3796,5013]),
(#[1175,1539,2910,3013,3013,3113,3793,5013],#[1277,1687,3013,3087,3097,3181,3796,5013]),
(#[1175,1539,2910,3013,3097,3113,3793,5013],#[1277,1687,3013,3087,3181,3181,3796,5013]),
(#[1277,1414,2808,3013,3013,3113,3793,5013],#[1480,1687,3013,3087,3181,3181,3796,5013]),
(#[1000,1687,2603,3013,3013,3113,3793,5013],#[1240,1960,2808,3087,3181,3181,3796,5013]),
(#[1000,1687,2808,3013,3013,3113,3793,5013],#[1120,1823,2910,3087,3181,3181,3796,5013]),
(#[1000,1687,2910,3013,3013,3113,3793,5013],#[1120,1823,3013,3087,3097,3181,3796,5013]),
(#[1000,1687,2910,3013,3097,3113,3793,5013],#[1120,1823,3013,3087,3181,3181,3796,5013]),
(#[1120,1687,2808,3013,3013,3113,3793,5013],#[1240,1823,2910,3087,3181,3181,3796,5013]),
(#[1120,1687,2910,3013,3013,3113,3793,5013],#[1240,1823,3013,3087,3097,3181,3796,5013]),
(#[1120,1687,2910,3013,3097,3113,3793,5013],#[1180,1755,2961,3087,3181,3181,3796,5013]),
(#[1120,1687,2961,3013,3097,3113,3793,5013],#[1180,1755,3013,3087,3139,3181,3796,5013]),
(#[1120,1687,2961,3013,3139,3139,3793,5013],#[1180,1755,3013,3050,3181,3181,3796,5013]),
(#[1120,1687,2961,3050,3139,3139,3793,5013],#[1180,1755,3013,3087,3181,3181,3796,5013]),
(#[1180,1687,2910,3013,3097,3113,3793,5013],#[1240,1755,3013,3087,3181,3181,3796,5013]),
(#[1120,1755,2910,3013,3097,3113,3793,5013],#[1240,1823,3013,3087,3181,3181,3796,5013]),
(#[1000,1823,2808,3013,3013,3113,3793,5013],#[1240,1960,3013,3087,3181,3181,3796,5013]),
(#[1240,1687,2603,3013,3013,3113,3793,5013],#[1480,1960,3013,3087,3181,3181,3796,5013]),
(#[1480,1480,2193,3013,3013,3113,3793,5013],#[1960,1960,3013,3087,3181,3181,3796,5013]),
(#[1074,1618,3013,3013,3013,3113,3793,5013],#[1175,1687,3030,3087,3097,3181,3796,5013]),
(#[1074,1654,3013,3013,3097,3113,3793,5013],#[1124,1687,3030,3050,3139,3181,3796,5013]),
(#[1074,1654,3013,3050,3097,3113,3793,5013],#[1124,1687,3030,3087,3139,3181,3796,5013]),
(#[1074,1654,3013,3013,3139,3139,3793,5013],#[1124,1687,3030,3087,3181,3181,3796,5013]),
(#[1127,1618,3013,3013,3097,3113,3793,5013],#[1175,1652,3030,3050,3139,3147,3796,5013]),
(#[1127,1635,3013,3013,3097,3147,3793,5013],#[1151,1652,3030,3050,3118,3181,3796,5013]),
(#[1127,1635,3013,3013,3118,3147,3793,5013],#[1151,1652,3030,3031,3139,3181,3796,5013]),
(#[1127,1635,3013,3031,3118,3147,3793,5013],#[1151,1652,3030,3050,3139,3164,3796,5013]),
(#[1127,1643,3013,3031,3118,3164,3793,5013],#[1139,1652,3030,3050,3139,3181,3796,5013]),
(#[1139,1635,3013,3031,3118,3164,3793,5013],#[1151,1652,3030,3050,3128,3181,3796,5013]),
(#[1139,1635,3013,3031,3128,3164,3793,5013],#[1151,1652,3030,3040,3139,3181,3796,5013]),
(#[1140,1635,3013,3040,3128,3164,3793,5013],#[1151,1643,3030,3050,3139,3181,3796,5013]),
(#[1139,1643,3013,3040,3128,3164,3793,5013],#[1151,1652,3030,3050,3139,3181,3796,5013]),
(#[1151,1618,3013,3013,3097,3147,3793,5013],#[1175,1652,3030,3050,3139,3181,3796,5013]),
(#[1124,1652,3013,3013,3097,3113,3793,5013],#[1175,1687,3030,3050,3139,3181,3796,5013]),
(#[1127,1618,3013,3050,3097,3113,3793,5013],#[1175,1652,3030,3087,3139,3147,3796,5013]),
(#[1127,1635,3013,3050,3097,3147,3793,5013],#[1151,1652,3030,3087,3118,3181,3796,5013]),
(#[1127,1635,3013,3050,3118,3147,3793,5013],#[1151,1652,3030,3068,3139,3181,3796,5013]),
(#[1127,1635,3013,3068,3118,3147,3793,5013],#[1151,1652,3030,3087,3139,3181,3796,5013]),
(#[1151,1618,3013,3050,3097,3147,3793,5013],#[1175,1652,3030,3087,3139,3181,3796,5013]),
(#[1124,1652,3013,3050,3097,3113,3793,5013],#[1175,1687,3030,3087,3139,3147,3796,5013]),
(#[1124,1652,3013,3050,3097,3147,3793,5013],#[1149,1687,3030,3087,3118,3181,3796,5013]),
(#[1124,1652,3013,3050,3118,3147,3793,5013],#[1149,1687,3030,3087,3139,3181,3796,5013]),
(#[1149,1652,3013,3050,3097,3147,3793,5013],#[1175,1687,3030,3087,3118,3181,3796,5013]),
(#[1149,1652,3013,3050,3118,3147,3793,5013],#[1175,1687,3030,3087,3139,3181,3796,5013]),
(#[1127,1643,3013,3013,3139,3139,3793,5013],#[1139,1652,3030,3031,3160,3160,3796,5013]),
(#[1139,1635,3013,3013,3139,3139,3793,5013],#[1151,1652,3030,3031,3160,3160,3796,5013]),
(#[1127,1643,3013,3031,3139,3139,3793,5013],#[1139,1652,3030,3050,3160,3160,3796,5013]),
(#[1139,1635,3013,3031,3139,3139,3793,5013],#[1151,1652,3030,3050,3160,3160,3796,5013]),
(#[1127,1643,3013,3013,3139,3160,3793,5013],#[1139,1652,3030,3031,3149,3181,3796,5013]),
(#[1127,1643,3013,3013,3149,3160,3793,5013],#[1139,1652,3022,3022,3160,3170,3796,5013]),
(#[1127,1643,3013,3022,3149,3160,3793,5013],#[1139,1652,3021,3031,3160,3170,3796,5013]),
(#[1127,1648,3021,3022,3149,3160,3793,5013],#[1133,1652,3030,3031,3160,3170,3796,5013]),
(#[1133,1643,3021,3022,3149,3160,3793,5013],#[1139,1652,3030,3031,3160,3170,3796,5013]),
(#[1127,1643,3013,3013,3149,3170,3793,5013],#[1139,1652,3022,3022,3160,3181,3796,5013]),
(#[1127,1643,3013,3022,3149,3170,3793,5013],#[1139,1652,3021,3031,3160,3181,3796,5013]),
(#[1127,1648,3021,3022,3149,3170,3793,5013],#[1133,1652,3030,3031,3160,3181,3796,5013]),
(#[1133,1643,3021,3022,3149,3170,3793,5013],#[1139,1652,3030,3031,3160,3181,3796,5013]),
(#[1139,1635,3013,3013,3139,3160,3793,5013],#[1151,1652,3030,3031,3160,3181,3796,5013]),
(#[1127,1643,3013,3031,3139,3160,3793,5013],#[1139,1652,3030,3050,3149,3170,3796,5013]),
(#[1127,1643,3013,3031,3139,3170,3793,5013],#[1139,1652,3030,3040,3149,3181,3796,5013]),
(#[1127,1643,3013,3040,3139,3170,3793,5013],#[1139,1652,3030,3050,3149,3181,3796,5013]),
(#[1127,1643,3013,3031,3149,3160,3793,5013],#[1139,1652,3021,3040,3160,3170,3796,5013]),
(#[1127,1643,3021,3031,3149,3160,3793,5013],#[1139,1652,3030,3040,3160,3170,3796,5013]),
(#[1127,1643,3013,3040,3149,3160,3793,5013],#[1139,1652,3030,3050,3160,3170,3796,5013]),
(#[1127,1643,3013,3031,3149,3170,3793,5013],#[1139,1652,3030,3040,3160,3181,3796,5013]),
(#[1127,1643,3013,3040,3149,3170,3793,5013],#[1139,1652,3030,3050,3160,3181,3796,5013]),
(#[1139,1635,3013,3031,3139,3160,3793,5013],#[1151,1652,3030,3050,3149,3170,3796,5013]),
(#[1139,1635,3013,3031,3139,3170,3793,5013],#[1151,1652,3030,3040,3149,3181,3796,5013]),
(#[1140,1635,3013,3040,3139,3170,3793,5013],#[1151,1643,3030,3050,3149,3181,3796,5013]),
(#[1139,1643,3013,3040,3139,3170,3793,5013],#[1151,1652,3030,3050,3149,3181,3796,5013]),
(#[1139,1635,3013,3031,3149,3160,3793,5013],#[1151,1652,3030,3050,3160,3170,3796,5013]),
(#[1140,1635,3013,3031,3149,3170,3793,5013],#[1151,1643,3030,3040,3160,3181,3796,5013]),
(#[1139,1643,3013,3031,3149,3170,3793,5013],#[1151,1652,3030,3040,3160,3181,3796,5013]),
(#[1140,1635,3013,3040,3149,3170,3793,5013],#[1151,1643,3030,3050,3160,3181,3796,5013]),
(#[1139,1643,3013,3040,3149,3170,3793,5013],#[1151,1652,3030,3050,3160,3181,3796,5013]),
(#[1127,1643,3013,3013,3160,3160,3793,5013],#[1139,1652,3022,3022,3170,3170,3796,5013]),
(#[1127,1643,3013,3022,3160,3160,3793,5013],#[1139,1652,3021,3031,3170,3170,3796,5013]),
(#[1127,1648,3021,3022,3160,3160,3793,5013],#[1133,1652,3030,3031,3170,3170,3796,5013]),
(#[1133,1643,3021,3022,3160,3160,3793,5013],#[1139,1652,3030,3031,3170,3170,3796,5013]),
(#[1127,1643,3013,3013,3160,3170,3793,5013],#[1139,1652,3022,3022,3170,3181,3796,5013]),
(#[1127,1643,3013,3022,3160,3170,3793,5013],#[1139,1652,3021,3031,3170,3181,3796,5013]),
(#[1127,1648,3021,3022,3160,3170,3793,5013],#[1133,1652,3030,3031,3170,3181,3796,5013]),
(#[1133,1643,3021,3022,3160,3170,3793,5013],#[1139,1652,3030,3031,3170,3181,3796,5013]),
(#[1127,1648,3013,3013,3170,3170,3793,5013],#[1133,1652,3022,3022,3181,3181,3796,5013]),
(#[1133,1643,3013,3013,3170,3170,3793,5013],#[1139,1652,3022,3022,3181,3181,3796,5013]),
(#[1127,1643,3013,3022,3170,3170,3793,5013],#[1139,1652,3021,3031,3181,3181,3796,5013]),
(#[1127,1648,3021,3022,3170,3170,3793,5013],#[1133,1652,3030,3031,3181,3181,3796,5013]),
(#[1133,1643,3021,3022,3170,3170,3793,5013],#[1139,1652,3030,3031,3181,3181,3796,5013]),
(#[1139,1635,3013,3013,3160,3160,3793,5013],#[1151,1652,3030,3031,3170,3181,3796,5013]),
(#[1139,1635,3013,3013,3170,3170,3793,5013],#[1151,1652,3022,3022,3181,3181,3796,5013]),
(#[1140,1635,3013,3022,3170,3170,3793,5013],#[1151,1643,3030,3031,3181,3181,3796,5013]),
(#[1139,1643,3013,3022,3170,3170,3793,5013],#[1151,1652,3030,3031,3181,3181,3796,5013]),
(#[1127,1643,3013,3031,3160,3160,3793,5013],#[1139,1652,3021,3040,3170,3170,3796,5013]),
(#[1127,1643,3021,3031,3160,3160,3793,5013],#[1139,1652,3030,3040,3170,3170,3796,5013]),
(#[1127,1643,3013,3040,3160,3160,3793,5013],#[1139,1652,3030,3050,3170,3170,3796,5013]),
(#[1127,1643,3013,3031,3160,3170,3793,5013],#[1139,1652,3021,3040,3170,3181,3796,5013]),
(#[1127,1648,3021,3031,3160,3170,3793,5013],#[1133,1652,3030,3040,3170,3181,3796,5013]),
(#[1133,1643,3021,3031,3160,3170,3793,5013],#[1139,1652,3030,3040,3170,3181,3796,5013]),
(#[1127,1643,3013,3040,3160,3170,3793,5013],#[1139,1652,3030,3050,3170,3181,3796,5013]),
(#[1127,1643,3013,3031,3170,3170,3793,5013],#[1139,1652,3021,3040,3181,3181,3796,5013]),
(#[1127,1648,3021,3031,3170,3170,3793,5013],#[1133,1652,3030,3040,3181,3181,3796,5013]),
(#[1133,1643,3021,3031,3170,3170,3793,5013],#[1139,1652,3030,3040,3181,3181,3796,5013]),
(#[1127,1643,3013,3040,3170,3170,3793,5013],#[1139,1652,3021,3050,3181,3181,3796,5013]),
(#[1127,1648,3021,3040,3170,3170,3793,5013],#[1133,1652,3030,3050,3181,3181,3796,5013]),
(#[1133,1643,3021,3040,3170,3170,3793,5013],#[1139,1652,3030,3050,3181,3181,3796,5013]),
(#[1139,1635,3013,3031,3160,3160,3793,5013],#[1151,1652,3030,3050,3170,3170,3796,5013]),
(#[1140,1635,3013,3031,3160,3170,3793,5013],#[1151,1643,3030,3040,3170,3181,3796,5013]),
(#[1139,1643,3013,3031,3160,3170,3793,5013],#[1151,1652,3030,3040,3170,3181,3796,5013]),
(#[1140,1635,3013,3040,3160,3170,3793,5013],#[1151,1643,3030,3050,3170,3181,3796,5013]),
(#[1139,1643,3013,3040,3160,3170,3793,5013],#[1151,1652,3030,3050,3170,3181,3796,5013]),
(#[1140,1635,3013,3031,3170,3170,3793,5013],#[1151,1643,3030,3040,3181,3181,3796,5013]),
(#[1139,1643,3013,3031,3170,3170,3793,5013],#[1151,1652,3030,3040,3181,3181,3796,5013]),
(#[1140,1635,3013,3040,3170,3170,3793,5013],#[1151,1643,3030,3050,3181,3181,3796,5013]),
(#[1139,1643,3013,3040,3170,3170,3793,5013],#[1151,1652,3030,3050,3181,3181,3796,5013]),
(#[1151,1618,3013,3013,3139,3139,3793,5013],#[1175,1652,3030,3050,3181,3181,3796,5013]),
(#[1124,1652,3013,3013,3139,3139,3793,5013],#[1149,1687,3030,3050,3181,3181,3796,5013]),
(#[1149,1652,3013,3013,3139,3139,3793,5013],#[1175,1687,3030,3050,3181,3181,3796,5013]),
(#[1127,1635,3013,3050,3139,3139,3793,5013],#[1151,1652,3030,3087,3160,3160,3796,5013]),
(#[1127,1635,3013,3050,3139,3160,3793,5013],#[1151,1652,3030,3068,3160,3181,3796,5013]),
(#[1127,1635,3013,3068,3139,3160,3793,5013],#[1151,1652,3030,3087,3160,3181,3796,5013]),
(#[1127,1635,3013,3050,3160,3160,3793,5013],#[1151,1652,3030,3068,3181,3181,3796,5013]),
(#[1127,1635,3013,3068,3160,3160,3793,5013],#[1151,1652,3030,3087,3181,3181,3796,5013]),
(#[1151,1618,3013,3050,3139,3139,3793,5013],#[1175,1652,3030,3087,3181,3181,3796,5013]),
(#[1124,1652,3013,3050,3139,3139,3793,5013],#[1175,1687,3030,3087,3181,3181,3796,5013]),
(#[1175,1539,3013,3013,3013,3113,3793,5013],#[1277,1687,3030,3087,3097,3181,3796,5013]),
(#[1175,1539,3013,3013,3097,3113,3793,5013],#[1277,1687,3030,3087,3181,3181,3796,5013]),
(#[1277,1414,3013,3013,3013,3113,3793,5013],#[1480,1687,3030,3087,3181,3181,3796,5013]),
(#[1000,1687,3013,3013,3013,3113,3793,5013],#[1120,1823,3030,3087,3097,3181,3796,5013]),
(#[1000,1687,3013,3013,3097,3113,3793,5013],#[1120,1823,3030,3087,3181,3181,3796,5013]),
(#[1120,1687,3013,3013,3013,3113,3793,5013],#[1240,1823,3030,3087,3097,3181,3796,5013]),
(#[1120,1687,3013,3013,3097,3113,3793,5013],#[1180,1755,3030,3087,3181,3181,3796,5013]),
(#[1180,1687,3013,3013,3097,3113,3793,5013],#[1240,1755,3030,3087,3181,3181,3796,5013]),
(#[1120,1755,3013,3013,3097,3113,3793,5013],#[1240,1823,3030,3087,3181,3181,3796,5013]),
(#[1000,1823,3013,3013,3013,3113,3793,5013],#[1240,1960,3030,3087,3181,3181,3796,5013]),
(#[1240,1687,3013,3013,3013,3113,3793,5013],#[1480,1960,3030,3087,3181,3181,3796,5013]),
(#[1480,1480,3013,3013,3013,3113,3793,5013],#[1960,1960,3030,3087,3181,3181,3796,5013])
]
def splitBook : Array (Array Nat) := #[
#[1,2,3013,1,102],
#[1,3,3013,2,27],
#[1,0,1480,3,26],
#[1,2,2603,4,5],
#[0,0],
#[1,1,1687,6,25],
#[1,2,2808,7,8],
#[0,1],
#[1,0,1277,9,24],
#[1,4,3004,10,11],
#[0,2],
#[1,2,2910,12,13],
#[0,3],
#[1,0,1175,14,23],
#[1,4,3092,15,16],
#[0,4],
#[1,2,2961,17,18],
#[0,5],
#[1,0,1124,19,22],
#[1,4,3136,20,21],
#[0,6],
#[0,7],
#[0,8],
#[0,9],
#[0,10],
#[0,11],
#[0,12],
#[1,0,1480,28,101],
#[1,2,2603,29,30],
#[0,13],
#[1,1,1687,31,74],
#[1,2,2808,32,33],
#[0,14],
#[1,0,1277,34,73],
#[1,2,2910,35,36],
#[0,15],
#[1,0,1175,37,70],
#[1,4,3097,38,39],
#[0,16],
#[1,2,2961,40,41],
#[0,17],
#[1,0,1124,42,45],
#[1,4,3139,43,44],
#[0,18],
#[0,19],
#[1,4,3139,46,51],
#[1,3,3050,47,50],
#[1,1,1652,48,49],
#[0,20],
#[0,21],
#[0,22],
#[1,3,3050,52,69],
#[1,1,1652,53,54],
#[0,23],
#[1,2,2987,55,56],
#[0,24],
#[1,0,1149,57,68],
#[1,4,3160,58,63],
#[1,5,3160,59,60],
#[0,25],
#[1,3,3031,61,62],
#[0,26],
#[0,27],
#[1,3,3031,64,67],
#[1,1,1669,65,66],
#[0,28],
#[0,29],
#[0,30],
#[0,31],
#[0,32],
#[1,4,3097,71,72],
#[0,33],
#[0,34],
#[0,35],
#[1,0,1240,75,100],
#[1,2,2808,76,77],
#[0,36],
#[1,1,1823,78,99],
#[1,0,1120,79,84],
#[1,2,2910,80,81],
#[0,37],
#[1,4,3097,82,83],
#[0,38],
#[0,39],
#[1,2,2910,85,86],
#[0,40],
#[1,4,3097,87,88],
#[0,41],
#[1,1,1755,89,98],
#[1,0,1180,90,97],
#[1,2,2961,91,92],
#[0,42],
#[1,4,3139,93,94],
#[0,43],
#[1,3,3050,95,96],
#[0,44],
#[0,45],
#[0,46],
#[0,47],
#[0,48],
#[0,49],
#[0,50],
#[1,0,1480,103,334],
#[1,1,1687,104,319],
#[1,0,1277,105,318],
#[1,0,1175,106,315],
#[1,4,3097,107,108],
#[0,51],
#[1,0,1124,109,114],
#[1,4,3139,110,113],
#[1,3,3050,111,112],
#[0,52],
#[0,53],
#[0,54],
#[1,4,3139,115,156],
#[1,3,3050,116,137],
#[1,1,1652,117,136],
#[1,5,3147,118,119],
#[0,55],
#[1,0,1151,120,135],
#[1,4,3118,121,122],
#[0,56],
#[1,3,3031,123,124],
#[0,57],
#[1,5,3164,125,126],
#[0,58],
#[1,0,1139,127,128],
#[0,59],
#[1,4,3128,129,130],
#[0,60],
#[1,3,3040,131,132],
#[0,61],
#[1,1,1643,133,134],
#[0,62],
#[0,63],
#[0,64],
#[0,65],
#[1,1,1652,138,147],
#[1,5,3147,139,140],
#[0,66],
#[1,0,1151,141,146],
#[1,4,3118,142,143],
#[0,67],
#[1,3,3068,144,145],
#[0,68],
#[0,69],
#[0,70],
#[1,5,3147,148,149],
#[0,71],
#[1,0,1149,150,153],
#[1,4,3118,151,152],
#[0,72],
#[0,73],
#[1,4,3118,154,155],
#[0,74],
#[0,75],
#[1,3,3050,157,302],
#[1,1,1652,158,299],
#[1,0,1151,159,298],
#[1,4,3160,160,221],
#[1,5,3160,161,168],
#[1,3,3031,162,165],
#[1,0,1139,163,164],
#[0,76],
#[0,77],
#[1,0,1139,166,167],
#[0,78],
#[0,79],
#[1,3,3031,169,188],
#[1,0,1139,170,187],
#[1,4,3149,171,172],
#[0,80],
#[1,5,3170,173,180],
#[1,3,3022,174,175],
#[0,81],
#[1,2,3021,176,177],
#[0,82],
#[1,0,1133,178,179],
#[0,83],
#[0,84],
#[1,3,3022,181,182],
#[0,85],
#[1,2,3021,183,184],
#[0,86],
#[1,0,1133,185,186],
#[0,87],
#[0,88],
#[0,89],
#[1,0,1139,189,204],
#[1,4,3149,190,195],
#[1,5,3170,191,192],
#[0,90],
#[1,3,3040,193,194],
#[0,91],
#[0,92],
#[1,5,3170,196,201],
#[1,3,3040,197,200],
#[1,2,3021,198,199],
#[0,93],
#[0,94],
#[0,95],
#[1,3,3040,202,203],
#[0,96],
#[0,97],
#[1,4,3149,205,212],
#[1,5,3170,206,207],
#[0,98],
#[1,3,3040,208,209],
#[0,99],
#[1,1,1643,210,211],
#[0,100],
#[0,101],
#[1,5,3170,213,214],
#[0,102],
#[1,3,3040,215,218],
#[1,1,1643,216,217],
#[0,103],
#[0,104],
#[1,1,1643,219,220],
#[0,105],
#[0,106],
#[1,3,3031,222,255],
#[1,0,1139,223,248],
#[1,4,3170,224,239],
#[1,5,3170,225,232],
#[1,3,3022,226,227],
#[0,107],
#[1,2,3021,228,229],
#[0,108],
#[1,0,1133,230,231],
#[0,109],
#[0,110],
#[1,3,3022,233,234],
#[0,111],
#[1,2,3021,235,236],
#[0,112],
#[1,0,1133,237,238],
#[0,113],
#[0,114],
#[1,3,3022,240,243],
#[1,0,1133,241,242],
#[0,115],
#[0,116],
#[1,2,3021,244,245],
#[0,117],
#[1,0,1133,246,247],
#[0,118],
#[0,119],
#[1,4,3170,249,250],
#[0,120],
#[1,3,3022,251,252],
#[0,121],
#[1,1,1643,253,254],
#[0,122],
#[0,123],
#[1,0,1139,256,281],
#[1,4,3170,257,270],
#[1,5,3170,258,263],
#[1,3,3040,259,262],
#[1,2,3021,260,261],
#[0,124],
#[0,125],
#[0,126],
#[1,3,3040,264,269],
#[1,2,3021,265,266],
#[0,127],
#[1,0,1133,267,268],
#[0,128],
#[0,129],
#[0,130],
#[1,3,3040,271,276],
#[1,2,3021,272,273],
#[0,131],
#[1,0,1133,274,275],
#[0,132],
#[0,133],
#[1,2,3021,277,278],
#[0,134],
#[1,0,1133,279,280],
#[0,135],
#[0,136],
#[1,4,3170,282,291],
#[1,5,3170,283,284],
#[0,137],
#[1,3,3040,285,288],
#[1,1,1643,286,287],
#[0,138],
#[0,139],
#[1,1,1643,289,290],
#[0,140],
#[0,141],
#[1,3,3040,292,295],
#[1,1,1643,293,294],
#[0,142],
#[0,143],
#[1,1,1643,296,297],
#[0,144],
#[0,145],
#[0,146],
#[1,0,1149,300,301],
#[0,147],
#[0,148],
#[1,1,1652,303,314],
#[1,0,1151,304,313],
#[1,4,3160,305,310],
#[1,5,3160,306,307],
#[0,149],
#[1,3,3068,308,309],
#[0,150],
#[0,151],
#[1,3,3068,311,312],
#[0,152],
#[0,153],
#[0,154],
#[0,155],
#[1,4,3097,316,317],
#[0,156],
#[0,157],
#[0,158],
#[1,0,1240,320,333],
#[1,1,1823,321,332],
#[1,0,1120,322,325],
#[1,4,3097,323,324],
#[0,159],
#[0,160],
#[1,4,3097,326,327],
#[0,161],
#[1,1,1755,328,331],
#[1,0,1180,329,330],
#[0,162],
#[0,163],
#[0,164],
#[0,165],
#[0,166],
#[0,167]
]
private def leafBlock0 : Array (Array Int) := #[
#[-1,-2,-3,-4,-5,-6,25265153,360544,294929,-7,23396864,294929,-8,332288,-9,23396864,332288,-10],
#[294929,-11,23396864,294929,-12,332288,25265153,360544,294929,-13,23396864,294929,-14,294929,-15,23396864,332288,-16],
#[294929,-17,23396864,294929,-17,23396864,25265153,25265153,294929,-17,23396864,294929,-17,294929,-17,23396864,294929,-17],
#[294929,-18,23396864,294929,-17,332288,25265153,360544,294929,-13,23396864,294929,-17,294929,-15,23396864,294929,-16],
#[294929,-17,23396864,294929,-17,23396864,25265153,25265153,294929,-17,23396864,294929,-17,294929,-17,23396864,294929,-17],
#[294929,-365569,23396864,-332289,-365569,-332289,-398849,-398849,294929,-365569,23396864,-332289,-365569,-332289,-19,-332289,-332289,-20],
#[294929,-365569,23396864,-332289,-365569,-332289,-398849,-398849,294929,-365569,23396864,-332289,-365569,-332289,-21,-332289,-332289,-21],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-22,332289,332289,-22],
#[294929,-365569,23396864,-332289,-365569,-332289,-398849,-398849,294929,-365569,23396864,-332289,-365569,-332289,-23,-332289,-332289,-23],
#[294929,-24,23396864,294929,-25,332288,25265153,360544,294929,-24,23396864,294929,-25,294929,-23,23396864,294929,-23],
#[294929,-26,23396864,294929,-27,332288,25265153,360544,294929,-26,23396864,294929,-27,294929,-28,23396864,294929,-28],
#[294929,-29,23396864,294929,-30,332288,25265153,360544,294929,-29,23396864,294929,-30,294929,-29,23396864,294929,-29],
#[-31,-27,-27,-31,-27,-32,25265153,360544,294929,-27,23396864,294929,-27,294929,-27,23396864,294929,-27],
#[-33,-2,-3,-34,-35,-36,25265153,360544,294929,-7,23396864,294929,-37,294929,-9,23396864,332288,-10],
#[294929,-38,23396864,294929,-12,332288,25265153,360544,294929,-39,23396864,294929,-14,294929,-40,23396864,294929,-41],
#[294929,-18,23396864,294929,-42,332288,25265153,360544,294929,-39,23396864,294929,-43,294929,-44,23396864,294929,-45],
#[294929,-17,23396864,294929,-17,23396864,25265153,25265153,294929,-17,23396864,294929,-17,294929,-17,23396864,294929,-17],
#[294929,-365569,23396864,332289,-365569,332289,-398849,-398849,23396864,365569,23396864,-332289,365569,332289,-44,332289,-332289,-45],
#[294929,-365569,23396864,332289,-365569,332289,-398849,-398849,23396864,365569,23396864,-332289,365569,332289,-17,332289,-332289,-17],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-46,332289,332289,-46],
#[294929,-365569,23396864,332289,-365569,332289,-398849,-398849,23396864,365569,23396864,-332289,365569,332289,-47,332289,-332289,-20]]

private def leafBlock1 : Array (Array Int) := #[
#[294929,-365569,23396864,332289,-365569,332289,-398849,-398849,23396864,365569,23396864,-332289,365569,332289,-21,332289,-332289,-21],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,25265153],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-48,332289,332289,-49],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-50],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-51,332289,332289,-51],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-50],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-52,332289,332289,-53],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-54,332289,332289,-49],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-50],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-55,332289,332289,-53],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-50],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,25265153],
#[294929,-56,23396864,294929,-57,23396864,25265153,25265153,294929,-58,23396864,294929,-59,294929,-60,23396864,294929,-61],
#[294929,-365569,23396864,-332289,-365569,-332289,-398849,-398849,294929,-365569,23396864,-332289,-365569,-332289,-62,-332289,-332289,-62],
#[294929,-63,23396864,294929,-64,332288,25265153,360544,294929,-65,23396864,294929,-66,294929,-66,23396864,294929,-66],
#[294929,-17,23396864,294929,-17,332288,25265153,360544,294929,-17,23396864,294929,-17,294929,-17,23396864,294929,-17],
#[294929,-17,23396864,294929,-17,332288,25265153,360544,294929,-17,23396864,294929,-17,294929,-17,23396864,294929,-17],
#[294929,-17,23396864,294929,-17,23396864,25265153,25265153,294929,-17,23396864,294929,-17,294929,-17,23396864,294929,-17],
#[294929,-365569,23396864,-332289,-365569,-332289,-398849,-398849,294929,-365569,23396864,-332289,-365569,-332289,-67,-332289,-332289,-67],
#[294929,-68,23396864,294929,-17,332288,25265153,360544,294929,-68,23396864,294929,-17,294929,-69,23396864,294929,-70],
#[294929,-17,23396864,294929,-17,23396864,25265153,25265153,294929,-17,23396864,294929,-17,294929,-17,23396864,294929,-17]]

private def leafBlock2 : Array (Array Int) := #[
#[294929,-365569,23396864,332289,-365569,332289,-398849,-398849,23396864,365569,23396864,-332289,365569,332289,-71,332289,-332289,-72],
#[294929,-365569,23396864,332289,-365569,332289,-398849,-398849,23396864,365569,23396864,-332289,365569,332289,-17,332289,-332289,-17],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-73,332289,332289,-73],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,25265153],
#[294929,-365569,23396864,-332289,-365569,-332289,-398849,-398849,294929,-365569,23396864,-332289,-365569,-332289,-69,-332289,-332289,-70],
#[294929,-365569,23396864,-332289,-365569,-332289,-398849,-398849,294929,-365569,23396864,-332289,-365569,-332289,-17,-332289,-332289,-17],
#[294929,-74,23396864,294929,-74,332288,25265153,360544,294929,-74,23396864,294929,-75,294929,-74,23396864,294929,-75],
#[294929,-76,23396864,294929,-76,332288,25265153,360544,294929,-77,23396864,294929,-78,294929,-77,23396864,294929,-78],
#[-31,-27,-27,-31,-27,-32,25265153,360544,294929,-27,23396864,294929,-27,294929,-27,23396864,294929,-27],
#[294929,-17,23396864,294929,-17,23396864,25265153,25265153,294929,-17,23396864,294929,-17,294929,-17,23396864,294929,-17],
#[294929,-365569,23396864,332289,-365569,332289,-398849,-398849,23396864,365569,23396864,-332289,365569,332289,-17,332289,-332289,-17],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,-79],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-46,332289,332289,-46],
#[294929,-365569,23396864,332289,-365569,332289,-398849,-398849,23396864,365569,23396864,-332289,365569,332289,-21,332289,-332289,-21],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-47,332289,332289,-21],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-19,332289,332289,-19],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-51,332289,332289,-80],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-52,332289,332289,-81],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-82,332289,332289,-81],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-83,332289,332289,-84],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-82,332289,332289,-85]]

private def leafBlock3 : Array (Array Int) := #[
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-52,332289,332289,-86],
#[294929,-365569,23396864,332289,-365569,332289,-398849,-398849,23396864,365569,23396864,-332289,365569,332289,-23,332289,-332289,-23],
#[294929,-365569,23396864,332289,-365569,332289,-398849,-398849,23396864,365569,23396864,-332289,365569,332289,-71,332289,-332289,-72],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,25265153],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,-87],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,25265153],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,25265153],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,-88],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,25265153],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,-87],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,-89],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,-87],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,-89],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-51,332289,332289,-51],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-90],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-51,332289,332289,-91],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-92,332289,332289,-93],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-92,332289,332289,-54],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-50],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-94,332289,332289,-95],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-96,332289,332289,-96]]

private def leafBlock4 : Array (Array Int) := #[
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-97,332289,332289,-97],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-50],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-94,332289,332289,-98],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-99,332289,332289,-99],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-100,332289,332289,-97],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-50],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-52,332289,332289,-101],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-52,332289,332289,-102],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-52,332289,332289,-103],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-82,332289,332289,-95],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-104,332289,332289,-105],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-52,332289,332289,-106],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-107,332289,332289,-102],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-52,332289,332289,-103],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-82,332289,332289,-98],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-83,332289,332289,-84],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-83,332289,332289,-85],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-52,332289,332289,-103],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-108,332289,332289,-98],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-83,332289,332289,-109],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-83,332289,332289,-110]]

private def leafBlock5 : Array (Array Int) := #[
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-83,332289,332289,-85],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-52,332289,332289,-103],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-50],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-94,332289,332289,-95],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-111,332289,332289,-111],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-97,332289,332289,-97],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-50],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-92,332289,332289,-98],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-111,332289,332289,-111],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-112,332289,332289,-112],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-50],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-50],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-54,332289,332289,-98],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-111,332289,332289,-111],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-112,332289,332289,-112],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-50],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-50],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-113,332289,332289,-98],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-84],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-108,332289,332289,-95],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-114,332289,332289,-105]]

private def leafBlock6 : Array (Array Int) := #[
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-52,332289,332289,-106],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-108,332289,332289,-98],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-114,332289,332289,-105],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-114,332289,332289,-112],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-52,332289,332289,-103],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-115,332289,332289,-98],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-114,332289,332289,-105],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-114,332289,332289,-112],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-107,332289,332289,-116],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-104,332289,332289,-117],
#[294929,365569,294929,332289,365569,332289,398849,398849,294929,365569,294929,332289,365569,332289,-118,332289,332289,-119],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-120,332289,332289,-98],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-83,332289,332289,-109],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-83,332289,332289,-121],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-83,332289,332289,-85],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-52,332289,332289,-103],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-122,332289,332289,-109],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-123,332289,332289,-124],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-123,332289,332289,-85],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-125,332289,332289,-103],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-126,332289,332289,-49]]

private def leafBlock7 : Array (Array Int) := #[
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-22,332289,332289,-22],
#[23396864,365569,23396864,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-50,332289,332289,-50],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,25265153],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,25527297],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396864,332289,332289,25527297],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396865,332289,332289,25527297],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,23396865,332289,332289,25527297],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-127,332289,332289,-88],
#[294929,365569,294929,332289,365569,332289,398849,398849,23396864,365569,23396864,332289,365569,332289,-128,332289,332289,-129],
#[294929,-130,23396864,294929,-131,23396864,25265153,25265153,294929,-132,23396864,294929,-133,294929,-132,23396864,294929,-133],
#[294929,-365569,23396864,-332289,-365569,-332289,-398849,-398849,294929,-365569,23396864,-332289,-365569,-332289,-134,-332289,-332289,-135],
#[294929,-136,23396864,294929,-137,332288,25265153,360544,294929,-65,23396864,294929,-66,294929,-66,23396864,294929,-66],
#[294929,-17,23396864,294929,-17,23396864,25265153,25265153,294929,-17,23396864,294929,-17,294929,-17,23396864,294929,-17],
#[294929,-365569,23396864,-332289,-365569,-332289,-398849,-398849,294929,-365569,23396864,-332289,-365569,-332289,-67,-332289,-332289,-67],
#[294929,-17,23396864,294929,-17,23396864,25265153,25265153,294929,-17,23396864,294929,-17,294929,-17,23396864,294929,-17],
#[294929,-365569,23396864,-332289,-365569,-332289,-398849,-398849,294929,-365569,23396864,-332289,-365569,-332289,-67,-332289,-332289,-67],
#[294929,-365569,23396864,-332289,-365569,-332289,-398849,-398849,294929,-365569,23396864,-332289,-365569,-332289,-138,-332289,-332289,-138],
#[294929,-365569,23396864,-332289,-365569,-332289,-398849,-398849,294929,-365569,23396864,-332289,-365569,-332289,-17,-332289,-332289,-17],
#[294929,-74,23396864,294929,-74,332288,25265153,360544,294929,-74,23396864,294929,-75,294929,-74,23396864,294929,-75],
#[294929,-76,23396864,294929,-76,332288,25265153,360544,294929,-77,23396864,294929,-78,294929,-77,23396864,294929,-78],
#[294929,-27,23396864,294929,-27,332288,25265153,360544,294929,-27,23396864,294929,-27,294929,-27,23396864,294929,-27]]

def leafBlocks : Array (Array (Array Int)) := #[leafBlock0,leafBlock1,leafBlock2,leafBlock3,leafBlock4,leafBlock5,leafBlock6,leafBlock7]
def lowsBook : Array (Array Int) := #[
#[5320,373768,332452,307232,332452,332324,332324,328218,332640,328218,6289,5320],
#[5320,373768,26313738,307232,26313738,26313736,26313736,369672,25265165,328218,25527309,25265473],
#[4627,373768,26313738,307232,26313738,26313736,26313736,328218,25265165,328218,25527309,4627],
#[1115784520,373768,332452,1082250250,332452,332324,332324,328218,332640,328218,332641,1082230088],
#[1115784520,373768,26313738,1082250250,26313738,26313736,26313736,369672,25265165,328218,25527309,25265473],
#[23417346,373768,26313738,6155,26313738,26313736,26313736,26313736,25265165,26313736,25527309,23417344],
#[25265480,1082250248,361507,1082250250,361507,5256,4626,5256,25265165,4626,361506,25265480],
#[25265480,373768,360736,25285640,-6360,1166115976,1082229896,369672,1082237965,328218,1082229773,25265480],
#[25265480,5147,361507,5147,361507,1082229896,340480,-4626,25265165,340480,361506,25265480],
#[25265480,373768,360736,25285640,-6360,360736,1082229896,5146,5146,5776,5146,25265480],
#[5320,373768,361507,1082250250,361507,26313736,26313736,369672,25265165,328218,361506,5320],
#[1115784520,373768,26313736,307232,26313736,26313736,26313736,369672,25265165,328218,25265165,1082230088],
#[25265480,373768,361507,1082250250,361507,5256,4626,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,25285640,361507,360736,-6360,369672,1082229773,328218,361506,25265480],
#[25265480,5147,361507,5147,361507,1082229896,1082229896,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,25285640,361507,1082229896,1082229896,5146,5146,5776,361506,25265480],
#[25265480,373768,361507,25285640,361507,26313736,26313736,369672,25265165,328218,361506,25265480],
#[5320,373768,361507,307232,361507,26313736,26313736,369672,25265165,328218,361506,5320],
#[25265480,5147,361507,5147,361507,-4626,-4626,5146,5146,5776,361506,25265480],
#[25265480,5147,361507,5147,361507,-6360,-6360,5146,5146,5776,361506,25265480],
#[25265480,5147,361507,5147,361507,26313736,26313736,5146,5146,5776,361506,25265480],
#[25265480,5147,361507,5147,361507,-4425,-4708,5776,5146,5776,361506,25265480],
#[25265480,5147,361507,5147,361507,26313864,26313864,5146,5146,5776,361506,25265480],
#[5320,373768,361507,25285642,361507,5256,4626,369672,25265165,328218,361506,5320],
#[1082230088,373768,361507,1082250248,361507,1166115848,-6360,369672,1082229773,328218,361506,1082230088],
#[25527624,373768,361507,25285642,361507,26313864,26313864,369672,1082229773,328218,361506,25527624],
#[25527624,373768,361507,25285642,361507,26313864,26313864,369672,25273357,328218,361506,25527624],
#[1082230088,373768,361507,25285642,361507,26313864,26313864,369672,25273357,328218,361506,1082230088],
#[25265480,25285640,26313736,25285640,26313736,26313736,26313736,26313736,25265165,26313736,361506,25265480],
#[25265480,25285640,26313736,25285640,26313736,26313736,26313736,26313736,25265165,26313736,25265165,25265480],
#[25527624,373768,6353,25285642,6353,26313864,26313864,369672,25273357,328218,6289,25527624],
#[25527624,25547784,361507,25285642,361507,26313864,26313864,26321928,25273357,26321928,361506,25527624],
#[5320,373768,332452,307232,332452,332324,332324,328218,332640,328218,332641,5320],
#[1115784520,373768,332452,307232,332452,332324,332324,328218,332640,328218,332641,1082230088],
#[1115784520,373768,26313738,307232,26313738,26313736,26313736,369672,25265165,328218,25527309,25265473],
#[23417346,373768,26313738,6155,26313738,26313736,26313736,328218,25265165,328218,25527309,23417344],
#[25265480,373768,360736,25285640,-6360,360736,1082229896,369672,1082237965,328218,1082229773,25265480],
#[5320,373768,26313736,307232,26313736,26313736,26313736,369672,25265165,328218,361506,5320],
#[25265480,373768,361507,1082250248,361507,5256,4626,369672,25265165,328218,361506,25265480],
#[25265480,5147,361507,5147,361507,-4626,340480,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,25285640,361507,360736,-6360,5146,5146,5776,361506,25265480],
#[1082230088,373768,361507,307232,361507,26313736,26313736,369672,25265165,328218,361506,1082230088],
#[25265480,373768,361507,25285640,361507,-6360,-6360,369672,1082229773,328218,361506,25265480],
#[25265480,5147,361507,5147,361507,-4626,-4626,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,25285640,361507,-6360,-6360,5146,5146,5776,361506,25265480],
#[25265480,373768,361507,25285640,361507,-4425,-4708,328218,25265165,328218,361506,25265480],
#[25265480,5147,361507,5147,361507,5256,4626,5146,5146,5776,361506,25265480],
#[25265480,5147,361507,5147,361507,-4626,-4626,5776,5146,5776,361506,25265480],
#[25265480,5147,361507,5147,361507,-6360,-6360,5776,5146,5776,361506,25265480],
#[25265480,5147,361507,5147,361507,26313864,26313864,5776,5146,5776,361506,25265480],
#[25265480,5147,361507,5147,361507,26313736,26313736,5776,5146,5776,361506,25265480],
#[25269576,5147,365603,5147,365603,26317832,26317832,5776,5146,5776,365602,25269576],
#[25527617,5147,361507,5147,361507,-4425,-19285522,5776,5146,5776,361506,25527617],
#[25265480,5147,361507,5147,361507,-4425,-4626,5776,5146,5776,361506,25265480],
#[25269576,5147,365603,5147,365603,-4425,-19023442,5776,5146,5776,365602,25269576],
#[25265480,373768,361507,25285642,361507,1166115848,-4626,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,1082250250,361507,1166115848,-4626,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,25285642,361507,1166115976,-4626,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,1082250248,361507,1166115976,-6360,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,1082250250,361507,26313864,26313864,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,1082250248,361507,26313864,26313864,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,1082250248,361507,1082229896,1082229896,369672,1082229773,328218,361506,25265480],
#[1082230088,373768,361507,1082250250,361507,1166115976,-4626,369672,1082229773,328218,361506,1082230088],
#[1082230088,373768,361507,1082250250,361507,1166115976,-365697,369672,1082237965,328218,361506,1082230088],
#[1082230088,373768,361507,1082250250,361507,1082229896,1082229896,369672,1082229773,328218,361506,1082230088],
#[1082230088,373768,361507,1082250250,361507,1082229896,1082229896,369672,1082237965,328218,361506,1082230088],
#[25265480,373768,361507,25285640,361507,-4425,-4708,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,25285642,361507,26313736,26313736,369672,25265165,328218,361506,25265480],
#[25265480,5147,361507,5147,361507,26313864,26313864,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,25285640,361507,26313864,26313864,5146,5146,5776,361506,25265480],
#[25265480,5147,361507,5147,361507,26313736,26313736,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,25285640,361507,26313736,26313736,5146,5146,5776,361506,25265480],
#[25265480,373768,361507,25285640,361507,26313736,26313736,328218,25265165,328218,361506,25265480],
#[25265480,373768,361507,25285640,6465,26313736,6465,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,25285640,6465,26313736,6465,369672,25265165,6465,361506,25265480],
#[25527624,373768,361507,25285642,361507,26313736,26313736,369672,25265165,328218,361506,25527624],
#[25265480,373768,361507,25285642,361507,26313864,26313864,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,25285640,361507,26313864,26313864,369672,25273357,328218,361506,25265480],
#[25265473,25285633,361507,25285633,361507,-26313737,26575873,369672,25265165,327771,361506,25265473],
#[25265473,5147,361507,5147,361507,26313736,26313736,5146,5146,5776,361506,25265473],
#[25527617,5147,361507,5147,361507,26313736,26313736,5146,5146,5776,361506,25527617],
#[25269576,5147,365603,5147,365603,4626,4626,5776,5146,5776,365602,25269576],
#[25269576,5147,365603,5147,365603,26317960,26317960,5776,5146,5776,365602,25269576],
#[25527617,5147,361507,5147,361507,26313864,26313864,5776,5146,5776,361506,25527617],
#[25527617,5147,361507,5147,361507,-6360,26576001,5776,5146,5776,361506,25527617],
#[25527617,5147,361507,5147,361507,26313736,26575873,5776,5146,5776,361506,25527617],
#[25265473,25285633,361507,25285633,361507,26313736,26575873,5146,5146,5776,361506,25265473],
#[25265473,25285633,361507,25285633,361507,-6360,26575873,5146,5146,5776,361506,25265473],
#[25265473,25285633,361507,25285633,361507,26313737,26575873,5146,5146,5776,361506,25265473],
#[25265480,5147,6360,5147,6360,6360,6360,5776,5146,5776,361506,25265480],
#[25265473,5147,361507,5147,361507,26313736,26575873,5776,5146,5776,361506,25265473],
#[25265480,5147,361507,5147,361507,4626,5256,5776,5146,5776,361506,25265480],
#[25265473,5147,6360,5147,6360,6360,6360,5776,5146,5776,361506,25265473],
#[25265480,5147,361507,5147,361507,4626,4626,5776,5146,5776,361506,25265480],
#[25527617,5147,6360,5147,6360,6360,6360,5776,5146,5776,361506,25527617],
#[365889,5147,361507,5147,361507,26313736,26313736,5776,5146,5776,361506,365889],
#[365889,5147,361507,5147,361507,26313864,26313864,5776,5146,5776,361506,365889],
#[25527617,5147,361507,5147,361507,-6360,-6360,5776,5146,5776,361506,25527617],
#[365889,5147,361507,5147,361507,-4425,-4626,5776,5146,5776,361506,365889],
#[365889,5147,361507,5147,361507,4626,4626,5776,5146,5776,361506,365889],
#[25527617,5147,361507,5147,361507,26313736,26313736,5776,5146,5776,361506,25527617],
#[25527617,5147,361507,5147,361507,-4425,-4690,5776,5146,5776,361506,25527617],
#[25527617,5147,361507,5147,361507,-4425,26575873,5776,5146,5776,361506,25527617],
#[365889,5147,365603,5147,365603,26317832,26317832,5776,5146,5776,365602,365889],
#[365889,5147,361507,5147,361507,-4425,-4690,5776,5146,5776,361506,365889],
#[25527617,5147,361507,5147,361507,26313737,26575873,5776,5146,5776,361506,25527617],
#[25269576,5147,365603,5147,365603,23396869,-4626,5776,5146,5776,365602,25269576],
#[25269576,5147,365603,5147,365603,4626,5256,5776,5146,5776,365602,25269576],
#[25527617,5147,361507,5147,361507,25527425,26576001,5776,5146,5776,361506,25527617],
#[25527617,5147,361507,5147,361507,26313864,26576001,5776,5146,5776,361506,25527617],
#[365889,5147,361507,5147,361507,-4425,-4708,5776,5146,5776,361506,365889],
#[365889,5147,361507,5147,361507,-6361,-6361,5776,5146,5776,361506,365889],
#[25265480,5147,361507,5147,361507,-6361,-6361,5776,5146,5776,361506,25265480],
#[365889,5147,365603,5147,365603,-6361,-6361,5776,5146,5776,365602,365889],
#[25269576,5147,365603,5147,365603,-4425,-4626,5776,5146,5776,365602,25269576],
#[25527617,5147,361507,5147,361507,-6360,26575873,5776,5146,5776,361506,25527617],
#[365889,5147,361507,5147,361507,26313737,26575873,5776,5146,5776,361506,365889],
#[365889,5147,365603,5147,365603,23396869,-6361,5776,5146,5776,365602,365889],
#[365889,5147,361507,5147,361507,-6361,26575873,5776,5146,5776,361506,365889],
#[25269576,5147,365603,5147,365603,-6361,-6361,5776,5146,5776,365602,25269576],
#[25527617,5147,361507,5147,361507,26313865,26576001,5776,5146,5776,361506,25527617],
#[25269576,5147,365603,5147,365603,23405061,23405057,5776,5146,5776,365602,25269576],
#[25269576,5147,365603,5147,365603,23405061,-6361,5776,5146,5776,365602,25269576],
#[25527617,5147,361507,5147,361507,-4425,26576001,5776,5146,5776,361506,25527617],
#[25269576,5147,365603,5147,365603,23396869,-6361,5776,5146,5776,365602,25269576],
#[25265480,5147,361507,5147,361507,-18191496,-4626,5776,5146,5776,361506,25265480],
#[25269576,5147,365603,5147,365603,23396869,-4626,328218,25269261,328218,365602,25269576],
#[25269576,373768,365603,25285640,365603,23396869,-26317832,328218,25269261,328218,365602,25269576],
#[25265473,25285633,361507,25285633,361507,-4425,26575873,369673,25265165,327771,361506,25265473],
#[1082230088,373768,361507,1082250250,361507,1166115848,-4626,369672,25265165,328218,361506,1082230088],
#[1082230088,373768,361507,1082250250,361507,1166115848,-365697,369672,25265165,328218,361506,1082230088],
#[25265480,373768,361507,1082250250,361507,1166115976,-4626,369672,25265165,328218,361506,25265480],
#[25265480,373768,361507,1082250248,361507,1166115976,-6360,369672,1082229773,328218,361506,25265480],
#[25265480,373768,361507,1082250248,361507,-365697,-365697,369672,1082229773,328218,361506,25265480],
#[25265480,373768,361507,1082250248,361507,-6360,-6360,369672,1082229773,328218,361506,25265480],
#[1082230088,373768,361507,1082250250,361507,1166115976,1082229896,369672,1082229773,328218,361506,1082230088],
#[1082230088,373768,361507,1082250250,361507,1166115976,1082229896,369672,1082237965,328218,361506,1082230088],
#[25265480,373768,361507,25285640,361507,26313864,26313864,369672,25265165,328218,361506,25265480]
]
def trigAll : A023393M5.TickTable := .node ⟨1687,3013,215480⟩ (.node ⟨1277,3004,165800⟩ (.node ⟨1140,1643,499796⟩ (.node ⟨1124,3030,104989⟩ (.node ⟨1074,3050,54394⟩ (.node ⟨1074,2603,251966⟩ (.node ⟨1000,2603,241726⟩ (.node ⟨1000,1960,431035⟩ (.node ⟨1000,1823,471555⟩ .empty .empty) (.node ⟨1000,2193,364628⟩ .empty .empty)) (.node ⟨1000,2910,111256⟩ (.node ⟨1000,2808,164239⟩ .empty .empty) (.node ⟨1074,1687,499765⟩ .empty .empty))) (.node ⟨1074,3004,93282⟩ (.node ⟨1074,2910,144037⟩ (.node ⟨1074,2808,185278⟩ .empty .empty) (.node ⟨1074,2961,118989⟩ .empty .empty)) (.node ⟨1074,3030,73782⟩ (.node ⟨1074,3013,87008⟩ .empty .empty) .empty))) (.node ⟨1120,3050,90636⟩ (.node ⟨1120,2961,137667⟩ (.node ⟨1120,1823,454679⟩ (.node ⟨1120,1755,472705⟩ .empty .empty) (.node ⟨1120,2910,158944⟩ .empty .empty)) (.node ⟨1120,3030,102949⟩ (.node ⟨1120,3013,112417⟩ .empty .empty) .empty)) (.node ⟨1124,1687,490576⟩ (.node ⟨1120,3097,51747⟩ (.node ⟨1120,3087,62036⟩ .empty .empty) (.node ⟨1124,1669,495582⟩ .empty .empty)) (.node ⟨1124,3013,114256⟩ (.node ⟨1124,2987,127223⟩ .empty .empty) .empty)))) (.node ⟨1133,3021,114146⟩ (.node ⟨1127,3022,110862⟩ (.node ⟨1127,1652,499781⟩ (.node ⟨1124,3050,92993⟩ (.node ⟨1124,3031,104420⟩ .empty .empty) (.node ⟨1124,3087,65550⟩ .empty .empty)) (.node ⟨1127,3013,115606⟩ (.node ⟨1127,2961,140140⟩ .empty .empty) (.node ⟨1127,3021,111399⟩ .empty .empty))) (.node ⟨1127,3050,94710⟩ (.node ⟨1127,3031,105923⟩ (.node ⟨1127,3030,106482⟩ .empty .empty) (.node ⟨1127,3040,100758⟩ .empty .empty)) (.node ⟨1133,1652,498633⟩ (.node ⟨1127,3087,68049⟩ .empty .empty) .empty))) (.node ⟨1139,3013,120770⟩ (.node ⟨1133,3040,103845⟩ (.node ⟨1133,3030,109379⟩ (.node ⟨1133,3022,113625⟩ .empty .empty) (.node ⟨1133,3031,108838⟩ .empty .empty)) (.node ⟨1139,1652,497491⟩ (.node ⟨1133,3050,98020⟩ .empty .empty) .empty)) (.node ⟨1139,3031,111640⟩ (.node ⟨1139,3022,116288⟩ (.node ⟨1139,3021,116794⟩ .empty .empty) (.node ⟨1139,3030,112165⟩ .empty .empty)) (.node ⟨1139,3050,101182⟩ (.node ⟨1139,3040,106806⟩ .empty .empty) .empty))))) (.node ⟨1175,2987,145089⟩ (.node ⟨1149,3087,83754⟩ (.node ⟨1149,1669,490974⟩ (.node ⟨1140,3031,112097⟩ (.node ⟨1140,3022,116722⟩ (.node ⟨1140,3013,121185⟩ .empty .empty) (.node ⟨1140,3030,112619⟩ .empty .empty)) (.node ⟨1140,3050,101696⟩ (.node ⟨1140,3040,107287⟩ .empty .empty) (.node ⟨1149,1652,495600⟩ .empty .empty))) (.node ⟨1149,3030,116585⟩ (.node ⟨1149,2987,136526⟩ (.node ⟨1149,1687,486124⟩ .empty .empty) (.node ⟨1149,3013,124814⟩ .empty .empty)) (.node ⟨1149,3050,106159⟩ (.node ⟨1149,3031,116084⟩ .empty .empty) .empty))) (.node ⟨1151,3040,112386⟩ (.node ⟨1151,3022,121340⟩ (.node ⟨1151,1652,495224⟩ (.node ⟨1151,1643,497684⟩ .empty .empty) (.node ⟨1151,3013,125597⟩ .empty .empty)) (.node ⟨1151,3031,116942⟩ (.node ⟨1151,3030,117438⟩ .empty .empty) .empty)) (.node ⟨1175,1687,481584⟩ (.node ⟨1151,3087,85006⟩ (.node ⟨1151,3050,107115⟩ .empty .empty) (.node ⟨1175,1652,490756⟩ .empty .empty)) (.node ⟨1175,2961,155137⟩ (.node ⟨1175,2910,173394⟩ .empty .empty) .empty)))) (.node ⟨1180,3139,66756⟩ (.node ⟨1175,3147,55272⟩ (.node ⟨1175,3087,98454⟩ (.node ⟨1175,3030,126966⟩ (.node ⟨1175,3013,134391⟩ .empty .empty) (.node ⟨1175,3050,117692⟩ .empty .empty)) (.node ⟨1175,3097,92617⟩ (.node ⟨1175,3092,95578⟩ .empty .empty) (.node ⟨1175,3139,62712⟩ .empty .empty))) (.node ⟨1180,3030,128804⟩ (.node ⟨1180,2961,156530⟩ (.node ⟨1180,1755,463456⟩ .empty .empty) (.node ⟨1180,3013,136097⟩ .empty .empty)) (.node ⟨1180,3087,100954⟩ (.node ⟨1180,3050,119715⟩ .empty .empty) .empty))) (.node ⟨1240,3030,147828⟩ (.node ⟨1240,2808,215899⟩ (.node ⟨1240,1823,438909⟩ (.node ⟨1240,1755,454542⟩ .empty .empty) (.node ⟨1240,1960,408365⟩ .empty .empty)) (.node ⟨1240,3013,153898⟩ (.node ⟨1240,2910,187090⟩ .empty .empty) .empty)) (.node ⟨1277,1687,464550⟩ (.node ⟨1240,3097,121365⟩ (.node ⟨1240,3087,125631⟩ .empty .empty) (.node ⟨1240,3181,77474⟩ .empty .empty)) (.node ⟨1277,2910,193638⟩ (.node ⟨1277,2808,220711⟩ .empty .empty) .empty)))))) (.node ⟨1643,3022,210758⟩ (.node ⟨1539,3097,185452⟩ (.node ⟨1480,1687,433360⟩ (.node ⟨1414,2808,234353⟩ (.node ⟨1277,3097,133705⟩ (.node ⟨1277,3030,157399⟩ (.node ⟨1277,3013,162934⟩ .empty .empty) (.node ⟨1277,3087,137469⟩ .empty .empty)) (.node ⟨1414,1480,485335⟩ (.node ⟨1277,3181,97061⟩ .empty .empty) (.node ⟨1414,2603,275324⟩ .empty .empty))) (.node ⟨1414,3087,168947⟩ (.node ⟨1414,3013,187982⟩ (.node ⟨1414,2828,230125⟩ .empty .empty) (.node ⟨1414,3030,183751⟩ .empty .empty)) (.node ⟨1414,3181,141780⟩ (.node ⟨1414,3113,161825⟩ .empty .empty) .empty))) (.node ⟨1480,3087,179680⟩ (.node ⟨1480,2808,239084⟩ (.node ⟨1480,2193,347076⟩ (.node ⟨1480,1960,386058⟩ .empty .empty) (.node ⟨1480,2603,277050⟩ .empty .empty)) (.node ⟨1480,3030,192923⟩ (.node ⟨1480,3013,196736⟩ .empty .empty) .empty)) (.node ⟨1539,3013,203255⟩ (.node ⟨1539,2910,223590⟩ (.node ⟨1480,3181,155876⟩ .empty .empty) (.node ⟨1539,3004,205091⟩ .empty .empty)) (.node ⟨1539,3087,187641⟩ (.node ⟨1539,3030,199752⟩ .empty .empty) .empty)))) (.node ⟨1635,3030,208675⟩ (.node ⟨1618,3092,195429⟩ (.node ⟨1618,3013,210423⟩ (.node ⟨1539,3181,166150⟩ (.node ⟨1539,3113,181906⟩ .empty .empty) (.node ⟨1618,2961,219866⟩ .empty .empty)) (.node ⟨1618,3050,203507⟩ (.node ⟨1618,3030,207267⟩ .empty .empty) (.node ⟨1618,3087,196405⟩ .empty .empty))) (.node ⟨1618,3147,184433⟩ (.node ⟨1618,3113,191291⟩ (.node ⟨1618,3097,194450⟩ .empty .empty) (.node ⟨1618,3139,186065⟩ .empty .empty)) (.node ⟨1635,3022,210133⟩ (.node ⟨1618,3181,177361⟩ .empty .empty) .empty))) (.node ⟨1635,3139,187951⟩ (.node ⟨1635,3087,198050⟩ (.node ⟨1635,3040,206842⟩ (.node ⟨1635,3031,208492⟩ .empty .empty) (.node ⟨1635,3050,204995⟩ .empty .empty)) (.node ⟨1635,3128,190123⟩ (.node ⟨1635,3118,192080⟩ .empty .empty) .empty)) (.node ⟨1635,3170,181717⟩ (.node ⟨1635,3160,183747⟩ (.node ⟨1635,3149,185958⟩ .empty .empty) (.node ⟨1635,3164,182937⟩ .empty .empty)) (.node ⟨1643,3021,210938⟩ (.node ⟨1635,3181,179462⟩ .empty .empty) .empty))))) (.node ⟨1652,3113,194735⟩ (.node ⟨1648,3050,206086⟩ (.node ⟨1643,3164,183851⟩ (.node ⟨1643,3050,205672⟩ (.node ⟨1643,3031,209133⟩ (.node ⟨1643,3030,209314⟩ .empty .empty) (.node ⟨1643,3040,207499⟩ .empty .empty)) (.node ⟨1643,3149,186838⟩ (.node ⟨1643,3139,188808⟩ .empty .empty) (.node ⟨1643,3160,184651⟩ .empty .empty))) (.node ⟨1648,3030,209707⟩ (.node ⟨1643,3181,180417⟩ (.node ⟨1643,3170,182645⟩ .empty .empty) (.node ⟨1648,3022,211141⟩ .empty .empty)) (.node ⟨1648,3040,207903⟩ (.node ⟨1648,3031,209527⟩ .empty .empty) .empty))) (.node ⟨1652,3021,211622⟩ (.node ⟨1648,3181,181003⟩ (.node ⟨1648,3160,185207⟩ (.node ⟨1648,3149,187378⟩ .empty .empty) (.node ⟨1648,3170,183215⟩ .empty .empty)) (.node ⟨1652,3013,213042⟩ (.node ⟨1652,2987,217608⟩ .empty .empty) .empty)) (.node ⟨1652,3040,208221⟩ (.node ⟨1652,3030,210016⟩ (.node ⟨1652,3022,211444⟩ .empty .empty) (.node ⟨1652,3031,209837⟩ .empty .empty)) (.node ⟨1652,3087,199619⟩ (.node ⟨1652,3050,206414⟩ .empty .empty) .empty)))) (.node ⟨1654,3097,197937⟩ (.node ⟨1652,3164,184856⟩ (.node ⟨1652,3147,188195⟩ (.node ⟨1652,3128,191872⟩ (.node ⟨1652,3118,193784⟩ .empty .empty) (.node ⟨1652,3139,189750⟩ .empty .empty)) (.node ⟨1652,3160,185646⟩ (.node ⟨1652,3149,187805⟩ .empty .empty) .empty)) (.node ⟨1654,3030,210170⟩ (.node ⟨1652,3181,181466⟩ (.node ⟨1652,3170,183665⟩ .empty .empty) (.node ⟨1654,3013,213188⟩ .empty .empty)) (.node ⟨1654,3087,199799⟩ (.node ⟨1654,3050,206577⟩ .empty .empty) .empty))) (.node ⟨1669,3160,187458⟩ (.node ⟨1654,3181,181696⟩ (.node ⟨1654,3136,190535⟩ (.node ⟨1654,3113,194927⟩ .empty .empty) (.node ⟨1654,3139,189956⟩ .empty .empty)) (.node ⟨1669,3031,211118⟩ (.node ⟨1669,3013,214257⟩ .empty .empty) .empty)) (.node ⟨1687,2961,224177⟩ (.node ⟨1687,2808,248494⟩ (.node ⟨1669,3181,183378⟩ .empty .empty) (.node ⟨1687,2910,232477⟩ .empty .empty)) (.node ⟨1687,3004,217003⟩ (.node ⟨1687,2987,219860⟩ .empty .empty) .empty))))))) (.node ⟨3021,3181,208407⟩ (.node ⟨2808,3181,213237⟩ (.node ⟨1823,3796,39656⟩ (.node ⟨1755,3030,216868⟩ (.node ⟨1687,3118,197050⟩ (.node ⟨1687,3087,202626⟩ (.node ⟨1687,3031,212408⟩ (.node ⟨1687,3030,212579⟩ .empty .empty) (.node ⟨1687,3050,209128⟩ .empty .empty)) (.node ⟨1687,3097,200841⟩ (.node ⟨1687,3092,201735⟩ .empty .empty) (.node ⟨1687,3113,197958⟩ .empty .empty))) (.node ⟨1687,3181,185309⟩ (.node ⟨1687,3139,193200⟩ (.node ⟨1687,3136,193754⟩ .empty .empty) (.node ⟨1687,3160,189288⟩ .empty .empty)) (.node ⟨1755,3013,219548⟩ (.node ⟨1755,2961,227601⟩ .empty .empty) .empty))) (.node ⟨1823,2910,237482⟩ (.node ⟨1755,3113,203396⟩ (.node ⟨1755,3087,207689⟩ (.node ⟨1755,3050,213682⟩ .empty .empty) (.node ⟨1755,3097,206046⟩ .empty .empty)) (.node ⟨1755,3181,191809⟩ (.node ⟨1755,3139,199030⟩ .empty .empty) .empty)) (.node ⟨1823,3097,210340⟩ (.node ⟨1823,3030,220357⟩ (.node ⟨1823,3013,222843⟩ .empty .empty) (.node ⟨1823,3087,211859⟩ .empty .empty)) (.node ⟨1823,3181,197220⟩ (.node ⟨1823,3113,207893⟩ .empty .empty) .empty)))) (.node ⟨2193,3181,213552⟩ (.node ⟨1960,3113,214631⟩ (.node ⟨1960,2828,249983⟩ (.node ⟨1960,2603,275390⟩ (.node ⟨1960,1960,340844⟩ .empty .empty) (.node ⟨1960,2808,252317⟩ .empty .empty)) (.node ⟨1960,3030,225382⟩ (.node ⟨1960,3013,227533⟩ .empty .empty) (.node ⟨1960,3087,218046⟩ .empty .empty))) (.node ⟨2193,3013,230919⟩ (.node ⟨1960,3796,92888⟩ (.node ⟨1960,3181,205480⟩ .empty .empty) (.node ⟨2193,2828,248683⟩ .empty .empty)) (.node ⟨2193,3113,220739⟩ (.node ⟨2193,3087,223429⟩ .empty .empty) .empty))) (.node ⟨2603,3796,164369⟩ (.node ⟨2603,3087,222402⟩ (.node ⟨2603,2828,238704⟩ (.node ⟨2193,3796,132909⟩ .empty .empty) (.node ⟨2603,3013,227292⟩ .empty .empty)) (.node ⟨2603,3181,215913⟩ (.node ⟨2603,3113,220638⟩ .empty .empty) .empty)) (.node ⟨2808,3013,222198⟩ (.node ⟨2635,3796,165771⟩ (.node ⟨2635,3181,215637⟩ .empty .empty) (.node ⟨2808,3004,222651⟩ .empty .empty)) (.node ⟨2808,3113,216981⟩ (.node ⟨2808,3087,218370⟩ .empty .empty) .empty))))) (.node ⟨3004,3796,175319⟩ (.node ⟨2961,3097,213733⟩ (.node ⟨2910,3113,214456⟩ (.node ⟨2910,3013,219006⟩ (.node ⟨2828,3181,212867⟩ (.node ⟨2808,3796,171609⟩ .empty .empty) (.node ⟨2828,3796,172116⟩ .empty .empty)) (.node ⟨2910,3092,215441⟩ (.node ⟨2910,3087,215673⟩ .empty .empty) (.node ⟨2910,3097,215208⟩ .empty .empty))) (.node ⟨2961,3050,215736⟩ (.node ⟨2910,3796,173877⟩ (.node ⟨2910,3181,211164⟩ .empty .empty) (.node ⟨2961,3013,217258⟩ .empty .empty)) (.node ⟨2961,3092,213950⟩ (.node ⟨2961,3087,214166⟩ .empty .empty) .empty))) (.node ⟨2987,3050,214868⟩ (.node ⟨2961,3181,209959⟩ (.node ⟨2961,3136,212012⟩ (.node ⟨2961,3113,213033⟩ .empty .empty) (.node ⟨2961,3139,211877⟩ .empty .empty)) (.node ⟨2987,3031,215624⟩ (.node ⟨2961,3796,174732⟩ .empty .empty) .empty)) (.node ⟨2987,3796,175101⟩ (.node ⟨2987,3160,210237⟩ (.node ⟨2987,3139,211154⟩ .empty .empty) (.node ⟨2987,3181,209304⟩ .empty .empty)) (.node ⟨3004,3181,208861⟩ (.node ⟨3004,3004,216046⟩ .empty .empty) .empty)))) (.node ⟨3013,3139,210404⟩ (.node ⟨3013,3087,212525⟩ (.node ⟨3013,3031,214700⟩ (.node ⟨3013,3022,215039⟩ (.node ⟨3013,3013,215375⟩ .empty .empty) (.node ⟨3013,3030,214738⟩ .empty .empty)) (.node ⟨3013,3050,213975⟩ (.node ⟨3013,3040,214358⟩ .empty .empty) (.node ⟨3013,3068,213275⟩ .empty .empty))) (.node ⟨3013,3118,211272⟩ (.node ⟨3013,3097,212124⟩ (.node ⟨3013,3092,212325⟩ .empty .empty) (.node ⟨3013,3113,211477⟩ .empty .empty)) (.node ⟨3013,3136,210529⟩ (.node ⟨3013,3128,210861⟩ .empty .empty) .empty))) (.node ⟨3013,3796,175428⟩ (.node ⟨3013,3164,209351⟩ (.node ⟨3013,3149,209986⟩ (.node ⟨3013,3147,210070⟩ .empty .empty) (.node ⟨3013,3160,209521⟩ .empty .empty)) (.node ⟨3013,3181,208622⟩ (.node ⟨3013,3170,209095⟩ .empty .empty) .empty)) (.node ⟨3021,3149,209755⟩ (.node ⟨3021,3040,214073⟩ (.node ⟨3021,3031,214410⟩ .empty .empty) (.node ⟨3021,3050,213695⟩ .empty .empty)) (.node ⟨3021,3170,208874⟩ (.node ⟨3021,3160,209295⟩ .empty .empty) .empty)))))) (.node ⟨3068,3118,209530⟩ (.node ⟨3031,3128,210314⟩ (.node ⟨3030,3097,211576⟩ (.node ⟨3022,3796,175531⟩ (.node ⟨3022,3149,209726⟩ (.node ⟨3021,5013,14618⟩ (.node ⟨3021,3796,175520⟩ .empty .empty) (.node ⟨3022,3022,214708⟩ .empty .empty)) (.node ⟨3022,3170,208846⟩ (.node ⟨3022,3160,209267⟩ .empty .empty) (.node ⟨3022,3181,208380⟩ .empty .empty))) (.node ⟨3030,3050,213377⟩ (.node ⟨3030,3031,214082⟩ (.node ⟨3022,5013,15500⟩ .empty .empty) (.node ⟨3030,3040,213750⟩ .empty .empty)) (.node ⟨3030,3087,211966⟩ (.node ⟨3030,3068,212697⟩ .empty .empty) .empty))) (.node ⟨3030,3160,209039⟩ (.node ⟨3030,3139,209900⟩ (.node ⟨3030,3118,210746⟩ (.node ⟨3030,3113,210945⟩ .empty .empty) (.node ⟨3030,3128,210345⟩ .empty .empty)) (.node ⟨3030,3149,209492⟩ (.node ⟨3030,3147,209574⟩ .empty .empty) .empty)) (.node ⟨3030,3796,175618⟩ (.node ⟨3030,3170,208623⟩ (.node ⟨3030,3164,208873⟩ .empty .empty) (.node ⟨3030,3181,208161⟩ .empty .empty)) (.node ⟨3031,3118,210715⟩ (.node ⟨3030,5013,21256⟩ .empty .empty) .empty)))) (.node ⟨3040,3796,175722⟩ (.node ⟨3031,5013,21866⟩ (.node ⟨3031,3164,208844⟩ (.node ⟨3031,3149,209462⟩ (.node ⟨3031,3139,209870⟩ .empty .empty) (.node ⟨3031,3160,209010⟩ .empty .empty)) (.node ⟨3031,3181,208134⟩ (.node ⟨3031,3170,208595⟩ .empty .empty) (.node ⟨3031,3796,175629⟩ .empty .empty))) (.node ⟨3040,3160,208749⟩ (.node ⟨3040,3139,209598⟩ (.node ⟨3040,3128,210037⟩ .empty .empty) (.node ⟨3040,3149,209196⟩ .empty .empty)) (.node ⟨3040,3181,207885⟩ (.node ⟨3040,3170,208340⟩ .empty .empty) .empty))) (.node ⟨3050,3149,208896⟩ (.node ⟨3050,3128,209724⟩ (.node ⟨3050,3097,210917⟩ (.node ⟨3040,5013,26713⟩ .empty .empty) (.node ⟨3050,3118,210113⟩ .empty .empty)) (.node ⟨3050,3147,208976⟩ (.node ⟨3050,3139,209293⟩ .empty .empty) .empty)) (.node ⟨3050,3181,207605⟩ (.node ⟨3050,3164,208296⟩ (.node ⟨3050,3160,208457⟩ .empty .empty) (.node ⟨3050,3170,208053⟩ .empty .empty)) (.node ⟨3050,5013,31184⟩ (.node ⟨3050,3796,175821⟩ .empty .empty) .empty))))) (.node ⟨3136,5013,55509⟩ (.node ⟨3092,5013,45035⟩ (.node ⟨3087,3139,208128⟩ (.node ⟨3068,3796,175982⟩ (.node ⟨3068,3160,207920⟩ (.node ⟨3068,3139,208733⟩ .empty .empty) (.node ⟨3068,3181,207091⟩ .empty .empty)) (.node ⟨3087,3097,209659⟩ (.node ⟨3068,5013,37829⟩ .empty .empty) (.node ⟨3087,3118,208902⟩ .empty .empty))) (.node ⟨3087,5013,43647⟩ (.node ⟨3087,3181,206535⟩ (.node ⟨3087,3160,207340⟩ .empty .empty) (.node ⟨3087,3796,176133⟩ .empty .empty)) (.node ⟨3092,3796,176169⟩ (.node ⟨3092,3181,206386⟩ .empty .empty) .empty))) (.node ⟨3118,3164,206219⟩ (.node ⟨3097,5013,46374⟩ (.node ⟨3097,3181,206237⟩ (.node ⟨3097,3147,207511⟩ .empty .empty) (.node ⟨3097,3796,176203⟩ .empty .empty)) (.node ⟨3113,5013,50372⟩ (.node ⟨3113,3796,176305⟩ .empty .empty) .empty)) (.node ⟨3128,3181,205288⟩ (.node ⟨3118,3796,176334⟩ (.node ⟨3118,3181,205598⟩ .empty .empty) (.node ⟨3118,5013,51544⟩ .empty .empty)) (.node ⟨3136,3181,205037⟩ (.node ⟨3128,5013,53793⟩ .empty .empty) .empty)))) (.node ⟨3160,3170,204647⟩ (.node ⟨3139,5013,56134⟩ (.node ⟨3139,3170,205332⟩ (.node ⟨3139,3160,205682⟩ (.node ⟨3139,3147,206132⟩ .empty .empty) (.node ⟨3139,3164,205543⟩ .empty .empty)) (.node ⟨3139,3796,176440⟩ (.node ⟨3139,3181,204943⟩ .empty .empty) .empty)) (.node ⟨3149,3181,204625⟩ (.node ⟨3147,5013,57760⟩ (.node ⟨3147,3796,176475⟩ .empty .empty) (.node ⟨3149,3170,205008⟩ .empty .empty)) (.node ⟨3160,3160,204985⟩ (.node ⟨3149,5013,58157⟩ .empty .empty) .empty))) (.node ⟨3170,3181,203946⟩ (.node ⟨3164,3796,176536⟩ (.node ⟨3160,3796,176523⟩ (.node ⟨3160,3181,204271⟩ .empty .empty) (.node ⟨3160,5013,60278⟩ .empty .empty)) (.node ⟨3170,3170,204315⟩ (.node ⟨3164,5013,61025⟩ .empty .empty) .empty)) (.node ⟨3181,5013,64064⟩ (.node ⟨3181,3181,203583⟩ (.node ⟨3170,5013,62122⟩ .empty .empty) (.node ⟨3181,3796,176582⟩ .empty .empty)) (.node ⟨3796,5013,116458⟩ (.node ⟨3793,5013,116333⟩ .empty .empty) .empty)))))))
end A023393HighestPackedAtlas

namespace A023393UnifiedHighestAngular
open A023393M5 A023393SortedAtlas A023393HighestPackedAtlas A023393HighestIntegerEvaluator
open A023393HighestPackedSoundness A023393HighestChartCosts
open A023393HighestPersistentCuts A023393HighestCornerBridge
noncomputable section

def box (l : Nat) : RadialBox :=
  let x := boxBook[l]?.getD (#[],#[])
  ⟨fun p => x.1[p]?.getD 0,fun p => x.2[p]?.getD 0⟩

def b (s i : Nat) : Nat := ((shapeAtlas[s]?.getD ([],[])).1[i]?).getD 0
def slots (s i : Nat) : Nat := ((shapeAtlas[s]?.getD ([],[])).2[i]?).getD 0
def g (a i : Nat) : Nat :=
  let v := lowAtlas[a]?.getD (0,0)
  if i=0 then v.1 else v.2

def flag (l s : Nat) : Int :=
  let block := leafBlocks[l/21]?.getD #[]
  (block[l%21]?.getD #[])[s]?.getD 0
def codeAt (v : Int) (a : Nat) : Int := (lowsBook[v.natAbs-1]?.getD #[])[a]?.getD 0

def test (l s : Nat) (G : Option (Nat→Nat)) (q : Int) : Bool :=
  if q = 0 then false else
    match A023393SelectedEdgeWalk.read (b s) (slots s) G q.natAbs with
    | none => false
    | some es =>
      if q > 0 then decide (0 < A023393SelectedEdgeWalk.rawCost (flatTick trigAll (box l)) es)
      else A023393SelectedCornerWalk.checksCorners trigAll (box l) es

def validRow (l s : Nat) : Bool :=
  let z := flag l s
  if z > 0 then test l s none z
  else if z < 0 then
    if z.natAbs ≤ lowsBook.size then (List.range 12).all (fun a => test l s (some (g a)) (codeAt z a))
    else test l s none z
  else false

theorem trig_ok : tableOK trigAll=true := by decide +kernel

theorem positive_selected_impossible {l s : Nat} {G : Option (Nat→Nat)} {q : Int}
    (B : ∀ i < 8,0 < (box l).lo i ∧ (box l).lo i ≤ (box l).hi i)
    (V : test l s G q = true) {y : Fin 8→ℝ} (hy : InBox (loLog (box l)) (hiLog (box l)) y)
    (t : Nat→ℝ)
    (F : Core (b s) (slots s) (fun p => A023393CertifiedHighAngles.tick (flatTick trigAll (box l) p:Int)) t)
    (FL : ∀ g,G=some g → ∃ u,Low (b s) g (fun p => A023393CertifiedHighAngles.tick (flatTick trigAll (box l) p:Int)) t u)
    (C : Core (b s) (slots s) (fun p => (piece trigAll (box l) p).value y) t)
    (CL : ∀ g,G=some g → ∃ u,Low (b s) g (fun p => (piece trigAll (box l) p).value y) t u) : False := by
  by_cases z : q = 0
  · simp only [test,if_pos z,Bool.false_eq_true] at V
  · cases E : A023393SelectedEdgeWalk.read (b s) (slots s) G q.natAbs with
    | none => simp only [test,if_neg z,E,Bool.false_eq_true] at V
    | some es =>
      by_cases hp : 0 < q
      · have R : decide (0 < A023393SelectedEdgeWalk.rawCost (flatTick trigAll (box l)) es)=true := by
          simpa only [test,if_neg z,if_pos hp,E] using V
        exact A023393SelectedEdgeWalk.checked_flat E _ (of_decide_eq_true R) F FL
      · have R : A023393SelectedCornerWalk.checksCorners trigAll (box l) es = true := by
          simpa only [test,if_neg z,if_neg hp,E] using V
        obtain ⟨⟨v,W⟩,Gd⟩ := A023393SelectedEdgeWalk.read_valid E
        exact cycle_impossible C CL W (A023393SelectedCornerWalk.certify_corner_positive trig_ok B Gd R hy)

theorem blocked_from_row {l s a : Nat} (ha : a < 12)
    (B : ∀ i < 8,0 < (box l).lo i ∧ (box l).lo i ≤ (box l).hi i)
    (R : validRow l s=true) {y : Fin 8→ℝ} (hy : InBox (loLog (box l)) (hiLog (box l)) y) (t u : Nat→ℝ)
    (F : Core (b s) (slots s) (fun p => A023393CertifiedHighAngles.tick (flatTick trigAll (box l) p:Int)) t)
    (FL : Low (b s) (g a) (fun p => A023393CertifiedHighAngles.tick (flatTick trigAll (box l) p:Int)) t u)
    (C : Core (b s) (slots s) (fun p => (piece trigAll (box l) p).value y) t)
    (CL : Low (b s) (g a) (fun p => (piece trigAll (box l) p).value y) t u) : False := by
  by_cases hp : 0 < flag l s
  · have Q : test l s none (flag l s)=true := by simpa only [validRow,if_pos hp] using R
    exact positive_selected_impossible B Q hy t F (fun _ D => by cases D) C (fun _ D => by cases D)
  · by_cases hn : flag l s < 0
    · by_cases hk : (flag l s).natAbs ≤ lowsBook.size
      · have Q : (List.range 12).all (fun a => test l s (some (g a)) (codeAt (flag l s) a))=true := by
          simpa only [validRow,if_neg hp,if_pos hn,if_pos hk] using R
        exact positive_selected_impossible B ((List.all_eq_true.mp Q) a (List.mem_range.mpr ha))
          hy t F (fun _ D => ⟨u,Option.some.inj D ▸ FL⟩) C (fun _ D => ⟨u,Option.some.inj D ▸ CL⟩)
      · have Q : test l s none (flag l s)=true := by simpa only [validRow,if_neg hp,if_pos hn,if_neg hk] using R
        exact positive_selected_impossible B Q hy t F (fun _ D => by cases D) C (fun _ D => by cases D)
    · simp only [validRow,if_neg hp,if_neg hn,Bool.false_eq_true] at R

private theorem sample_indices : List.range 18=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] := by decide +kernel

def verifiedBox (l : Nat) : Bool :=
  (List.range 8).all (fun i => decide (0 < (box l).lo i ∧ (box l).lo i ≤ (box l).hi i))

def verifiedLeaf (l : Nat) : Bool :=
  verifiedBox l && (List.range 18).all (validRow l)

private theorem leafBundle0 : verifiedLeaf 0=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle1 : verifiedLeaf 1=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle2 : verifiedLeaf 2=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle3 : verifiedLeaf 3=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle4 : verifiedLeaf 4=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle5 : verifiedLeaf 5=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle6 : verifiedLeaf 6=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle7 : verifiedLeaf 7=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle8 : verifiedLeaf 8=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle9 : verifiedLeaf 9=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle10 : verifiedLeaf 10=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle11 : verifiedLeaf 11=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle12 : verifiedLeaf 12=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle13 : verifiedLeaf 13=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle14 : verifiedLeaf 14=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle15 : verifiedLeaf 15=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle16 : verifiedLeaf 16=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle17 : verifiedLeaf 17=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle18 : verifiedLeaf 18=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle19 : verifiedLeaf 19=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle20 : verifiedLeaf 20=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle21 : verifiedLeaf 21=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle22 : verifiedLeaf 22=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle23 : verifiedLeaf 23=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle24 : verifiedLeaf 24=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle25 : verifiedLeaf 25=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle26 : verifiedLeaf 26=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle27 : verifiedLeaf 27=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle28 : verifiedLeaf 28=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle29 : verifiedLeaf 29=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle30 : verifiedLeaf 30=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle31 : verifiedLeaf 31=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle32 : verifiedLeaf 32=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle33 : verifiedLeaf 33=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle34 : verifiedLeaf 34=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle35 : verifiedLeaf 35=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle36 : verifiedLeaf 36=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle37 : verifiedLeaf 37=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle38 : verifiedLeaf 38=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle39 : verifiedLeaf 39=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle40 : verifiedLeaf 40=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle41 : verifiedLeaf 41=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle42 : verifiedLeaf 42=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle43 : verifiedLeaf 43=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle44 : verifiedLeaf 44=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle45 : verifiedLeaf 45=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle46 : verifiedLeaf 46=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle47 : verifiedLeaf 47=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle48 : verifiedLeaf 48=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle49 : verifiedLeaf 49=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle50 : verifiedLeaf 50=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle51 : verifiedLeaf 51=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle52 : verifiedLeaf 52=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle53 : verifiedLeaf 53=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle54 : verifiedLeaf 54=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle55 : verifiedLeaf 55=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle56 : verifiedLeaf 56=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle57 : verifiedLeaf 57=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle58 : verifiedLeaf 58=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle59 : verifiedLeaf 59=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle60 : verifiedLeaf 60=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle61 : verifiedLeaf 61=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle62 : verifiedLeaf 62=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle63 : verifiedLeaf 63=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle64 : verifiedLeaf 64=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle65 : verifiedLeaf 65=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle66 : verifiedLeaf 66=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle67 : verifiedLeaf 67=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle68 : verifiedLeaf 68=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle69 : verifiedLeaf 69=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle70 : verifiedLeaf 70=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle71 : verifiedLeaf 71=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle72 : verifiedLeaf 72=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle73 : verifiedLeaf 73=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle74 : verifiedLeaf 74=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle75 : verifiedLeaf 75=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle76 : verifiedLeaf 76=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle77 : verifiedLeaf 77=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle78 : verifiedLeaf 78=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle79 : verifiedLeaf 79=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle80 : verifiedLeaf 80=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle81 : verifiedLeaf 81=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle82 : verifiedLeaf 82=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle83 : verifiedLeaf 83=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle84 : verifiedLeaf 84=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle85 : verifiedLeaf 85=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle86 : verifiedLeaf 86=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle87 : verifiedLeaf 87=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle88 : verifiedLeaf 88=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle89 : verifiedLeaf 89=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle90 : verifiedLeaf 90=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle91 : verifiedLeaf 91=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle92 : verifiedLeaf 92=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle93 : verifiedLeaf 93=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle94 : verifiedLeaf 94=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle95 : verifiedLeaf 95=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle96 : verifiedLeaf 96=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle97 : verifiedLeaf 97=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle98 : verifiedLeaf 98=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle99 : verifiedLeaf 99=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle100 : verifiedLeaf 100=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle101 : verifiedLeaf 101=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle102 : verifiedLeaf 102=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle103 : verifiedLeaf 103=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle104 : verifiedLeaf 104=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle105 : verifiedLeaf 105=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle106 : verifiedLeaf 106=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle107 : verifiedLeaf 107=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle108 : verifiedLeaf 108=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle109 : verifiedLeaf 109=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle110 : verifiedLeaf 110=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle111 : verifiedLeaf 111=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle112 : verifiedLeaf 112=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle113 : verifiedLeaf 113=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle114 : verifiedLeaf 114=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle115 : verifiedLeaf 115=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle116 : verifiedLeaf 116=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle117 : verifiedLeaf 117=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle118 : verifiedLeaf 118=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle119 : verifiedLeaf 119=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle120 : verifiedLeaf 120=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle121 : verifiedLeaf 121=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle122 : verifiedLeaf 122=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle123 : verifiedLeaf 123=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle124 : verifiedLeaf 124=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle125 : verifiedLeaf 125=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle126 : verifiedLeaf 126=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle127 : verifiedLeaf 127=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle128 : verifiedLeaf 128=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle129 : verifiedLeaf 129=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle130 : verifiedLeaf 130=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle131 : verifiedLeaf 131=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle132 : verifiedLeaf 132=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle133 : verifiedLeaf 133=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle134 : verifiedLeaf 134=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle135 : verifiedLeaf 135=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle136 : verifiedLeaf 136=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle137 : verifiedLeaf 137=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle138 : verifiedLeaf 138=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle139 : verifiedLeaf 139=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle140 : verifiedLeaf 140=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle141 : verifiedLeaf 141=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle142 : verifiedLeaf 142=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle143 : verifiedLeaf 143=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle144 : verifiedLeaf 144=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle145 : verifiedLeaf 145=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle146 : verifiedLeaf 146=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle147 : verifiedLeaf 147=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle148 : verifiedLeaf 148=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle149 : verifiedLeaf 149=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle150 : verifiedLeaf 150=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle151 : verifiedLeaf 151=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle152 : verifiedLeaf 152=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle153 : verifiedLeaf 153=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle154 : verifiedLeaf 154=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle155 : verifiedLeaf 155=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle156 : verifiedLeaf 156=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle157 : verifiedLeaf 157=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle158 : verifiedLeaf 158=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle159 : verifiedLeaf 159=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle160 : verifiedLeaf 160=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle161 : verifiedLeaf 161=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle162 : verifiedLeaf 162=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle163 : verifiedLeaf 163=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle164 : verifiedLeaf 164=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle165 : verifiedLeaf 165=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle166 : verifiedLeaf 166=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem leafBundle167 : verifiedLeaf 167=true := by
  simp only [verifiedLeaf,sample_indices,List.all_cons,List.all_nil,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem verifiedChunk0 : (List.range' 0 14).all verifiedLeaf=true := by
  rw [show List.range' 0 14 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13] from by decide +kernel]
  simp only [List.all_cons,List.all_nil,leafBundle0,leafBundle1,leafBundle2,leafBundle3,leafBundle4,leafBundle5,leafBundle6,leafBundle7,leafBundle8,leafBundle9,leafBundle10,leafBundle11,leafBundle12,leafBundle13,Bool.and_self]

private theorem verifiedChunk1 : (List.range' 14 14).all verifiedLeaf=true := by
  rw [show List.range' 14 14 = [14,15,16,17,18,19,20,21,22,23,24,25,26,27] from by decide +kernel]
  simp only [List.all_cons,List.all_nil,leafBundle14,leafBundle15,leafBundle16,leafBundle17,leafBundle18,leafBundle19,leafBundle20,leafBundle21,leafBundle22,leafBundle23,leafBundle24,leafBundle25,leafBundle26,leafBundle27,Bool.and_self]

private theorem verifiedChunk2 : (List.range' 28 14).all verifiedLeaf=true := by
  rw [show List.range' 28 14 = [28,29,30,31,32,33,34,35,36,37,38,39,40,41] from by decide +kernel]
  simp only [List.all_cons,List.all_nil,leafBundle28,leafBundle29,leafBundle30,leafBundle31,leafBundle32,leafBundle33,leafBundle34,leafBundle35,leafBundle36,leafBundle37,leafBundle38,leafBundle39,leafBundle40,leafBundle41,Bool.and_self]

private theorem verifiedChunk3 : (List.range' 42 14).all verifiedLeaf=true := by
  rw [show List.range' 42 14 = [42,43,44,45,46,47,48,49,50,51,52,53,54,55] from by decide +kernel]
  simp only [List.all_cons,List.all_nil,leafBundle42,leafBundle43,leafBundle44,leafBundle45,leafBundle46,leafBundle47,leafBundle48,leafBundle49,leafBundle50,leafBundle51,leafBundle52,leafBundle53,leafBundle54,leafBundle55,Bool.and_self]

private theorem verifiedChunk4 : (List.range' 56 14).all verifiedLeaf=true := by
  rw [show List.range' 56 14 = [56,57,58,59,60,61,62,63,64,65,66,67,68,69] from by decide +kernel]
  simp only [List.all_cons,List.all_nil,leafBundle56,leafBundle57,leafBundle58,leafBundle59,leafBundle60,leafBundle61,leafBundle62,leafBundle63,leafBundle64,leafBundle65,leafBundle66,leafBundle67,leafBundle68,leafBundle69,Bool.and_self]

private theorem verifiedChunk5 : (List.range' 70 14).all verifiedLeaf=true := by
  rw [show List.range' 70 14 = [70,71,72,73,74,75,76,77,78,79,80,81,82,83] from by decide +kernel]
  simp only [List.all_cons,List.all_nil,leafBundle70,leafBundle71,leafBundle72,leafBundle73,leafBundle74,leafBundle75,leafBundle76,leafBundle77,leafBundle78,leafBundle79,leafBundle80,leafBundle81,leafBundle82,leafBundle83,Bool.and_self]

private theorem verifiedChunk6 : (List.range' 84 14).all verifiedLeaf=true := by
  rw [show List.range' 84 14 = [84,85,86,87,88,89,90,91,92,93,94,95,96,97] from by decide +kernel]
  simp only [List.all_cons,List.all_nil,leafBundle84,leafBundle85,leafBundle86,leafBundle87,leafBundle88,leafBundle89,leafBundle90,leafBundle91,leafBundle92,leafBundle93,leafBundle94,leafBundle95,leafBundle96,leafBundle97,Bool.and_self]

private theorem verifiedChunk7 : (List.range' 98 14).all verifiedLeaf=true := by
  rw [show List.range' 98 14 = [98,99,100,101,102,103,104,105,106,107,108,109,110,111] from by decide +kernel]
  simp only [List.all_cons,List.all_nil,leafBundle98,leafBundle99,leafBundle100,leafBundle101,leafBundle102,leafBundle103,leafBundle104,leafBundle105,leafBundle106,leafBundle107,leafBundle108,leafBundle109,leafBundle110,leafBundle111,Bool.and_self]

private theorem verifiedChunk8 : (List.range' 112 14).all verifiedLeaf=true := by
  rw [show List.range' 112 14 = [112,113,114,115,116,117,118,119,120,121,122,123,124,125] from by decide +kernel]
  simp only [List.all_cons,List.all_nil,leafBundle112,leafBundle113,leafBundle114,leafBundle115,leafBundle116,leafBundle117,leafBundle118,leafBundle119,leafBundle120,leafBundle121,leafBundle122,leafBundle123,leafBundle124,leafBundle125,Bool.and_self]

private theorem verifiedChunk9 : (List.range' 126 14).all verifiedLeaf=true := by
  rw [show List.range' 126 14 = [126,127,128,129,130,131,132,133,134,135,136,137,138,139] from by decide +kernel]
  simp only [List.all_cons,List.all_nil,leafBundle126,leafBundle127,leafBundle128,leafBundle129,leafBundle130,leafBundle131,leafBundle132,leafBundle133,leafBundle134,leafBundle135,leafBundle136,leafBundle137,leafBundle138,leafBundle139,Bool.and_self]

private theorem verifiedChunk10 : (List.range' 140 14).all verifiedLeaf=true := by
  rw [show List.range' 140 14 = [140,141,142,143,144,145,146,147,148,149,150,151,152,153] from by decide +kernel]
  simp only [List.all_cons,List.all_nil,leafBundle140,leafBundle141,leafBundle142,leafBundle143,leafBundle144,leafBundle145,leafBundle146,leafBundle147,leafBundle148,leafBundle149,leafBundle150,leafBundle151,leafBundle152,leafBundle153,Bool.and_self]

private theorem verifiedChunk11 : (List.range' 154 14).all verifiedLeaf=true := by
  rw [show List.range' 154 14 = [154,155,156,157,158,159,160,161,162,163,164,165,166,167] from by decide +kernel]
  simp only [List.all_cons,List.all_nil,leafBundle154,leafBundle155,leafBundle156,leafBundle157,leafBundle158,leafBundle159,leafBundle160,leafBundle161,leafBundle162,leafBundle163,leafBundle164,leafBundle165,leafBundle166,leafBundle167,Bool.and_self]

theorem compiled_atlas : (List.range 168).all verifiedLeaf=true := by
  rw [show List.range 168 =
      (List.range' 0 14) ++
      (List.range' 14 14) ++
      (List.range' 28 14) ++
      (List.range' 42 14) ++
      (List.range' 56 14) ++
      (List.range' 70 14) ++
      (List.range' 84 14) ++
      (List.range' 98 14) ++
      (List.range' 112 14) ++
      (List.range' 126 14) ++
      (List.range' 140 14) ++
      (List.range' 154 14) from by decide +kernel]
  simp only [List.all_append,verifiedChunk0,verifiedChunk1,verifiedChunk2,verifiedChunk3,verifiedChunk4,verifiedChunk5,verifiedChunk6,verifiedChunk7,verifiedChunk8,verifiedChunk9,verifiedChunk10,verifiedChunk11,Bool.and_self]

theorem every_leaf_box_positive {l : Nat} (hl : l < 168) :
    ∀ i < 8,0 < (box l).lo i ∧ (box l).lo i ≤ (box l).hi i := by
  have A := List.all_eq_true.mp compiled_atlas l (List.mem_range.mpr hl)
  have C : verifiedBox l=true ∧ (List.range 18).all (validRow l)=true := by
    simpa only [verifiedLeaf,Bool.and_eq_true] using A
  have P : (List.range 8).all (fun i => decide (0 < (box l).lo i ∧ (box l).lo i ≤ (box l).hi i))=true := C.1
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp P i (List.mem_range.mpr hi))

theorem every_leaf_shape_blocked {l s : Nat} (hl : l < 168) (hs : s < 18) :
    validRow l s=true := by
  have A := List.all_eq_true.mp compiled_atlas l (List.mem_range.mpr hl)
  have C : verifiedBox l=true ∧ (List.range 18).all (validRow l)=true := by
    simpa only [verifiedLeaf,Bool.and_eq_true] using A
  exact List.all_eq_true.mp C.2 s (List.mem_range.mpr hs)

theorem all_leaf_angular_obstruction {l s a : Nat} (hl : l < 168) (hs : s < 18) (ha : a < 12)
    {y : Fin 8→ℝ} (hy : InBox (loLog (box l)) (hiLog (box l)) y) (t u : Nat→ℝ)
    (F : Core (b s) (slots s) (fun p => A023393CertifiedHighAngles.tick (flatTick trigAll (box l) p:Int)) t)
    (FL : Low (b s) (g a) (fun p => A023393CertifiedHighAngles.tick (flatTick trigAll (box l) p:Int)) t u)
    (C : Core (b s) (slots s) (fun p => (piece trigAll (box l) p).value y) t)
    (CL : Low (b s) (g a) (fun p => (piece trigAll (box l) p).value y) t u) : False :=
  blocked_from_row ha (every_leaf_box_positive hl) (every_leaf_shape_blocked hl hs) hy t u F FL C CL

end
end A023393UnifiedHighestAngular

namespace A023393ThreeSmallRadiusRanges
noncomputable section

def leafData : Array (Array Nat × Array Nat) := #[
  (#[1000,1414,1414],#[1480,1960,2193]),
  (#[1480,1480,1480],#[1836,1836,1836]),
  (#[1480,1480,1836],#[1720,1960,2193]),
  (#[1720,1720,1836],#[1960,1960,2014]),
  (#[1720,1720,2014],#[1840,1840,2193]),
  (#[1720,1840,2014],#[1840,1960,2193]),
  (#[1840,1840,2014],#[1960,1960,2193])
]

def radius (x y z : ℝ) (i : Fin 3) : ℝ :=
  if i=0 then x else if i=1 then y else z

def covers (j : Fin 7) (x y z : ℝ) (i : Fin 3) : Prop :=
  let p := leafData[j.val]?.getD (#[],#[])
  (p.1[i.val]?.getD 0:ℝ) ≤ radius x y z i ∧ radius x y z i ≤ (p.2[i.val]?.getD 0:ℝ)

/-- Exactly the seven recorded low-prefix leaves: 3 sorted radii with
the first normalized bound, no squared-radius approximation. -/
theorem real_low_cover (x y z : ℝ) (xy : x ≤ y) (yz : y ≤ z)
    (x0 : 1000 ≤ x) (y0 : 1414 ≤ y) (y1 : y ≤ 1960) (z1 : z ≤ 2193) :
    ∃ j : Fin 7, ∀ i : Fin 3, covers j x y z i := by
  have x1 : x ≤ 1960 := xy.trans y1
  have z0 : 1414 ≤ z := y0.trans yz
  by_cases a : x ≤ 1480
  · refine ⟨0,?_⟩
    intro i
    fin_cases i
    · change 1000 ≤ x ∧ x ≤ 1480
      constructor <;> linarith only [xy,yz,x0,a,y0,y1,z0,z1]
    · change 1414 ≤ y ∧ y ≤ 1960
      constructor <;> linarith only [xy,yz,x0,a,y0,y1,z0,z1]
    · change 1414 ≤ z ∧ z ≤ 2193
      constructor <;> linarith only [xy,yz,x0,a,y0,y1,z0,z1]
  · have a' : 1480 ≤ x := le_of_lt (lt_of_not_ge a)
    by_cases b : z ≤ 1836
    · refine ⟨1,?_⟩
      intro i
      fin_cases i
      · change 1480 ≤ x ∧ x ≤ 1836
        constructor <;> linarith only [xy,yz,a',x1,y0,y1,z0,b]
      · change 1480 ≤ y ∧ y ≤ 1836
        constructor <;> linarith only [xy,yz,a',x1,y0,y1,z0,b]
      · change 1480 ≤ z ∧ z ≤ 1836
        constructor <;> linarith only [xy,yz,a',x1,y0,y1,z0,b]
    · have b' : 1836 ≤ z := le_of_lt (lt_of_not_ge b)
      by_cases c : x ≤ 1720
      · refine ⟨2,?_⟩
        intro i
        fin_cases i
        · change 1480 ≤ x ∧ x ≤ 1720
          constructor <;> linarith only [xy,yz,a',c,y0,y1,b',z1]
        · change 1480 ≤ y ∧ y ≤ 1960
          constructor <;> linarith only [xy,yz,a',c,y0,y1,b',z1]
        · change 1836 ≤ z ∧ z ≤ 2193
          constructor <;> linarith only [xy,yz,a',c,y0,y1,b',z1]
      · have c' : 1720 ≤ x := le_of_lt (lt_of_not_ge c)
        by_cases d : z ≤ 2014
        · refine ⟨3,?_⟩
          intro i
          fin_cases i
          · change 1720 ≤ x ∧ x ≤ 1960
            constructor <;> linarith only [xy,yz,c',x1,y0,y1,b',d]
          · change 1720 ≤ y ∧ y ≤ 1960
            constructor <;> linarith only [xy,yz,c',x1,y0,y1,b',d]
          · change 1836 ≤ z ∧ z ≤ 2014
            constructor <;> linarith only [xy,yz,c',x1,y0,y1,b',d]
        · have d' : 2014 ≤ z := le_of_lt (lt_of_not_ge d)
          by_cases e : y ≤ 1840
          · refine ⟨4,?_⟩
            intro i
            fin_cases i
            · change 1720 ≤ x ∧ x ≤ 1840
              constructor <;> linarith only [xy,yz,c',x1,y0,e,d',z1]
            · change 1720 ≤ y ∧ y ≤ 1840
              constructor <;> linarith only [xy,yz,c',x1,y0,e,d',z1]
            · change 2014 ≤ z ∧ z ≤ 2193
              constructor <;> linarith only [xy,yz,c',x1,y0,e,d',z1]
          · have e' : 1840 ≤ y := le_of_lt (lt_of_not_ge e)
            by_cases f : x ≤ 1840
            · refine ⟨5,?_⟩
              intro i
              fin_cases i
              · change 1720 ≤ x ∧ x ≤ 1840
                constructor <;> linarith only [xy,yz,c',f,e',y1,d',z1]
              · change 1840 ≤ y ∧ y ≤ 1960
                constructor <;> linarith only [xy,yz,c',f,e',y1,d',z1]
              · change 2014 ≤ z ∧ z ≤ 2193
                constructor <;> linarith only [xy,yz,c',f,e',y1,d',z1]
            · have f' : 1840 ≤ x := le_of_lt (lt_of_not_ge f)
              refine ⟨6,?_⟩
              intro i
              fin_cases i
              · change 1840 ≤ x ∧ x ≤ 1960
                constructor <;> linarith only [xy,yz,f',x1,e',y1,d',z1]
              · change 1840 ≤ y ∧ y ≤ 1960
                constructor <;> linarith only [xy,yz,f',x1,e',y1,d',z1]
              · change 2014 ≤ z ∧ z ≤ 2193
                constructor <;> linarith only [xy,yz,f',x1,e',y1,d',z1]

end
end A023393ThreeSmallRadiusRanges

namespace A023393AbsolutePhaseLower
open A023393PriorProjectionSmall A023393CertifiedHighAngles
noncomputable section

theorem chart_abs {n : Nat} (B : Chart n) (C : MatrixOK B)
    {r θ : Fin n → ℝ} (P : Rays r θ) (R : In B r) (i j : Fin n) (D : i ≠ j) :
    tick (chartReal B (B.tag i) (B.tag j)) ≤ |θ j-θ i| ∧
    tick (chartReal B (B.tag i) (B.tag j)) ≤ Real.pi-|θ j-θ i| := by
  have Q : Real.cos |θ j-θ i| = Real.cos (θ j-θ i) := by
    by_cases H : θ i ≤ θ j
    · rw [abs_of_nonneg (sub_nonneg.mpr H)]
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge H))),Real.cos_neg]
  have H : |θ j-θ i| ≤ Real.pi := by
    apply abs_le.mpr
    exact ⟨by linarith only [(P.angle j).1,(P.angle i).2],
      by linarith only [(P.angle i).1,(P.angle j).2]⟩
  have S := P.pair i j D
  rw [←Q] at S
  have G := gapAny B C P R i j D ⟨abs_nonneg _,H⟩ S
  have E : tick (chartReal B (B.tag i) (B.tag j)) =
      (B.W (B.tag i) (B.tag j):ℝ)*Real.pi/1000000 := by
    simp only [chartReal,tick,Int.cast_natCast]
    ring
  rw [E]
  exact ⟨G.1,by linarith only [G.2]⟩

theorem small_perimeter_abs (θ : Fin 3→ℝ) (w : Fin 3→Fin 3→ℝ)
    (Q : ∀ i j,i ≠ j → w i j ≤ |θ j-θ i| ∧ w i j ≤ Real.pi-|θ j-θ i|) :
    w 0 1+w 0 2+w 1 2 ≤ Real.pi := by
  have A := Q 0 1 (by decide)
  have B := Q 0 2 (by decide)
  have C := Q 1 2 (by decide)
  by_cases ha : θ 0 ≤ θ 1 <;> by_cases hb : θ 0 ≤ θ 2 <;> by_cases hc : θ 1 ≤ θ 2
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)] at A
    rw [abs_of_nonneg (sub_nonneg.mpr hb)] at B
    rw [abs_of_nonneg (sub_nonneg.mpr hc)] at C
    linarith only [A.1,B.2,C.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)] at A
    rw [abs_of_nonneg (sub_nonneg.mpr hb)] at B
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hc)))] at C
    linarith only [A.2,B.1,C.1]
  · linarith only [ha,lt_of_not_ge hb,hc]
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)] at A
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hb)))] at B
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hc)))] at C
    linarith only [A.1,B.1,C.2]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge ha)))] at A
    rw [abs_of_nonneg (sub_nonneg.mpr hb)] at B
    rw [abs_of_nonneg (sub_nonneg.mpr hc)] at C
    linarith only [A.1,B.1,C.2]
  · linarith only [lt_of_not_ge ha,hb,lt_of_not_ge hc]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge ha)))] at A
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hb)))] at B
    rw [abs_of_nonneg (sub_nonneg.mpr hc)] at C
    linarith only [A.2,B.1,C.1]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge ha)))] at A
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hb)))] at B
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hc)))] at C
    linarith only [A.1,B.2,C.1]

end
end A023393AbsolutePhaseLower

namespace A023393ThreeLowFourHighCapacity
open A023393HighestSimpleGates
noncomputable section

def leftLow (k : Fin 3) : Fin 3 := k
def rightLow (k : Fin 3) : Fin 3 := if k=0 then 1 else if k=1 then 2 else 0
def thirdLow (k : Fin 3) : Fin 3 := if k=0 then 2 else if k=1 then 0 else 1

def lowEnd (θ : Fin 3→ℝ) (k : Fin 3) : ℝ := θ (leftLow k)
def highEnd (θ : Fin 3→ℝ) (k : Fin 3) : ℝ := if k=2 then Real.pi else θ (rightLow k)

def placement (θ : Fin 3→ℝ) (x : ℝ) : Fin 3 :=
  if x ≤ θ 1 then 0 else if x ≤ θ 2 then 1 else 2

def gapCap (w : Fin 3→Fin 3→ℝ) (k : Fin 3) : ℝ :=
  Real.pi-w (leftLow k) (thirdLow k)-w (thirdLow k) (rightLow k)

theorem span_le_complement {θ : Fin 3→ℝ} {w : Fin 3→Fin 3→ℝ}
    (anchor : θ 0=0) (order : Monotone θ) (sym : ∀ a b,w a b=w b a)
    (W : ∀ a b,a ≠ b → w a b≤ |θ b-θ a| ∧ w a b≤ Real.pi-|θ b-θ a|)
    (k : Fin 3) : highEnd θ k-lowEnd θ k≤ gapCap w k := by
  have q₀ := W 0 2 (by decide)
  have q₁ := W 1 2 (by decide)
  have q₂ := W 0 1 (by decide)
  rw [abs_of_nonneg (sub_nonneg.mpr (order (by decide : (0:Fin 3) ≤ 2)))] at q₀
  rw [abs_of_nonneg (sub_nonneg.mpr (order (by decide : (1:Fin 3) ≤ 2)))] at q₁
  rw [abs_of_nonneg (sub_nonneg.mpr (order (by decide : (0:Fin 3) ≤ 1)))] at q₂
  fin_cases k
  · change θ 1-θ 0 ≤ Real.pi-w 0 2-w 2 1
    rw [sym 2 1]
    linarith only [q₀.2,q₁.1]
  · change θ 2-θ 1 ≤ Real.pi-w 1 0-w 0 2
    rw [sym 1 0]
    linarith only [q₂.1,q₀.2]
  · change Real.pi-θ 2 ≤ Real.pi-w 2 1-w 1 0
    rw [sym 2 1,sym 1 0]
    linarith only [anchor,q₁.1,q₂.1]

theorem placed_spokes {θ : Fin 3→ℝ} {x : ℝ} {v : Fin 3→ℝ}
    (anchor : θ 0=0) (_order : Monotone θ) (hx : 0 ≤ x)
    (A : ∀ k,v k≤ |x-θ k| ∧ v k≤ Real.pi-|x-θ k|) :
    lowEnd θ (placement θ x)+v (leftLow (placement θ x))≤ x ∧
    x ≤ highEnd θ (placement θ x)-v (rightLow (placement θ x)) := by
  have Z0 : θ 0 ≤ x := by rw [anchor]; exact hx
  by_cases h1 : x ≤ θ 1
  · have B := (A 0).1
    have C := (A 1).1
    rw [abs_of_nonneg (sub_nonneg.mpr Z0)] at B
    rw [abs_of_nonpos (sub_nonpos.mpr h1)] at C
    simp only [placement,if_pos h1]
    constructor
    · change θ 0+v 0 ≤ x
      linarith only [B]
    · change x ≤ θ 1-v 1
      linarith only [C]
  · by_cases h2 : x ≤ θ 2
    · have B := (A 1).1
      have C := (A 2).1
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h1))] at B
      rw [abs_of_nonpos (sub_nonpos.mpr h2)] at C
      simp only [placement,if_neg h1,if_pos h2]
      constructor
      · change θ 1+v 1 ≤ x
        linarith only [B]
      · change x ≤ θ 2-v 2
        linarith only [C]
    · have B := (A 2).1
      have C := (A 0).2
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h2))] at B
      rw [abs_of_nonneg (sub_nonneg.mpr Z0)] at C
      simp only [placement,if_neg h1,if_neg h2]
      constructor
      · change θ 2+v 2 ≤ x
        linarith only [B]
      · change x ≤ Real.pi-v 0
        linarith only [C,anchor]

/-- Four high rays cannot fit into three genuine low-ray gaps if the
three separately proved two-high costs all exceed available lengths. -/
theorem capacity_contradiction (θ : Fin 3→ℝ) (x : Fin 4→ℝ)
    (w : Fin 3→Fin 3→ℝ) (v : Fin 3→Fin 4→ℝ) (W : Fin 4→Fin 4→ℝ)
    (anchor : θ 0=0) (order : Monotone θ) (sym : ∀ a b,w a b=w b a)
    (hX : ∀ i,0 ≤ x i)
    (low : ∀ a b,a ≠ b → w a b≤ |θ b-θ a| ∧ w a b≤ Real.pi-|θ b-θ a|)
    (lowHigh : ∀ a i,v a i≤ |x i-θ a| ∧ v a i≤ Real.pi-|x i-θ a|)
    (high : ∀ i j,i ≠ j → x i ≤ x j → W i j ≤ x j-x i)
    (hOver : ∀ k i j,i ≠ j →
      gapCap w k < v (leftLow k) i+W i j+v (rightLow k) j) : False := by
  let slot (i : Fin 4) := placement θ (x i)
  let u (i : Fin 4) := v (leftLow (slot i)) i
  let z (i : Fin 4) := v (rightLow (slot i)) i
  have SX (i : Fin 4) : lowEnd θ (slot i)+u i≤ x i ∧ x i≤ highEnd θ (slot i)-z i :=
    placed_spokes anchor order (hX i) (fun k => lowHigh k i)
  have O : ∀ i j,i ≠ j → slot i=slot j → gapCap w (slot i) < u i+W i j+z j := by
    intro i j h E
    dsimp only [u,z]
    rw [←E]
    exact hOver (slot i) i j h
  exact no_four_of_three_asym slot x u z W (lowEnd θ) (highEnd θ) (gapCap w)
    (span_le_complement anchor order sym low) SX high O

end
end A023393ThreeLowFourHighCapacity

namespace A023393R2LowerFiniteCertified
open A023393M5
structure Cell where
  low : Array Nat
  high : Array Nat
  ordinaryCap : Nat
  markCap : Nat
  isCapacity : Bool
  margin : Int

def table : TickTable := .node ⟨1840,3796,50301⟩ (.node ⟨1720,3183,188246⟩ (.node ⟨1480,2193,347076⟩ (.node ⟨1414,3183,141153⟩ (.node ⟨1414,2193,350379⟩ (.node ⟨1000,2193,364628⟩ (.node ⟨1000,1960,431035⟩ .empty .empty) .empty) (.node ⟨1414,3181,141780⟩ .empty .empty)) (.node ⟨1480,1836,407187⟩ (.node ⟨1414,3195,137337⟩ .empty .empty) (.node ⟨1480,1960,386058⟩ .empty .empty))) (.node ⟨1720,1960,363657⟩ (.node ⟨1480,3195,152062⟩ (.node ⟨1480,3183,155336⟩ (.node ⟨1480,3181,155876⟩ .empty .empty) .empty) (.node ⟨1720,1840,379212⟩ .empty .empty)) (.node ⟨1720,2193,333530⟩ (.node ⟨1720,2014,356683⟩ .empty .empty) (.node ⟨1720,3181,188612⟩ .empty .empty)))) (.node ⟨1840,1840,365760⟩ (.node ⟨1836,3195,195924⟩ (.node ⟨1836,3181,198145⟩ (.node ⟨1836,1836,366657⟩ (.node ⟨1720,3195,186039⟩ .empty .empty) .empty) (.node ⟨1836,3183,197829⟩ .empty .empty)) (.node ⟨1836,3793,49806⟩ (.node ⟨1836,3785,54254⟩ .empty .empty) (.node ⟨1836,3796,48033⟩ .empty .empty))) (.node ⟨1840,3183,198109⟩ (.node ⟨1840,2193,325998⟩ (.node ⟨1840,1960,352320⟩ .empty .empty) (.node ⟨1840,3181,198424⟩ .empty .empty)) (.node ⟨1840,3785,56257⟩ (.node ⟨1840,3195,196213⟩ .empty .empty) (.node ⟨1840,3793,51993⟩ .empty .empty))))) (.node ⟨2193,3183,213337⟩ (.node ⟨1960,3796,92888⟩ (.node ⟨1960,3183,205206⟩ (.node ⟨1960,2193,318031⟩ (.node ⟨1960,2014,335626⟩ (.node ⟨1960,1960,340844⟩ .empty .empty) .empty) (.node ⟨1960,3181,205480⟩ .empty .empty)) (.node ⟨1960,3785,95977⟩ (.node ⟨1960,3195,203553⟩ .empty .empty) (.node ⟨1960,3793,93740⟩ .empty .empty))) (.node ⟨2014,3785,107647⟩ (.node ⟨2014,3183,207679⟩ (.node ⟨2014,3181,207938⟩ .empty .empty) (.node ⟨2014,3195,206121⟩ .empty .empty)) (.node ⟨2014,3796,105006⟩ (.node ⟨2014,3793,105733⟩ .empty .empty) (.node ⟨2193,3181,213552⟩ .empty .empty)))) (.node ⟨2586,3793,163884⟩ (.node ⟨2586,3181,216036⟩ (.node ⟨2193,3793,133414⟩ (.node ⟨2193,3785,134754⟩ (.node ⟨2193,3195,212043⟩ .empty .empty) .empty) (.node ⟨2193,3796,132909⟩ .empty .empty)) (.node ⟨2586,3195,215025⟩ (.node ⟨2586,3183,215892⟩ .empty .empty) (.node ⟨2586,3785,164695⟩ .empty .empty))) (.node ⟨3183,3183,203451⟩ (.node ⟨3181,3181,203583⟩ (.node ⟨2586,3796,163579⟩ .empty .empty) (.node ⟨3181,3796,176582⟩ .empty .empty)) (.node ⟨3195,3195,202660⟩ (.node ⟨3183,3793,176750⟩ .empty .empty) (.node ⟨3195,3785,177199⟩ .empty .empty)))))

def cells : Array Cell := #[
⟨#[1000,1414,1414],#[1480,1960,2193],3195,3785,false,51165⟩,
⟨#[1480,1480,1480],#[1836,1836,1836],3195,3785,false,99971⟩,
⟨#[1480,1480,1836],#[1720,1960,2193],3195,3785,false,15218⟩,
⟨#[1720,1720,1836],#[1960,1960,2014],3195,3785,false,12096⟩,
⟨#[1720,1720,2014],#[1840,1840,2193],3195,3785,false,17756⟩,
⟨#[1720,1840,2014],#[1840,1960,2193],3195,3785,true,4937⟩,
⟨#[1840,1840,2014],#[1960,1960,2193],3195,3785,true,53227⟩,
⟨#[1000,1414,1414],#[1480,1960,2193],3183,3793,false,51165⟩,
⟨#[1480,1480,1480],#[1836,1836,1836],3183,3793,false,99971⟩,
⟨#[1480,1480,1836],#[1720,1960,2193],3183,3793,false,15218⟩,
⟨#[1720,1720,1836],#[1960,1960,2014],3183,3793,false,12096⟩,
⟨#[1720,1720,2014],#[1840,1840,2193],3183,3793,false,17756⟩,
⟨#[1720,1840,2014],#[1840,1960,2193],3183,3793,true,6022⟩,
⟨#[1840,1840,2014],#[1960,1960,2193],3183,3793,true,50048⟩,
⟨#[1000,1414,1414],#[1480,1960,2193],3181,3796,false,51165⟩,
⟨#[1480,1480,1480],#[1836,1836,1836],3181,3796,false,99971⟩,
⟨#[1480,1480,1836],#[1720,1960,2193],3181,3796,false,15218⟩,
⟨#[1720,1720,1836],#[1960,1960,2014],3181,3796,false,12096⟩,
⟨#[1720,1720,2014],#[1840,1840,2193],3181,3796,false,17756⟩,
⟨#[1720,1840,2014],#[1840,1960,2193],3181,3796,true,6032⟩,
⟨#[1840,1840,2014],#[1960,1960,2193],3181,3796,true,48366⟩
]

def cell (c : Fin 21) : Cell := cells[c.val]?.getD ⟨#[],#[],0,0,false,0⟩

def lower (l u h : Nat) : Int :=
  min (look table l h) (look table (min u h) h)

def Lo (a : Cell) (i : Fin 3) : Nat := a.low[i.val]?.getD 0
def Up (a : Cell) (i : Fin 3) : Nat := a.high[i.val]?.getD 0

def w (a : Cell) (i j : Fin 3) : Int :=
  lower (Lo a (min i j)) (Up a (min i j)) (Up a (max i j))

def qN (a : Cell) (i : Fin 3) : Int := lower (Lo a i) (Up a i) a.ordinaryCap
def qM (a : Cell) (i : Fin 3) : Int := lower (Lo a i) (Up a i) a.markCap
def N (a : Cell) : Int := lower 2586 a.ordinaryCap a.ordinaryCap
def M (a : Cell) : Int := lower 2586 a.ordinaryCap a.markCap

def perimeter (a : Cell) : Int := w a 0 1+w a 0 2+w a 1 2-1000000

def triCap (a : Cell) (i j c : Fin 3) : Int :=
  1000000-w a i c-w a c j

def gapMargin (a : Cell) (i j c : Fin 3) : Int :=
  min (qN a i+qN a j+N a)
    (min (qN a i+qM a j+M a) (qM a i+qN a j+M a)) - triCap a i j c

def capMargin (a : Cell) : Int :=
  min (gapMargin a 0 1 2) (min (gapMargin a 0 2 1) (gapMargin a 1 2 0))

theorem table_ok : tableOK table=true := by decide +kernel

theorem all_fixed_margins :
    ∀ c : Fin 21,let a := cell c
      0 < a.margin ∧ a.margin=(if a.isCapacity then capMargin a else perimeter a) := by
  decide +kernel

theorem perim_positive : ∀ c : Fin 21,(cell c).isCapacity=false → 0 < perimeter (cell c) := by
  decide +kernel

theorem gap_margin_real : ∀ (c : Fin 21) (i j k : Fin 3),
    (cell c).isCapacity=true → i ≠ j → i ≠ k → j ≠ k → 0 < gapMargin (cell c) i j k := by
  decide +kernel

end A023393R2LowerFiniteCertified

namespace A023393R2PhysicalChart
open A023393PriorProjectionSmall A023393R2LowerFiniteCertified A023393AbsolutePhaseLower
open A023393CertifiedHighAngles A023393ProjectiveNormalize
noncomputable section

def lowFin (i : Nat) : Fin 3 := ⟨i%3,Nat.mod_lt _ (by decide)⟩
def smallI (i : Fin 3) : Fin 7 := ⟨i.val,by have H:=i.isLt; omega⟩
def bigI (i : Fin 4) : Fin 7 := ⟨i.val+3,by have H:=i.isLt; omega⟩

def mixed (A : Cell) (a : Fin 3) (i : Fin 4) : Int :=
  if i=3 then qM A a else qN A a

def large (A : Cell) (i j : Fin 4) : Int :=
  if i=3 ∨ j=3 then M A else N A

def chartW (A : Cell) (i j : Nat) : Nat :=
  if i < 3 then
    if j < 3 then (w A (lowFin i) (lowFin j)).toNat
    else (if j=6 then qM A (lowFin i) else qN A (lowFin i)).toNat
  else if j < 3 then
    (if i=6 then qM A (lowFin j) else qN A (lowFin j)).toNat
  else (if i=6 ∨ j=6 then M A else N A).toNat

def physicalChart (c : Fin 21) : Chart 7 :=
  let A := cell c
  ⟨fun i=> if i.val < 3 then Lo A (lowFin i.val) else 2586,
   fun i=> if i.val < 3 then Up A (lowFin i.val) else if i.val=6 then A.markCap else A.ordinaryCap,
   Fin.val,chartW A⟩

theorem matrix_ok_fixed : ∀ c : Fin 21,MatrixOK (physicalChart c) := by
  unfold MatrixOK
  decide +kernel

theorem ll_table : ∀ (c : Fin 21) (i j : Fin 3),
    ((physicalChart c).W (smallI i).val (smallI j).val:Int)=w (cell c) i j := by decide +kernel

theorem lh_table : ∀ (c : Fin 21) (i : Fin 3) (j : Fin 4),
    ((physicalChart c).W (smallI i).val (bigI j).val:Int)=mixed (cell c) i j := by decide +kernel

theorem hh_table : ∀ (c : Fin 21) (i j : Fin 4),
    ((physicalChart c).W (bigI i).val (bigI j).val:Int)=large (cell c) i j := by decide +kernel

theorem low_indices_inj : Function.Injective smallI := by
  intro i j E
  apply Fin.ext
  exact congrArg (fun u : Fin 7 => u.val) E

theorem high_indices_inj : Function.Injective bigI := by
  intro i j E
  apply Fin.ext
  have H := congrArg Fin.val E
  change i.val+3=j.val+3 at H
  omega

theorem disjoint_indices (i : Fin 3) (j : Fin 4) : smallI i ≠ bigI j := by
  intro E
  have H := congrArg Fin.val E
  change i.val=j.val+3 at H
  have I := i.isLt
  omega

theorem low_low_bound (c : Fin 21) {r θ : Fin 7→ℝ} (A : Rays r θ) (R : In (physicalChart c) r)
    (i j : Fin 3) (D : i ≠ j) :
    tick (w (cell c) i j)≤ |θ (smallI j)-θ (smallI i)| ∧
      tick (w (cell c) i j)≤ Real.pi-|θ (smallI j)-θ (smallI i)| := by
  have Q := chart_abs (physicalChart c) (matrix_ok_fixed c) A R
    (smallI i) (smallI j) (fun h => D (low_indices_inj h))
  change tick ((physicalChart c).W (smallI i).val (smallI j).val:Int)≤ |θ (smallI j)-θ (smallI i)| ∧
    tick ((physicalChart c).W (smallI i).val (smallI j).val:Int)≤ Real.pi-|θ (smallI j)-θ (smallI i)| at Q
  rw [ll_table] at Q
  exact Q

theorem low_high_bound (c : Fin 21) {r θ : Fin 7→ℝ} (A : Rays r θ) (R : In (physicalChart c) r)
    (i : Fin 3) (j : Fin 4) :
    tick (mixed (cell c) i j)≤ |θ (bigI j)-θ (smallI i)| ∧
      tick (mixed (cell c) i j)≤ Real.pi-|θ (bigI j)-θ (smallI i)| := by
  have Q := chart_abs (physicalChart c) (matrix_ok_fixed c) A R
    (smallI i) (bigI j) (disjoint_indices i j)
  change tick ((physicalChart c).W (smallI i).val (bigI j).val:Int)≤ |θ (bigI j)-θ (smallI i)| ∧
    tick ((physicalChart c).W (smallI i).val (bigI j).val:Int)≤ Real.pi-|θ (bigI j)-θ (smallI i)| at Q
  rw [lh_table] at Q
  exact Q

theorem high_high_bound (c : Fin 21) {r θ : Fin 7→ℝ} (A : Rays r θ) (R : In (physicalChart c) r)
    (i j : Fin 4) (D : i ≠ j) :
    tick (large (cell c) i j)≤ |θ (bigI j)-θ (bigI i)| ∧
      tick (large (cell c) i j)≤ Real.pi-|θ (bigI j)-θ (bigI i)| := by
  have Q := chart_abs (physicalChart c) (matrix_ok_fixed c) A R
    (bigI i) (bigI j) (fun h => D (high_indices_inj h))
  change tick ((physicalChart c).W (bigI i).val (bigI j).val:Int)≤ |θ (bigI j)-θ (bigI i)| ∧
    tick ((physicalChart c).W (bigI i).val (bigI j).val:Int)≤ Real.pi-|θ (bigI j)-θ (bigI i)| at Q
  rw [hh_table] at Q
  exact Q

theorem perimeter_class_closes (c : Fin 21) {r θ : Fin 7→ℝ} (A : Rays r θ)
    (R : In (physicalChart c) r) (E : (cell c).isCapacity=false) : False := by
  have B := small_perimeter_abs (θ ∘ smallI) (fun i j => tick (w (cell c) i j))
    (fun i j h => low_low_bound c A R i j h)
  have G := A023393HighestSimpleGates.tick_strict (show (1000000:Int) < w (cell c) 0 1+w (cell c) 0 2+w (cell c) 1 2 by
    have H := perim_positive c E
    unfold perimeter at H
    omega)
  simp only [tick_pi,tick_add] at G
  linarith only [B,G]

end
end A023393R2PhysicalChart

namespace A023393R2PhysicalChart
open A023393PriorProjectionSmall A023393R2LowerFiniteCertified
open A023393CertifiedHighAngles A023393ProjectiveNormalize
open A023393ThreeLowFourHighCapacity
noncomputable section

theorem fixed_gap_over (c : Fin 21) (isCap : (cell c).isCapacity=true)
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (u v : Fin 4) (uv : u ≠ v) :
    Real.pi-tick (w (cell c) i k)-tick (w (cell c) k j) <
      tick (mixed (cell c) i u)+tick (large (cell c) u v)+tick (mixed (cell c) j v) := by
  have B := gap_margin_real c i j k isCap ij ik jk
  let A := cell c
  have H : triCap A i j k < min (qN A i+qN A j+N A)
      (min (qN A i+qM A j+M A) (qM A i+qN A j+M A)) := by
    change 0 < gapMargin A i j k at B
    unfold gapMargin at B
    omega
  have I : triCap A i j k < mixed A i u+large A u v+mixed A j v := by
    by_cases U : u=3
    · have V : v ≠ 3 := fun q => uv (U.trans q.symm)
      have Q := H.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      simp [mixed,large,U,V]
      omega
    · by_cases V : v=3
      · have Q := H.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        simp [mixed,large,U,V]
        omega
      · have Q := H.trans_le (min_le_left _ _)
        simp [mixed,large,U,V]
        omega
  have T := A023393HighestSimpleGates.tick_strict I
  dsimp only [A] at T
  simpa only [triCap,A023393HighestChartCosts.tick_sub,tick_add,tick_pi] using T

def lowRotate (θ : Fin 7→ℝ) (i : Fin 7) : ℝ := rotate (θ 0) (θ i)

theorem rays_low_rotate {r θ : Fin 7→ℝ} (P : Rays r θ) : Rays r (lowRotate θ) := by
  refine ⟨P.ru,P.unit,fun i => rotate_range (P.angle 0) (P.angle i),?_⟩
  intro i j D
  exact keep_signed (P.pair i j D) (rotate_cos (θ 0) (θ i) (θ j))

private theorem monotone_fin_three (s : Fin 3→ℝ)
    (A : s 0 ≤ s 1) (B : s 1 ≤ s 2) : Monotone s := by
  have K : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2 := by decide +kernel
  intro i j E
  rcases K i with rfl|rfl|rfl <;> rcases K j with rfl|rfl|rfl
  · exact le_rfl
  · exact A
  · exact A.trans B
  · exact False.elim ((by decide : ¬ (1:Fin 3) ≤ 0) E)
  · exact le_rfl
  · exact B
  · exact False.elim ((by decide : ¬ (2:Fin 3) ≤ 0) E)
  · exact False.elim ((by decide : ¬ (2:Fin 3) ≤ 1) E)
  · exact le_rfl

theorem order_three_from_zero (t : Fin 3→ℝ) (T : t 0=0) (N : ∀ i,0 ≤ t i) :
    ∃ e : Equiv.Perm (Fin 3),e 0=0 ∧ Monotone (t ∘ e) := by
  have A₁ : t 0 ≤ t 1 := by rw [T]; exact N 1
  have A₂ : t 0 ≤ t 2 := by rw [T]; exact N 2
  by_cases H : t 1 ≤ t 2
  · exact ⟨Equiv.refl _,rfl,monotone_fin_three t A₁ H⟩
  · let e := Equiv.swap (1:Fin 3) 2
    have E₀ : e 0=0 := by decide +kernel
    have E₁ : e 1=2 := by decide +kernel
    have E₂ : e 2=1 := by decide +kernel
    refine ⟨e,E₀,monotone_fin_three (t ∘ e) ?_ ?_⟩
    · change t (e 0) ≤ t (e 1)
      rw [E₀,E₁]
      exact A₂
    · change t (e 1) ≤ t (e 2)
      rw [E₁,E₂]
      exact le_of_not_ge H

theorem capacity_class_closes (c : Fin 21) {r θ : Fin 7→ℝ} (A : Rays r θ)
    (R : In (physicalChart c) r) (E : (cell c).isCapacity=true) : False := by
  let t := lowRotate θ
  have P : Rays r t := rays_low_rotate A
  let u₀ (i : Fin 3) := t (smallI i)
  have zero : u₀ 0=0 := rotate_anchor (θ 0)
  obtain ⟨e,e0,S⟩ := order_three_from_zero u₀ zero (fun i=>(P.angle (smallI i)).1)
  let u := u₀ ∘ e
  let x (i : Fin 4) := t (bigI i)
  let q (i j : Fin 3) := tick (w (cell c) (e i) (e j))
  let v (i : Fin 3) (j : Fin 4) := tick (mixed (cell c) (e i) j)
  let W (i j : Fin 4) := tick (large (cell c) i j)
  have u0 : u 0=0 := by change u₀ (e 0)=0; rw [e0,zero]
  have qsym (i j : Fin 3) : q i j=q j i := by simp [q,w,min_comm,max_comm]
  refine capacity_contradiction u x q v W u0 S qsym
    (fun i => (P.angle (bigI i)).1) ?_ ?_ ?_ ?_
  · intro i j D
    exact low_low_bound c P R (e i) (e j) (fun h => D (e.injective h))
  · intro i j
    exact low_high_bound c P R (e i) j
  · intro i j D O
    have Q := (high_high_bound c P R i j D).1
    rw [abs_of_nonneg (sub_nonneg.mpr O)] at Q
    exact Q
  · intro k i j D
    have ij : leftLow k ≠ rightLow k := by
      have L : ∀ k : Fin 3,leftLow k ≠ rightLow k := by decide +kernel
      exact L k
    have ik : leftLow k ≠ thirdLow k := by
      have L : ∀ k : Fin 3,leftLow k ≠ thirdLow k := by decide +kernel
      exact L k
    have jk : rightLow k ≠ thirdLow k := by
      have L : ∀ k : Fin 3,rightLow k ≠ thirdLow k := by decide +kernel
      exact L k
    exact fixed_gap_over c E (e (leftLow k)) (e (rightLow k)) (e (thirdLow k))
      (fun H=>ij (e.injective H)) (fun H=>ik (e.injective H)) (fun H=>jk (e.injective H)) i j D

theorem any_fixed_radius_chart_closes (c : Fin 21) {r θ : Fin 7→ℝ}
    (A : Rays r θ) (R : In (physicalChart c) r) : False := by
  cases E : (cell c).isCapacity with
  | false => exact perimeter_class_closes c A R E
  | true => exact capacity_class_closes c A R E

end
end A023393R2PhysicalChart

namespace A023393R2PhysicalChart
open A023393PriorProjectionSmall A023393R2LowerFiniteCertified
open A023393M5 A023393ActualOuterChain A023393HighestPrefixRails
open A023393ThreeSmallRadiusRanges
noncomputable section

def bandCell (b : Fin 3) (l : Fin 7) : Fin 21 :=
  ⟨7*b.val+l.val,by have hb:=b.isLt;have hl:=l.isLt;omega⟩

theorem band_cap_map : ∀ (b : Fin 3) (l : Fin 7),
    (cell (bandCell b l)).ordinaryCap=radius5Cap b ∧ (cell (bandCell b l)).markCap=bandHi b := by
  decide +kernel

theorem low_cell_projection : ∀ (b : Fin 3) (l : Fin 7) (i : Fin 3),
    let d := leafData[l.val]?.getD (#[],#[])
    (physicalChart (bandCell b l)).lo (smallI i)=d.1[i.val]?.getD 0 ∧
    (physicalChart (bandCell b l)).hi (smallI i)=d.2[i.val]?.getD 0 := by
  decide +kernel

private theorem scaled_lower (v : Nat) (x : ℝ) : (v:ℝ) ≤ 1000*x ↔ rad v ≤ x := by
  unfold rad
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1000),mul_comm x 1000]

private theorem scaled_upper (v : Nat) (x : ℝ) : 1000*x ≤ (v:ℝ) ↔ x ≤ rad v := by
  unfold rad
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1000),mul_comm x 1000]

/-- The genuine lower radius rail, using only the recorded 21 low
projection cases, not the later highest-band chart. -/
theorem second_index_lower {r θ : Fin 14→ℝ} (P : Rays r θ) (b : Fin 3)
    (h1 : r 1 ≤ rad 1960) (h3 : rad 2586 ≤ r 3)
    (h5 : r 5 ≤ rad (radius5Cap b)) (h6 : r 6 ≤ rad (bandHi b)) :
    rad 2193 < r 2 := by
  by_contra! bad
  let x := 1000*r 0
  let y := 1000*r 1
  let z := 1000*r 2
  have XY : x ≤ y := mul_le_mul_of_nonneg_left (P.ru (by decide : (0:Fin 14) ≤ 1)) (by norm_num)
  have YZ : y ≤ z := mul_le_mul_of_nonneg_left (P.ru (by decide : (1:Fin 14) ≤ 2)) (by norm_num)
  have X0 : 1000 ≤ x := (scaled_lower 1000 _).mpr (by simpa [rad] using P.unit 0)
  have Y0 : 1414 ≤ y := (scaled_lower 1414 _).mpr (first_low_lower P)
  have Y1 : y ≤ 1960 := (scaled_upper 1960 _).mpr h1
  have Z1 : z ≤ 2193 := (scaled_upper 2193 _).mpr bad
  obtain ⟨l,C⟩ := real_low_cover x y z XY YZ X0 Y0 Y1 Z1
  let f := offset 7 14 0 (by decide)
  let c := bandCell b l
  have caps : (cell c).ordinaryCap=radius5Cap b ∧ (cell c).markCap=bandHi b := band_cap_map b l
  have X (u : Fin 3) : radius x y z u=1000*r (f (smallI u)) := by
    fin_cases u <;> rfl
  have A : Rays (r ∘ f) (θ ∘ f) := vertical_subset (offset_strict 7 14 0 (by decide)) P
  have R : In (physicalChart c) (r ∘ f) := by
    intro i
    by_cases E : i.val < 3
    · let j : Fin 3 := ⟨i.val,E⟩
      have J : smallI j=i := Fin.ext rfl
      have Q := C j
      dsimp only [covers] at Q
      have B := low_cell_projection b l j
      change rad ((physicalChart c).lo i) ≤ r (f i) ∧ r (f i) ≤ rad ((physicalChart c).hi i)
      rw [←J,B.1,B.2]
      rw [X j] at Q
      exact ⟨(scaled_lower _ _).mp Q.1,(scaled_upper _ _).mp Q.2⟩
    · have hL : (3:Fin 14) ≤ f i := by change 3 ≤ 0+i.val; omega
      change rad ((physicalChart c).lo i) ≤ r (f i) ∧ r (f i) ≤ rad ((physicalChart c).hi i)
      refine ⟨?_,?_⟩
      · simpa only [physicalChart,if_neg E] using h3.trans (P.ru hL)
      · by_cases Q : i.val=6
        · have T : f i=6 := Fin.ext (by change 0+i.val=6; omega)
          simpa only [physicalChart,if_neg E,if_pos Q,T,caps.2] using h6
        · have i5 : f i ≤ (5:Fin 14) := by
            have I := i.isLt
            change 0+i.val ≤ 5
            omega
          have U := (P.ru i5).trans h5
          simpa only [physicalChart,if_neg E,if_neg Q,caps.1] using U
  exact any_fixed_radius_chart_closes c A R

end
end A023393R2PhysicalChart

namespace A023393UniformUpperRailGates
open A023393M5 A023393HighestChartCosts A023393CertifiedHighAngles
open A023393HighestIntegerEvaluator A023393HighestPersistentCuts A023393HighestCornerBridge
open A023393SelectedCornerWalk
noncomputable section

def gateData : Array (Array Nat × Array Nat) := #[
(#[3034,3034,1000,1000,1000,1000,3740,5013],#[3195,3195,1000,1000,1000,1000,3785,5013]),
(#[2193,3107,1000,1000,1000,1000,3740,5013],#[3013,3195,1000,1000,1000,1000,3785,5013]),
(#[3013,3107,1000,1000,1000,1000,3740,5013],#[3195,3195,1000,1000,1000,1000,3785,5013]),
(#[3031,3031,1000,1000,1000,1000,3785,5013],#[3183,3183,1000,1000,1000,1000,3793,5013]),
(#[2193,3090,1000,1000,1000,1000,3785,5013],#[3013,3183,1000,1000,1000,1000,3793,5013]),
(#[3013,3090,1000,1000,1000,1000,3785,5013],#[3183,3183,1000,1000,1000,1000,3793,5013]),
(#[3030,3030,1000,1000,1000,1000,3793,5013],#[3181,3181,1000,1000,1000,1000,3796,5013]),
(#[2193,3087,1000,1000,1000,1000,3793,5013],#[3013,3181,1000,1000,1000,1000,3796,5013]),
(#[3013,3087,1000,1000,1000,1000,3793,5013],#[3181,3181,1000,1000,1000,1000,3796,5013])
]

def gateBox (i : Fin 9) : RadialBox :=
  let q := gateData[i.val]?.getD (#[],#[])
  ⟨fun j => q.1[j]?.getD 0,fun j => q.2[j]?.getD 0⟩

def gateTicks : TickTable := .node ⟨3034,3034,213825⟩ (.node ⟨3013,3181,208622⟩ (.node ⟨2193,3183,213337⟩ (.node ⟨2193,3107,221363⟩ (.node ⟨2193,3090,223120⟩ (.node ⟨2193,3087,223429⟩ .empty .empty) .empty) (.node ⟨2193,3181,213552⟩ .empty .empty)) (.node ⟨3013,3090,212405⟩ (.node ⟨3013,3087,212525⟩ (.node ⟨2193,3195,212043⟩ .empty .empty) .empty) (.node ⟨3013,3107,211721⟩ .empty .empty))) (.node ⟨3030,5013,21256⟩ (.node ⟨3030,3030,214119⟩ (.node ⟨3013,3195,208014⟩ (.node ⟨3013,3183,208536⟩ .empty .empty) .empty) (.node ⟨3030,3181,208161⟩ .empty .empty)) (.node ⟨3031,3183,208050⟩ (.node ⟨3031,3031,214045⟩ .empty .empty) (.node ⟨3031,5013,21866⟩ .empty .empty)))) (.node ⟨3181,5013,64064⟩ (.node ⟨3090,3183,206369⟩ (.node ⟨3087,3181,206535⟩ (.node ⟨3034,5013,23598⟩ (.node ⟨3034,3195,207462⟩ .empty .empty) .empty) (.node ⟨3087,5013,43647⟩ .empty .empty)) (.node ⟨3107,5013,48920⟩ (.node ⟨3107,3195,205406⟩ (.node ⟨3090,5013,44486⟩ .empty .empty) .empty) (.node ⟨3181,3181,203583⟩ .empty .empty))) (.node ⟨3740,5013,114006⟩ (.node ⟨3195,3195,202660⟩ (.node ⟨3183,5013,64409⟩ (.node ⟨3183,3183,203451⟩ .empty .empty) .empty) (.node ⟨3195,5013,66421⟩ .empty .empty)) (.node ⟨3793,5013,116333⟩ (.node ⟨3785,5013,115997⟩ .empty .empty) (.node ⟨3796,5013,116458⟩ .empty .empty))))

/-- One bracket at either end, plus the real chord across the
two vertices in adjacent ordinary slots. -/
def gateTrace : List Recipe := [(-488600,[1,7,15,55,55])]

theorem gate_table_ok : tableOK gateTicks=true := by decide +kernel

theorem gate_corners_ok : ∀ i : Fin 9, checksCorners gateTicks (gateBox i) gateTrace=true := by decide +kernel

private theorem finite_box_positive : ∀ (i : Fin 9) (j : Fin 8),
    0 < (gateBox i).lo j.val ∧ (gateBox i).lo j.val ≤ (gateBox i).hi j.val := by decide +kernel

theorem gate_box_positive (i : Fin 9) : ∀ j < 8,
    0 < (gateBox i).lo j ∧ (gateBox i).lo j ≤ (gateBox i).hi j :=
  fun j h => finite_box_positive i ⟨j,h⟩

private theorem gate_edges_good : ∀ q∈gateTrace,∀ p∈q.2,p/8 < p%8 ∧ p/8 < 8 := by
  intro q qh p ph
  have Q := List.mem_singleton.mp qh
  subst q
  have H : p=1 ∨ p=7 ∨ p=15 ∨ p=55 := by simpa [gateTrace] using ph
  rcases H with rfl|rfl|rfl|rfl <;> decide +kernel

/-- This is a real concavity theorem on each full rectangle, not
a statement merely about its corners. -/
theorem gate_budget_impossible (i : Fin 9) {y : Fin 8→ℝ}
    (hy : InBox (loLog (gateBox i)) (hiLog (gateBox i)) y)
    (U : (piece gateTicks (gateBox i) 1).value y + (piece gateTicks (gateBox i) 7).value y +
          (piece gateTicks (gateBox i) 15).value y + 2*(piece gateTicks (gateBox i) 55).value y
          ≤ tick 488600) : False := by
  have Q := A023393SelectedCornerWalk.certify_corner_positive gate_table_ok (gate_box_positive i)
    gate_edges_good (gate_corners_ok i) hy
  simp only [gateTrace,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value,tick_neg] at Q
  linarith only [Q,U]

theorem adjacent_core_budget {b s : Nat→Nat} {w t : Nat→ℝ} (C : Core b s w t)
    {i j : Nat} (hi0 : 0 < i) (hj0 : 0 < j) (hi : i < 5) (hj : j < 5)
    (hij : i < j) (H : s i+1=s j) (smax : s j ≤ 5) :
    w (pair (b i) (b j))+w (pair (b i) 7)+w (pair (b j) 7)+2*w (pair 6 7) ≤ tick 488600 := by
  have Q := C.chord i j hi hj hij.ne
  have Hji : ¬j < i := Nat.not_lt_of_ge hij.le
  simp [Hji,turn,tick_zero] at Q
  have F := C.bracketStart i hi0 hi
  have G := C.bracketStop j hj0 hj
  have Hnat : s i+(5-s j)=4 := by omega
  have hStep : tick (step (s i))+tick (step (5-s j))=tick 511400 := by
    rw [←tick_add]
    congr 1
    simp [step,←Int.add_mul,←Nat.cast_add,Hnat]
  have hp : tick 511400+tick 488600=Real.pi := by
    rw [←tick_add,show (511400:Int)+488600=1000000 by decide,tick_pi]
  linarith only [Q,F,G,hStep,hp]

end
end A023393UniformUpperRailGates

namespace A023393ActualRailGate
open A023393PriorProjectionSmall A023393M5 A023393CertifiedHighAngles
open A023393ActualOuterChain A023393HighestChartCosts A023393HighPhysicalWeights
open A023393HighestPersistentCuts A023393HighestIntegerEvaluator A023393HighestCornerBridge
open A023393UniformUpperRailGates A023393ClippedCorner
noncomputable section

def minimumRail (b : Fin 3) : Nat := if b=0 then 3034 else if b=1 then 3031 else 3030
def maximumRail (b : Fin 3) : Nat := if b=0 then 3107 else if b=1 then 3090 else 3087

def gateIndex (b c : Fin 3) : Fin 9 :=
  ⟨3*b.val+c.val,by have P := b.isLt; have Q := c.isLt; omega⟩

def gateRadius (r : Fin 14→ℝ) (p q : Fin 14) (j : Fin 8) : ℝ :=
  if j=0 then r p else if j=1 then r q else if j=6 then r 6 else if j=7 then r 7 else 1

def gateLog (r : Fin 14→ℝ) (p q : Fin 14) (j : Fin 8) : ℝ :=
  Real.log (gateRadius r p q j)

def smallLower (b c : Fin 3) : Nat :=
  if c=0 then minimumRail b else if c=1 then 2193 else 3013
def largeLower (b c : Fin 3) : Nat :=
  if c=0 then minimumRail b else maximumRail b
def smallUpper (b c : Fin 3) : Nat := if c=1 then 3013 else radius5Cap b

def expectedLo (b c : Fin 3) (j : Fin 8) : Nat :=
  if j=0 then smallLower b c else if j=1 then largeLower b c
  else if j=6 then bandLo b else if j=7 then 5013 else 1000
def expectedHi (b c : Fin 3) (j : Fin 8) : Nat :=
  if j=0 then smallUpper b c else if j=1 then radius5Cap b
  else if j=6 then bandHi b else if j=7 then 5013 else 1000

theorem gate_literals : ∀ (b c : Fin 3) (j : Fin 8),
    (gateBox (gateIndex b c)).lo j.val=expectedLo b c j ∧
      (gateBox (gateIndex b c)).hi j.val=expectedHi b c j := by decide +kernel

theorem gate_mem {r : Fin 14→ℝ} {p q : Fin 14} (b c : Fin 3)
    (A : rad (smallLower b c) ≤ r p ∧ r p ≤ rad (smallUpper b c))
    (B : rad (largeLower b c) ≤ r q ∧ r q ≤ rad (radius5Cap b))
    (C : rad (bandLo b) ≤ r 6 ∧ r 6 ≤ rad (bandHi b)) (D : r 7=rad 5013) :
    InBox (loLog (gateBox (gateIndex b c))) (hiLog (gateBox (gateIndex b c))) (gateLog r p q) := by
  intro j
  have P : rad ((gateBox (gateIndex b c)).lo j.val) ≤ gateRadius r p q j ∧
      gateRadius r p q j ≤ rad ((gateBox (gateIndex b c)).hi j.val) := by
    rw [(gate_literals b c j).1,(gate_literals b c j).2]
    fin_cases j
    · exact A
    · exact B
    · change rad 1000 ≤ (1:ℝ) ∧ (1:ℝ) ≤ rad 1000; norm_num [rad]
    · change rad 1000 ≤ (1:ℝ) ∧ (1:ℝ) ≤ rad 1000; norm_num [rad]
    · change rad 1000 ≤ (1:ℝ) ∧ (1:ℝ) ≤ rad 1000; norm_num [rad]
    · change rad 1000 ≤ (1:ℝ) ∧ (1:ℝ) ≤ rad 1000; norm_num [rad]
    · exact C
    · change rad 5013 ≤ r 7 ∧ r 7 ≤ rad 5013; rw [D]; exact ⟨le_rfl,le_rfl⟩
  have T := radius_pos_of_box (gate_box_positive (gateIndex b c)) j
  exact ⟨Real.log_le_log T.1 P.1,Real.log_le_log (T.1.trans_le P.1) P.2⟩

private theorem level_exp {r θ : Fin 14→ℝ} (P : Rays r θ) (j : Fin 14) :
    Real.exp (Real.log (r j))=r j :=
  Real.exp_log ((by norm_num : (0:ℝ) < 1).trans_le (P.unit j))

theorem gate_exp0 {r θ : Fin 14→ℝ} (P : Rays r θ) (p q : Fin 14) :
    Real.exp (gateLog r p q 0)=r p :=
  level_exp P p
theorem gate_exp1 {r θ : Fin 14→ℝ} (P : Rays r θ) (p q : Fin 14) :
    Real.exp (gateLog r p q 1)=r q :=
  level_exp P q
theorem gate_exp6 {r θ : Fin 14→ℝ} (P : Rays r θ) (p q : Fin 14) :
    Real.exp (gateLog r p q 6)=r 6 :=
  level_exp P 6
theorem gate_exp7 {r θ : Fin 14→ℝ} (P : Rays r θ) (p q : Fin 14) :
    Real.exp (gateLog r p q 7)=r 7 :=
  level_exp P 7

/-- Only the two coordinates in a recipe edge are used: arbitrary padding
of the other radial-box coordinates is immaterial. -/
theorem actual_gate_arc {r θ : Fin 14→ℝ} (P : Rays r θ) (c : Fin 9) {y : Fin 8→ℝ}
    (Y : InBox (loLog (gateBox c)) (hiLog (gateBox c)) y)
    {code : Nat} (Z : code/8 < code%8 ∧ code/8 < 8)
    {i j : Fin 14} (D : i ≠ j) (O : r i ≤ r j)
    (A : Real.exp (y (fstIdx code))=r i) (B : Real.exp (y (sndIdx code))=r j) :
    (piece gateTicks (gateBox c) code).value y ≤ |θ j-θ i| ∧
      (piece gateTicks (gateBox c) code).value y ≤ Real.pi-|θ j-θ i| := by
  let δ := |θ j-θ i|
  have H : 0 ≤ δ ∧ δ ≤ Real.pi := ⟨abs_nonneg _,abs_le.mpr
    ⟨by linarith only [(P.angle j).1,(P.angle i).2],
      by linarith only [(P.angle i).1,(P.angle j).2]⟩⟩
  have E : Real.cos δ=Real.cos (θ j-θ i) := by
    dsimp only [δ]
    by_cases F : θ i ≤ θ j
    · rw [abs_of_nonneg (sub_nonneg.mpr F)]
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge F))),Real.cos_neg]
  have W := P.pair i j D
  rw [←E] at W
  refine piece_le_signed_arcs gate_table_ok (gate_box_positive c) Y Z ?_ H ?_
  · rw [A,B]
    exact O
  · rw [A,B]
    exact W

end
end A023393ActualRailGate

namespace A023393ActualRailGate
open A023393PriorProjectionSmall A023393M5 A023393CertifiedHighAngles
open A023393ActualOuterChain A023393HighestChartCosts A023393HighPhysicalWeights
open A023393HighestPersistentCuts A023393HighestIntegerEvaluator A023393HighestCornerBridge
open A023393UniformUpperRailGates A023393ClippedCorner A023393UniformCoreFromOuter
noncomputable section

theorem adjacent_gate_budget {r θ : Fin 14→ℝ} (P : Rays r θ)
    (outerRadius : ∀ i : Fin 14,7 ≤ i → r i=rad 5013)
    (out lab : Nat→Fin 14) (s : Nat→Nat) (F : Frame (θ ∘ out) (θ ∘ lab) s)
    (AS : ∀ i ≤ 6,7 ≤ out i) (marked : lab 0=6)
    {i j : Nat} (hi0 : 0 < i) (hj0 : 0 < j) (hi : i < 5) (hj : j < 5)
    (Adj : s i+1=s j)
    {p q : Fin 14} (pq : p < q) (p5 : p ≤ 5) (q5 : q ≤ 5)
    (labels : (p=lab i ∧ q=lab j) ∨ (p=lab j ∧ q=lab i))
    (c : Fin 9) (Y : InBox (loLog (gateBox c)) (hiLog (gateBox c)) (gateLog r p q)) :
    (piece gateTicks (gateBox c) 1).value (gateLog r p q) +
      (piece gateTicks (gateBox c) 7).value (gateLog r p q) +
      (piece gateTicks (gateBox c) 15).value (gateLog r p q) +
      2*(piece gateTicks (gateBox c) 55).value (gateLog r p q) ≤ tick 488600 := by
  let y := gateLog r p q
  let w (i : Nat) := (piece gateTicks (gateBox c) i).value y
  have P0 : Real.exp (y 0)=r p := gate_exp0 P p q
  have P1 : Real.exp (y 1)=r q := gate_exp1 P p q
  have P6 : Real.exp (y 6)=r 6 := gate_exp6 P p q
  have P7 : Real.exp (y 7)=r 7 := gate_exp7 P p q
  have atOut (z : Fin 14) (Z : 7 ≤ z) : Real.exp (y 7)=r z :=
    P7.trans ((outerRadius 7 le_rfl).trans (outerRadius z Z).symm)
  have K1 : w 1 ≤ |θ q-θ p| := by
    exact (actual_gate_arc P c Y (code:=1) (by decide +kernel) pq.ne (P.ru pq.le) P0 P1).1
  have K7 (z : Fin 14) (Z : 7 ≤ z) : w 7 ≤ |θ z-θ p| := by
    have E : p < z := p5.trans_lt ((by decide : (5:Fin 14) < 7).trans_le Z)
    exact (actual_gate_arc P c Y (code:=7) (by decide +kernel) E.ne (P.ru E.le) P0 (atOut z Z)).1
  have K15 (z : Fin 14) (Z : 7 ≤ z) : w 15 ≤ |θ z-θ q| := by
    have E : q < z := q5.trans_lt ((by decide : (5:Fin 14) < 7).trans_le Z)
    exact (actual_gate_arc P c Y (code:=15) (by decide +kernel) E.ne (P.ru E.le) P1 (atOut z Z)).1
  have K55 (z : Fin 14) (Z : 7 ≤ z) :
      w 55 ≤ |θ z-θ 6| ∧ w 55 ≤ Real.pi-|θ z-θ 6| := by
    have E : (6:Fin 14) < z := (by decide : (6:Fin 14) < 7).trans_le Z
    exact actual_gate_arc P c Y (code:=55) (by decide +kernel) E.ne (P.ru E.le) P6 (atOut z Z)
  have Sᵢ : s i < 6 := F.slot i hi0 hi
  have Sⱼ : s j < 6 := F.slot j hj0 hj
  have J' : s j+1 ≤ 6 := Nat.succ_le_iff.mpr Sⱼ
  have HL : θ (out (s i)) ≤ θ (lab i) := F.prior i hi0 hi
  have HR : θ (lab j) ≤ θ (out (s j+1)) := F.after j hj0 hj
  have HM₀ : θ 6 ≤ θ (out 0) := by
    have T : θ (lab 0) ≤ θ (out 0) := F.first
    rwa [marked] at T
  have HM₆ : θ 6 ≤ θ (out 6) := by
    have T : θ (lab 0) ≤ θ (out 6) := F.last
    rwa [marked] at T
  have HM : θ (lab i) ≤ θ (lab j) := by
    have E : θ (lab i) ≤ θ (out (s i+1)) := F.after i hi0 hi
    rw [Adj] at E
    exact E.trans (F.prior j hj0 hj)
  have M₀ := (K55 (out 0) (AS 0 (by decide))).1
  have M₆ := (K55 (out 6) (AS 6 (by decide))).2
  rw [abs_of_nonneg (sub_nonneg.mpr HM₀)] at M₀
  rw [abs_of_nonneg (sub_nonneg.mpr HM₆)] at M₆
  have A₀ : tick (step (s i)) ≤ θ (out (s i))-θ (out 0) := by
    have T : tick (step (s i-0)) ≤ θ (out (s i))-θ (out 0) :=
      F.span 0 (s i) Sᵢ.le (Nat.zero_le _)
    simpa only [Nat.sub_zero] using T
  have A₆ : tick (step (5-s j)) ≤ θ (out 6)-θ (out (s j+1)) := by
    have T : tick (step (6-(s j+1))) ≤ θ (out 6)-θ (out (s j+1)) :=
      F.span (s j+1) 6 (by decide) J'
    have E : 6-(s j+1)=5-s j := by omega
    rwa [E] at T
  have st : tick (step (s i))+tick (step (5-s j))=tick 511400 := by
    have E : s i+(5-s j)=4 := by omega
    rw [←tick_add]
    congr 1
    simp [step,←Int.add_mul,←Nat.cast_add,E]
  have piSum : tick 511400+tick 488600=Real.pi := by
    rw [←tick_add,show (511400:Int)+488600=1000000 from by decide,tick_pi]
  change w 1+w 7+w 15+2*w 55 ≤ tick 488600
  rcases labels with ⟨L,R⟩ | ⟨R,L⟩
  · have V := K7 (out (s i)) (AS (s i) Sᵢ.le)
    have U := K15 (out (s j+1)) (AS (s j+1) J')
    rw [L] at V
    rw [R] at U
    rw [L,R] at K1
    rw [abs_of_nonpos (sub_nonpos.mpr HL)] at V
    rw [abs_of_nonneg (sub_nonneg.mpr HR)] at U
    rw [abs_of_nonneg (sub_nonneg.mpr HM)] at K1
    linarith only [V,U,K1,M₀,M₆,A₀,A₆,st,piSum]
  · have V := K15 (out (s i)) (AS (s i) Sᵢ.le)
    have U := K7 (out (s j+1)) (AS (s j+1) J')
    rw [L] at V
    rw [R] at U
    rw [R,L] at K1
    rw [abs_of_nonpos (sub_nonpos.mpr HL)] at V
    rw [abs_of_nonneg (sub_nonneg.mpr HR)] at U
    rw [abs_of_nonpos (sub_nonpos.mpr HM)] at K1
    linarith only [V,U,K1,M₀,M₆,A₀,A₆,st,piSum]

/-- The adjacent slots do not assume the smaller-radius rails.  The
three previously certified rectangles cover each failure of a rail. -/
theorem adjacent_orders_force_smaller_radii {r θ : Fin 14→ℝ} (P : Rays r θ)
    (outerRadius : ∀ i : Fin 14,7 ≤ i → r i=rad 5013)
    (out lab : Nat→Fin 14) (s : Nat→Nat) (F : Frame (θ ∘ out) (θ ∘ lab) s)
    (AS : ∀ i ≤ 6,7 ≤ out i)
    (L : ∀ (k : Nat) (_ : 0 < k) (_ : k < 5),(2:Fin 14) ≤ lab k ∧ lab k < 6)
    (M : lab 0=6)
    {i j : Nat} (hi0 : 0 < i) (hj0 : 0 < j) (hi : i < 5) (hj : j < 5)
    (_N : lab i ≠ lab j) (Adj : s i+1=s j)
    {p q : Fin 14} (pq : p < q)
    (maps : (p=lab i ∧ q=lab j) ∨ (p=lab j ∧ q=lab i))
    (b : Fin 3) (r2 : rad 2193 ≤ r 2) (r5 : r 5 ≤ rad (radius5Cap b))
    (r6 : rad (bandLo b) ≤ r 6 ∧ r 6 ≤ rad (bandHi b)) :
    r p < rad (minimumRail b) ∧ r q < rad (maximumRail b) := by
  have in_range (k : Fin 14) (E : k=lab i ∨ k=lab j) : 2 ≤ k ∧ k ≤ 5 := by
    rcases E with rfl|rfl
    · have T : (lab i).val < 6 := (L i hi0 hi).2
      exact ⟨(L i hi0 hi).1,(show (lab i).val ≤ 5 by omega)⟩
    · have T : (lab j).val < 6 := (L j hj0 hj).2
      exact ⟨(L j hj0 hj).1,(show (lab j).val ≤ 5 by omega)⟩
  have PL : 2 ≤ p ∧ p ≤ 5 := by
    apply in_range p
    rcases maps with ⟨U,_⟩|⟨U,_⟩
    · exact Or.inl U
    · exact Or.inr U
  have QL : 2 ≤ q ∧ q ≤ 5 := by
    apply in_range q
    rcases maps with ⟨_,U⟩|⟨_,U⟩
    · exact Or.inr U
    · exact Or.inl U
  have Plo := r2.trans (P.ru PL.1)
  have Phi := (P.ru PL.2).trans r5
  have Qhi := (P.ru QL.2).trans r5
  have QP := P.ru pq.le
  have impossible (c : Fin 3)
      (X : rad (smallLower b c) ≤ r p ∧ r p ≤ rad (smallUpper b c))
      (Z : rad (largeLower b c) ≤ r q ∧ r q ≤ rad (radius5Cap b)) : False := by
    have E := gate_mem b c X Z r6 (outerRadius 7 le_rfl)
    exact gate_budget_impossible (gateIndex b c) E
      (adjacent_gate_budget P outerRadius out lab s F AS M hi0 hj0 hi hj Adj pq PL.2 QL.2 maps _ E)
  constructor
  · by_contra! E
    exact impossible 0 ⟨E,Phi⟩ ⟨E.trans QP,Qhi⟩
  · by_contra! E
    by_cases S : r p ≤ rad 3013
    · exact impossible 1 ⟨Plo,S⟩ ⟨E,Qhi⟩
    · exact impossible 2 ⟨le_of_lt (lt_of_not_ge S),Phi⟩ ⟨E,Qhi⟩

end
end A023393ActualRailGate

namespace A023393PhysicalOrdinaryFrame
open A023393PriorProjectionSmall A023393M5 A023393ActualOuterChain
open A023393ActualRailGate A023393OrdinaryShapeExtraction A023393OrdinaryHighActualArcs
open A023393UniformCoreFromOuter
noncomputable section

theorem ordered_actual_neighbor {r θ : Fin 14→ℝ} (P : Rays r θ)
    (outerRadius : ∀ i : Fin 14,7 ≤ i → r i=rad 5013)
    {a : Fin 7→ℝ} (C : FourSlots a (θ ∘ ordinaryIndex))
    (out : Nat→Fin 14) (F : Frame (θ ∘ out) (θ ∘ label C) (slot C))
    (A : ∀ i ≤ 6,7 ≤ out i)
    (band : Fin 3) (r2 : rad 2193 ≤ r 2) (r5 : r 5 ≤ rad (radius5Cap band))
    (r6 : rad (bandLo band) ≤ r 6 ∧ r 6 ≤ rad (bandHi band))
    {i j : Fin 4} (D : i ≠ j) (H : (C.slots i).val+1=(C.slots j).val) :
    ∃ p q : Fin 14,p < q ∧ 2 ≤ p ∧ 3 ≤ q ∧
      ((p=label C (position i) ∧ q=label C (position j)) ∨
       (p=label C (position j) ∧ q=label C (position i))) ∧
      r p < rad (minimumRail band) ∧ r q < rad (maximumRail band) := by
  have N := label_distinct_at C D
  have hi0 : 0 < position i := Nat.succ_pos _
  have hj0 : 0 < position j := Nat.succ_pos _
  have hi : position i < 5 := by unfold position;have H := i.isLt;omega
  have hj : position j < 5 := by unfold position;have H := j.isLt;omega
  have L (k : Nat) (h0 : 0 < k) (h : k < 5) := label_in_four C h0 h
  have K : slot C (position i)+1=slot C (position j) := by simpa only [slot_at] using H
  have M : label C 0=6 := rfl
  obtain ⟨p,q,J,E⟩ : ∃ p q : Fin 14,p < q ∧
      ((p=label C (position i) ∧ q=label C (position j)) ∨
       (p=label C (position j) ∧ q=label C (position i))) := by
    rcases lt_or_gt_of_ne N with T|T
    · exact ⟨_,_,T,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,_,T,Or.inr ⟨rfl,rfl⟩⟩
  have P2 : (2:Fin 14) ≤ p := by
    rcases E with ⟨U,_⟩ | ⟨U,_⟩
    · simpa only [U] using (L _ hi0 hi).1
    · simpa only [U] using (L _ hj0 hj).1
  have Q3 : (3:Fin 14) ≤ q := by
    change 2 ≤ p.val at P2
    change p.val < q.val at J
    change 3 ≤ q.val
    omega
  have T := adjacent_orders_force_smaller_radii P outerRadius out (label C) (slot C)
    F A L M hi0 hj0 hi hj N K J E band r2 r5 r6
  exact ⟨p,q,J,P2,Q3,E,T.1,T.2⟩

theorem global_neighbor_upper {r θ : Fin 14→ℝ} (P : Rays r θ)
    (outerRadius : ∀ i : Fin 14,7 ≤ i → r i=rad 5013)
    {a : Fin 7→ℝ} (C : FourSlots a (θ ∘ ordinaryIndex))
    (out : Nat→Fin 14) (F : Frame (θ ∘ out) (θ ∘ label C) (slot C))
    (A : ∀ i ≤ 6,7 ≤ out i)
    (band : Fin 3) (r2 : rad 2193 ≤ r 2) (r5 : r 5 ≤ rad (radius5Cap band))
    (r6 : rad (bandLo band) ≤ r 6 ∧ r 6 ≤ rad (bandHi band)) :
    r 2 < rad (minimumRail band) ∧ r 3 < rad (maximumRail band) := by
  obtain ⟨i,j,D,H⟩ := exists_adjacent_slots C
  obtain ⟨p,q,_,P2,Q3,_,hp,hq⟩ := ordered_actual_neighbor P outerRadius C out F A band r2 r5 r6 D H
  exact ⟨(P.ru P2).trans_lt hp,(P.ru Q3).trans_lt hq⟩

theorem marked_radius_isolated {r θ : Fin 14→ℝ} (P : Rays r θ)
    (outerRadius : ∀ i : Fin 14,7 ≤ i → r i=rad 5013)
    {a : Fin 7→ℝ} (C : FourSlots a (θ ∘ ordinaryIndex))
    (out : Nat→Fin 14) (F : Frame (θ ∘ out) (θ ∘ label C) (slot C))
    (A : ∀ i ≤ 6,7 ≤ out i)
    (band : Fin 3) (r2 : rad 2193 ≤ r 2) (r5 : r 5 ≤ rad (radius5Cap band))
    (r5L : rad 3113 ≤ r 5) (r6 : rad (bandLo band) ≤ r 6 ∧ r 6 ≤ rad (bandHi band)) :
    ∀ j,j ≠ C.order.symm 3 →
      ((C.slots j).val+1 ≠ (C.slots (C.order.symm 3)).val ∧
       (C.slots (C.order.symm 3)).val+1 ≠ (C.slots j).val) := by
  let k := C.order.symm 3
  have L₀ : label C (position k)=5 := by
    rw [label_at]
    change ordinaryIndex (C.order (C.order.symm 3))=5
    rw [C.order.apply_symm_apply]
    decide +kernel
  have rB : rad (maximumRail band) < rad 3113 := by
    have B : ∀ b : Fin 3, maximumRail b < 3113 := by decide +kernel
    unfold rad
    exact div_lt_div_of_pos_right (by exact_mod_cast B band) (by norm_num)
  have bad (i j : Fin 4) (D : i ≠ j) (H : (C.slots i).val+1=(C.slots j).val)
      (E : i=k ∨ j=k) : False := by
    obtain ⟨p,q,pq,_,_,maps,_,U⟩ :=
      ordered_actual_neighbor P outerRadius C out F A band r2 r5 r6 D H
    have L (u : Fin 4) : label C (position u) < 6 := by
      have b := u.isLt
      exact (label_in_four C (i:=position u) (Nat.succ_pos _) (by unfold position;omega)).2
    have Q : q=5 := by
      rcases maps with ⟨P1,Q1⟩ | ⟨P1,Q1⟩ <;> rcases E with H|H
      · rw [H,L₀] at P1
        have Q6 : q < 6 := by rw [Q1]; exact L j
        have V : p.val < q.val := pq
        apply Fin.ext
        change q.val=5
        rw [P1] at V
        have U : q.val < 6 := Q6
        omega
      · rw [H,L₀] at Q1
        exact Q1
      · rw [H,L₀] at Q1
        exact Q1
      · rw [H,L₀] at P1
        have Q6 : q < 6 := by rw [Q1]; exact L i
        have V : p.val < q.val := pq
        apply Fin.ext
        change q.val=5
        rw [P1] at V
        have U : q.val < 6 := Q6
        omega
    rw [Q] at U
    exact (U.trans rB).not_ge r5L
  intro j D
  exact ⟨fun H=>bad j k D H (Or.inr rfl),fun H=>bad k j D.symm H (Or.inl rfl)⟩

end
end A023393PhysicalOrdinaryFrame

namespace A023393ActualShapeAddress
open A023393SortedAtlas A023393OrdinaryShapeExtraction A023393OrdinaryHighActualArcs
open A023393PhysicalOrdinaryFrame A023393UniformRealWeightBridge
noncomputable section

def labelList (o : Fin 4 ≃ Fin 4) : List Nat :=
  List.ofFn (fun i => (o i).val+2)

def slotList (p : Fin 4→Fin 6) : List Nat :=
  List.ofFn (fun i => (p i).val)

theorem label_nodup (o : Fin 4 ≃ Fin 4) : (labelList o).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j E
  apply o.injective
  apply Fin.ext
  change (o i).val+2=(o j).val+2 at E
  omega

theorem label_idx (o : Fin 4 ≃ Fin 4) (i : Fin 4) :
    (labelList o).idxOf ((o i).val+2)=i.val := by
  have H : i.val < (labelList o).length := by
    rw [labelList,List.length_ofFn]
    exact i.isLt
  have Q := (label_nodup o).idxOf_getElem i.val H
  have E : (labelList o)[i.val]'H = (o i).val+2 := List.getElem_ofFn H
  rw [E] at Q
  exact Q

theorem label_idx_orig (o : Fin 4 ≃ Fin 4) (j : Fin 4) :
    (labelList o).idxOf (j.val+2)=(o.symm j).val := by
  have H := label_idx o (o.symm j)
  rw [o.apply_symm_apply] at H
  exact H

theorem slot_get (p : Fin 4→Fin 6) (i : Fin 4) :
    ((slotList p)[i.val]?).getD 0=(p i).val := by
  simp only [slotList,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

theorem reflected_order {θ : Fin 14→ℝ} {a : Fin 7→ℝ}
    (C : FourSlots a (θ ∘ ordinaryIndex)) (H : θ 2 < θ 5) :
    C.order.symm 0 < C.order.symm 3 := by
  by_contra! E
  have Q := C.phaseOrder E
  change θ (ordinaryIndex (C.order (C.order.symm 3))) ≤
    θ (ordinaryIndex (C.order (C.order.symm 0))) at Q
  rw [C.order.apply_symm_apply 3,C.order.apply_symm_apply 0] at Q
  exact H.not_ge Q

theorem eligible_of_real_order (o : Fin 4 ≃ Fin 4) (p : Fin 4→Fin 6)
    (O : o.symm 0 < o.symm 3)
    (I : ∀ j,j ≠ o.symm 3 →
      ((p j).val+1 ≠ (p (o.symm 3)).val ∧ (p (o.symm 3)).val+1 ≠ (p j).val)) :
    eligible (slotList p) (labelList o)=true := by
  have E₂ : (labelList o).idxOf 2=(o.symm 0).val := label_idx_orig o 0
  have E₅ : (labelList o).idxOf 5=(o.symm 3).val := label_idx_orig o 3
  have H : decide ((labelList o).Nodup ∧ (o.symm 0).val < (o.symm 3).val)=true :=
    decide_eq_true ⟨label_nodup o,O⟩
  simp only [eligible,E₂,E₅,H,Bool.true_and]
  apply List.all_eq_true.mpr
  intro k hk
  have L : k < 4 := List.mem_range.mp hk
  let j : Fin 4 := ⟨k,L⟩
  by_cases Q : k=(o.symm 3).val
  · rw [if_pos Q]
  · rw [if_neg Q]
    have D : j ≠ o.symm 3 := fun h => Q (congrArg Fin.val h)
    have R := I j D
    change Bool.not (neighbor ((slotList p)[j.val]?.getD 0) ((slotList p)[(o.symm 3).val]?.getD 0))=true
    rw [slot_get p j,slot_get p (o.symm 3)]
    have T : neighbor (p j).val (p (o.symm 3)).val=false :=
      decide_eq_false (not_or.mpr R)
    rw [T]
    rfl

theorem outer_gap_of_isolated (p : Fin 4→Fin 6) (S : StrictMono p) (z : Fin 4)
    (I : ∀ j,j ≠ z → ((p j).val+1 ≠ (p z).val ∧ (p z).val+1 ≠ (p j).val)) :
    (p 0).val+1 < (p 1).val ∨ (p 2).val+1 < (p 3).val := by
  have Q₀ : (p 0).val < (p 1).val := S (by decide : (0:Fin 4) < 1)
  have Q₁ : (p 2).val < (p 3).val := S (by decide : (2:Fin 4) < 3)
  by_contra! H
  have E₀ : (p 0).val+1=(p 1).val := by omega
  have E₁ : (p 2).val+1=(p 3).val := by omega
  have Q : ∀ z : Fin 4,z=0 ∨ z=1 ∨ z=2 ∨ z=3 := by decide +kernel
  rcases Q z with rfl|rfl|rfl|rfl
  · exact (I 1 (by decide)).2 E₀
  · exact (I 0 (by decide)).1 E₀
  · exact (I 3 (by decide)).2 E₁
  · exact (I 2 (by decide)).1 E₁

theorem actual_in_atlas {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t)
    (O : C.order.symm 0 < C.order.symm 3)
    (I : ∀ j,j ≠ C.order.symm 3 →
      ((C.slots j).val+1 ≠ (C.slots (C.order.symm 3)).val ∧
        (C.slots (C.order.symm 3)).val+1 ≠ (C.slots j).val)) :
    (6::labelList C.order,0::slotList C.slots)∈shapeAtlas := by
  let p := C.slots
  have H₀ : (p 0).val < (p 1).val := C.slotOrder (by decide : (0:Fin 4) < 1)
  have H₁ : (p 1).val < (p 2).val := C.slotOrder (by decide : (1:Fin 4) < 2)
  have H₂ : (p 2).val < (p 3).val := C.slotOrder (by decide : (2:Fin 4) < 3)
  have N₀ := C.noTriple 0 1 2 (by decide) (by decide)
  have N₁ := C.noTriple 1 2 3 (by decide) (by decide)
  have H := only_three H₀ H₁ H₂ (p 3).isLt N₀ N₁ (outer_gap_of_isolated p C.slotOrder _ I)
  change slotList p=[0,1,3,5] ∨ slotList p=[0,2,3,5] ∨ slotList p=[0,2,4,5] at H
  have P : labelList C.order=A023393SortedAtlas.labels (C.order 0) (C.order 1) (C.order 2) (C.order 3) := rfl
  have E := eligible_of_real_order C.order p O I
  rw [P] at E ⊢
  exact covered (C.order 0) (C.order 1) (C.order 2) (C.order 3) H E

theorem exact_shape_address {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t)
    (O : C.order.symm 0 < C.order.symm 3)
    (I : ∀ j,j ≠ C.order.symm 3 →
      ((C.slots j).val+1 ≠ (C.slots (C.order.symm 3)).val ∧
        (C.slots (C.order.symm 3)).val+1 ≠ (C.slots j).val)) :
    ∃ s : Fin 18,(shapeAtlas[s.val]?.getD ([],[]))=(6::labelList C.order,0::slotList C.slots) := by
  obtain ⟨i,H,E⟩ := List.getElem_of_mem (actual_in_atlas C O I)
  have H' : i < 18 := by rw [atlas_counts.1] at H; exact H
  refine ⟨⟨i,H'⟩,?_⟩
  change shapeAtlas[i]?.getD ([],[])=(6::labelList C.order,0::slotList C.slots)
  rw [getElem?_pos shapeAtlas i H,E]
  rfl

end
end A023393ActualShapeAddress

namespace A023393CertifiedShortWordCut
open A023393M5 A023393AngleTick6 A023393CertifiedHighAngles
open A023393HighestChartCosts A023393HighestIntegerEvaluator
open A023393HighestCornerBridge A023393HighestPersistentCuts A023393HighPhysicalWeights
open A023393PhysicalFlatArc A023393ShortWordPerimeter
noncomputable section

theorem tailEnd_mem (a : Fin 8) (R : List (Fin 8)) : tailEnd a R∈a::R := by
  induction R generalizing a with
  | nil => exact List.mem_cons_self ..
  | cons b L ih => exact List.mem_cons_of_mem _ (ih b)

theorem positive_real_subword_impossible {T : TickTable} {B : RadialBox} {y θ : Fin 8→ℝ}
    (tOK : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i≤ B.hi i)
    (hy : InBox (loLog B) (hiLog B) y) (S : SignedRays y θ)
    {host : List (Fin 8)} (hostDist : host.Nodup)
    (hostOrd : host.Pairwise (fun i j => θ i≤ θ j)) (a b : Fin 8) (R : List (Fin 8))
    (selected : (a::b::R).Sublist host)
    (positive : 1000000 < ((tailPairs a (b::R)).map (flatTick T B)).sum +
      flatTick T B (pair (tailEnd a (b::R)).val a.val)) : False := by
  let j := tailEnd a (b::R)
  have J : j∈ b::R := tailEnd_mem b R
  have dist := List.Nodup.sublist selected hostDist
  have ord := List.Pairwise.sublist selected hostOrd
  have hne : j≠ a := by
    intro E
    exact (List.nodup_cons.mp dist).1 (E ▸ J)
  have hOrder : θ a≤ θ j := (List.pairwise_cons.mp ord).1 j J
  have H := arcPath_of_subword θ a (b::R) host selected hostDist hostOrd
  have direct (u v : Fin 8) (hn : u ≠ v) (h : θ u ≤ θ v) :
      tick (flatTick T B (pair u.val v.val):Int)≤ θ v-θ u := by
    simpa [shift,tick_turn] using flat_arc tOK P hy S hn false h
  have wrap : tick (flatTick T B (pair j.val a.val):Int)≤ θ a-θ j+Real.pi := by
    simpa [shift,tick_turn] using flat_arc tOK P hy S hne true hOrder
  exact positive_tick_word_impossible (flatTick T B) H direct wrap positive

def maskWord (host : List (Fin 8)) (mask : Nat) : List (Fin 8) :=
  host.filter (fun i => mask.testBit i.val)

def maskPerimeter (T : TickTable) (B : RadialBox) (host : List (Fin 8)) (mask : Nat) : Nat :=
  match maskWord host mask with
  | [] => 0
  | a::R => ((tailPairs a R).map (flatTick T B)).sum +
      flatTick T B (pair (tailEnd a R).val a.val)

private theorem length_at_least_two {α : Type} (Q : List α) (H : 2≤ Q.length) :
    ∃ a b R, Q=a::b::R := by
  cases Q with
  | nil => simp at H
  | cons a L =>
    cases L with
    | nil => simp at H
    | cons b R => exact ⟨a,b,R,rfl⟩

/-- Sound lifting of an integer word mask to its exact signed real
rays. The original order is kept by filtering the host word itself. -/
theorem positive_real_mask_impossible {T : TickTable} {B : RadialBox} {y θ : Fin 8→ℝ}
    (tOK : tableOK T=true) (P : ∀ i < 8,0 < B.lo i ∧ B.lo i≤ B.hi i)
    (hy : InBox (loLog B) (hiLog B) y) (S : SignedRays y θ)
    (host : List (Fin 8)) (hostDist : host.Nodup)
    (hostOrd : host.Pairwise (fun i j => θ i≤ θ j)) (mask : Nat)
    (lengthOK : 2≤ (maskWord host mask).length)
    (positive : 1000000 < maskPerimeter T B host mask) : False := by
  have hsub : (maskWord host mask).Sublist host := List.filter_sublist
  obtain ⟨a,b,R,E⟩ := length_at_least_two (maskWord host mask) lengthOK
  have Hsub : (a::b::R).Sublist host := by simpa only [E] using hsub
  have Z : 1000000 < ((tailPairs a (b::R)).map (flatTick T B)).sum +
      flatTick T B (pair (tailEnd a (b::R)).val a.val) := by
    simpa only [maskPerimeter,E] using positive
  exact positive_real_subword_impossible tOK P hy S hostDist hostOrd a b R Hsub Z

end
end A023393CertifiedShortWordCut

namespace A023393PackedLowAtlas
open A023393M5

def wordBook : Array (List (Fin 8)) := #[[6,0,1,2,3,4,5],[6,0,1,2,3,5,4],[6,0,1,2,4,3,5],[6,0,1,2,4,5,3],[6,0,1,2,5,3,4],[6,0,1,2,5,4,3],[6,0,1,3,2,4,5],[6,0,1,3,2,5,4],[6,0,1,3,4,2,5],[6,0,1,4,2,3,5],[6,0,1,4,2,5,3],[6,0,1,4,3,2,5],[6,0,2,1,3,4,5],[6,0,2,1,3,5,4],[6,0,2,1,4,3,5],[6,0,2,1,4,5,3],[6,0,2,1,5,3,4],[6,0,2,1,5,4,3],[6,0,2,3,4,5,1],[6,0,2,3,5,4,1],[6,0,2,4,3,5,1],[6,0,2,4,5,3,1],[6,0,2,5,3,4,1],[6,0,2,5,4,3,1],[6,0,3,1,2,4,5],[6,0,3,1,2,5,4],[6,0,3,1,4,2,5],[6,0,3,2,4,5,1],[6,0,3,2,5,4,1],[6,0,3,4,2,5,1],[6,0,4,1,2,3,5],[6,0,4,1,2,5,3],[6,0,4,1,3,2,5],[6,0,4,2,3,5,1],[6,0,4,2,5,3,1],[6,0,4,3,2,5,1],[6,1,0,2,3,4,5],[6,1,0,2,3,5,4],[6,1,0,2,4,3,5],[6,1,0,2,4,5,3],[6,1,0,2,5,3,4],[6,1,0,2,5,4,3],[6,1,0,3,2,4,5],[6,1,0,3,2,5,4],[6,1,0,3,4,2,5],[6,1,0,4,2,3,5],[6,1,0,4,2,5,3],[6,1,0,4,3,2,5],[6,1,2,3,4,5,0],[6,1,2,3,5,4,0],[6,1,2,4,3,5,0],[6,1,2,4,5,3,0],[6,1,2,5,3,4,0],[6,1,2,5,4,3,0],[6,1,3,2,4,5,0],[6,1,3,2,5,4,0],[6,1,3,4,2,5,0],[6,1,4,2,3,5,0],[6,1,4,2,5,3,0],[6,1,4,3,2,5,0],[6,2,0,1,3,4,5],[6,2,0,1,3,5,4],[6,2,0,1,4,3,5],[6,2,0,1,4,5,3],[6,2,0,1,5,3,4],[6,2,0,1,5,4,3],[6,2,0,3,1,4,5],[6,2,0,3,1,5,4],[6,2,0,4,1,3,5],[6,2,0,4,1,5,3],[6,2,0,5,1,3,4],[6,2,0,5,1,4,3],[6,2,1,0,3,4,5],[6,2,1,0,3,5,4],[6,2,1,0,4,3,5],[6,2,1,0,4,5,3],[6,2,1,0,5,3,4],[6,2,1,0,5,4,3],[6,2,1,3,0,4,5],[6,2,1,3,0,5,4],[6,2,1,4,0,3,5],[6,2,1,4,0,5,3],[6,2,1,5,0,3,4],[6,2,1,5,0,4,3],[6,2,3,0,1,4,5],[6,2,3,0,1,5,4],[6,2,3,0,4,1,5],[6,2,3,0,5,1,4],[6,2,3,1,0,4,5],[6,2,3,1,0,5,4],[6,2,3,1,4,0,5],[6,2,3,1,5,0,4],[6,2,3,4,0,1,5],[6,2,3,4,1,0,5],[6,2,3,4,1,5,0],[6,2,3,4,5,0,1],[6,2,3,4,5,1,0],[6,2,3,5,0,1,4],[6,2,3,5,1,0,4],[6,2,3,5,1,4,0],[6,2,3,5,4,0,1],[6,2,3,5,4,1,0],[6,2,4,0,1,3,5],[6,2,4,0,1,5,3],[6,2,4,0,3,1,5],[6,2,4,0,5,1,3],[6,2,4,1,0,3,5],[6,2,4,1,0,5,3],[6,2,4,1,3,0,5],[6,2,4,1,5,0,3],[6,2,4,3,0,1,5],[6,2,4,3,1,0,5],[6,2,4,3,1,5,0],[6,2,4,3,5,0,1],[6,2,4,3,5,1,0],[6,2,4,5,0,1,3],[6,2,4,5,1,0,3],[6,2,4,5,1,3,0],[6,2,4,5,3,0,1],[6,2,4,5,3,1,0],[6,2,5,0,1,3,4],[6,2,5,0,1,4,3],[6,2,5,0,3,1,4],[6,2,5,0,4,1,3],[6,2,5,1,0,3,4],[6,2,5,1,0,4,3],[6,2,5,1,3,0,4],[6,2,5,1,4,0,3],[6,2,5,3,0,1,4],[6,2,5,3,1,0,4],[6,2,5,3,1,4,0],[6,2,5,3,4,0,1],[6,2,5,3,4,1,0],[6,2,5,4,0,1,3],[6,2,5,4,1,0,3],[6,2,5,4,1,3,0],[6,2,5,4,3,0,1],[6,2,5,4,3,1,0],[6,3,0,1,2,4,5],[6,3,0,1,2,5,4],[6,3,0,1,4,2,5],[6,3,0,2,1,4,5],[6,3,0,2,1,5,4],[6,3,0,4,1,2,5],[6,3,1,0,2,4,5],[6,3,1,0,2,5,4],[6,3,1,0,4,2,5],[6,3,1,2,0,4,5],[6,3,1,2,0,5,4],[6,3,1,4,0,2,5],[6,3,2,0,1,4,5],[6,3,2,0,1,5,4],[6,3,2,0,4,1,5],[6,3,2,0,5,1,4],[6,3,2,1,0,4,5],[6,3,2,1,0,5,4],[6,3,2,1,4,0,5],[6,3,2,1,5,0,4],[6,3,2,4,0,1,5],[6,3,2,4,1,0,5],[6,3,2,4,1,5,0],[6,3,2,4,5,0,1],[6,3,2,4,5,1,0],[6,3,2,5,0,1,4],[6,3,2,5,1,0,4],[6,3,2,5,1,4,0],[6,3,2,5,4,0,1],[6,3,2,5,4,1,0],[6,3,4,0,1,2,5],[6,3,4,0,2,1,5],[6,3,4,1,0,2,5],[6,3,4,1,2,0,5],[6,3,4,2,0,1,5],[6,3,4,2,1,0,5],[6,3,4,2,1,5,0],[6,3,4,2,5,0,1],[6,3,4,2,5,1,0],[6,4,0,1,2,3,5],[6,4,0,1,2,5,3],[6,4,0,1,3,2,5],[6,4,0,2,1,3,5],[6,4,0,2,1,5,3],[6,4,0,3,1,2,5],[6,4,1,0,2,3,5],[6,4,1,0,2,5,3],[6,4,1,0,3,2,5],[6,4,1,2,0,3,5],[6,4,1,2,0,5,3],[6,4,1,3,0,2,5],[6,4,2,0,1,3,5],[6,4,2,0,1,5,3],[6,4,2,0,3,1,5],[6,4,2,0,5,1,3],[6,4,2,1,0,3,5],[6,4,2,1,0,5,3],[6,4,2,1,3,0,5],[6,4,2,1,5,0,3],[6,4,2,3,0,1,5],[6,4,2,3,1,0,5],[6,4,2,3,1,5,0],[6,4,2,3,5,0,1],[6,4,2,3,5,1,0],[6,4,2,5,0,1,3],[6,4,2,5,1,0,3],[6,4,2,5,1,3,0],[6,4,2,5,3,0,1],[6,4,2,5,3,1,0],[6,4,3,0,1,2,5],[6,4,3,0,2,1,5],[6,4,3,1,0,2,5],[6,4,3,1,2,0,5],[6,4,3,2,0,1,5],[6,4,3,2,1,0,5],[6,4,3,2,1,5,0],[6,4,3,2,5,0,1],[6,4,3,2,5,1,0]]
def lowBoxes : Array (Array (Array Nat)) := #[#[#[1000,1414,2193,2635,2828,3113,3740,5013],#[1000,1414,2193,2635,2828,3113,3740,5013],#[1480,1480,2193,2635,2828,3113,3740,5013]],#[#[1000,1414,2193,2635,2828,3113,3785,5013],#[1000,1414,2193,2635,2828,3113,3785,5013],#[1480,1480,2193,2635,2828,3113,3785,5013]],#[#[1000,1414,2193,2635,2828,3113,3793,5013],#[1000,1414,2193,2635,2828,3113,3793,5013],#[1480,1480,2193,2635,2828,3113,3793,5013]]]
def highBoxes : Array (Array (Array Nat)) := #[#[#[1960,1960,3034,3107,3195,3195,3785,5013],#[1480,1960,3034,3107,3195,3195,3785,5013],#[1960,1960,3034,3107,3195,3195,3785,5013]],#[#[1960,1960,3031,3090,3183,3183,3793,5013],#[1480,1960,3031,3090,3183,3183,3793,5013],#[1960,1960,3031,3090,3183,3183,3793,5013]],#[#[1960,1960,3030,3087,3181,3181,3796,5013],#[1480,1960,3030,3087,3181,3181,3796,5013],#[1960,1960,3030,3087,3181,3181,3796,5013]]]
def masks : Array (Array (Array Nat)) := #[#[#[127,127,127,127,127,127,127,127,127,127,127,127,123,123,123,123,123,123,63,63,63,63,63,63,119,119,119,63,63,63,111,111,111,63,63,63,127,127,127,127,127,127,127,127,127,127,127,127,63,63,63,63,63,63,63,63,63,63,63,63,127,127,127,127,127,127,126,126,126,0,126,0,127,127,127,127,127,127,126,126,126,111,126,95,127,127,126,0,127,127,111,95,127,127,95,63,127,127,127,111,63,127,127,127,126,95,127,127,126,0,127,127,95,63,127,127,127,119,63,127,127,127,126,111,127,127,126,0,127,127,111,63,127,127,127,119,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,111,95,127,127,95,127,127,127,127,111,127,127,127,126,127,126,127,127,95,127,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,127,127,127,127,119,127,127,127,126,127,126,127,127,95,127,127],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],#[#[127,127,127,127,127,127,127,127,127,127,127,127,123,123,123,123,123,123,63,63,63,63,63,63,119,119,119,63,63,63,111,111,111,63,63,63,127,127,127,63,127,63,127,127,127,127,63,127,63,63,63,63,63,63,63,63,63,63,63,63,127,127,127,127,127,127,126,126,126,0,126,0,127,127,127,127,127,127,126,126,126,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,127,126,126,127,127,126,0,127,127,95,63,127,127,127,119,63,127,127,127,126,126,127,127,126,0,127,127,111,63,127,127,127,119,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,126,127,126,127,127,95,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,127,127,127,127,119,127,127,127,126,127,126,127,127,95,127,127],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],#[#[127,127,127,127,127,127,127,127,127,127,127,127,123,123,123,123,123,123,63,63,63,63,63,63,119,119,119,63,63,63,111,111,111,63,63,63,127,127,127,63,127,63,127,127,127,127,63,127,63,63,63,63,63,63,63,63,63,63,63,63,127,127,127,127,127,127,126,126,126,0,126,0,127,127,127,127,127,127,126,126,126,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,127,126,126,127,127,126,0,127,127,95,63,127,127,127,119,63,127,127,127,126,126,127,127,126,0,127,127,111,63,127,127,127,119,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,63,127,127,127,111,63,127,127,126,127,126,127,127,95,63,127,127,127,127,126,126,126,127,127,127,126,126,126,127,127,126,126,127,127,126,126,127,127,95,127,127,127,127,119,127,127,127,126,127,126,127,127,95,127,127],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]
def trig : TickTable := .node ⟨2193,3785,134754⟩ (.node ⟨1480,3195,152062⟩ (.node ⟨1414,3195,137337⟩ (.node ⟨1414,3087,168947⟩ (.node ⟨1414,3031,183500⟩ (.node ⟨1414,3030,183751⟩ (.node ⟨1000,1960,431035⟩ (.empty) (.empty)) (.empty)) (.node ⟨1414,3034,182744⟩ (.empty) (.empty))) (.node ⟨1414,3181,141780⟩ (.node ⟨1414,3107,163492⟩ (.node ⟨1414,3090,168138⟩ (.empty) (.empty)) (.empty)) (.node ⟨1414,3183,141153⟩ (.empty) (.empty)))) (.node ⟨1480,3087,179680⟩ (.node ⟨1480,3031,192697⟩ (.node ⟨1480,3030,192923⟩ (.node ⟨1480,1960,386058⟩ (.empty) (.empty)) (.empty)) (.node ⟨1480,3034,192018⟩ (.empty) (.empty))) (.node ⟨1480,3181,155876⟩ (.node ⟨1480,3107,174843⟩ (.node ⟨1480,3090,178961⟩ (.empty) (.empty)) (.empty)) (.node ⟨1480,3183,155336⟩ (.empty) (.empty))))) (.node ⟨1960,3195,203553⟩ (.node ⟨1960,3087,218046⟩ (.node ⟨1960,3031,225255⟩ (.node ⟨1960,3030,225382⟩ (.node ⟨1960,1960,340844⟩ (.empty) (.empty)) (.empty)) (.node ⟨1960,3034,224874⟩ (.empty) (.empty))) (.node ⟨1960,3181,205480⟩ (.node ⟨1960,3107,215423⟩ (.node ⟨1960,3090,217654⟩ (.empty) (.empty)) (.empty)) (.node ⟨1960,3183,205206⟩ (.empty) (.empty)))) (.node ⟨2193,3090,223120⟩ (.node ⟨1960,3796,92888⟩ (.node ⟨1960,3793,93740⟩ (.node ⟨1960,3785,95977⟩ (.empty) (.empty)) (.empty)) (.node ⟨2193,3087,223429⟩ (.empty) (.empty))) (.node ⟨2193,3183,213337⟩ (.node ⟨2193,3181,213552⟩ (.node ⟨2193,3107,221363⟩ (.empty) (.empty)) (.empty)) (.node ⟨2193,3195,212043⟩ (.empty) (.empty)))))) (.node ⟨3031,3793,175821⟩ (.node ⟨2828,3183,212757⟩ (.node ⟨2635,3195,214677⟩ (.node ⟨2635,3181,215637⟩ (.node ⟨2193,3796,132909⟩ (.node ⟨2193,3793,133414⟩ (.empty) (.empty)) (.empty)) (.node ⟨2635,3183,215501⟩ (.empty) (.empty))) (.node ⟨2635,3796,165771⟩ (.node ⟨2635,3793,166060⟩ (.node ⟨2635,3785,166829⟩ (.empty) (.empty)) (.empty)) (.node ⟨2828,3181,212867⟩ (.empty) (.empty)))) (.node ⟨3030,3087,211966⟩ (.node ⟨2828,3793,172353⟩ (.node ⟨2828,3785,172982⟩ (.node ⟨2828,3195,212094⟩ (.empty) (.empty)) (.empty)) (.node ⟨2828,3796,172116⟩ (.empty) (.empty))) (.node ⟨3031,3090,211816⟩ (.node ⟨3030,3796,175618⟩ (.node ⟨3030,3181,208161⟩ (.empty) (.empty)) (.empty)) (.node ⟨3031,3183,208050⟩ (.empty) (.empty))))) (.node ⟨3113,3785,176950⟩ (.node ⟨3087,3796,176133⟩ (.node ⟨3034,3785,176361⟩ (.node ⟨3034,3195,207462⟩ (.node ⟨3034,3107,211055⟩ (.empty) (.empty)) (.empty)) (.node ⟨3087,3181,206535⟩ (.empty) (.empty))) (.node ⟨3107,3195,205406⟩ (.node ⟨3090,3793,176335⟩ (.node ⟨3090,3183,206369⟩ (.empty) (.empty)) (.empty)) (.node ⟨3107,3785,176917⟩ (.empty) (.empty)))) (.node ⟨3183,3183,203451⟩ (.node ⟨3181,3181,203583⟩ (.node ⟨3113,3796,176305⟩ (.node ⟨3113,3793,176481⟩ (.empty) (.empty)) (.empty)) (.node ⟨3181,3796,176582⟩ (.empty) (.empty))) (.node ⟨3195,3195,202660⟩ (.node ⟨3183,3793,176750⟩ (.empty) (.empty)) (.node ⟨3195,3785,177199⟩ (.empty) (.empty))))))
end A023393PackedLowAtlas

namespace A023393PackedLowAtlas

def forbiddenAddr : Array (Array (Array (Array Nat))) := #[#[#[#[0,36],#[12,12],#[216,216],#[216,216],#[18,18]],#[#[216,216],#[60,72],#[66,66],#[216,216],#[216,216]],#[#[216,216],#[78,78],#[84,88],#[86,86],#[216,216]],#[#[216,216],#[216,216],#[90,90],#[92,93],#[216,216]],#[#[48,48],#[216,216],#[216,216],#[94,94],#[95,96]]],#[#[#[0,36],#[12,12],#[216,216],#[216,216],#[18,18]],#[#[216,216],#[60,72],#[66,66],#[216,216],#[216,216]],#[#[216,216],#[78,78],#[84,88],#[86,86],#[216,216]],#[#[216,216],#[216,216],#[90,90],#[92,93],#[216,216]],#[#[48,48],#[216,216],#[216,216],#[94,94],#[95,96]]],#[#[#[1,37],#[13,13],#[216,216],#[216,216],#[19,19]],#[#[216,216],#[61,73],#[67,67],#[216,216],#[216,216]],#[#[216,216],#[79,79],#[85,89],#[87,87],#[216,216]],#[#[216,216],#[216,216],#[91,91],#[97,98],#[216,216]],#[#[49,49],#[216,216],#[216,216],#[99,99],#[100,101]]],#[#[#[2,38],#[14,14],#[216,216],#[216,216],#[20,20]],#[#[216,216],#[62,74],#[68,68],#[216,216],#[216,216]],#[#[216,216],#[80,80],#[102,106],#[104,104],#[216,216]],#[#[216,216],#[216,216],#[108,108],#[110,111],#[216,216]],#[#[50,50],#[216,216],#[216,216],#[112,112],#[113,114]]],#[#[#[2,38],#[14,14],#[216,216],#[216,216],#[20,20]],#[#[216,216],#[62,74],#[68,68],#[216,216],#[216,216]],#[#[216,216],#[80,80],#[102,106],#[104,104],#[216,216]],#[#[216,216],#[216,216],#[108,108],#[110,111],#[216,216]],#[#[50,50],#[216,216],#[216,216],#[112,112],#[113,114]]],#[#[#[3,39],#[15,15],#[216,216],#[216,216],#[21,21]],#[#[216,216],#[63,75],#[69,69],#[216,216],#[216,216]],#[#[216,216],#[81,81],#[103,107],#[105,105],#[216,216]],#[#[216,216],#[216,216],#[109,109],#[115,116],#[216,216]],#[#[51,51],#[216,216],#[216,216],#[117,117],#[118,119]]],#[#[#[4,40],#[16,16],#[216,216],#[216,216],#[22,22]],#[#[216,216],#[64,76],#[70,70],#[216,216],#[216,216]],#[#[216,216],#[82,82],#[120,124],#[122,122],#[216,216]],#[#[216,216],#[216,216],#[126,126],#[128,129],#[216,216]],#[#[52,52],#[216,216],#[216,216],#[130,130],#[131,132]]],#[#[#[5,41],#[17,17],#[216,216],#[216,216],#[23,23]],#[#[216,216],#[65,77],#[71,71],#[216,216],#[216,216]],#[#[216,216],#[83,83],#[121,125],#[123,123],#[216,216]],#[#[216,216],#[216,216],#[127,127],#[133,134],#[216,216]],#[#[53,53],#[216,216],#[216,216],#[135,135],#[136,137]]],#[#[#[6,42],#[24,24],#[216,216],#[216,216],#[27,27]],#[#[216,216],#[138,144],#[141,141],#[216,216],#[216,216]],#[#[216,216],#[147,147],#[150,154],#[152,152],#[216,216]],#[#[216,216],#[216,216],#[156,156],#[158,159],#[216,216]],#[#[54,54],#[216,216],#[216,216],#[160,160],#[161,162]]],#[#[#[6,42],#[24,24],#[216,216],#[216,216],#[27,27]],#[#[216,216],#[138,144],#[141,141],#[216,216],#[216,216]],#[#[216,216],#[147,147],#[150,154],#[152,152],#[216,216]],#[#[216,216],#[216,216],#[156,156],#[158,159],#[216,216]],#[#[54,54],#[216,216],#[216,216],#[160,160],#[161,162]]],#[#[#[7,43],#[25,25],#[216,216],#[216,216],#[28,28]],#[#[216,216],#[139,145],#[142,142],#[216,216],#[216,216]],#[#[216,216],#[148,148],#[151,155],#[153,153],#[216,216]],#[#[216,216],#[216,216],#[157,157],#[163,164],#[216,216]],#[#[55,55],#[216,216],#[216,216],#[165,165],#[166,167]]],#[#[#[8,44],#[26,26],#[216,216],#[216,216],#[29,29]],#[#[216,216],#[140,146],#[143,143],#[216,216],#[216,216]],#[#[216,216],#[149,149],#[168,170],#[169,169],#[216,216]],#[#[216,216],#[216,216],#[171,171],#[172,173],#[216,216]],#[#[56,56],#[216,216],#[216,216],#[174,174],#[175,176]]],#[#[#[8,44],#[26,26],#[216,216],#[216,216],#[29,29]],#[#[216,216],#[140,146],#[143,143],#[216,216],#[216,216]],#[#[216,216],#[149,149],#[168,170],#[169,169],#[216,216]],#[#[216,216],#[216,216],#[171,171],#[172,173],#[216,216]],#[#[56,56],#[216,216],#[216,216],#[174,174],#[175,176]]],#[#[#[9,45],#[30,30],#[216,216],#[216,216],#[33,33]],#[#[216,216],#[177,183],#[180,180],#[216,216],#[216,216]],#[#[216,216],#[186,186],#[189,193],#[191,191],#[216,216]],#[#[216,216],#[216,216],#[195,195],#[197,198],#[216,216]],#[#[57,57],#[216,216],#[216,216],#[199,199],#[200,201]]],#[#[#[9,45],#[30,30],#[216,216],#[216,216],#[33,33]],#[#[216,216],#[177,183],#[180,180],#[216,216],#[216,216]],#[#[216,216],#[186,186],#[189,193],#[191,191],#[216,216]],#[#[216,216],#[216,216],#[195,195],#[197,198],#[216,216]],#[#[57,57],#[216,216],#[216,216],#[199,199],#[200,201]]],#[#[#[10,46],#[31,31],#[216,216],#[216,216],#[34,34]],#[#[216,216],#[178,184],#[181,181],#[216,216],#[216,216]],#[#[216,216],#[187,187],#[190,194],#[192,192],#[216,216]],#[#[216,216],#[216,216],#[196,196],#[202,203],#[216,216]],#[#[58,58],#[216,216],#[216,216],#[204,204],#[205,206]]],#[#[#[11,47],#[32,32],#[216,216],#[216,216],#[35,35]],#[#[216,216],#[179,185],#[182,182],#[216,216],#[216,216]],#[#[216,216],#[188,188],#[207,209],#[208,208],#[216,216]],#[#[216,216],#[216,216],#[210,210],#[211,212],#[216,216]],#[#[59,59],#[216,216],#[216,216],#[213,213],#[214,215]]],#[#[#[11,47],#[32,32],#[216,216],#[216,216],#[35,35]],#[#[216,216],#[179,185],#[182,182],#[216,216],#[216,216]],#[#[216,216],#[188,188],#[207,209],#[208,208],#[216,216]],#[#[216,216],#[216,216],#[210,210],#[211,212],#[216,216]],#[#[59,59],#[216,216],#[216,216],#[213,213],#[214,215]]]]
end A023393PackedLowAtlas

namespace A023393PackedLowAtlas
open A023393SortedAtlas

def ray (a : Nat) : Fin 8 := ⟨a%8,Nat.mod_lt _ (by decide)⟩

def physicalWord (shape a b : Nat) (flip : Bool) : List (Fin 8) :=
  let labels := (shapeAtlas[shape]?.getD ([],[])).1
  let low : List (Fin 8) := if flip then [1,0] else [0,1]
  labels.zipIdx.flatMap (fun (v,j) => ray v ::
    low.filter (fun l => decide (j=(if l=0 then a else b))))

def addrOf (s a b : Nat) (flip : Bool) : Nat :=
  let P := forbiddenAddr[s]?.getD #[]
  let Q := P[a]?.getD #[]
  let R := Q[b]?.getD #[]
  R[(if flip then 1 else 0)]?.getD 216

def checkChoice (s a b : Nat) (flip : Bool) : Bool :=
  if (a,b)∈lowAtlas then true else
    let i := addrOf s a b flip
    decide (i < wordBook.size ∧ wordBook[i]?.getD []=physicalWord s a b flip)

def checkShape (s : Nat) : Bool :=
  (List.range 5).all (fun a => (List.range 5).all (fun b =>
    checkChoice s a b false && checkChoice s a b true))

theorem address_shape_0 : checkShape 0=true := by decide +kernel
theorem address_shape_1 : checkShape 1=true := by decide +kernel
theorem address_shape_2 : checkShape 2=true := by decide +kernel
theorem address_shape_3 : checkShape 3=true := by decide +kernel
theorem address_shape_4 : checkShape 4=true := by decide +kernel
theorem address_shape_5 : checkShape 5=true := by decide +kernel
theorem address_shape_6 : checkShape 6=true := by decide +kernel
theorem address_shape_7 : checkShape 7=true := by decide +kernel
theorem address_shape_8 : checkShape 8=true := by decide +kernel
theorem address_shape_9 : checkShape 9=true := by decide +kernel
theorem address_shape_10 : checkShape 10=true := by decide +kernel
theorem address_shape_11 : checkShape 11=true := by decide +kernel
theorem address_shape_12 : checkShape 12=true := by decide +kernel
theorem address_shape_13 : checkShape 13=true := by decide +kernel
theorem address_shape_14 : checkShape 14=true := by decide +kernel
theorem address_shape_15 : checkShape 15=true := by decide +kernel
theorem address_shape_16 : checkShape 16=true := by decide +kernel
theorem address_shape_17 : checkShape 17=true := by decide +kernel

theorem checkAllShapes : (List.range 18).all checkShape=true := by
  have E : List.range 18=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] := by decide +kernel
  rw [E]
  simp only [List.all_cons,List.all_nil,address_shape_0,address_shape_1,address_shape_2,address_shape_3,address_shape_4,address_shape_5,address_shape_6,address_shape_7,address_shape_8,address_shape_9,address_shape_10,address_shape_11,address_shape_12,address_shape_13,address_shape_14,address_shape_15,address_shape_16,address_shape_17,Bool.and_self]

theorem address_sound {s a b : Nat} (hs : s < 18) (ha : a < 5) (hb : b < 5)
    (flip : Bool) (h : (a,b)∉lowAtlas) :
    addrOf s a b flip < wordBook.size ∧
      wordBook[addrOf s a b flip]?.getD []=physicalWord s a b flip := by
  have A := (List.all_eq_true.mp checkAllShapes) s (List.mem_range.mpr hs)
  have B := (List.all_eq_true.mp A) a (List.mem_range.mpr ha)
  have C := (List.all_eq_true.mp B) b (List.mem_range.mpr hb)
  have F : checkChoice s a b flip=true := by
    cases flip
    · exact (Bool.and_eq_true_iff.mp C).1
    · exact (Bool.and_eq_true_iff.mp C).2
  exact of_decide_eq_true (by simpa only [checkChoice,if_neg h] using F)

end A023393PackedLowAtlas

namespace A023393PackedLowAtlas
open A023393M5 A023393HighestIntegerEvaluator

def B (band mode : Nat) : RadialBox :=
  ⟨fun i => ((lowBoxes[band]?.getD #[])[mode]?.getD #[])[i]?.getD 0,
   fun i => ((highBoxes[band]?.getD #[])[mode]?.getD #[])[i]?.getD 0⟩

def maskAt (band mode word : Nat) : Nat :=
  ((masks[band]?.getD #[])[mode]?.getD #[])[word]?.getD 0
def selected (w : List (Fin 8)) (mask : Nat) : List (Fin 8) :=
  w.filter (fun i => mask.testBit i.val)

def pairCode (i j : Fin 8) : Nat := 8*min i.val j.val+max i.val j.val

def endOf (a : Fin 8) : List (Fin 8)→Fin 8
  | [] => a
  | b::R => endOf b R
def legs (a : Fin 8) : List (Fin 8)→List Nat
  | [] => []
  | b::R => pairCode a b::legs b R
def cost (b : RadialBox) (w : List (Fin 8)) : Nat :=
  match w with
  | [] => 0
  | a::R =>
    ((legs a R).map (flatTick trig b)).sum+flatTick trig b (pairCode (endOf a R) a)

def accepted (band mode word : Nat) : Bool :=
  let m := maskAt band mode word
  if m=0 then true else
    let Q := selected (wordBook[word]?.getD []) m
    decide (2≤ Q.length ∧ 1000000 < cost (B band mode) Q)

def covered (band word : Nat) : Bool :=
  decide (0< maskAt band 0 word ∨ (0< maskAt band 1 word ∧ 0< maskAt band 2 word))

theorem table_good : tableOK trig=true := by decide +kernel
theorem word_book_good : wordBook.toList.all (fun w => decide (w.Nodup ∧ w.length=7))=true :=
  by decide +kernel
theorem actual_boxes_good : ∀ (b m : Fin 3) (i : Fin 8),
    0< (B b.val m.val).lo i.val ∧ (B b.val m.val).lo i.val≤ (B b.val m.val).hi i.val :=
  by decide +kernel

theorem covering_2 : (List.range 216).all (covered 2)=true := by decide +kernel
theorem sparse_left_2 : (List.range 216).all (accepted 2 1)=true := by decide +kernel
theorem sparse_right_2 : (List.range 216).all (accepted 2 2)=true := by decide +kernel

theorem root2_0 : (List.range' 0 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_12 : (List.range' 12 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_24 : (List.range' 24 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_36 : (List.range' 36 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_48 : (List.range' 48 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_60 : (List.range' 60 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_72 : (List.range' 72 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_84 : (List.range' 84 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_96 : (List.range' 96 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_108 : (List.range' 108 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_120 : (List.range' 120 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_132 : (List.range' 132 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_144 : (List.range' 144 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_156 : (List.range' 156 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_168 : (List.range' 168 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_180 : (List.range' 180 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_192 : (List.range' 192 12).all (accepted 2 0)=true := by decide +kernel
theorem root2_204 : (List.range' 204 12).all (accepted 2 0)=true := by decide +kernel

theorem root_2 : (List.range 216).all (accepted 2 0)=true := by
  have E : List.range 216=List.range' 0 12++List.range' 12 12++List.range' 24 12++List.range' 36 12++List.range' 48 12++List.range' 60 12++List.range' 72 12++List.range' 84 12++List.range' 96 12++List.range' 108 12++List.range' 120 12++List.range' 132 12++List.range' 144 12++List.range' 156 12++List.range' 168 12++List.range' 180 12++List.range' 192 12++List.range' 204 12 := by decide +kernel
  rw [E]
  simp only [List.all_append,root2_0,root2_12,root2_24,root2_36,root2_48,root2_60,root2_72,root2_84,root2_96,root2_108,root2_120,root2_132,root2_144,root2_156,root2_168,root2_180,root2_192,root2_204,Bool.and_self]

theorem highest_mask_checked {mode word : Nat}
    (hm : mode < 3) (hw : word < 216) (pos : 0< maskAt 2 mode word) :
    let Q := selected (wordBook[word]?.getD []) (maskAt 2 mode word)
    2≤ Q.length ∧ 1000000 < cost (B 2 mode) Q := by
  have H : (List.range 216).all (accepted 2 mode)=true := by
    have H0 : mode=0 ∨ mode=1 ∨ mode=2 := by omega
    rcases H0 with rfl|rfl|rfl
    · exact root_2
    · exact sparse_left_2
    · exact sparse_right_2
  have R := (List.all_eq_true.mp H) word (List.mem_range.mpr hw)
  exact of_decide_eq_true (by simpa only [accepted,if_neg (Nat.ne_of_gt pos)] using R)

end A023393PackedLowAtlas

namespace A023393PackedLowAtlas
open A023393M5 A023393HighestChartCosts A023393HighestIntegerEvaluator
open A023393HighestCornerBridge A023393HighestPersistentCuts A023393HighPhysicalWeights
open A023393SortedAtlas A023393ShortWordPerimeter A023393CertifiedShortWordCut
noncomputable section

theorem atlas_end_same (a : Fin 8) (R : List (Fin 8)) : endOf a R=tailEnd a R := by
  induction R generalizing a with
  | nil => rfl
  | cons b R ih => exact ih b

theorem atlas_legs_same (a : Fin 8) (R : List (Fin 8)) : legs a R=tailPairs a R := by
  induction R generalizing a with
  | nil => rfl
  | cons b R ih =>
    simp only [legs,tailPairs,ih b,pairCode,pair]

theorem atlas_cost_same (box : RadialBox) (host : List (Fin 8)) (m : Nat) :
    cost box (selected host m)=maskPerimeter trig box host m := by
  have S : selected host m=maskWord host m := rfl
  rw [S]
  cases E : maskWord host m with
  | nil => simp only [cost,maskPerimeter,E]
  | cons a R =>
    simp only [cost,maskPerimeter,E,atlas_end_same,atlas_legs_same,pairCode,pair]

theorem highest_child_rails :
    ∀ i : Fin 8,
      (B 2 1).lo i.val=(B 2 0).lo i.val ∧
      (B 2 1).hi i.val=(if i=0 then 1480 else (B 2 0).hi i.val) ∧
      (B 2 2).lo i.val=(if i=0 ∨ i=1 then 1480 else (B 2 0).lo i.val) ∧
      (B 2 2).hi i.val=(B 2 0).hi i.val := by decide +kernel

theorem highest_covers_real_split {y θ : Fin 8→ℝ}
    (hy : InBox (loLog (B 2 0)) (hiLog (B 2 0)) y) (S : SignedRays y θ) :
    (∃ m,0 < m ∧ m < 3 ∧ InBox (loLog (B 2 m)) (hiLog (B 2 m)) y) := by
  by_cases p : y 0≤ Real.log (rad 1480)
  · refine ⟨1,by decide,by decide,?_⟩
    intro i
    have R := highest_child_rails i
    constructor
    · simpa only [loLog,R.1] using (hy i).1
    · change y i≤ Real.log (rad ((B 2 1).hi i.val))
      rw [R.2.1]
      by_cases h : i=0
      · subst i
        rw [if_pos rfl]
        exact p
      · rw [if_neg h]
        exact (hy i).2
  · refine ⟨2,by decide,by decide,?_⟩
    intro i
    have R := highest_child_rails i
    constructor
    · change Real.log (rad ((B 2 2).lo i.val))≤ y i
      rw [R.2.2.1]
      by_cases h : i=0 ∨ i=1
      · rw [if_pos h]
        have q := (le_of_not_ge p)
        rcases h with rfl|rfl
        · exact q
        · exact q.trans (Real.exp_le_exp.mp (S.ordered (by decide : (0:Fin 8)≤ 1)))
      · rw [if_neg h]
        exact (hy i).1
    · simpa only [hiLog,R.2.2.2] using (hy i).2

theorem actual_mode_positive {mode i : Nat} (hm : mode < 3) (hi : i < 216)
    (hp : 0< maskAt 2 mode i) {y θ : Fin 8→ℝ}
    (hy : InBox (loLog (B 2 mode)) (hiLog (B 2 mode)) y) (S : SignedRays y θ)
    (hostDist : (wordBook[i]?.getD []).Nodup)
    (hostOrd : (wordBook[i]?.getD []).Pairwise (fun u v => θ u≤ θ v)) : False := by
  have R := highest_mask_checked hm hi hp
  have P (j : Nat) (hj : j < 8) : 0< (B 2 mode).lo j ∧ (B 2 mode).lo j≤ (B 2 mode).hi j :=
    actual_boxes_good (2:Fin 3) ⟨mode,hm⟩ ⟨j,hj⟩
  exact positive_real_mask_impossible table_good P hy S (wordBook[i]?.getD []) hostDist hostOrd
    (maskAt 2 mode i) R.1 (by simpa only [atlas_cost_same] using R.2)

theorem highest_no_certified_word {i : Nat} (hi : i < 216) {y θ : Fin 8→ℝ}
    (hy : InBox (loLog (B 2 0)) (hiLog (B 2 0)) y) (S : SignedRays y θ)
    (hostDist : (wordBook[i]?.getD []).Nodup)
    (hostOrd : (wordBook[i]?.getD []).Pairwise (fun u v => θ u≤ θ v)) : False := by
  have K : 0< maskAt 2 0 i ∨ (0< maskAt 2 1 i ∧ 0< maskAt 2 2 i) :=
    of_decide_eq_true ((List.all_eq_true.mp covering_2) i (List.mem_range.mpr hi))
  rcases K with H | H
  · exact actual_mode_positive (by decide) hi H hy S hostDist hostOrd
  · obtain ⟨m,hm,hm',hy'⟩ := highest_covers_real_split hy S
    have J : m=1 ∨ m=2 := by omega
    rcases J with rfl|rfl
    · exact actual_mode_positive (by decide) hi H.1 hy' S hostDist hostOrd
    · exact actual_mode_positive (by decide) hi H.2 hy' S hostDist hostOrd

theorem highest_forbidden_gap {s a b : Nat} (hs : s < 18) (ha : a < 5) (hb : b < 5) (flip : Bool)
    (bad : (a,b)∉lowAtlas) {y θ : Fin 8→ℝ}
    (hy : InBox (loLog (B 2 0)) (hiLog (B 2 0)) y) (S : SignedRays y θ)
    (dist : (physicalWord s a b flip).Nodup)
    (ord : (physicalWord s a b flip).Pairwise (fun u v => θ u≤ θ v)) : False := by
  have H := address_sound hs ha hb flip bad
  have hsize : wordBook.size=216 := by decide +kernel
  have idx : addrOf s a b flip < 216 := by simpa only [hsize] using H.1
  exact highest_no_certified_word idx hy S
    (by simpa only [H.2] using dist) (by simpa only [H.2] using ord)

end
end A023393PackedLowAtlas

namespace A023393PhysicalLowPlacement
noncomputable section

structure Gap (t : Fin 5→ℝ) (u : ℝ) (g : Fin 5) : Prop where
  before : ∀ i,i≤ g → t i≤ u
  after : ∀ i,g< i → u< t i

/-- A point goes after the last high phase not exceeding it. Equality
at a high phase is permitted, and cannot create a missing case. -/
theorem exists_gap (t : Fin 5→ℝ) (hm : Monotone t) (u : ℝ) (h0 : t 0≤ u) :
    ∃ g,Gap t u g := by
  classical
  let D := (Finset.univ : Finset (Fin 5)).filter (fun i => t i≤ u)
  have n : D.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩⟩
  let g := D.max' n
  have gD : g∈D := Finset.max'_mem D n
  have gu : t g≤ u := (Finset.mem_filter.mp gD).2
  refine ⟨g,⟨fun i hi => (hm hi).trans gu,?_⟩⟩
  intro i hi
  by_contra! H
  have iD : i∈D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩
  exact (not_le_of_gt hi) (Finset.le_max' D i iD)

def lowOrder (flip : Bool) : List (Fin 8) := if flip then [1,0] else [0,1]

def block (b : Fin 5→Fin 8) (g0 g1 : Fin 5) (flip : Bool) (i : Fin 5) : List (Fin 8) :=
  b i::(lowOrder flip).filter (fun j => decide (i=(if j=0 then g0 else g1)))

theorem lowOrder_chronological (θ : Fin 8→ℝ) (flip : Bool)
    (h : if flip then θ 1≤ θ 0 else θ 0≤ θ 1) :
    (lowOrder flip).Pairwise (fun i j => θ i≤ θ j) := by
  cases flip
  · simpa [lowOrder] using h
  · simpa [lowOrder] using h

theorem block_member {b : Fin 5→Fin 8} {g0 g1 : Fin 5} {flip : Bool} {i : Fin 5}
    {x : Fin 8} (X : x∈block b g0 g1 flip i) :
    x=b i ∨ (x=0 ∧ i=g0) ∨ (x=1 ∧ i=g1) := by
  rcases List.mem_cons.mp X with E | E
  · exact Or.inl E
  · have HH := List.mem_filter.mp E
    have H0 : x=0 ∨ x=1 := by
      cases flip
      · simpa [lowOrder] using HH.1
      · have S : x=1 ∨ x=0 := by simpa [lowOrder] using HH.1
        exact S.symm
    rcases H0 with rfl|rfl
    · exact Or.inr (Or.inl ⟨rfl,by simpa using of_decide_eq_true HH.2⟩)
    · exact Or.inr (Or.inr ⟨rfl,by simpa using of_decide_eq_true HH.2⟩)

theorem chronological_blocks {θ : Fin 8→ℝ} {b : Fin 5→Fin 8} {g0 g1 : Fin 5}
    (flip : Bool) (hm : Monotone (θ ∘ b)) (G0 : Gap (θ ∘ b) (θ 0) g0)
    (G1 : Gap (θ ∘ b) (θ 1) g1)
    (hl : if flip then θ 1≤ θ 0 else θ 0≤ θ 1) :
    ((List.finRange 5).flatMap (block b g0 g1 flip)).Pairwise (fun i j => θ i≤ θ j) := by
  have lower (i : Fin 5) (x : Fin 8) (hx : x∈block b g0 g1 flip i) : θ (b i)≤ θ x := by
    rcases block_member hx with rfl | ⟨rfl,hi⟩ | ⟨rfl,hi⟩
    · exact le_rfl
    · exact G0.before i hi.le
    · exact G1.before i hi.le
  have beyond (i j : Fin 5) (hij : i < j) (x : Fin 8) (hx : x∈block b g0 g1 flip i) :
      θ x≤ θ (b j) := by
    rcases block_member hx with rfl | ⟨rfl,hi⟩ | ⟨rfl,hi⟩
    · exact hm hij.le
    · exact (G0.after j (by simpa only [←hi] using hij)).le
    · exact (G1.after j (by simpa only [←hi] using hij)).le
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_cons.mpr
    refine ⟨fun x hx => lower i x (List.mem_cons_of_mem _ hx),?_⟩
    exact List.Pairwise.sublist List.filter_sublist (lowOrder_chronological θ flip hl)
  · exact (List.pairwise_lt_finRange 5).imp (fun h x hx y hy =>
      (beyond _ _ h x hx).trans (lower _ y hy))

end
end A023393PhysicalLowPlacement

namespace A023393PackedLowAtlas
open A023393SortedAtlas A023393PhysicalLowPlacement
noncomputable section

def chartLabels (s : Nat) : List Nat := (shapeAtlas[s]?.getD ([],[])).1

def chartRay (s : Nat) (i : Fin 5) : Fin 8 :=
  ray ((chartLabels s)[i.val]?.getD 0)

private theorem five_labels : ∀ s : Fin 18,(chartLabels s.val).length=5 := by decide +kernel

private theorem zip_idx_five (A : List Nat) (L : A.length=5) :
    A.zipIdx=(List.finRange 5).map (fun i : Fin 5 => (A[i.val]?.getD 0,i.val)) := by
  apply List.ext_getElem
  · simp [L]
  · intro i hi hj
    have P : i < A.length := by simpa only [List.length_zipIdx] using hi
    simp [List.getElem_zipIdx]; simp only [getElem?_pos A i P,Option.getD_some]

theorem physicalWord_eq_blocks (s : Fin 18) (a b : Fin 5) (f : Bool) :
    physicalWord s.val a.val b.val f=
      (List.finRange 5).flatMap (block (chartRay s.val) a b f) := by
  have E : (chartLabels s.val).zipIdx=(List.finRange 5).map
        (fun i : Fin 5 => ((chartLabels s.val)[i.val]?.getD 0,i.val)) :=
    zip_idx_five (chartLabels s.val) (five_labels s)
  have D (i : Fin 5) (j : Fin 8) :
      decide (i.val=(if j=0 then a.val else b.val)) =
      decide (i=(if j=0 then a else b)) := by
    by_cases J : j=0
    · simp [J,Fin.ext_iff]
    · simp [J,Fin.ext_iff]
  unfold physicalWord
  change (chartLabels s.val).zipIdx.flatMap (fun (v,j) => ray v ::
    (lowOrder f).filter (fun l => decide (j=(if l=0 then a.val else b.val)))) = _
  rw [E,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  change ray ((chartLabels s.val)[i.val]?.getD 0) ::
      (lowOrder f).filter (fun l => decide (i.val = (if l = 0 then a.val else b.val))) =
    ray ((chartLabels s.val)[i.val]?.getD 0) ::
      (lowOrder f).filter (fun l => decide (i = (if l = 0 then a else b)))
  simp only [D]

theorem indexed_physical_word_nodup (s : Fin 18) (a b : Fin 5) (f : Bool)
    (bad : (a.val,b.val)∉lowAtlas) : (physicalWord s.val a.val b.val f).Nodup := by
  obtain ⟨I,E⟩ := address_sound s.isLt a.isLt b.isLt f bad
  have R : wordBook[addrOf s.val a.val b.val f]?.getD []∈wordBook.toList := by
    simpa only [Array.getElem?_eq_getElem I,Option.getD_some] using Array.getElem_mem_toList I
  have H := (List.all_eq_true.mp word_book_good) _ R
  have H0 : (wordBook[addrOf s.val a.val b.val f]?.getD []).Nodup ∧
      (wordBook[addrOf s.val a.val b.val f]?.getD []).length=7 := of_decide_eq_true H
  simpa only [E] using H0.1

/-- Given the actual once-sorted high rays, the two low rays have some
valid gap placement. The finite proof is used only after constructing
their true chronological order. -/
theorem allowed_real_low_gaps (s : Fin 18) (θ : Fin 8→ℝ)
    (sorted : Monotone (θ ∘ chartRay s.val))
    (anchor0 : θ (chartRay s.val 0)≤ θ 0)
    (anchor1 : θ (chartRay s.val 0)≤ θ 1)
    (excludes : ∀ a b : Fin 5,∀ f : Bool,
      (a.val,b.val)∉lowAtlas →
      (physicalWord s.val a.val b.val f).Nodup →
      (physicalWord s.val a.val b.val f).Pairwise (fun i j => θ i≤ θ j) → False) :
    ∃ a b : Fin 5,(a.val,b.val)∈lowAtlas ∧
      Gap (θ ∘ chartRay s.val) (θ 0) a ∧ Gap (θ ∘ chartRay s.val) (θ 1) b := by
  obtain ⟨a,A⟩ := exists_gap (θ ∘ chartRay s.val) sorted (θ 0) anchor0
  obtain ⟨b,B⟩ := exists_gap (θ ∘ chartRay s.val) sorted (θ 1) anchor1
  refine ⟨a,b,?_,A,B⟩
  by_contra K
  let f : Bool := decide (θ 1< θ 0)
  have flipOrder : if f then θ 1≤ θ 0 else θ 0≤ θ 1 := by
    by_cases h : θ 1< θ 0
    · simpa [f,h] using h.le
    · simpa [f,h] using (le_of_not_gt h)
  have H := chronological_blocks f sorted A B flipOrder
  rw [←physicalWord_eq_blocks s a b f] at H
  exact excludes a b f K (indexed_physical_word_nodup s a b f K) H

end
end A023393PackedLowAtlas

namespace A023393HighestBoxTree

structure Box where
  lo : Nat → Nat
  hi : Nat → Nat

def pack (a b : Array Nat) : Box :=
  ⟨fun i => a[i]?.getD 0,fun i => b[i]?.getD 0⟩

def contains (B : Box) (r : Nat→ℝ) : Prop :=
  ∀ i < 8, (B.lo i:ℝ) ≤ r i ∧ r i ≤ (B.hi i:ℝ)

def sorted (r : Nat→ℝ) : Prop :=
  ∀ i j, j < 8 → i ≤ j → r i ≤ r j

def upper (B : Box) (i : Nat) : Nat :=
  (((List.range 8).filter (fun j => decide (i ≤ j))).map B.hi).foldl min (B.hi i)

def lowerStep (B : Box) (i : Nat) : Nat :=
  if i = 0 then max (B.lo i) (Nat.sqrt (4000000-upper B 1^2))
  else if i = 1 then max (B.lo i) (Nat.sqrt (4000000-upper B 0^2))
  else B.lo i

def lower (B : Box) (i : Nat) : Nat :=
  (((List.range 8).filter (fun j => decide (j ≤ i))).map (lowerStep B)).foldl max (lowerStep B i)

def norm (B : Box) : Box := ⟨lower B,upper B⟩

private theorem lower_min_list (t : ℝ) (l : List Nat) (a : Nat)
    (A : t ≤ (a:ℝ)) (H : ∀ i∈l,t ≤ (i:ℝ)) : t ≤ (l.foldl min a:Nat) := by
  induction l generalizing a with
  | nil => exact A
  | cons j l ih =>
    simp only [List.foldl_cons]
    apply ih
    · rw [Nat.cast_min]
      exact le_min A (H j (List.mem_cons_self ..))
    · exact fun i hi => H i (List.mem_cons_of_mem _ hi)

private theorem upper_max_list (t : ℝ) (l : List Nat) (a : Nat)
    (A : (a:ℝ) ≤ t) (H : ∀ i∈l,(i:ℝ) ≤ t) : (l.foldl max a:Nat) ≤ t := by
  induction l generalizing a with
  | nil => exact A
  | cons j l ih =>
    simp only [List.foldl_cons]
    apply ih
    · rw [Nat.cast_max]
      exact max_le A (H j (List.mem_cons_self ..))
    · exact fun i hi => H i (List.mem_cons_of_mem _ hi)

theorem upper_sound {B : Box} {r : Nat→ℝ} (S : sorted r) (H : contains B r)
    {i : Nat} (hi : i < 8) : r i ≤ (upper B i:ℝ) := by
  unfold upper
  apply lower_min_list _ _ _ (H i hi).2
  intro n hn
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hn
  obtain ⟨J,K⟩ := List.mem_filter.mp hj
  have R := List.mem_range.mp J
  exact (S i j R (of_decide_eq_true K)).trans (H j R).2

theorem sqrt_sound (x y : ℝ) (u : Nat) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (Y : y ≤ (u:ℝ)) (pair : 4000000 ≤ x^2+y^2) :
    ((Nat.sqrt (4000000-u^2):Nat):ℝ) ≤ x := by
  by_cases U : u^2 ≤ 4000000
  · have castQ : ((4000000-u^2:Nat):ℝ) = (4000000:ℝ)-(u:ℝ)^2 := by
      simp only [Nat.cast_sub U,Nat.cast_ofNat,Nat.cast_pow]
    let s : ℝ := ((Nat.sqrt (4000000-u^2):Nat):ℝ)
    have hs : s^2 ≤ ((4000000-u^2:Nat):ℝ) := by
      change ((Nat.sqrt (4000000-u^2):Nat):ℝ)^2 ≤ ((4000000-u^2:Nat):ℝ)
      exact_mod_cast Nat.sqrt_le' (4000000-u^2)
    have h := mul_nonneg (sub_nonneg.mpr Y) (add_nonneg (Nat.cast_nonneg u) hy)
    have hx2 : (4000000:ℝ)-(u:ℝ)^2 ≤ x^2 := by nlinarith only [h,pair]
    have hs2 : s^2 ≤ x^2 := by rw [castQ] at hs; exact hs.trans hx2
    change s ≤ x
    by_contra! q
    have P := mul_pos (sub_pos.mpr q) (add_pos_of_pos_of_nonneg (hx.trans_lt q) hx)
    nlinarith only [hs2,P]
  · have Q : 4000000-u^2=0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt (lt_of_not_ge U))
    simpa only [Q,Nat.sqrt_zero,Nat.cast_zero] using hx

theorem lowerStep_sound {B : Box} {r : Nat→ℝ} (S : sorted r) (H : contains B r)
    (P : 4000000 ≤ (r 0)^2+(r 1)^2) {i : Nat} (hi : i < 8) :
    (lowerStep B i:ℝ) ≤ r i := by
  have h0 : 0 ≤ r 0 := (Nat.cast_nonneg _).trans (H 0 (by decide)).1
  have h1 : 0 ≤ r 1 := (Nat.cast_nonneg _).trans (H 1 (by decide)).1
  by_cases I : i = 0
  · subst i
    rw [lowerStep,if_pos rfl,Nat.cast_max]
    exact max_le (H 0 (by decide)).1 (sqrt_sound _ _ _ h0 h1 (upper_sound S H (by decide)) P)
  · by_cases J : i = 1
    · subst i
      rw [lowerStep,if_neg (by decide : (1:Nat) ≠ 0),if_pos rfl,Nat.cast_max]
      have Q : 4000000 ≤ (r 1)^2+(r 0)^2 := by rw [add_comm]; exact P
      exact max_le (H 1 (by decide)).1 (sqrt_sound _ _ _ h1 h0 (upper_sound S H (by decide)) Q)
    · rw [lowerStep,if_neg I,if_neg J]
      exact (H i hi).1

theorem norm_sound {B : Box} {r : Nat→ℝ} (S : sorted r) (H : contains B r)
    (P : 4000000 ≤ (r 0)^2+(r 1)^2) : contains (norm B) r := by
  intro i hi
  refine ⟨?_,upper_sound S H hi⟩
  change (lower B i:ℝ) ≤ r i
  unfold lower
  apply upper_max_list _ _ _ (lowerStep_sound S H P hi)
  intro n hn
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hn
  obtain ⟨J,K⟩ := List.mem_filter.mp hj
  have R := List.mem_range.mp J
  exact (lowerStep_sound S H P R).trans (S j i hi (of_decide_eq_true K))

def leftBox (B : Box) (d p : Nat) : Box :=
  ⟨B.lo,fun i => if i = d then min (B.hi i) p else B.hi i⟩

def rightBox (B : Box) (d p : Nat) : Box :=
  ⟨fun i => if i = d then max (B.lo i) p else B.lo i,B.hi⟩

theorem left_sound {B : Box} {r : Nat→ℝ} {d p : Nat}
    (H : contains B r) (Q : r d ≤ (p:ℝ)) : contains (leftBox B d p) r := by
  intro i hi
  have h := H i hi
  by_cases E : i = d
  · subst i
    refine ⟨h.1,?_⟩
    change r d ≤ ((if d=d then min (B.hi d) p else B.hi d : Nat):ℝ)
    rw [if_pos rfl,Nat.cast_min]
    exact le_min h.2 Q
  · simpa only [leftBox,if_neg E] using h

theorem right_sound {B : Box} {r : Nat→ℝ} {d p : Nat}
    (H : contains B r) (Q : (p:ℝ) ≤ r d) : contains (rightBox B d p) r := by
  intro i hi
  have h := H i hi
  by_cases E : i = d
  · subst i
    refine ⟨?_,h.2⟩
    change ((if d=d then max (B.lo d) p else B.lo d : Nat):ℝ) ≤ r d
    rw [if_pos rfl,Nat.cast_max]
    exact max_le h.1 Q
  · simpa only [rightBox,if_neg E] using h

inductive Tree where
  | leaf : Nat → Nat → Tree
  | split : Nat → Nat → Nat → Tree → Tree → Tree

def root : Tree → Nat
  | .leaf i _ => i
  | .split i _ _ _ _ => i

def boxEq (a b : Box) : Bool :=
  (List.range 8).all (fun i => decide (a.lo i=b.lo i ∧ a.hi i=b.hi i))

def atNode (nodes : Array (Array Nat × Array Nat)) (i : Nat) : Box :=
  let z := nodes[i]?.getD (#[],#[])
  pack z.1 z.2

def check (nodes boxes : Array (Array Nat × Array Nat)) : Tree → Bool
  | .leaf n i =>
    match boxes[i]? with
    | none => false
    | some (a,b) => boxEq (atNode nodes n) (pack a b)
  | .split n d p l r =>
    let B := atNode nodes n
    (boxEq (norm (leftBox B d p)) (atNode nodes (root l))) &&
    ((boxEq (norm (rightBox B d p)) (atNode nodes (root r))) &&
      ((check nodes boxes l) && (check nodes boxes r)))

theorem boxEq_transport {B C : Box} {r : Nat→ℝ}
    (H : contains B r) (E : boxEq B C=true) : contains C r := by
  intro i hi
  have D : (List.range 8).all (fun j => decide (B.lo j=C.lo j ∧ B.hi j=C.hi j)) = true := E
  have V := List.all_eq_true.mp D i (List.mem_range.mpr hi)
  have X : B.lo i=C.lo i ∧ B.hi i=C.hi i := of_decide_eq_true V
  rw [←X.1,←X.2]
  exact H i hi

theorem check_covers (nodes boxes : Array (Array Nat × Array Nat)) (t : Tree)
    {r : Nat→ℝ} (S : sorted r) (P : 4000000 ≤ (r 0)^2+(r 1)^2)
    (H : contains (atNode nodes (root t)) r) (ok : check nodes boxes t=true) :
    ∃ (i : Nat) (A : Array Nat × Array Nat),boxes[i]?=some A ∧ contains (pack A.1 A.2) r := by
  induction t with
  | leaf n i =>
    cases E : boxes[i]? with
    | none => simp only [check,E,Bool.false_eq_true] at ok
    | some A =>
      have Q : boxEq (atNode nodes n) (pack A.1 A.2)=true := by simpa only [check,E] using ok
      exact ⟨i,A,E,boxEq_transport H Q⟩
  | split n d p l u ihL ihR =>
    let B := atNode nodes n
    have Q : boxEq (norm (leftBox B d p)) (atNode nodes (root l))=true ∧
        boxEq (norm (rightBox B d p)) (atNode nodes (root u))=true ∧
        check nodes boxes l=true ∧ check nodes boxes u=true := by
      simpa only [check,Bool.and_eq_true] using ok
    rcases le_total (r d) (p:ℝ) with A | A
    · exact ihL (boxEq_transport (norm_sound S (left_sound H A) P) Q.1) Q.2.2.1
    · exact ihR (boxEq_transport (norm_sound S (right_sound H A) P) Q.2.1) Q.2.2.2

def nodeBook : Array (Array Nat × Array Nat) := #[
(#[1000,1414,2193,2635,2828,3113,3793,5013],#[1960,1960,3030,3087,3181,3181,3796,5013]),
(#[1000,1414,2193,2635,2828,3113,3793,5013],#[1960,1960,3013,3087,3181,3181,3796,5013]),
(#[1000,1414,2193,2635,2828,3113,3793,5013],#[1960,1960,3013,3013,3181,3181,3796,5013]),
(#[1000,1414,2193,2635,2828,3113,3793,5013],#[1480,1960,3013,3013,3181,3181,3796,5013]),
(#[1000,1414,2193,2635,2828,3113,3793,5013],#[1480,1960,2603,3013,3181,3181,3796,5013]),
(#[1000,1414,2603,2635,2828,3113,3793,5013],#[1480,1960,3013,3013,3181,3181,3796,5013]),
(#[1074,1414,2603,2635,2828,3113,3793,5013],#[1480,1687,3013,3013,3181,3181,3796,5013]),
(#[1074,1414,2603,2635,2828,3113,3793,5013],#[1480,1687,2808,3013,3181,3181,3796,5013]),
(#[1074,1414,2808,2808,2828,3113,3793,5013],#[1480,1687,3013,3013,3181,3181,3796,5013]),
(#[1074,1539,2808,2808,2828,3113,3793,5013],#[1277,1687,3013,3013,3181,3181,3796,5013]),
(#[1074,1539,2808,2808,2828,3113,3793,5013],#[1277,1687,3004,3004,3004,3181,3796,5013]),
(#[1074,1539,2808,2808,3004,3113,3793,5013],#[1277,1687,3013,3013,3181,3181,3796,5013]),
(#[1074,1539,2808,2808,3004,3113,3793,5013],#[1277,1687,2910,3013,3181,3181,3796,5013]),
(#[1074,1539,2910,2910,3004,3113,3793,5013],#[1277,1687,3013,3013,3181,3181,3796,5013]),
(#[1074,1618,2910,2910,3004,3113,3793,5013],#[1175,1687,3013,3013,3181,3181,3796,5013]),
(#[1074,1618,2910,2910,3004,3113,3793,5013],#[1175,1687,3013,3013,3092,3181,3796,5013]),
(#[1074,1618,2910,2910,3092,3113,3793,5013],#[1175,1687,3013,3013,3181,3181,3796,5013]),
(#[1074,1618,2910,2910,3092,3113,3793,5013],#[1175,1687,2961,3013,3181,3181,3796,5013]),
(#[1074,1618,2961,2961,3092,3113,3793,5013],#[1175,1687,3013,3013,3181,3181,3796,5013]),
(#[1074,1654,2961,2961,3092,3113,3793,5013],#[1124,1687,3013,3013,3181,3181,3796,5013]),
(#[1074,1654,2961,2961,3092,3113,3793,5013],#[1124,1687,3013,3013,3136,3181,3796,5013]),
(#[1074,1654,2961,2961,3136,3136,3793,5013],#[1124,1687,3013,3013,3181,3181,3796,5013]),
(#[1124,1618,2961,2961,3092,3113,3793,5013],#[1175,1687,3013,3013,3181,3181,3796,5013]),
(#[1175,1539,2910,2910,3004,3113,3793,5013],#[1277,1687,3013,3013,3181,3181,3796,5013]),
(#[1277,1414,2808,2808,2828,3113,3793,5013],#[1480,1687,3013,3013,3181,3181,3796,5013]),
(#[1000,1687,2603,2635,2828,3113,3793,5013],#[1480,1960,3013,3013,3181,3181,3796,5013]),
(#[1480,1480,2193,2635,2828,3113,3793,5013],#[1960,1960,3013,3013,3181,3181,3796,5013]),
(#[1000,1414,2193,3013,3013,3113,3793,5013],#[1960,1960,3013,3087,3181,3181,3796,5013]),
(#[1000,1414,2193,3013,3013,3113,3793,5013],#[1480,1960,3013,3087,3181,3181,3796,5013]),
(#[1000,1414,2193,3013,3013,3113,3793,5013],#[1480,1960,2603,3087,3181,3181,3796,5013]),
(#[1000,1414,2603,3013,3013,3113,3793,5013],#[1480,1960,3013,3087,3181,3181,3796,5013]),
(#[1074,1414,2603,3013,3013,3113,3793,5013],#[1480,1687,3013,3087,3181,3181,3796,5013]),
(#[1074,1414,2603,3013,3013,3113,3793,5013],#[1480,1687,2808,3087,3181,3181,3796,5013]),
(#[1074,1414,2808,3013,3013,3113,3793,5013],#[1480,1687,3013,3087,3181,3181,3796,5013]),
(#[1074,1539,2808,3013,3013,3113,3793,5013],#[1277,1687,3013,3087,3181,3181,3796,5013]),
(#[1074,1539,2808,3013,3013,3113,3793,5013],#[1277,1687,2910,3087,3181,3181,3796,5013]),
(#[1074,1539,2910,3013,3013,3113,3793,5013],#[1277,1687,3013,3087,3181,3181,3796,5013]),
(#[1074,1618,2910,3013,3013,3113,3793,5013],#[1175,1687,3013,3087,3181,3181,3796,5013]),
(#[1074,1618,2910,3013,3013,3113,3793,5013],#[1175,1687,3013,3087,3097,3181,3796,5013]),
(#[1074,1618,2910,3013,3097,3113,3793,5013],#[1175,1687,3013,3087,3181,3181,3796,5013]),
(#[1074,1618,2910,3013,3097,3113,3793,5013],#[1175,1687,2961,3087,3181,3181,3796,5013]),
(#[1074,1618,2961,3013,3097,3113,3793,5013],#[1175,1687,3013,3087,3181,3181,3796,5013]),
(#[1074,1654,2961,3013,3097,3113,3793,5013],#[1124,1687,3013,3087,3181,3181,3796,5013]),
(#[1074,1654,2961,3013,3097,3113,3793,5013],#[1124,1687,3013,3087,3139,3181,3796,5013]),
(#[1074,1654,2961,3013,3139,3139,3793,5013],#[1124,1687,3013,3087,3181,3181,3796,5013]),
(#[1124,1618,2961,3013,3097,3113,3793,5013],#[1175,1687,3013,3087,3181,3181,3796,5013]),
(#[1124,1618,2961,3013,3097,3113,3793,5013],#[1175,1687,3013,3087,3139,3181,3796,5013]),
(#[1124,1618,2961,3013,3097,3113,3793,5013],#[1175,1687,3013,3050,3139,3181,3796,5013]),
(#[1127,1618,2961,3013,3097,3113,3793,5013],#[1175,1652,3013,3050,3139,3181,3796,5013]),
(#[1124,1652,2961,3013,3097,3113,3793,5013],#[1175,1687,3013,3050,3139,3181,3796,5013]),
(#[1124,1618,2961,3050,3097,3113,3793,5013],#[1175,1687,3013,3087,3139,3181,3796,5013]),
(#[1124,1618,2961,3013,3139,3139,3793,5013],#[1175,1687,3013,3087,3181,3181,3796,5013]),
(#[1124,1618,2961,3013,3139,3139,3793,5013],#[1175,1687,3013,3050,3181,3181,3796,5013]),
(#[1127,1618,2961,3013,3139,3139,3793,5013],#[1175,1652,3013,3050,3181,3181,3796,5013]),
(#[1124,1652,2961,3013,3139,3139,3793,5013],#[1175,1687,3013,3050,3181,3181,3796,5013]),
(#[1124,1652,2961,3013,3139,3139,3793,5013],#[1175,1687,2987,3050,3181,3181,3796,5013]),
(#[1124,1652,2987,3013,3139,3139,3793,5013],#[1175,1687,3013,3050,3181,3181,3796,5013]),
(#[1124,1652,2987,3013,3139,3139,3793,5013],#[1149,1687,3013,3050,3181,3181,3796,5013]),
(#[1124,1652,2987,3013,3139,3139,3793,5013],#[1149,1687,3013,3050,3160,3181,3796,5013]),
(#[1124,1652,2987,3013,3139,3139,3793,5013],#[1149,1687,3013,3050,3160,3160,3796,5013]),
(#[1124,1652,2987,3013,3139,3160,3793,5013],#[1149,1687,3013,3050,3160,3181,3796,5013]),
(#[1124,1652,2987,3013,3139,3160,3793,5013],#[1149,1687,3013,3031,3160,3181,3796,5013]),
(#[1124,1652,2987,3031,3139,3160,3793,5013],#[1149,1687,3013,3050,3160,3181,3796,5013]),
(#[1124,1652,2987,3013,3160,3160,3793,5013],#[1149,1687,3013,3050,3181,3181,3796,5013]),
(#[1124,1652,2987,3013,3160,3160,3793,5013],#[1149,1687,3013,3031,3181,3181,3796,5013]),
(#[1124,1652,2987,3013,3160,3160,3793,5013],#[1149,1669,3013,3031,3181,3181,3796,5013]),
(#[1124,1669,2987,3013,3160,3160,3793,5013],#[1149,1687,3013,3031,3181,3181,3796,5013]),
(#[1124,1652,2987,3031,3160,3160,3793,5013],#[1149,1687,3013,3050,3181,3181,3796,5013]),
(#[1149,1652,2987,3013,3139,3139,3793,5013],#[1175,1687,3013,3050,3181,3181,3796,5013]),
(#[1124,1618,2961,3050,3139,3139,3793,5013],#[1175,1687,3013,3087,3181,3181,3796,5013]),
(#[1175,1539,2910,3013,3013,3113,3793,5013],#[1277,1687,3013,3087,3181,3181,3796,5013]),
(#[1175,1539,2910,3013,3013,3113,3793,5013],#[1277,1687,3013,3087,3097,3181,3796,5013]),
(#[1175,1539,2910,3013,3097,3113,3793,5013],#[1277,1687,3013,3087,3181,3181,3796,5013]),
(#[1277,1414,2808,3013,3013,3113,3793,5013],#[1480,1687,3013,3087,3181,3181,3796,5013]),
(#[1000,1687,2603,3013,3013,3113,3793,5013],#[1480,1960,3013,3087,3181,3181,3796,5013]),
(#[1000,1687,2603,3013,3013,3113,3793,5013],#[1240,1960,3013,3087,3181,3181,3796,5013]),
(#[1000,1687,2603,3013,3013,3113,3793,5013],#[1240,1960,2808,3087,3181,3181,3796,5013]),
(#[1000,1687,2808,3013,3013,3113,3793,5013],#[1240,1960,3013,3087,3181,3181,3796,5013]),
(#[1000,1687,2808,3013,3013,3113,3793,5013],#[1240,1823,3013,3087,3181,3181,3796,5013]),
(#[1000,1687,2808,3013,3013,3113,3793,5013],#[1120,1823,3013,3087,3181,3181,3796,5013]),
(#[1000,1687,2808,3013,3013,3113,3793,5013],#[1120,1823,2910,3087,3181,3181,3796,5013]),
(#[1000,1687,2910,3013,3013,3113,3793,5013],#[1120,1823,3013,3087,3181,3181,3796,5013]),
(#[1000,1687,2910,3013,3013,3113,3793,5013],#[1120,1823,3013,3087,3097,3181,3796,5013]),
(#[1000,1687,2910,3013,3097,3113,3793,5013],#[1120,1823,3013,3087,3181,3181,3796,5013]),
(#[1120,1687,2808,3013,3013,3113,3793,5013],#[1240,1823,3013,3087,3181,3181,3796,5013]),
(#[1120,1687,2808,3013,3013,3113,3793,5013],#[1240,1823,2910,3087,3181,3181,3796,5013]),
(#[1120,1687,2910,3013,3013,3113,3793,5013],#[1240,1823,3013,3087,3181,3181,3796,5013]),
(#[1120,1687,2910,3013,3013,3113,3793,5013],#[1240,1823,3013,3087,3097,3181,3796,5013]),
(#[1120,1687,2910,3013,3097,3113,3793,5013],#[1240,1823,3013,3087,3181,3181,3796,5013]),
(#[1120,1687,2910,3013,3097,3113,3793,5013],#[1240,1755,3013,3087,3181,3181,3796,5013]),
(#[1120,1687,2910,3013,3097,3113,3793,5013],#[1180,1755,3013,3087,3181,3181,3796,5013]),
(#[1120,1687,2910,3013,3097,3113,3793,5013],#[1180,1755,2961,3087,3181,3181,3796,5013]),
(#[1120,1687,2961,3013,3097,3113,3793,5013],#[1180,1755,3013,3087,3181,3181,3796,5013]),
(#[1120,1687,2961,3013,3097,3113,3793,5013],#[1180,1755,3013,3087,3139,3181,3796,5013]),
(#[1120,1687,2961,3013,3139,3139,3793,5013],#[1180,1755,3013,3087,3181,3181,3796,5013]),
(#[1120,1687,2961,3013,3139,3139,3793,5013],#[1180,1755,3013,3050,3181,3181,3796,5013]),
(#[1120,1687,2961,3050,3139,3139,3793,5013],#[1180,1755,3013,3087,3181,3181,3796,5013]),
(#[1180,1687,2910,3013,3097,3113,3793,5013],#[1240,1755,3013,3087,3181,3181,3796,5013]),
(#[1120,1755,2910,3013,3097,3113,3793,5013],#[1240,1823,3013,3087,3181,3181,3796,5013]),
(#[1000,1823,2808,3013,3013,3113,3793,5013],#[1240,1960,3013,3087,3181,3181,3796,5013]),
(#[1240,1687,2603,3013,3013,3113,3793,5013],#[1480,1960,3013,3087,3181,3181,3796,5013]),
(#[1480,1480,2193,3013,3013,3113,3793,5013],#[1960,1960,3013,3087,3181,3181,3796,5013]),
(#[1000,1414,3013,3013,3013,3113,3793,5013],#[1960,1960,3030,3087,3181,3181,3796,5013]),
(#[1000,1414,3013,3013,3013,3113,3793,5013],#[1480,1960,3030,3087,3181,3181,3796,5013]),
(#[1074,1414,3013,3013,3013,3113,3793,5013],#[1480,1687,3030,3087,3181,3181,3796,5013]),
(#[1074,1539,3013,3013,3013,3113,3793,5013],#[1277,1687,3030,3087,3181,3181,3796,5013]),
(#[1074,1618,3013,3013,3013,3113,3793,5013],#[1175,1687,3030,3087,3181,3181,3796,5013]),
(#[1074,1618,3013,3013,3013,3113,3793,5013],#[1175,1687,3030,3087,3097,3181,3796,5013]),
(#[1074,1618,3013,3013,3097,3113,3793,5013],#[1175,1687,3030,3087,3181,3181,3796,5013]),
(#[1074,1654,3013,3013,3097,3113,3793,5013],#[1124,1687,3030,3087,3181,3181,3796,5013]),
(#[1074,1654,3013,3013,3097,3113,3793,5013],#[1124,1687,3030,3087,3139,3181,3796,5013]),
(#[1074,1654,3013,3013,3097,3113,3793,5013],#[1124,1687,3030,3050,3139,3181,3796,5013]),
(#[1074,1654,3013,3050,3097,3113,3793,5013],#[1124,1687,3030,3087,3139,3181,3796,5013]),
(#[1074,1654,3013,3013,3139,3139,3793,5013],#[1124,1687,3030,3087,3181,3181,3796,5013]),
(#[1124,1618,3013,3013,3097,3113,3793,5013],#[1175,1687,3030,3087,3181,3181,3796,5013]),
(#[1124,1618,3013,3013,3097,3113,3793,5013],#[1175,1687,3030,3087,3139,3181,3796,5013]),
(#[1124,1618,3013,3013,3097,3113,3793,5013],#[1175,1687,3030,3050,3139,3181,3796,5013]),
(#[1127,1618,3013,3013,3097,3113,3793,5013],#[1175,1652,3030,3050,3139,3181,3796,5013]),
(#[1127,1618,3013,3013,3097,3113,3793,5013],#[1175,1652,3030,3050,3139,3147,3796,5013]),
(#[1127,1618,3013,3013,3097,3147,3793,5013],#[1175,1652,3030,3050,3139,3181,3796,5013]),
(#[1127,1635,3013,3013,3097,3147,3793,5013],#[1151,1652,3030,3050,3139,3181,3796,5013]),
(#[1127,1635,3013,3013,3097,3147,3793,5013],#[1151,1652,3030,3050,3118,3181,3796,5013]),
(#[1127,1635,3013,3013,3118,3147,3793,5013],#[1151,1652,3030,3050,3139,3181,3796,5013]),
(#[1127,1635,3013,3013,3118,3147,3793,5013],#[1151,1652,3030,3031,3139,3181,3796,5013]),
(#[1127,1635,3013,3031,3118,3147,3793,5013],#[1151,1652,3030,3050,3139,3181,3796,5013]),
(#[1127,1635,3013,3031,3118,3147,3793,5013],#[1151,1652,3030,3050,3139,3164,3796,5013]),
(#[1127,1635,3013,3031,3118,3164,3793,5013],#[1151,1652,3030,3050,3139,3181,3796,5013]),
(#[1127,1643,3013,3031,3118,3164,3793,5013],#[1139,1652,3030,3050,3139,3181,3796,5013]),
(#[1139,1635,3013,3031,3118,3164,3793,5013],#[1151,1652,3030,3050,3139,3181,3796,5013]),
(#[1139,1635,3013,3031,3118,3164,3793,5013],#[1151,1652,3030,3050,3128,3181,3796,5013]),
(#[1139,1635,3013,3031,3128,3164,3793,5013],#[1151,1652,3030,3050,3139,3181,3796,5013]),
(#[1139,1635,3013,3031,3128,3164,3793,5013],#[1151,1652,3030,3040,3139,3181,3796,5013]),
(#[1139,1635,3013,3040,3128,3164,3793,5013],#[1151,1652,3030,3050,3139,3181,3796,5013]),
(#[1140,1635,3013,3040,3128,3164,3793,5013],#[1151,1643,3030,3050,3139,3181,3796,5013]),
(#[1139,1643,3013,3040,3128,3164,3793,5013],#[1151,1652,3030,3050,3139,3181,3796,5013]),
(#[1151,1618,3013,3013,3097,3147,3793,5013],#[1175,1652,3030,3050,3139,3181,3796,5013]),
(#[1124,1652,3013,3013,3097,3113,3793,5013],#[1175,1687,3030,3050,3139,3181,3796,5013]),
(#[1124,1618,3013,3050,3097,3113,3793,5013],#[1175,1687,3030,3087,3139,3181,3796,5013]),
(#[1127,1618,3013,3050,3097,3113,3793,5013],#[1175,1652,3030,3087,3139,3181,3796,5013]),
(#[1127,1618,3013,3050,3097,3113,3793,5013],#[1175,1652,3030,3087,3139,3147,3796,5013]),
(#[1127,1618,3013,3050,3097,3147,3793,5013],#[1175,1652,3030,3087,3139,3181,3796,5013]),
(#[1127,1635,3013,3050,3097,3147,3793,5013],#[1151,1652,3030,3087,3139,3181,3796,5013]),
(#[1127,1635,3013,3050,3097,3147,3793,5013],#[1151,1652,3030,3087,3118,3181,3796,5013]),
(#[1127,1635,3013,3050,3118,3147,3793,5013],#[1151,1652,3030,3087,3139,3181,3796,5013]),
(#[1127,1635,3013,3050,3118,3147,3793,5013],#[1151,1652,3030,3068,3139,3181,3796,5013]),
(#[1127,1635,3013,3068,3118,3147,3793,5013],#[1151,1652,3030,3087,3139,3181,3796,5013]),
(#[1151,1618,3013,3050,3097,3147,3793,5013],#[1175,1652,3030,3087,3139,3181,3796,5013]),
(#[1124,1652,3013,3050,3097,3113,3793,5013],#[1175,1687,3030,3087,3139,3181,3796,5013]),
(#[1124,1652,3013,3050,3097,3113,3793,5013],#[1175,1687,3030,3087,3139,3147,3796,5013]),
(#[1124,1652,3013,3050,3097,3147,3793,5013],#[1175,1687,3030,3087,3139,3181,3796,5013]),
(#[1124,1652,3013,3050,3097,3147,3793,5013],#[1149,1687,3030,3087,3139,3181,3796,5013]),
(#[1124,1652,3013,3050,3097,3147,3793,5013],#[1149,1687,3030,3087,3118,3181,3796,5013]),
(#[1124,1652,3013,3050,3118,3147,3793,5013],#[1149,1687,3030,3087,3139,3181,3796,5013]),
(#[1149,1652,3013,3050,3097,3147,3793,5013],#[1175,1687,3030,3087,3139,3181,3796,5013]),
(#[1149,1652,3013,3050,3097,3147,3793,5013],#[1175,1687,3030,3087,3118,3181,3796,5013]),
(#[1149,1652,3013,3050,3118,3147,3793,5013],#[1175,1687,3030,3087,3139,3181,3796,5013]),
(#[1124,1618,3013,3013,3139,3139,3793,5013],#[1175,1687,3030,3087,3181,3181,3796,5013]),
(#[1124,1618,3013,3013,3139,3139,3793,5013],#[1175,1687,3030,3050,3181,3181,3796,5013]),
(#[1127,1618,3013,3013,3139,3139,3793,5013],#[1175,1652,3030,3050,3181,3181,3796,5013]),
(#[1127,1635,3013,3013,3139,3139,3793,5013],#[1151,1652,3030,3050,3181,3181,3796,5013]),
(#[1127,1635,3013,3013,3139,3139,3793,5013],#[1151,1652,3030,3050,3160,3181,3796,5013]),
(#[1127,1635,3013,3013,3139,3139,3793,5013],#[1151,1652,3030,3050,3160,3160,3796,5013]),
(#[1127,1635,3013,3013,3139,3139,3793,5013],#[1151,1652,3030,3031,3160,3160,3796,5013]),
(#[1127,1643,3013,3013,3139,3139,3793,5013],#[1139,1652,3030,3031,3160,3160,3796,5013]),
(#[1139,1635,3013,3013,3139,3139,3793,5013],#[1151,1652,3030,3031,3160,3160,3796,5013]),
(#[1127,1635,3013,3031,3139,3139,3793,5013],#[1151,1652,3030,3050,3160,3160,3796,5013]),
(#[1127,1643,3013,3031,3139,3139,3793,5013],#[1139,1652,3030,3050,3160,3160,3796,5013]),
(#[1139,1635,3013,3031,3139,3139,3793,5013],#[1151,1652,3030,3050,3160,3160,3796,5013]),
(#[1127,1635,3013,3013,3139,3160,3793,5013],#[1151,1652,3030,3050,3160,3181,3796,5013]),
(#[1127,1635,3013,3013,3139,3160,3793,5013],#[1151,1652,3030,3031,3160,3181,3796,5013]),
(#[1127,1643,3013,3013,3139,3160,3793,5013],#[1139,1652,3030,3031,3160,3181,3796,5013]),
(#[1127,1643,3013,3013,3139,3160,3793,5013],#[1139,1652,3030,3031,3149,3181,3796,5013]),
(#[1127,1643,3013,3013,3149,3160,3793,5013],#[1139,1652,3030,3031,3160,3181,3796,5013]),
(#[1127,1643,3013,3013,3149,3160,3793,5013],#[1139,1652,3030,3031,3160,3170,3796,5013]),
(#[1127,1643,3013,3013,3149,3160,3793,5013],#[1139,1652,3022,3022,3160,3170,3796,5013]),
(#[1127,1643,3013,3022,3149,3160,3793,5013],#[1139,1652,3030,3031,3160,3170,3796,5013]),
(#[1127,1643,3013,3022,3149,3160,3793,5013],#[1139,1652,3021,3031,3160,3170,3796,5013]),
(#[1127,1643,3021,3022,3149,3160,3793,5013],#[1139,1652,3030,3031,3160,3170,3796,5013]),
(#[1127,1648,3021,3022,3149,3160,3793,5013],#[1133,1652,3030,3031,3160,3170,3796,5013]),
(#[1133,1643,3021,3022,3149,3160,3793,5013],#[1139,1652,3030,3031,3160,3170,3796,5013]),
(#[1127,1643,3013,3013,3149,3170,3793,5013],#[1139,1652,3030,3031,3160,3181,3796,5013]),
(#[1127,1643,3013,3013,3149,3170,3793,5013],#[1139,1652,3022,3022,3160,3181,3796,5013]),
(#[1127,1643,3013,3022,3149,3170,3793,5013],#[1139,1652,3030,3031,3160,3181,3796,5013]),
(#[1127,1643,3013,3022,3149,3170,3793,5013],#[1139,1652,3021,3031,3160,3181,3796,5013]),
(#[1127,1643,3021,3022,3149,3170,3793,5013],#[1139,1652,3030,3031,3160,3181,3796,5013]),
(#[1127,1648,3021,3022,3149,3170,3793,5013],#[1133,1652,3030,3031,3160,3181,3796,5013]),
(#[1133,1643,3021,3022,3149,3170,3793,5013],#[1139,1652,3030,3031,3160,3181,3796,5013]),
(#[1139,1635,3013,3013,3139,3160,3793,5013],#[1151,1652,3030,3031,3160,3181,3796,5013]),
(#[1127,1635,3013,3031,3139,3160,3793,5013],#[1151,1652,3030,3050,3160,3181,3796,5013]),
(#[1127,1643,3013,3031,3139,3160,3793,5013],#[1139,1652,3030,3050,3160,3181,3796,5013]),
(#[1127,1643,3013,3031,3139,3160,3793,5013],#[1139,1652,3030,3050,3149,3181,3796,5013]),
(#[1127,1643,3013,3031,3139,3160,3793,5013],#[1139,1652,3030,3050,3149,3170,3796,5013]),
(#[1127,1643,3013,3031,3139,3170,3793,5013],#[1139,1652,3030,3050,3149,3181,3796,5013]),
(#[1127,1643,3013,3031,3139,3170,3793,5013],#[1139,1652,3030,3040,3149,3181,3796,5013]),
(#[1127,1643,3013,3040,3139,3170,3793,5013],#[1139,1652,3030,3050,3149,3181,3796,5013]),
(#[1127,1643,3013,3031,3149,3160,3793,5013],#[1139,1652,3030,3050,3160,3181,3796,5013]),
(#[1127,1643,3013,3031,3149,3160,3793,5013],#[1139,1652,3030,3050,3160,3170,3796,5013]),
(#[1127,1643,3013,3031,3149,3160,3793,5013],#[1139,1652,3030,3040,3160,3170,3796,5013]),
(#[1127,1643,3013,3031,3149,3160,3793,5013],#[1139,1652,3021,3040,3160,3170,3796,5013]),
(#[1127,1643,3021,3031,3149,3160,3793,5013],#[1139,1652,3030,3040,3160,3170,3796,5013]),
(#[1127,1643,3013,3040,3149,3160,3793,5013],#[1139,1652,3030,3050,3160,3170,3796,5013]),
(#[1127,1643,3013,3031,3149,3170,3793,5013],#[1139,1652,3030,3050,3160,3181,3796,5013]),
(#[1127,1643,3013,3031,3149,3170,3793,5013],#[1139,1652,3030,3040,3160,3181,3796,5013]),
(#[1127,1643,3013,3040,3149,3170,3793,5013],#[1139,1652,3030,3050,3160,3181,3796,5013]),
(#[1139,1635,3013,3031,3139,3160,3793,5013],#[1151,1652,3030,3050,3160,3181,3796,5013]),
(#[1139,1635,3013,3031,3139,3160,3793,5013],#[1151,1652,3030,3050,3149,3181,3796,5013]),
(#[1139,1635,3013,3031,3139,3160,3793,5013],#[1151,1652,3030,3050,3149,3170,3796,5013]),
(#[1139,1635,3013,3031,3139,3170,3793,5013],#[1151,1652,3030,3050,3149,3181,3796,5013]),
(#[1139,1635,3013,3031,3139,3170,3793,5013],#[1151,1652,3030,3040,3149,3181,3796,5013]),
(#[1139,1635,3013,3040,3139,3170,3793,5013],#[1151,1652,3030,3050,3149,3181,3796,5013]),
(#[1140,1635,3013,3040,3139,3170,3793,5013],#[1151,1643,3030,3050,3149,3181,3796,5013]),
(#[1139,1643,3013,3040,3139,3170,3793,5013],#[1151,1652,3030,3050,3149,3181,3796,5013]),
(#[1139,1635,3013,3031,3149,3160,3793,5013],#[1151,1652,3030,3050,3160,3181,3796,5013]),
(#[1139,1635,3013,3031,3149,3160,3793,5013],#[1151,1652,3030,3050,3160,3170,3796,5013]),
(#[1139,1635,3013,3031,3149,3170,3793,5013],#[1151,1652,3030,3050,3160,3181,3796,5013]),
(#[1139,1635,3013,3031,3149,3170,3793,5013],#[1151,1652,3030,3040,3160,3181,3796,5013]),
(#[1140,1635,3013,3031,3149,3170,3793,5013],#[1151,1643,3030,3040,3160,3181,3796,5013]),
(#[1139,1643,3013,3031,3149,3170,3793,5013],#[1151,1652,3030,3040,3160,3181,3796,5013]),
(#[1139,1635,3013,3040,3149,3170,3793,5013],#[1151,1652,3030,3050,3160,3181,3796,5013]),
(#[1140,1635,3013,3040,3149,3170,3793,5013],#[1151,1643,3030,3050,3160,3181,3796,5013]),
(#[1139,1643,3013,3040,3149,3170,3793,5013],#[1151,1652,3030,3050,3160,3181,3796,5013]),
(#[1127,1635,3013,3013,3160,3160,3793,5013],#[1151,1652,3030,3050,3181,3181,3796,5013]),
(#[1127,1635,3013,3013,3160,3160,3793,5013],#[1151,1652,3030,3031,3181,3181,3796,5013]),
(#[1127,1643,3013,3013,3160,3160,3793,5013],#[1139,1652,3030,3031,3181,3181,3796,5013]),
(#[1127,1643,3013,3013,3160,3160,3793,5013],#[1139,1652,3030,3031,3170,3181,3796,5013]),
(#[1127,1643,3013,3013,3160,3160,3793,5013],#[1139,1652,3030,3031,3170,3170,3796,5013]),
(#[1127,1643,3013,3013,3160,3160,3793,5013],#[1139,1652,3022,3022,3170,3170,3796,5013]),
(#[1127,1643,3013,3022,3160,3160,3793,5013],#[1139,1652,3030,3031,3170,3170,3796,5013]),
(#[1127,1643,3013,3022,3160,3160,3793,5013],#[1139,1652,3021,3031,3170,3170,3796,5013]),
(#[1127,1643,3021,3022,3160,3160,3793,5013],#[1139,1652,3030,3031,3170,3170,3796,5013]),
(#[1127,1648,3021,3022,3160,3160,3793,5013],#[1133,1652,3030,3031,3170,3170,3796,5013]),
(#[1133,1643,3021,3022,3160,3160,3793,5013],#[1139,1652,3030,3031,3170,3170,3796,5013]),
(#[1127,1643,3013,3013,3160,3170,3793,5013],#[1139,1652,3030,3031,3170,3181,3796,5013]),
(#[1127,1643,3013,3013,3160,3170,3793,5013],#[1139,1652,3022,3022,3170,3181,3796,5013]),
(#[1127,1643,3013,3022,3160,3170,3793,5013],#[1139,1652,3030,3031,3170,3181,3796,5013]),
(#[1127,1643,3013,3022,3160,3170,3793,5013],#[1139,1652,3021,3031,3170,3181,3796,5013]),
(#[1127,1643,3021,3022,3160,3170,3793,5013],#[1139,1652,3030,3031,3170,3181,3796,5013]),
(#[1127,1648,3021,3022,3160,3170,3793,5013],#[1133,1652,3030,3031,3170,3181,3796,5013]),
(#[1133,1643,3021,3022,3160,3170,3793,5013],#[1139,1652,3030,3031,3170,3181,3796,5013]),
(#[1127,1643,3013,3013,3170,3170,3793,5013],#[1139,1652,3030,3031,3181,3181,3796,5013]),
(#[1127,1643,3013,3013,3170,3170,3793,5013],#[1139,1652,3022,3022,3181,3181,3796,5013]),
(#[1127,1648,3013,3013,3170,3170,3793,5013],#[1133,1652,3022,3022,3181,3181,3796,5013]),
(#[1133,1643,3013,3013,3170,3170,3793,5013],#[1139,1652,3022,3022,3181,3181,3796,5013]),
(#[1127,1643,3013,3022,3170,3170,3793,5013],#[1139,1652,3030,3031,3181,3181,3796,5013]),
(#[1127,1643,3013,3022,3170,3170,3793,5013],#[1139,1652,3021,3031,3181,3181,3796,5013]),
(#[1127,1643,3021,3022,3170,3170,3793,5013],#[1139,1652,3030,3031,3181,3181,3796,5013]),
(#[1127,1648,3021,3022,3170,3170,3793,5013],#[1133,1652,3030,3031,3181,3181,3796,5013]),
(#[1133,1643,3021,3022,3170,3170,3793,5013],#[1139,1652,3030,3031,3181,3181,3796,5013]),
(#[1139,1635,3013,3013,3160,3160,3793,5013],#[1151,1652,3030,3031,3181,3181,3796,5013]),
(#[1139,1635,3013,3013,3160,3160,3793,5013],#[1151,1652,3030,3031,3170,3181,3796,5013]),
(#[1139,1635,3013,3013,3170,3170,3793,5013],#[1151,1652,3030,3031,3181,3181,3796,5013]),
(#[1139,1635,3013,3013,3170,3170,3793,5013],#[1151,1652,3022,3022,3181,3181,3796,5013]),
(#[1139,1635,3013,3022,3170,3170,3793,5013],#[1151,1652,3030,3031,3181,3181,3796,5013]),
(#[1140,1635,3013,3022,3170,3170,3793,5013],#[1151,1643,3030,3031,3181,3181,3796,5013]),
(#[1139,1643,3013,3022,3170,3170,3793,5013],#[1151,1652,3030,3031,3181,3181,3796,5013]),
(#[1127,1635,3013,3031,3160,3160,3793,5013],#[1151,1652,3030,3050,3181,3181,3796,5013]),
(#[1127,1643,3013,3031,3160,3160,3793,5013],#[1139,1652,3030,3050,3181,3181,3796,5013]),
(#[1127,1643,3013,3031,3160,3160,3793,5013],#[1139,1652,3030,3050,3170,3181,3796,5013]),
(#[1127,1643,3013,3031,3160,3160,3793,5013],#[1139,1652,3030,3050,3170,3170,3796,5013]),
(#[1127,1643,3013,3031,3160,3160,3793,5013],#[1139,1652,3030,3040,3170,3170,3796,5013]),
(#[1127,1643,3013,3031,3160,3160,3793,5013],#[1139,1652,3021,3040,3170,3170,3796,5013]),
(#[1127,1643,3021,3031,3160,3160,3793,5013],#[1139,1652,3030,3040,3170,3170,3796,5013]),
(#[1127,1643,3013,3040,3160,3160,3793,5013],#[1139,1652,3030,3050,3170,3170,3796,5013]),
(#[1127,1643,3013,3031,3160,3170,3793,5013],#[1139,1652,3030,3050,3170,3181,3796,5013]),
(#[1127,1643,3013,3031,3160,3170,3793,5013],#[1139,1652,3030,3040,3170,3181,3796,5013]),
(#[1127,1643,3013,3031,3160,3170,3793,5013],#[1139,1652,3021,3040,3170,3181,3796,5013]),
(#[1127,1643,3021,3031,3160,3170,3793,5013],#[1139,1652,3030,3040,3170,3181,3796,5013]),
(#[1127,1648,3021,3031,3160,3170,3793,5013],#[1133,1652,3030,3040,3170,3181,3796,5013]),
(#[1133,1643,3021,3031,3160,3170,3793,5013],#[1139,1652,3030,3040,3170,3181,3796,5013]),
(#[1127,1643,3013,3040,3160,3170,3793,5013],#[1139,1652,3030,3050,3170,3181,3796,5013]),
(#[1127,1643,3013,3031,3170,3170,3793,5013],#[1139,1652,3030,3050,3181,3181,3796,5013]),
(#[1127,1643,3013,3031,3170,3170,3793,5013],#[1139,1652,3030,3040,3181,3181,3796,5013]),
(#[1127,1643,3013,3031,3170,3170,3793,5013],#[1139,1652,3021,3040,3181,3181,3796,5013]),
(#[1127,1643,3021,3031,3170,3170,3793,5013],#[1139,1652,3030,3040,3181,3181,3796,5013]),
(#[1127,1648,3021,3031,3170,3170,3793,5013],#[1133,1652,3030,3040,3181,3181,3796,5013]),
(#[1133,1643,3021,3031,3170,3170,3793,5013],#[1139,1652,3030,3040,3181,3181,3796,5013]),
(#[1127,1643,3013,3040,3170,3170,3793,5013],#[1139,1652,3030,3050,3181,3181,3796,5013]),
(#[1127,1643,3013,3040,3170,3170,3793,5013],#[1139,1652,3021,3050,3181,3181,3796,5013]),
(#[1127,1643,3021,3040,3170,3170,3793,5013],#[1139,1652,3030,3050,3181,3181,3796,5013]),
(#[1127,1648,3021,3040,3170,3170,3793,5013],#[1133,1652,3030,3050,3181,3181,3796,5013]),
(#[1133,1643,3021,3040,3170,3170,3793,5013],#[1139,1652,3030,3050,3181,3181,3796,5013]),
(#[1139,1635,3013,3031,3160,3160,3793,5013],#[1151,1652,3030,3050,3181,3181,3796,5013]),
(#[1139,1635,3013,3031,3160,3160,3793,5013],#[1151,1652,3030,3050,3170,3181,3796,5013]),
(#[1139,1635,3013,3031,3160,3160,3793,5013],#[1151,1652,3030,3050,3170,3170,3796,5013]),
(#[1139,1635,3013,3031,3160,3170,3793,5013],#[1151,1652,3030,3050,3170,3181,3796,5013]),
(#[1139,1635,3013,3031,3160,3170,3793,5013],#[1151,1652,3030,3040,3170,3181,3796,5013]),
(#[1140,1635,3013,3031,3160,3170,3793,5013],#[1151,1643,3030,3040,3170,3181,3796,5013]),
(#[1139,1643,3013,3031,3160,3170,3793,5013],#[1151,1652,3030,3040,3170,3181,3796,5013]),
(#[1139,1635,3013,3040,3160,3170,3793,5013],#[1151,1652,3030,3050,3170,3181,3796,5013]),
(#[1140,1635,3013,3040,3160,3170,3793,5013],#[1151,1643,3030,3050,3170,3181,3796,5013]),
(#[1139,1643,3013,3040,3160,3170,3793,5013],#[1151,1652,3030,3050,3170,3181,3796,5013]),
(#[1139,1635,3013,3031,3170,3170,3793,5013],#[1151,1652,3030,3050,3181,3181,3796,5013]),
(#[1139,1635,3013,3031,3170,3170,3793,5013],#[1151,1652,3030,3040,3181,3181,3796,5013]),
(#[1140,1635,3013,3031,3170,3170,3793,5013],#[1151,1643,3030,3040,3181,3181,3796,5013]),
(#[1139,1643,3013,3031,3170,3170,3793,5013],#[1151,1652,3030,3040,3181,3181,3796,5013]),
(#[1139,1635,3013,3040,3170,3170,3793,5013],#[1151,1652,3030,3050,3181,3181,3796,5013]),
(#[1140,1635,3013,3040,3170,3170,3793,5013],#[1151,1643,3030,3050,3181,3181,3796,5013]),
(#[1139,1643,3013,3040,3170,3170,3793,5013],#[1151,1652,3030,3050,3181,3181,3796,5013]),
(#[1151,1618,3013,3013,3139,3139,3793,5013],#[1175,1652,3030,3050,3181,3181,3796,5013]),
(#[1124,1652,3013,3013,3139,3139,3793,5013],#[1175,1687,3030,3050,3181,3181,3796,5013]),
(#[1124,1652,3013,3013,3139,3139,3793,5013],#[1149,1687,3030,3050,3181,3181,3796,5013]),
(#[1149,1652,3013,3013,3139,3139,3793,5013],#[1175,1687,3030,3050,3181,3181,3796,5013]),
(#[1124,1618,3013,3050,3139,3139,3793,5013],#[1175,1687,3030,3087,3181,3181,3796,5013]),
(#[1127,1618,3013,3050,3139,3139,3793,5013],#[1175,1652,3030,3087,3181,3181,3796,5013]),
(#[1127,1635,3013,3050,3139,3139,3793,5013],#[1151,1652,3030,3087,3181,3181,3796,5013]),
(#[1127,1635,3013,3050,3139,3139,3793,5013],#[1151,1652,3030,3087,3160,3181,3796,5013]),
(#[1127,1635,3013,3050,3139,3139,3793,5013],#[1151,1652,3030,3087,3160,3160,3796,5013]),
(#[1127,1635,3013,3050,3139,3160,3793,5013],#[1151,1652,3030,3087,3160,3181,3796,5013]),
(#[1127,1635,3013,3050,3139,3160,3793,5013],#[1151,1652,3030,3068,3160,3181,3796,5013]),
(#[1127,1635,3013,3068,3139,3160,3793,5013],#[1151,1652,3030,3087,3160,3181,3796,5013]),
(#[1127,1635,3013,3050,3160,3160,3793,5013],#[1151,1652,3030,3087,3181,3181,3796,5013]),
(#[1127,1635,3013,3050,3160,3160,3793,5013],#[1151,1652,3030,3068,3181,3181,3796,5013]),
(#[1127,1635,3013,3068,3160,3160,3793,5013],#[1151,1652,3030,3087,3181,3181,3796,5013]),
(#[1151,1618,3013,3050,3139,3139,3793,5013],#[1175,1652,3030,3087,3181,3181,3796,5013]),
(#[1124,1652,3013,3050,3139,3139,3793,5013],#[1175,1687,3030,3087,3181,3181,3796,5013]),
(#[1175,1539,3013,3013,3013,3113,3793,5013],#[1277,1687,3030,3087,3181,3181,3796,5013]),
(#[1175,1539,3013,3013,3013,3113,3793,5013],#[1277,1687,3030,3087,3097,3181,3796,5013]),
(#[1175,1539,3013,3013,3097,3113,3793,5013],#[1277,1687,3030,3087,3181,3181,3796,5013]),
(#[1277,1414,3013,3013,3013,3113,3793,5013],#[1480,1687,3030,3087,3181,3181,3796,5013]),
(#[1000,1687,3013,3013,3013,3113,3793,5013],#[1480,1960,3030,3087,3181,3181,3796,5013]),
(#[1000,1687,3013,3013,3013,3113,3793,5013],#[1240,1960,3030,3087,3181,3181,3796,5013]),
(#[1000,1687,3013,3013,3013,3113,3793,5013],#[1240,1823,3030,3087,3181,3181,3796,5013]),
(#[1000,1687,3013,3013,3013,3113,3793,5013],#[1120,1823,3030,3087,3181,3181,3796,5013]),
(#[1000,1687,3013,3013,3013,3113,3793,5013],#[1120,1823,3030,3087,3097,3181,3796,5013]),
(#[1000,1687,3013,3013,3097,3113,3793,5013],#[1120,1823,3030,3087,3181,3181,3796,5013]),
(#[1120,1687,3013,3013,3013,3113,3793,5013],#[1240,1823,3030,3087,3181,3181,3796,5013]),
(#[1120,1687,3013,3013,3013,3113,3793,5013],#[1240,1823,3030,3087,3097,3181,3796,5013]),
(#[1120,1687,3013,3013,3097,3113,3793,5013],#[1240,1823,3030,3087,3181,3181,3796,5013]),
(#[1120,1687,3013,3013,3097,3113,3793,5013],#[1240,1755,3030,3087,3181,3181,3796,5013]),
(#[1120,1687,3013,3013,3097,3113,3793,5013],#[1180,1755,3030,3087,3181,3181,3796,5013]),
(#[1180,1687,3013,3013,3097,3113,3793,5013],#[1240,1755,3030,3087,3181,3181,3796,5013]),
(#[1120,1755,3013,3013,3097,3113,3793,5013],#[1240,1823,3030,3087,3181,3181,3796,5013]),
(#[1000,1823,3013,3013,3013,3113,3793,5013],#[1240,1960,3030,3087,3181,3181,3796,5013]),
(#[1240,1687,3013,3013,3013,3113,3793,5013],#[1480,1960,3030,3087,3181,3181,3796,5013]),
(#[1480,1480,3013,3013,3013,3113,3793,5013],#[1960,1960,3030,3087,3181,3181,3796,5013])]
def leafBoxes : Array (Array Nat × Array Nat) := A023393HighestPackedAtlas.boxBook

private def treePart9 : Tree := (.split 9 4 3004 (.leaf 10 2) (.split 11 2 2910 (.leaf 12 3) (.split 13 0 1175 (.split 14 4 3092 (.leaf 15 4) (.split 16 2 2961 (.leaf 17 5) (.split 18 0 1124 (.split 19 4 3136 (.leaf 20 6) (.leaf 21 7)) (.leaf 22 8)))) (.leaf 23 9))))

private def treePart54 : Tree := (.split 54 2 2987 (.leaf 55 24) (.split 56 0 1149 (.split 57 4 3160 (.split 58 5 3160 (.leaf 59 25) (.split 60 3 3031 (.leaf 61 26) (.leaf 62 27))) (.split 63 3 3031 (.split 64 1 1669 (.leaf 65 28) (.leaf 66 29)) (.leaf 67 30))) (.leaf 68 31)))

private def treePart41 : Tree := (.split 41 0 1124 (.split 42 4 3139 (.leaf 43 18) (.leaf 44 19)) (.split 45 4 3139 (.split 46 3 3050 (.split 47 1 1652 (.leaf 48 20) (.leaf 49 21)) (.leaf 50 22)) (.split 51 3 3050 (.split 52 1 1652 (.leaf 53 23) treePart54) (.leaf 69 32))))

private def treePart84 : Tree := (.split 84 2 2910 (.leaf 85 40) (.split 86 4 3097 (.leaf 87 41) (.split 88 1 1755 (.split 89 0 1180 (.split 90 2 2961 (.leaf 91 42) (.split 92 4 3139 (.leaf 93 43) (.split 94 3 3050 (.leaf 95 44) (.leaf 96 45)))) (.leaf 97 46)) (.leaf 98 47))))

private def treePart31 : Tree := (.split 31 2 2808 (.leaf 32 14) (.split 33 0 1277 (.split 34 2 2910 (.leaf 35 15) (.split 36 0 1175 (.split 37 4 3097 (.leaf 38 16) (.split 39 2 2961 (.leaf 40 17) treePart41)) (.split 70 4 3097 (.leaf 71 33) (.leaf 72 34)))) (.leaf 73 35)))

private def treePart28 : Tree := (.split 28 2 2603 (.leaf 29 13) (.split 30 1 1687 treePart31 (.split 74 0 1240 (.split 75 2 2808 (.leaf 76 36) (.split 77 1 1823 (.split 78 0 1120 (.split 79 2 2910 (.leaf 80 37) (.split 81 4 3097 (.leaf 82 38) (.leaf 83 39))) treePart84) (.leaf 99 48))) (.leaf 100 49))))

private def treePart120 : Tree := (.split 120 4 3118 (.leaf 121 56) (.split 122 3 3031 (.leaf 123 57) (.split 124 5 3164 (.leaf 125 58) (.split 126 0 1139 (.leaf 127 59) (.split 128 4 3128 (.leaf 129 60) (.split 130 3 3040 (.leaf 131 61) (.split 132 1 1643 (.leaf 133 62) (.leaf 134 63))))))))

private def treePart138 : Tree := (.split 138 5 3147 (.leaf 139 66) (.split 140 0 1151 (.split 141 4 3118 (.leaf 142 67) (.split 143 3 3068 (.leaf 144 68) (.leaf 145 69))) (.leaf 146 70)))

private def treePart137 : Tree := (.split 137 1 1652 treePart138 (.split 147 5 3147 (.leaf 148 71) (.split 149 0 1149 (.split 150 4 3118 (.leaf 151 72) (.leaf 152 73)) (.split 153 4 3118 (.leaf 154 74) (.leaf 155 75)))))

private def treePart172 : Tree := (.split 172 5 3170 (.split 173 3 3022 (.leaf 174 81) (.split 175 2 3021 (.leaf 176 82) (.split 177 0 1133 (.leaf 178 83) (.leaf 179 84)))) (.split 180 3 3022 (.leaf 181 85) (.split 182 2 3021 (.leaf 183 86) (.split 184 0 1133 (.leaf 185 87) (.leaf 186 88)))))

private def treePart212 : Tree := (.split 212 5 3170 (.leaf 213 102) (.split 214 3 3040 (.split 215 1 1643 (.leaf 216 103) (.leaf 217 104)) (.split 218 1 1643 (.leaf 219 105) (.leaf 220 106))))

private def treePart189 : Tree := (.split 189 4 3149 (.split 190 5 3170 (.leaf 191 90) (.split 192 3 3040 (.leaf 193 91) (.leaf 194 92))) (.split 195 5 3170 (.split 196 3 3040 (.split 197 2 3021 (.leaf 198 93) (.leaf 199 94)) (.leaf 200 95)) (.split 201 3 3040 (.leaf 202 96) (.leaf 203 97))))

private def treePart168 : Tree := (.split 168 3 3031 (.split 169 0 1139 (.split 170 4 3149 (.leaf 171 80) treePart172) (.leaf 187 89)) (.split 188 0 1139 treePart189 (.split 204 4 3149 (.split 205 5 3170 (.leaf 206 98) (.split 207 3 3040 (.leaf 208 99) (.split 209 1 1643 (.leaf 210 100) (.leaf 211 101)))) treePart212)))

private def treePart224 : Tree := (.split 224 5 3170 (.split 225 3 3022 (.leaf 226 107) (.split 227 2 3021 (.leaf 228 108) (.split 229 0 1133 (.leaf 230 109) (.leaf 231 110)))) (.split 232 3 3022 (.leaf 233 111) (.split 234 2 3021 (.leaf 235 112) (.split 236 0 1133 (.leaf 237 113) (.leaf 238 114)))))

private def treePart223 : Tree := (.split 223 4 3170 treePart224 (.split 239 3 3022 (.split 240 0 1133 (.leaf 241 115) (.leaf 242 116)) (.split 243 2 3021 (.leaf 244 117) (.split 245 0 1133 (.leaf 246 118) (.leaf 247 119)))))

private def treePart257 : Tree := (.split 257 5 3170 (.split 258 3 3040 (.split 259 2 3021 (.leaf 260 124) (.leaf 261 125)) (.leaf 262 126)) (.split 263 3 3040 (.split 264 2 3021 (.leaf 265 127) (.split 266 0 1133 (.leaf 267 128) (.leaf 268 129))) (.leaf 269 130)))

private def treePart282 : Tree := (.split 282 5 3170 (.leaf 283 137) (.split 284 3 3040 (.split 285 1 1643 (.leaf 286 138) (.leaf 287 139)) (.split 288 1 1643 (.leaf 289 140) (.leaf 290 141))))

private def treePart256 : Tree := (.split 256 4 3170 treePart257 (.split 270 3 3040 (.split 271 2 3021 (.leaf 272 131) (.split 273 0 1133 (.leaf 274 132) (.leaf 275 133))) (.split 276 2 3021 (.leaf 277 134) (.split 278 0 1133 (.leaf 279 135) (.leaf 280 136)))))

private def treePart255 : Tree := (.split 255 0 1139 treePart256 (.split 281 4 3170 treePart282 (.split 291 3 3040 (.split 292 1 1643 (.leaf 293 142) (.leaf 294 143)) (.split 295 1 1643 (.leaf 296 144) (.leaf 297 145)))))

private def treePart221 : Tree := (.split 221 3 3031 (.split 222 0 1139 treePart223 (.split 248 4 3170 (.leaf 249 120) (.split 250 3 3022 (.leaf 251 121) (.split 252 1 1643 (.leaf 253 122) (.leaf 254 123))))) treePart255)

private def treePart157 : Tree := (.split 157 1 1652 (.split 158 0 1151 (.split 159 4 3160 (.split 160 5 3160 (.split 161 3 3031 (.split 162 0 1139 (.leaf 163 76) (.leaf 164 77)) (.split 165 0 1139 (.leaf 166 78) (.leaf 167 79))) treePart168) treePart221) (.leaf 298 146)) (.split 299 0 1149 (.leaf 300 147) (.leaf 301 148)))

private def treePart156 : Tree := (.split 156 3 3050 treePart157 (.split 302 1 1652 (.split 303 0 1151 (.split 304 4 3160 (.split 305 5 3160 (.leaf 306 149) (.split 307 3 3068 (.leaf 308 150) (.leaf 309 151))) (.split 310 3 3068 (.leaf 311 152) (.leaf 312 153))) (.leaf 313 154)) (.leaf 314 155)))

private def treePart108 : Tree := (.split 108 0 1124 (.split 109 4 3139 (.split 110 3 3050 (.leaf 111 52) (.leaf 112 53)) (.leaf 113 54)) (.split 114 4 3139 (.split 115 3 3050 (.split 116 1 1652 (.split 117 5 3147 (.leaf 118 55) (.split 119 0 1151 treePart120 (.leaf 135 64))) (.leaf 136 65)) treePart137) treePart156))

private def treePart319 : Tree := (.split 319 0 1240 (.split 320 1 1823 (.split 321 0 1120 (.split 322 4 3097 (.leaf 323 159) (.leaf 324 160)) (.split 325 4 3097 (.leaf 326 161) (.split 327 1 1755 (.split 328 0 1180 (.leaf 329 162) (.leaf 330 163)) (.leaf 331 164)))) (.leaf 332 165)) (.leaf 333 166))

private def treePart1 : Tree := (.split 1 3 3013 (.split 2 0 1480 (.split 3 2 2603 (.leaf 4 0) (.split 5 1 1687 (.split 6 2 2808 (.leaf 7 1) (.split 8 0 1277 treePart9 (.leaf 24 10))) (.leaf 25 11))) (.leaf 26 12)) (.split 27 0 1480 treePart28 (.leaf 101 50)))

private def treePart0 : Tree := (.split 0 2 3013 treePart1 (.split 102 0 1480 (.split 103 1 1687 (.split 104 0 1277 (.split 105 0 1175 (.split 106 4 3097 (.leaf 107 51) treePart108) (.split 315 4 3097 (.leaf 316 156) (.leaf 317 157))) (.leaf 318 158)) treePart319) (.leaf 334 167)))

def shapeTree : Tree := treePart0

def highestRoot : Box :=
  pack #[1000,1414,2193,2635,2828,3113,3793,5013] #[1960,1960,3030,3087,3181,3181,3796,5013]

theorem root_norm_ok : boxEq (norm highestRoot) (atNode nodeBook (root shapeTree))=true := by decide +kernel


private theorem checked_split_of {nodes boxes : Array (Array Nat × Array Nat)}
    {n d p : Nat} {l r : Tree}
    (A : boxEq (norm (leftBox (atNode nodes n) d p)) (atNode nodes (root l))=true)
    (B : boxEq (norm (rightBox (atNode nodes n) d p)) (atNode nodes (root r))=true)
    (U : check nodes boxes l=true) (V : check nodes boxes r=true) :
    check nodes boxes (.split n d p l r)=true := by
  simp only [check,A,B,U,V,Bool.and_self]

theorem first_child_norm :
    boxEq (norm (leftBox (atNode nodeBook 0) 2 3013)) (atNode nodeBook 1)=true := by decide +kernel

private theorem treePart9_ok : check nodeBook leafBoxes treePart9=true := by
  unfold treePart9
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)))) (by decide +kernel))))

private theorem treePart54_ok : check nodeBook leafBoxes treePart54=true := by
  unfold treePart54
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel))) (by decide +kernel)))

private theorem treePart41_ok : check nodeBook leafBoxes treePart41=true := by
  unfold treePart41
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) treePart54_ok) (by decide +kernel))))

private theorem treePart84_ok : check nodeBook leafBoxes treePart84=true := by
  unfold treePart84
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (by decide +kernel)) (by decide +kernel))))

private theorem treePart31_ok : check nodeBook leafBoxes treePart31=true := by
  unfold treePart31
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) treePart41_ok)) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (by decide +kernel)))

private theorem treePart28_ok : check nodeBook leafBoxes treePart28=true := by
  unfold treePart28
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) treePart31_ok (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) treePart84_ok) (by decide +kernel))) (by decide +kernel))))

private theorem treePart120_ok : check nodeBook leafBoxes treePart120=true := by
  unfold treePart120
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))))))))

private theorem treePart138_ok : check nodeBook leafBoxes treePart138=true := by
  unfold treePart138
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (by decide +kernel)))

private theorem treePart137_ok : check nodeBook leafBoxes treePart137=true := by
  unfold treePart137
  exact (checked_split_of (by decide +kernel) (by decide +kernel) treePart138_ok (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))))

private theorem treePart172_ok : check nodeBook leafBoxes treePart172=true := by
  unfold treePart172
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))))

private theorem treePart212_ok : check nodeBook leafBoxes treePart212=true := by
  unfold treePart212
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))))

private theorem treePart189_ok : check nodeBook leafBoxes treePart189=true := by
  unfold treePart189
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))))

private theorem treePart168_ok : check nodeBook leafBoxes treePart168=true := by
  unfold treePart168
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) treePart172_ok) (by decide +kernel)) (checked_split_of (by decide +kernel) (by decide +kernel) treePart189_ok (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))) treePart212_ok)))

private theorem treePart224_ok : check nodeBook leafBoxes treePart224=true := by
  unfold treePart224
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))))

private theorem treePart223_ok : check nodeBook leafBoxes treePart223=true := by
  unfold treePart223
  exact (checked_split_of (by decide +kernel) (by decide +kernel) treePart224_ok (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))))

private theorem treePart257_ok : check nodeBook leafBoxes treePart257=true := by
  unfold treePart257
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (by decide +kernel)))

private theorem treePart282_ok : check nodeBook leafBoxes treePart282=true := by
  unfold treePart282
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))))

private theorem treePart256_ok : check nodeBook leafBoxes treePart256=true := by
  unfold treePart256
  exact (checked_split_of (by decide +kernel) (by decide +kernel) treePart257_ok (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))))

private theorem treePart255_ok : check nodeBook leafBoxes treePart255=true := by
  unfold treePart255
  exact (checked_split_of (by decide +kernel) (by decide +kernel) treePart256_ok (checked_split_of (by decide +kernel) (by decide +kernel) treePart282_ok (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))))

private theorem treePart221_ok : check nodeBook leafBoxes treePart221=true := by
  unfold treePart221
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) treePart223_ok (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))))) treePart255_ok)

private theorem treePart157_ok : check nodeBook leafBoxes treePart157=true := by
  unfold treePart157
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) treePart168_ok) treePart221_ok) (by decide +kernel)) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem treePart156_ok : check nodeBook leafBoxes treePart156=true := by
  unfold treePart156
  exact (checked_split_of (by decide +kernel) (by decide +kernel) treePart157_ok (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (by decide +kernel)) (by decide +kernel)))

private theorem treePart108_ok : check nodeBook leafBoxes treePart108=true := by
  unfold treePart108
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) treePart120_ok (by decide +kernel))) (by decide +kernel)) treePart137_ok) treePart156_ok))

private theorem treePart319_ok : check nodeBook leafBoxes treePart319=true := by
  unfold treePart319
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)))) (by decide +kernel)) (by decide +kernel))

private theorem treePart1_ok : check nodeBook leafBoxes treePart1=true := by
  unfold treePart1
  exact (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) treePart9_ok (by decide +kernel))) (by decide +kernel))) (by decide +kernel)) (checked_split_of (by decide +kernel) (by decide +kernel) treePart28_ok (by decide +kernel)))

private theorem treePart0_ok : check nodeBook leafBoxes treePart0=true := by
  unfold treePart0
  exact (checked_split_of (by decide +kernel) (by decide +kernel) treePart1_ok (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) treePart108_ok) (checked_split_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (by decide +kernel)) treePart319_ok) (by decide +kernel)))

theorem node_book_ok : check nodeBook leafBoxes shapeTree=true := treePart0_ok

theorem leaf_book_size : leafBoxes.size=168 := by decide +kernel

theorem highest_box_cover {r : Nat→ℝ} (S : sorted r) (H : contains highestRoot r)
    (P : 4000000 ≤ (r 0)^2+(r 1)^2) :
    ∃ i < 168,contains (atNode leafBoxes i) r := by
  have Q := boxEq_transport (norm_sound S H P) root_norm_ok
  obtain ⟨i,A,J,C⟩ := check_covers nodeBook leafBoxes shapeTree S P Q node_book_ok
  obtain ⟨I,_⟩ := Array.getElem?_eq_some_iff.mp J
  exact ⟨i,by simpa only [leaf_book_size] using I,by simpa only [atNode,J,Option.getD_some] using C⟩

end A023393HighestBoxTree

namespace A023393ActualShapeAddress
open A023393SortedAtlas A023393OrdinaryShapeExtraction A023393OrdinaryHighActualArcs
open A023393PhysicalOrdinaryFrame A023393UniformRealWeightBridge
noncomputable section

private theorem item_succ (i : Nat) (I : i < 4) : item (i+1)=⟨i,I⟩ := by
  apply Fin.ext
  change (i+1-1)%4=i
  have H : i+1-1=i := by omega
  rw [H,Nat.mod_eq_of_lt I]

theorem label_list_get {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) (i : Nat) :
    ((6::labelList C.order)[i]?).getD 0=(label C i).val := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [List.getElem?_cons_succ]
    by_cases H : i < 4
    · have P : i+1 < 5 := by omega
      rw [label_value C (Nat.succ_pos i) P,item_succ i H]
      change ((List.ofFn (fun j : Fin 4 => (C.order j).val+2))[i]?).getD 0 =
        (ordinaryIndex (C.order ⟨i,H⟩)).val
      simp only [List.getElem?_ofFn,dif_pos H,Option.getD_some]
      change (C.order ⟨i,H⟩).val+2=2+(C.order ⟨i,H⟩).val
      omega
    · have P : ¬ i+1 < 5 := by omega
      unfold labelList label
      rw [List.getElem?_ofFn,dif_neg H,if_neg (Nat.succ_ne_zero i),if_neg P]
      rfl

theorem slot_list_get {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) (i : Nat) :
    ((0::slotList C.slots)[i]?).getD 0=slot C i := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [List.getElem?_cons_succ]
    by_cases H : i < 4
    · have P : i+1 < 5 := by omega
      rw [slot_value C (Nat.succ_pos i) P,item_succ i H]
      exact slot_get C.slots ⟨i,H⟩
    · have P : ¬ i+1 < 5 := by omega
      unfold slotList slot
      rw [List.getElem?_ofFn,dif_neg H,if_neg (Nat.succ_ne_zero i),if_neg P]
      rfl

end
end A023393ActualShapeAddress

namespace A023393ActualUnifiedChart
open A023393SortedAtlas A023393OrdinaryShapeExtraction A023393ActualShapeAddress
open A023393PhysicalOrdinaryFrame A023393UniformRealWeightBridge
open A023393PackedLowAtlas A023393UnifiedHighestAngular
noncomputable section

theorem atlas_high_labels {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) (s : Fin 18)
    (E : (shapeAtlas[s.val]?.getD ([],[]))=(6::labelList C.order,0::slotList C.slots)) :
    A023393UnifiedHighestAngular.b s.val = A023393UniformRealWeightBridge.labels (finLabel C) := by
  funext i
  unfold A023393UnifiedHighestAngular.b A023393UniformRealWeightBridge.labels
  rw [E]
  exact label_list_get C i

theorem atlas_slots {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) (s : Fin 18)
    (E : (shapeAtlas[s.val]?.getD ([],[]))=(6::labelList C.order,0::slotList C.slots)) :
    A023393UnifiedHighestAngular.slots s.val=slot C := by
  funext i
  unfold A023393UnifiedHighestAngular.slots
  rw [E]
  exact slot_list_get C i

theorem atlas_chart_ray {a : Fin 7→ℝ} {t : Fin 4→ℝ} (C : FourSlots a t) (s : Fin 18)
    (E : (shapeAtlas[s.val]?.getD ([],[]))=(6::labelList C.order,0::slotList C.slots))
    (i : Fin 5) : chartRay s.val i=finLabel C i.val := by
  apply Fin.ext
  change (A023393UnifiedHighestAngular.b s.val i.val)%8=(finLabel C i.val).val
  rw [atlas_high_labels C s E]
  exact Nat.mod_eq_of_lt (finLabel C i.val).isLt

end
end A023393ActualUnifiedChart

namespace A023393ActualHighestRadial
open A023393PriorProjectionSmall A023393M5 A023393ActualOuterChain
open A023393HighestBoxTree A023393HighestIntegerEvaluator A023393HighestCornerBridge
open A023393HighestPersistentCuts A023393ClippedCorner A023393HighestPackedAtlas
open A023393UnifiedHighestAngular
noncomputable section

def radiusIndex (k : Nat) : Fin 8 := ⟨k%8,Nat.mod_lt _ (by decide)⟩

def scaled (r : Fin 14→ℝ) (k : Nat) : ℝ := (1000:ℝ)*r (innerIndex (radiusIndex k))

theorem scaled_sorted {r θ : Fin 14→ℝ} (P : Rays r θ) : sorted (scaled r) := by
  intro i j J L
  have I : i < 8 := L.trans_lt J
  have H : innerIndex (radiusIndex i) ≤ innerIndex (radiusIndex j) := by
    change i%8 ≤ j%8
    rw [Nat.mod_eq_of_lt I,Nat.mod_eq_of_lt J]
    exact L
  exact mul_le_mul_of_nonneg_left (P.ru H) (by norm_num)

theorem signed_two_low_squared {r θ : Fin 14→ℝ} (P : Rays r θ) :
    (4000000:ℝ) ≤ (scaled r 0)^2+(scaled r 1)^2 := by
  have h := P.pair 0 1 (by decide)
  unfold A023393PriorAngleTick6.D at h
  change (4000000:ℝ) ≤ (1000*r 0)^2+(1000*r 1)^2
  nlinarith only [h.1,h.2]

private theorem scaled_lo (n : Nat) (x : ℝ) : rad n≤ x ↔ (n:ℝ) ≤ 1000*x := by
  unfold rad
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1000),mul_comm x 1000]
private theorem scaled_hi (n : Nat) (x : ℝ) : x≤ rad n ↔ 1000*x ≤ (n:ℝ) := by
  unfold rad
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1000),mul_comm x 1000]

def RootRails (r : Fin 14→ℝ) : Prop :=
  ∀ j : Fin 8,rad (highestRoot.lo j.val) ≤ r (innerIndex j) ∧
    r (innerIndex j) ≤ rad (highestRoot.hi j.val)

theorem rails_from_physics {r θ : Fin 14→ℝ} (P : Rays r θ)
    (R₁ : rad 1414 ≤ r 1 ∧ r 1 ≤ rad 1960)
    (R₂ : rad 2193 ≤ r 2 ∧ r 2 ≤ rad 3030)
    (R₃ : rad 2635 ≤ r 3 ∧ r 3 ≤ rad 3087)
    (R₄ : rad 2828 ≤ r 4) (R₅ : rad 3113 ≤ r 5 ∧ r 5 ≤ rad 3181)
    (R₆ : rad 3793 ≤ r 6 ∧ r 6 ≤ rad 3796) (R₇ : r 7=rad 5013) :
    RootRails r := by
  intro j
  fin_cases j
  · change rad 1000 ≤ r 0 ∧ r 0 ≤ rad 1960
    have E : rad 1000=1 := by norm_num [rad]
    rw [E]
    exact ⟨P.unit 0,(P.ru (by decide : (0:Fin 14) ≤ 1)).trans R₁.2⟩
  · exact R₁
  · exact R₂
  · exact R₃
  · exact ⟨R₄,(P.ru (by decide : (4:Fin 14) ≤ 5)).trans R₅.2⟩
  · exact R₅
  · exact R₆
  · change rad 5013 ≤ r 7 ∧ r 7 ≤ rad 5013
    rw [R₇]
    exact ⟨le_rfl,le_rfl⟩

theorem root_scaled {r : Fin 14→ℝ} (H : RootRails r) : contains highestRoot (scaled r) := by
  intro i I
  let j : Fin 8 := ⟨i,I⟩
  have E : radiusIndex i=j := Fin.ext (Nat.mod_eq_of_lt I)
  unfold scaled
  rw [E]
  exact ⟨(scaled_lo _ _).mp (H j).1,(scaled_hi _ _).mp (H j).2⟩

theorem log_from_radial {B : RadialBox} {r : Fin 14→ℝ}
    (P : ∀ i < 8,0 < B.lo i ∧ B.lo i ≤ B.hi i)
    (H : ∀ j : Fin 8,rad (B.lo j.val) ≤ r (innerIndex j) ∧
      r (innerIndex j) ≤ rad (B.hi j.val)) :
    InBox (loLog B) (hiLog B) (smallLog r) := by
  intro j
  have U := radius_pos_of_box P j
  exact ⟨Real.log_le_log U.1 (H j).1,Real.log_le_log (U.1.trans_le (H j).1) (H j).2⟩

theorem terminal_literals : leafBoxes=boxBook := rfl

theorem cover_log_leaves {r θ : Fin 14→ℝ} (P : Rays r θ) (H : RootRails r) :
    ∃ l < 168,InBox (loLog (box l)) (hiLog (box l)) (smallLog r) := by
  obtain ⟨l,L,U⟩ := highest_box_cover (scaled_sorted P) (root_scaled H) (signed_two_low_squared P)
  rw [terminal_literals] at U
  refine ⟨l,L,log_from_radial (every_leaf_box_positive L) ?_⟩
  intro j
  have Q := U j.val j.isLt
  have E : radiusIndex j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  unfold scaled at Q
  rw [E] at Q
  exact ⟨(scaled_lo _ _).mpr Q.1,(scaled_hi _ _).mpr Q.2⟩

private theorem root_mask_same :
    ∀ j : Fin 8,highestRoot.lo j.val=(A023393PackedLowAtlas.B 2 0).lo j.val ∧
      highestRoot.hi j.val=(A023393PackedLowAtlas.B 2 0).hi j.val := by decide +kernel

private theorem root_mask_pos : ∀ j : Fin 8,
    0 < (A023393PackedLowAtlas.B 2 0).lo j.val ∧
    (A023393PackedLowAtlas.B 2 0).lo j.val ≤ (A023393PackedLowAtlas.B 2 0).hi j.val :=
  by decide +kernel

theorem root_mask_log {r : Fin 14→ℝ} (H : RootRails r) :
    InBox (loLog (A023393PackedLowAtlas.B 2 0)) (hiLog (A023393PackedLowAtlas.B 2 0)) (smallLog r) := by
  apply log_from_radial (fun i L => root_mask_pos ⟨i,L⟩)
  intro j
  have Q := H j
  rw [(root_mask_same j).1,(root_mask_same j).2] at Q
  exact Q

end
end A023393ActualHighestRadial

namespace A023393ActualUnifiedChart
open A023393SortedAtlas A023393OrdinaryShapeExtraction A023393ActualShapeAddress
open A023393PhysicalOrdinaryFrame A023393UniformRealWeightBridge A023393ActualOuterChain
open A023393PackedLowAtlas A023393UnifiedHighestAngular A023393PhysicalLowPlacement A023393LowChartPhysicalOrder
open A023393PriorProjectionSmall
noncomputable section

def actualGap (a b : Fin 5) (i : Nat) : Nat := if i=0 then a.val else b.val

private theorem catalogue_separated :
    ∀ (a b : Fin 5),(a.val,b.val)∈lowAtlas → a.val ≠ b.val := by decide +kernel

theorem placement_from_catalogue {t : Nat→ℝ} {θ : Fin 8→ℝ} {a b : Fin 5}
    (A : Gap (fun i : Fin 5 => t i.val) (θ 0) a)
    (B : Gap (fun i : Fin 5 => t i.val) (θ 1) b)
    (W : (a.val,b.val)∈lowAtlas) :
    ∃ k : Fin 12, Placement (A023393UnifiedHighestAngular.g k.val) t (lowPhase θ) := by
  have E : a.val ≠ b.val := catalogue_separated a b W
  have P : Placement (actualGap a b) t (lowPhase θ) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x X
      have H : x=0 ∨ x=1 := by omega
      rcases H with rfl|rfl
      · exact a.isLt
      · exact b.isLt
    · intro x y X Y N
      have H : x=0 ∨ x=1 := by omega
      have K : y=0 ∨ y=1 := by omega
      rcases H with rfl|rfl <;> rcases K with rfl|rfl
      · exact False.elim (N rfl)
      · exact E
      · exact E.symm
      · exact False.elim (N rfl)
    · intro x i X I T
      have H : x=0 ∨ x=1 := by omega
      rcases H with rfl|rfl
      · exact A.before ⟨i,I⟩ T
      · exact B.before ⟨i,I⟩ T
    · intro x i X I T
      have H : x=0 ∨ x=1 := by omega
      rcases H with rfl|rfl
      · exact (A.after ⟨i,I⟩ T).le
      · exact (B.after ⟨i,I⟩ T).le
  obtain ⟨i,I,T⟩ := List.getElem_of_mem W
  have J : i < 12 := by rw [atlas_counts.2.2.1] at I; exact I
  have G : A023393UnifiedHighestAngular.g i=actualGap a b := by
    funext x
    unfold A023393UnifiedHighestAngular.g actualGap
    simp only [getElem?_pos lowAtlas i I,T,Option.getD_some]
  exact ⟨⟨i,J⟩,G.symm ▸ P⟩

theorem physical_low_placement_from {r θ : Fin 14→ℝ} (P : Rays r θ) (zero : θ 6=0)
    {a : Fin 7→ℝ} (C : FourSlots a (θ ∘ A023393OrdinaryHighActualArcs.ordinaryIndex))
    (s : Fin 18) (E : (shapeAtlas[s.val]?.getD ([],[]))=(6::labelList C.order,0::slotList C.slots))
    (excludes : ∀ i j : Fin 5, ∀ f : Bool,
      (i.val,j.val)∉lowAtlas →
      (physicalWord s.val i.val j.val f).Nodup →
      (physicalWord s.val i.val j.val f).Pairwise (fun u v => projectPhase θ u ≤ projectPhase θ v) → False) :
    ∃ k : Fin 12,
      Placement (A023393UnifiedHighestAngular.g k.val)
        (phase (projectPhase θ) (finLabel C)) (lowPhase (projectPhase θ)) := by
  have O : Monotone (projectPhase θ ∘ chartRay s.val) := by
    intro i j H
    change projectPhase θ (chartRay s.val i) ≤ projectPhase θ (chartRay s.val j)
    rw [atlas_chart_ray C s E i,atlas_chart_ray C s E j]
    exact real_high_order P zero C _ _ i.isLt j.isLt H
  have Z : projectPhase θ (chartRay s.val 0)=θ 6 := by
    rw [atlas_chart_ray C s E 0]
    exact phase_original C 0
  have N₀ : projectPhase θ (chartRay s.val 0) ≤ projectPhase θ 0 := by
    rw [Z,zero]
    exact (P.angle 0).1
  have N₁ : projectPhase θ (chartRay s.val 0) ≤ projectPhase θ 1 := by
    rw [Z,zero]
    exact (P.angle 1).1
  obtain ⟨l,h,W,L,H⟩ := allowed_real_low_gaps s (projectPhase θ) O N₀ N₁ excludes
  have Q : projectPhase θ ∘ chartRay s.val =
      fun i : Fin 5 => phase (projectPhase θ) (finLabel C) i.val := by
    funext i
    change projectPhase θ (chartRay s.val i)=projectPhase θ (finLabel C i.val)
    rw [atlas_chart_ray C s E i]
  rw [Q] at L H
  exact placement_from_catalogue L H W

end
end A023393ActualUnifiedChart

namespace A023393ActualUnifiedChart
open A023393SortedAtlas A023393OrdinaryShapeExtraction A023393ActualShapeAddress
open A023393PhysicalOrdinaryFrame A023393UniformRealWeightBridge A023393ActualOuterChain
open A023393PackedLowAtlas A023393UnifiedHighestAngular A023393LowChartPhysicalOrder
open A023393ActualHighestRadial A023393PriorProjectionSmall
noncomputable section
theorem physical_low_placement {r θ : Fin 14→ℝ} (P : Rays r θ) (zero : θ 6=0)
    {a : Fin 7→ℝ} (C : FourSlots a (θ ∘ A023393OrdinaryHighActualArcs.ordinaryIndex))
    (s : Fin 18) (E : (shapeAtlas[s.val]?.getD ([],[]))=(6::labelList C.order,0::slotList C.slots))
    (S : A023393HighPhysicalWeights.SignedRays (smallLog r) (projectPhase θ))
    (R : RootRails r) :
    ∃ k : Fin 12,
      Placement (A023393UnifiedHighestAngular.g k.val)
        (phase (projectPhase θ) (finLabel C)) (lowPhase (projectPhase θ)) := by
  exact physical_low_placement_from P zero C s E
    (fun i j f bad nd ord =>
      highest_forbidden_gap s.isLt i.isLt j.isLt f bad (root_mask_log R) S nd ord)

end
end A023393ActualUnifiedChart

namespace A023393CompleteHighestSlice
open A023393PriorProjectionSmall A023393M5 A023393CertifiedHighAngles
open A023393ActualOuterChain A023393HighestPrefixRails A023393R2PhysicalChart
open A023393OrdinaryHighActualArcs A023393OrdinaryShapeExtraction A023393PhysicalOrdinaryFrame
open A023393UniformRealWeightBridge A023393ActualShapeAddress A023393ActualUnifiedChart
open A023393ActualHighestRadial A023393HighestPackedAtlas A023393UnifiedHighestAngular
noncomputable section

/-- The physical highest radial subband. There are no assumed cut
locations, catalogue rows, box assignments or angular weights. -/
theorem physical_highest_slice {r θ : Fin 14→ℝ} (P : Rays r θ)
    (outerRadius : ∀ i : Fin 14,7 ≤ i → r i=rad 5013)
    (R₆ : rad 3793 ≤ r 6 ∧ r 6 ≤ rad 3796) : False := by
  let b : Fin 3 := 2
  have B₆ : rad (bandLo b) ≤ r 6 ∧ r 6 ≤ rad (bandHi b) := R₆
  have PFX := A023393PriorLowSeven.prefix_lower_normalized P
  let φ₀ := θrotate θ
  have P₀ : Rays r φ₀ := rotate_rays P
  have Z₀ : φ₀ 6=0 := A023393ProjectiveNormalize.rotate_anchor (θ 6)
  have U₅ : r 5 ≤ rad (radius5Cap b) :=
    (fifth_radius_cap P₀ outerRadius Z₀ b B₆ PFX.2.2).le
  have U₁ : r 1 ≤ rad 1960 := (first_low_upper P₀ b B₆ U₅).le
  have L₂ : rad 2193 ≤ r 2 := (second_index_lower P₀ b U₁ PFX.1 U₅ B₆.2).le
  have L₃ : rad 2635 ≤ r 3 := third_index_tight P₀ U₁ L₂
  have U₅' : r 5 ≤ rad 3181 := U₅
  have U₅b : r 5 ≤ rad 3195 := U₅'.trans (by norm_num [rad])
  obtain ⟨φ,A,Z,Rfl⟩ := normalize_ordinaries P L₂ U₅b R₆.2
  obtain ⟨e,S,F⟩ := sorted_phase_chain A outerRadius Z b B₆
  have Hmark : tick 114006 ≤ tick (A023393SaturatedFrameRails.marks b) := tick_mono (by decide +kernel)
  obtain ⟨C⟩ := find_slots A Z S F Hmark L₂ U₅b R₆.2
  let out := outIndex e
  have T := frame_on_true_cuts A Z e F C
  have O : ∀ i ≤ 6,7 ≤ out i := fun i _ => out_saturated e i
  have UP := global_neighbor_upper A outerRadius C out T O b L₂ U₅ B₆
  have ISO := marked_radius_isolated A outerRadius C out T O b L₂ U₅ PFX.2.2 B₆
  obtain ⟨s,SH⟩ := exact_shape_address C (reflected_order C Rfl) ISO
  have R₂ : rad 2193 ≤ r 2 ∧ r 2 ≤ rad 3030 := ⟨L₂,UP.1.le⟩
  have R₃ : rad 2635 ≤ r 3 ∧ r 3 ≤ rad 3087 := ⟨L₃,UP.2.le⟩
  have Rails : RootRails r := rails_from_physics A ⟨first_low_lower A,U₁⟩ R₂ R₃
    PFX.2.1 ⟨PFX.2.2,U₅'⟩ R₆ (outerRadius 7 le_rfl)
  have Sgn := all_cuts_signed A outerRadius e
  obtain ⟨k,LP⟩ := physical_low_placement A Z C s SH Sgn.base Rails
  obtain ⟨l,hl,Y⟩ := cover_log_leaves A Rails
  have TF := frame_for_refiber A Z e F C
  have BPos := every_leaf_box_positive hl
  have WF := window_flat trig_ok BPos Y
  have WC := window_corner trig_ok BPos Y
  have NR : ∀ i < 5,finLabel C i ≠ 7 := fun _ I => no_reserved_label C I
  have ND : ∀ i j,i < 5 → j < 5 → i ≠ j → finLabel C i ≠ finLabel C j :=
    fun _ _ I J D => high_label_distinct C I J D
  have LO : ∀ i a,i < 5 → a < 2 → finLabel C i ≠ lowIndex a :=
    fun _ _ I J => high_low_distinct C I J
  have CA := real_core_uniform Sgn WF TF rfl NR ND (real_high_order A Z C)
  have CB := real_core_uniform Sgn WC TF rfl NR ND (real_high_order A Z C)
  have LA := real_low_uniform Sgn.base WF LP LO
  have LB := real_low_uniform Sgn.base WC LP LO
  have Lmatch := atlas_high_labels C s SH
  have Smatch := atlas_slots C s SH
  apply all_leaf_angular_obstruction hl s.isLt k.isLt Y
    (phase (projectPhase φ) (finLabel C)) (lowPhase (projectPhase φ))
  · rw [Lmatch,Smatch]
    exact CA
  · rw [Lmatch]
    exact LA
  · rw [Lmatch,Smatch]
    exact CB
  · rw [Lmatch]
    exact LB

end
end A023393CompleteHighestSlice

/-- Exact registered upper subband; no analytic or numerical obligation is assumed. -/
theorem OMA.solution : OMA.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1.H3 := by
  intro r θ hm hu ho ht hd hr
  let P : A023393PriorProjectionSmall.Rays r θ := ⟨hm, hu, ht, hd⟩
  exact A023393CompleteHighestSlice.physical_highest_slice P ho ⟨hr.1,hr.2.le⟩
