import OMAReductions.R_oeis_a023393_R1_H2_R2_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Fin.Rev
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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
    (hd : ∀ i j, i≠j → θ i ≤ θ j →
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
    (hθ : ∀ i, 0≤ θ i ∧ θ i≤ Real.pi) (i j : Fin 14) (hij : i ≤ j)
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
    (hθ : ∀ i, 0≤ θ i ∧ θ i≤ Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (i j : Fin 14) (hij : i≠j) (hijθ : θ i ≤ θ j) :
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


namespace A023393M5
noncomputable section
open scoped BigOperators
open A023393AngleTick6

def insideIndex {m : ℕ} (start : ℕ) (hb : start+m+2 ≤ 14) (i : Fin (m+2)) : Fin 14 :=
  ⟨start+i.val,by have hi := i.isLt; omega⟩

theorem insideIndex_inj {m start : ℕ} (h : start+m+2 ≤ 14) :
    Function.Injective (insideIndex start h) := by
  intro i j he
  apply Fin.ext
  have hh := congrArg Fin.val he
  change start+i.val = start+j.val at hh
  omega

def uVal (U : List ℤ) {n : ℕ} (i : Fin n) : ℤ := U[i.val]?.getD 0

def zScale (z : ℤ) : ℝ := (z : ℝ)*(Real.pi/1000000)

theorem zScale_add (x y : ℤ) : zScale (x+y) = zScale x+zScale y := by
  unfold zScale
  push_cast
  ring

theorem scaled_sum {n : ℕ} (f : Fin n → ℤ) : (∑ i, zScale (f i)) = zScale (∑ i, f i) := by
  unfold zScale
  rw [← Finset.sum_mul, Int.cast_sum]

theorem assignment_no {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T = true) (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤ θ i ∧ θ i≤ Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (start n : ℕ) (hidx : start+n+2 ≤ 14) (U V : List ℤ)
    (hW : ∀ i j : Fin (n+2), i≠j →
      uVal U i+uVal V j ≤ (w T B (insideIndex start hidx i) (insideIndex start hidx j) : ℤ))
    (hpos : (1000000:ℤ) < (∑ i : Fin (n+2), uVal U i) + (∑ i : Fin (n+2), uVal V i)) :
    False := by
  let f := insideIndex start hidx
  have hf : Function.Injective f := insideIndex_inj hidx
  let W (i j : Fin (n+2)) := w T B (f i) (f j)
  have hsymm (i j : Fin (n+2)) (hij : i ≠ j) : W i j = W j i := by
    have hne := fun h => hij (hf h)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [W,w,h.le,not_le.mpr h]
    · simp [W,w,h.le,not_le.mpr h]
  have hsc (i j : Fin (n+2)) (hij : i≠j) :
      zScale (uVal U i) + zScale (uVal V j) ≤ (W i j : ℝ)*Real.pi/1000000 := by
    rw [← zScale_add]
    have hh : (↑(uVal U i+uVal V j):ℝ) ≤ (W i j:ℝ) := by exact_mod_cast hW i j hij
    have hmp := mul_le_mul_of_nonneg_right hh
      (div_nonneg Real.pi_pos.le (by norm_num : (0:ℝ) ≤ 1000000))
    unfold zScale
    calc
      _ ≤ (W i j:ℝ)*(Real.pi/1000000) := hmp
      _ = _ := by ring
  have hd := A023393Assignment.circular_assignment (fun i : Fin (n+2) => θ (f i)) Real.pi
    (fun i => zScale (uVal U i)) (fun i => zScale (uVal V i)) (by
      intro i j hij hmo
      have hne := fun h => hij (hf h)
      have hv := w_valid hT hB hR hm hθ hD (f i) (f j) hne hmo
      change (W i j:ℝ)*Real.pi/1000000 ≤ _ ∧ _ at hv
      refine ⟨(hsc i j hij).trans hv.1,?_⟩
      have hs := hsc j i hij.symm
      rw [hsymm j i hij.symm] at hs
      linarith only [hv.2,hs])
  rw [scaled_sum, scaled_sum, ← zScale_add] at hd
  have hr : (1000000:ℝ) < (↑((∑ i : Fin (n+2), uVal U i) + (∑ i : Fin (n+2), uVal V i)):ℝ) :=
    by exact_mod_cast hpos
  have hh := mul_lt_mul_of_pos_right hr
    (div_pos Real.pi_pos (by norm_num : (0:ℝ) < 1000000))
  unfold zScale at hd
  linarith only [hd,hh]

theorem opposite_radial_no {B : Box} {r θ : Fin 14 → ℝ}
    (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hsmall : (B.H 0)^2 + (B.H 1)^2 < 4000000) :
    False := by
  have hg := hD 0 1 (by decide)
  have hc : ((B.H 0:ℝ)^2+(B.H 1:ℝ)^2) < (4000000:ℝ) := by exact_mod_cast hsmall
  have ha : 0 ≤ r 0 := (by norm_num : (0:ℝ) ≤ 1).trans (hR 0)
  have hb : 0 ≤ r 1 := (by norm_num : (0:ℝ) ≤ 1).trans (hR 1)
  have h0 := (hB 0).2
  have h1 := (hB 1).2
  have hh0 := mul_nonneg (sub_nonneg.mpr h0)
    (add_nonneg (ha.trans h0) ha)
  have hh1 := mul_nonneg (sub_nonneg.mpr h1)
    (add_nonneg (hb.trans h1) hb)
  have hsum := add_le_add hg.1 hg.2
  unfold D at hsum
  unfold rad at h0 h1 hh0 hh1
  nlinarith only [hh0,hh1,hc,hsum]

inductive Tree where
  | radial
  | assign (start n : ℕ) (u v : List ℤ)
  | split (index : Fin 14) (pivot : ℕ) (left right : Tree)

def check (T : TickTable) (B : Box) : Tree → Bool
  | .radial => decide ((B.H 0)^2+(B.H 1)^2 < 4000000)
  | .assign start n u v =>
    if h : start+n+2 ≤ 14 then
      decide (∀ i j : Fin (n+2),
        i≠j → uVal u i+uVal v j ≤ (w T B (insideIndex start h i) (insideIndex start h j):ℤ)) &&
      decide ((1000000:ℤ) < (∑ i : Fin (n+2), uVal u i) + (∑ i : Fin (n+2), uVal v i))
    else false
  | .split i p l r => check T (goLeft B i p) l && check T (goRight B i p) r

theorem certificate_sound (T : TickTable) (t : Tree) (hT : tableOK T = true)
    (r θ : Fin 14 → ℝ) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤ θ i ∧ θ i≤ Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) :
    ∀ B, B.Holds r → check T B t = true → False := by
  induction t with
  | radial =>
    intro B hB hC
    exact opposite_radial_no hB hR hD (of_decide_eq_true hC)
  | assign start n u v =>
    intro B hB hC
    by_cases h : start+n+2≤14
    · rw [check,dif_pos h,Bool.and_eq_true] at hC
      exact assignment_no hT hB hR hm hθ hD start n h u v
        (of_decide_eq_true hC.1) (of_decide_eq_true hC.2)
    · simp only [check,dif_neg h,Bool.false_eq_true] at hC
  | split i p l q hl hq =>
    intro B hB hC
    have hc' : check T (goLeft B i p) l = true ∧ check T (goRight B i p) q = true := by
      simpa only [check,Bool.and_eq_true] using hC
    rcases le_total (r i) (rad p) with h | h
    · exact hl _ (left_holds hB hm i p h) hc'.1
    · exact hq _ (right_holds hB hm i p h) hc'.2


end
end A023393M5

namespace A023393Joint
open A023393AngleTick6

noncomputable def q (a b : ℝ) : ℝ := (a^2+b^2-4)/(2*a*b)

theorem mix_pos {l h u v : ℝ} (hl : 0 < l) (hh : 0 < h) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hvsum : u+v=1) : 0 < u*l+v*h := by
  rcases eq_or_lt_of_le hu with he | hp
  · have hv' : v = 1 := by linarith only [he,hvsum]
    rw [← he,hv']
    simpa using hh
  · exact add_pos_of_pos_of_nonneg (mul_pos hp hl) (mul_nonneg hv hh.le)

theorem reciprocal_jensen {l h u v : ℝ} (hl : 0 < l) (hh : 0 < h)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) :
    1/(u*l+v*h) ≤ u/l+v/h := by
  apply (div_le_iff₀ (mix_pos hl hh hu hv hs)).2
  have hE : (u/l+v/h)*(u*l+v*h) = (u+v)^2+u*v*((h-l)^2)/(l*h) := by
    field_simp [hl.ne',hh.ne']
    ring
  rw [hE,hs]
  have hn : 0 ≤ u*v*((h-l)^2)/(l*h) :=
    div_nonneg (mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)) (mul_nonneg hl.le hh.le)
  nlinarith only [hn]

theorem q_decomp {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    q a b = a/(2*b) + ((b^2-4)/(2*b))*(1/a) := by
  unfold q
  field_simp [ha,hb]
  ring

theorem q_jensen {l h H u v : ℝ} (hl : 0 < l) (hh : 0 < h) (hH : 2≤ H)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) :
    q (u*l+v*h) H ≤ u*q l H+v*q h H := by
  have hb : 0 < H := (by norm_num : (0:ℝ)<2).trans_le hH
  rw [q_decomp (mix_pos hl hh hu hv hs).ne' hb.ne',
      q_decomp hl.ne' hb.ne',q_decomp hh.ne' hb.ne']
  have hc : 0 ≤ (H^2-4)/(2*H) := div_nonneg (by nlinarith only [hH]) (by positivity)
  have hr := mul_le_mul_of_nonneg_left (reciprocal_jensen hl hh hu hv hs) hc
  have he : u/l + v/h = u*(1/l)+v*(1/h) := by ring
  rw [he] at hr
  have hlin : (u*l+v*h)/(2*H) = u*(l/(2*H))+v*(h/(2*H)) := by ring
  rw [hlin]
  nlinarith only [hr]

theorem q_le_cos_from_chord {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : D a b (Real.cos t)≤4) : q a b ≤ Real.cos t := by
  apply (div_le_iff₀ (by positivity : 0 < 2*a*b)).2
  unfold D at h
  nlinarith only [h]

theorem cos_le_q_from_chord {a b H δ : ℝ} (ha : 0 < a) (hab : a≤ b) (hH : b≤ H)
    (hd : 4≤ D a b (Real.cos δ)) : Real.cos δ≤ q a H := by
  have hh := hd.trans (increase_larger ha.le hab hH (Real.cos_le_one δ))
  change Real.cos δ ≤ (a^2+H^2-4)/(2*a*H)
  apply (le_div_iff₀ (by have hp := ha.trans_le (hab.trans hH); positivity : 0 < 2*a*H)).2
  unfold D at hh
  nlinarith only [hh]

/-- A fixed affine interpolation in the radius gives an affine lower bound on a directed angle gap. -/
theorem affine_gap {l h b H δ x y u v : ℝ} (hl : 0 < l) (hh : 0 < h) (hH : 2≤ H)
    (hu : 0≤ u) (hv : 0≤ v) (hs : u+v=1) (hab : u*l+v*h≤ b) (hbH : b≤ H)
    (hx : x ∈ Set.Icc (0:ℝ) (Real.pi/2)) (hy : y ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (hδ : δ ∈ Set.Icc (0:ℝ) Real.pi)
    (h0 : D l H (Real.cos x)≤4) (h1 : D h H (Real.cos y)≤4)
    (hD : 4≤ D (u*l+v*h) b (Real.cos δ)) : u*x+v*y≤ δ := by
  have ha := mix_pos hl hh hu hv hs
  have hb : 0 < H := (by norm_num : (0:ℝ)<2).trans_le hH
  have hsC := strictConcaveOn_cos_Icc.concaveOn.2
    (show x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hx.1,hx.2⟩)
    (show y ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hy.1,hy.2⟩) hu hv hs
  have hs' : u*Real.cos x+v*Real.cos y ≤ Real.cos (u*x+v*y) := by
    simpa only [smul_eq_mul] using hsC
  have hQ : Real.cos δ ≤ Real.cos (u*x+v*y) := calc
    _ ≤ q (u*l+v*h) H := cos_le_q_from_chord ha hab hbH hD
    _ ≤ _ := q_jensen hl hh hH hu hv hs
    _ ≤ u*Real.cos x+v*Real.cos y := add_le_add
      (mul_le_mul_of_nonneg_left (q_le_cos_from_chord hl hb h0) hu)
      (mul_le_mul_of_nonneg_left (q_le_cos_from_chord hh hb h1) hv)
    _ ≤ _ := hs'
  by_contra! hbad
  have hxU := mul_nonneg hu (sub_nonneg.mpr hx.2)
  have hyU := mul_nonneg hv (sub_nonneg.mpr hy.2)
  have hE : u*(Real.pi/2)+v*(Real.pi/2)=Real.pi/2 := by
    calc
      _ = (u+v)*(Real.pi/2) := by ring
      _ = _ := by rw [hs,one_mul]
  have hC : u*x+v*y≤ Real.pi := by linarith only [hxU,hyU,hE,Real.pi_pos]
  exact (not_lt_of_ge hQ) (Real.cos_lt_cos_of_nonneg_of_le_pi hδ.1 hC hbad)

theorem two_neighbors_shared_radius {l h b c H J δ ε x₀ x₁ y₀ y₁ u v : ℝ}
    (hl : 0 < l) (hh : 0 < h) (hH : 2≤ H) (hJ : 2≤ J)
    (hu : 0≤ u) (hv : 0≤ v) (hs : u+v=1)
    (hab : u*l+v*h≤ b) (hac : u*l+v*h≤ c) (hb : b≤ H) (hc : c≤ J)
    (hx₀ : x₀ ∈ Set.Icc (0:ℝ) (Real.pi/2)) (hx₁ : x₁ ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (hy₀ : y₀ ∈ Set.Icc (0:ℝ) (Real.pi/2)) (hy₁ : y₁ ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (hδ : δ ∈ Set.Icc (0:ℝ) Real.pi) (hε : ε ∈ Set.Icc (0:ℝ) Real.pi)
    (h0 : D l H (Real.cos x₀)≤4) (h1 : D h H (Real.cos x₁)≤4)
    (h2 : D l J (Real.cos y₀)≤4) (h3 : D h J (Real.cos y₁)≤4)
    (hg : 4≤ D (u*l+v*h) b (Real.cos δ)) (hq : 4≤ D (u*l+v*h) c (Real.cos ε)) :
    min (x₀+y₀) (x₁+y₁) ≤ δ+ε := by
  have x := affine_gap hl hh hH hu hv hs hab hb hx₀ hx₁ hδ h0 h1 hg
  have y := affine_gap hl hh hJ hu hv hs hac hc hy₀ hy₁ hε h2 h3 hq
  have hL := mul_le_mul_of_nonneg_left (min_le_left (x₀+y₀) (x₁+y₁)) hu
  have hR := mul_le_mul_of_nonneg_left (min_le_right (x₀+y₀) (x₁+y₁)) hv
  have he : u * min (x₀+y₀) (x₁+y₁) + v * min (x₀+y₀) (x₁+y₁) =
      min (x₀+y₀) (x₁+y₁) := by
    rw [← add_mul,hs,one_mul]
  nlinarith only [x,y,hL,hR,he]

end A023393Joint

namespace A023393Joint
open A023393AngleTick6 A023393M5

def jointExampleTable : TickTable :=
  .node ⟨3430,3615,182505⟩
    (.node ⟨3120,5013,52003⟩ (.node ⟨3120,3615,186310⟩ .empty .empty) .empty)
    (.node ⟨3430,5013,94172⟩ .empty .empty)

theorem jointExample_checked : tableOK jointExampleTable = true := by decide

noncomputable def tick (k : ℕ) : ℝ := (k:ℝ)*Real.pi/1000000
theorem half_tick {k : ℕ} (hk : k≤500000) : tick k ∈ Set.Icc (0:ℝ) (Real.pi/2) := by
  have hK : (k:ℝ) ≤ 500000 := by exact_mod_cast hk
  constructor
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  · unfold tick
    nlinarith only [mul_nonneg (sub_nonneg.mpr hK) Real.pi_pos.le]

theorem ticket {T : TickTable} {a b k : ℕ} (hT : tableOK T = true)
    (hk : 0 < k) (hp : k ≤ look T a b) :
    D (rad a) (rad b) (Real.cos (tick k))≤4 := by
  have hs := (read_bound hT hk hp).2
  have hγ := tick_cosine k
  have h0 : 0 ≤ rad a := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have h1 : 0 ≤ rad b := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hc := mul_nonneg (mul_nonneg h0 h1) (sub_nonneg.mpr hγ)
  unfold D tick at *
  nlinarith only [hs,hc]

theorem joint_example_bridge {a b c δ ε : ℝ}
    (ha : rad 3120≤ a ∧ a≤ rad 3430)
    (hab : a≤ b) (hac : a≤ c) (hb : b≤ rad 3615) (hc : c≤ rad 5013)
    (hδ : δ ∈ Set.Icc (0:ℝ) Real.pi) (hε : ε ∈ Set.Icc (0:ℝ) Real.pi)
    (hx : 4≤ D a b (Real.cos δ)) (hy : 4≤ D a c (Real.cos ε)) :
    tick 238313 ≤ δ+ε := by
  let v := (a-(3.12:ℝ))/(0.31:ℝ)
  let u := 1-v
  have ha' : (3.12:ℝ)≤ a ∧ a≤(3.43:ℝ) := by norm_num [rad] at ha ⊢; exact ha
  have hv : 0≤ v := div_nonneg (sub_nonneg.mpr ha'.1) (by norm_num)
  have hu : 0≤ u := by
    exact sub_nonneg.mpr ((div_le_one₀ (by norm_num : (0:ℝ) < 0.31)).mpr (by linarith only [ha'.2]))
  have hs : u+v=1 := by dsimp only [u]; ring
  have mix : u*rad 3120+v*rad 3430=a := by
    dsimp only [u,v]
    norm_num [rad]
    ring
  have hR := two_neighbors_shared_radius (l:=rad 3120) (h:=rad 3430) (H:=rad 3615) (J:=rad 5013)
    (x₀:=tick 186310) (x₁:=tick 182505) (y₀:=tick 52003) (y₁:=tick 94172) (u:=u) (v:=v)
    (by norm_num [rad]) (by norm_num [rad]) (by norm_num [rad]) (by norm_num [rad])
    hu hv hs (by rwa [mix]) (by rwa [mix]) hb hc
    (half_tick (by decide)) (half_tick (by decide)) (half_tick (by decide)) (half_tick (by decide)) hδ hε
    (ticket jointExample_checked (by decide) (by decide))
    (ticket jointExample_checked (by decide) (by decide))
    (ticket jointExample_checked (by decide) (by decide))
    (ticket jointExample_checked (by decide) (by decide))
    (by rwa [mix]) (by rwa [mix])
  apply le_trans _ hR
  apply le_min
  · norm_num [tick]
    ring_nf
    norm_num
  · unfold tick
    norm_num
    nlinarith only [Real.pi_pos]

theorem joint_example_beats_separable :
    tick 182505 + tick 52003 < tick 238313 := by
  unfold tick
  norm_num
  nlinarith only [Real.pi_pos]

end A023393Joint

namespace A023393Joint
open A023393AngleTick6

theorem interval_mix {l h x : ℝ} (hx : l≤ x ∧ x≤ h) :
    ∃ u v : ℝ, 0≤ u ∧ 0≤ v ∧ u+v=1 ∧ u*l+v*h=x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with hE | hE
  · have he : x=l := le_antisymm (hx.2.trans_eq hE.symm) hx.1
    refine ⟨1,0,by norm_num,by norm_num,by norm_num,?_⟩
    simp [he]
  · let v := (x-l)/(h-l)
    have hp : 0 < h-l := sub_pos.mpr hE
    have hv : 0≤ v := div_nonneg (sub_nonneg.mpr hx.1) hp.le
    have hu : 0≤1-v := sub_nonneg.mpr ((div_le_one₀ hp).mpr (sub_le_sub_right hx.2 l))
    refine ⟨1-v,v,hu,hv,by ring,?_⟩
    have hh : v*(h-l)=x-l := div_mul_cancel₀ _ hp.ne'
    calc
      _ = l+v*(h-l) := by ring
      _ = x := by rw [hh]; ring

theorem q_swap (a b : ℝ) : q a b=q b a := by
  unfold q
  rw [show a^2+b^2-4=b^2+a^2-4 by ring,show 2*a*b=2*b*a by ring]

theorem q_other_radius {a L H b g : ℝ}
    (ha : 2≤ a) (hL : 0< L) (hH : 0< H) (hb : L≤ b ∧ b≤ H)
    (h0 : q a L≤ g) (h1 : q a H≤ g) : q a b≤ g := by
  obtain ⟨u,v,hu,hv,hs,hm⟩ := interval_mix hb
  rw [q_swap a b,← hm]
  calc
    _ ≤ u*q L a+v*q H a := q_jensen hL hH ha hu hv hs
    _ = u*q a L+v*q a H := by rw [q_swap L a,q_swap H a]
    _ ≤ u*g+v*g := add_le_add (mul_le_mul_of_nonneg_left h0 hu) (mul_le_mul_of_nonneg_left h1 hv)
    _ = g := by rw [← add_mul,hs,one_mul]

/-- Unlike affine_gap, no hypothesis compares the two actual radii. -/
theorem affine_gap_unordered {l h L H b δ x y u v : ℝ}
    (hl : 2≤ l) (hh : 2≤ h) (hL2 : 2≤ L) (hH : 0< H) (hb : L≤ b ∧ b≤ H)
    (hu : 0≤ u) (hv : 0≤ v) (hs : u+v=1)
    (hx : x ∈ Set.Icc (0:ℝ) (Real.pi/2)) (hy : y ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (hδ : 0≤ δ)
    (h00 : D l L (Real.cos x)≤4) (h01 : D l H (Real.cos x)≤4)
    (h10 : D h L (Real.cos y)≤4) (h11 : D h H (Real.cos y)≤4)
    (hD : 4≤ D (u*l+v*h) b (Real.cos δ)) : u*x+v*y≤ δ := by
  have hL : 0< L := (by norm_num : (0:ℝ)<2).trans_le hL2
  have hl0 : 0 < l := (by norm_num : (0:ℝ)<2).trans_le hl
  have hh0 : 0 < h := (by norm_num : (0:ℝ)<2).trans_le hh
  have hb0 : 0 < b := hL.trans_le hb.1
  have hmix := mix_pos hl0 hh0 hu hv hs
  have hcos : Real.cos δ ≤ q (u*l+v*h) b := by
    unfold q
    apply (le_div_iff₀ (by positivity : 0 < 2*(u*l+v*h)*b)).2
    unfold D at hD
    nlinarith only [hD]
  have hr : 2≤ b := hL2.trans hb.1
  have hx' := q_other_radius hl hL hH hb (q_le_cos_from_chord hl0 hL h00) (q_le_cos_from_chord hl0 hH h01)
  have hy' := q_other_radius hh hL hH hb (q_le_cos_from_chord hh0 hL h10) (q_le_cos_from_chord hh0 hH h11)
  have hsC := strictConcaveOn_cos_Icc.concaveOn.2
    (show x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hx.1,hx.2⟩)
    (show y ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hy.1,hy.2⟩) hu hv hs
  have hs' : u*Real.cos x+v*Real.cos y ≤ Real.cos (u*x+v*y) := by
    simpa only [smul_eq_mul] using hsC
  have hQ : Real.cos δ ≤ Real.cos (u*x+v*y) := calc
    _ ≤ q (u*l+v*h) b := hcos
    _ ≤ _ := q_jensen hl0 hh0 hr hu hv hs
    _ ≤ u*Real.cos x+v*Real.cos y := add_le_add
      (mul_le_mul_of_nonneg_left hx' hu)
      (mul_le_mul_of_nonneg_left hy' hv)
    _ ≤ _ := hs'
  by_contra! hbad
  have hxU := mul_nonneg hu (sub_nonneg.mpr hx.2)
  have hyU := mul_nonneg hv (sub_nonneg.mpr hy.2)
  have hE : u*(Real.pi/2)+v*(Real.pi/2)=Real.pi/2 := by
    calc
      _ = (u+v)*(Real.pi/2) := by ring
      _ = _ := by rw [hs,one_mul]
  have hC : u*x+v*y≤ Real.pi := by linarith only [hxU,hyU,hE,Real.pi_pos]
  exact (not_lt_of_ge hQ) (Real.cos_lt_cos_of_nonneg_of_le_pi hδ hC hbad)

end A023393Joint

namespace A023393Monge
noncomputable section
open A023393Joint

def phi (u : ℝ) : ℝ := u/Real.sqrt (1-u^2)
def U (a b : ℝ) : ℝ := (b^2-a^2-4)/(4*a)
def angle (a b : ℝ) : ℝ := Real.arccos (q a b)

theorem pos_radical {u : ℝ} (h0 : -1< u) (h1 : u<1) : 0 < 1-u^2 := by
  have hm := mul_pos (sub_pos.mpr h1) (show 0 < 1+u by linarith only [h0])
  nlinarith only [hm]

theorem phi_nonneg_monotone {a b : ℝ} (ha : 0≤ a) (h : a≤ b) (hb : b<1) :
    phi a≤ phi b := by
  have hb0 := ha.trans h
  have ht : a^2≤ b^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hb0 ha)]
  have hp : 0< Real.sqrt (1-b^2) := Real.sqrt_pos.2 (pos_radical (by linarith only [hb0]) hb)
  unfold phi
  calc
    _ ≤ a/Real.sqrt (1-b^2) := div_le_div_of_nonneg_left ha hp (Real.sqrt_le_sqrt (by linarith only [ht]))
    _ ≤ _ := div_le_div_of_nonneg_right h hp.le

theorem phi_odd (x : ℝ) : phi (-x) = -phi x := by
  simp [phi,neg_div]

theorem phi_mono {a b : ℝ} (ha : -1< a) (hab : a≤ b) (hb : b<1) : phi a≤ phi b := by
  by_cases hz : 0≤ a
  · exact phi_nonneg_monotone hz hab hb
  · by_cases hw : b≤0
    · have hh := phi_nonneg_monotone (neg_nonneg.mpr hw) (neg_le_neg hab) (by linarith only [ha])
      rw [phi_odd,phi_odd] at hh
      linarith only [hh]
    · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) (Real.sqrt_nonneg _)).trans
        (div_nonneg (le_of_not_ge hw) (Real.sqrt_nonneg _))

theorem q_domain {a b : ℝ} (ha : 0< a) (hb : 0< b) (hs : 2< a+b)
    (h₁ : a-b<2) (h₂ : b-a<2) : -1< q a b ∧ q a b<1 := by
  have hh : 0 < 2*a*b := by positivity
  unfold q
  constructor
  · apply (lt_div_iff₀ hh).2
    have hd := mul_pos (sub_pos.mpr hs) (show 0< a+b+2 by positivity)
    nlinarith only [hd]
  · apply (div_lt_iff₀ hh).2
    have hd := mul_pos (sub_pos.mpr h₁) (show 0<2+(a-b) by linarith only [h₂])
    nlinarith only [hd]

theorem U_domain {a b : ℝ} (ha : 0< a) (hb : 0< b) (hs : 2< a+b)
    (h₁ : a-b<2) (h₂ : b-a<2) : -1< U a b ∧ U a b<1 := by
  have hh : 0 < 4*a := by positivity
  unfold U
  constructor
  · apply (lt_div_iff₀ hh).2
    have hp := mul_pos (show 0< b+(a-2) by linarith only [hs])
      (show 0< b-(a-2) by linarith only [h₁])
    nlinarith only [hp]
  · apply (div_lt_iff₀ hh).2
    have hp := mul_pos (show 0<(a+2)+b by positivity)
      (show 0<(a+2)-b by linarith only [h₂])
    nlinarith only [hp]

theorem q_hasDerivAt (a b : ℝ) (ha : 0< a) (hb : 0< b) :
    HasDerivAt (fun x => q x b) ((a^2+4-b^2)/(2*a^2*b)) a := by
  have hN : HasDerivAt (fun x : ℝ => x^2+b^2-4) (2*a) a := by
    simpa [id,Pi.pow_apply] using (((hasDerivAt_id a).pow 2).add_const (b^2)).sub_const 4
  have hD : HasDerivAt (fun x : ℝ => 2*x*b) (2*b) a := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id a).const_mul 2).mul_const b
  have he : ((2*a)*(2*a*b)-(a^2+b^2-4)*(2*b))/(2*a*b)^2 =
      (a^2+4-b^2)/(2*a^2*b) := by
    field_simp [ha.ne',hb.ne']
    ring
  have h := hN.div hD (by change 2*a*b≠0; positivity)
  change HasDerivAt _ (((2*a)*(2*a*b)-(a^2+b^2-4)*(2*b))/(2*a*b)^2) a at h
  rw [he] at h
  exact h

theorem deriv_angle {a b : ℝ} (ha : 0< a) (hb : 0< b) (hs : 2< a+b)
    (h₁ : a-b<2) (h₂ : b-a<2) :
    HasDerivAt (fun x => angle x b) (phi (U a b)/a) a := by
  have hq := q_domain ha hb hs h₁ h₂
  have hu := U_domain ha hb hs h₁ h₂
  have hroot : Real.sqrt (1-(q a b)^2) = (2/b)*Real.sqrt (1-(U a b)^2) := by
    have he : 1-(q a b)^2 = ((2/b)^2)*(1-(U a b)^2) := by
      unfold q U
      field_simp [ha.ne',hb.ne']
      ring
    rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,
      abs_of_nonneg (div_nonneg (by norm_num) hb.le)]
  have hp : Real.sqrt (1-(U a b)^2) ≠ 0 :=
    (Real.sqrt_pos.2 (pos_radical hu.1 hu.2)).ne'
  have hr := (Real.hasDerivAt_arccos hq.1.ne' hq.2.ne).comp a (q_hasDerivAt a b ha hb)
  have he : (-(1 / Real.sqrt (1-(q a b)^2)))*((a^2+4-b^2)/(2*a^2*b)) = phi (U a b)/a := by
    rw [hroot]
    unfold phi U
    field_simp [ha.ne',hb.ne',hp]
    ring
  rw [he] at hr
  exact hr

theorem derby_monotone {a b c : ℝ} (ha : 0< a) (hb : 0< b) (hbc : b≤ c)
    (hbs : 2< a+b) (hb₁ : a-b<2) (hb₂ : b-a<2) (hc₂ : c-a<2) :
    phi (U a b)/a≤ phi (U a c)/a := by
  have hu := U_domain ha hb hbs hb₁ hb₂
  have hc : 0< c := hb.trans_le hbc
  have hUc := U_domain ha hc (by linarith only [hbs,hbc])
    ((sub_le_sub_left hbc a).trans_lt hb₁) hc₂
  have hd : U a b≤ U a c := by
    unfold U
    have hsq : b^2≤ c^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hbc) (add_nonneg hb.le hc.le)]
    exact div_le_div_of_nonneg_right (by linarith only [hsq]) (by positivity)
  exact div_le_div_of_nonneg_right (phi_mono hu.1 hd hUc.2) ha.le

end
end A023393Monge

namespace A023393Monge
noncomputable section
open A023393Joint

theorem angle_continuousOn (l h b : ℝ) (hl : 0< l) (hb : 0< b) :
    ContinuousOn (fun x => angle x b) (Set.Icc l h) := by
  unfold angle q
  apply Real.continuous_arccos.comp_continuousOn
  apply ContinuousOn.div
  · exact (((continuous_id.pow 2).add continuous_const).sub continuous_const).continuousOn
  · exact ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
  · intro x hx
    have hp : 0< x := hl.trans_le hx.1
    positivity

/-- Positive mixed differences of the chord-angle cost, without taking a second
derivative of arccos. The closed rectangle may touch the endpoint x+y=2. -/
theorem angle_monge {l h b c : ℝ} (hl : 1≤ l) (hb : 1≤ b)
    (hlh : l≤ h) (hbc : b≤ c) (h₁ : h-b<2) (h₂ : c-l<2) :
    angle l c + angle h b ≤ angle l b + angle h c := by
  let f (x : ℝ) := angle x c-angle x b
  have hx0 : 0< l := (by norm_num : (0:ℝ)<1).trans_le hl
  have hb0 : 0< b := (by norm_num : (0:ℝ)<1).trans_le hb
  have hc0 : 0< c := hb0.trans_le hbc
  have hcont : ContinuousOn f (Set.Icc l h) := (angle_continuousOn l h c hx0 hc0).sub
    (angle_continuousOn l h b hx0 hb0)
  have derivs (x : ℝ) (hx : x ∈ interior (Set.Icc l h)) :
      HasDerivAt f (phi (U x c)/x-phi (U x b)/x) x ∧
        phi (U x b)/x≤ phi (U x c)/x := by
    rw [interior_Icc] at hx
    have hxp := hx0.trans hx.1
    have hbs : 2 < x+b := by linarith only [hl,hb,hx.1]
    have hcs : 2 < x+c := by linarith only [hbs,hbc]
    have hb₁ : x-b<2 := by linarith only [hx.2,h₁]
    have hb₂ : b-x<2 := by linarith only [hx.1,h₂,hbc]
    have hc₁ : x-c<2 := by linarith only [hbc,hb₁]
    have hc₂ : c-x<2 := by linarith only [hx.1,h₂]
    exact ⟨(deriv_angle hxp hc0 hcs hc₁ hc₂).sub (deriv_angle hxp hb0 hbs hb₁ hb₂),
      derby_monotone hxp hb0 hbc hbs hb₁ hb₂ hc₂⟩
  have hmon := monotoneOn_of_deriv_nonneg (convex_Icc l h) hcont
    (fun x hx => (derivs x hx).1.differentiableAt.differentiableWithinAt)
    (by
      intro x hx
      rw [(derivs x hx).1.deriv]
      exact sub_nonneg.mpr (derivs x hx).2)
  have hf := hmon ⟨le_rfl,hlh⟩ ⟨hlh,le_rfl⟩ hlh
  change angle l c-angle l b≤ angle h c-angle h b at hf
  linarith only [hf]

theorem arccos_gap {a b x y : ℝ} (ha : 0< a) (hb : 0< b) (hx : 0≤ x) (hy : y≤ Real.pi)
    (hxy : x≤ y) (hD : 4≤ A023393AngleTick6.D a b (Real.cos (y-x)) ∧
      4≤ A023393AngleTick6.D a b (-Real.cos (y-x))) :
    angle a b≤ y-x ∧ angle a b≤ Real.pi-(y-x) := by
  have pair (c : ℝ) (hd : 4≤ A023393AngleTick6.D a b c) : c≤ q a b := by
    unfold q
    apply (le_div_iff₀ (by positivity : 0<2*a*b)).2
    unfold A023393AngleTick6.D at hd
    nlinarith only [hd]
  have h0 : 0≤ y-x := sub_nonneg.mpr hxy
  have hπ : y-x≤ Real.pi := by linarith only [hx,hy]
  constructor
  · unfold angle
    simpa only [Real.arccos_cos h0 hπ] using Real.arccos_le_arccos (pair _ hD.1)
  · have h1 : 0≤ Real.pi-(y-x) := sub_nonneg.mpr hπ
    have h2 : Real.pi-(y-x)≤ Real.pi := by linarith only [h0]
    have hc : Real.cos (Real.pi-(y-x)) ≤ q a b := by rw [Real.cos_pi_sub]; exact pair _ hD.2
    unfold angle
    simpa only [Real.arccos_cos h1 h2] using Real.arccos_le_arccos hc

end
end A023393Monge

namespace A023393Monge
noncomputable section
open scoped BigOperators

/-- Monge costs have a reverse-matching dual, obtained by integrating one
slope per successive column. No particular order of actual angles is assumed. -/
def Super (n : ℕ) (A : Fin (n+1) → Fin (n+1) → ℝ) : Prop :=
  ∀ i i' j j', i ≤ i' → j ≤ j' → A i j + A i' j'  ≥  A i j' + A i' j

def ruler (n k : ℕ) : Fin (n+1) := ⟨min k n, Nat.lt_succ_of_le (min_le_right _ _)⟩

def stepCol {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℝ) (k : ℕ) : ℝ :=
  let r := ruler n (n-k)
  A r (ruler n (k+1)) - A r (ruler n k)

def V {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, stepCol A k

def F {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℝ) (i : Fin (n+1)) (j : ℕ) : ℝ :=
  A i (ruler n j) - V A j

theorem successive (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b)
    (step : ∀ k, a ≤ k → k< b → f k ≤ f (k+1)) : f a ≤ f b := by
  have walk (d : ℕ) (hd : a+d ≤ b) : f a ≤ f (a+d) := by
    induction d with
    | zero => exact (by simp : f a≤ f (a+0))
    | succ d ih =>
      have hi := ih (by omega)
      have hs := step (a+d) (by omega) (by omega)
      exact hi.trans hs
  have he : a+(b-a)=b := Nat.add_sub_of_le h
  simpa only [he] using walk (b-a) he.le

theorem F_step_up {n : ℕ} {A : Fin (n+1) → Fin (n+1) → ℝ}
    (hA : Super n A) (i : Fin (n+1)) (k : ℕ) (hk : n-i.val ≤ k) :
    F A i k ≤ F A i (k+1) := by
  have h1 : ruler n (n-k) ≤ i := by
    change min (n-k) n  ≤  i.val
    omega
  have h2 : ruler n k ≤ ruler n (k+1) := by
    change min k n ≤ min (k+1) n
    omega
  have hh := hA (ruler n (n-k)) i (ruler n k) (ruler n (k+1)) h1 h2
  simp only [F,V,Finset.sum_range_succ,stepCol]
  linarith only [hh]

theorem F_step_down {n : ℕ} {A : Fin (n+1) → Fin (n+1) → ℝ}
    (hA : Super n A) (i : Fin (n+1)) (k : ℕ) (hk : k< n-i.val) :
    F A i (k+1) ≤ F A i k := by
  have h1 : i ≤ ruler n (n-k) := by
    change i.val ≤ min (n-k) n
    omega
  have h2 : ruler n k ≤ ruler n (k+1) := by
    change min k n ≤ min (k+1) n
    omega
  have hh := hA i (ruler n (n-k)) (ruler n k) (ruler n (k+1)) h1 h2
  simp only [F,V,Finset.sum_range_succ,stepCol]
  linarith only [hh]

theorem F_min_reverse {n : ℕ} {A : Fin (n+1) → Fin (n+1) → ℝ}
    (hA : Super n A) (i j : Fin (n+1)) : F A i (n-i.val) ≤ F A i j.val := by
  rcases le_total (n-i.val) j.val with h | h
  · exact successive (F A i) h (fun k hk _ => F_step_up hA i k hk)
  · have hh := successive (fun t => - F A i t) h
      (fun k _ hk => neg_le_neg (F_step_down hA i k hk))
    exact neg_le_neg_iff.mp hh

theorem ruler_at_fin {n : ℕ} (i : Fin (n+1)) : ruler n i.val=i := by
  apply Fin.ext
  change min i.val n=i.val
  omega

theorem ruler_at_rev {n : ℕ} (i : Fin (n+1)) : ruler n (n-i.val)=Fin.rev i := by
  apply Fin.ext
  simp only [ruler,Fin.val_rev]
  omega

theorem reverse_dual_exists {n : ℕ} {A : Fin (n+1) → Fin (n+1) → ℝ}
    (hA : Super n A) :
    ∃ u v : Fin (n+1) → ℝ,
      (∀ i j, u i+v j ≤ A i j) ∧
      (∑ i, u i) + (∑ i, v i) = ∑ i, A i (Fin.rev i) := by
  let v (j : Fin (n+1)) : ℝ := V A j.val
  let u (i : Fin (n+1)) : ℝ := A i (Fin.rev i)-v (Fin.rev i)
  refine ⟨u,v,?_,?_⟩
  · intro i j
    have h := F_min_reverse hA i j
    simp only [F,ruler_at_rev,ruler_at_fin] at h
    have hrv : (Fin.rev i).val=n-i.val := by simp
    change A i (Fin.rev i) - V A (Fin.rev i).val + V A j.val  ≤  A i j
    rw [hrv]
    linarith only [h]
  · have hperm : (∑ i, v (Fin.rev i)) = ∑ i, v i := by
      exact Equiv.sum_comp Fin.revPerm v
    unfold u
    rw [Finset.sum_sub_distrib,hperm,sub_add_cancel]

end
end A023393Monge

namespace A023393Monge
noncomputable section
open scoped BigOperators
open A023393Joint A023393AngleTick6

theorem angle_swap (a b : ℝ) : angle a b=angle b a := by unfold angle; rw [q_swap]

/-- Under a spread strictly below two, the exact sum of reverse-paired costs
cannot exceed the projective circumference, whatever the order of actual angles. -/
theorem reverse_gap_bound {n : ℕ} (r θ : Fin (n+2) → ℝ)
    (hm : Monotone r) (hr : ∀ i, 1≤ r i)
    (hs : ∀ i j, r i-r j<2)
    (hθ : ∀ i, 0≤ θ i ∧ θ i≤ Real.pi)
    (hD : ∀ i j, i≠j → 4≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4≤ D (r i) (r j) (-Real.cos (θ j-θ i))) :
    (∑ i, angle (r i) (r (Fin.rev i)))≤ Real.pi := by
  have hA : Super (n+1) (fun i j => angle (r i) (r j)) := by
    intro i i' j j' hi hj
    exact angle_monge (hr i) (hr j) (hm hi) (hm hj) (hs i' j) (hs j' i)
  obtain ⟨u,v,hW,hSum⟩ := reverse_dual_exists hA
  rw [← hSum]
  apply A023393Assignment.circular_assignment θ Real.pi u v
  intro i j hne ho
  have h0 : (0:ℝ)<1 := by norm_num
  have h := arccos_gap (h0.trans_le (hr i)) (h0.trans_le (hr j)) (hθ i).1 (hθ j).2 ho (hD i j hne)
  exact ⟨(hW i j).trans h.1,(hW j i).trans (by simpa only [angle_swap (r j) (r i)] using h.2)⟩

theorem angle_table_endpoint {A B H a b : ℝ} {k : ℕ}
    (ha : 0< a) (hab : a≤ b) (hb : b≤ H) (hBox : A≤ a ∧ a≤ B)
    (hk : k≤1000000) (h0 : D A H (gamma k)≤4) (h1 : D B H (gamma k)≤4) :
    (k:ℝ)*Real.pi/1000000 ≤ angle a b := by
  let x := (k:ℝ)*Real.pi/1000000
  have hx : 0≤ x := div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  have hk' : (k:ℝ)≤1000000 := by exact_mod_cast hk
  have hπ : x≤ Real.pi := by
    dsimp only [x]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk') Real.pi_pos.le]
  have hh := (increase_larger ha.le hab hb (gamma_le_one k)).trans (radial_endpoints hBox h0 h1)
  have hg := mul_nonneg (mul_nonneg ha.le (ha.le.trans hab)) (sub_nonneg.mpr (tick_cosine k))
  have hD : D a b (Real.cos x)≤4 := by unfold D x at *; nlinarith only [hh,hg]
  have hc := q_le_cos_from_chord ha (ha.trans_le hab) hD
  have hs := Real.arccos_le_arccos hc
  unfold angle
  rwa [Real.arccos_cos hx hπ] at hs

end
end A023393Monge

namespace A023393Monge
noncomputable section
open scoped BigOperators
open A023393Joint A023393AngleTick6

theorem angle_zero_of_diff {a b : ℝ} (ha : 0< a) (hb : 0< b) (h : 2≤ b-a) :
    angle a b=0 := by
  apply Real.arccos_of_one_le
  unfold q
  apply (le_div_iff₀ (by positivity : 0<2*a*b)).2
  have hp := mul_nonneg (sub_nonneg.mpr h) (show 0≤ b-a+2 by linarith only [h])
  nlinarith only [hp]

theorem reverse_gap_any {m : ℕ} (r θ : Fin m → ℝ)
    (hm : Monotone r) (hr : ∀ i, 1≤ r i)
    (hθ : ∀ i, 0≤ θ i ∧ θ i≤ Real.pi)
    (hD : ∀ i j, i≠j → 4≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4≤ D (r i) (r j) (-Real.cos (θ j-θ i))) :
    (∑ i, angle (r i) (r (Fin.rev i)))≤ Real.pi := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [Real.pi_pos.le]
    | succ m =>
      cases m with
      | zero =>
        rw [Fin.sum_univ_one]
        exact Real.arccos_le_pi _
      | succ n =>
        by_cases h : r (Fin.last (n+1)) - r 0<2
        · apply reverse_gap_bound r θ hm hr _ hθ hD
          intro i j
          calc
            _ ≤ r (Fin.last (n+1)) - r 0 := sub_le_sub (hm (Fin.le_last _)) (hm (Fin.zero_le _))
            _ < 2 := h
        · let e (i : Fin n) : Fin (n+2) := i.castSucc.succ
          have hv (i : Fin n) : Fin.rev (e i)=e (Fin.rev i) := by
            apply Fin.ext
            simp only [e,Fin.val_succ,Fin.val_castSucc,Fin.val_rev]
            omega
          have hmono : Monotone e := by
            intro i j hij
            exact Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr hij)
          have he : Function.Injective e := by
            intro i j h'
            have hg := congrArg Fin.val h'
            change i.val+1=j.val+1 at hg
            exact Fin.ext (by omega)
          have hD' (i j : Fin n) (hij : i≠j) :
              4≤ D (r (e i)) (r (e j)) (Real.cos (θ (e j)-θ (e i))) ∧
              4≤ D (r (e i)) (r (e j)) (-Real.cos (θ (e j)-θ (e i))) :=
            hD (e i) (e j) (fun h => hij (he h))
          have hp : (0:ℝ)<1 := by norm_num
          have h0 : angle (r 0) (r (Fin.last (n+1)))=0 :=
            angle_zero_of_diff (hp.trans_le (hr _)) (hp.trans_le (hr _)) (le_of_not_gt h)
          have h1 : angle (r (Fin.last (n+1))) (r 0)=0 := by rw [angle_swap,h0]
          have hmid := ih n (by omega : n< n+2) (r ∘ e) (θ ∘ e)
            (hm.comp hmono) (fun i => hr (e i)) (fun i => hθ (e i)) hD'
          rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
          simpa only [Fin.rev_zero,Fin.rev_last,Fin.succ_last,Function.comp_apply,e,hv,
            h0,h1,add_zero,zero_add] using hmid

end
end A023393Monge

namespace A023393Cycle
noncomputable section
open scoped BigOperators

def bit (P : Prop) [Decidable P] : ℕ := if P then 1 else 0
def both {n : ℕ} (p : Equiv.Perm (Fin n)) (s t : ℕ) : ℕ :=
  ∑ x, bit (s < x.val ∧ t < (p x).val)
def either {n : ℕ} (p : Equiv.Perm (Fin n)) (s t : ℕ) : ℕ :=
  ∑ x, bit (s < x.val ∨ t < (p x).val)
def high (n s : ℕ) : ℕ := ∑ x : Fin n, bit (s < x.val)

theorem bit_add {P Q : Prop} [Decidable P] [Decidable Q] :
    bit (P∧Q)+bit (P∨Q)=bit P+bit Q := by
  by_cases p : P <;> by_cases q : Q <;> simp [bit,p,q]

theorem both_either {n : ℕ} (p : Equiv.Perm (Fin n)) (s t : ℕ) :
    both p s t+either p s t = high n s+high n t := by
  unfold both either high
  rw [← Finset.sum_add_distrib]
  have h := Equiv.sum_comp p (fun x : Fin n => bit (t < x.val))
  rw [← h,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  exact bit_add

theorem either_le {n : ℕ} (p : Equiv.Perm (Fin n)) (s t : ℕ) :
    either p s t≤ n := by
  unfold either
  calc
    _ ≤ ∑ _x : Fin n, (1:ℕ) := Finset.sum_le_sum (fun _ _ => by unfold bit; split <;> omega)
    _ = n := by simp

theorem reverse_less_both {n : ℕ} (p : Equiv.Perm (Fin n)) (s t : ℕ) :
    both (Fin.revPerm : Equiv.Perm (Fin n)) s t≤ both p s t := by
  by_cases h : s+t+2≤ n
  · have he : either (Fin.revPerm : Equiv.Perm (Fin n)) s t=n := by
      unfold either
      calc
        _ = ∑ _x : Fin n, (1:ℕ) := by
          apply Finset.sum_congr rfl
          intro x _
          have hd : s < x.val ∨ t < (Fin.revPerm x).val := by
            change s < x.val ∨ t < (Fin.rev x).val
            rw [Fin.val_rev]
            omega
          simp only [bit,if_pos hd]
        _ = n := by simp
    have h0 := both_either (Fin.revPerm : Equiv.Perm (Fin n)) s t
    have h1 := both_either p s t
    have h2 := either_le p s t
    omega
  · have he : both (Fin.revPerm : Equiv.Perm (Fin n)) s t=0 := by
      unfold both
      apply Finset.sum_eq_zero
      intro x _
      have hd : ¬(s < x.val ∧ t < (Fin.revPerm x).val) := by
        change ¬(s < x.val ∧ t < (Fin.rev x).val)
        rw [Fin.val_rev]
        omega
      simp only [bit,if_neg hd]
    rw [he]
    exact Nat.zero_le _

def delta (A : ℕ → ℕ → ℝ) (s t : ℕ) : ℝ :=
  A (s+1) (t+1)+A s t-A (s+1) t-A s (t+1)

theorem telescope_col (A : ℕ → ℕ → ℝ) (s y : ℕ) :
    ∑ t ∈ Finset.range y, delta A s t =
    A (s+1) y-A s y-A (s+1) 0+A s 0 := by
  induction y with
  | zero => simp
  | succ y ih => rw [Finset.sum_range_succ,ih]; unfold delta; ring

theorem telescope_both (A : ℕ → ℕ → ℝ) (x y : ℕ) :
    ∑ s ∈ Finset.range x, ∑ t ∈ Finset.range y, delta A s t =
      A x y-A x 0-A 0 y+A 0 0 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_range_succ,ih,telescope_col]
    ring

theorem sum_bound_filter (n x : ℕ) (hx : x≤ n) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, if i < x then f i else 0) =
      ∑ i ∈ Finset.range x, f i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

theorem raw_rectangle (A : ℕ → ℕ → ℝ) {n x y : ℕ} (hx : x≤ n) (hy : y≤ n) :
    (∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n,
      if s< x ∧ t< y then delta A s t else 0) =
      A x y-A x 0-A 0 y+A 0 0 := by
  rw [← telescope_both]
  rw [← sum_bound_filter n x hx (fun s => ∑ t ∈ Finset.range y, delta A s t)]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s< x
  · simp only [hs,true_and,if_true]
    exact sum_bound_filter n y hy (delta A s)
  · simp only [hs,false_and,if_false,Finset.sum_const_zero]

def mixed (A : ℕ → ℕ → ℝ) {n : ℕ} (p : Equiv.Perm (Fin n)) : ℝ :=
  ∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n, (both p s t : ℝ)*delta A s t
def corner (A : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ x : Fin n, A x.val 0) + (∑ x : Fin n, A 0 x.val) -
    ∑ _x : Fin n, A 0 0
def cost (A : ℕ → ℕ → ℝ) {n : ℕ} (p : Equiv.Perm (Fin n)) : ℝ :=
  ∑ x, A x.val (p x).val

theorem weighted_count (A : ℕ → ℕ → ℝ) {n : ℕ} (p : Equiv.Perm (Fin n))
    (s t : ℕ) :
    (∑ x, if s < x.val ∧ t < (p x).val then delta A s t else 0) =
      (both p s t : ℝ)*delta A s t := by
  unfold both
  rw [Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : s < i.val ∧ t < (p i).val <;> simp [bit,h]

theorem expansion (A : ℕ → ℕ → ℝ) {n : ℕ} (p : Equiv.Perm (Fin n)) :
    cost A p=corner A n+mixed A p := by
  have hh : (∑ x, (A x.val (p x).val-A x.val 0-A 0 (p x).val+A 0 0))=mixed A p := by
    calc
      _ = ∑ x, ∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n,
          if s < x.val ∧ t < (p x).val then delta A s t else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        exact (raw_rectangle A x.isLt.le (p x).isLt.le).symm
      _ = ∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n, ∑ x,
          if s < x.val ∧ t < (p x).val then delta A s t else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_comm]
      _ = mixed A p := by
        unfold mixed
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro t _
        exact weighted_count A p s t
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib] at hh
  rw [Equiv.sum_comp p (fun x : Fin n => A 0 x.val)] at hh
  unfold cost corner
  linarith only [hh]

end
end A023393Cycle

namespace A023393Cycle
noncomputable section
open scoped BigOperators

def lo (n s : ℕ) : Finset (Fin n) := Finset.univ.filter fun x => x.val≤ s
def up (n t : ℕ) : Finset (Fin n) := Finset.univ.filter fun x => t < x.val

@[simp] theorem mem_lo {n s : ℕ} {x : Fin n} : x∈lo n s ↔ x.val≤ s := by simp [lo]
@[simp] theorem mem_up {n t : ℕ} {x : Fin n} : x∈up n t ↔ t < x.val := by simp [up]

def Traverses {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → (∀ i∈S, p i∈S) → ∀ i, i∈S

theorem conjugate_rotate_traverses {n : ℕ} (e : Fin (n+2) ≃ Fin (n+2)) :
    Traverses (e.symm.trans ((finRotate (n+2)).trans e)) := by
  intro S hS hC y
  obtain ⟨x,hx⟩ := hS
  let k : Fin (n+2) := e.symm y - e.symm x
  have hreach : ((finRotate (n+2))^[k.val]) (e.symm x)=e.symm y := by
    rw [← finCycle_eq_finRotate_iterate,finCycle_apply]
    dsimp only [k]
    exact (add_comm (e.symm x) (e.symm y - e.symm x)).trans (sub_add_cancel _ _)
  have hiter (m : ℕ) :
      e (((finRotate (n+2))^[m]) (e.symm x))∈S := by
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have h := hC _ ih
      simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using h
  have h := hiter k.val
  rwa [hreach,Equiv.apply_symm_apply] at h

theorem both_zero_forbids {n : ℕ} {p : Equiv.Perm (Fin n)} {s t : ℕ}
    (h : both p s t=0) (x : Fin n) :
    ¬ (s < x.val ∧ t < (p x).val) := by
  intro hx
  have hc : bit (s < x.val ∧ t < (p x).val) ≤ both p s t := by
    unfold both
    exact Finset.single_le_sum (f:=fun y : Fin n => bit (s < y.val ∧ t < (p y).val))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  simp only [bit,if_pos hx,h] at hc
  omega

theorem lo_rev_map_up {n s t : ℕ} (hst : s+t+2=n) :
    (lo n s).map (Fin.revPerm : Equiv.Perm (Fin n)).toEmbedding = up n t := by
  ext x
  simp only [Finset.mem_map_equiv,mem_lo,mem_up]
  change (Fin.rev x).val≤ s ↔ t < x.val
  rw [Fin.val_rev]
  omega

theorem anti_diagonal_reverse_zero {n s t : ℕ} (hst : n≤ s+t+2) :
    both (Fin.revPerm : Equiv.Perm (Fin n)) s t=0 := by
  unfold both
  apply Finset.sum_eq_zero
  intro x _
  change bit (s < x.val ∧ t < (Fin.rev x).val)=0
  rw [Fin.val_rev]
  have h : ¬ (s < x.val ∧ t < n-(x.val+1)) := by omega
  simp only [bit,if_neg h]

theorem anti_diagonal_extra {n : ℕ} (p : Equiv.Perm (Fin n)) (ht : Traverses p)
    {s t : ℕ} (hn : s+t+2=n) (hsmall : s< t) :
    1≤ both p s t+both p t s := by
  by_contra! h
  have h1 : both p s t=0 := by omega
  have h2 : both p t s=0 := by omega
  have hcard : (lo n s).card = (up n t).card := by
    rw [← lo_rev_map_up hn,Finset.card_map]
  have hA : (up n t).map p.toEmbedding ⊆ lo n s := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x,hx,rfl⟩
    have h := both_zero_forbids h2 x
    have hx' := mem_up.mp hx
    apply mem_lo.mpr
    change (p x).val≤ s
    omega
  have hB : (up n t).map p.symm.toEmbedding ⊆ lo n s := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x,hx,rfl⟩
    have h := both_zero_forbids h1 (p.symm x)
    rw [Equiv.apply_symm_apply] at h
    have hx' := mem_up.mp hx
    apply mem_lo.mpr
    change (p.symm x).val≤ s
    omega
  have heA := Finset.eq_of_subset_of_card_le hA (by rw [Finset.card_map,hcard])
  have heB := Finset.eq_of_subset_of_card_le hB (by rw [Finset.card_map,hcard])
  have hcl (i : Fin n) (hi : i∈lo n s ∪ up n t) : p i∈lo n s ∪ up n t := by
    rcases Finset.mem_union.mp hi with hi|hi
    · apply Finset.mem_union_right
      rw [← heB,Finset.mem_map_equiv] at hi
      exact hi
    · apply Finset.mem_union_left
      rw [← heA,Finset.mem_map_equiv]
      simpa only [Equiv.symm_apply_apply] using hi
  let xm : Fin n := ⟨s+1, by omega⟩
  have hnm : xm∉lo n s ∪ up n t := by
    simp only [Finset.mem_union,mem_lo,mem_up,xm]
    omega
  let x0 : Fin n := ⟨0, by omega⟩
  have hx : x0∈lo n s ∪ up n t := Finset.mem_union_left _ (mem_lo.mpr (Nat.zero_le s))
  exact hnm (ht _ ⟨x0,hx⟩ hcl xm)

end
end A023393Cycle

namespace A023393Cycle
noncomputable section
open scoped BigOperators

def outerCuts (n : ℕ) : Finset ℕ := (Finset.range n).filter fun s => 2*s+2< n
def flip (n s : ℕ) : ℕ := n-2-s
def keyA (n : ℕ) : ℕ ↪ ℕ × ℕ :=
  ⟨fun s => (s,flip n s),fun _ _ h => congrArg Prod.fst h⟩
def keyB (n : ℕ) : ℕ ↪ ℕ × ℕ :=
  ⟨fun s => (flip n s,s),fun _ _ h => congrArg Prod.snd h⟩
def bonus (A : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ s ∈ outerCuts n, delta A s (flip n s)
def gain (A : ℕ → ℕ → ℝ) {n : ℕ} (p : Equiv.Perm (Fin n)) (s t : ℕ) : ℝ :=
  ((both p s t : ℝ)-(both (Fin.revPerm : Equiv.Perm (Fin n)) s t : ℝ))*delta A s t

theorem outer_properties {n s : ℕ} (h : s∈outerCuts n) :
    s< n ∧ flip n s< n ∧ s< flip n s ∧ s+flip n s+2=n := by
  simp only [outerCuts,Finset.mem_filter,Finset.mem_range] at h
  unfold flip
  omega

theorem gain_nonneg {A : ℕ → ℕ → ℝ} {n : ℕ} (p : Equiv.Perm (Fin n))
    {s t : ℕ} (hD : 0≤ delta A s t) : 0≤ gain A p s t := by
  unfold gain
  apply mul_nonneg _ hD
  apply sub_nonneg.mpr
  exact_mod_cast reverse_less_both p s t

theorem cut_gain {A : ℕ → ℕ → ℝ} {n : ℕ} (p : Equiv.Perm (Fin n))
    (hp : Traverses p) (hS : ∀ a b, A a b=A b a) {s t : ℕ}
    (hn : s+t+2=n) (hs : s< t) (hD : 0≤ delta A s t) :
    delta A s t≤ gain A p s t+gain A p t s := by
  have h := anti_diagonal_extra p hp hn hs
  have hST : (1:ℝ)≤(both p s t : ℝ)+(both p t s : ℝ) := by exact_mod_cast h
  have hz1 := anti_diagonal_reverse_zero (n:=n) hn.ge
  have hz2 : both (Fin.revPerm : Equiv.Perm (Fin n)) t s=0 :=
    anti_diagonal_reverse_zero (by omega)
  have hd : delta A t s=delta A s t := by
    unfold delta
    rw [hS (t+1) (s+1),hS t s,hS (t+1) s,hS t (s+1)]
    ring
  simp only [gain,hz1,hz2,Nat.cast_zero,sub_zero,hd,← add_mul]
  exact (one_mul (delta A s t)).symm.trans_le (mul_le_mul_of_nonneg_right hST hD)

theorem pair_maps_disjoint (n : ℕ) :
    Disjoint ((outerCuts n).map (keyA n)) ((outerCuts n).map (keyB n)) := by
  apply Finset.disjoint_left.mpr
  intro z ha hb
  rcases Finset.mem_map.mp ha with ⟨i,hi,rfl⟩
  rcases Finset.mem_map.mp hb with ⟨j,hj,he⟩
  have h1 := (outer_properties hi).2.2.1
  have h2 := (outer_properties hj).2.2.1
  change (flip n j,j)=(i,flip n i) at he
  have he1 := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  omega

theorem pair_maps_subset (n : ℕ) :
    ((outerCuts n).map (keyA n) ∪ (outerCuts n).map (keyB n)) ⊆
      (Finset.range n) ×ˢ (Finset.range n) := by
  intro z hz
  rcases Finset.mem_union.mp hz with h|h
  · rcases Finset.mem_map.mp h with ⟨i,hi,rfl⟩
    have hh := outer_properties hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hh.1,Finset.mem_range.mpr hh.2.1⟩
  · rcases Finset.mem_map.mp h with ⟨i,hi,rfl⟩
    have hh := outer_properties hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hh.2.1,Finset.mem_range.mpr hh.1⟩

theorem strengthened_cycle {n : ℕ} (A : ℕ → ℕ → ℝ) (p : Equiv.Perm (Fin n))
    (hp : Traverses p) (hS : ∀ a b, A a b=A b a)
    (hD : ∀ s t, s< n → t< n → 0≤ delta A s t) :
    cost A (Fin.revPerm : Equiv.Perm (Fin n)) + bonus A n≤ cost A p := by
  have hl : bonus A n ≤ ∑ s ∈ outerCuts n, (gain A p s (flip n s)+gain A p (flip n s) s) := by
    apply Finset.sum_le_sum
    intro s hs
    have h := outer_properties hs
    exact cut_gain p hp hS h.2.2.2 h.2.2.1 (hD s (flip n s) h.1 h.2.1)
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z : ℕ×ℕ => gain A p z.1 z.2)
    (pair_maps_subset n) (fun z hz _ => gain_nonneg p
      (hD _ _ (Finset.mem_range.mp (Finset.mem_product.mp hz).1)
        (Finset.mem_range.mp (Finset.mem_product.mp hz).2)))
  rw [Finset.sum_union (pair_maps_disjoint n),Finset.sum_map,Finset.sum_map,← Finset.sum_add_distrib] at hu
  rw [Finset.sum_product] at hu
  have hc := hl.trans hu
  simp only [gain,sub_mul,Finset.sum_sub_distrib] at hc
  change bonus A n≤ mixed A p - mixed A (Fin.revPerm : Equiv.Perm (Fin n)) at hc
  rw [expansion A p, expansion A (Fin.revPerm : Equiv.Perm (Fin n))]
  linarith only [hc]

end
end A023393Cycle

namespace A023393Cycle
noncomputable section
open scoped BigOperators
open A023393AngleTick6 A023393Monge A023393Joint

theorem physical_tour {n : ℕ} (A : ℕ → ℕ → ℝ) (θ : Fin (n+2) → ℝ)
    (hD : ∀ i j, i≠j → θ i≤ θ j →
      A i.val j.val ≤ θ j-θ i ∧ A j.val i.val ≤ Real.pi-(θ j-θ i)) :
    ∃ p : Equiv.Perm (Fin (n+2)), Traverses p ∧ cost A p≤ Real.pi := by
  classical
  obtain ⟨e,he⟩ := A023393Assignment.sorted_enumeration θ (n+2) (Fintype.card_fin _)
  let rot := finRotate (n+2)
  let p := e.symm.trans (rot.trans e)
  refine ⟨p,conjugate_rotate_traverses e,?_⟩
  let wrap (i : Fin (n+2)) := if i=Fin.last (n+1) then Real.pi else 0
  have hb (i : Fin (n+2)) :
      A (e i).val (e (rot i)).val ≤ θ (e (rot i)) - θ (e i) + wrap i := by
    by_cases hi : i=Fin.last (n+1)
    · have hz : rot i=0 := by rw [hi]; exact finRotate_last
      have ht : (0:Fin (n+2))< i := by
        rw [hi]
        apply Fin.mk_lt_mk.mpr
        change 0< n+1
        omega
      have h := (hD (e 0) (e i) (fun x => ht.ne (e.injective x)) (he ht.le)).2
      rw [hz]
      simp only [wrap,if_pos hi]
      linarith only [h]
    · have hn : i.val< n+1 := by
        by_contra! h
        apply hi
        apply Fin.ext
        have h' := i.isLt
        change i.val=n+1
        omega
      have hz : rot i=⟨i.val+1,by omega⟩ := finRotate_of_lt hn
      have ht : i< rot i := by rw [hz]; exact Fin.mk_lt_mk.mpr (by omega)
      have h := (hD (e i) (e (rot i)) (fun x => ht.ne (e.injective x)) (he ht.le)).1
      simpa only [wrap,if_neg hi,add_zero] using h
  have hs : (∑ i, A (e i).val (e (rot i)).val) ≤
      ∑ i, (θ (e (rot i)) - θ (e i) + wrap i) :=
    Finset.sum_le_sum (fun i _ => hb i)
  have hsum := Equiv.sum_comp rot (fun i => θ (e i))
  have hw : (∑ i, wrap i)=Real.pi := by simp [wrap]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hsum,sub_self,hw,zero_add] at hs
  unfold cost
  rw [← Equiv.sum_comp e (fun i : Fin (n+2) => A i.val (p i).val)]
  simpa only [p,Equiv.trans_apply,Equiv.symm_apply_apply] using hs

def radiusCost {n : ℕ} (r : Fin (n+2) → ℝ) (i j : ℕ) : ℝ :=
  angle (r (ruler (n+1) i)) (r (ruler (n+1) j))

theorem cost_symm {n : ℕ} (r : Fin (n+2) → ℝ) (i j : ℕ) :
    radiusCost r i j=radiusCost r j i := angle_swap _ _

theorem cost_mixed_nonneg {n : ℕ} (r : Fin (n+2) → ℝ)
    (hr : ∀ i, 1≤ r i) (hm : Monotone r) (hs : ∀ i j, r i-r j<2) (s t : ℕ) :
    0≤ delta (radiusCost r) s t := by
  have hMono : Monotone (ruler (n+1)) := by
    intro i j hij
    exact Fin.mk_le_mk.mpr (min_le_min hij le_rfl)
  have h := angle_monge (hr (ruler (n+1) s)) (hr (ruler (n+1) t))
    (hm (hMono (Nat.le_succ s))) (hm (hMono (Nat.le_succ t)))
    (hs (ruler (n+1) (s+1)) (ruler (n+1) t))
    (hs (ruler (n+1) (t+1)) (ruler (n+1) s))
  unfold delta radiusCost
  linarith only [h]

theorem physical_cycle_lower_bound {n : ℕ} (r θ : Fin (n+2) → ℝ)
    (hr : ∀ i, 1≤ r i) (hm : Monotone r) (hSpread : ∀ i j, r i-r j<2)
    (hθ : ∀ i, 0≤ θ i ∧ θ i≤ Real.pi)
    (hD : ∀ i j, i≠j → 4≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4≤ D (r i) (r j) (-Real.cos (θ j-θ i))) :
    cost (radiusCost r) (Fin.revPerm : Equiv.Perm (Fin (n+2))) +
      bonus (radiusCost r) (n+2)≤ Real.pi := by
  have hG (i j : Fin (n+2)) (hij : i≠j) (hord : θ i≤ θ j) :
      radiusCost r i.val j.val ≤ θ j-θ i ∧
      radiusCost r j.val i.val ≤ Real.pi-(θ j-θ i) := by
    have h := arccos_gap (by linarith only [hr i]) (by linarith only [hr j])
      (hθ i).1 (hθ j).2 hord (hD i j hij)
    simpa only [radiusCost,ruler_at_fin,angle_swap (r j) (r i)] using h
  obtain ⟨p,hp,hpC⟩ := physical_tour (radiusCost r) θ hG
  have hp' := strengthened_cycle (radiusCost r) p hp (cost_symm r)
    (fun s t _ _ => cost_mixed_nonneg r hr hm hSpread s t)
  exact hp'.trans hpC

end
end A023393Cycle

namespace A023393Cycle
noncomputable section
open scoped BigOperators

def diag (A : ℕ → ℕ → ℝ) (n s : ℕ) : ℝ := A s (n-1-s)
def crossed (A : ℕ → ℕ → ℝ) (n s : ℕ) : ℝ := A s (flip n s)+A (s+1) (n-1-s)
def crossings (A : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := ∑ s∈outerCuts n, crossed A n s

theorem cuts_eq_range (n : ℕ) : outerCuts n=Finset.range ((n-1)/2) := by
  ext x
  simp only [outerCuts,Finset.mem_filter,Finset.mem_range]
  omega

theorem diag_reflect {A : ℕ → ℕ → ℝ} {n s : ℕ}
    (hS : ∀ a b, A a b=A b a) (h : s< n) : diag A n (n-1-s)=diag A n s := by
  unfold diag
  rw [show n-1-(n-1-s)=s by omega,hS (n-1-s) s]

theorem cost_rev_range (A : ℕ → ℕ → ℝ) (n : ℕ) :
    cost A (Fin.revPerm : Equiv.Perm (Fin n)) = ∑ i ∈ Finset.range n, diag A n i := by
  unfold cost
  calc
    _ = ∑ x : Fin n, diag A n x.val := by
      apply Finset.sum_congr rfl
      intro x _
      change A x.val (Fin.rev x).val = diag A n x.val
      unfold diag
      rw [Fin.val_rev]
      congr 1
      omega
    _ = _ := Fin.sum_univ_eq_sum_range _ n

theorem reflect_upper {A : ℕ → ℕ → ℝ} {m n a : ℕ} (he : a+m=n)
    (hS : ∀ i j, A i j=A j i) :
    (∑ j ∈ Finset.range m, diag A n (a+j)) = ∑ j ∈ Finset.range m, diag A n j := by
  calc
    _ = ∑ j ∈ Finset.range m, diag A n (m-1-j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hh : n-1-(a+j)=m-1-j := by omega
      rw [← hh]
      exact (diag_reflect hS (by omega)).symm
    _ = _ := Finset.sum_range_reflect (diag A n) m

theorem reverse_even {A : ℕ → ℕ → ℝ} (m : ℕ) (hS : ∀ a b, A a b=A b a) :
    cost A (Fin.revPerm : Equiv.Perm (Fin (m+m))) =
      2*∑ s ∈ Finset.range m, diag A (m+m) s := by
  rw [cost_rev_range,Finset.sum_range_add,reflect_upper rfl hS]
  ring

theorem reverse_odd {A : ℕ → ℕ → ℝ} (m : ℕ) (hS : ∀ a b, A a b=A b a) :
    cost A (Fin.revPerm : Equiv.Perm (Fin ((m+1)+m))) =
      2*(∑ s ∈ Finset.range m, diag A ((m+1)+m) s)+diag A ((m+1)+m) m := by
  rw [cost_rev_range,Finset.sum_range_add,reflect_upper rfl hS,Finset.sum_range_succ]
  ring

theorem shift_sum (f : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range k, f (i+1))=(∑ i ∈ Finset.range (k+1), f i)-f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (fun x => f (x+1)) k,ih,
      Finset.sum_range_succ f (k+1)]
    ring

theorem bonus_closed (A : ℕ → ℕ → ℝ) (n : ℕ) :
    bonus A n = crossings A n - (∑ i ∈ Finset.range ((n-1)/2), diag A n i)
      - (∑ i ∈ Finset.range (((n-1)/2)+1), diag A n i) + diag A n 0 := by
  have hh (s : ℕ) (hs : s∈outerCuts n) :
      delta A s (flip n s)=crossed A n s-diag A n s-diag A n (s+1) := by
    have h := outer_properties hs
    have h0 : flip n s+1=n-1-s := by omega
    have h1 : n-1-(s+1)=flip n s := by unfold flip; omega
    unfold delta crossed diag
    rw [h0,h1]
    ring
  unfold bonus crossings
  rw [Finset.sum_congr rfl hh,Finset.sum_sub_distrib,Finset.sum_sub_distrib,cuts_eq_range,shift_sum]
  ring

theorem even_positive_formula {A : ℕ → ℕ → ℝ} (m : ℕ)
    (hS : ∀ a b, A a b=A b a) :
    cost A (Fin.revPerm : Equiv.Perm (Fin ((m+1)+(m+1)))) + bonus A ((m+1)+(m+1)) =
    diag A ((m+1)+(m+1)) 0 + diag A ((m+1)+(m+1)) m + crossings A ((m+1)+(m+1)) := by
  rw [reverse_even (m+1) hS,bonus_closed]
  have h : ((m+1+(m+1)-1)/2)=m := by omega
  rw [h,Finset.sum_range_succ (diag A ((m+1)+(m+1))) m]
  ring

theorem odd_positive_formula {A : ℕ → ℕ → ℝ} (m : ℕ)
    (hS : ∀ a b, A a b=A b a) :
    cost A (Fin.revPerm : Equiv.Perm (Fin ((m+1)+m))) + bonus A ((m+1)+m) =
    diag A ((m+1)+m) 0 + crossings A ((m+1)+m) := by
  rw [reverse_odd m hS,bonus_closed]
  have h : ((m+1+m-1)/2)=m := by omega
  rw [h,Finset.sum_range_succ (diag A ((m+1)+m)) m]
  ring

end
end A023393Cycle

namespace A023393Weight
noncomputable section
open scoped BigOperators
open A023393Joint A023393Monge A023393AngleTick6 A023393M5

theorem plain_circumference {n : ℕ} (t v : Fin n → ℝ)
    (hV : ∀ i, v i≤ Real.pi)
    (hP : ∀ i j, i≠j → t i≤ t j →
      v i/2+v j/2≤ t j-t i ∧ v j/2+v i/2≤ Real.pi-(t j-t i)) :
    (∑ i, v i)≤ Real.pi := by
  cases n with
  | zero => simp [Real.pi_pos.le]
  | succ n =>
    cases n with
    | zero =>
      rw [Fin.sum_univ_one]
      exact hV 0
    | succ k =>
      have h := A023393Assignment.circular_assignment t Real.pi (fun i => v i/2) (fun i => v i/2) hP
      rw [← Finset.sum_add_distrib] at h
      simpa only [add_halves] using h

theorem filtered_circumference {m : ℕ} (θ w : Fin m → ℝ)
    (hw : ∀ i, 0≤ w i ∧ w i≤ Real.pi)
    (hG : ∀ i j, i≠j → 0< w i → 0< w j → θ i≤ θ j →
      w i/2+w j/2≤ θ j-θ i ∧ w j/2+w i/2≤ Real.pi-(θ j-θ i)) :
    (∑ i, w i)≤ Real.pi := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun i => 0< w i
  have hpos (i : ↑S) : 0< w i.val := (Finset.mem_filter.mp i.property).2
  have hsum : (∑ i, w i) = (∑ i ∈ S, w i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0< w i
    · simp [h]
    · have h0 : w i=0 := le_antisymm (le_of_not_gt h) (hw i).1
      simp [h0]
  rw [hsum,← Finset.sum_attach,Finset.attach_eq_univ]
  let n := Fintype.card (↑S)
  let e : Fin n ≃ ↑S := (Fintype.equivFin (↑S)).symm
  rw [← e.sum_comp (fun i : ↑S => w i.val)]
  apply plain_circumference (fun i => θ (e i).val) _ (fun i => (hw (e i).val).2)
  intro i j hne hle
  apply hG _ _ _ (hpos (e i)) (hpos (e j)) hle
  intro h
  exact hne (e.injective (Subtype.ext h))

def R : ℝ := 5013/1000
def J : ℝ := 4216/1000
def d : ℝ := (127850:ℝ)*Real.pi/1000000
def g (r : ℝ) : ℝ := angle r R
def inner (r : ℝ) : ℝ := max 0 (min d (2*g r-d))
def weight (r : ℝ) : ℝ := if r=R then d else inner r

theorem d_pos : 0< d := by
  unfold d
  positivity

theorem d_le_pi : d≤ Real.pi := by
  unfold d
  linarith only [Real.pi_pos]

theorem inner_nonnegative (r : ℝ) : 0≤ inner r := le_max_left _ _
theorem inner_at_most (r : ℝ) : inner r≤ d :=
  max_le d_pos.le (min_le_left _ _)

theorem inner_le_theta {r : ℝ} (h : 0 < inner r) : (inner r+d)/2≤ g r := by
  have hn : 0< min d (2*g r-d) := by simpa [inner] using h
  have h' : inner r≤2*g r-d := by
    unfold inner
    rw [max_eq_right hn.le]
    exact min_le_right _ _
  linarith only [h']

theorem g_mono {a b : ℝ} (ha : 0< a) (hab : a≤ b) (hb : b≤ J) : g a≤ g b := by
  unfold g angle
  apply Real.arccos_le_arccos
  unfold q
  have hR : 0< R := by norm_num [R]
  apply (div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) (ha.trans_le hab)) hR)
    (mul_pos (mul_pos (by norm_num) ha) hR)).2
  have hJ : 0< J := by norm_num [J]
  have habJ : a≤ J := hab.trans hb
  have hm : a*b≤ J*J := mul_le_mul habJ hb (ha.le.trans hab) hJ.le
  have hn : 0≤ R^2-4-a*b := by nlinarith only [hm,show J*J≤ R^2-4 by norm_num [J,R]]
  have hh := mul_nonneg (show 0≤2*R by norm_num [R]) (mul_nonneg (sub_nonneg.mpr hab) hn)
  nlinarith only [hh]

theorem charge_mono {a b : ℝ} (ha : 0< a) (hab : a≤ b) (hb : b≤ J) :
    inner a≤ inner b := by
  unfold inner
  have h := g_mono ha hab hb
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith only [h]))

theorem inner_minimum {r : ℝ} (hR : 1≤ r) (hp : 0 < inner r) : 3< r := by
  by_contra! h
  have he : g r=0 := by
    apply angle_zero_of_diff (by linarith only [hR]) (by norm_num [R])
    linarith only [h,show (5:ℝ)≤ R by norm_num [R]]
  have hi := inner_le_theta hp
  rw [he] at hi
  linarith only [hp,d_pos,hi]

theorem inner_pair {a b : ℝ} (ha : 3≤ a) (hb : 3≤ b) (hA : a≤ J) (hB : b≤ J) :
    d≤ angle a b := by
  have h0 : D 3 J (gamma 127850)≤4 := by
    have ha' : rad 3000 = 3 := by norm_num [rad]
    rw [← ha']
    exact row_to_chord (a:=3000) (b:=4216) (k:=127850) (by decide)
  have h1 : D J J (gamma 127850)≤4 := by
    simpa [rad,J] using row_to_chord (a:=4216) (b:=4216) (k:=127850) (by decide)
  rcases le_total a b with h|h
  · exact angle_table_endpoint (by linarith only [ha]) h hB ⟨ha,hA⟩ (by decide) h0 h1
  · rw [angle_swap]
    exact angle_table_endpoint (by linarith only [hb]) h hA ⟨hb,hB⟩ (by decide) h0 h1

theorem boundary_pair : d≤ angle R R := by
  have h : D R R (gamma 127850)≤4 := by
    simpa [rad,R] using row_to_chord (a:=5013) (b:=5013) (k:=127850) (by decide)
  exact angle_table_endpoint (by norm_num [R]) le_rfl le_rfl ⟨le_rfl,le_rfl⟩ (by decide) h h

theorem pair_charge {a b : ℝ} (ha : 1≤ a) (hb : 1≤ b)
    (hA : a=R ∨ a≤ J) (hB : b=R ∨ b≤ J)
    (hp : 0< weight a) (hq : 0< weight b) :
    weight a/2+weight b/2≤ angle a b := by
  have hJR : J< R := by norm_num [J,R]
  rcases hA with rfl|hA <;> rcases hB with rfl|hB
  · simpa [weight,add_self_div_two] using boundary_pair
  · have hne : b≠R := (lt_of_le_of_lt hB hJR).ne
    have hR : weight R=d := if_pos rfl
    have hq' : 0 < inner b := by simpa only [weight,if_neg hne] using hq
    have hh := inner_le_theta hq'
    unfold g at hh
    rw [hR,weight,if_neg hne,angle_swap R b]
    linarith only [hh]
  · have hne : a≠R := (lt_of_le_of_lt hA hJR).ne
    have hR : weight R=d := if_pos rfl
    have hp' : 0 < inner a := by simpa only [weight,if_neg hne] using hp
    have hh := inner_le_theta hp'
    unfold g at hh
    rw [hR,weight,if_neg hne]
    linarith only [hh]
  · simp only [weight,if_neg (lt_of_le_of_lt hA hJR).ne,if_neg (lt_of_le_of_lt hB hJR).ne] at hp hq ⊢
    have hh := inner_pair (inner_minimum ha hp).le (inner_minimum hb hq).le hA hB
    linarith only [hh,inner_at_most a,inner_at_most b]

theorem circumference_charge {m : ℕ} (r θ : Fin m → ℝ) (hr : ∀ i, 1≤ r i)
    (hCut : ∀ i, r i=R ∨ r i≤ J) (hθ : ∀ i, 0≤ θ i ∧ θ i≤ Real.pi)
    (hD : ∀ i j, i≠j → 4≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
       4≤ D (r i) (r j) (-Real.cos (θ j-θ i))) :
    (∑ i, weight (r i))≤ Real.pi := by
  apply filtered_circumference θ
  · intro i
    by_cases h : r i=R
    · simpa only [weight,if_pos h] using And.intro d_pos.le d_le_pi
    · simpa only [weight,if_neg h] using
        And.intro (inner_nonnegative (r i)) ((inner_at_most (r i)).trans d_le_pi)
  · intro i j hij hi hj hijθ
    have hal := arccos_gap (by linarith only [hr i]) (by linarith only [hr j])
      (hθ i).1 (hθ j).2 hijθ (hD i j hij)
    have hw := pair_charge (hr i) (hr j) (hCut i) (hCut j) hi hj
    exact ⟨hw.trans hal.1,(by simpa only [add_comm (weight (r j)/2)] using hw.trans hal.2)⟩

def tick : ℝ := Real.pi/1000000
def intCharge (k : ℤ) : ℤ := max 0 (min 127850 (2*k-127850))

theorem tick_pos : 0< tick := div_pos Real.pi_pos (by norm_num)

theorem tick_d : tick * 127850=d := by
  unfold tick d
  ring

theorem int_charge_le_inner {k : ℤ} {r : ℝ} (h : tick*(k:ℝ)≤ g r) :
    tick*(intCharge k : ℝ)≤ inner r := by
  unfold intCharge
  rw [Int.cast_max,Int.cast_min,mul_max_of_nonneg _ _ tick_pos.le,
    mul_min_of_nonneg _ _ tick_pos.le,Int.cast_zero,mul_zero]
  unfold inner
  apply max_le_max le_rfl (min_le_min _ _)
  · exact tick_d.le
  · push_cast
    linarith only [h,tick_d]

theorem int_charge_from_lower {k : ℤ} {a r : ℝ} (h0 : 0< a) (h1 : a≤ r) (h2 : r≤ J)
    (h : tick*(k:ℝ)≤ g a) :
    tick*(intCharge k : ℝ)≤ weight r := by
  have hn : r≠R := (lt_of_le_of_lt h2 (by norm_num [J,R])).ne
  rw [weight,if_neg hn]
  exact (int_charge_le_inner h).trans (charge_mono h0 h1 h2)

theorem checked_integer_budget {m : ℕ} (r θ : Fin m → ℝ) (z : Fin m → ℤ)
    (hr : ∀ i, 1≤ r i) (hCut : ∀ i, r i=R ∨ r i≤ J)
    (hθ : ∀ i, 0≤ θ i ∧ θ i≤ Real.pi)
    (hD : ∀ i j, i≠j → 4≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
       4≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hz : ∀ i, tick*(z i:ℝ)≤ weight (r i)) :
    (∑ i, z i)≤1000000 := by
  have ht := circumference_charge r θ hr hCut hθ hD
  have hz' : (∑ i, tick*(z i:ℝ))≤(∑ i, weight (r i)) :=
    Finset.sum_le_sum (fun i _ => hz i)
  rw [← Finset.mul_sum,← Int.cast_sum] at hz'
  by_contra! h
  have h' : (1000000:ℝ)<((∑ i, z i):ℝ) := by exact_mod_cast h
  have hh := mul_lt_mul_of_pos_left h' tick_pos
  have hk : tick*1000000=Real.pi := by unfold tick; ring
  rw [hk,← Int.cast_sum] at hh
  exact (not_lt_of_ge (hz'.trans ht)) hh

end
end A023393Weight

namespace A023393M6
noncomputable section
open scoped BigOperators
open A023393AngleTick6 A023393M5 A023393Joint A023393Monge A023393Cycle
open A023393Weight

def scale : ℕ →+ ℝ where
  toFun x := A023393Weight.tick*(x:ℝ)
  map_zero' := by simp
  map_add' a b := by push_cast; ring

theorem scale_apply (x : ℕ) : scale x=A023393Weight.tick*(x:ℝ) := rfl

theorem scale_order {x y : ℕ} (h : x< y) : scale x< scale y := by
  simp only [scale_apply]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast h) tick_pos

theorem scale_turn : scale 1000000=Real.pi := by
  unfold scale A023393Weight.tick
  change Real.pi/1000000*1000000=Real.pi
  ring

theorem swap_w (T : TickTable) (B : Box) (i j : Fin 14) :
    w T B i j=w T B j i := by
  rcases lt_trichotomy i j with h | h | h
  · simp only [w,if_pos h.le,if_neg (not_le.mpr h)]
  · rw [h]
  · simp only [w,if_pos h.le,if_neg (not_le.mpr h)]

theorem angle_lower {T : TickTable} {B : Box} {r : Fin 14 → ℝ} (hT : tableOK T=true)
    (hB : B.Holds r) (hr : ∀ i, 1≤ r i) (hm : Monotone r)
    (i j : Fin 14) : scale (w T B i j)≤ angle (r i) (r j) := by
  have hh (a b : Fin 14) (hab : a≤ b) : scale (w T B a b)≤ angle (r a) (r b) := by
    let k := w T B a b
    by_cases hk : k=0
    · rw [show w T B a b=0 from hk, map_zero]
      exact Real.arccos_nonneg _
    · have hk1 : 0< k := Nat.pos_of_ne_zero hk
      have hka : k≤ look T (B.L a) (B.H b) := by
        change w T B a b≤ look T (B.L a) (B.H b)
        rw [w,if_pos hab,rawW]
        exact min_le_left _ _
      have hkb : k≤ look T (min (B.H a) (B.H b)) (B.H b) := by
        change w T B a b≤ look T (min (B.H a) (B.H b)) (B.H b)
        rw [w,if_pos hab,rawW]
        exact min_le_right _ _
      have h1 := read_bound hT hk1 hka
      have h2 := read_bound hT hk1 hkb
      have hb := (hB b).2
      have ha := (hB a).1
      have hba := hm hab
      have hu : r a≤ rad (min (B.H a) (B.H b)) := by
        rw [rad_min]
        exact le_min (hB a).2 (hba.trans hb)
      have hPos : 0< r a := by linarith only [hr a]
      have hAng := angle_table_endpoint hPos hba hb ⟨ha,hu⟩ h1.1 h1.2 h2.2
      change scale k ≤ _
      rw [scale_apply, A023393Weight.tick, mul_comm]
      exact (mul_div_assoc (k:ℝ) Real.pi 1000000).symm.le.trans hAng
  rcases le_total i j with h|h
  · exact hh i j h
  · rw [swap_w T B i j,angle_swap (r i) (r j)]
    exact hh j i h

def Pos (B : Box) : Prop := ∀ i, 0< B.L i

theorem positive_left {B : Box} (h : Pos B) (i : Fin 14) (p : ℕ) : Pos (goLeft B i p) := h

theorem positive_right {B : Box} (h : Pos B) (i : Fin 14) (p : ℕ) : Pos (goRight B i p) := by
  intro j
  change 0 < (if i≤ j then max (B.L j) p else B.L j)
  by_cases hij : i≤ j
  · simp only [if_pos hij]
    exact (h j).trans_le (le_max_left _ _)
  · simpa only [if_neg hij] using h j

structure Fits (r θ : Fin 14 → ℝ) : Prop where
  lower : ∀ i, 1≤ r i
  mono : Monotone r
  domain : ∀ i, r i=R ∨ r i≤ J
  arc : ∀ i, 0≤ θ i ∧ θ i≤ Real.pi
  chord : ∀ i j, i≠j → 4≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
       4≤ D (r i) (r j) (-Real.cos (θ j-θ i))

def cellCharge (T : TickTable) (B : Box) (i : Fin 14) : ℤ :=
  if B.L i=5013 then 127850 else intCharge (look T (B.L i) 5013 : ℤ)

theorem boundary_tick_lower {T : TickTable} {l : ℕ} (hT : tableOK T=true)
    (hl : 0< rad l) (hR : rad l≤ R) :
    A023393Weight.tick*((look T l 5013:ℤ):ℝ)≤ g (rad l) := by
  let k := look T l 5013
  by_cases hk : k=0
  · change A023393Weight.tick * ((k:ℤ):ℝ)≤_
    rw [hk]
    simp only [Nat.cast_zero,Int.cast_zero,mul_zero]
    exact Real.arccos_nonneg _
  · have h1 := read_bound hT (Nat.pos_of_ne_zero hk) (show k≤ look T l 5013 from le_rfl)
    have hD : D (rad l) R (gamma k)≤4 := h1.2
    have h2 := angle_table_endpoint hl hR le_rfl ⟨le_rfl,le_rfl⟩ h1.1 hD hD
    change A023393Weight.tick * ((k:ℤ):ℝ)≤_
    rw [Int.cast_natCast,A023393Weight.tick,mul_comm]
    unfold g
    exact (mul_div_assoc (k:ℝ) Real.pi 1000000).symm.le.trans h2

theorem outer_rad_eq : rad 5013=R := by norm_num [rad,R]
theorem inner_rad_eq : rad 4216=J := by norm_num [rad,J]
theorem outer_weight_eq : weight R=d := if_pos rfl

theorem cell_charge_le {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T=true) (hP : Fits r θ) (hB : B.Holds r) (hPos : Pos B)
    (i : Fin 14) : A023393Weight.tick*(cellCharge T B i : ℝ)≤ weight (r i) := by
  have hJR : J< R := by norm_num [J,R]
  have hl : 0< rad (B.L i) := div_pos (by exact_mod_cast hPos i) (by norm_num)
  have hCap : r i≤ R := (hP.domain i).elim (fun he => he.le) (fun he => he.trans hJR.le)
  have hh := boundary_tick_lower hT hl ((hB i).1.trans hCap)
  by_cases h : B.L i=5013
  · have hL : R≤ r i := by simpa only [h,outer_rad_eq] using (hB i).1
    have he : r i=R := le_antisymm hCap hL
    simpa only [cellCharge,if_pos h,he,outer_weight_eq,Int.cast_ofNat] using tick_d.le
  · simp only [cellCharge,if_neg h]
    rcases hP.domain i with he | he
    · have hs := (int_charge_le_inner hh).trans (inner_at_most (rad (B.L i)))
      simpa only [he,outer_weight_eq] using hs
    · exact int_charge_from_lower hl (hB i).1 he hh

theorem weight_drops {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T=true) (hP : Fits r θ) (hB : B.Holds r) (hPos : Pos B)
    (hh : 1000000<(∑ i,cellCharge T B i)) : False := by
  have h := checked_integer_budget r θ (cellCharge T B) hP.lower hP.domain hP.arc
    hP.chord (cell_charge_le hT hP hB hPos)
  exact (not_lt_of_ge h) hh

def subR {s n : ℕ} (h : s+n+2≤14) (r : Fin 14 → ℝ) (i : Fin (n+2)) : ℝ :=
  r (insideIndex s h i)

theorem subMono {s n : ℕ} {h : s+n+2≤14} {r : Fin 14 → ℝ} (hm : Monotone r) :
    Monotone (subR h r) := by
  intro i j hij
  apply hm
  exact Fin.mk_le_mk.mpr (Nat.add_le_add_left hij s)

def revLow (T : TickTable) (B : Box) {s n : ℕ} (h : s+n+2≤14) : ℕ :=
  ∑ i : Fin (n+2), w T B (insideIndex s h i) (insideIndex s h (Fin.rev i))

theorem revLow_bound {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T=true) (hP : Fits r θ) (hB : B.Holds r)
    {s n : ℕ} (h : s+n+2≤14) : scale (revLow T B h)≤ Real.pi := by
  have hc := reverse_gap_any (subR h r) (subR h θ) (subMono hP.mono)
    (fun i => hP.lower _) (fun i => hP.arc _)
    (fun i j hn => hP.chord _ _ (fun he => hn (insideIndex_inj h he)))
  unfold revLow
  rw [map_sum]
  exact (Finset.sum_le_sum (fun _ _ => angle_lower hT hB hP.lower hP.mono _ _)).trans hc

def plusTour {α : Type} [AddCommMonoid α] (A : ℕ → ℕ → α) (k : ℕ) : α :=
  A 0 (k-1) + (if k%2=0 then A (k/2-1) (k/2) else 0) +
    ∑ i∈outerCuts k, (A i (flip k i)+A (i+1) (k-1-i))

theorem map_plus {α β : Type} [AddCommMonoid α] [AddCommMonoid β] (f : α →+ β)
    (A : ℕ → ℕ → α) (k : ℕ) :
    f (plusTour A k)=plusTour (fun i j => f (A i j)) k := by
  unfold plusTour
  rw [map_add,map_add,map_sum]
  congr 1
  · split <;> simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [map_add]

theorem plus_mono (A B : ℕ → ℕ → ℝ) (h : ∀ i j, A i j≤ B i j) (k : ℕ) :
    plusTour A k≤ plusTour B k := by
  unfold plusTour
  refine add_le_add (add_le_add (h _ _) ?_) ?_
  · split <;> first | exact h _ _ | exact le_rfl
  · exact Finset.sum_le_sum (fun _ _ => add_le_add (h _ _) (h _ _))

theorem plus_eq (A : ℕ → ℕ → ℝ) (k : ℕ) (hk : 2≤ k) (h : ∀ i j, A i j=A j i) :
    plusTour A k = cost A (Fin.revPerm : Equiv.Perm (Fin k)) + bonus A k := by
  by_cases he : k%2=0
  · let m := k/2-1
    have hm : k=(m+1)+(m+1) := by dsimp [m]; omega
    rw [hm,even_positive_formula m h]
    have hm0 : ((m+1)+(m+1))%2=0 := by omega
    have hm1 : ((m+1)+(m+1))/2=m+1 := by omega
    have hm2 : m+1-1=m := by omega
    have hm3 : (m+1)+(m+1)-1-m=m+1 := by omega
    simp only [plusTour,hm0,if_true,hm1,hm2,hm3,diag,crossings,crossed,Nat.sub_zero]
  · let m := k/2
    have hm : k=(m+1)+m := by dsimp [m]; omega
    rw [hm,odd_positive_formula m h]
    have hm0 : ((m+1)+m)%2≠0 := by omega
    simp only [plusTour,hm0,if_false,add_zero,diag,crossings,crossed,Nat.sub_zero]

def cutEdge (T : TickTable) (B : Box) {s n : ℕ} (h : s+n+2≤14) (i j : ℕ) : ℕ :=
  w T B (insideIndex s h (ruler (n+1) i)) (insideIndex s h (ruler (n+1) j))

def cycLow (T : TickTable) (B : Box) {s n : ℕ} (h : s+n+2≤14) : ℕ :=
  plusTour (cutEdge T B h) (n+2)

def BlockNarrow (B : Box) {s n : ℕ} (h : s+n+2≤14) : Prop :=
  B.H (insideIndex s h (Fin.last (n+1))) < B.L (insideIndex s h 0)+2000

instance {s n : ℕ} (B : Box) (h : s+n+2≤14) : Decidable (BlockNarrow B h) := inferInstanceAs (Decidable (_<_))

theorem cycLow_bound {T : TickTable} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T=true) (hP : Fits r θ) (hB : B.Holds r)
    {s n : ℕ} (h : s+n+2≤14) (hW : BlockNarrow B h) : scale (cycLow T B h)≤ Real.pi := by
  let rr := subR h r
  let tt := subR h θ
  have hm : Monotone rr := subMono hP.mono
  have hU : rr (Fin.last (n+1)) - rr 0 < 2 := by
    have h1 := (hB (insideIndex s h (Fin.last (n+1)))).2
    have h2 := (hB (insideIndex s h 0)).1
    have hl : (B.H (insideIndex s h (Fin.last (n+1))):ℝ) <
        (B.L (insideIndex s h 0):ℝ)+2000 := by exact_mod_cast hW
    dsimp only [rr,subR]
    unfold rad at h1 h2
    linarith only [h1,h2,hl]
  have hs (i j : Fin (n+2)) : rr i-rr j<2 :=
    (sub_le_sub (hm (Fin.le_last i)) (hm (Fin.zero_le j))).trans_lt hU
  have hc := physical_cycle_lower_bound rr tt (fun i => hP.lower (insideIndex s h i)) hm
    hs (fun i => hP.arc (insideIndex s h i))
    (fun i j hn => hP.chord _ _ (fun he => hn (insideIndex_inj h he)))
  rw [← plus_eq (radiusCost rr) (n+2) (by omega) (cost_symm rr)] at hc
  unfold cycLow
  rw [map_plus]
  exact (plus_mono _ _ (fun i j => angle_lower hT hB hP.lower hP.mono _ _) _).trans hc

end
end A023393M6

namespace A023393M6
noncomputable section
open scoped BigOperators
open A023393AngleTick6 A023393M5 A023393Weight

inductive FiniteTree where
  | radial
  | charged
  | reversed (start n : ℕ)
  | cycled (start n : ℕ)
  | split (i : Fin 14) (p : ℕ) (lt rt : FiniteTree)

def check6 (T : TickTable) (B : Box) : FiniteTree → Bool
  | .radial => decide ((B.H 0)^2+(B.H 1)^2<4000000)
  | .charged => decide ((1000000:ℤ)<∑ i, cellCharge T B i)
  | .reversed s n =>
    if h : s+n+2≤14 then decide (1000000< revLow T B h) else false
  | .cycled s n =>
    if h : s+n+2≤14 then
      decide (BlockNarrow B h) && decide (1000000< cycLow T B h)
    else false
  | .split i p l r => check6 T (goLeft B i p) l && check6 T (goRight B i p) r

def NoBox (B : Box) : Prop := ∀ r θ : Fin 14 → ℝ, Fits r θ → B.Holds r → Pos B → False

theorem glue (B : Box) (i : Fin 14) (p : ℕ) (hl : NoBox (goLeft B i p))
    (hr : NoBox (goRight B i p)) : NoBox B := by
  intro r θ hP hB hPos
  rcases le_total (r i) (rad p) with h | h
  · exact hl r θ hP (left_holds hB hP.mono i p h) (positive_left hPos i p)
  · exact hr r θ hP (right_holds hB hP.mono i p h) (positive_right hPos i p)

theorem check6_sound (T : TickTable) (tr : FiniteTree) (hT : tableOK T=true) :
    ∀ B, check6 T B tr=true → NoBox B := by
  induction tr with
  | radial =>
    intro B hc r θ hP hB _
    exact opposite_radial_no hB hP.lower hP.chord (of_decide_eq_true hc)
  | charged =>
    intro B hc r θ hP hB hPos
    exact weight_drops hT hP hB hPos (of_decide_eq_true hc)
  | reversed s n =>
    intro B hc r θ hP hB _
    by_cases h : s+n+2≤14
    · rw [check6,dif_pos h,decide_eq_true_eq] at hc
      have hh := scale_order hc
      rw [scale_turn] at hh
      exact (not_lt_of_ge (revLow_bound hT hP hB h)) hh
    · simp only [check6,dif_neg h,Bool.false_eq_true] at hc
  | cycled s n =>
    intro B hc r θ hP hB _
    by_cases h : s+n+2≤14
    · simp only [check6,dif_pos h,Bool.and_eq_true,decide_eq_true_eq] at hc
      have hh := scale_order hc.2
      rw [scale_turn] at hh
      exact (not_lt_of_ge (cycLow_bound hT hP hB h hc.1)) hh
    · simp only [check6,dif_neg h,Bool.false_eq_true] at hc
  | split i p l r hl hr =>
    intro B hc
    rw [check6,Bool.and_eq_true] at hc
    exact glue B i p (hl _ hc.1) (hr _ hc.2)

theorem box_congr (A B : Box) (hL : ∀ i, A.L i=B.L i) (hH : ∀ i, A.H i=B.H i) : A=B := by
  cases A
  cases B
  simp only [Box.mk.injEq]
  exact ⟨funext hL,funext hH⟩

def initialBox6 : Box :=
  ⟨fun i => if i.val<8 then 1000 else 5013,fun i => if i.val<8 then 4216 else 5013⟩

theorem initial_pos : Pos initialBox6 := by
  intro i
  by_cases hi : i.val<8 <;> simp [initialBox6,hi]

theorem initial_domain {r : Fin 14 → ℝ} (h : initialBox6.Holds r) (i : Fin 14) :
    r i=R ∨ r i≤ J := by
  by_cases hi : i.val<8
  · exact Or.inr (by simpa only [initialBox6,if_pos hi,inner_rad_eq] using (h i).2)
  · have h0 := h i
    simp only [initialBox6,if_neg hi,outer_rad_eq] at h0
    exact Or.inl (le_antisymm h0.2 h0.1)

theorem sorted_from_closed (hRoot : NoBox initialBox6) (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1≤ r i) (hm : Monotone r) (hb : initialBox6.Holds r)
    (hθ : ∀ i, 0≤ θ i ∧ θ i≤ Real.pi)
    (hD : ∀ i j, i≠j → 4≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4≤ D (r i) (r j) (-Real.cos (θ j-θ i))) : False :=
  hRoot r θ ⟨hr,hm,initial_domain hb,hθ,hD⟩ hb initial_pos

end
end A023393M6

namespace A023393M6
open A023393M5
def packedBox (l h : Array ℕ) : Box :=
  ⟨fun i => if i.val < 8 then l[i.val]?.getD 0 else 5013,
   fun i => if i.val < 8 then h[i.val]?.getD 0 else 5013⟩

def xE : TickTable := .empty
def xN (a b k : ℕ) (l r : TickTable) : TickTable := .node ⟨a,b,k⟩ l r
def yR : FiniteTree := .radial
def yC : FiniteTree := .charged
def yV (s n : ℕ) : FiniteTree := .reversed s n
def yY (s n : ℕ) : FiniteTree := .cycled s n
def yS (i : Fin 14) (p : ℕ) (l r : FiniteTree) : FiniteTree := .split i p l r

end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB000 : Box := packedBox #[1000,1000,1000,1000,1000,1000,1000,1000] #[2600,2600,2600,2600,2600,4216,4216,4216]
def pieceT000: TickTable := xN 2600 2600 251330 (xN 1000 2600 242725 xE xE) xE
set_option maxRecDepth 60000 in
theorem pieceT000_valid : tableOK pieceT000 = true := by decide +kernel
def pieceTree000 : FiniteTree := yV 0 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree000_ok : check6 pieceT000 pieceB000 pieceTree000 = true := by decide +kernel
theorem pieceQ000 : NoBox pieceB000 := check6_sound pieceT000 pieceTree000 pieceT000_valid pieceB000 pieceTree000_ok
def pieceB001 : Box := packedBox #[1000,1000,1000,1000,2600,2600,2600,2600] #[2600,2600,2600,2600,4216,4216,4216,4216]
def pieceT001: TickTable := xN 2600 2600 251330 (xN 2200 2600 268711 (xN 1800 1800 374957 (xN 1000 2600 242725 (xN 1000 2200 362643 (xN 1000 1800 478562 xE xE) xE) (xN 1400 2600 275455 xE xE)) (xN 1800 3400 155957 (xN 1800 2600 278505 xE xE) (xN 2200 2200 300390 xE xE))) (xN 2400 2600 260806 (xN 2200 3500 176600 (xN 2200 3400 188979 xE xE) (xN 2200 3800 133073 xE xE)) (xN 2400 3800 151984 (xN 2400 3200 214581 xE xE) (xN 2400 4000 124063 xE xE)))) (xN 3200 5013 67232 (xN 2600 4000 142154 (xN 2600 3500 191328 (xN 2600 3400 199490 (xN 2600 3200 214581 xE xE) xE) (xN 2600 3800 163829 xE xE)) (xN 3200 3500 190922 (xN 3200 3200 202331 xE xE) (xN 3200 3800 176401 xE xE))) (xN 3500 3800 174775 (xN 3400 5013 91483 (xN 3400 3400 190050 xE xE) (xN 3500 3500 184460 xE xE)) (xN 3800 5013 116621 (xN 3500 5013 99803 xE xE) (xN 4000 5013 123352 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT001_valid : tableOK pieceT001 = true := by decide +kernel
def pieceTree001 : FiniteTree := yS 0 1800 (yS 7 3400 (yS 2 1800 (yV 0 1) (yV 2 4)) (yS 2 1800 (yV 0 1) (yS 6 3400 (yS 0 1400 (yS 1 1800 (yS 1 1400 yR (yV 0 2)) (yS 1 2200 (yV 0 2) (yV 1 3))) (yV 0 2)) (yS 0 1400 (yS 5 3400 (yS 2 2200 (yV 0 2) (yS 1 1800 (yS 1 1400 yR (yV 0 2)) (yS 1 2200 (yV 0 2) (yV 1 3)))) (yS 5 3800 (yS 1 1800 (yS 1 1400 yR (yV 0 2)) (yS 6 3800 (yS 4 3200 (yS 1 2200 (yV 0 2) (yS 7 3800 (yV 1 5) (yS 1 2400 (yV 0 2) (yV 1 4)))) (yS 1 2200 (yV 0 2) (yS 7 3800 (yS 4 3500 (yY 1 5) yC) (yS 4 3500 (yS 7 4000 (yS 1 2400 (yV 0 2) (yV 1 5)) yC) yC)))) yC)) yC)) (yV 0 2))))) (yV 0 2)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree001_ok : check6 pieceT001 pieceB001 pieceTree001 = true := by decide +kernel
theorem pieceQ001 : NoBox pieceB001 := check6_sound pieceT001 pieceTree001 pieceT001_valid pieceB001 pieceTree001_ok
def pieceB002 : Box := packedBox #[1000,1000,1000,2600,2600,2600,2600,2600] #[1600,1600,2200,3400,4216,4216,4216,4216]
def pieceT002: TickTable := xN 1600 1600 429714 (xN 1000 2200 362643 (xN 1000 1600 543350 xE xE) xE) (xN 1600 2200 339548 xE xE)
set_option maxRecDepth 60000 in
theorem pieceT002_valid : tableOK pieceT002 = true := by decide +kernel
def pieceTree002 : FiniteTree := yV 0 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree002_ok : check6 pieceT002 pieceB002 pieceTree002 = true := by decide +kernel
theorem pieceQ002 : NoBox pieceB002 := check6_sound pieceT002 pieceTree002 pieceT002_valid pieceB002 pieceTree002_ok
def pieceB003 : Box := packedBox #[1000,1600,1600,2600,2600,2600,2600,2600] #[2200,2200,2200,3400,3400,3400,3400,3400]
def pieceT003: TickTable := xN 2600 3400 199490 (xN 2200 3400 188979 (xN 1600 3400 119678 xE xE) xE) (xN 3400 3400 190050 xE xE)
set_option maxRecDepth 60000 in
theorem pieceT003_valid : tableOK pieceT003 = true := by decide +kernel
def pieceTree003 : FiniteTree := yV 1 5
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree003_ok : check6 pieceT003 pieceB003 pieceTree003 = true := by decide +kernel
theorem pieceQ003 : NoBox pieceB003 := check6_sound pieceT003 pieceTree003 pieceT003_valid pieceB003 pieceTree003_ok
def pieceB004 : Box := packedBox #[1000,1600,1600,2600,2600,2600,2600,3400] #[1900,1900,1900,3400,4216,4216,4216,4216]
def pieceT004: TickTable := xN 1600 1900 383793 (xN 1000 1900 448559 xE xE) (xN 1900 1900 352834 xE xE)
set_option maxRecDepth 60000 in
theorem pieceT004_valid : tableOK pieceT004 = true := by decide +kernel
def pieceTree004 : FiniteTree := yV 0 1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree004_ok : check6 pieceT004 pieceB004 pieceTree004 = true := by decide +kernel
theorem pieceQ004 : NoBox pieceB004 := check6_sound pieceT004 pieceTree004 pieceT004_valid pieceB004 pieceTree004_ok
def pieceB005 : Box := packedBox #[1000,1600,1900,2600,2600,2600,2600,3400] #[2200,2200,2200,3400,3400,3400,3400,4216]
def pieceT005: TickTable := xN 1900 1900 352834 (xN 1600 1900 383793 (xN 1450 2200 347398 (xN 1000 2200 362643 xE xE) xE) (xN 1675 3400 136031 (xN 1675 2200 335279 xE xE) xE)) (xN 2600 3400 199490 (xN 2200 3400 188979 (xN 1900 3400 167601 xE xE) xE) (xN 3400 3400 190050 xE xE))
set_option maxRecDepth 60000 in
theorem pieceT005_valid : tableOK pieceT005 = true := by decide +kernel
def pieceTree005 : FiniteTree := yS 1 1900 (yS 0 1450 (yV 0 1) (yS 0 1675 (yV 0 1) (yV 0 5))) (yV 1 4)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree005_ok : check6 pieceT005 pieceB005 pieceTree005 = true := by decide +kernel
theorem pieceQ005 : NoBox pieceB005 := check6_sound pieceT005 pieceTree005 pieceT005_valid pieceB005 pieceTree005_ok
def pieceB006 : Box := packedBox #[1000,1600,1900,2600,2600,2600,3400,3400] #[1900,1900,2200,3400,3400,3400,4216,4216]
def pieceT006: TickTable := xN 1900 3400 167601 (xN 1775 2200 329276 (xN 1675 1900 376058 (xN 1450 3000 195976 (xN 1450 2200 347398 (xN 1000 2200 362643 xE xE) xE) (xN 1600 2200 339548 (xN 1600 1900 383793 xE xE) xE)) (xN 1675 3200 180307 (xN 1675 2200 335279 (xN 1675 2050 355657 xE xE) xE) (xN 1675 3300 159516 xE xE))) (xN 1900 2050 337198 (xN 1775 3600 103477 (xN 1775 3400 152525 (xN 1775 3300 172278 xE xE) xE) (xN 1900 1900 352834 xE xE)) (xN 1900 3200 199448 (xN 1900 3000 227508 (xN 1900 2200 321319 xE xE) xE) (xN 1900 3300 184119 xE xE)))) (xN 3200 3700 181590 (xN 2200 3400 188979 (xN 2050 3400 180315 (xN 2050 3300 194058 (xN 1900 3600 129110 xE xE) xE) (xN 2200 3300 200629 (xN 2050 3700 131566 xE xE) xE)) (xN 3200 3400 195073 (xN 2200 3700 148944 (xN 2200 3600 163333 xE xE) xE) (xN 3200 3600 186428 xE xE))) (xN 3400 3700 179840 (xN 3400 3400 190050 (xN 3300 5013 81005 (xN 3200 5013 67232 xE xE) xE) (xN 3400 3600 183586 xE xE)) (xN 3800 5013 116621 (xN 3700 5013 112080 (xN 3600 5013 106552 xE xE) xE) (xN 4000 5013 123352 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT006_valid : tableOK pieceT006 = true := by decide +kernel
def pieceTree006 : FiniteTree := yS 0 1450 (yV 0 1) (yS 7 3800 (yS 3 3000 (yV 0 2) (yS 0 1675 (yV 0 1) (yS 3 3200 (yV 0 2) (yS 7 3600 (yV 2 4) (yS 2 2050 (yV 0 1) (yS 6 3600 (yS 0 1775 (yV 0 1) (yV 0 5)) (yS 0 1775 (yV 0 1) (yS 7 3700 (yV 2 4) (yS 3 3300 (yY 0 4) yC))))))))) (yS 3 3000 (yV 0 2) (yS 6 3800 (yS 0 1675 (yV 0 1) (yS 7 4000 (yS 3 3200 (yV 0 2) (yS 6 3600 (yS 0 1775 (yV 0 1) (yV 0 5)) (yS 5 3300 (yV 0 4) yC))) (yS 3 3200 (yV 0 2) (yS 6 3600 (yS 0 1775 (yV 0 1) (yV 0 5)) (yS 5 3300 (yV 0 4) yC))))) (yS 0 1675 (yV 0 1) (yS 7 4000 (yS 3 3200 (yV 0 2) (yS 2 2050 (yV 0 1) (yS 5 3300 (yV 0 4) yC))) (yS 3 3200 (yV 0 2) yC))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree006_ok : check6 pieceT006 pieceB006 pieceTree006 = true := by decide +kernel
theorem pieceQ006 : NoBox pieceB006 := check6_sound pieceT006 pieceTree006 pieceT006_valid pieceB006 pieceTree006_ok
def pieceB007 : Box := packedBox #[1000,1600,1900,2600,2600,3400,3400,3400] #[1900,1900,2200,3400,4216,4216,4216,4216]
def pieceT007: TickTable := xN 1900 2200 321319 (xN 1675 2200 335279 (xN 1600 2200 339548 (xN 1450 3000 195976 (xN 1450 2200 347398 (xN 1000 2200 362643 xE xE) xE) (xN 1600 1900 383793 xE xE)) (xN 1675 1900 376058 (xN 1675 1775 393247 xE xE) (xN 1675 2050 355657 xE xE))) (xN 1775 2200 329276 (xN 1675 3300 159516 (xN 1675 3200 180307 xE xE) (xN 1775 1775 380963 xE xE)) (xN 1900 1900 352834 (xN 1775 3300 172278 xE xE) (xN 1900 2050 337198 xE xE)))) (xN 3200 5013 67232 (xN 2050 3600 149464 (xN 1900 3300 184119 (xN 1900 3200 199448 (xN 1900 3000 227508 xE xE) xE) (xN 2050 3300 194058 xE xE)) (xN 2200 3600 163333 (xN 2200 3300 200629 xE xE) (xN 3200 3600 186428 xE xE))) (xN 3600 3600 179194 (xN 3400 3600 183586 (xN 3300 5013 81005 xE xE) (xN 3400 5013 91483 xE xE)) (xN 3800 5013 116621 (xN 3600 5013 106552 xE xE) (xN 4000 5013 123352 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT007_valid : tableOK pieceT007 = true := by decide +kernel
def pieceTree007 : FiniteTree := yS 0 1450 (yV 0 1) (yS 4 3400 (yS 5 3800 (yS 7 3800 (yS 3 3000 (yV 0 2) (yS 0 1675 (yV 0 1) (yS 3 3200 (yV 0 2) (yS 7 3600 (yS 2 2050 (yV 0 1) (yV 2 4)) (yS 5 3600 (yS 6 3600 (yS 2 2050 (yV 0 1) (yS 1 1775 (yV 0 1) (yS 4 3300 (yY 0 3) yC))) yC) yC))))) (yS 6 3800 (yS 4 3000 (yV 0 2) (yS 3 3000 (yV 0 2) (yS 0 1675 (yV 0 1) (yS 3 3200 (yV 0 2) (yS 7 4000 (yS 5 3600 (yS 6 3600 (yS 2 2050 (yV 0 1) (yS 1 1775 (yV 0 1) (yS 4 3300 (yY 0 3) yC))) yC) yC) yC))))) yC)) yC) (yS 4 3800 (yS 7 3800 (yS 3 3000 (yV 0 2) (yS 0 1675 (yV 0 1) (yS 3 3200 (yV 0 2) (yS 7 3600 (yS 2 2050 (yV 0 1) (yV 2 4)) yC)))) yC) yC))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree007_ok : check6 pieceT007 pieceB007 pieceTree007 = true := by decide +kernel
theorem pieceQ007 : NoBox pieceB007 := check6_sound pieceT007 pieceTree007 pieceT007_valid pieceB007 pieceTree007_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB008 : Box := packedBox #[1000,1900,1900,2600,2600,2600,3400,3400] #[2200,2200,2200,3000,3000,3400,4216,4216]
def pieceT008: TickTable := xN 2200 3400 188979 (xN 1900 3400 167601 (xN 1900 3000 227508 xE xE) (xN 2200 3000 232231 xE xE)) (xN 3000 3000 216345 (xN 2600 3000 228195 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT008_valid : tableOK pieceT008 = true := by decide +kernel
def pieceTree008 : FiniteTree := yV 1 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree008_ok : check6 pieceT008 pieceB008 pieceTree008 = true := by decide +kernel
theorem pieceQ008 : NoBox pieceB008 := check6_sound pieceT008 pieceTree008 pieceT008_valid pieceB008 pieceTree008_ok
def pieceB009 : Box := packedBox #[1000,1900,1900,2600,3000,3000,3400,3400] #[1600,2200,2200,3400,3400,3400,4216,4216]
def pieceT009: TickTable := xN 2125 3400 185070 (xN 1900 2050 337198 (xN 1450 3200 144311 (xN 1375 3150 142136 (xN 1300 3000 171896 (xN 1300 2200 354139 (xN 1000 2200 362643 xE xE) xE) (xN 1375 2200 350926 xE xE)) (xN 1450 2200 347398 (xN 1450 2125 360304 xE xE) (xN 1450 3150 158550 xE xE))) (xN 1600 3000 211374 (xN 1600 2125 350585 (xN 1450 3300 111144 xE xE) (xN 1600 2200 339548 xE xE)) (xN 1600 3200 170851 (xN 1600 3150 181661 xE xE) (xN 1600 3300 147255 xE xE)))) (xN 2050 3250 200613 (xN 2050 2125 317834 (xN 1900 3200 199448 (xN 1900 3000 227508 (xN 1900 2200 321319 xE xE) xE) (xN 2050 2050 324393 xE xE)) (xN 2050 3150 213189 (xN 2050 2200 311163 xE xE) (xN 2050 3200 206985 xE xE))) (xN 2050 3700 131566 (xN 2050 3400 180315 (xN 2050 3300 194058 xE xE) (xN 2050 3600 149464 xE xE)) (xN 2125 2125 311908 (xN 2050 3800 110985 xE xE) (xN 2125 3300 197703 xE xE))))) (xN 3000 3400 198506 (xN 2200 3300 200629 (xN 2200 3000 232231 (xN 2125 4000 76166 (xN 2125 3800 123185 (xN 2125 3700 141078 xE xE) xE) (xN 2200 2200 300390 xE xE)) (xN 2200 3200 211667 (xN 2200 3150 216984 xE xE) (xN 2200 3250 206218 xE xE))) (xN 2200 4000 93882 (xN 2200 3600 163333 (xN 2200 3400 188979 xE xE) (xN 2200 3800 133073 xE xE)) (xN 3000 3200 208124 (xN 2600 3400 199490 xE xE) (xN 3000 3300 203488 xE xE)))) (xN 3300 3300 195995 (xN 3200 3400 195073 (xN 3150 5013 58353 (xN 3150 3250 202095 (xN 3000 3800 175004 xE xE) xE) (xN 3200 3200 202331 xE xE)) (xN 3250 3250 199112 (xN 3200 5013 67232 xE xE) (xN 3250 5013 74643 xE xE))) (xN 3600 5013 106552 (xN 3400 3400 190050 (xN 3300 5013 81005 xE xE) (xN 3400 3800 175757 xE xE)) (xN 3800 5013 116621 (xN 3700 5013 112080 xE xE) (xN 4000 5013 123352 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT009_valid : tableOK pieceT009 = true := by decide +kernel
def pieceTree009 : FiniteTree := yS 0 1300 (yV 0 1) (yS 7 3800 (yS 1 2050 (yV 0 1) (yV 1 5)) (yS 3 3000 (yY 0 2) (yS 6 3800 (yS 5 3200 (yV 1 3) (yS 7 4000 (yS 1 2050 (yV 0 1) (yS 6 3600 (yV 1 4) (yS 1 2125 (yS 4 3200 (yY 1 4) (yS 5 3300 (yV 1 4) (yS 3 3200 (yS 6 3700 (yV 1 4) yC) yC))) (yY 1 5)))) (yS 1 2050 (yV 0 1) (yS 6 3600 (yV 1 4) (yS 5 3300 (yV 1 4) yC))))) (yS 5 3200 (yV 1 3) (yS 7 4000 (yS 1 2050 (yV 0 1) (yS 4 3200 (yS 5 3300 (yV 1 3) yC) (yS 4 3300 (yS 3 3150 (yS 5 3300 (yS 0 1450 (yS 0 1375 (yV 0 1) (yY 0 2)) (yY 0 2)) yC) (yS 5 3300 (yS 0 1450 (yS 5 3250 (yV 1 3) yC) (yS 2 2125 (yV 0 1) (yV 0 4))) yC)) yC))) (yS 6 4000 (yS 4 3200 (yS 1 2050 (yV 0 1) (yS 0 1450 (yS 5 3300 (yV 1 3) yC) (yV 0 3))) yC) yC))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree009_ok : check6 pieceT009 pieceB009 pieceTree009 = true := by decide +kernel
theorem pieceQ009 : NoBox pieceB009 := check6_sound pieceT009 pieceTree009 pieceT009_valid pieceB009 pieceTree009_ok
def pieceB010 : Box := packedBox #[1600,1900,1900,2600,3000,3000,3400,3400] #[2200,2200,2200,3400,3400,3400,4216,4216]
def pieceT010: TickTable := xN 1975 3600 140314 (xN 1900 2050 337198 (xN 1600 3400 119678 (xN 1600 3000 211374 (xN 1600 2125 350585 (xN 1600 2050 361615 xE xE) (xN 1600 2200 339548 xE xE)) (xN 1600 3200 170851 (xN 1600 3150 181661 xE xE) (xN 1600 3300 147255 xE xE))) (xN 1750 3200 188007 (xN 1750 2125 340224 (xN 1750 2050 349602 xE xE) (xN 1750 2200 330809 xE xE)) (xN 1750 3600 96744 (xN 1750 3300 169406 xE xE) (xN 1900 1975 345040 xE xE)))) (xN 1900 3600 129110 (xN 1900 3150 206751 (xN 1900 2200 321319 (xN 1900 2125 329295 xE xE) (xN 1900 3000 227508 xE xE)) (xN 1900 3300 184119 (xN 1900 3200 199448 xE xE) (xN 1900 3400 167601 xE xE))) (xN 1975 3200 203627 (xN 1975 1975 337981 (xN 1900 3800 74146 xE xE) (xN 1975 2125 323629 xE xE)) (xN 1975 3400 174559 (xN 1975 3300 189580 xE xE) xE)))) (xN 2200 3800 133073 (xN 2050 3800 110985 (xN 2050 3200 206985 (xN 2050 2050 324393 (xN 1975 3800 95418 xE xE) (xN 2050 2200 311163 xE xE)) (xN 2050 3400 180315 (xN 2050 3300 194058 xE xE) (xN 2050 3600 149464 xE xE))) (xN 2200 3200 211667 (xN 2125 3800 123185 (xN 2125 3400 185070 xE xE) (xN 2200 2200 300390 xE xE)) (xN 2200 3400 188979 (xN 2200 3300 200629 xE xE) (xN 2200 3600 163333 xE xE)))) (xN 3400 3400 190050 (xN 3000 3800 175004 (xN 3000 3400 198506 (xN 2600 3400 199490 xE xE) (xN 3000 3600 187492 xE xE)) (xN 3200 5013 67232 (xN 3200 3400 195073 xE xE) (xN 3300 5013 81005 xE xE))) (xN 3600 5013 106552 (xN 3400 3800 175757 (xN 3400 3600 183586 xE xE) (xN 3400 5013 91483 xE xE)) (xN 4000 5013 123352 (xN 3800 5013 116621 xE xE) xE))))
set_option maxRecDepth 60000 in
theorem pieceT010_valid : tableOK pieceT010 = true := by decide +kernel
def pieceTree010 : FiniteTree := yS 0 1900 (yS 7 3800 (yS 1 2050 (yS 3 3000 (yV 0 2) (yS 1 1975 (yS 7 3600 (yV 2 4) (yS 2 2050 (yV 0 1) (yS 6 3600 (yY 1 4) (yS 2 2125 (yS 5 3200 (yY 0 2) (yS 3 3200 (yY 0 2) (yS 0 1750 (yV 0 1) (yS 3 3300 (yY 0 2) yC)))) (yY 1 5))))) (yY 1 5))) (yV 1 5)) (yS 3 3000 (yV 0 2) (yS 6 3800 (yS 4 3200 (yV 0 3) (yS 7 4000 (yS 5 3300 (yV 0 4) (yS 6 3600 (yS 2 2050 (yS 3 3200 (yY 0 2) (yS 0 1750 (yV 0 1) (yV 0 5))) (yY 1 4)) (yS 3 3200 (yS 2 2050 (yY 0 2) (yS 0 1750 (yY 0 2) (yY 0 2))) yC))) (yS 4 3300 (yS 6 3600 (yS 2 2050 (yS 3 3150 (yV 0 2) (yS 0 1750 (yV 0 1) (yY 0 2))) (yY 0 4)) (yS 5 3300 (yV 0 4) yC)) yC))) (yS 4 3200 (yV 0 3) (yS 7 4000 (yS 5 3300 (yV 0 4) yC) yC))))) (yV 0 4)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree010_ok : check6 pieceT010 pieceB010 pieceTree010 = true := by decide +kernel
theorem pieceQ010 : NoBox pieceB010 := check6_sound pieceT010 pieceTree010 pieceT010_valid pieceB010 pieceTree010_ok
def pieceB011 : Box := packedBox #[1000,1900,1900,2600,2600,3400,3400,3400] #[2200,2200,2200,3400,4216,4216,4216,4216]
def pieceT011: TickTable := xN 2200 3050 227259 (xN 1900 3050 220762 (xN 1600 3000 211374 (xN 1300 3000 171896 (xN 1300 2200 354139 (xN 1000 2900 117393 (xN 1000 2200 362643 xE xE) xE) (xN 1300 2900 199998 xE xE)) (xN 1600 2200 339548 (xN 1600 2050 361615 (xN 1300 3050 156345 xE xE) xE) (xN 1600 2900 229533 xE xE))) (xN 1900 2050 337198 (xN 1600 3200 170851 (xN 1600 3175 176325 (xN 1600 3050 201850 xE xE) xE) (xN 1900 1975 345040 xE xE)) (xN 1900 2900 240556 (xN 1900 2200 321319 xE xE) (xN 1900 3000 227508 xE xE)))) (xN 2050 2050 324393 (xN 1900 3600 129110 (xN 1900 3350 176030 (xN 1900 3200 199448 (xN 1900 3175 203127 xE xE) xE) (xN 1900 3500 149491 xE xE)) (xN 1975 3600 140314 (xN 1975 1975 337981 (xN 1900 3800 74146 xE xE) xE) (xN 1975 3800 95418 xE xE))) (xN 2050 3800 110985 (xN 2050 3350 187300 (xN 2050 3200 206985 (xN 2050 2200 311163 xE xE) xE) (xN 2050 3600 149464 xE xE)) (xN 2200 2900 241874 (xN 2200 2200 300390 xE xE) (xN 2200 3000 232231 xE xE))))) (xN 3200 3500 190922 (xN 3000 3400 198506 (xN 2200 3600 163333 (xN 2200 3350 194887 (xN 2200 3200 211667 (xN 2200 3175 214341 xE xE) xE) (xN 2200 3500 176600 xE xE)) (xN 2900 3600 187254 (xN 2900 3200 210426 (xN 2200 3800 133073 xE xE) xE) (xN 3000 3350 201040 xE xE))) (xN 3175 3500 191300 (xN 3000 3800 175004 (xN 3000 3600 187492 (xN 3000 3500 193176 xE xE) xE) (xN 3175 3350 197611 xE xE)) (xN 3200 3200 202331 (xN 3175 5013 63014 xE xE) (xN 3200 3350 197020 xE xE)))) (xN 3400 3800 175757 (xN 3350 3600 184449 (xN 3350 3350 192976 (xN 3200 5013 67232 (xN 3200 3600 186428 xE xE) xE) (xN 3350 3500 188120 xE xE)) (xN 3400 3500 186992 (xN 3400 3400 190050 (xN 3350 5013 86565 xE xE) xE) (xN 3400 3600 183586 xE xE))) (xN 3600 3600 179194 (xN 3500 3600 181573 (xN 3500 3500 184460 (xN 3400 5013 91483 xE xE) xE) (xN 3500 5013 99803 xE xE)) (xN 3800 5013 116621 (xN 3600 5013 106552 xE xE) (xN 4000 5013 123352 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT011_valid : tableOK pieceT011 = true := by decide +kernel
def pieceTree011 : FiniteTree := yS 5 3800 (yS 4 3200 (yS 0 1600 (yS 7 3800 (yS 0 1300 (yV 0 1) (yS 4 2900 (yV 0 2) (yS 1 2050 (yV 0 1) (yS 3 2900 (yV 0 2) (yS 5 3600 (yV 1 5) yC))))) (yS 6 3800 (yS 4 2900 (yV 0 3) (yS 0 1300 (yV 0 1) (yS 3 2900 (yV 0 2) (yS 5 3600 (yS 7 4000 (yS 6 3600 (yS 4 3050 (yY 0 2) (yS 1 2050 (yV 0 1) (yV 1 4))) yC) (yS 6 3600 (yS 4 3050 (yY 0 2) (yS 1 2050 (yV 0 1) (yV 1 4))) yC)) yC)))) yC)) (yV 0 3)) (yS 6 3800 (yS 0 1600 (yS 0 1300 (yV 0 1) (yS 7 3800 (yS 3 3000 (yY 0 2) (yS 4 3500 (yS 1 2050 (yV 0 1) (yS 7 3600 (yV 2 4) (yS 5 3600 (yY 1 5) yC))) yC)) (yS 3 3000 (yY 0 2) (yS 4 3500 (yS 7 4000 (yS 6 3600 (yS 1 2050 (yV 0 1) (yS 3 3200 (yS 4 3350 (yY 1 4) yC) (yS 4 3350 (yY 1 4) yC))) yC) yC) yC)))) (yS 3 3000 (yV 0 2) (yS 7 3800 (yS 7 3600 (yV 1 5) (yS 4 3500 (yS 5 3600 (yS 0 1900 (yS 1 2050 (yS 6 3600 (yS 2 2050 (yS 3 3200 (yY 0 2) (yS 1 1975 (yV 0 1) (yV 1 5))) (yY 1 5)) (yS 3 3200 (yY 0 2) yC)) (yY 1 5)) (yS 4 3350 (yV 0 3) yC)) yC) yC)) (yS 4 3500 (yS 0 1900 (yS 7 4000 (yS 6 3600 (yS 4 3350 (yS 3 3175 (yY 0 2) (yS 6 3500 (yY 1 4) yC)) yC) yC) yC) (yS 6 3600 (yV 0 5) yC)) yC)))) yC)) yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree011_ok : check6 pieceT011 pieceB011 pieceTree011 = true := by decide +kernel
theorem pieceQ011 : NoBox pieceB011 := check6_sound pieceT011 pieceTree011 pieceT011_valid pieceB011 pieceTree011_ok
def pieceB012 : Box := packedBox #[1000,1000,2200,2600,2600,2600,2600,2600] #[3400,3400,3400,3400,3400,3400,3400,3400]
def pieceT012: TickTable := xN 2600 3400 199490 (xN 2200 3400 188979 xE xE) (xN 3400 3400 190050 xE xE)
set_option maxRecDepth 60000 in
theorem pieceT012_valid : tableOK pieceT012 = true := by decide +kernel
def pieceTree012 : FiniteTree := yV 2 4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree012_ok : check6 pieceT012 pieceB012 pieceTree012 = true := by decide +kernel
theorem pieceQ012 : NoBox pieceB012 := check6_sound pieceT012 pieceTree012 pieceT012_valid pieceB012 pieceTree012_ok
def pieceB013 : Box := packedBox #[1000,1000,2200,2600,2600,2600,2600,3400] #[2200,2200,3400,3400,3400,3400,3400,4216]
def pieceT013: TickTable := xN 2350 3400 194705 (xN 1600 2350 317322 (xN 1300 2350 323763 (xN 1000 2575 250956 (xN 1000 1750 494056 (xN 1000 1600 543350 xE xE) (xN 1000 2500 274765 xE xE)) (xN 1300 1750 446995 (xN 1300 1600 480650 xE xE) (xN 1300 1900 415168 xE xE))) (xN 1300 2700 248963 (xN 1300 2575 276707 (xN 1300 2500 292706 xE xE) (xN 1300 2600 271279 xE xE)) (xN 1600 1900 383793 (xN 1600 1600 429714 xE xE) xE))) (xN 1750 3400 148844 (xN 1600 2700 263241 (xN 1600 2575 283079 (xN 1600 2500 294664 xE xE) (xN 1600 2600 279169 xE xE)) (xN 1600 3400 119678 (xN 1600 3000 211374 xE xE) (xN 1750 2500 292310 xE xE))) (xN 2200 3400 188979 (xN 1900 3400 167601 (xN 1900 2350 305093 xE xE) (xN 2200 3000 232231 xE xE)) (xN 2200 4000 93882 (xN 2200 3800 133073 xE xE) xE)))) (xN 2800 3000 223090 (xN 2600 4000 142154 (xN 2575 4216 111011 (xN 2500 3400 198185 (xN 2500 3200 214899 xE xE) (xN 2500 4216 101146 xE xE)) (xN 2600 3200 214581 (xN 2600 3000 228195 xE xE) (xN 2600 3400 199490 xE xE))) (xN 2700 3200 213694 (xN 2650 3400 199878 (xN 2600 4216 113896 xE xE) (xN 2650 4216 119164 xE xE)) (xN 2700 4216 123852 (xN 2700 3400 200103 xE xE) xE))) (xN 3000 3400 198506 (xN 2800 4000 153668 (xN 2800 3400 200103 (xN 2800 3200 212294 xE xE) (xN 2800 3800 171071 xE xE)) (xN 3000 3000 216345 (xN 2800 4216 131792 xE xE) (xN 3000 3200 208124 xE xE))) (xN 3200 3400 195073 (xN 3000 4216 143326 (xN 3000 4000 160860 xE xE) (xN 3200 3200 202331 xE xE)) (xN 3400 4216 155042 (xN 3400 3400 190050 xE xE) xE))))
set_option maxRecDepth 60000 in
theorem pieceT013_valid : tableOK pieceT013 = true := by decide +kernel
def pieceTree013 : FiniteTree := yS 2 2800 (yS 0 1600 (yS 1 1600 (yS 7 3800 (yV 2 4) (yS 6 3000 (yV 2 3) (yS 5 3000 (yV 2 3) (yS 4 3000 (yS 1 1300 yR (yS 2 2500 (yS 0 1300 (yY 0 1) (yV 0 1)) (yV 2 3))) (yS 1 1300 yR (yS 3 3000 (yS 7 4000 (yY 2 4) (yS 2 2500 (yS 0 1300 (yY 0 1) (yV 0 1)) (yS 3 2800 (yS 0 1300 (yS 4 3200 (yY 2 3) (yS 2 2650 (yS 2 2575 (yY 0 1) (yV 2 4)) (yV 2 4))) (yS 3 2700 (yS 6 3200 (yV 2 3) (yS 2 2600 (yV 0 2) (yV 2 4))) (yY 2 4))) (yY 2 4)))) (yS 2 2500 (yS 0 1300 (yY 0 1) (yV 0 1)) (yY 2 4)))))))) (yS 7 3800 (yV 2 4) (yS 6 3000 (yV 1 3) (yS 3 3000 (yV 1 4) (yS 2 2500 (yS 1 1900 (yS 0 1300 (yS 1 1750 (yY 0 1) (yV 1 4)) (yS 2 2350 (yY 0 1) (yV 1 4))) (yV 1 4)) (yV 1 4)))))) (yV 0 5)) (yV 2 4)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree013_ok : check6 pieceT013 pieceB013 pieceTree013 = true := by decide +kernel
theorem pieceQ013 : NoBox pieceB013 := check6_sound pieceT013 pieceTree013 pieceT013_valid pieceB013 pieceTree013_ok
def pieceB014 : Box := packedBox #[1000,1000,2200,2600,2600,2600,3400,3400] #[2200,2200,3400,3400,3400,3400,3800,3800]
def pieceT014: TickTable := xN 2200 3800 133073 (xN 1600 1600 429714 (xN 1300 2500 292706 (xN 1000 2350 319660 (xN 1000 1900 448559 (xN 1000 1600 543350 xE xE) xE) (xN 1300 1600 480650 (xN 1000 2500 274765 xE xE) xE)) (xN 1450 2800 238663 (xN 1450 2350 321462 (xN 1450 1900 399353 xE xE) xE) (xN 1450 3000 195976 xE xE))) (xN 1900 2800 253097 (xN 1600 3000 211374 (xN 1600 2500 294664 (xN 1600 2350 317322 xE xE) xE) (xN 1900 2500 288407 (xN 1900 2350 305093 xE xE) xE)) (xN 2200 2800 251149 (xN 1900 3800 74146 (xN 1900 3000 227508 xE xE) xE) (xN 2200 3400 188979 xE xE)))) (xN 3000 3800 175004 (xN 2800 2800 232497 (xN 2600 3000 228195 (xN 2500 3800 158596 (xN 2350 3800 148058 xE xE) xE) (xN 2600 3800 163829 (xN 2600 3400 199490 xE xE) xE)) (xN 3000 3000 216345 (xN 2800 3800 171071 (xN 2800 3400 200103 xE xE) xE) (xN 3000 3400 198506 xE xE))) (xN 3300 5013 81005 (xN 3200 3800 176401 (xN 3200 3600 186428 (xN 3200 3400 195073 xE xE) xE) (xN 3300 3800 176311 (xN 3300 3400 192749 xE xE) xE)) (xN 3400 3800 175757 (xN 3400 3600 183586 (xN 3400 3400 190050 xE xE) xE) (xN 3600 5013 106552 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT014_valid : tableOK pieceT014 = true := by decide +kernel
def pieceTree014 : FiniteTree := yS 2 2800 (yS 5 3000 (yV 2 4) (yS 1 1600 (yS 2 2500 (yS 4 3000 (yS 0 1300 (yY 0 1) (yV 0 1)) (yS 0 1300 (yY 0 1) (yV 0 1))) (yV 2 4)) (yS 1 1900 (yS 0 1450 (yS 2 2500 (yS 4 3000 (yS 2 2350 (yY 0 1) (yV 2 4)) (yS 2 2350 (yY 0 1) (yV 2 4))) (yV 2 4)) (yS 4 3000 (yV 0 3) (yS 3 3000 (yS 3 2800 (yS 2 2500 (yV 0 2) (yV 2 4)) (yY 2 4)) (yS 3 3200 (yY 2 4) (yS 2 2500 (yS 6 3600 (yV 2 4) (yS 0 1675 (yS 3 3300 (yY 2 4) yC) (yS 3 3300 (yY 2 4) yC))) (yV 2 4)))))) (yY 1 5)))) (yV 2 4)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree014_ok : check6 pieceT014 pieceB014 pieceTree014 = true := by decide +kernel
theorem pieceQ014 : NoBox pieceB014 := check6_sound pieceT014 pieceTree014 pieceT014_valid pieceB014 pieceTree014_ok
def pieceB015 : Box := packedBox #[1000,1000,2200,2600,2600,2600,3400,3800] #[1300,1300,2800,3400,3400,3400,3800,4216]
def pieceT015: TickTable := xE
set_option maxRecDepth 60000 in
theorem pieceT015_valid : tableOK pieceT015 = true := by decide +kernel
def pieceTree015 : FiniteTree := yR
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree015_ok : check6 pieceT015 pieceB015 pieceTree015 = true := by decide +kernel
theorem pieceQ015 : NoBox pieceB015 := check6_sound pieceT015 pieceTree015 pieceT015_valid pieceB015 pieceTree015_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB016 : Box := packedBox #[1000,1300,2200,2600,2600,2600,3400,3800] #[1600,1600,2800,3000,3000,3000,3800,4216]
def pieceT016: TickTable := xN 2600 3000 228195 (xN 1600 3000 211374 (xN 1300 3000 171896 xE xE) (xN 2200 3000 232231 xE xE)) (xN 3000 3000 216345 (xN 2800 3000 223090 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT016_valid : tableOK pieceT016 = true := by decide +kernel
def pieceTree016 : FiniteTree := yV 1 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree016_ok : check6 pieceT016 pieceB016 pieceTree016 = true := by decide +kernel
theorem pieceQ016 : NoBox pieceB016 := check6_sound pieceT016 pieceTree016 pieceT016_valid pieceB016 pieceTree016_ok
def pieceB017 : Box := packedBox #[1000,1300,2200,2600,2600,3000,3400,3800] #[1600,1600,2500,3400,3400,3400,3800,4216]
def pieceT017: TickTable := xN 1300 2500 292706 (xN 1000 2500 274765 (xN 1000 1600 543350 xE xE) (xN 1300 1600 480650 xE xE)) (xN 1600 2500 294664 (xN 1600 1600 429714 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT017_valid : tableOK pieceT017 = true := by decide +kernel
def pieceTree017 : FiniteTree := yS 4 3000 (yS 0 1300 (yY 0 1) (yV 0 1)) (yS 0 1300 (yY 0 1) (yV 0 1))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree017_ok : check6 pieceT017 pieceB017 pieceTree017 = true := by decide +kernel
theorem pieceQ017 : NoBox pieceB017 := check6_sound pieceT017 pieceTree017 pieceT017_valid pieceB017 pieceTree017_ok
def pieceB018 : Box := packedBox #[1000,1300,2500,2600,2600,3000,3400,3800] #[1600,1600,2800,3000,3000,3400,3800,4216]
def pieceT018: TickTable := xN 2650 3800 166008 (xN 1600 2575 283079 (xN 1300 2575 276707 (xN 1150 2900 170808 (xN 1150 2575 267372 (xN 1150 1600 509832 (xN 1000 2800 167769 xE xE) xE) (xN 1150 2800 203965 (xN 1150 2650 247389 xE xE) xE)) (xN 1225 2650 254662 (xN 1225 1600 494814 (xN 1150 3000 131156 xE xE) xE) (xN 1300 1600 480650 xE xE))) (xN 1300 3000 171896 (xN 1300 2825 219236 (xN 1300 2800 225386 (xN 1300 2650 260253 xE xE) xE) (xN 1300 2900 199998 xE xE)) (xN 1450 2900 218063 (xN 1450 2800 238663 (xN 1450 2650 267625 xE xE) xE) (xN 1450 3000 195976 xE xE)))) (xN 2500 4000 134148 (xN 2500 2800 243812 (xN 1600 2825 242521 (xN 1600 2800 246750 (xN 1600 2650 271267 xE xE) xE) (xN 1600 3000 211374 (xN 1600 2900 229533 xE xE) xE)) (xN 2500 3600 179599 (xN 2500 3200 214899 (xN 2500 3000 230052 xE xE) xE) (xN 2500 3800 158596 xE xE))) (xN 2600 3400 199490 (xN 2575 4216 111011 (xN 2575 3600 182014 (xN 2500 4100 120016 xE xE) xE) (xN 2600 3200 214581 xE xE)) (xN 2650 3000 227085 (xN 2650 2800 238597 (xN 2600 4000 142154 xE xE) xE) (xN 2650 3600 183923 xE xE))))) (xN 2900 3250 207838 (xN 2800 3800 171071 (xN 2800 3200 212294 (xN 2650 4216 119164 (xN 2650 4100 134009 (xN 2650 4000 145533 xE xE) xE) (xN 2800 3000 223090 (xN 2800 2800 232497 xE xE) xE)) (xN 2800 3600 186428 (xN 2800 3400 200103 (xN 2800 3250 209379 xE xE) xE) (xN 2800 3700 178977 xE xE))) (xN 2825 3300 206119 (xN 2800 4216 131792 (xN 2800 4100 144009 (xN 2800 4000 153668 xE xE) xE) (xN 2825 3200 211869 xE xE)) (xN 2825 4216 133520 (xN 2825 3600 186693 (xN 2825 3400 200015 xE xE) xE) (xN 2900 3200 210426 xE xE)))) (xN 3000 3800 175004 (xN 3000 3200 208124 (xN 2900 3800 173394 (xN 2900 3700 180531 (xN 2900 3300 205164 xE xE) xE) (xN 3000 3000 216345 (xN 2900 4216 138181 xE xE) xE)) (xN 3000 3400 198506 (xN 3000 3300 203488 (xN 3000 3250 205849 xE xE) xE) (xN 3000 3600 187492 xE xE))) (xN 3300 5013 81005 (xN 3000 4216 143326 (xN 3000 4100 153069 (xN 3000 4000 160860 xE xE) xE) (xN 3250 5013 74643 xE xE)) (xN 4000 5013 123352 (xN 3700 5013 112080 (xN 3600 5013 106552 xE xE) xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT018_valid : tableOK pieceT018 = true := by decide +kernel
def pieceTree018 : FiniteTree := yS 4 2800 (yV 0 3) (yS 0 1300 (yS 7 4000 (yY 2 4) (yS 6 3600 (yS 0 1150 yR (yS 5 3200 (yS 3 2800 (yV 2 3) (yY 2 3)) (yS 2 2650 (yS 3 2800 (yY 0 3) (yS 2 2575 (yY 0 1) (yY 2 4))) (yV 2 4)))) (yS 0 1150 yR (yS 5 3200 (yS 1 1450 yR (yS 3 2800 (yY 0 3) (yS 2 2650 (yS 7 4100 (yY 2 4) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4)))) (yS 1 1450 yR (yS 3 2800 (yY 0 3) (yS 4 2900 (yV 0 3) (yS 2 2650 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 5 3300 (yS 7 4100 (yV 2 4) (yS 3 2900 (yS 6 3700 (yV 2 4) (yS 5 3250 (yY 2 4) yC)) (yY 2 4))) yC))))))))) (yS 2 2650 (yY 0 3) (yS 7 4000 (yV 2 4) (yS 3 2825 (yV 0 3) (yS 6 3600 (yV 2 4) (yS 4 2900 (yV 0 3) (yS 5 3200 (yY 2 4) (yS 5 3300 (yS 1 1450 (yS 3 2900 (yY 2 4) (yY 2 4)) (yY 0 3)) yC))))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree018_ok : check6 pieceT018 pieceB018 pieceTree018 = true := by decide +kernel
theorem pieceQ018 : NoBox pieceB018 := check6_sound pieceT018 pieceTree018 pieceT018_valid pieceB018 pieceTree018_ok
def pieceB019 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3400,3800] #[1600,1600,2800,3000,3400,3400,3600,4000]
def pieceT019: TickTable := xN 3000 3400 198506 (xN 2600 3600 182704 (xN 2500 4000 134148 xE xE) (xN 2800 4000 153668 xE xE)) (xN 3400 3400 190050 (xN 3000 3600 187492 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT019_valid : tableOK pieceT019 = true := by decide +kernel
def pieceTree019 : FiniteTree := yV 2 4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree019_ok : check6 pieceT019 pieceB019 pieceTree019 = true := by decide +kernel
theorem pieceQ019 : NoBox pieceB019 := check6_sound pieceT019 pieceTree019 pieceT019_valid pieceB019 pieceTree019_ok
def pieceB020 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3400,4000] #[1300,1600,2800,3000,3400,3400,3600,4216]
def pieceT020: TickTable := xN 2650 3600 183923 (xN 1600 2650 271267 (xN 1300 1600 480650 (xN 1150 2650 247389 (xN 1150 2575 267372 (xN 1150 1600 509832 xE xE) xE) (xN 1225 2650 254662 (xN 1225 1600 494814 xE xE) xE)) (xN 1450 2650 267625 (xN 1300 2650 260253 (xN 1300 2575 276707 xE xE) xE) (xN 1600 2575 283079 xE xE))) (xN 2600 3200 214581 (xN 2500 4216 101146 (xN 2500 4100 120016 (xN 2500 3600 179599 xE xE) xE) (xN 2575 4216 111011 (xN 2575 3600 182014 xE xE) xE)) (xN 2600 4216 113896 (xN 2600 4100 129868 (xN 2600 3400 199490 xE xE) xE) (xN 2650 3400 199878 xE xE)))) (xN 3000 4100 153069 (xN 2800 4100 144009 (xN 2800 3200 212294 (xN 2650 4216 119164 (xN 2650 4100 134009 xE xE) xE) (xN 2800 3600 186428 (xN 2800 3400 200103 xE xE) xE)) (xN 3000 3400 198506 (xN 3000 3200 208124 (xN 2800 4216 131792 xE xE) xE) (xN 3000 3600 187492 xE xE))) (xN 3300 3400 192749 (xN 3200 3400 195073 (xN 3200 3200 202331 (xN 3000 4216 143326 xE xE) xE) (xN 3200 3600 186428 xE xE)) (xN 3400 5013 91483 (xN 3300 5013 81005 (xN 3300 3600 185213 xE xE) xE) (xN 4000 5013 123352 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT020_valid : tableOK pieceT020 = true := by decide +kernel
def pieceTree020 : FiniteTree := yS 0 1150 yR (yS 5 3200 (yS 3 2800 (yS 2 2650 (yS 2 2575 (yY 0 1) (yY 2 4)) (yV 2 4)) (yY 2 4)) (yS 1 1450 yR (yS 4 3200 (yS 2 2650 (yS 3 2800 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4)) (yS 4 3300 (yS 3 2800 (yS 2 2650 (yS 7 4100 (yY 2 4) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4)) (yS 2 2650 (yS 7 4100 (yY 2 4) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4))) yC))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree020_ok : check6 pieceT020 pieceB020 pieceTree020 = true := by decide +kernel
theorem pieceQ020 : NoBox pieceB020 := check6_sound pieceT020 pieceTree020 pieceT020_valid pieceB020 pieceTree020_ok
def pieceB021 : Box := packedBox #[1300,1300,2500,2600,3000,3000,3400,4000] #[1600,1600,2800,3000,3400,3400,3600,4216]
def pieceT021: TickTable := xN 2600 4100 129868 (xN 1450 3150 158550 (xN 1375 1600 467176 (xN 1300 3100 139339 (xN 1300 2575 276707 (xN 1300 1525 498467 (xN 1300 1450 517155 xE xE) (xN 1300 1600 480650 xE xE)) (xN 1300 2700 248963 (xN 1300 2650 260253 xE xE) (xN 1300 2800 225386 xE xE))) (xN 1325 2650 261802 (xN 1300 3200 97845 (xN 1300 3150 120248 xE xE) (xN 1325 1600 476089 xE xE)) (xN 1375 1525 483361 (xN 1325 2800 228059 xE xE) xE))) (xN 1450 1600 454261 (xN 1375 2800 232812 (xN 1375 2650 264492 (xN 1375 2575 279559 xE xE) (xN 1375 2700 254192 xE xE)) (xN 1450 1450 484254 (xN 1375 3100 157649 xE xE) xE)) (xN 1450 2800 238663 (xN 1450 2650 267625 (xN 1450 2575 281478 xE xE) (xN 1450 2700 258180 xE xE)) (xN 1450 2900 218063 (xN 1450 2850 228519 xE xE) xE)))) (xN 2500 2800 243812 (xN 1600 2800 246750 (xN 1525 2650 269835 (xN 1450 3300 111144 (xN 1450 3200 144311 xE xE) (xN 1525 2575 282613 xE xE)) (xN 1600 2575 283079 (xN 1525 2800 243235 xE xE) (xN 1600 2650 271267 xE xE))) (xN 1600 3200 170851 (xN 1600 2900 229533 (xN 1600 2850 238244 xE xE) (xN 1600 3150 181661 xE xE)) (xN 2500 2650 253265 (xN 1600 3300 147255 xE xE) xE))) (xN 2500 3600 179599 (xN 2500 3300 206753 (xN 2500 2900 237100 (xN 2500 2850 240497 xE xE) (xN 2500 3200 214899 xE xE)) (xN 2500 3550 184445 (xN 2500 3500 189153 xE xE) xE)) (xN 2575 3600 182014 (xN 2500 4216 101146 (xN 2500 4100 120016 xE xE) (xN 2575 3500 190861 xE xE)) (xN 2600 3400 199490 (xN 2575 4216 111011 xE xE) xE))))) (xN 3000 3200 208124 (xN 2800 2800 232497 (xN 2650 3500 192120 (xN 2650 2900 233011 (xN 2650 2800 238597 (xN 2650 2650 246333 xE xE) (xN 2650 2850 235847 xE xE)) (xN 2650 3300 207231 (xN 2650 3200 214205 xE xE) (xN 2650 3400 199878 xE xE))) (xN 2700 3300 207083 (xN 2650 3600 183923 (xN 2650 3550 188079 xE xE) (xN 2650 4216 119164 xE xE)) (xN 2700 4216 123852 (xN 2700 3400 200103 xE xE) xE))) (xN 2800 4216 131792 (xN 2800 3500 193461 (xN 2800 3300 206376 (xN 2800 3200 212294 xE xE) (xN 2800 3400 200103 xE xE)) (xN 2800 4100 144009 (xN 2800 3600 186428 xE xE) xE)) (xN 2900 3300 205164 (xN 2850 3600 186919 (xN 2850 3300 205830 xE xE) (xN 2850 4216 135158 xE xE)) (xN 2900 4216 138181 (xN 2900 3400 199554 xE xE) xE)))) (xN 3200 3550 188718 (xN 3000 4216 143326 (xN 3000 3550 190379 (xN 3000 3400 198506 (xN 3000 3300 203488 xE xE) (xN 3000 3500 193176 xE xE)) (xN 3000 4100 153069 (xN 3000 3600 187492 xE xE) xE)) (xN 3200 3200 202331 (xN 3150 3500 191652 (xN 3150 3300 200180 xE xE) (xN 3150 3600 186872 xE xE)) (xN 3200 3500 190922 (xN 3200 3400 195073 xE xE) xE))) (xN 3300 5013 81005 (xN 3300 3400 192749 (xN 3200 5013 67232 (xN 3200 3600 186428 xE xE) (xN 3300 3300 195995 xE xE)) (xN 3300 3600 185213 (xN 3300 3500 189153 xE xE) xE)) (xN 3500 5013 99803 (xN 3400 3600 183586 (xN 3400 3400 190050 xE xE) (xN 3400 5013 91483 xE xE)) (xN 4100 5013 125753 (xN 3550 5013 103348 xE xE) xE)))))
set_option maxRecDepth 60000 in
theorem pieceT021_valid : tableOK pieceT021 = true := by decide +kernel
def pieceTree021 : FiniteTree := yS 7 4100 (yY 2 4) (yS 5 3200 (yS 3 2800 (yS 2 2650 (yS 1 1450 (yV 0 1) (yY 0 4)) (yV 2 4)) (yY 2 4)) (yS 5 3300 (yS 3 2800 (yS 0 1450 (yS 4 3150 (yS 2 2650 (yS 1 1450 (yV 0 1) (yY 0 3)) (yV 2 4)) (yS 2 2650 (yS 1 1450 (yV 0 1) (yS 0 1375 (yS 6 3500 (yS 3 2700 (yV 0 2) (yY 2 4)) (yS 1 1525 (yY 0 1) (yS 3 2700 (yV 0 2) (yS 2 2575 (yY 0 1) (yY 2 4))))) (yV 0 2))) (yY 2 4))) (yY 0 4)) (yS 3 2900 (yS 4 3150 (yY 2 4) (yS 3 2850 (yS 2 2650 (yS 0 1450 (yS 1 1450 (yV 0 1) (yS 2 2575 (yY 0 1) (yY 2 4))) (yY 0 4)) (yV 2 4)) (yY 2 4))) (yY 2 4))) (yS 4 3200 (yS 2 2650 (yS 3 2800 (yS 1 1450 (yV 0 1) (yS 0 1450 (yS 0 1375 (yS 6 3500 (yS 3 2700 (yV 0 2) (yY 2 4)) (yS 1 1525 (yY 0 1) (yS 4 3100 (yV 0 3) (yS 0 1325 (yY 0 1) (yY 0 2))))) (yV 0 2)) (yV 0 2))) (yS 6 3500 (yY 2 4) (yS 1 1450 (yV 0 1) (yS 6 3550 (yS 0 1450 (yS 3 2900 (yY 2 4) (yY 2 4)) (yS 3 2900 (yY 0 3) (yY 2 4))) yC)))) (yY 2 4)) (yS 4 3300 (yS 3 2800 (yS 2 2650 (yS 1 1450 (yV 0 1) (yS 0 1450 (yS 6 3500 (yS 2 2575 (yY 0 1) (yS 3 2700 (yV 0 2) (yY 2 4))) yC) (yV 0 2))) (yY 2 4)) (yS 6 3500 (yY 2 4) yC)) yC))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree021_ok : check6 pieceT021 pieceB021 pieceTree021 = true := by decide +kernel
theorem pieceQ021 : NoBox pieceB021 := check6_sound pieceT021 pieceTree021 pieceT021_valid pieceB021 pieceTree021_ok
def pieceB022 : Box := packedBox #[1000,1300,2500,3000,3000,3000,3400,3800] #[1600,1600,2800,3400,3400,3400,3600,4216]
def pieceT022: TickTable := xN 3000 3400 198506 (xN 2500 4000 134148 (xN 1450 1450 484254 (xN 1300 1600 480650 (xN 1000 2575 250956 (xN 1000 1600 543350 xE xE) (xN 1300 1450 517155 xE xE)) (xN 1300 2650 260253 (xN 1300 2575 276707 xE xE) xE)) (xN 1600 2575 283079 (xN 1450 2575 281478 (xN 1450 1600 454261 xE xE) (xN 1450 2650 267625 xE xE)) (xN 2500 3600 179599 (xN 2500 3500 189153 xE xE) xE))) (xN 2650 4100 134009 (xN 2575 4216 111011 (xN 2500 4216 101146 (xN 2500 4100 120016 xE xE) (xN 2575 3600 182014 xE xE)) (xN 2650 3600 183923 (xN 2650 3500 192120 xE xE) xE)) (xN 2800 4000 153668 (xN 2800 3600 186428 (xN 2650 4216 119164 xE xE) xE) (xN 3000 3300 203488 (xN 2800 4216 131792 xE xE) xE)))) (xN 3200 5013 67232 (xN 3100 3400 197001 (xN 3050 3400 197808 (xN 3000 4216 143326 (xN 3000 3600 187492 xE xE) (xN 3050 3300 202487 xE xE)) (xN 3050 4216 145503 (xN 3050 3600 187409 xE xE) xE)) (xN 3200 3500 190922 (xN 3200 3300 198879 (xN 3100 4216 147445 xE xE) (xN 3200 3400 195073 xE xE)) (xN 3200 4216 150694 (xN 3200 3600 186428 xE xE) xE))) (xN 3400 3400 190050 (xN 3300 3600 185213 (xN 3300 3400 192749 (xN 3300 3300 195995 xE xE) (xN 3300 3500 189153 xE xE)) (xN 3300 5013 81005 (xN 3300 4216 153196 xE xE) xE)) (xN 3500 5013 99803 (xN 3400 5013 91483 (xN 3400 3600 183586 xE xE) xE) (xN 4100 5013 125753 (xN 4000 5013 123352 xE xE) xE))))
set_option maxRecDepth 60000 in
theorem pieceT022_valid : tableOK pieceT022 = true := by decide +kernel
def pieceTree022 : FiniteTree := yS 7 4000 (yV 2 4) (yS 0 1300 (yS 4 3200 (yY 2 4) (yS 3 3200 (yS 4 3300 (yS 2 2650 (yS 2 2575 (yY 0 1) (yY 2 4)) (yY 2 4)) yC) (yS 4 3300 (yY 2 4) yC))) (yS 4 3200 (yY 2 4) (yS 3 3200 (yS 4 3300 (yS 2 2650 (yS 3 3100 (yS 1 1450 (yV 0 1) (yS 3 3050 (yS 0 1450 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 7 4100 (yV 2 4) (yS 6 3500 (yY 2 4) (yS 5 3300 (yY 2 4) yC)))) (yY 2 4))) (yY 2 4)) (yY 2 4)) yC) (yS 4 3300 (yY 2 4) yC))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree022_ok : check6 pieceT022 pieceB022 pieceTree022 = true := by decide +kernel
theorem pieceQ022 : NoBox pieceB022 := check6_sound pieceT022 pieceTree022 pieceT022_valid pieceB022 pieceTree022_ok
def pieceB023 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3600,3800] #[1600,1600,2800,3000,3400,3400,3800,4000]
def pieceT023: TickTable := xN 3000 3200 208124 (xN 2600 4000 142154 (xN 2600 3400 199490 (xN 2500 4000 134148 (xN 2500 3800 158596 xE xE) xE) (xN 2600 3800 163829 xE xE)) (xN 2800 3800 171071 (xN 2800 3400 200103 xE xE) (xN 2800 4000 153668 xE xE))) (xN 3200 3400 195073 (xN 3000 4000 160860 (xN 3000 3800 175004 (xN 3000 3400 198506 xE xE) xE) (xN 3200 3200 202331 xE xE)) (xN 3400 3400 190050 (xN 3200 3800 176401 xE xE) (xN 3400 3800 175757 xE xE)))
set_option maxRecDepth 60000 in
theorem pieceT023_valid : tableOK pieceT023 = true := by decide +kernel
def pieceTree023 : FiniteTree := yS 0 1300 (yS 3 2800 (yS 5 3200 (yV 2 4) (yS 4 3200 (yY 2 4) (yY 2 4))) (yY 2 4)) (yS 3 2800 (yS 5 3200 (yV 2 4) (yS 4 3200 (yY 2 4) (yY 2 4))) (yY 2 4))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree023_ok : check6 pieceT023 pieceB023 pieceTree023 = true := by decide +kernel
theorem pieceQ023 : NoBox pieceB023 := check6_sound pieceT023 pieceTree023 pieceT023_valid pieceB023 pieceTree023_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB024 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3600,4000] #[1150,1600,2800,3000,3400,3400,3800,4216]
def pieceT024: TickTable := xE
set_option maxRecDepth 60000 in
theorem pieceT024_valid : tableOK pieceT024 = true := by decide +kernel
def pieceTree024 : FiniteTree := yR
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree024_ok : check6 pieceT024 pieceB024 pieceTree024 = true := by decide +kernel
theorem pieceQ024 : NoBox pieceB024 := check6_sound pieceT024 pieceTree024 pieceT024_valid pieceB024 pieceTree024_ok
def pieceB025 : Box := packedBox #[1150,1300,2500,2600,3000,3000,3600,4000] #[1300,1600,2800,3000,3200,3200,3800,4216]
def pieceT025: TickTable := xN 2650 4216 119164 (xN 1450 2650 267625 (xN 1225 2675 248480 (xN 1150 2675 240516 (xN 1150 1600 509832 (xN 1150 1525 531521 xE xE) (xN 1150 2650 247389 xE xE)) (xN 1225 2650 254662 (xN 1225 1600 494814 xE xE) xE)) (xN 1300 2650 260253 (xN 1300 1525 498467 (xN 1225 2725 235827 xE xE) (xN 1300 1600 480650 xE xE)) (xN 1300 2725 243205 (xN 1300 2675 254644 xE xE) xE))) (xN 2500 3100 222658 (xN 1600 2650 271267 (xN 1450 3100 171769 (xN 1450 2675 262926 xE xE) (xN 1525 2675 265508 xE xE)) (xN 1600 3100 191967 (xN 1600 2675 267270 xE xE) xE)) (xN 2650 3700 175240 (xN 2500 4100 120016 (xN 2500 3800 158596 xE xE) (xN 2600 2800 240438 xE xE)) (xN 2650 4100 134009 (xN 2650 3800 166008 xE xE) xE)))) (xN 2800 4216 131792 (xN 2725 4100 139420 (xN 2725 3200 213390 (xN 2675 3800 166999 (xN 2675 3200 213966 xE xE) (xN 2675 4216 121575 xE xE)) (xN 2725 3800 168797 (xN 2725 3700 177337 xE xE) xE)) (xN 2800 3200 212294 (xN 2800 2800 232497 (xN 2725 4216 126004 xE xE) (xN 2800 3100 217864 xE xE)) (xN 2800 4100 144009 (xN 2800 3800 171071 xE xE) xE))) (xN 3100 3800 175984 (xN 3000 4100 153069 (xN 3000 3700 181440 (xN 3000 3200 208124 xE xE) (xN 3000 3800 175004 xE xE)) (xN 3100 3200 205419 (xN 3000 4216 143326 xE xE) xE)) (xN 3200 3200 202331 (xN 3150 3800 176259 (xN 3150 3200 203922 xE xE) xE) (xN 3200 3800 176401 (xN 3200 3700 181590 xE xE) xE))))
set_option maxRecDepth 60000 in
theorem pieceT025_valid : tableOK pieceT025 = true := by decide +kernel
def pieceTree025 : FiniteTree := yS 1 1450 yR (yS 3 2800 (yS 5 3100 (yV 1 3) (yS 2 2650 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 3 2725 (yS 7 4100 (yV 2 4) (yS 3 2675 (yV 0 2) (yS 6 3700 (yY 2 4) (yS 4 3100 (yY 2 4) (yS 1 1525 (yS 2 2675 (yY 0 1) (yY 2 4)) (yS 4 3150 (yY 2 4) (yS 0 1225 (yS 2 2675 (yY 0 1) (yY 2 4)) (yS 2 2675 (yV 0 2) (yY 2 4))))))))) (yY 2 4)))) (yS 2 2650 (yS 7 4100 (yY 2 4) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree025_ok : check6 pieceT025 pieceB025 pieceTree025 = true := by decide +kernel
theorem pieceQ025 : NoBox pieceB025 := check6_sound pieceT025 pieceTree025 pieceT025_valid pieceB025 pieceTree025_ok
def pieceB026 : Box := packedBox #[1150,1300,2500,2600,3000,3200,3600,4000] #[1300,1600,2800,3000,3400,3400,3800,4216]
def pieceT026: TickTable := xN 2800 3250 209379 (xN 1600 2675 267270 (xN 1300 1600 480650 (xN 1225 2650 254662 (xN 1150 2675 240516 (xN 1150 2650 247389 (xN 1150 1600 509832 xE xE) xE) (xN 1225 1600 494814 (xN 1225 1525 514450 xE xE) xE)) (xN 1225 3100 114294 (xN 1225 2725 235827 (xN 1225 2675 248480 xE xE) xE) (xN 1300 1525 498467 xE xE))) (xN 1450 2675 262926 (xN 1300 2725 243205 (xN 1300 2675 254644 (xN 1300 2650 260253 xE xE) xE) (xN 1450 2650 267625 (xN 1300 3100 139339 xE xE) xE)) (xN 1525 2675 265508 (xN 1450 3100 171769 (xN 1450 2725 253385 xE xE) xE) (xN 1600 2650 271267 xE xE)))) (xN 2650 4100 134009 (xN 2650 3250 210764 (xN 2500 3800 158596 (xN 1600 3100 191967 (xN 1600 2725 259176 xE xE) xE) (xN 2650 2725 242563 (xN 2500 4100 120016 xE xE) xE)) (xN 2650 3750 170697 (xN 2650 3700 175240 (xN 2650 3300 207231 xE xE) xE) (xN 2650 3800 166008 xE xE))) (xN 2725 2725 239210 (xN 2675 3250 210616 (xN 2650 4216 119164 (xN 2650 4150 127832 xE xE) xE) (xN 2675 4216 121575 (xN 2675 3750 171566 xE xE) xE)) (xN 2725 3750 173133 (xN 2725 3300 206957 (xN 2725 3250 210218 xE xE) xE) (xN 2725 4216 126004 xE xE))))) (xN 3100 3800 175984 (xN 2900 4216 138181 (xN 2800 4150 138890 (xN 2800 3750 175084 (xN 2800 3700 178977 (xN 2800 3300 206376 xE xE) xE) (xN 2800 4100 144009 (xN 2800 3800 171071 xE xE) xE)) (xN 2900 3300 205164 (xN 2900 3250 207838 (xN 2800 4216 131792 xE xE) xE) (xN 2900 4100 149056 xE xE))) (xN 3000 4100 153069 (xN 3000 3700 181440 (xN 3000 3300 203488 (xN 3000 3250 205849 xE xE) xE) (xN 3000 3800 175004 (xN 3000 3750 178272 xE xE) xE)) (xN 3100 3300 201384 (xN 3100 3250 203445 (xN 3000 4216 143326 xE xE) xE) (xN 3100 3750 178926 xE xE)))) (xN 3300 3300 195995 (xN 3200 3800 176401 (xN 3200 3300 198879 (xN 3200 3250 200650 (xN 3100 5013 47154 xE xE) xE) (xN 3200 3750 179040 (xN 3200 3700 181590 xE xE) xE)) (xN 3250 3700 181318 (xN 3250 3250 199112 (xN 3200 5013 67232 xE xE) xE) (xN 3250 5013 74643 xE xE))) (xN 3700 5013 112080 (xN 3300 5013 81005 (xN 3300 3800 176311 (xN 3300 3700 180933 xE xE) xE) (xN 3600 5013 106552 xE xE)) (xN 4100 5013 125753 (xN 4000 5013 123352 (xN 3750 5013 114463 xE xE) xE) (xN 4150 5013 126746 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT026_valid : tableOK pieceT026 = true := by decide +kernel
def pieceTree026 : FiniteTree := yS 1 1450 yR (yS 4 3200 (yS 5 3300 (yS 3 2800 (yS 2 2650 (yS 7 4100 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 0 1225 (yY 0 1) (yY 0 1))) (yS 7 4100 (yY 2 4) (yS 6 3700 (yY 2 4) (yS 4 3100 (yS 7 4150 (yY 2 4) (yS 3 2725 (yS 0 1225 (yS 1 1525 yR (yS 0 1175 yR (yS 6 3750 (yS 5 3250 (yY 2 4) yC) yC))) (yY 0 3)) (yS 6 3750 (yY 2 4) yC))) (yS 7 4150 (yY 2 4) (yS 3 2725 (yS 5 3250 (yS 1 1525 (yS 6 3750 (yS 0 1225 yR (yS 2 2675 (yY 0 1) (yY 2 4))) yC) (yS 6 3750 (yS 0 1225 (yS 2 2675 (yY 0 1) (yY 2 4)) (yS 2 2675 (yV 0 2) (yY 2 4))) yC)) yC) (yS 6 3750 (yY 2 4) yC))))))) (yS 2 2650 (yS 7 4100 (yS 3 2900 (yY 2 4) (yY 2 4)) (yS 0 1225 (yY 0 1) (yY 0 1))) (yS 7 4100 (yV 2 4) (yS 3 2900 (yS 6 3700 (yY 2 4) (yS 5 3250 (yY 2 4) yC)) (yY 2 4))))) yC) (yS 4 3300 (yS 3 2800 (yS 5 3300 (yS 2 2650 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 7 4100 (yY 2 4) (yS 6 3700 (yS 5 3250 (yY 2 4) yC) yC))) yC) (yS 5 3300 (yS 2 2650 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 6 3700 (yY 2 4) (yS 7 4100 (yV 2 4) yC))) yC)) yC))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree026_ok : check6 pieceT026 pieceB026 pieceTree026 = true := by decide +kernel
theorem pieceQ026 : NoBox pieceB026 := check6_sound pieceT026 pieceTree026 pieceT026_valid pieceB026 pieceTree026_ok
def pieceB027 : Box := packedBox #[1300,1300,2500,2600,3000,3000,3600,4000] #[1600,1600,2800,3000,3200,3200,3800,4216]
def pieceT027: TickTable := xN 2500 3200 214899 (xN 1450 2650 267625 (xN 1375 2650 264492 (xN 1300 2650 260253 (xN 1300 1525 498467 (xN 1300 1450 517155 xE xE) xE) (xN 1375 1525 483361 (xN 1300 3200 97845 xE xE) xE)) (xN 1450 1450 484254 (xN 1375 3200 124953 (xN 1375 2800 232812 xE xE) xE) (xN 1450 1525 468965 xE xE))) (xN 1600 2800 246750 (xN 1525 2650 269835 (xN 1450 3200 144311 (xN 1450 2800 238663 xE xE) xE) (xN 1525 3200 159125 (xN 1525 3000 204505 xE xE) xE)) (xN 2500 2800 243812 (xN 1600 3200 170851 (xN 1600 3000 211374 xE xE) xE) (xN 2500 3000 230052 xE xE)))) (xN 2800 3200 212294 (xN 2650 3800 166008 (xN 2650 2800 238597 (xN 2500 4100 120016 (xN 2500 3800 158596 xE xE) xE) (xN 2650 3200 214205 (xN 2650 3000 227085 xE xE) xE)) (xN 2800 2800 232497 (xN 2650 4216 119164 (xN 2650 4100 134009 xE xE) xE) (xN 2800 3000 223090 xE xE))) (xN 3000 3800 175004 (xN 2800 4216 131792 (xN 2800 4100 144009 (xN 2800 3800 171071 xE xE) xE) (xN 3000 3200 208124 xE xE)) (xN 3200 3200 202331 (xN 3000 4216 143326 (xN 3000 4100 153069 xE xE) xE) (xN 3200 3800 176401 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT027_valid : tableOK pieceT027 = true := by decide +kernel
def pieceTree027 : FiniteTree := yS 0 1450 (yS 3 2800 (yS 1 1450 (yS 2 2650 (yV 0 1) (yS 0 1375 yR (yY 0 4))) (yY 0 4)) (yS 2 2650 (yS 1 1450 (yV 0 1) (yS 1 1525 (yS 7 4100 (yY 2 4) (yS 0 1375 (yY 0 1) (yY 0 1))) (yY 0 4))) (yY 2 4))) (yV 0 4)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree027_ok : check6 pieceT027 pieceB027 pieceTree027 = true := by decide +kernel
theorem pieceQ027 : NoBox pieceB027 := check6_sound pieceT027 pieceTree027 pieceT027_valid pieceB027 pieceTree027_ok
def pieceB028 : Box := packedBox #[1300,1300,2500,2600,3000,3200,3600,4000] #[1600,1600,2800,3000,3200,3400,3800,4216]
def pieceT028: TickTable := xN 2575 4150 120746 (xN 1450 3200 144311 (xN 1375 2725 248953 (xN 1300 3100 139339 (xN 1300 2600 271279 (xN 1300 1600 480650 (xN 1300 1525 498467 (xN 1300 1450 517155 xE xE) xE) (xN 1300 2575 276707 xE xE)) (xN 1300 2800 225386 (xN 1300 2650 260253 xE xE) (xN 1300 2900 199998 xE xE))) (xN 1325 2650 261802 (xN 1300 3250 68954 (xN 1300 3200 97845 xE xE) (xN 1325 1600 476089 xE xE)) (xN 1375 1525 483361 (xN 1325 2800 228059 xE xE) (xN 1375 2650 264492 xE xE)))) (xN 1450 2575 281478 (xN 1375 3250 105274 (xN 1375 3100 157649 (xN 1375 2800 232812 xE xE) (xN 1375 3200 124953 xE xE)) (xN 1450 1525 468965 (xN 1450 1450 484254 xE xE) (xN 1450 1600 454261 xE xE))) (xN 1450 2800 238663 (xN 1450 2650 267625 (xN 1450 2600 276898 xE xE) (xN 1450 2725 253385 xE xE)) (xN 1450 3000 195976 (xN 1450 2900 218063 xE xE) (xN 1450 3100 171769 xE xE))))) (xN 1600 3200 170851 (xN 1600 2575 283079 (xN 1525 2800 243235 (xN 1525 2600 278385 (xN 1450 3300 111144 (xN 1450 3250 128703 xE xE) xE) (xN 1525 2650 269835 xE xE)) (xN 1525 3100 182961 (xN 1525 3000 204505 xE xE) (xN 1525 3250 145986 xE xE))) (xN 1600 2800 246750 (xN 1600 2650 271267 (xN 1600 2600 279169 xE xE) (xN 1600 2725 259176 xE xE)) (xN 1600 3000 211374 (xN 1600 2900 229533 xE xE) (xN 1600 3100 191967 xE xE)))) (xN 2500 4100 120016 (xN 2500 2800 243812 (xN 1600 3300 147255 (xN 1600 3250 159431 xE xE) (xN 2500 2650 253265 xE xE)) (xN 2500 3200 214899 (xN 2500 3000 230052 xE xE) (xN 2500 3800 158596 xE xE))) (xN 2575 3700 172632 (xN 2575 3000 228705 (xN 2575 2900 235181 xE xE) (xN 2575 3100 221888 xE xE)) (xN 2575 3800 162636 (xN 2575 3750 167717 xE xE) (xN 2575 4100 127615 xE xE)))))) (xN 2800 4150 138890 (xN 2650 4100 134009 (xN 2650 2900 233011 (xN 2600 4216 113896 (xN 2600 3750 168775 (xN 2600 3300 207231 (xN 2575 4216 111011 xE xE) xE) (xN 2600 4100 129868 xE xE)) (xN 2650 2725 242563 (xN 2650 2650 246333 xE xE) (xN 2650 2800 238597 xE xE))) (xN 2650 3300 207231 (xN 2650 3100 220819 (xN 2650 3000 227085 xE xE) (xN 2650 3200 214205 xE xE)) (xN 2650 3750 170697 (xN 2650 3700 175240 xE xE) (xN 2650 3800 166008 xE xE)))) (xN 2800 2900 227970 (xN 2725 3200 213390 (xN 2650 4216 119164 (xN 2650 4150 127832 xE xE) (xN 2725 2725 239210 xE xE)) (xN 2725 4216 126004 (xN 2725 3300 206957 xE xE) (xN 2800 2800 232497 xE xE))) (xN 2800 3700 178977 (xN 2800 3250 209379 (xN 2800 3200 212294 xE xE) (xN 2800 3300 206376 xE xE)) (xN 2800 3800 171071 (xN 2800 3750 175084 xE xE) (xN 2800 4100 144009 xE xE))))) (xN 3100 3800 175984 (xN 3000 3700 181440 (xN 2900 4100 149056 (xN 2900 3250 207838 (xN 2800 4216 131792 xE xE) (xN 2900 3300 205164 xE xE)) (xN 3000 3250 205849 (xN 2900 4216 138181 xE xE) (xN 3000 3300 203488 xE xE))) (xN 3000 4216 143326 (xN 3000 4100 153069 (xN 3000 3800 175004 xE xE) (xN 3000 4150 148969 xE xE)) (xN 3100 3300 201384 (xN 3100 3250 203445 xE xE) (xN 3100 3750 178926 xE xE)))) (xN 3250 5013 74643 (xN 3200 3700 181590 (xN 3200 3250 200650 (xN 3100 5013 47154 xE xE) (xN 3200 3300 198879 xE xE)) (xN 3200 3800 176401 (xN 3200 3750 179040 xE xE) (xN 3200 5013 67232 xE xE))) (xN 3750 5013 114463 (xN 3600 5013 106552 (xN 3300 5013 81005 xE xE) (xN 3700 5013 112080 xE xE)) (xN 4100 5013 125753 (xN 4000 5013 123352 xE xE) (xN 4150 5013 126746 xE xE))))))
set_option maxRecDepth 60000 in
theorem pieceT028_valid : tableOK pieceT028 = true := by decide +kernel
def pieceTree028 : FiniteTree := yS 5 3300 (yS 3 2800 (yS 0 1450 (yS 2 2650 (yS 1 1450 (yV 0 1) (yS 7 4100 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 0 1375 (yS 6 3700 (yS 1 1525 (yY 0 1) (yS 4 3100 (yV 0 3) (yS 0 1325 (yY 0 1) (yY 0 2)))) (yS 1 1525 (yY 0 1) (yS 4 3100 (yV 0 3) (yS 5 3250 (yY 0 4) yC)))) (yV 0 2)))) (yS 6 3700 (yY 2 4) (yS 1 1450 (yS 7 4100 (yY 2 4) (yS 4 3100 (yS 0 1375 yR (yV 0 3)) (yS 7 4150 (yY 2 4) (yS 3 2725 (yS 0 1375 yR (yS 6 3750 (yS 5 3250 (yY 0 4) yC) yC)) (yS 6 3750 (yY 2 4) yC))))) (yS 7 4100 (yY 2 4) (yS 4 3100 (yY 0 3) (yS 7 4150 (yY 2 4) (yS 3 2725 (yS 5 3250 (yY 0 4) yC) (yS 6 3750 (yY 2 4) yC)))))))) (yY 0 4)) (yS 7 4100 (yS 2 2650 (yS 3 2900 (yY 2 4) (yY 2 4)) (yV 2 4)) (yS 2 2650 (yS 0 1450 (yS 1 1450 (yV 0 1) (yS 2 2575 (yY 0 1) (yS 6 3700 (yS 3 2900 (yY 2 4) (yY 2 4)) (yS 5 3250 (yS 4 3100 (yS 1 1525 (yS 3 2900 (yY 0 3) (yS 0 1375 (yY 0 1) (yY 0 1))) (yY 0 4)) (yS 7 4150 (yY 2 4) (yS 3 2900 (yS 6 3750 (yS 1 1525 (yS 0 1375 (yY 0 1) (yY 0 1)) (yS 2 2600 (yY 0 1) (yY 2 4))) yC) (yS 6 3750 (yY 2 4) yC)))) yC)))) (yY 0 4)) (yS 3 2900 (yS 1 1450 (yS 5 3250 (yY 2 4) (yS 6 3700 (yY 2 4) yC)) (yS 5 3250 (yY 2 4) (yS 0 1450 (yS 6 3700 (yY 2 4) yC) (yY 0 4)))) (yY 2 4))))) yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree028_ok : check6 pieceT028 pieceB028 pieceTree028 = true := by decide +kernel
theorem pieceQ028 : NoBox pieceB028 := check6_sound pieceT028 pieceTree028 pieceT028_valid pieceB028 pieceTree028_ok
def pieceB029 : Box := packedBox #[1300,1300,2500,2600,3200,3200,3600,4000] #[1600,1600,2800,3000,3400,3400,3800,4216]
def pieceT029: TickTable := xN 2650 3800 166008 (xN 1450 3300 111144 (xN 1375 2650 264492 (xN 1300 2700 248963 (xN 1300 1600 480650 (xN 1300 1525 498467 (xN 1300 1450 517155 xE xE) xE) (xN 1300 2650 260253 (xN 1300 2575 276707 xE xE) xE)) (xN 1325 2800 228059 (xN 1325 2650 261802 (xN 1325 1600 476089 xE xE) xE) (xN 1375 1525 483361 xE xE))) (xN 1450 2575 281478 (xN 1450 1450 484254 (xN 1375 2800 232812 (xN 1375 2700 254192 xE xE) xE) (xN 1450 1600 454261 (xN 1450 1525 468965 xE xE) xE)) (xN 1450 3000 195976 (xN 1450 2800 238663 (xN 1450 2650 267625 xE xE) xE) (xN 1450 3250 128703 xE xE)))) (xN 2500 3700 169448 (xN 1600 3000 211374 (xN 1600 2575 283079 (xN 1525 2800 243235 (xN 1525 2650 269835 xE xE) xE) (xN 1600 2800 246750 (xN 1600 2650 271267 xE xE) xE)) (xN 2500 3000 230052 (xN 1600 3300 147255 (xN 1600 3250 159431 xE xE) xE) (xN 2500 3250 210876 xE xE))) (xN 2650 3000 227085 (xN 2575 3700 172632 (xN 2500 4100 120016 (xN 2500 3800 158596 xE xE) xE) (xN 2650 2800 238597 (xN 2575 4216 111011 xE xE) xE)) (xN 2650 3400 199878 (xN 2650 3300 207231 (xN 2650 3250 210764 xE xE) xE) (xN 2650 3700 175240 xE xE))))) (xN 3000 3800 175004 (xN 2800 3300 206376 (xN 2725 3300 206957 (xN 2700 3400 200103 (xN 2650 4216 119164 (xN 2650 4100 134009 xE xE) xE) (xN 2725 3250 210218 (xN 2700 4100 137714 xE xE) xE)) (xN 2800 2800 232497 (xN 2725 4216 126004 (xN 2725 3700 177337 xE xE) xE) (xN 2800 3250 209379 xE xE))) (xN 2900 3250 207838 (xN 2800 3800 171071 (xN 2800 3700 178977 (xN 2800 3400 200103 xE xE) xE) (xN 2800 4216 131792 (xN 2800 4100 144009 xE xE) xE)) (xN 2900 4216 138181 (xN 2900 4100 149056 (xN 2900 3300 205164 xE xE) xE) (xN 3000 3300 203488 xE xE)))) (xN 3250 5013 74643 (xN 3200 3700 181590 (xN 3200 3250 200650 (xN 3000 4216 143326 (xN 3000 4100 153069 xE xE) xE) (xN 3200 3400 195073 (xN 3200 3300 198879 xE xE) xE)) (xN 3250 3250 199112 (xN 3200 5013 67232 (xN 3200 3800 176401 xE xE) xE) (xN 3250 3700 181318 xE xE))) (xN 3300 5013 81005 (xN 3300 3700 180933 (xN 3300 3400 192749 (xN 3300 3300 195995 xE xE) xE) (xN 3300 3800 176311 xE xE)) (xN 4000 5013 123352 (xN 3700 5013 112080 (xN 3600 5013 106552 xE xE) xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT029_valid : tableOK pieceT029 = true := by decide +kernel
def pieceTree029 : FiniteTree := yS 3 2800 (yS 4 3300 (yS 2 2650 (yS 1 1450 (yV 0 1) (yS 0 1450 (yS 0 1375 (yS 7 4100 (yS 1 1525 (yY 0 1) (yS 6 3700 (yS 3 2700 (yV 0 2) (yY 2 4)) (yS 0 1325 (yY 0 1) (yY 0 2)))) (yS 1 1525 (yY 0 1) (yS 6 3700 (yS 0 1325 (yY 0 1) (yY 0 2)) yC))) (yV 0 2)) (yV 0 2))) (yS 7 4100 (yY 2 4) (yS 1 1450 (yS 5 3300 (yS 6 3700 (yS 5 3250 (yY 2 4) yC) yC) yC) (yS 5 3300 (yS 0 1450 (yS 6 3700 (yS 3 2725 (yS 5 3250 (yY 2 4) yC) (yY 2 4)) yC) (yY 0 4)) yC)))) yC) (yS 4 3300 (yS 2 2650 (yS 1 1450 (yV 0 1) (yS 0 1450 (yS 5 3300 (yS 7 4100 (yS 3 2900 (yY 2 4) (yY 2 4)) (yS 6 3700 (yS 3 2900 (yS 2 2575 (yY 0 1) (yS 1 1525 (yS 0 1375 (yY 0 1) (yY 0 1)) (yS 5 3250 (yY 2 4) yC))) (yS 2 2575 (yY 0 1) (yY 2 4))) yC)) yC) (yS 5 3300 (yS 7 4100 (yS 3 2900 (yY 2 4) (yY 2 4)) (yS 5 3250 (yY 0 4) yC)) yC))) (yS 5 3300 (yS 1 1450 (yS 6 3700 (yY 2 4) (yS 7 4100 (yV 2 4) yC)) (yS 6 3700 (yY 2 4) (yS 0 1450 (yS 7 4100 (yV 2 4) yC) (yS 7 4100 (yV 2 4) yC)))) yC)) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree029_ok : check6 pieceT029 pieceB029 pieceTree029 = true := by decide +kernel
theorem pieceQ029 : NoBox pieceB029 := check6_sound pieceT029 pieceTree029 pieceT029_valid pieceB029 pieceTree029_ok
def pieceB030 : Box := packedBox #[1000,1300,2500,3000,3000,3000,3600,3800] #[1600,1600,2800,3400,3400,3400,3800,4000]
def pieceT030: TickTable := xN 3000 3800 175004 (xN 2800 3800 171071 (xN 2500 4000 134148 (xN 2500 3800 158596 xE xE) xE) (xN 3000 3400 198506 (xN 2800 4000 153668 xE xE) xE)) (xN 3400 3800 175757 (xN 3400 3400 190050 (xN 3000 4000 160860 xE xE) xE) (xN 3400 4000 166569 xE xE))
set_option maxRecDepth 60000 in
theorem pieceT030_valid : tableOK pieceT030 = true := by decide +kernel
def pieceTree030 : FiniteTree := yY 2 4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree030_ok : check6 pieceT030 pieceB030 pieceTree030 = true := by decide +kernel
theorem pieceQ030 : NoBox pieceB030 := check6_sound pieceT030 pieceTree030 pieceT030_valid pieceB030 pieceTree030_ok
def pieceB031 : Box := packedBox #[1000,1300,2500,3000,3000,3000,3600,4000] #[1300,1600,2800,3400,3400,3400,3800,4216]
def pieceT031: TickTable := xN 3000 4216 143326 (xN 1600 2650 271267 (xN 1225 2650 254662 (xN 1150 2650 247389 (xN 1150 1600 509832 xE xE) (xN 1225 1600 494814 xE xE)) (xN 1300 2650 260253 (xN 1300 1600 480650 xE xE) (xN 1450 2650 267625 xE xE))) (xN 2800 4216 131792 (xN 2650 4216 119164 (xN 2650 3800 166008 xE xE) (xN 2800 3800 171071 xE xE)) (xN 3000 3300 203488 (xN 3000 3200 208124 xE xE) (xN 3000 3800 175004 xE xE)))) (xN 3200 5013 67232 (xN 3200 3200 202331 (xN 3150 4216 149170 (xN 3150 3300 200180 xE xE) (xN 3150 5013 58353 xE xE)) (xN 3200 3800 176401 (xN 3200 3300 198879 xE xE) (xN 3200 4216 150694 xE xE))) (xN 3300 5013 81005 (xN 3300 3800 176311 (xN 3300 3300 195995 xE xE) (xN 3300 4216 153196 xE xE)) (xN 4000 5013 123352 (xN 3600 5013 106552 xE xE) xE)))
set_option maxRecDepth 60000 in
theorem pieceT031_valid : tableOK pieceT031 = true := by decide +kernel
def pieceTree031 : FiniteTree := yS 0 1150 yR (yS 5 3200 (yS 2 2650 (yS 1 1450 yR (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4)) (yS 1 1450 yR (yS 4 3200 (yS 5 3300 (yS 2 2650 (yS 0 1225 (yY 0 1) (yY 0 1)) (yY 2 4)) yC) (yS 4 3300 (yS 3 3150 (yS 5 3300 (yS 2 2650 (yS 0 1225 (yY 0 1) (yY 0 1)) (yY 2 4)) yC) (yS 5 3300 (yS 2 2650 (yS 0 1225 (yY 0 1) (yY 0 1)) (yY 2 4)) yC)) yC))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree031_ok : check6 pieceT031 pieceB031 pieceTree031 = true := by decide +kernel
theorem pieceQ031 : NoBox pieceB031 := check6_sound pieceT031 pieceTree031 pieceT031_valid pieceB031 pieceTree031_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB032 : Box := packedBox #[1300,1300,2500,3000,3000,3000,3600,4000] #[1600,1600,2800,3400,3400,3400,3800,4216]
def pieceT032: TickTable := xN 2650 3650 179646 (xN 1600 3200 170851 (xN 1450 3200 144311 (xN 1450 1600 454261 (xN 1300 2650 260253 (xN 1300 2575 276707 (xN 1300 1600 480650 (xN 1300 1450 517155 xE xE) xE) (xN 1300 2600 271279 xE xE)) (xN 1450 1450 484254 (xN 1300 3100 139339 xE xE) (xN 1450 1525 468965 xE xE))) (xN 1450 2650 267625 (xN 1450 2575 281478 (xN 1450 2525 290538 xE xE) (xN 1450 2600 276898 xE xE)) (xN 1450 3100 171769 (xN 1450 3075 178069 xE xE) (xN 1450 3150 158550 xE xE)))) (xN 1600 1600 429714 (xN 1525 2575 282613 (xN 1525 1525 455148 (xN 1450 3250 128703 (xN 1450 3225 136707 xE xE) xE) (xN 1525 1600 441802 xE xE)) (xN 1525 3250 145986 (xN 1525 3225 152679 xE xE) (xN 1525 3300 131706 xE xE))) (xN 1600 2650 271267 (xN 1600 2575 283079 (xN 1600 2525 290825 xE xE) (xN 1600 2600 279169 xE xE)) (xN 1600 3100 191967 (xN 1600 3075 196957 xE xE) (xN 1600 3150 181661 xE xE))))) (xN 2575 3225 212866 (xN 2500 3650 174604 (xN 2500 3100 222658 (xN 1600 3300 147255 (xN 1600 3250 159431 (xN 1600 3225 165226 xE xE) xE) (xN 2500 3075 224540 xE xE)) (xN 2500 3200 214899 (xN 2500 3150 218825 xE xE) (xN 2500 3225 212900 xE xE))) (xN 2500 4216 101146 (xN 2500 3800 158596 (xN 2500 3700 169448 xE xE) (xN 2500 4100 120016 xE xE)) (xN 2525 4216 104658 (xN 2525 3700 170578 xE xE) (xN 2575 3100 221888 xE xE)))) (xN 2600 3700 173562 (xN 2575 4150 120746 (xN 2575 3750 167717 (xN 2575 3700 172632 xE xE) (xN 2575 3800 162636 xE xE)) (xN 2600 3100 221564 (xN 2575 4216 111011 xE xE) (xN 2600 3225 212779 xE xE))) (xN 2650 3100 220819 (xN 2600 4216 113896 (xN 2600 3800 163829 xE xE) (xN 2650 3075 222418 xE xE)) (xN 2650 3200 214205 (xN 2650 3150 217556 xE xE) (xN 2650 3225 212496 xE xE)))))) (xN 3150 3650 184352 (xN 3000 4216 143326 (xN 2800 4216 131792 (xN 2650 4216 119164 (xN 2650 3800 166008 (xN 2650 3750 170697 (xN 2650 3700 175240 xE xE) xE) (xN 2650 4150 127832 xE xE)) (xN 2800 3800 171071 (xN 2800 3700 178977 xE xE) (xN 2800 4100 144009 xE xE))) (xN 3000 3700 181440 (xN 3000 3250 205849 (xN 3000 3200 208124 xE xE) (xN 3000 3300 203488 xE xE)) (xN 3000 4100 153069 (xN 3000 3800 175004 xE xE) (xN 3000 4150 148969 xE xE)))) (xN 3100 3225 204443 (xN 3075 3800 175794 (xN 3075 3650 184576 (xN 3075 3300 201948 (xN 3075 3250 204084 xE xE) xE) (xN 3075 3750 178815 xE xE)) (xN 3075 4216 146502 (xN 3075 4150 151709 xE xE) (xN 3075 5013 40085 xE xE))) (xN 3100 5013 47154 (xN 3100 3300 201384 (xN 3100 3250 203445 xE xE) (xN 3100 4216 147445 xE xE)) (xN 3150 3250 202095 (xN 3150 3225 203019 xE xE) (xN 3150 3300 200180 xE xE))))) (xN 3225 3700 181468 (xN 3200 3700 181590 (xN 3150 4150 153982 (xN 3150 3800 176259 (xN 3150 3750 179047 (xN 3150 3700 181744 xE xE) xE) (xN 3150 4100 157486 xE xE)) (xN 3150 5013 58353 (xN 3150 4216 149170 xE xE) (xN 3200 3200 202331 xE xE))) (xN 3200 5013 67232 (xN 3200 4100 158590 (xN 3200 3800 176401 xE xE) (xN 3200 4216 150694 xE xE)) (xN 3225 3250 199892 (xN 3225 3225 200709 xE xE) (xN 3225 3300 198193 xE xE)))) (xN 3300 5013 81005 (xN 3250 5013 74643 (xN 3225 4216 151386 (xN 3225 3800 176425 xE xE) (xN 3225 5013 71089 xE xE)) (xN 3300 3800 176311 (xN 3300 3300 195995 xE xE) (xN 3300 4100 160312 xE xE))) (xN 3750 5013 114463 (xN 3650 5013 109452 (xN 3600 5013 106552 xE xE) (xN 3700 5013 112080 xE xE)) (xN 4100 5013 125753 (xN 4000 5013 123352 xE xE) (xN 4150 5013 126746 xE xE))))))
set_option maxRecDepth 60000 in
theorem pieceT032_valid : tableOK pieceT032 = true := by decide +kernel
def pieceTree032 : FiniteTree := yS 7 4100 (yS 5 3200 (yY 2 4) (yS 5 3300 (yS 4 3150 (yY 2 4) (yS 3 3150 (yY 2 4) (yY 2 4))) yC)) (yS 5 3200 (yS 6 3700 (yY 2 4) (yS 2 2650 (yS 0 1450 (yS 1 1450 (yV 0 1) (yS 2 2575 (yY 0 1) (yS 5 3100 (yV 0 4) (yS 2 2600 (yY 0 1) (yY 2 4))))) (yV 0 4)) (yY 2 4))) (yS 5 3300 (yS 4 3150 (yS 2 2650 (yS 1 1450 (yV 0 1) (yS 6 3700 (yS 0 1450 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 5 3250 (yV 0 4) (yS 4 3075 (yY 0 3) (yS 6 3650 (yY 2 4) yC)))) (yS 0 1450 (yS 2 2575 (yY 0 1) (yS 4 3075 (yS 5 3250 (yY 2 4) yC) (yS 6 3750 (yY 2 4) (yS 3 3075 (yS 7 4150 (yY 2 4) yC) (yS 7 4150 (yY 2 4) yC))))) (yS 5 3250 (yV 0 4) yC)))) (yY 2 4)) (yS 4 3225 (yS 2 2650 (yS 1 1450 (yV 0 1) (yS 0 1450 (yS 2 2575 (yY 0 1) (yS 3 3100 (yS 2 2600 (yY 0 1) (yS 6 3700 (yY 2 4) (yS 5 3250 (yY 2 4) yC))) (yS 2 2600 (yY 0 1) (yS 6 3700 (yY 2 4) (yS 5 3250 (yY 2 4) yC))))) (yS 6 3700 (yS 3 3100 (yS 0 1525 (yS 2 2575 (yY 0 1) (yY 2 4)) (yV 0 4)) (yS 2 2575 (yS 1 1525 (yV 0 1) (yS 2 2525 (yV 0 1) (yY 2 4))) (yY 2 4))) (yS 3 3100 (yS 5 3250 (yS 2 2575 (yY 0 4) (yS 2 2600 (yY 0 4) (yY 2 4))) yC) (yS 5 3250 (yS 2 2575 (yS 0 1525 (yY 0 1) (yV 0 4)) (yS 5 3225 (yS 1 1525 (yS 3 3150 (yY 2 4) (yY 2 4)) (yV 0 4)) yC)) yC))))) (yY 2 4)) yC)) yC))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree032_ok : check6 pieceT032 pieceB032 pieceTree032 = true := by decide +kernel
theorem pieceQ032 : NoBox pieceB032 := check6_sound pieceT032 pieceTree032 pieceT032_valid pieceB032 pieceTree032_ok
def pieceB033 : Box := packedBox #[1000,1600,2200,2600,2600,2600,3400,3800] #[2200,2200,2800,3000,3000,3000,3800,4216]
def pieceT033: TickTable := xN 2600 3000 228195 (xN 2200 3000 232231 (xN 1600 3000 211374 xE xE) xE) (xN 3000 3000 216345 (xN 2800 3000 223090 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT033_valid : tableOK pieceT033 = true := by decide +kernel
def pieceTree033 : FiniteTree := yV 1 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree033_ok : check6 pieceT033 pieceB033 pieceTree033 = true := by decide +kernel
theorem pieceQ033 : NoBox pieceB033 := check6_sound pieceT033 pieceTree033 pieceT033_valid pieceB033 pieceTree033_ok
def pieceB034 : Box := packedBox #[1000,1600,2200,2600,2600,3000,3400,3800] #[1600,2200,2800,2900,2900,3200,3800,4216]
def pieceT034: TickTable := xN 2600 2900 234485 (xN 2200 2900 241874 (xN 1600 3200 170851 xE xE) (xN 2200 3200 211667 xE xE)) (xN 2900 2900 224124 (xN 2800 2900 227970 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT034_valid : tableOK pieceT034 = true := by decide +kernel
def pieceTree034 : FiniteTree := yV 1 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree034_ok : check6 pieceT034 pieceB034 pieceTree034 = true := by decide +kernel
theorem pieceQ034 : NoBox pieceB034 := check6_sound pieceT034 pieceTree034 pieceT034_valid pieceB034 pieceTree034_ok
def pieceB035 : Box := packedBox #[1000,1600,2200,2600,2900,3000,3400,3800] #[1600,1900,2800,2900,3200,3200,3800,4216]
def pieceT035: TickTable := xN 2600 3800 163829 (xN 1750 3200 188007 (xN 1600 2575 283079 (xN 1150 2600 260806 (xN 1150 1675 489172 (xN 1000 2575 250956 (xN 1000 1675 518101 xE xE) xE) (xN 1150 2575 267372 xE xE)) (xN 1300 2600 271279 (xN 1300 2575 276707 (xN 1300 1675 463538 xE xE) xE) (xN 1300 3200 97845 xE xE))) (xN 1625 3200 174226 (xN 1600 3125 186871 (xN 1600 2900 229533 (xN 1600 2600 279169 xE xE) xE) (xN 1600 3200 170851 xE xE)) (xN 1675 3125 194668 (xN 1675 2600 279347 (xN 1675 2575 282969 xE xE) xE) (xN 1675 3200 180307 xE xE)))) (xN 2500 4000 134148 (xN 2500 2900 237100 (xN 2200 2900 241874 (xN 1900 3200 199448 (xN 1900 2900 240556 xE xE) xE) (xN 2200 3200 211667 xE xE)) (xN 2500 3600 179599 (xN 2500 3200 214899 (xN 2500 3050 226399 xE xE) xE) (xN 2500 3800 158596 xE xE))) (xN 2575 3700 172632 (xN 2575 3125 220129 (xN 2500 4216 101146 (xN 2500 4100 120016 xE xE) xE) (xN 2575 3200 214716 xE xE)) (xN 2600 2900 234485 (xN 2600 2750 243289 (xN 2575 4216 111011 xE xE) xE) (xN 2600 3200 214581 xE xE))))) (xN 2800 4216 131792 (xN 2750 2900 229750 (xN 2650 3800 166008 (xN 2650 3200 214205 (xN 2650 3125 219198 (xN 2600 4216 113896 xE xE) xE) (xN 2650 3700 175240 xE xE)) (xN 2750 2750 236928 (xN 2650 4216 119164 (xN 2650 4100 134009 xE xE) xE) (xN 2750 2825 233439 xE xE))) (xN 2800 3050 220520 (xN 2750 4216 128040 (xN 2750 4100 141034 (xN 2750 3200 213055 xE xE) xE) (xN 2800 2900 227970 xE xE)) (xN 2800 3800 171071 (xN 2800 3600 186428 (xN 2800 3200 212294 xE xE) xE) (xN 2800 4000 153668 xE xE)))) (xN 2900 4216 138181 (xN 2900 2900 224124 (xN 2825 3200 211869 (xN 2825 2900 227044 (xN 2825 2825 230344 xE xE) xE) (xN 2825 4216 133520 xE xE)) (xN 2900 3800 173394 (xN 2900 3600 187254 (xN 2900 3200 210426 xE xE) xE) (xN 2900 4100 149056 xE xE))) (xN 3125 3800 176139 (xN 3050 3800 175568 (xN 3050 3700 181676 (xN 3050 3200 206821 xE xE) xE) (xN 3125 3200 204682 xE xE)) (xN 3200 3700 181590 (xN 3200 3600 186428 (xN 3200 3200 202331 xE xE) xE) (xN 3200 3800 176401 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT035_valid : tableOK pieceT035 = true := by decide +kernel
def pieceTree035 : FiniteTree := yS 2 2500 (yY 1 3) (yS 0 1300 (yS 7 4000 (yV 2 4) (yS 6 3600 (yS 3 2750 (yV 1 3) (yY 2 4)) (yS 1 1750 (yS 4 3050 (yV 1 3) (yS 3 2750 (yV 1 3) (yS 2 2650 (yS 7 4100 (yY 2 4) (yS 0 1150 (yS 1 1675 (yS 6 3700 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 1 1625 yR (yV 1 3))) (yV 1 3)) (yS 1 1675 (yS 6 3700 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 2 2575 (yY 0 1) (yS 5 3125 (yV 1 3) (yS 3 2825 (yV 1 3) (yS 4 3125 (yV 1 3) (yS 2 2600 (yY 0 1) (yY 2 4))))))) (yV 1 3)))) (yY 2 4)))) (yV 1 3)))) (yY 0 4))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree035_ok : check6 pieceT035 pieceB035 pieceTree035 = true := by decide +kernel
theorem pieceQ035 : NoBox pieceB035 := check6_sound pieceT035 pieceTree035 pieceT035_valid pieceB035 pieceTree035_ok
def pieceB036 : Box := packedBox #[1000,1600,2200,2900,2900,3000,3400,3800] #[1600,1750,2800,3200,3200,3200,3800,4216]
def pieceT036: TickTable := xN 2575 2975 230356 (xN 1600 2575 283079 (xN 1300 2600 271279 (xN 1150 2575 267372 (xN 1000 2575 250956 (xN 1000 1750 494056 (xN 1000 1675 518101 xE xE) (xN 1000 2500 274765 xE xE)) (xN 1150 1675 489172 (xN 1000 2600 242725 xE xE) (xN 1150 1750 469333 xE xE))) (xN 1300 1675 463538 (xN 1225 1750 457928 (xN 1150 2600 260806 xE xE) (xN 1225 2575 272731 xE xE)) (xN 1300 2500 292706 (xN 1300 1750 446995 xE xE) (xN 1300 2575 276707 xE xE)))) (xN 1375 3200 124953 (xN 1325 2575 277772 (xN 1325 1675 459497 (xN 1300 3200 97845 xE xE) (xN 1325 1750 443438 xE xE)) (xN 1375 1675 451573 (xN 1325 3200 108104 xE xE) (xN 1375 2575 279559 xE xE))) (xN 1450 2575 281478 (xN 1450 1750 426190 (xN 1450 1675 440033 xE xE) (xN 1450 2500 295024 xE xE)) (xN 1600 2500 294664 (xN 1450 3200 144311 xE xE) xE)))) (xN 1750 3150 196754 (xN 1675 2600 279347 (xN 1600 3125 186871 (xN 1600 3050 201850 (xN 1600 2600 279169 xE xE) (xN 1600 3075 196957 xE xE)) (xN 1600 3200 170851 (xN 1600 3150 181661 xE xE) (xN 1675 2575 282969 xE xE))) (xN 1750 2575 282356 (xN 1675 3200 180307 (xN 1675 3125 194668 xE xE) (xN 1750 2500 292310 xE xE)) (xN 1750 3075 209318 (xN 1750 3050 213376 xE xE) (xN 1750 3125 201011 xE xE)))) (xN 2500 3600 179599 (xN 2500 3075 224540 (xN 2200 3200 211667 (xN 1750 3200 188007 xE xE) (xN 2500 3050 226399 xE xE)) (xN 2500 3150 218825 (xN 2500 3125 220753 xE xE) (xN 2500 3200 214899 xE xE))) (xN 2500 4100 120016 (xN 2500 3800 158596 (xN 2500 3700 169448 xE xE) (xN 2500 4000 134148 xE xE)) (xN 2500 4216 101146 (xN 2500 4150 112275 xE xE) xE))))) (xN 2900 4216 138181 (xN 2650 4150 127832 (xN 2650 2975 228598 (xN 2575 3800 162636 (xN 2575 3200 214716 (xN 2575 3125 220129 xE xE) (xN 2575 3700 172632 xE xE)) (xN 2600 3800 163829 (xN 2575 4216 111011 xE xE) (xN 2600 4216 113896 xE xE))) (xN 2650 3200 214205 (xN 2650 3125 219198 (xN 2650 3075 222418 xE xE) (xN 2650 3150 217556 xE xE)) (xN 2650 3800 166008 (xN 2650 3700 175240 xE xE) (xN 2650 4100 134009 xE xE)))) (xN 2800 4216 131792 (xN 2800 3200 212294 (xN 2800 3050 220520 (xN 2650 4216 119164 xE xE) (xN 2800 3125 216504 xE xE)) (xN 2800 3800 171071 (xN 2800 3600 186428 xE xE) (xN 2800 4000 153668 xE xE))) (xN 2900 3200 210426 (xN 2900 3050 217670 (xN 2900 2975 220997 xE xE) (xN 2900 3125 214145 xE xE)) (xN 2900 4100 149056 (xN 2900 3800 173394 xE xE) xE)))) (xN 3075 4216 146502 (xN 3050 3200 206821 (xN 2975 4216 142143 (xN 2975 3125 212104 (xN 2975 2975 218238 xE xE) (xN 2975 3200 208739 xE xE)) (xN 3050 3125 209841 (xN 3050 3050 212659 xE xE) (xN 3050 3150 208856 xE xE))) (xN 3050 4100 154739 (xN 3050 3700 181676 (xN 3050 3600 187409 xE xE) (xN 3050 3800 175568 xE xE)) (xN 3050 4216 145503 (xN 3050 4150 150850 xE xE) (xN 3075 3200 206132 xE xE)))) (xN 3200 3200 202331 (xN 3125 3700 181775 (xN 3125 3200 204682 (xN 3125 3125 207364 xE xE) (xN 3125 3600 187051 xE xE)) (xN 3125 4216 148333 (xN 3125 3800 176139 xE xE) (xN 3150 3150 205659 xE xE))) (xN 3200 4100 158590 (xN 3200 3700 181590 (xN 3200 3600 186428 xE xE) (xN 3200 3800 176401 xE xE)) (xN 3200 4216 150694 (xN 3200 4150 155262 xE xE) xE)))))
set_option maxRecDepth 60000 in
theorem pieceT036_valid : tableOK pieceT036 = true := by decide +kernel
def pieceTree036 : FiniteTree := yS 2 2500 (yS 0 1300 (yY 0 1) (yS 7 4000 (yS 0 1450 (yY 0 1) (yV 0 4)) (yS 0 1450 (yY 0 1) (yV 0 4)))) (yS 4 3050 (yY 1 3) (yS 0 1300 (yS 7 4000 (yV 2 4) (yS 6 3600 (yY 2 4) (yS 2 2650 (yS 3 3050 (yS 7 4100 (yY 2 4) (yS 0 1150 (yS 2 2575 (yY 0 1) (yS 6 3700 (yY 2 4) (yS 3 2975 (yS 5 3125 (yV 1 3) (yS 4 3125 (yY 1 3) (yS 1 1675 (yS 2 2600 (yY 0 1) (yY 2 4)) (yV 1 3)))) (yY 2 4)))) (yS 1 1675 (yS 6 3700 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 2 2575 (yY 0 1) (yS 5 3125 (yV 1 3) (yS 2 2600 (yY 0 1) (yY 2 4))))) (yV 1 3)))) (yS 7 4100 (yY 2 4) (yS 0 1150 (yS 2 2575 (yY 0 1) (yS 6 3700 (yY 2 4) (yS 3 3125 (yY 2 4) (yY 2 4)))) (yS 6 3700 (yY 2 4) (yS 5 3125 (yV 1 3) (yS 7 4150 (yY 2 4) (yS 4 3125 (yS 2 2575 (yS 1 1675 (yY 0 1) (yV 1 3)) (yY 2 4)) (yS 5 3150 (yV 1 3) (yS 3 3125 (yS 2 2575 (yS 1 1675 (yY 0 1) (yY 1 3)) (yY 2 4)) (yS 2 2575 (yS 1 1675 (yY 0 1) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4))))))))))) (yY 2 4)))) (yS 3 3050 (yY 0 4) (yS 7 4000 (yV 2 4) (yS 4 3125 (yV 0 4) (yS 6 3600 (yY 2 4) (yS 0 1450 (yS 2 2650 (yS 7 4100 (yY 2 4) (yS 6 3700 (yY 2 4) (yS 7 4150 (yY 2 4) (yS 3 3125 (yS 3 3075 (yY 0 4) (yS 2 2575 (yS 1 1675 (yS 0 1375 (yY 0 1) (yY 0 1)) (yY 1 3)) (yY 2 4))) (yS 0 1375 (yS 2 2575 (yS 0 1325 (yY 0 1) (yS 1 1675 (yY 0 1) (yV 0 4))) (yY 2 4)) (yV 0 4)))))) (yY 2 4)) (yV 0 4))))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree036_ok : check6 pieceT036 pieceB036 pieceTree036 = true := by decide +kernel
theorem pieceQ036 : NoBox pieceB036 := check6_sound pieceT036 pieceTree036 pieceT036_valid pieceB036 pieceTree036_ok
def pieceB037 : Box := packedBox #[1000,1750,2200,2900,2900,3000,3400,3800] #[1600,1900,2800,3200,3200,3200,3800,4216]
def pieceT037: TickTable := xN 2800 3200 212294 (xN 1900 3200 199448 (xN 1750 3200 188007 xE xE) (xN 2200 3200 211667 xE xE)) (xN 3200 3200 202331 (xN 2900 3200 210426 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT037_valid : tableOK pieceT037 = true := by decide +kernel
def pieceTree037 : FiniteTree := yV 1 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree037_ok : check6 pieceT037 pieceB037 pieceTree037 = true := by decide +kernel
theorem pieceQ037 : NoBox pieceB037 := check6_sound pieceT037 pieceTree037 pieceT037_valid pieceB037 pieceTree037_ok
def pieceB038 : Box := packedBox #[1000,1900,2200,2600,2900,3000,3400,3800] #[1600,2200,2800,3200,3200,3200,3800,4216]
def pieceT038: TickTable := xN 2600 3200 214581 (xN 2200 3200 211667 (xN 1900 3200 199448 xE xE) xE) (xN 3200 3200 202331 (xN 2800 3200 212294 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT038_valid : tableOK pieceT038 = true := by decide +kernel
def pieceTree038 : FiniteTree := yV 1 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree038_ok : check6 pieceT038 pieceB038 pieceTree038 = true := by decide +kernel
theorem pieceQ038 : NoBox pieceB038 := check6_sound pieceT038 pieceTree038 pieceT038_valid pieceB038 pieceTree038_ok
def pieceB039 : Box := packedBox #[1000,1600,2200,2600,2600,3200,3400,3800] #[1600,2200,2800,3000,3000,3400,3800,4216]
def pieceT039: TickTable := xN 2500 3600 179599 (xN 1750 3400 148844 (xN 1600 2800 246750 (xN 1300 2500 292706 (xN 1000 2800 167769 (xN 1000 2500 274765 (xN 1000 1750 494056 xE xE) xE) (xN 1300 1750 446995 xE xE)) (xN 1300 3000 171896 (xN 1300 2800 225386 xE xE) (xN 1600 2500 294664 xE xE))) (xN 1600 3400 119678 (xN 1600 3300 147255 (xN 1600 3000 211374 xE xE) (xN 1600 3350 134111 xE xE)) (xN 1750 2500 292310 (xN 1600 3500 84246 xE xE) (xN 1750 3000 221322 xE xE)))) (xN 2200 3000 232231 (xN 1900 3350 176030 (xN 1900 3000 227508 (xN 1900 2800 253097 xE xE) (xN 1900 3300 184119 xE xE)) (xN 1900 3500 149491 (xN 1900 3400 167601 xE xE) (xN 2200 2800 251149 xE xE))) (xN 2500 3300 206753 (xN 2500 2800 243812 (xN 2200 3400 188979 xE xE) (xN 2500 3000 230052 xE xE)) (xN 2500 3400 198185 (xN 2500 3350 202524 xE xE) (xN 2500 3500 189153 xE xE))))) (xN 2800 4000 153668 (xN 2800 2800 232497 (xN 2600 3000 228195 (xN 2500 4100 120016 (xN 2500 4000 134148 (xN 2500 3800 158596 xE xE) xE) (xN 2500 4216 101146 xE xE)) (xN 2600 3600 182704 (xN 2600 3400 199490 xE xE) (xN 2600 4000 142154 xE xE))) (xN 2800 3400 200103 (xN 2800 3300 206376 (xN 2800 3000 223090 xE xE) (xN 2800 3350 203285 xE xE)) (xN 2800 3600 186428 (xN 2800 3500 193461 xE xE) (xN 2800 3800 171071 xE xE)))) (xN 3000 4000 160860 (xN 3000 3350 201040 (xN 2800 4216 131792 (xN 2800 4100 144009 xE xE) (xN 3000 3000 216345 xE xE)) (xN 3000 3600 187492 (xN 3000 3400 198506 xE xE) (xN 3000 3800 175004 xE xE))) (xN 3500 5013 99803 (xN 3300 5013 81005 (xN 3000 4216 143326 xE xE) (xN 3350 5013 86565 xE xE)) (xN 4000 5013 123352 (xN 3600 5013 106552 xE xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT039_valid : tableOK pieceT039 = true := by decide +kernel
def pieceTree039 : FiniteTree := yS 0 1300 (yS 2 2500 (yS 1 1900 (yS 7 4000 (yS 1 1750 (yY 0 1) (yY 1 3)) (yS 1 1750 (yY 0 1) (yY 1 3))) (yV 1 3)) (yS 1 1900 (yS 7 4000 (yS 4 2800 (yV 0 3) (yY 2 4)) (yS 5 3300 (yY 1 3) (yS 6 3600 (yS 6 3500 (yY 1 4) (yS 4 2800 (yV 0 3) (yS 7 4100 (yV 2 4) (yS 3 2800 (yS 5 3350 (yY 1 3) yC) (yS 5 3350 (yY 2 4) yC))))) yC))) (yY 1 3))) (yY 0 3)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree039_ok : check6 pieceT039 pieceB039 pieceTree039 = true := by decide +kernel
theorem pieceQ039 : NoBox pieceB039 := check6_sound pieceT039 pieceTree039 pieceT039_valid pieceB039 pieceTree039_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB040 : Box := packedBox #[1000,1600,2200,2600,3000,3200,3400,3800] #[1600,1900,2500,3000,3400,3400,3600,4216]
def pieceT040: TickTable := xN 1750 3200 188007 (xN 1525 1750 416185 (xN 1300 2500 292706 (xN 1000 2350 319660 (xN 1000 1900 448559 (xN 1000 1750 494056 xE xE) xE) (xN 1300 1750 446995 (xN 1000 2500 274765 xE xE) xE)) (xN 1450 3000 195976 (xN 1450 2500 295024 (xN 1450 1750 426190 xE xE) xE) (xN 1450 3200 144311 xE xE))) (xN 1600 2500 294664 (xN 1600 1900 383793 (xN 1525 3000 204505 (xN 1525 2500 295129 xE xE) xE) (xN 1600 2350 317322 xE xE)) (xN 1750 2500 292310 (xN 1600 3200 170851 (xN 1600 3000 211374 xE xE) xE) (xN 1750 3000 221322 xE xE)))) (xN 2500 3400 198185 (xN 2350 3000 231838 (xN 1900 2350 305093 (xN 1750 3600 96744 (xN 1750 3400 148844 xE xE) xE) (xN 1900 3600 129110 (xN 1900 3400 167601 xE xE) xE)) (xN 2350 4000 118019 (xN 2350 3600 172978 (xN 2350 3400 194705 xE xE) xE) (xN 2500 3000 230052 xE xE))) (xN 3000 3400 198506 (xN 2600 3400 199490 (xN 2500 4000 134148 (xN 2500 3600 179599 xE xE) xE) (xN 2600 4000 142154 xE xE)) (xN 3400 3400 190050 (xN 3000 4000 160860 (xN 3000 3600 187492 xE xE) xE) (xN 3400 3600 183586 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT040_valid : tableOK pieceT040 = true := by decide +kernel
def pieceTree040 : FiniteTree := yS 2 2350 (yY 0 1) (yS 0 1300 (yS 1 1750 (yY 0 1) (yY 1 4)) (yS 1 1750 (yS 7 4000 (yY 2 4) (yS 0 1450 (yY 0 1) (yS 4 3200 (yY 0 3) (yS 0 1525 (yY 0 1) (yY 0 2))))) (yY 1 4)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree040_ok : check6 pieceT040 pieceB040 pieceTree040 = true := by decide +kernel
theorem pieceQ040 : NoBox pieceB040 := check6_sound pieceT040 pieceTree040 pieceT040_valid pieceB040 pieceTree040_ok
def pieceB041 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3400,3800] #[1600,1900,2800,3000,3400,3400,3600,4000]
def pieceT041: TickTable := xN 3000 3400 198506 (xN 2600 3600 182704 (xN 2500 4000 134148 xE xE) (xN 2800 4000 153668 xE xE)) (xN 3400 3400 190050 (xN 3000 3600 187492 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT041_valid : tableOK pieceT041 = true := by decide +kernel
def pieceTree041 : FiniteTree := yV 2 4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree041_ok : check6 pieceT041 pieceB041 pieceTree041 = true := by decide +kernel
theorem pieceQ041 : NoBox pieceB041 := check6_sound pieceT041 pieceTree041 pieceT041_valid pieceB041 pieceTree041_ok
def pieceB042 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3400,4000] #[1300,1900,2800,3000,3400,3400,3600,4216]
def pieceT042: TickTable := xN 2600 3200 214581 (xN 1675 3300 159516 (xN 1225 2575 272731 (xN 1150 1675 489172 (xN 1075 2650 237965 (xN 1000 2575 250956 (xN 1000 1750 494056 xE xE) (xN 1075 1675 503125 xE xE)) (xN 1100 2650 241382 (xN 1100 1675 498372 xE xE) xE)) (xN 1150 2700 233518 (xN 1150 2575 267372 (xN 1150 1750 469333 xE xE) (xN 1150 2650 247389 xE xE)) (xN 1225 1750 457928 (xN 1150 2800 203965 xE xE) xE))) (xN 1600 2800 246750 (xN 1300 2800 225386 (xN 1300 2575 276707 (xN 1300 1750 446995 xE xE) (xN 1300 2700 248963 xE xE)) (xN 1600 2650 271267 (xN 1600 2575 283079 xE xE) xE)) (xN 1625 3300 151652 (xN 1600 3500 84246 (xN 1600 3400 119678 xE xE) (xN 1600 3550 59440 xE xE)) (xN 1675 2650 272031 (xN 1625 3600 41515 xE xE) xE)))) (xN 2500 3400 198185 (xN 1750 2800 251242 (xN 1675 3600 70473 (xN 1675 3500 108075 (xN 1675 3400 136031 xE xE) (xN 1675 3550 91159 xE xE)) (xN 1750 2650 272216 (xN 1750 2575 282356 xE xE) xE)) (xN 1900 3400 167601 (xN 1750 3500 125339 (xN 1750 3400 148844 xE xE) (xN 1750 3600 96744 xE xE)) (xN 2500 3200 214899 (xN 1900 3600 129110 xE xE) xE))) (xN 2575 3500 190861 (xN 2575 3100 221888 (xN 2500 3600 179599 (xN 2500 3500 189153 xE xE) (xN 2500 4100 120016 xE xE)) (xN 2575 3300 207173 (xN 2575 3200 214716 xE xE) xE)) (xN 2575 4150 120746 (xN 2575 3600 182014 (xN 2575 3550 186500 xE xE) (xN 2575 4100 127615 xE xE)) (xN 2600 3100 221564 (xN 2575 4216 111011 xE xE) xE))))) (xN 2800 4216 131792 (xN 2650 4150 127832 (xN 2650 3200 214205 (xN 2600 4100 129868 (xN 2600 3400 199490 (xN 2600 3300 207231 xE xE) (xN 2600 3600 182704 xE xE)) (xN 2650 3100 220819 (xN 2600 4150 123245 xE xE) xE)) (xN 2650 3550 188079 (xN 2650 3400 199878 (xN 2650 3300 207231 xE xE) (xN 2650 3500 192120 xE xE)) (xN 2650 4100 134009 (xN 2650 3600 183923 xE xE) xE))) (xN 2800 3200 212294 (xN 2700 3400 200103 (xN 2700 3300 207083 (xN 2650 4216 119164 xE xE) (xN 2700 3350 203641 xE xE)) (xN 2800 3100 217864 (xN 2700 4216 123852 xE xE) xE)) (xN 2800 3600 186428 (xN 2800 3350 203285 (xN 2800 3300 206376 xE xE) (xN 2800 3400 200103 xE xE)) (xN 2800 4150 138890 (xN 2800 4100 144009 xE xE) xE)))) (xN 3200 3600 186428 (xN 3000 4216 143326 (xN 3000 3400 198506 (xN 3000 3300 203488 (xN 3000 3200 208124 xE xE) (xN 3000 3350 201040 xE xE)) (xN 3000 4100 153069 (xN 3000 3600 187492 xE xE) xE)) (xN 3200 3300 198879 (xN 3100 3600 187201 (xN 3100 3350 199235 xE xE) (xN 3100 5013 47154 xE xE)) (xN 3200 3400 195073 (xN 3200 3350 197020 xE xE) xE))) (xN 3400 5013 91483 (xN 3300 3600 185213 (xN 3300 3300 195995 (xN 3200 5013 67232 xE xE) (xN 3300 3400 192749 xE xE)) (xN 3350 5013 86565 (xN 3300 5013 81005 xE xE) xE)) (xN 4000 5013 123352 (xN 3550 5013 103348 (xN 3500 5013 99803 xE xE) xE) (xN 4150 5013 126746 (xN 4100 5013 125753 xE xE) xE)))))
set_option maxRecDepth 60000 in
theorem pieceT042_valid : tableOK pieceT042 = true := by decide +kernel
def pieceTree042 : FiniteTree := yS 1 1750 (yS 4 3200 (yS 2 2650 (yS 3 2800 (yS 7 4100 (yY 2 4) (yS 0 1150 (yS 2 2575 (yY 0 1) (yS 6 3500 (yY 1 4) (yS 1 1675 (yS 5 3300 (yS 1 1625 yR (yY 1 4)) (yS 7 4150 (yY 2 4) (yS 4 3100 (yS 6 3550 (yY 1 4) yC) (yS 0 1075 yR (yS 3 2700 (yS 0 1100 (yY 0 1) (yY 0 1)) (yS 5 3350 (yY 2 4) yC)))))) (yY 1 4)))) (yS 2 2575 (yY 0 2) (yS 6 3500 (yY 1 4) (yS 3 2700 (yV 0 2) (yS 5 3300 (yY 2 4) (yS 5 3350 (yY 2 4) yC))))))) (yS 7 4100 (yV 2 4) (yS 0 1150 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 2 2575 (yS 6 3500 (yY 1 4) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4))))) (yY 2 4)) (yS 4 3300 (yS 3 2800 (yS 2 2650 (yS 0 1150 (yS 2 2575 (yY 0 1) (yS 7 4100 (yV 2 4) (yS 1 1675 (yS 6 3500 (yY 1 4) (yS 0 1075 yR (yS 5 3300 (yS 0 1100 (yY 0 1) (yY 0 1)) yC))) (yY 1 4)))) (yS 2 2575 (yY 0 2) (yS 7 4100 (yV 2 4) (yS 3 2700 (yV 0 2) (yS 6 3500 (yY 1 4) (yS 5 3300 (yY 2 4) yC)))))) (yY 2 4)) (yS 2 2650 (yS 0 1150 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 2 2575 (yS 7 4100 (yY 2 4) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4))) (yY 2 4))) yC)) (yY 1 4)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree042_ok : check6 pieceT042 pieceB042 pieceTree042 = true := by decide +kernel
theorem pieceQ042 : NoBox pieceB042 := check6_sound pieceT042 pieceTree042 pieceT042_valid pieceB042 pieceTree042_ok
def pieceB043 : Box := packedBox #[1300,1600,2500,2600,3000,3200,3400,4000] #[1600,1900,2800,3000,3400,3400,3600,4216]
def pieceT043: TickTable := xN 2650 4100 134009 (xN 1750 3400 148844 (xN 1600 3100 191967 (xN 1450 3100 171769 (xN 1300 3000 171896 (xN 1300 2800 225386 (xN 1300 2650 260253 xE xE) xE) (xN 1450 3000 195976 (xN 1300 3100 139339 xE xE) xE)) (xN 1600 2650 271267 (xN 1450 3300 111144 (xN 1450 3200 144311 xE xE) xE) (xN 1600 3000 211374 (xN 1600 2800 246750 xE xE) xE))) (xN 1750 2800 251242 (xN 1600 3400 119678 (xN 1600 3300 147255 (xN 1600 3200 170851 xE xE) xE) (xN 1750 2650 272216 (xN 1600 3500 84246 xE xE) xE)) (xN 1750 3200 188007 (xN 1750 3100 205198 (xN 1750 3000 221322 xE xE) xE) (xN 1750 3300 169406 xE xE)))) (xN 2500 3600 179599 (xN 2500 3200 214899 (xN 1900 3400 167601 (xN 1750 3600 96744 (xN 1750 3500 125339 xE xE) xE) (xN 2500 3000 230052 (xN 1900 3600 129110 xE xE) xE)) (xN 2500 3500 189153 (xN 2500 3400 198185 (xN 2500 3300 206753 xE xE) xE) (xN 2500 3550 184445 xE xE))) (xN 2650 3300 207231 (xN 2600 3400 199490 (xN 2500 4216 101146 (xN 2500 4100 120016 xE xE) xE) (xN 2650 3200 214205 (xN 2650 3000 227085 xE xE) xE)) (xN 2650 3550 188079 (xN 2650 3500 192120 (xN 2650 3400 199878 xE xE) xE) (xN 2650 3600 183923 xE xE))))) (xN 3100 3550 189781 (xN 2900 4216 138181 (xN 2800 4100 144009 (xN 2800 3300 206376 (xN 2800 3200 212294 (xN 2650 4216 119164 xE xE) xE) (xN 2800 3600 186428 (xN 2800 3400 200103 xE xE) xE)) (xN 2900 3350 202402 (xN 2900 3300 205164 (xN 2800 4216 131792 xE xE) xE) (xN 2900 3400 199554 xE xE))) (xN 3000 4100 153069 (xN 3000 3350 201040 (xN 3000 3300 203488 (xN 3000 3200 208124 xE xE) xE) (xN 3000 3600 187492 (xN 3000 3400 198506 xE xE) xE)) (xN 3100 3350 199235 (xN 3100 3300 201384 (xN 3000 4216 143326 xE xE) xE) (xN 3100 3400 197001 xE xE)))) (xN 3250 5013 74643 (xN 3200 3550 188718 (xN 3200 3300 198879 (xN 3100 5013 47154 (xN 3100 3600 187201 xE xE) xE) (xN 3200 3400 195073 (xN 3200 3350 197020 xE xE) xE)) (xN 3250 3300 197483 (xN 3200 5013 67232 (xN 3200 3600 186428 xE xE) xE) (xN 3250 3600 185874 xE xE))) (xN 3400 5013 91483 (xN 3300 3600 185213 (xN 3300 3400 192749 (xN 3300 3300 195995 xE xE) xE) (xN 3350 5013 86565 (xN 3300 5013 81005 xE xE) xE)) (xN 4000 5013 123352 (xN 3550 5013 103348 (xN 3500 5013 99803 xE xE) xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT043_valid : tableOK pieceT043 = true := by decide +kernel
def pieceTree043 : FiniteTree := yS 1 1750 (yS 4 3200 (yS 2 2650 (yS 3 2800 (yY 0 2) (yS 0 1450 (yS 7 4100 (yV 2 4) (yS 4 3100 (yY 0 3) (yS 6 3500 (yY 1 4) (yS 5 3300 (yY 2 4) (yS 3 2900 (yS 6 3550 (yY 2 4) yC) (yS 5 3350 (yY 2 4) yC)))))) (yY 0 3))) (yY 2 4)) (yS 4 3300 (yS 3 2800 (yS 2 2650 (yY 0 2) (yY 2 4)) (yS 2 2650 (yS 0 1450 (yS 7 4100 (yY 2 4) (yS 6 3500 (yY 1 4) (yS 5 3300 (yS 3 2900 (yS 4 3250 (yY 2 4) yC) (yY 2 4)) yC))) (yS 7 4100 (yY 2 4) (yS 6 3500 (yY 1 4) (yS 5 3300 (yY 0 4) yC)))) (yY 2 4))) yC)) (yY 1 4)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree043_ok : check6 pieceT043 pieceB043 pieceTree043 = true := by decide +kernel
theorem pieceQ043 : NoBox pieceB043 := check6_sound pieceT043 pieceTree043 pieceT043_valid pieceB043 pieceTree043_ok
def pieceB044 : Box := packedBox #[1000,1900,2200,2600,3000,3200,3400,3800] #[1600,2200,2800,3000,3400,3400,3600,4216]
def pieceT044: TickTable := xN 2600 3400 199490 (xN 2200 3400 188979 (xN 1900 3600 129110 xE xE) (xN 2200 3600 163333 xE xE)) (xN 3000 3400 198506 (xN 2800 3400 200103 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT044_valid : tableOK pieceT044 = true := by decide +kernel
def pieceTree044 : FiniteTree := yV 1 4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree044_ok : check6 pieceT044 pieceB044 pieceTree044 = true := by decide +kernel
theorem pieceQ044 : NoBox pieceB044 := check6_sound pieceT044 pieceTree044 pieceT044_valid pieceB044 pieceTree044_ok
def pieceB045 : Box := packedBox #[1000,1600,2200,3000,3000,3200,3400,3800] #[1600,1900,2500,3400,3400,3400,3600,4216]
def pieceT045: TickTable := xN 2350 3300 204677 (xN 1600 2500 294664 (xN 1450 2500 295024 (xN 1300 1750 446995 (xN 1000 2350 319660 (xN 1000 1900 448559 (xN 1000 1750 494056 xE xE) xE) (xN 1000 2500 274765 (xN 1000 2425 297564 xE xE) xE)) (xN 1300 2500 292706 (xN 1300 2425 308360 (xN 1300 1900 415168 xE xE) xE) (xN 1450 1750 426190 (xN 1450 1675 440033 xE xE) xE))) (xN 1525 3300 131706 (xN 1525 2425 307439 (xN 1525 1750 416185 (xN 1525 1675 428840 xE xE) xE) (xN 1525 3200 159125 (xN 1525 2500 295129 xE xE) xE)) (xN 1600 1900 383793 (xN 1600 1750 406376 (xN 1600 1675 417925 xE xE) xE) (xN 1600 2425 306065 (xN 1600 2350 317322 xE xE) xE)))) (xN 1750 3150 196754 (xN 1675 3300 159516 (xN 1600 3300 147255 (xN 1600 3200 170851 (xN 1600 3150 181661 xE xE) xE) (xN 1675 3200 180307 (xN 1675 2500 293704 xE xE) xE)) (xN 1675 3600 70473 (xN 1675 3500 108075 (xN 1675 3400 136031 xE xE) xE) (xN 1750 2500 292310 (xN 1750 2425 302107 xE xE) xE))) (xN 1900 2350 305093 (xN 1750 3400 148844 (xN 1750 3300 169406 (xN 1750 3200 188007 xE xE) xE) (xN 1750 3600 96744 (xN 1750 3500 125339 xE xE) xE)) (xN 1900 3600 129110 (xN 1900 3400 167601 (xN 1900 2425 296815 xE xE) xE) (xN 2350 3200 214157 (xN 2350 3150 218729 xE xE) xE))))) (xN 3150 3300 200180 (xN 2500 3300 206753 (xN 2425 3200 214725 (xN 2350 3600 172978 (xN 2350 3500 184170 (xN 2350 3400 194705 xE xE) xE) (xN 2350 4100 99697 (xN 2350 4000 118019 xE xE) xE)) (xN 2425 4100 110883 (xN 2425 3600 176613 (xN 2425 3300 205935 xE xE) xE) (xN 2500 3200 214899 (xN 2500 3150 218825 xE xE) xE))) (xN 3000 3200 208124 (xN 2500 3600 179599 (xN 2500 3500 189153 (xN 2500 3400 198185 xE xE) xE) (xN 2500 4100 120016 (xN 2500 4000 134148 xE xE) xE)) (xN 3000 3600 187492 (xN 3000 3400 198506 (xN 3000 3300 203488 xE xE) xE) (xN 3000 4100 153069 (xN 3000 4000 160860 xE xE) xE)))) (xN 3300 3400 192749 (xN 3200 3600 186428 (xN 3150 5013 58353 (xN 3150 4100 157486 (xN 3150 3400 196088 xE xE) xE) (xN 3200 3400 195073 (xN 3200 3200 202331 xE xE) xE)) (xN 3225 3300 198193 (xN 3200 5013 67232 (xN 3200 4100 158590 xE xE) xE) (xN 3300 3300 195995 (xN 3225 5013 71089 xE xE) xE))) (xN 3400 4000 166569 (xN 3300 5013 81005 (xN 3300 4100 160312 (xN 3300 3600 185213 xE xE) xE) (xN 3400 3600 183586 (xN 3400 3400 190050 xE xE) xE)) (xN 4000 5013 123352 (xN 3500 5013 99803 (xN 3400 5013 91483 xE xE) xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT045_valid : tableOK pieceT045 = true := by decide +kernel
def pieceTree045 : FiniteTree := yS 2 2350 (yY 0 1) (yS 0 1300 (yS 1 1750 (yY 0 1) (yS 7 4000 (yY 2 4) (yS 2 2425 (yY 0 1) (yS 4 3200 (yY 1 4) (yS 4 3300 (yY 1 4) yC))))) (yS 7 4000 (yY 2 4) (yS 4 3200 (yS 1 1750 (yS 0 1450 (yY 0 1) (yS 0 1525 (yY 0 1) (yS 7 4100 (yY 2 4) (yS 1 1675 (yY 0 1) (yY 0 3))))) (yY 1 4)) (yS 4 3300 (yS 3 3150 (yS 1 1750 (yS 0 1450 (yY 0 1) (yS 0 1525 (yY 0 1) (yS 7 4100 (yS 2 2425 (yY 0 1) (yY 2 4)) (yS 5 3300 (yY 0 4) (yS 6 3500 (yS 1 1675 (yY 0 1) (yV 1 4)) yC))))) (yY 1 4)) (yS 1 1750 (yS 0 1450 (yY 0 1) (yS 7 4100 (yY 2 4) (yS 6 3500 (yS 1 1675 (yY 0 1) (yY 1 4)) (yS 5 3300 (yS 3 3225 (yS 1 1675 (yY 0 1) (yY 1 4)) yC) yC)))) (yY 1 4))) yC))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree045_ok : check6 pieceT045 pieceB045 pieceTree045 = true := by decide +kernel
theorem pieceQ045 : NoBox pieceB045 := check6_sound pieceT045 pieceTree045 pieceT045_valid pieceB045 pieceTree045_ok
def pieceB046 : Box := packedBox #[1000,1600,2500,3000,3000,3200,3400,3800] #[1600,1900,2800,3400,3400,3400,3600,4216]
def pieceT046: TickTable := xN 2650 4100 134009 (xN 1750 3600 96744 (xN 1600 3300 147255 (xN 1150 2575 267372 (xN 1000 2575 250956 (xN 1000 1750 494056 xE xE) (xN 1150 1750 469333 xE xE)) (xN 1600 2575 283079 (xN 1450 3300 111144 xE xE) (xN 1600 3050 201850 xE xE))) (xN 1750 3050 213376 (xN 1600 3500 84246 (xN 1600 3400 119678 xE xE) (xN 1750 2575 282356 xE xE)) (xN 1750 3400 148844 (xN 1750 3300 169406 xE xE) (xN 1750 3500 125339 xE xE)))) (xN 2500 4100 120016 (xN 2500 3300 206753 (xN 1900 3600 129110 (xN 1900 3400 167601 xE xE) (xN 2500 3050 226399 xE xE)) (xN 2500 3600 179599 (xN 2500 3500 189153 xE xE) (xN 2500 4000 134148 xE xE))) (xN 2650 3050 223995 (xN 2575 3600 182014 (xN 2500 4216 101146 xE xE) (xN 2575 4216 111011 xE xE)) (xN 2650 3500 192120 (xN 2650 3300 207231 xE xE) (xN 2650 3600 183923 xE xE))))) (xN 3200 3300 198879 (xN 3000 4216 143326 (xN 2800 4216 131792 (xN 2800 3600 186428 (xN 2650 4216 119164 xE xE) (xN 2800 4000 153668 xE xE)) (xN 3000 3400 198506 (xN 3000 3300 203488 xE xE) (xN 3000 3600 187492 xE xE))) (xN 3050 4216 145503 (xN 3050 3400 197808 (xN 3050 3300 202487 xE xE) (xN 3050 3600 187409 xE xE)) (xN 3100 3400 197001 (xN 3100 3300 201384 xE xE) (xN 3100 4216 147445 xE xE)))) (xN 3300 4216 153196 (xN 3200 5013 67232 (xN 3200 3600 186428 (xN 3200 3400 195073 xE xE) (xN 3200 4216 150694 xE xE)) (xN 3300 3400 192749 (xN 3300 3300 195995 xE xE) (xN 3300 3600 185213 xE xE))) (xN 3400 5013 91483 (xN 3400 3400 190050 (xN 3300 5013 81005 xE xE) (xN 3400 3600 183586 xE xE)) (xN 4000 5013 123352 (xN 3500 5013 99803 xE xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT046_valid : tableOK pieceT046 = true := by decide +kernel
def pieceTree046 : FiniteTree := yS 7 4000 (yV 2 4) (yS 0 1300 (yS 4 3200 (yY 2 4) (yS 3 3200 (yS 4 3300 (yS 2 2650 (yS 3 3100 (yS 1 1750 (yS 3 3050 (yS 0 1150 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 7 4100 (yV 2 4) (yS 6 3500 (yY 1 4) (yS 5 3300 (yY 2 4) yC)))) (yY 2 4)) (yY 1 4)) (yY 2 4)) (yY 2 4)) yC) (yS 4 3300 (yY 2 4) yC))) (yS 4 3200 (yY 2 4) (yS 3 3200 (yS 4 3300 (yS 2 2650 (yS 3 3100 (yS 1 1750 (yS 3 3050 (yS 0 1450 (yS 7 4100 (yV 2 4) (yS 6 3500 (yY 1 4) (yS 5 3300 (yY 2 4) yC))) (yS 7 4100 (yV 2 4) (yS 6 3500 (yY 1 4) (yS 5 3300 (yY 0 4) yC)))) (yY 2 4)) (yY 1 4)) (yY 2 4)) (yY 2 4)) yC) (yS 4 3300 (yY 2 4) yC))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree046_ok : check6 pieceT046 pieceB046 pieceTree046 = true := by decide +kernel
theorem pieceQ046 : NoBox pieceB046 := check6_sound pieceT046 pieceTree046 pieceT046_valid pieceB046 pieceTree046_ok
def pieceB047 : Box := packedBox #[1000,1900,2200,3000,3000,3200,3400,3800] #[1600,2200,2800,3400,3400,3400,3600,4216]
def pieceT047: TickTable := xN 2800 3400 200103 (xN 2200 3400 188979 (xN 1900 3600 129110 xE xE) (xN 2200 3600 163333 xE xE)) (xN 3400 3400 190050 (xN 3000 3400 198506 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT047_valid : tableOK pieceT047 = true := by decide +kernel
def pieceTree047 : FiniteTree := yV 1 4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree047_ok : check6 pieceT047 pieceB047 pieceTree047 = true := by decide +kernel
theorem pieceQ047 : NoBox pieceB047 := check6_sound pieceT047 pieceTree047 pieceT047_valid pieceB047 pieceTree047_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB048 : Box := packedBox #[1000,1600,2200,2600,3000,3200,3600,3800] #[1600,2200,2500,3000,3300,3300,3800,4216]
def pieceT048: TickTable := xN 1900 2425 296815 (xN 1450 2425 308332 (xN 1300 1825 430904 (xN 1075 1900 439881 (xN 1000 2350 319660 (xN 1000 1825 470949 (xN 1000 1750 494056 xE xE) (xN 1000 1900 448559 xE xE)) (xN 1000 2500 274765 (xN 1000 2425 297564 xE xE) xE)) (xN 1150 1900 431460 (xN 1150 1825 450144 (xN 1075 2500 281570 xE xE) xE) (xN 1300 1750 446995 (xN 1150 2500 286598 xE xE) xE))) (xN 1300 2900 199998 (xN 1300 2425 308360 (xN 1300 2350 323763 (xN 1300 1900 415168 xE xE) xE) (xN 1300 2800 225386 (xN 1300 2500 292706 xE xE) xE)) (xN 1450 1750 426190 (xN 1300 3150 120248 (xN 1300 3000 171896 xE xE) xE) (xN 1450 2350 321462 (xN 1450 1900 399353 xE xE) xE)))) (xN 1750 2350 311773 (xN 1450 3300 111144 (xN 1450 2900 218063 (xN 1450 2800 238663 (xN 1450 2500 295024 xE xE) xE) (xN 1450 3150 158550 (xN 1450 3000 195976 xE xE) xE)) (xN 1600 2500 294664 (xN 1600 2425 306065 (xN 1600 2350 317322 xE xE) xE) (xN 1600 3300 147255 (xN 1600 3000 211374 xE xE) xE))) (xN 1750 3300 169406 (xN 1750 2900 236613 (xN 1750 2500 292310 (xN 1750 2425 302107 xE xE) xE) (xN 1750 3250 178911 (xN 1750 3150 196754 xE xE) xE)) (xN 1825 3300 177483 (xN 1825 2500 290531 (xN 1750 3700 55662 xE xE) xE) (xN 1900 2350 305093 (xN 1825 3700 85508 xE xE) xE))))) (xN 2500 3700 169448 (xN 2350 3250 209475 (xN 1900 3700 105135 (xN 1900 3150 206751 (xN 1900 2900 240556 (xN 1900 2500 288407 xE xE) (xN 1900 3000 227508 xE xE)) (xN 1900 3300 184119 (xN 1900 3250 191913 xE xE) xE)) (xN 2350 2800 248043 (xN 2200 3300 200629 (xN 2200 3000 232231 xE xE) xE) (xN 2350 3150 218729 (xN 2350 3000 231838 xE xE) xE))) (xN 2425 4000 126814 (xN 2425 3300 205935 (xN 2350 3700 161001 (xN 2350 3300 204677 xE xE) xE) (xN 2425 3800 153783 (xN 2425 3700 165605 xE xE) xE)) (xN 2500 3150 218825 (xN 2500 3000 230052 (xN 2500 2800 243812 xE xE) xE) (xN 2500 3300 206753 (xN 2500 3250 210876 xE xE) xE)))) (xN 3000 3150 210312 (xN 2800 2800 232497 (xN 2600 2800 240438 (xN 2500 4000 134148 (xN 2500 3800 158596 xE xE) xE) (xN 2600 4000 142154 (xN 2600 3300 207231 xE xE) xE)) (xN 2800 3300 206376 (xN 2800 3250 209379 (xN 2800 3150 215122 xE xE) xE) (xN 2900 3300 205164 (xN 2800 4000 153668 xE xE) xE))) (xN 3250 5013 74643 (xN 3000 3800 175004 (xN 3000 3300 203488 (xN 3000 3250 205849 xE xE) xE) (xN 3150 5013 58353 (xN 3000 4000 160860 xE xE) xE)) (xN 3700 5013 112080 (xN 3300 3800 176311 (xN 3300 3300 195995 xE xE) xE) (xN 4100 5013 125753 (xN 4000 5013 123352 xE xE) xE)))))
set_option maxRecDepth 60000 in
theorem pieceT048_valid : tableOK pieceT048 = true := by decide +kernel
def pieceTree048 : FiniteTree := yS 1 1900 (yS 0 1300 (yS 1 1750 (yY 0 1) (yS 7 4000 (yS 2 2350 (yY 0 1) (yS 3 2800 (yS 2 2425 (yY 0 1) (yY 2 4)) (yS 2 2425 (yY 0 1) (yY 2 4)))) (yS 2 2350 (yY 0 1) (yS 3 2800 (yS 1 1825 (yS 4 3150 (yV 1 3) (yS 0 1150 (yY 0 1) (yY 0 1))) (yY 1 3)) (yS 5 3250 (yY 1 3) (yS 4 3150 (yY 1 3) (yS 6 3700 (yS 0 1150 (yS 0 1075 (yY 0 1) (yY 0 1)) (yS 1 1825 (yY 0 1) (yY 1 4))) yC))))))) (yS 0 1450 (yS 7 4000 (yS 2 2350 (yY 0 1) (yS 3 2800 (yV 0 2) (yS 2 2425 (yY 0 1) (yY 2 4)))) (yS 3 2800 (yV 0 2) (yS 4 3150 (yS 1 1750 (yY 0 1) (yY 0 3)) (yS 1 1750 (yY 0 1) (yS 2 2350 (yY 0 1) (yS 5 3250 (yY 1 3) (yS 7 4100 (yS 6 3700 (yS 3 2900 (yY 0 2) (yS 2 2425 (yY 0 1) (yY 1 4))) yC) (yS 6 3700 (yS 3 2900 (yY 0 2) (yS 2 2425 (yY 0 1) (yY 1 4))) yC)))))))) (yY 0 4))) (yY 1 3)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree048_ok : check6 pieceT048 pieceB048 pieceTree048 = true := by decide +kernel
theorem pieceQ048 : NoBox pieceB048 := check6_sound pieceT048 pieceTree048 pieceT048_valid pieceB048 pieceTree048_ok
def pieceB049 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3600,3800] #[1600,2200,2800,3000,3300,3300,3800,4000]
def pieceT049: TickTable := xN 2800 4000 153668 (xN 2600 3300 207231 (xN 2500 4000 134148 (xN 2500 3800 158596 xE xE) xE) (xN 2800 3800 171071 (xN 2600 4000 142154 xE xE) xE)) (xN 3000 4000 160860 (xN 3000 3800 175004 (xN 3000 3300 203488 xE xE) xE) (xN 3300 3800 176311 (xN 3300 3300 195995 xE xE) xE))
set_option maxRecDepth 60000 in
theorem pieceT049_valid : tableOK pieceT049 = true := by decide +kernel
def pieceTree049 : FiniteTree := yY 2 4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree049_ok : check6 pieceT049 pieceB049 pieceTree049 = true := by decide +kernel
theorem pieceQ049 : NoBox pieceB049 := check6_sound pieceT049 pieceTree049 pieceT049_valid pieceB049 pieceTree049_ok
def pieceB050 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3600,4000] #[1600,1900,2800,3000,3300,3300,3800,4100]
def pieceT050: TickTable := xN 2600 3150 218117 (xN 1750 2575 282356 (xN 1450 2800 238663 (xN 1150 2700 233518 (xN 1150 1750 469333 (xN 1000 2575 250956 (xN 1000 1750 494056 xE xE) xE) (xN 1150 2575 267372 xE xE)) (xN 1300 2800 225386 (xN 1300 2700 248963 (xN 1300 2650 260253 xE xE) xE) (xN 1450 2650 267625 xE xE))) (xN 1600 3000 211374 (xN 1600 2650 271267 (xN 1600 2575 283079 (xN 1450 3300 111144 xE xE) xE) (xN 1600 2800 246750 xE xE)) (xN 1600 3250 159431 (xN 1600 3150 181661 xE xE) (xN 1600 3300 147255 xE xE)))) (xN 2500 3000 230052 (xN 1900 3000 227508 (xN 1900 2650 271129 (xN 1750 3250 178911 (xN 1750 2650 272216 xE xE) xE) (xN 1900 2800 253097 xE xE)) (xN 1900 3300 184119 (xN 1900 3250 191913 (xN 1900 3150 206751 xE xE) xE) (xN 2500 2800 243812 xE xE))) (xN 2500 4100 120016 (xN 2500 3700 169448 (xN 2500 3300 206753 (xN 2500 3250 210876 xE xE) xE) (xN 2500 3800 158596 xE xE)) (xN 2575 4100 127615 (xN 2575 3800 162636 xE xE) (xN 2600 2800 240438 xE xE))))) (xN 2900 3300 205164 (xN 2700 3250 210434 (xN 2650 3250 210764 (xN 2600 4100 129868 (xN 2600 3300 207231 (xN 2600 3250 210953 xE xE) xE) (xN 2650 2800 238597 xE xE)) (xN 2650 3800 166008 (xN 2650 3700 175240 (xN 2650 3300 207231 xE xE) xE) (xN 2650 4100 134009 xE xE))) (xN 2800 3250 209379 (xN 2800 3000 223090 (xN 2800 2800 232497 (xN 2700 4100 137714 xE xE) xE) (xN 2800 3150 215122 xE xE)) (xN 2800 3800 171071 (xN 2800 3300 206376 xE xE) (xN 2800 4100 144009 xE xE)))) (xN 3150 5013 58353 (xN 3000 4100 153069 (xN 3000 3700 181440 (xN 3000 3300 203488 (xN 2900 4100 149056 xE xE) xE) (xN 3000 3800 175004 xE xE)) (xN 3150 3300 200180 (xN 3150 3250 202095 xE xE) (xN 3150 3800 176259 xE xE))) (xN 3300 3700 180933 (xN 3250 5013 74643 (xN 3250 3800 176417 (xN 3250 3250 199112 xE xE) xE) (xN 3300 3300 195995 xE xE)) (xN 3700 5013 112080 (xN 3300 3800 176311 xE xE) (xN 4000 5013 123352 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT050_valid : tableOK pieceT050 = true := by decide +kernel
def pieceTree050 : FiniteTree := yS 0 1300 (yS 2 2650 (yS 3 2800 (yS 6 3700 (yY 2 4) (yS 4 3150 (yS 5 3250 (yY 1 3) yC) (yS 5 3250 (yS 1 1750 (yS 3 2700 (yS 0 1150 (yS 2 2575 (yY 0 1) (yY 2 4)) (yV 0 2)) (yY 2 4)) (yV 1 3)) yC))) (yS 3 2900 (yS 4 3150 (yY 2 4) (yY 2 4)) (yY 2 4))) (yY 2 4)) (yS 0 1450 (yS 3 2800 (yS 2 2650 (yY 0 2) (yY 2 4)) (yS 3 2900 (yS 4 3150 (yY 2 4) (yY 2 4)) (yY 2 4))) (yY 0 4))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree050_ok : check6 pieceT050 pieceB050 pieceTree050 = true := by decide +kernel
theorem pieceQ050 : NoBox pieceB050 := check6_sound pieceT050 pieceTree050 pieceT050_valid pieceB050 pieceTree050_ok
def pieceB051 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3600,4100] #[1300,1900,2800,2800,3300,3300,3700,4216]
def pieceT051: TickTable := xN 2575 4216 111011 (xN 1600 3300 147255 (xN 1150 3075 92159 (xN 1100 2650 241382 (xN 1000 2600 242725 (xN 1000 1750 494056 (xN 1000 1675 518101 xE xE) (xN 1000 2575 250956 xE xE)) (xN 1075 2650 237965 (xN 1075 1675 503125 xE xE) (xN 1100 1675 498372 xE xE))) (xN 1150 2600 260806 (xN 1150 1750 469333 (xN 1150 1675 489172 xE xE) (xN 1150 2575 267372 xE xE)) (xN 1150 2700 233518 (xN 1150 2650 247389 xE xE) (xN 1150 2800 203965 xE xE)))) (xN 1600 2600 279169 (xN 1300 2700 248963 (xN 1300 2575 276707 (xN 1300 1675 463538 xE xE) (xN 1300 2600 271279 xE xE)) (xN 1300 3075 148055 (xN 1300 2800 225386 xE xE) (xN 1600 2575 283079 xE xE))) (xN 1600 3150 181661 (xN 1600 2800 246750 (xN 1600 2650 271267 xE xE) (xN 1600 3075 196957 xE xE)) (xN 1600 3275 153449 (xN 1600 3250 159431 xE xE) xE)))) (xN 1750 3650 78853 (xN 1750 2575 282356 (xN 1675 3150 189979 (xN 1675 2600 279347 (xN 1675 2575 282969 xE xE) (xN 1675 2650 272031 xE xE)) (xN 1675 3300 159516 (xN 1675 3250 170182 xE xE) (xN 1675 3650 40608 xE xE))) (xN 1750 3150 196754 (xN 1750 2800 251242 (xN 1750 2650 272216 xE xE) (xN 1750 3075 209318 xE xE)) (xN 1750 3275 174214 (xN 1750 3250 178911 xE xE) (xN 1750 3300 169406 xE xE)))) (xN 2500 3300 206753 (xN 2500 2700 250196 (xN 1900 3300 184119 (xN 1750 3700 55662 xE xE) (xN 1900 3700 105135 xE xE)) (xN 2500 3250 210876 (xN 2500 2800 243812 xE xE) (xN 2500 3275 208827 xE xE))) (xN 2575 3650 177394 (xN 2500 4150 112275 (xN 2500 3700 169448 xE xE) (xN 2575 3225 212866 xE xE)) (xN 2575 4150 120746 (xN 2575 3700 172632 xE xE) xE))))) (xN 2750 3250 209970 (xN 2650 4150 127832 (xN 2650 2700 243842 (xN 2600 3300 207231 (xN 2600 3150 218117 (xN 2600 2700 246055 xE xE) (xN 2600 3225 212779 xE xE)) (xN 2600 4150 123245 (xN 2600 3700 173562 xE xE) (xN 2600 4216 113896 xE xE))) (xN 2650 3275 209009 (xN 2650 3225 212496 (xN 2650 2800 238597 xE xE) (xN 2650 3250 210764 xE xE)) (xN 2650 3650 179646 (xN 2650 3300 207231 xE xE) (xN 2650 3700 175240 xE xE)))) (xN 2700 3300 207083 (xN 2700 3075 221460 (xN 2700 2700 241537 (xN 2650 4216 119164 xE xE) (xN 2700 2750 239142 xE xE)) (xN 2700 3225 212075 (xN 2700 3150 216866 xE xE) (xN 2700 3250 210434 xE xE))) (xN 2725 3700 177337 (xN 2700 4216 123852 (xN 2700 4150 131930 xE xE) (xN 2725 3300 206957 xE xE)) (xN 2750 2750 236928 (xN 2725 4216 126004 xE xE) xE)))) (xN 3150 3300 200180 (xN 2800 4216 131792 (xN 2800 3250 209379 (xN 2800 3075 219203 (xN 2750 4216 128040 xE xE) (xN 2800 3150 215122 xE xE)) (xN 2800 3700 178977 (xN 2800 3300 206376 xE xE) (xN 2800 4150 138890 xE xE))) (xN 3075 3650 184576 (xN 3000 3700 181440 (xN 3000 3300 203488 xE xE) (xN 3075 3300 201948 xE xE)) (xN 3150 3250 202095 (xN 3075 5013 40085 xE xE) xE))) (xN 3225 5013 71089 (xN 3225 3250 199892 (xN 3150 3700 181744 (xN 3150 3650 184352 xE xE) (xN 3150 5013 58353 xE xE)) (xN 3225 3650 183859 (xN 3225 3300 198193 xE xE) (xN 3225 3700 181468 xE xE))) (xN 3650 5013 109452 (xN 3275 5013 77937 (xN 3250 5013 74643 xE xE) (xN 3600 5013 106552 xE xE)) (xN 4150 5013 126746 (xN 4100 5013 125753 xE xE) xE)))))
set_option maxRecDepth 60000 in
theorem pieceT051_valid : tableOK pieceT051 = true := by decide +kernel
def pieceTree051 : FiniteTree := yS 1 1750 (yS 4 3150 (yS 2 2650 (yS 0 1150 (yS 5 3250 (yY 1 3) (yS 3 2700 (yS 5 3275 (yY 1 3) yC) (yS 7 4150 (yY 2 4) (yS 4 3075 (yY 1 3) (yS 1 1675 (yS 2 2575 (yY 0 1) (yS 6 3650 (yY 2 4) yC)) (yY 1 3)))))) (yS 5 3250 (yY 1 3) (yS 3 2700 (yV 0 2) (yS 7 4150 (yY 2 4) (yS 4 3075 (yY 0 3) (yS 1 1675 (yS 2 2575 (yY 0 1) (yS 6 3650 (yY 2 4) yC)) (yY 1 3))))))) (yY 2 4)) (yS 4 3225 (yS 2 2650 (yS 5 3250 (yS 0 1150 (yS 2 2575 (yY 0 1) (yS 3 2700 (yS 1 1675 (yS 0 1075 yR (yS 0 1100 (yY 0 1) (yY 0 1))) (yV 1 3)) (yS 3 2750 (yS 1 1675 (yS 2 2600 (yY 0 1) (yY 2 4)) (yV 1 3)) (yY 2 4)))) (yS 2 2575 (yY 0 2) (yS 3 2700 (yV 0 2) (yS 3 2750 (yS 1 1675 (yS 2 2600 (yY 0 1) (yY 2 4)) (yV 1 3)) (yY 2 4))))) (yS 0 1150 (yS 2 2575 (yY 0 1) (yS 3 2700 (yS 7 4150 (yY 2 4) (yS 1 1675 (yS 0 1075 yR (yS 6 3650 (yS 0 1100 (yY 0 1) (yY 0 1)) yC)) (yS 6 3650 (yY 1 4) yC))) (yS 6 3650 (yY 2 4) yC))) (yS 3 2700 (yV 0 2) (yS 2 2575 (yY 0 2) (yS 6 3650 (yY 2 4) yC))))) (yS 3 2725 (yY 2 4) (yY 2 4))) yC)) (yY 1 4)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree051_ok : check6 pieceT051 pieceB051 pieceTree051 = true := by decide +kernel
theorem pieceQ051 : NoBox pieceB051 := check6_sound pieceT051 pieceTree051 pieceT051_valid pieceB051 pieceTree051_ok
def pieceB052 : Box := packedBox #[1000,1600,2500,2800,3000,3200,3600,4100] #[1300,1900,2800,3000,3300,3300,3700,4216]
def pieceT052: TickTable := xN 2650 4216 119164 (xN 1750 3700 55662 (xN 1300 1750 446995 (xN 1150 2575 267372 (xN 1000 2575 250956 (xN 1000 1750 494056 xE xE) (xN 1150 1750 469333 xE xE)) (xN 1225 2575 272731 (xN 1225 1750 457928 xE xE) xE)) (xN 1750 2575 282356 (xN 1600 2575 283079 (xN 1300 2575 276707 xE xE) xE) (xN 1750 3300 169406 (xN 1750 3150 196754 xE xE) xE))) (xN 2500 3700 169448 (xN 2500 3000 230052 (xN 1900 3300 184119 (xN 1900 3150 206751 xE xE) (xN 1900 3700 105135 xE xE)) (xN 2500 3300 206753 (xN 2500 3225 212900 xE xE) xE)) (xN 2575 4216 111011 (xN 2575 3700 172632 (xN 2500 4150 112275 xE xE) xE) (xN 2650 3700 175240 (xN 2650 3225 212496 xE xE) xE)))) (xN 3000 3700 181440 (xN 2800 4216 131792 (xN 2800 3300 206376 (xN 2800 3150 215122 (xN 2800 3000 223090 xE xE) (xN 2800 3225 210848 xE xE)) (xN 2800 4150 138890 (xN 2800 3700 178977 xE xE) xE)) (xN 3000 3150 210312 (xN 2900 4216 138181 (xN 2900 3300 205164 xE xE) xE) (xN 3000 3300 203488 (xN 3000 3225 206998 xE xE) xE))) (xN 3225 3700 181468 (xN 3150 3300 200180 (xN 3000 4216 143326 (xN 3000 4150 148969 xE xE) xE) (xN 3225 3300 198193 (xN 3150 3700 181744 xE xE) xE)) (xN 3300 3700 180933 (xN 3300 3300 195995 (xN 3225 5013 71089 xE xE) xE) (xN 4150 5013 126746 (xN 3600 5013 106552 xE xE) xE))))
set_option maxRecDepth 60000 in
theorem pieceT052_valid : tableOK pieceT052 = true := by decide +kernel
def pieceTree052 : FiniteTree := yS 7 4150 (yY 2 4) (yS 4 3150 (yS 1 1750 (yS 2 2650 (yS 2 2575 (yS 0 1150 (yY 0 1) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4)) (yY 2 4)) (yY 1 3)) (yS 4 3225 (yS 2 2650 (yS 1 1750 (yS 0 1150 (yS 2 2575 (yY 0 1) (yS 3 2900 (yY 2 4) (yY 2 4))) (yS 2 2575 (yS 3 2900 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 0 1225 (yY 0 1) (yY 0 1))) (yS 3 2900 (yY 2 4) (yY 2 4)))) (yY 1 4)) (yY 2 4)) yC))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree052_ok : check6 pieceT052 pieceB052 pieceTree052 = true := by decide +kernel
theorem pieceQ052 : NoBox pieceB052 := check6_sound pieceT052 pieceTree052 pieceT052_valid pieceB052 pieceTree052_ok
def pieceB053 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3700,4100] #[1300,1900,2800,2800,3300,3300,3800,4216]
def pieceT053: TickTable := xN 2600 3125 219851 (xN 1300 2700 248963 (xN 1175 1675 484710 (xN 1150 1750 469333 (xN 1075 2650 237965 (xN 1000 2575 250956 (xN 1000 1750 494056 xE xE) (xN 1075 1675 503125 xE xE)) (xN 1100 2650 241382 (xN 1100 1675 498372 xE xE) (xN 1150 1675 489172 xE xE))) (xN 1150 2700 233518 (xN 1150 2600 260806 (xN 1150 2575 267372 xE xE) (xN 1150 2650 247389 xE xE)) (xN 1175 1625 497953 (xN 1150 2800 203965 xE xE) xE))) (xN 1225 2650 254662 (xN 1200 2650 252444 (xN 1200 1625 493163 (xN 1175 2650 250026 xE xE) (xN 1200 1675 480331 xE xE)) (xN 1225 1675 476030 (xN 1225 1625 488467 xE xE) xE)) (xN 1300 2575 276707 (xN 1300 1625 474875 (xN 1225 2750 229337 xE xE) (xN 1300 1675 463538 xE xE)) (xN 1300 2650 260253 (xN 1300 2600 271279 xE xE) xE)))) (xN 1675 3225 175306 (xN 1600 3250 159431 (xN 1600 2600 279169 (xN 1300 2800 225386 (xN 1300 2750 237361 xE xE) (xN 1600 2575 283079 xE xE)) (xN 1600 2800 246750 (xN 1600 2650 271267 xE xE) (xN 1600 3125 186871 xE xE))) (xN 1675 2600 279347 (xN 1625 3175 179489 (xN 1625 2650 271591 xE xE) (xN 1625 3250 163275 xE xE)) (xN 1675 3175 185195 (xN 1675 2650 272031 xE xE) xE))) (xN 1750 3250 178911 (xN 1750 2800 251242 (xN 1750 2575 282356 (xN 1675 3250 170182 xE xE) (xN 1750 2650 272216 xE xE)) (xN 1750 3225 183506 (xN 1750 3125 201011 xE xE) xE)) (xN 2575 3225 212866 (xN 2500 2800 243812 (xN 1900 3250 191913 xE xE) (xN 2500 3250 210876 xE xE)) (xN 2600 2800 240438 (xN 2600 2700 246055 xE xE) xE))))) (xN 2800 3250 209379 (xN 2700 2800 236658 (xN 2650 3225 212496 (xN 2600 4150 123245 (xN 2600 3750 168775 (xN 2600 3250 210953 xE xE) (xN 2600 3800 163829 xE xE)) (xN 2650 2800 238597 (xN 2600 4216 113896 xE xE) (xN 2650 3125 219198 xE xE))) (xN 2650 4150 127832 (xN 2650 3750 170697 (xN 2650 3250 210764 xE xE) (xN 2650 3800 166008 xE xE)) (xN 2700 2700 241537 (xN 2650 4216 119164 xE xE) xE))) (xN 2725 4216 126004 (xN 2725 3225 211815 (xN 2700 3250 210434 (xN 2700 3175 215291 xE xE) (xN 2700 4150 131930 xE xE)) (xN 2725 3750 173133 (xN 2725 3250 210218 xE xE) xE)) (xN 2800 3125 216504 (xN 2750 4216 128040 (xN 2750 3225 211524 xE xE) (xN 2800 2800 232497 xE xE)) (xN 2800 3225 210848 (xN 2800 3175 213719 xE xE) xE)))) (xN 3175 3800 176347 (xN 3125 3250 202782 (xN 2800 4216 131792 (xN 2800 3800 171071 (xN 2800 3750 175084 xE xE) (xN 2800 4150 138890 xE xE)) (xN 3000 3800 175004 (xN 3000 3250 205849 xE xE) (xN 3125 3225 203743 xE xE))) (xN 3175 3225 202272 (xN 3125 3800 176139 (xN 3125 3750 179003 xE xE) (xN 3125 5013 53130 xE xE)) (xN 3175 3750 179059 (xN 3175 3250 201384 xE xE) xE))) (xN 3250 3750 178911 (xN 3225 3750 178990 (xN 3200 5013 67232 (xN 3175 5013 63014 xE xE) (xN 3225 3225 200709 xE xE)) (xN 3250 3250 199112 (xN 3225 5013 71089 xE xE) xE)) (xN 3750 5013 114463 (xN 3250 5013 74643 (xN 3250 3800 176417 xE xE) (xN 3700 5013 112080 xE xE)) (xN 4150 5013 126746 (xN 4100 5013 125753 xE xE) xE)))))
set_option maxRecDepth 60000 in
theorem pieceT053_valid : tableOK pieceT053 = true := by decide +kernel
def pieceTree053 : FiniteTree := yS 5 3250 (yS 2 2650 (yS 1 1750 (yS 0 1150 (yS 4 3125 (yY 1 3) (yS 3 2700 (yS 5 3225 (yS 2 2575 (yY 0 1) (yS 1 1675 (yS 0 1075 yR (yS 0 1100 (yY 0 1) (yY 0 1))) (yV 1 3))) yC) (yS 2 2575 (yY 0 1) (yS 1 1675 (yS 0 1075 yR (yS 4 3175 (yS 0 1100 (yY 0 1) (yY 0 1)) (yS 0 1100 (yY 0 1) (yY 0 1)))) (yS 5 3225 (yV 1 3) yC))))) (yS 4 3125 (yY 1 3) (yS 3 2700 (yV 0 2) (yS 2 2575 (yY 0 2) (yS 1 1675 (yS 2 2600 (yY 0 1) (yS 0 1225 (yS 0 1175 (yY 0 1) (yS 4 3175 (yS 1 1625 (yY 0 1) (yY 1 3)) (yS 0 1200 (yY 0 1) (yS 7 4150 (yY 2 4) (yS 1 1625 (yY 0 1) (yY 0 1)))))) (yS 7 4150 (yY 2 4) (yS 4 3175 (yS 1 1625 (yY 0 1) (yY 1 3)) (yS 3 2750 (yV 0 2) (yS 6 3750 (yS 5 3225 (yY 2 4) yC) yC)))))) (yS 5 3225 (yV 1 3) yC)))))) (yV 1 3)) (yS 7 4150 (yY 2 4) (yS 1 1750 (yS 4 3125 (yY 1 3) (yS 0 1150 (yS 6 3750 (yS 3 2725 (yS 5 3225 (yY 2 4) yC) (yY 2 4)) yC) (yS 6 3750 (yS 3 2725 (yS 5 3225 (yY 2 4) yC) (yY 2 4)) yC))) (yV 1 3)))) yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree053_ok : check6 pieceT053 pieceB053 pieceTree053 = true := by decide +kernel
theorem pieceQ053 : NoBox pieceB053 := check6_sound pieceT053 pieceTree053 pieceT053_valid pieceB053 pieceTree053_ok
def pieceB054 : Box := packedBox #[1000,1600,2500,2800,3000,3200,3700,4100] #[1300,1900,2800,3000,3300,3300,3800,4216]
def pieceT054: TickTable := xN 2650 3750 170697 (xN 1750 3225 183506 (xN 1300 1750 446995 (xN 1150 1750 469333 (xN 1000 2575 250956 (xN 1000 1750 494056 (xN 1000 1675 518101 xE xE) xE) (xN 1150 1675 489172 (xN 1000 2600 242725 xE xE) xE)) (xN 1225 1750 457928 (xN 1150 2600 260806 (xN 1150 2575 267372 xE xE) xE) (xN 1300 1675 463538 (xN 1225 2575 272731 xE xE) xE))) (xN 1600 3250 159431 (xN 1600 2600 279169 (xN 1600 2575 283079 (xN 1300 2575 276707 xE xE) xE) (xN 1600 3225 165226 (xN 1600 3125 186871 xE xE) xE)) (xN 1675 3225 175306 (xN 1675 2600 279347 (xN 1675 2575 282969 xE xE) xE) (xN 1750 3125 201011 (xN 1750 2575 282356 xE xE) xE)))) (xN 2575 3250 210992 (xN 2500 3250 210876 (xN 2500 2900 237100 (xN 1900 3250 191913 (xN 1750 3250 178911 xE xE) xE) (xN 2500 3225 212900 (xN 2500 3000 230052 xE xE) xE)) (xN 2500 4150 112275 (xN 2500 3775 161381 (xN 2500 3750 164117 xE xE) xE) (xN 2575 3225 212866 (xN 2575 2900 235181 xE xE) xE))) (xN 2600 4216 113896 (xN 2575 4150 120746 (xN 2575 3800 162636 (xN 2575 3750 167717 xE xE) xE) (xN 2600 3750 168775 (xN 2575 4216 111011 xE xE) xE)) (xN 2650 3225 212496 (xN 2650 3000 227085 (xN 2650 2900 233011 xE xE) xE) (xN 2650 3250 210764 xE xE))))) (xN 3000 3800 175004 (xN 2850 3225 210052 (xN 2800 3125 216504 (xN 2650 4150 127832 (xN 2650 3800 166008 (xN 2650 3775 168372 xE xE) xE) (xN 2800 2900 227970 (xN 2650 4216 119164 xE xE) xE)) (xN 2800 3800 171071 (xN 2800 3250 209379 (xN 2800 3225 210848 xE xE) xE) (xN 2800 4216 131792 (xN 2800 4150 138890 xE xE) xE))) (xN 2900 4150 144487 (xN 2900 3125 214145 (xN 2900 2900 224124 (xN 2850 4216 135158 xE xE) xE) (xN 2900 3250 207838 (xN 2900 3225 209143 xE xE) xE)) (xN 3000 3250 205849 (xN 3000 3125 211374 (xN 2900 4216 138181 xE xE) xE) (xN 3000 3750 178272 xE xE)))) (xN 3225 5013 71089 (xN 3125 3775 177582 (xN 3125 3225 203743 (xN 3000 4216 143326 (xN 3000 4150 148969 xE xE) xE) (xN 3125 3750 179003 (xN 3125 3250 202782 xE xE) xE)) (xN 3200 5013 67232 (xN 3125 5013 53130 (xN 3125 3800 176139 xE xE) xE) (xN 3225 3750 178990 (xN 3225 3225 200709 xE xE) xE))) (xN 3700 5013 112080 (xN 3250 3775 177675 (xN 3250 3750 178911 (xN 3250 3250 199112 xE xE) xE) (xN 3250 5013 74643 (xN 3250 3800 176417 xE xE) xE)) (xN 4100 5013 125753 (xN 3775 5013 115569 (xN 3750 5013 114463 xE xE) xE) (xN 4150 5013 126746 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT054_valid : tableOK pieceT054 = true := by decide +kernel
def pieceTree054 : FiniteTree := yS 5 3250 (yS 2 2650 (yS 1 1750 (yS 0 1150 (yS 2 2575 (yY 0 1) (yS 4 3125 (yS 7 4150 (yY 2 4) (yS 3 2900 (yY 1 3) (yS 6 3750 (yY 2 4) yC))) (yS 7 4150 (yY 2 4) (yS 3 2900 (yS 6 3750 (yS 1 1675 (yS 2 2600 (yY 0 1) (yY 2 4)) (yS 5 3225 (yY 1 3) yC)) yC) (yS 6 3750 (yY 2 4) yC))))) (yS 6 3750 (yS 4 3125 (yS 7 4150 (yY 2 4) (yS 3 2900 (yY 1 3) (yS 5 3225 (yY 1 3) yC))) (yS 7 4150 (yS 3 2900 (yY 2 4) (yY 2 4)) (yS 3 2900 (yS 5 3225 (yS 2 2575 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 3 2850 (yY 2 4) (yY 2 4))) yC) (yS 2 2575 (yS 1 1675 (yY 0 1) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4))))) (yS 4 3125 (yS 3 2900 (yY 1 3) (yS 2 2575 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 7 4150 (yY 2 4) yC))) (yS 7 4150 (yS 3 2900 (yS 2 2575 (yS 1 1675 (yY 0 1) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4)) (yS 6 3775 (yY 2 4) yC)) yC)))) (yY 1 3)) (yS 3 2900 (yS 1 1750 (yS 4 3125 (yY 2 4) (yY 2 4)) (yV 1 3)) (yY 2 4))) yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree054_ok : check6 pieceT054 pieceB054 pieceTree054 = true := by decide +kernel
theorem pieceQ054 : NoBox pieceB054 := check6_sound pieceT054 pieceTree054 pieceT054_valid pieceB054 pieceTree054_ok
def pieceB055 : Box := packedBox #[1300,1600,2500,2600,3000,3200,3600,4100] #[1600,1900,2800,3000,3300,3300,3800,4216]
def pieceT055: TickTable := xN 2525 4150 115275 (xN 1600 3225 165226 (xN 1375 2525 289392 (xN 1300 3225 84593 (xN 1300 2725 243205 (xN 1300 2525 287416 (xN 1300 1750 446995 (xN 1300 1675 463538 xE xE) xE) (xN 1300 2650 260253 (xN 1300 2575 276707 xE xE) xE)) (xN 1300 3125 130110 (xN 1300 2900 199998 (xN 1300 2800 225386 xE xE) xE) (xN 1300 3150 120248 xE xE))) (xN 1350 1750 439921 (xN 1325 1750 443438 (xN 1325 1675 459497 (xN 1300 3250 68954 xE xE) xE) (xN 1325 3250 83462 (xN 1325 2575 277772 xE xE) xE)) (xN 1375 1675 451573 (xN 1350 3250 95255 (xN 1350 2575 278720 xE xE) xE) (xN 1375 1750 436439 xE xE)))) (xN 1450 3225 136707 (xN 1450 2725 253385 (xN 1375 3250 105274 (xN 1375 3225 115502 (xN 1375 2575 279559 xE xE) xE) (xN 1450 2650 267625 (xN 1375 3300 81295 xE xE) xE)) (xN 1450 3125 165271 (xN 1450 2900 218063 (xN 1450 2800 238663 xE xE) xE) (xN 1450 3150 158550 xE xE))) (xN 1600 2725 259176 (xN 1600 2525 290825 (xN 1450 3300 111144 (xN 1450 3250 128703 xE xE) xE) (xN 1600 2650 271267 (xN 1600 2575 283079 xE xE) xE)) (xN 1600 3000 211374 (xN 1600 2900 229533 (xN 1600 2800 246750 xE xE) xE) (xN 1600 3150 181661 xE xE))))) (xN 1900 2800 253097 (xN 1750 2800 251242 (xN 1675 3300 159516 (xN 1675 2575 282969 (xN 1600 3300 147255 (xN 1600 3250 159431 xE xE) xE) (xN 1675 3250 170182 (xN 1675 3000 216901 xE xE) xE)) (xN 1750 2575 282356 (xN 1750 2525 289011 (xN 1675 3650 40608 xE xE) xE) (xN 1750 2650 272216 xE xE))) (xN 1750 3300 169406 (xN 1750 3150 196754 (xN 1750 3000 221322 (xN 1750 2900 236613 xE xE) xE) (xN 1750 3250 178911 (xN 1750 3225 183506 xE xE) xE)) (xN 1900 2650 271129 (xN 1750 3700 55662 (xN 1750 3650 78853 xE xE) xE) (xN 1900 2725 262219 xE xE)))) (xN 2500 3250 210876 (xN 1900 3700 105135 (xN 1900 3225 195711 (xN 1900 3150 206751 (xN 1900 3000 227508 xE xE) xE) (xN 1900 3300 184119 (xN 1900 3250 191913 xE xE) xE)) (xN 2500 3125 220753 (xN 2500 3000 230052 (xN 2500 2900 237100 xE xE) xE) (xN 2500 3225 212900 xE xE))) (xN 2500 4150 112275 (xN 2500 3700 169448 (xN 2500 3650 174604 (xN 2500 3300 206753 xE xE) xE) (xN 2500 3750 164117 xE xE)) (xN 2525 3700 170578 (xN 2500 4216 101146 (xN 2500 4175 108195 xE xE) xE) (xN 2525 3800 160023 xE xE)))))) (xN 2900 3250 207838 (xN 2650 3800 166008 (xN 2575 4216 111011 (xN 2575 3650 177394 (xN 2575 3000 228705 (xN 2575 2900 235181 (xN 2525 4216 104658 xE xE) xE) (xN 2575 3250 210992 (xN 2575 3225 212866 xE xE) xE)) (xN 2575 3800 162636 (xN 2575 3750 167717 (xN 2575 3700 172632 xE xE) xE) (xN 2575 4150 120746 xE xE))) (xN 2650 3250 210764 (xN 2650 3000 227085 (xN 2650 2900 233011 (xN 2650 2800 238597 xE xE) xE) (xN 2650 3225 212496 (xN 2650 3125 219198 xE xE) xE)) (xN 2650 3700 175240 (xN 2650 3650 179646 (xN 2650 3300 207231 xE xE) xE) (xN 2650 3750 170697 xE xE)))) (xN 2800 3150 215122 (xN 2725 4216 126004 (xN 2650 4216 119164 (xN 2650 4175 124623 (xN 2650 4150 127832 xE xE) xE) (xN 2725 3300 206957 (xN 2725 3225 211815 xE xE) xE)) (xN 2800 3000 223090 (xN 2800 2900 227970 (xN 2800 2800 232497 xE xE) xE) (xN 2800 3125 216504 xE xE))) (xN 2800 3800 171071 (xN 2800 3300 206376 (xN 2800 3250 209379 (xN 2800 3225 210848 xE xE) xE) (xN 2800 3700 178977 xE xE)) (xN 2900 2900 224124 (xN 2800 4216 131792 (xN 2800 4150 138890 xE xE) xE) (xN 2900 3225 209143 xE xE))))) (xN 3150 3650 184352 (xN 3000 3700 181440 (xN 2950 4216 140894 (xN 2900 4175 142137 (xN 2900 4150 144487 (xN 2900 3300 205164 xE xE) xE) (xN 2950 3250 206897 (xN 2900 4216 138181 xE xE) xE)) (xN 3000 3300 203488 (xN 3000 3250 205849 (xN 3000 3150 210312 xE xE) xE) (xN 3000 3650 184513 xE xE))) (xN 3125 3700 181775 (xN 3000 4175 146864 (xN 3000 4150 148969 (xN 3000 3800 175004 xE xE) xE) (xN 3125 3250 202782 (xN 3000 4216 143326 xE xE) xE)) (xN 3125 5013 53130 (xN 3125 3800 176139 (xN 3125 3750 179003 xE xE) xE) (xN 3150 3300 200180 xE xE)))) (xN 3250 5013 74643 (xN 3225 5013 71089 (xN 3200 5013 67232 (xN 3150 5013 58353 (xN 3150 3700 181744 xE xE) xE) (xN 3225 3700 181468 (xN 3225 3300 198193 xE xE) xE)) (xN 3250 3750 178911 (xN 3250 3700 181318 (xN 3250 3250 199112 xE xE) xE) (xN 3250 3800 176417 xE xE))) (xN 3700 5013 112080 (xN 3600 5013 106552 (xN 3300 3700 180933 (xN 3300 3300 195995 xE xE) xE) (xN 3650 5013 109452 xE xE)) (xN 4150 5013 126746 (xN 4100 5013 125753 (xN 3750 5013 114463 xE xE) xE) (xN 4175 5013 127195 xE xE))))))
set_option maxRecDepth 60000 in
theorem pieceT055_valid : tableOK pieceT055 = true := by decide +kernel
def pieceTree055 : FiniteTree := yS 0 1450 (yS 3 2800 (yS 2 2650 (yY 0 2) (yS 4 3150 (yY 0 3) (yS 3 2725 (yV 0 2) (yS 1 1750 (yS 6 3700 (yY 2 4) (yS 4 3225 (yS 5 3250 (yY 0 4) yC) yC)) (yS 4 3225 (yY 1 3) yC))))) (yS 5 3250 (yS 2 2650 (yS 1 1750 (yS 4 3125 (yY 0 4) (yS 0 1375 (yS 6 3700 (yS 2 2575 (yS 3 2900 (yS 0 1325 (yY 0 1) (yY 0 4)) (yS 2 2525 (yY 0 1) (yS 1 1675 (yY 0 1) (yS 3 2950 (yY 2 4) (yY 2 4))))) (yY 2 4)) (yS 6 3750 (yS 3 2900 (yS 5 3225 (yY 0 4) yC) (yS 7 4150 (yY 2 4) (yS 2 2575 (yS 0 1325 (yY 0 1) (yS 1 1675 (yY 0 1) (yS 0 1350 (yY 0 1) (yY 0 4)))) (yY 2 4)))) (yS 3 2900 (yS 5 3225 (yY 0 4) yC) (yS 7 4150 (yS 2 2575 (yS 2 2525 (yY 0 1) (yY 2 4)) (yY 2 4)) yC)))) (yY 0 4))) (yY 1 3)) (yS 3 2900 (yS 1 1750 (yS 4 3125 (yY 0 4) (yY 2 4)) (yV 1 3)) (yY 2 4))) (yS 4 3150 (yS 1 1750 (yS 2 2650 (yS 3 2900 (yY 0 3) (yS 6 3700 (yS 6 3650 (yY 2 4) yC) yC)) (yS 6 3700 (yY 2 4) yC)) (yY 1 3)) (yS 6 3700 (yS 2 2650 (yS 7 4150 (yY 2 4) (yS 1 1750 (yS 4 3225 (yS 3 2900 (yS 0 1375 (yS 2 2575 (yS 1 1675 (yY 0 1) (yS 6 3650 (yY 1 4) yC)) (yY 2 4)) (yY 0 4)) (yS 7 4175 (yY 2 4) yC)) yC) (yY 1 4))) (yY 2 4)) yC)))) (yY 0 4)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree055_ok : check6 pieceT055 pieceB055 pieceTree055 = true := by decide +kernel
theorem pieceQ055 : NoBox pieceB055 := check6_sound pieceT055 pieceTree055 pieceT055_valid pieceB055 pieceTree055_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB056 : Box := packedBox #[1000,1900,2500,2600,3000,3200,3600,4000] #[1600,2200,2800,3000,3300,3300,3800,4216]
def pieceT056: TickTable := xN 2600 3300 207231 (xN 2500 3000 230052 (xN 2200 3300 200629 (xN 1900 3300 184119 xE xE) xE) (xN 2500 3300 206753 xE xE)) (xN 2800 3300 206376 (xN 2800 3000 223090 xE xE) (xN 3000 3300 203488 xE xE))
set_option maxRecDepth 60000 in
theorem pieceT056_valid : tableOK pieceT056 = true := by decide +kernel
def pieceTree056 : FiniteTree := yY 1 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree056_ok : check6 pieceT056 pieceB056 pieceTree056 = true := by decide +kernel
theorem pieceQ056 : NoBox pieceB056 := check6_sound pieceT056 pieceTree056 pieceT056_valid pieceB056 pieceTree056_ok
def pieceB057 : Box := packedBox #[1000,1600,2200,2600,3000,3300,3600,3800] #[1600,2200,2800,3000,3400,3400,3800,4216]
def pieceT057: TickTable := xN 2500 3700 169448 (xN 1900 2500 288407 (xN 1600 1900 383793 (xN 1000 2500 274765 (xN 1000 1900 448559 (xN 1000 1750 494056 xE xE) (xN 1000 2350 319660 xE xE)) (xN 1300 2500 292706 (xN 1300 1750 446995 xE xE) (xN 1300 2800 225386 xE xE))) (xN 1750 2500 292310 (xN 1600 2500 294664 (xN 1600 2350 317322 xE xE) (xN 1600 2800 246750 xE xE)) (xN 1750 3350 159417 (xN 1750 3200 188007 xE xE) (xN 1900 2350 305093 xE xE)))) (xN 2350 3350 199757 (xN 1900 3700 105135 (xN 1900 3350 176030 (xN 1900 3200 199448 xE xE) (xN 1900 3400 167601 xE xE)) (xN 2200 3700 148944 (xN 2200 3400 188979 xE xE) (xN 2350 2800 248043 xE xE))) (xN 2350 4000 118019 (xN 2350 3800 148058 (xN 2350 3700 161001 xE xE) (xN 2350 3900 133877 xE xE)) (xN 2500 3350 202524 (xN 2500 2800 243812 xE xE) (xN 2500 3400 198185 xE xE))))) (xN 3000 3900 168155 (xN 2800 3200 212294 (xN 2600 3200 214581 (xN 2500 3900 146899 (xN 2500 3800 158596 xE xE) (xN 2500 4000 134148 xE xE)) (xN 2600 3900 153407 (xN 2600 3400 199490 xE xE) (xN 2600 4000 142154 xE xE))) (xN 2800 4000 153668 (xN 2800 3700 178977 (xN 2800 3400 200103 xE xE) (xN 2800 3900 162657 xE xE)) (xN 3000 3700 181440 (xN 3000 3400 198506 xE xE) (xN 3000 3800 175004 xE xE)))) (xN 3400 3400 190050 (xN 3200 3800 176401 (xN 3200 3400 195073 (xN 3000 4000 160860 xE xE) (xN 3200 3700 181590 xE xE)) (xN 3300 5013 81005 (xN 3200 5013 67232 xE xE) (xN 3350 5013 86565 xE xE))) (xN 3700 5013 112080 (xN 3400 3800 175757 (xN 3400 3700 179840 xE xE) (xN 3600 5013 106552 xE xE)) (xN 3900 5013 120338 (xN 3800 5013 116621 xE xE) (xN 4000 5013 123352 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT057_valid : tableOK pieceT057 = true := by decide +kernel
def pieceTree057 : FiniteTree := yS 2 2500 (yS 7 4000 (yS 1 1900 (yS 2 2350 (yY 0 1) (yS 0 1300 (yS 1 1750 (yY 0 1) (yS 4 3200 (yS 7 3900 (yY 2 4) (yS 3 2800 (yS 5 3350 (yY 1 3) yC) (yS 6 3700 (yY 2 4) yC))) (yS 7 3900 (yS 3 2800 (yY 2 4) (yY 2 4)) yC))) (yS 3 2800 (yV 0 2) (yS 4 3200 (yS 6 3700 (yY 2 4) yC) (yS 6 3700 (yY 2 4) yC))))) (yS 6 3700 (yY 1 4) yC)) yC) (yS 7 4000 (yS 1 1900 (yS 6 3700 (yY 2 4) yC) (yS 6 3700 (yV 1 4) yC)) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree057_ok : check6 pieceT057 pieceB057 pieceTree057 = true := by decide +kernel
theorem pieceQ057 : NoBox pieceB057 := check6_sound pieceT057 pieceTree057 pieceT057_valid pieceB057 pieceTree057_ok
def pieceB058 : Box := packedBox #[1000,1600,2200,3000,3000,3200,3600,3800] #[1300,1900,2500,3300,3300,3300,3800,4216]
def pieceT058: TickTable := xN 2425 3250 210383 (xN 1750 2350 311773 (xN 1150 2500 286598 (xN 1075 1900 439881 (xN 1000 2350 319660 (xN 1000 1900 448559 (xN 1000 1750 494056 xE xE) xE) (xN 1000 2500 274765 (xN 1000 2425 297564 xE xE) xE)) (xN 1150 1850 443866 (xN 1150 1825 450144 (xN 1075 2500 281570 xE xE) xE) (xN 1150 2450 299097 (xN 1150 1900 431460 xE xE) xE))) (xN 1300 1900 415168 (xN 1300 1750 446995 (xN 1225 2500 290220 (xN 1225 1850 434618 xE xE) xE) (xN 1300 1850 425624 (xN 1300 1825 430904 xE xE) xE)) (xN 1300 2450 303174 (xN 1300 2425 308360 (xN 1300 2350 323763 xE xE) xE) (xN 1600 2500 294664 (xN 1300 2500 292706 xE xE) xE)))) (xN 1900 2350 305093 (xN 1825 3150 202274 (xN 1750 2500 292310 (xN 1750 2450 298857 (xN 1750 2425 302107 xE xE) xE) (xN 1825 2500 290531 (xN 1825 2450 296599 xE xE) xE)) (xN 1825 3700 85508 (xN 1825 3300 177483 (xN 1825 3250 186053 xE xE) xE) (xN 1850 3250 188137 (xN 1850 2500 289859 xE xE) xE))) (xN 1900 3300 184119 (xN 1900 2500 288407 (xN 1900 2450 294027 (xN 1900 2425 296815 xE xE) xE) (xN 1900 3250 191913 (xN 1900 3150 206751 xE xE) xE)) (xN 2350 4000 118019 (xN 2350 3800 148058 (xN 1900 3700 105135 xE xE) xE) (xN 2425 3225 212567 (xN 2425 3150 218963 xE xE) xE))))) (xN 3150 3225 203019 (xN 2500 3300 206753 (xN 2450 3700 166965 (xN 2425 3800 153783 (xN 2425 3700 165605 (xN 2425 3300 205935 xE xE) xE) (xN 2450 3300 206254 (xN 2425 4000 126814 xE xE) xE)) (xN 2500 3150 218825 (xN 2450 4100 114124 (xN 2450 3800 155481 xE xE) xE) (xN 2500 3250 210876 (xN 2500 3225 212900 xE xE) xE))) (xN 3000 3250 205849 (xN 2500 4000 134148 (xN 2500 3800 158596 (xN 2500 3700 169448 xE xE) xE) (xN 3000 3150 210312 (xN 2500 4100 120016 xE xE) xE)) (xN 3000 4000 160860 (xN 3000 3800 175004 (xN 3000 3300 203488 xE xE) xE) (xN 3150 3150 205659 (xN 3000 4100 153069 xE xE) xE)))) (xN 3225 5013 71089 (xN 3150 4100 157486 (xN 3150 3700 181744 (xN 3150 3300 200180 (xN 3150 3250 202095 xE xE) xE) (xN 3150 4000 164156 (xN 3150 3800 176259 xE xE) xE)) (xN 3225 3250 199892 (xN 3225 3225 200709 (xN 3150 5013 58353 xE xE) xE) (xN 3225 4100 159079 (xN 3225 3300 198193 xE xE) xE))) (xN 3300 3800 176311 (xN 3250 5013 74643 (xN 3250 3800 176417 (xN 3250 3250 199112 xE xE) xE) (xN 3300 3700 180933 (xN 3300 3300 195995 xE xE) xE)) (xN 3700 5013 112080 (xN 3600 5013 106552 (xN 3300 4000 166015 xE xE) xE) (xN 4100 5013 125753 (xN 4000 5013 123352 xE xE) xE)))))
set_option maxRecDepth 60000 in
theorem pieceT058_valid : tableOK pieceT058 = true := by decide +kernel
def pieceTree058 : FiniteTree := yS 1 1750 (yY 0 1) (yS 7 4000 (yS 2 2350 (yY 0 1) (yS 4 3150 (yY 2 4) (yS 2 2425 (yY 0 1) (yY 2 4)))) (yS 2 2350 (yY 0 1) (yS 4 3150 (yS 2 2425 (yY 0 1) (yS 0 1150 (yS 0 1075 (yY 0 1) (yY 0 1)) (yS 1 1825 (yY 0 1) (yY 1 3)))) (yS 2 2425 (yY 0 1) (yS 3 3150 (yS 0 1150 (yS 7 4100 (yS 0 1075 (yY 0 1) (yY 0 1)) (yS 0 1075 (yY 0 1) (yY 0 1))) (yS 7 4100 (yS 2 2450 (yY 0 1) (yS 6 3700 (yY 2 4) (yS 5 3250 (yY 2 4) yC))) (yS 1 1825 (yY 0 1) (yS 6 3700 (yY 1 4) (yS 5 3250 (yY 1 3) yC))))) (yS 3 3225 (yS 0 1150 (yS 0 1075 (yY 0 1) (yY 0 1)) (yS 1 1825 (yY 0 1) (yS 7 4100 (yS 2 2450 (yY 0 1) (yS 6 3700 (yY 1 4) (yS 5 3250 (yY 2 4) yC))) (yS 6 3700 (yY 1 4) (yS 4 3225 (yS 5 3250 (yS 0 1225 (yS 1 1850 (yY 0 1) (yV 1 3)) (yS 1 1850 (yY 0 1) (yV 1 3))) yC) yC))))) yC))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree058_ok : check6 pieceT058 pieceB058 pieceTree058 = true := by decide +kernel
theorem pieceQ058 : NoBox pieceB058 := check6_sound pieceT058 pieceTree058 pieceT058_valid pieceB058 pieceTree058_ok
def pieceB059 : Box := packedBox #[1300,1600,2200,3000,3000,3200,3600,3800] #[1600,1900,2500,3300,3300,3300,3800,4216]
def pieceT059: TickTable := xN 2350 3650 167098 (xN 1600 3125 186871 (xN 1450 1900 399353 (xN 1375 1900 407217 (xN 1300 2425 308360 (xN 1300 1900 415168 (xN 1300 1825 430904 (xN 1300 1750 446995 xE xE) xE) (xN 1300 2350 323763 xE xE)) (xN 1300 2500 292706 (xN 1300 2450 303174 xE xE) (xN 1375 1825 421682 xE xE))) (xN 1400 2500 294593 (xN 1375 3250 105274 (xN 1375 2500 294256 (xN 1375 2450 303893 xE xE) xE) (xN 1400 1825 418653 xE xE)) (xN 1450 1750 426190 (xN 1400 3250 114009 xE xE) (xN 1450 1825 412652 xE xE)))) (xN 1525 1750 416185 (xN 1450 3150 158550 (xN 1450 2500 295024 (xN 1450 2450 303919 (xN 1450 2425 308332 xE xE) xE) (xN 1450 3125 165271 xE xE)) (xN 1450 3250 128703 (xN 1450 3225 136707 xE xE) (xN 1450 3300 111144 xE xE))) (xN 1600 1900 383793 (xN 1525 3300 131706 (xN 1525 3250 145986 (xN 1525 2500 295129 xE xE) xE) (xN 1600 1750 406376 xE xE)) (xN 1600 2425 306065 (xN 1600 2350 317322 xE xE) (xN 1600 2500 294664 xE xE))))) (xN 1825 3250 186053 (xN 1750 3150 196754 (xN 1750 2425 302107 (xN 1600 3250 159431 (xN 1600 3225 165226 (xN 1600 3150 181661 xE xE) xE) (xN 1600 3300 147255 xE xE)) (xN 1750 2500 292310 (xN 1750 2450 298857 xE xE) (xN 1750 3125 201011 xE xE))) (xN 1750 3650 78853 (xN 1750 3250 178911 (xN 1750 3225 183506 (xN 1750 3175 192421 xE xE) xE) (xN 1750 3300 169406 xE xE)) (xN 1825 2450 296599 (xN 1750 3700 55662 xE xE) (xN 1825 2500 290531 xE xE)))) (xN 1900 3300 184119 (xN 1900 3150 206751 (xN 1900 2450 294027 (xN 1900 2425 296815 (xN 1900 2350 305093 xE xE) xE) (xN 1900 2500 288407 xE xE)) (xN 1900 3225 195711 (xN 1900 3175 203127 xE xE) (xN 1900 3250 191913 xE xE))) (xN 2350 3150 218729 (xN 1900 3700 105135 (xN 1900 3650 117702 xE xE) (xN 2350 3125 220975 xE xE)) (xN 2350 3250 209475 (xN 2350 3225 211830 xE xE) (xN 2350 3300 204677 xE xE)))))) (xN 3125 3175 205599 (xN 2500 3250 210876 (xN 2425 4100 110883 (xN 2425 3200 214725 (xN 2350 4000 118019 (xN 2350 3800 148058 (xN 2350 3700 161001 xE xE) xE) (xN 2425 3175 216856 xE xE)) (xN 2425 3250 210383 (xN 2425 3225 212567 xE xE) (xN 2425 3700 165605 xE xE))) (xN 2500 3150 218825 (xN 2450 4100 114124 (xN 2450 3800 155481 (xN 2450 3250 210592 xE xE) xE) (xN 2500 3125 220753 xE xE)) (xN 2500 3200 214899 (xN 2500 3175 216874 xE xE) (xN 2500 3225 212900 xE xE)))) (xN 3000 3225 206998 (xN 2500 4000 134148 (xN 2500 3700 169448 (xN 2500 3650 174604 (xN 2500 3300 206753 xE xE) xE) (xN 2500 3800 158596 xE xE)) (xN 3000 3125 211374 (xN 2500 4100 120016 xE xE) (xN 3000 3150 210312 xE xE))) (xN 3000 4000 160860 (xN 3000 3300 203488 (xN 3000 3250 205849 xE xE) (xN 3000 3800 175004 xE xE)) (xN 3075 4000 162704 (xN 3075 3300 201948 xE xE) (xN 3125 3125 207364 xE xE))))) (xN 3225 3300 198193 (xN 3150 3700 181744 (xN 3125 5013 53130 (xN 3125 3800 176139 (xN 3125 3250 202782 (xN 3125 3200 204682 xE xE) xE) (xN 3125 4100 156869 xE xE)) (xN 3150 3225 203019 (xN 3150 3150 205659 xE xE) (xN 3150 3300 200180 xE xE))) (xN 3175 3175 203981 (xN 3150 4100 157486 (xN 3150 4000 164156 (xN 3150 3800 176259 xE xE) xE) (xN 3150 5013 58353 xE xE)) (xN 3200 5013 67232 (xN 3200 3200 202331 xE xE) (xN 3225 3225 200709 xE xE)))) (xN 3300 3700 180933 (xN 3250 3800 176417 (xN 3225 5013 71089 (xN 3225 4100 159079 (xN 3225 4000 165249 xE xE) xE) (xN 3250 3250 199112 xE xE)) (xN 3250 5013 74643 (xN 3250 4100 159529 xE xE) (xN 3300 3300 195995 xE xE))) (xN 3700 5013 112080 (xN 3600 5013 106552 (xN 3300 3800 176311 xE xE) (xN 3650 5013 109452 xE xE)) (xN 4000 5013 123352 (xN 3800 5013 116621 xE xE) (xN 4100 5013 125753 xE xE))))))
set_option maxRecDepth 60000 in
theorem pieceT059_valid : tableOK pieceT059 = true := by decide +kernel
def pieceTree059 : FiniteTree := yS 2 2350 (yY 0 1) (yS 7 4000 (yS 4 3150 (yY 2 4) (yS 3 3150 (yS 3 3075 (yY 2 4) (yY 2 4)) (yS 3 3225 (yY 2 4) yC))) (yS 5 3250 (yS 1 1750 (yS 0 1450 (yY 0 1) (yS 4 3125 (yY 0 3) (yS 0 1525 (yY 0 1) (yV 0 4)))) (yS 6 3700 (yY 1 4) (yS 0 1450 (yS 4 3125 (yV 1 3) (yS 3 3125 (yS 1 1825 (yS 7 4100 (yS 0 1375 (yY 0 1) (yV 0 4)) (yS 0 1375 (yY 0 1) (yV 0 4))) (yY 1 3)) (yS 2 2425 (yY 0 1) (yS 7 4100 (yS 2 2450 (yS 1 1825 (yY 0 1) (yS 0 1375 (yY 0 1) (yV 0 4))) (yY 2 4)) (yS 4 3175 (yY 1 3) (yS 1 1825 (yS 0 1375 (yY 0 1) (yS 3 3175 (yV 0 4) (yS 0 1400 (yY 0 1) (yV 0 4)))) (yS 4 3200 (yV 1 3) yC))))))) (yV 0 4)))) (yS 4 3150 (yS 0 1450 (yS 1 1750 (yY 0 1) (yS 6 3700 (yY 1 4) yC)) (yY 0 3)) (yS 6 3700 (yS 3 3150 (yS 4 3225 (yS 1 1750 (yS 0 1450 (yY 0 1) (yY 0 4)) (yY 1 4)) yC) (yS 3 3225 (yS 1 1750 (yS 0 1450 (yY 0 1) (yS 7 4100 (yS 2 2425 (yY 0 1) (yY 2 4)) (yS 0 1525 (yY 0 1) (yS 4 3225 (yV 0 4) yC)))) (yS 6 3650 (yY 1 4) (yS 0 1450 (yS 7 4100 (yS 4 3225 (yS 2 2425 (yY 0 1) (yY 1 4)) yC) yC) (yS 4 3225 (yV 0 4) yC)))) yC)) yC))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree059_ok : check6 pieceT059 pieceB059 pieceTree059 = true := by decide +kernel
theorem pieceQ059 : NoBox pieceB059 := check6_sound pieceT059 pieceTree059 pieceT059_valid pieceB059 pieceTree059_ok
def pieceB060 : Box := packedBox #[1000,1900,2200,3000,3000,3200,3600,3800] #[1600,2200,2500,3300,3300,3300,3800,4216]
def pieceT060: TickTable := xN 2050 3250 200613 (xN 1600 2275 328472 (xN 1450 1975 386231 (xN 1300 2050 384420 (xN 1000 2350 319660 (xN 1000 2050 405193 xE xE) (xN 1300 1975 399700 xE xE)) (xN 1300 2350 323763 (xN 1300 2275 338998 xE xE) xE)) (xN 1525 2350 319591 (xN 1450 3300 111144 (xN 1450 2350 321462 xE xE) (xN 1525 1975 379467 xE xE)) (xN 1600 1975 372673 (xN 1525 3300 131706 xE xE) xE))) (xN 1900 3800 74146 (xN 1900 3250 191913 (xN 1900 2275 313256 (xN 1600 3300 147255 xE xE) (xN 1900 2350 305093 xE xE)) (xN 1900 3700 105135 (xN 1900 3300 184119 xE xE) xE)) (xN 1975 3300 189580 (xN 1975 2350 301389 (xN 1975 2275 308910 xE xE) xE) (xN 2050 2350 297467 (xN 1975 3800 95418 xE xE) xE)))) (xN 2500 3250 210876 (xN 2200 3800 133073 (xN 2200 3150 216984 (xN 2050 3700 131566 (xN 2050 3300 194058 xE xE) (xN 2050 3800 110985 xE xE)) (xN 2200 3300 200629 (xN 2200 3250 206218 xE xE) xE)) (xN 2350 3300 204677 (xN 2350 3150 218729 (xN 2275 3300 202929 xE xE) xE) (xN 2500 3150 218825 (xN 2350 3800 148058 xE xE) xE))) (xN 3150 5013 58353 (xN 3000 3250 205849 (xN 2500 3800 158596 (xN 2500 3300 206753 xE xE) (xN 3000 3150 210312 xE xE)) (xN 3150 3150 205659 (xN 3000 3300 203488 xE xE) xE)) (xN 3300 3300 195995 (xN 3250 5013 74643 (xN 3250 3250 199112 xE xE) xE) (xN 4000 5013 123352 (xN 3700 5013 112080 xE xE) xE))))
set_option maxRecDepth 60000 in
theorem pieceT060_valid : tableOK pieceT060 = true := by decide +kernel
def pieceTree060 : FiniteTree := yS 0 1300 (yS 1 2050 (yS 7 4000 (yS 2 2350 (yY 0 1) (yY 1 4)) (yS 2 2350 (yY 0 1) (yY 1 4))) (yV 1 4)) (yS 1 2050 (yS 7 4000 (yS 2 2350 (yS 4 3150 (yV 1 3) (yS 1 1975 (yS 3 3150 (yS 0 1450 (yY 0 1) (yV 0 4)) (yS 2 2275 (yY 0 1) (yS 0 1450 (yY 0 1) (yS 0 1525 (yY 0 1) (yV 0 4))))) (yY 1 4))) (yY 1 4)) (yS 5 3250 (yY 1 4) (yS 4 3150 (yV 1 3) (yS 6 3700 (yV 1 4) yC)))) (yV 1 4))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree060_ok : check6 pieceT060 pieceB060 pieceTree060 = true := by decide +kernel
theorem pieceQ060 : NoBox pieceB060 := check6_sound pieceT060 pieceTree060 pieceT060_valid pieceB060 pieceTree060_ok
def pieceB061 : Box := packedBox #[1000,1600,2500,3000,3000,3200,3600,3800] #[1600,2200,2800,3300,3300,3300,3800,4000]
def pieceT061: TickTable := xN 3000 3800 175004 (xN 2800 4000 153668 (xN 2500 4000 134148 xE xE) (xN 3000 3300 203488 xE xE)) (xN 3300 3800 176311 (xN 3300 3300 195995 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT061_valid : tableOK pieceT061 = true := by decide +kernel
def pieceTree061 : FiniteTree := yV 2 4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree061_ok : check6 pieceT061 pieceB061 pieceTree061 = true := by decide +kernel
theorem pieceQ061 : NoBox pieceB061 := check6_sound pieceT061 pieceTree061 pieceT061_valid pieceB061 pieceTree061_ok
def pieceB062 : Box := packedBox #[1000,1600,2500,3000,3000,3200,3600,4000] #[1600,1900,2800,3300,3300,3300,3800,4100]
def pieceT062: TickTable := xN 3000 4100 153069 (xN 2800 4100 144009 (xN 2500 4100 120016 (xN 2500 3800 158596 xE xE) (xN 2800 3800 171071 xE xE)) (xN 3000 3800 175004 (xN 3000 3300 203488 xE xE) xE)) (xN 3300 3300 195995 (xN 3150 3800 176259 (xN 3150 3300 200180 xE xE) (xN 3150 4100 157486 xE xE)) (xN 3300 4100 160312 (xN 3300 3800 176311 xE xE) xE))
set_option maxRecDepth 60000 in
theorem pieceT062_valid : tableOK pieceT062 = true := by decide +kernel
def pieceTree062 : FiniteTree := yS 0 1300 (yS 3 3150 (yY 2 4) (yY 2 4)) (yS 3 3150 (yY 2 4) (yY 2 4))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree062_ok : check6 pieceT062 pieceB062 pieceTree062 = true := by decide +kernel
theorem pieceQ062 : NoBox pieceB062 := check6_sound pieceT062 pieceTree062 pieceT062_valid pieceB062 pieceTree062_ok
def pieceB063 : Box := packedBox #[1000,1600,2500,3000,3000,3200,3600,4100] #[1300,1900,2800,3300,3300,3300,3700,4216]
def pieceT063: TickTable := xN 2650 3700 175240 (xN 1750 3300 169406 (xN 1225 2575 272731 (xN 1150 1750 469333 (xN 1000 2575 250956 (xN 1000 1750 494056 xE xE) xE) (xN 1225 1750 457928 (xN 1150 2575 267372 xE xE) xE)) (xN 1600 2575 283079 (xN 1300 2575 276707 (xN 1300 1750 446995 xE xE) xE) (xN 1750 2575 282356 xE xE))) (xN 2500 3225 212900 (xN 1900 3700 105135 (xN 1900 3300 184119 (xN 1750 3700 55662 xE xE) xE) (xN 2500 3150 218825 xE xE)) (xN 2575 4216 111011 (xN 2575 3700 172632 (xN 2500 3700 169448 xE xE) xE) (xN 2650 3225 212496 xE xE)))) (xN 3150 3300 200180 (xN 3000 3225 206998 (xN 2800 3700 178977 (xN 2800 3150 215122 (xN 2650 4216 119164 xE xE) xE) (xN 3000 3150 210312 (xN 2800 4216 131792 xE xE) xE)) (xN 3000 4216 143326 (xN 3000 3700 181440 (xN 3000 3300 203488 xE xE) xE) (xN 3150 3150 205659 xE xE))) (xN 3225 3700 181468 (xN 3225 3225 200709 (xN 3150 4216 149170 (xN 3150 3700 181744 xE xE) xE) (xN 3225 3300 198193 xE xE)) (xN 3600 5013 106552 (xN 3225 5013 71089 (xN 3225 4216 151386 xE xE) xE) (xN 4100 5013 125753 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT063_valid : tableOK pieceT063 = true := by decide +kernel
def pieceTree063 : FiniteTree := yS 4 3150 (yS 1 1750 (yS 2 2650 (yS 2 2575 (yS 0 1150 (yY 0 1) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4)) (yV 2 4)) (yY 1 4)) (yS 4 3225 (yS 2 2650 (yS 1 1750 (yS 0 1150 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 2 2575 (yS 3 3100 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4))) (yY 1 4)) (yY 2 4)) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree063_ok : check6 pieceT063 pieceB063 pieceTree063 = true := by decide +kernel
theorem pieceQ063 : NoBox pieceB063 := check6_sound pieceT063 pieceTree063 pieceT063_valid pieceB063 pieceTree063_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB064 : Box := packedBox #[1000,1600,2500,3000,3000,3200,3700,4100] #[1300,1900,2800,3300,3300,3300,3800,4216]
def pieceT064: TickTable := xN 2650 3750 170697 (xN 1825 3225 190216 (xN 1600 3075 196957 (xN 1150 2600 260806 (xN 1000 2600 242725 (xN 1000 1750 494056 (xN 1000 1675 518101 xE xE) (xN 1000 2575 250956 xE xE)) (xN 1150 1750 469333 (xN 1150 1675 489172 xE xE) (xN 1150 2575 267372 xE xE))) (xN 1300 1750 446995 (xN 1225 2575 272731 (xN 1225 1750 457928 xE xE) (xN 1300 1675 463538 xE xE)) (xN 1600 2575 283079 (xN 1300 2575 276707 xE xE) (xN 1600 2600 279169 xE xE)))) (xN 1750 3150 196754 (xN 1675 3150 189979 (xN 1675 2575 282969 (xN 1600 3250 159431 xE xE) (xN 1675 2600 279347 xE xE)) (xN 1750 2575 282356 (xN 1675 3250 170182 xE xE) (xN 1750 3075 209318 xE xE))) (xN 1750 3250 178911 (xN 1750 3200 188007 (xN 1750 3175 192421 xE xE) (xN 1750 3225 183506 xE xE)) (xN 1825 3200 194304 (xN 1825 3175 198322 xE xE) xE)))) (xN 2575 3200 214716 (xN 2500 3175 216874 (xN 1900 3250 191913 (xN 1900 3150 206751 (xN 1825 3250 186053 xE xE) (xN 1900 3225 195711 xE xE)) (xN 2500 3100 222658 (xN 2500 3075 224540 xE xE) (xN 2500 3150 218825 xE xE))) (xN 2500 3750 164117 (xN 2500 3225 212900 (xN 2500 3200 214899 xE xE) (xN 2500 3250 210876 xE xE)) (xN 2500 4150 112275 (xN 2500 3800 158596 xE xE) (xN 2575 3075 223625 xE xE)))) (xN 2600 4216 113896 (xN 2575 3800 162636 (xN 2575 3250 210992 (xN 2575 3225 212866 xE xE) (xN 2575 3750 167717 xE xE)) (xN 2575 4216 111011 (xN 2575 4150 120746 xE xE) (xN 2600 3800 163829 xE xE))) (xN 2650 3175 215891 (xN 2650 3100 220819 (xN 2650 3075 222418 xE xE) (xN 2650 3150 217556 xE xE)) (xN 2650 3250 210764 (xN 2650 3225 212496 xE xE) xE))))) (xN 3150 3150 205659 (xN 3050 3250 204697 (xN 3000 3175 209229 (xN 2800 3800 171071 (xN 2650 4150 127832 (xN 2650 3800 166008 xE xE) (xN 2650 4216 119164 xE xE)) (xN 3000 3075 213430 (xN 2800 4216 131792 xE xE) (xN 3000 3150 210312 xE xE))) (xN 3000 3300 203488 (xN 3000 3225 206998 (xN 3000 3200 208124 xE xE) (xN 3000 3250 205849 xE xE)) (xN 3000 4150 148969 (xN 3000 3800 175004 xE xE) (xN 3000 4216 143326 xE xE)))) (xN 3075 4216 146502 (xN 3075 3250 204084 (xN 3075 3075 210864 (xN 3050 4150 150850 xE xE) (xN 3075 3150 208092 xE xE)) (xN 3075 3800 175794 (xN 3075 3750 178815 xE xE) (xN 3075 4150 151709 xE xE))) (xN 3100 4150 152516 (xN 3100 3200 205419 (xN 3075 5013 40085 xE xE) (xN 3100 3250 203445 xE xE)) (xN 3100 5013 47154 (xN 3100 4216 147445 xE xE) xE)))) (xN 3200 4216 150694 (xN 3175 3175 203981 (xN 3150 3800 176259 (xN 3150 3300 200180 (xN 3150 3250 202095 xE xE) (xN 3150 3750 179047 xE xE)) (xN 3150 4216 149170 (xN 3150 4150 153982 xE xE) (xN 3150 5013 58353 xE xE))) (xN 3200 3200 202331 (xN 3175 3800 176347 (xN 3175 3250 201384 xE xE) (xN 3175 5013 63014 xE xE)) (xN 3200 3800 176401 (xN 3200 3250 200650 xE xE) xE))) (xN 3225 4216 151386 (xN 3225 3300 198193 (xN 3225 3225 200709 (xN 3200 5013 67232 xE xE) (xN 3225 3250 199892 xE xE)) (xN 3225 3800 176425 (xN 3225 3750 178990 xE xE) (xN 3225 4150 155837 xE xE))) (xN 3750 5013 114463 (xN 3250 5013 74643 (xN 3225 5013 71089 xE xE) (xN 3700 5013 112080 xE xE)) (xN 4150 5013 126746 (xN 4100 5013 125753 xE xE) xE)))))
set_option maxRecDepth 60000 in
theorem pieceT064_valid : tableOK pieceT064 = true := by decide +kernel
def pieceTree064 : FiniteTree := yS 4 3150 (yS 2 2650 (yS 1 1750 (yS 5 3250 (yS 0 1150 (yS 2 2575 (yY 0 1) (yS 4 3075 (yY 1 3) (yS 3 3075 (yS 1 1675 (yS 2 2600 (yY 0 1) (yY 2 4)) (yY 1 3)) (yY 2 4)))) (yS 4 3075 (yY 1 3) (yS 3 3075 (yS 7 4150 (yY 2 4) (yS 2 2575 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 6 3750 (yY 2 4) yC))) (yS 2 2575 (yS 1 1675 (yY 0 1) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4))))) yC) (yS 5 3250 (yY 1 3) yC)) (yY 2 4)) (yS 4 3225 (yS 2 2650 (yS 5 3250 (yS 1 1750 (yS 7 4150 (yS 0 1150 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 6 3750 (yY 2 4) (yS 3 3100 (yS 3 3050 (yY 2 4) (yY 2 4)) (yS 3 3150 (yY 2 4) (yY 2 4))))) (yS 0 1150 (yS 2 2575 (yY 0 1) (yS 3 3100 (yS 6 3750 (yY 2 4) yC) (yS 6 3750 (yY 2 4) yC))) (yS 6 3750 (yS 3 3100 (yS 2 2575 (yS 1 1675 (yY 0 1) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4)) (yS 2 2575 (yS 1 1675 (yY 0 1) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4))) yC))) (yS 1 1825 (yS 0 1150 (yS 4 3175 (yY 1 3) (yS 3 3100 (yS 4 3200 (yY 1 3) yC) (yS 4 3200 (yS 2 2575 (yS 5 3225 (yY 1 3) yC) (yS 3 3150 (yY 2 4) (yY 2 4))) yC))) (yS 4 3175 (yY 1 3) (yS 3 3100 (yS 4 3200 (yY 1 3) yC) (yS 4 3200 (yS 2 2575 (yS 5 3225 (yY 1 3) yC) (yS 3 3150 (yY 2 4) (yY 2 4))) yC)))) (yY 1 3))) yC) (yY 2 4)) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree064_ok : check6 pieceT064 pieceB064 pieceTree064 = true := by decide +kernel
theorem pieceQ064 : NoBox pieceB064 := check6_sound pieceT064 pieceTree064 pieceT064_valid pieceB064 pieceTree064_ok
def pieceB065 : Box := packedBox #[1300,1600,2500,3000,3000,3200,3600,4100] #[1600,1900,2800,3300,3300,3300,3700,4216]
def pieceT065: TickTable := xN 2525 4216 104658 (xN 1600 3150 181661 (xN 1450 2575 281478 (xN 1300 3075 148055 (xN 1300 2525 287416 (xN 1300 1750 446995 (xN 1300 1675 463538 xE xE) xE) (xN 1300 3025 164275 (xN 1300 2575 276707 xE xE) xE)) (xN 1450 1675 440033 (xN 1375 2575 279559 (xN 1375 1675 451573 xE xE) xE) (xN 1450 2525 290538 (xN 1450 1750 426190 xE xE) xE))) (xN 1600 2525 290825 (xN 1450 3225 136707 (xN 1450 3075 178069 (xN 1450 3025 190156 xE xE) xE) (xN 1450 3300 111144 (xN 1450 3250 128703 xE xE) xE)) (xN 1600 3075 196957 (xN 1600 2650 271267 (xN 1600 2575 283079 xE xE) xE) (xN 1600 3100 191967 xE xE)))) (xN 1900 3150 206751 (xN 1750 2650 272216 (xN 1600 3300 147255 (xN 1600 3250 159431 (xN 1600 3225 165226 xE xE) xE) (xN 1750 2525 289011 (xN 1675 2575 282969 xE xE) xE)) (xN 1750 3225 183506 (xN 1750 3100 205198 (xN 1750 3075 209318 xE xE) xE) (xN 1750 3700 55662 (xN 1750 3300 169406 xE xE) xE))) (xN 2500 3225 212900 (xN 2500 3025 228236 (xN 1900 3700 105135 (xN 1900 3300 184119 xE xE) xE) (xN 2500 3150 218825 (xN 2500 3100 222658 xE xE) xE)) (xN 2500 4216 101146 (xN 2500 3700 169448 (xN 2500 3650 174604 xE xE) xE) (xN 2525 3700 170578 xE xE))))) (xN 3075 3300 201948 (xN 2800 4216 131792 (xN 2650 3225 212496 (xN 2650 3025 225551 (xN 2575 4216 111011 (xN 2575 3700 172632 xE xE) xE) (xN 2650 3150 217556 (xN 2650 3100 220819 xE xE) xE)) (xN 2650 4216 119164 (xN 2650 3700 175240 (xN 2650 3650 179646 xE xE) xE) (xN 2800 3700 178977 (xN 2800 3150 215122 xE xE) xE))) (xN 3025 3300 203001 (xN 3000 3300 203488 (xN 3000 3225 206998 (xN 3000 3150 210312 xE xE) xE) (xN 3000 4216 143326 (xN 3000 3700 181440 xE xE) xE)) (xN 3050 3300 202487 (xN 3025 4216 144445 (xN 3025 3700 181575 xE xE) xE) (xN 3050 4216 145503 xE xE)))) (xN 3150 5013 58353 (xN 3150 3150 205659 (xN 3100 3300 201384 (xN 3075 4216 146502 (xN 3075 3700 181742 xE xE) xE) (xN 3100 5013 47154 (xN 3100 4216 147445 xE xE) xE)) (xN 3150 3700 181744 (xN 3150 3650 184352 (xN 3150 3300 200180 xE xE) xE) (xN 3150 4216 149170 xE xE))) (xN 3225 5013 71089 (xN 3225 3650 183859 (xN 3225 3300 198193 (xN 3225 3225 200709 xE xE) xE) (xN 3225 4216 151386 (xN 3225 3700 181468 xE xE) xE)) (xN 3650 5013 109452 (xN 3600 5013 106552 (xN 3250 5013 74643 xE xE) xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT065_valid : tableOK pieceT065 = true := by decide +kernel
def pieceTree065 : FiniteTree := yS 4 3150 (yS 0 1450 (yS 2 2650 (yS 1 1750 (yS 4 3075 (yS 3 3025 (yY 0 3) (yY 2 4)) (yS 2 2575 (yS 3 3075 (yS 2 2525 (yY 0 1) (yY 2 4)) (yS 2 2525 (yY 0 1) (yY 2 4))) (yY 2 4))) (yY 1 4)) (yV 2 4)) (yV 0 4)) (yS 4 3225 (yS 2 2650 (yS 1 1750 (yS 0 1450 (yS 2 2575 (yS 3 3100 (yS 2 2525 (yY 0 1) (yS 1 1675 (yS 0 1375 (yY 0 1) (yY 0 1)) (yS 3 3050 (yY 2 4) (yY 2 4)))) (yS 2 2525 (yY 0 1) (yY 2 4))) (yY 2 4)) (yS 5 3250 (yV 0 4) (yS 3 3100 (yY 0 4) (yS 6 3650 (yY 2 4) yC)))) (yY 1 4)) (yY 2 4)) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree065_ok : check6 pieceT065 pieceB065 pieceTree065 = true := by decide +kernel
theorem pieceQ065 : NoBox pieceB065 := check6_sound pieceT065 pieceTree065 pieceT065_valid pieceB065 pieceTree065_ok
def pieceB066 : Box := packedBox #[1300,1600,2500,3000,3000,3200,3700,4100] #[1600,1900,2800,3150,3150,3300,3800,4216]
def pieceT066: TickTable := xN 2500 3150 218825 (xN 1600 2575 283079 (xN 1325 3150 128340 (xN 1300 3225 84593 (xN 1300 3100 139339 (xN 1300 2575 276707 (xN 1300 1750 446995 xE xE) xE) (xN 1300 3150 120248 xE xE)) (xN 1325 1750 443438 (xN 1325 1675 459497 (xN 1300 3250 68954 xE xE) xE) (xN 1325 2575 277772 xE xE))) (xN 1375 3150 142136 (xN 1375 2575 279559 (xN 1375 1675 451573 (xN 1325 3250 83462 xE xE) xE) (xN 1375 3100 157649 xE xE)) (xN 1450 3250 128703 (xN 1375 3250 105274 (xN 1375 3225 115502 xE xE) xE) (xN 1450 3300 111144 xE xE)))) (xN 1750 2575 282356 (xN 1600 3250 159431 (xN 1600 3150 181661 (xN 1600 3100 191967 (xN 1600 3075 196957 xE xE) xE) (xN 1600 3225 165226 xE xE)) (xN 1675 3150 189979 (xN 1675 2575 282969 (xN 1600 3300 147255 xE xE) xE) (xN 1675 3250 170182 xE xE))) (xN 1750 3250 178911 (xN 1750 3150 196754 (xN 1750 3100 205198 (xN 1750 3075 209318 xE xE) xE) (xN 1750 3225 183506 xE xE)) (xN 2500 3075 224540 (xN 1900 3250 191913 (xN 1900 3150 206751 xE xE) xE) (xN 2500 3100 222658 xE xE))))) (xN 3000 3800 175004 (xN 2650 3250 210764 (xN 2575 3800 162636 (xN 2500 4150 112275 (xN 2500 3800 158596 (xN 2500 3250 210876 xE xE) xE) (xN 2575 3150 218347 xE xE)) (xN 2650 3100 220819 (xN 2650 3075 222418 (xN 2575 4216 111011 xE xE) xE) (xN 2650 3150 217556 xE xE))) (xN 2800 3800 171071 (xN 2650 4216 119164 (xN 2650 4150 127832 (xN 2650 3800 166008 xE xE) xE) (xN 2800 3150 215122 xE xE)) (xN 3000 3150 210312 (xN 3000 3075 213430 (xN 2800 4216 131792 xE xE) xE) (xN 3000 3300 203488 xE xE)))) (xN 3150 3250 202095 (xN 3075 4216 146502 (xN 3075 3250 204084 (xN 3075 3075 210864 (xN 3000 4216 143326 xE xE) xE) (xN 3075 4150 151709 xE xE)) (xN 3100 5013 47154 (xN 3100 3800 175984 (xN 3100 3250 203445 xE xE) xE) (xN 3150 3150 205659 xE xE))) (xN 3225 5013 71089 (xN 3150 4150 153982 (xN 3150 3800 176259 (xN 3150 3300 200180 xE xE) xE) (xN 3150 4216 149170 xE xE)) (xN 3700 5013 112080 (xN 3250 5013 74643 xE xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT066_valid : tableOK pieceT066 = true := by decide +kernel
def pieceTree066 : FiniteTree := yS 0 1450 (yS 2 2650 (yS 5 3250 (yS 1 1750 (yS 0 1375 (yS 4 3075 (yY 1 3) (yS 4 3100 (yY 0 4) (yS 3 3075 (yS 5 3225 (yY 0 4) yC) (yS 7 4150 (yY 2 4) (yS 2 2575 (yS 0 1325 (yY 0 1) (yS 1 1675 (yY 0 1) (yY 0 4))) (yY 2 4)))))) (yV 0 4)) (yY 1 3)) yC) (yY 2 4)) (yV 0 4)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree066_ok : check6 pieceT066 pieceB066 pieceTree066 = true := by decide +kernel
theorem pieceQ066 : NoBox pieceB066 := check6_sound pieceT066 pieceTree066 pieceT066_valid pieceB066 pieceTree066_ok
def pieceB067 : Box := packedBox #[1300,1600,2500,3000,3150,3200,3700,4100] #[1600,1900,2800,3300,3300,3300,3800,4216]
def pieceT067: TickTable := xN 2575 3100 221888 (xN 1675 3100 199268 (xN 1375 1750 436439 (xN 1325 2575 277772 (xN 1300 2575 276707 (xN 1300 1775 441586 (xN 1300 1750 446995 (xN 1300 1675 463538 xE xE) xE) (xN 1300 2525 287416 xE xE)) (xN 1325 1750 443438 (xN 1325 1675 459497 xE xE) (xN 1325 2525 288177 xE xE))) (xN 1350 2575 278720 (xN 1325 3225 96531 (xN 1325 3175 118620 xE xE) (xN 1350 1750 439921 xE xE)) (xN 1350 3250 95255 (xN 1350 3225 106669 xE xE) (xN 1375 1675 451573 xE xE)))) (xN 1450 3225 136707 (xN 1375 3225 115502 (xN 1375 2575 279559 (xN 1375 2525 289392 (xN 1375 1775 431483 xE xE) xE) (xN 1375 3175 133792 xE xE)) (xN 1450 1675 440033 (xN 1375 3250 105274 xE xE) (xN 1450 2575 281478 xE xE))) (xN 1600 3225 165226 (xN 1600 2575 283079 (xN 1450 3250 128703 xE xE) (xN 1600 3100 191967 xE xE)) (xN 1675 2525 290146 (xN 1600 3250 159431 xE xE) (xN 1675 2575 282969 xE xE))))) (xN 1900 3225 195711 (xN 1750 3250 178911 (xN 1750 2575 282356 (xN 1675 3250 170182 (xN 1675 3225 175306 (xN 1675 3175 185195 xE xE) xE) (xN 1750 2525 289011 xE xE)) (xN 1750 3175 192421 (xN 1750 3100 205198 xE xE) (xN 1750 3225 183506 xE xE))) (xN 1825 3175 198322 (xN 1775 3250 181451 (xN 1775 2525 288541 xE xE) (xN 1775 3750 38916 xE xE)) (xN 1825 3250 186053 (xN 1825 3225 190216 xE xE) (xN 1825 3750 66134 xE xE)))) (xN 2500 3750 164117 (xN 2500 3175 216874 (xN 2500 3100 222658 (xN 1900 3250 191913 xE xE) (xN 2500 3150 218825 xE xE)) (xN 2500 3225 212900 (xN 2500 3200 214899 xE xE) (xN 2500 3250 210876 xE xE))) (xN 2525 3175 216801 (xN 2500 4150 112275 (xN 2500 3800 158596 xE xE) (xN 2500 4175 108195 xE xE)) (xN 2525 3750 165391 (xN 2525 3200 214877 xE xE) (xN 2525 4216 104658 xE xE)))))) (xN 3150 3250 202095 (xN 2800 3800 171071 (xN 2575 4216 111011 (xN 2575 3750 167717 (xN 2575 3225 212866 (xN 2575 3175 216543 (xN 2575 3150 218347 xE xE) xE) (xN 2575 3250 210992 xE xE)) (xN 2575 4150 120746 (xN 2575 3800 162636 xE xE) (xN 2575 4175 117156 xE xE))) (xN 2650 3750 170697 (xN 2650 3150 217556 (xN 2650 3100 220819 xE xE) (xN 2650 3225 212496 xE xE)) (xN 2650 4150 127832 (xN 2650 3800 166008 xE xE) (xN 2650 4216 119164 xE xE)))) (xN 3100 3225 204443 (xN 3000 3300 203488 (xN 3000 3100 212413 (xN 2800 4216 131792 xE xE) (xN 3000 3250 205849 xE xE)) (xN 3000 4216 143326 (xN 3000 4150 148969 xE xE) (xN 3100 3100 209099 xE xE))) (xN 3100 5013 47154 (xN 3100 4150 152516 (xN 3100 3250 203445 xE xE) (xN 3100 4216 147445 xE xE)) (xN 3150 3200 203922 (xN 3150 3175 204801 xE xE) (xN 3150 3225 203019 xE xE))))) (xN 3200 5013 67232 (xN 3175 3225 202272 (xN 3150 4175 152185 (xN 3150 3800 176259 (xN 3150 3750 179047 (xN 3150 3300 200180 xE xE) xE) (xN 3150 4150 153982 xE xE)) (xN 3150 5013 58353 (xN 3150 4216 149170 xE xE) (xN 3175 3175 203981 xE xE))) (xN 3200 3200 202331 (xN 3175 3750 179059 (xN 3175 3250 201384 xE xE) (xN 3175 4216 149956 xE xE)) (xN 3200 3750 179040 (xN 3200 3250 200650 xE xE) (xN 3200 4216 150694 xE xE)))) (xN 3225 4216 151386 (xN 3225 3750 178990 (xN 3225 3250 199892 (xN 3225 3225 200709 xE xE) (xN 3225 3300 198193 xE xE)) (xN 3225 4150 155837 (xN 3225 3800 176425 xE xE) (xN 3225 4175 154174 xE xE))) (xN 3750 5013 114463 (xN 3250 5013 74643 (xN 3225 5013 71089 xE xE) (xN 3700 5013 112080 xE xE)) (xN 4150 5013 126746 (xN 4100 5013 125753 xE xE) (xN 4175 5013 127195 xE xE))))))
set_option maxRecDepth 60000 in
theorem pieceT067_valid : tableOK pieceT067 = true := by decide +kernel
def pieceTree067 : FiniteTree := yS 4 3225 (yS 2 2650 (yS 5 3250 (yS 1 1750 (yS 0 1450 (yS 3 3100 (yS 0 1375 (yS 2 2575 (yS 0 1325 (yY 0 1) (yS 1 1675 (yY 0 1) (yS 0 1350 (yY 0 1) (yY 0 4)))) (yS 6 3750 (yY 2 4) (yS 1 1675 (yS 7 4150 (yY 2 4) yC) (yS 7 4150 (yY 2 4) yC)))) (yY 0 4)) (yS 5 3225 (yS 2 2575 (yS 7 4150 (yY 2 4) (yS 1 1675 (yS 0 1375 (yY 0 1) (yY 0 1)) (yS 0 1375 (yS 3 3150 (yS 0 1325 (yY 0 1) (yS 6 3750 (yS 2 2525 (yY 0 1) (yY 2 4)) yC)) (yS 0 1325 (yY 0 1) (yS 6 3750 (yS 2 2525 (yY 0 1) (yS 4 3175 (yY 0 4) (yS 3 3175 (yY 2 4) (yY 2 4)))) yC))) (yV 0 4)))) (yS 3 3150 (yY 2 4) (yY 2 4))) yC)) (yV 0 4)) (yS 0 1450 (yS 3 3100 (yS 5 3225 (yV 1 3) yC) (yS 0 1375 (yS 2 2575 (yS 1 1825 (yS 3 3150 (yS 5 3225 (yY 1 3) yC) (yS 7 4150 (yY 2 4) (yS 6 3750 (yS 7 4175 (yY 2 4) (yS 4 3175 (yY 1 3) (yS 4 3200 (yS 2 2525 (yS 1 1775 (yY 0 1) (yY 1 4)) (yS 3 3175 (yY 2 4) (yY 2 4))) yC))) yC))) (yY 1 3)) (yS 5 3225 (yS 1 1825 (yS 3 3150 (yY 1 3) (yY 2 4)) (yV 1 3)) yC)) (yV 0 4))) (yV 0 4))) yC) (yY 2 4)) yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree067_ok : check6 pieceT067 pieceB067 pieceTree067 = true := by decide +kernel
theorem pieceQ067 : NoBox pieceB067 := check6_sound pieceT067 pieceTree067 pieceT067_valid pieceB067 pieceTree067_ok
def pieceB068 : Box := packedBox #[1000,1900,2500,3000,3000,3200,3600,4000] #[1600,2200,2800,3300,3300,3300,3800,4216]
def pieceT068: TickTable := xN 2500 3800 158596 (xN 2200 3300 200629 (xN 1900 3800 74146 (xN 1900 3300 184119 xE xE) xE) (xN 2500 3300 206753 (xN 2200 3800 133073 xE xE) xE)) (xN 3000 3300 203488 (xN 2800 3800 171071 (xN 2800 3300 206376 xE xE) xE) (xN 3300 3300 195995 xE xE))
set_option maxRecDepth 60000 in
theorem pieceT068_valid : tableOK pieceT068 = true := by decide +kernel
def pieceTree068 : FiniteTree := yY 1 4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree068_ok : check6 pieceT068 pieceB068 pieceTree068 = true := by decide +kernel
theorem pieceQ068 : NoBox pieceB068 := check6_sound pieceT068 pieceTree068 pieceT068_valid pieceB068 pieceTree068_ok
def pieceB069 : Box := packedBox #[1000,1600,2200,3000,3000,3300,3600,3800] #[1600,2200,2800,3400,3400,3400,3800,4216]
def pieceT069: TickTable := xN 2500 3700 169448 (xN 1600 2500 294664 (xN 1300 1900 415168 (xN 1000 2350 319660 (xN 1000 1900 448559 (xN 1000 1750 494056 xE xE) xE) (xN 1300 1750 446995 (xN 1000 2500 274765 xE xE) xE)) (xN 1600 1900 383793 (xN 1300 2500 292706 (xN 1300 2350 323763 xE xE) xE) (xN 1600 2350 317322 xE xE))) (xN 2200 3400 188979 (xN 1900 2350 305093 (xN 1750 2500 292310 (xN 1750 2350 311773 xE xE) xE) (xN 1900 3700 105135 (xN 1900 3400 167601 xE xE) xE)) (xN 2350 4000 118019 (xN 2350 3700 161001 (xN 2200 3700 148944 xE xE) xE) (xN 2500 3400 198185 xE xE)))) (xN 3200 4000 164922 (xN 3000 3700 181440 (xN 2800 3800 171071 (xN 2500 4000 134148 (xN 2500 3800 158596 xE xE) xE) (xN 3000 3400 198506 (xN 2800 4000 153668 xE xE) xE)) (xN 3200 3400 195073 (xN 3000 4000 160860 (xN 3000 3800 175004 xE xE) xE) (xN 3200 3700 181590 xE xE))) (xN 3400 4000 166569 (xN 3400 3400 190050 (xN 3300 5013 81005 (xN 3200 5013 67232 xE xE) xE) (xN 3400 3800 175757 (xN 3400 3700 179840 xE xE) xE)) (xN 3800 5013 116621 (xN 3700 5013 112080 (xN 3600 5013 106552 xE xE) xE) (xN 4000 5013 123352 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT069_valid : tableOK pieceT069 = true := by decide +kernel
def pieceTree069 : FiniteTree := yS 2 2500 (yS 7 4000 (yS 1 1900 (yS 3 3200 (yS 0 1300 (yS 1 1750 (yY 0 1) (yS 4 3200 (yS 2 2350 (yY 0 1) (yS 0 1150 (yS 6 3700 (yY 2 4) yC) (yS 6 3700 (yY 2 4) yC))) (yS 2 2350 (yY 0 1) (yS 0 1150 (yS 6 3700 (yY 2 4) yC) (yS 6 3700 (yY 2 4) yC))))) (yS 2 2350 (yY 0 1) (yS 4 3200 (yS 6 3700 (yY 2 4) yC) (yS 6 3700 (yY 2 4) yC)))) yC) (yS 3 3200 (yS 0 1300 (yS 6 3700 (yY 1 4) yC) (yS 6 3700 (yY 1 4) yC)) yC)) yC) (yS 7 4000 (yY 2 4) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree069_ok : check6 pieceT069 pieceB069 pieceTree069 = true := by decide +kernel
theorem pieceQ069 : NoBox pieceB069 := check6_sound pieceT069 pieceTree069 pieceT069_valid pieceB069 pieceTree069_ok
def pieceB070 : Box := packedBox #[1600,1600,2200,2600,2600,3000,3400,3800] #[2200,2200,2800,3200,3200,3200,3800,4216]
def pieceT070: TickTable := xN 2200 3200 211667 (xN 1600 3200 170851 xE xE) (xN 2800 3200 212294 xE xE)
set_option maxRecDepth 60000 in
theorem pieceT070_valid : tableOK pieceT070 = true := by decide +kernel
def pieceTree070 : FiniteTree := yV 0 4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree070_ok : check6 pieceT070 pieceB070 pieceTree070 = true := by decide +kernel
theorem pieceQ070 : NoBox pieceB070 := check6_sound pieceT070 pieceTree070 pieceT070_valid pieceB070 pieceTree070_ok
def pieceB071 : Box := packedBox #[1600,1600,2200,2600,2600,3200,3400,3800] #[2200,2200,2800,3000,3000,3400,3800,4216]
def pieceT071: TickTable := xN 2200 3000 232231 (xN 2200 2800 251149 (xN 1600 3000 211374 xE xE) xE) (xN 2800 2800 232497 xE xE)
set_option maxRecDepth 60000 in
theorem pieceT071_valid : tableOK pieceT071 = true := by decide +kernel
def pieceTree071 : FiniteTree := yV 0 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree071_ok : check6 pieceT071 pieceB071 pieceTree071 = true := by decide +kernel
theorem pieceQ071 : NoBox pieceB071 := check6_sound pieceT071 pieceTree071 pieceT071_valid pieceB071 pieceTree071_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB072 : Box := packedBox #[1600,1600,2200,2600,3000,3200,3400,3800] #[2200,2200,2800,3200,3200,3400,3800,4216]
def pieceT072: TickTable := xN 2200 3200 211667 (xN 1600 3400 119678 (xN 1600 3200 170851 xE xE) xE) (xN 2800 3200 212294 (xN 2200 3400 188979 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT072_valid : tableOK pieceT072 = true := by decide +kernel
def pieceTree072 : FiniteTree := yV 0 4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree072_ok : check6 pieceT072 pieceB072 pieceTree072 = true := by decide +kernel
theorem pieceQ072 : NoBox pieceB072 := check6_sound pieceT072 pieceTree072 pieceT072_valid pieceB072 pieceTree072_ok
def pieceB073 : Box := packedBox #[1600,1600,2200,2600,3200,3200,3400,3800] #[2200,2200,2800,3000,3400,3400,3800,4216]
def pieceT073: TickTable := xN 2500 3400 198185 (xN 1900 2800 253097 (xN 1600 3400 119678 (xN 1600 3000 211374 (xN 1600 2800 246750 (xN 1600 2500 294664 xE xE) xE) (xN 1600 3300 147255 xE xE)) (xN 1750 3000 221322 (xN 1750 2500 292310 xE xE) (xN 1900 2500 288407 xE xE))) (xN 2200 3300 200629 (xN 2200 2500 277043 (xN 1900 3400 167601 (xN 1900 3000 227508 xE xE) xE) (xN 2200 3000 232231 xE xE)) (xN 2500 2800 243812 (xN 2200 3400 188979 xE xE) (xN 2500 3000 230052 xE xE)))) (xN 3000 3400 198506 (xN 2800 3300 206376 (xN 2800 2800 232497 (xN 2500 4000 134148 (xN 2500 3800 158596 xE xE) xE) (xN 2800 3000 223090 xE xE)) (xN 2800 3800 171071 (xN 2800 3400 200103 xE xE) (xN 2800 4000 153668 xE xE))) (xN 3400 3400 190050 (xN 3300 3800 176311 (xN 3300 3400 192749 (xN 3000 4000 160860 xE xE) xE) (xN 3300 5013 81005 xE xE)) (xN 3400 5013 91483 (xN 3400 3800 175757 xE xE) (xN 4000 5013 123352 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT073_valid : tableOK pieceT073 = true := by decide +kernel
def pieceTree073 : FiniteTree := yS 4 3300 (yY 0 4) (yS 2 2500 (yS 1 1900 (yS 7 4000 (yS 0 1750 (yY 0 2) (yV 0 2)) yC) (yY 0 3)) (yS 7 4000 (yS 1 1900 (yS 3 2800 (yY 0 4) (yY 2 4)) (yV 0 4)) yC))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree073_ok : check6 pieceT073 pieceB073 pieceTree073 = true := by decide +kernel
theorem pieceQ073 : NoBox pieceB073 := check6_sound pieceT073 pieceTree073 pieceT073_valid pieceB073 pieceTree073_ok
def pieceB074 : Box := packedBox #[1600,1600,2200,3000,3200,3200,3400,3800] #[1900,2200,2500,3400,3400,3400,3800,4216]
def pieceT074: TickTable := xN 2500 3225 212900 (xN 1900 3300 184119 (xN 1750 2275 321332 (xN 1600 3250 159431 (xN 1600 2275 328472 (xN 1600 1900 383793 (xN 1600 1750 406376 xE xE) xE) (xN 1600 3200 170851 (xN 1600 2350 317322 xE xE) xE)) (xN 1600 3500 84246 (xN 1600 3400 119678 (xN 1600 3300 147255 xE xE) xE) (xN 1750 1900 368329 (xN 1750 1750 387181 xE xE) xE))) (xN 1750 3500 125339 (xN 1750 3250 178911 (xN 1750 3200 188007 (xN 1750 2350 311773 xE xE) xE) (xN 1750 3400 148844 (xN 1750 3300 169406 xE xE) xE)) (xN 1900 2350 305093 (xN 1900 2275 313256 (xN 1750 3600 96744 xE xE) xE) (xN 1900 3200 199448 xE xE)))) (xN 2350 3200 214157 (xN 2200 3300 200629 (xN 1900 3600 129110 (xN 1900 3500 149491 (xN 1900 3400 167601 xE xE) xE) (xN 2200 3250 206218 (xN 2200 3200 211667 xE xE) xE)) (xN 2275 3600 168593 (xN 2200 3600 163333 (xN 2200 3400 188979 xE xE) xE) (xN 2350 3150 218729 (xN 2275 4000 107303 xE xE) xE))) (xN 2350 3700 161001 (xN 2350 3400 194705 (xN 2350 3300 204677 (xN 2350 3225 211830 xE xE) xE) (xN 2350 3600 172978 (xN 2350 3500 184170 xE xE) xE)) (xN 2500 3150 218825 (xN 2350 4100 99697 (xN 2350 4000 118019 xE xE) xE) (xN 2500 3200 214899 xE xE))))) (xN 3200 5013 67232 (xN 3000 4000 160860 (xN 2500 3700 169448 (xN 2500 3400 198185 (xN 2500 3300 206753 (xN 2500 3250 210876 xE xE) xE) (xN 2500 3600 179599 (xN 2500 3500 189153 xE xE) xE)) (xN 3000 3300 203488 (xN 2500 4100 120016 (xN 2500 4000 134148 xE xE) xE) (xN 3000 3400 198506 (xN 3000 3350 201040 xE xE) xE))) (xN 3200 3400 195073 (xN 3150 4100 157486 (xN 3150 3300 200180 (xN 3000 4100 153069 xE xE) xE) (xN 3200 3350 197020 (xN 3200 3300 198879 xE xE) xE)) (xN 3200 4000 164922 (xN 3200 3700 181590 (xN 3200 3600 186428 xE xE) xE) (xN 3200 4100 158590 xE xE)))) (xN 3350 5013 86565 (xN 3300 4000 166015 (xN 3300 3300 195995 (xN 3250 5013 74643 (xN 3225 5013 71089 xE xE) xE) (xN 3300 3600 185213 (xN 3300 3400 192749 xE xE) xE)) (xN 3350 3350 192976 (xN 3300 5013 81005 (xN 3300 4100 160312 xE xE) xE) (xN 3350 3600 184449 xE xE))) (xN 3600 5013 106552 (xN 3400 3700 179840 (xN 3400 3600 183586 (xN 3400 3400 190050 xE xE) xE) (xN 3500 5013 99803 (xN 3400 5013 91483 xE xE) xE)) (xN 4000 5013 123352 (xN 3800 5013 116621 (xN 3700 5013 112080 xE xE) xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT074_valid : tableOK pieceT074 = true := by decide +kernel
def pieceTree074 : FiniteTree := yS 5 3300 (yS 1 1900 (yS 0 1750 (yS 7 4000 (yS 1 1750 (yS 6 3600 (yS 2 2350 (yV 0 1) (yY 2 4)) (yS 4 3250 (yV 0 4) yC)) (yV 0 4)) (yS 1 1750 (yS 6 3600 (yS 2 2350 (yV 0 1) (yS 3 3150 (yV 0 4) (yS 7 4100 (yY 2 4) (yS 6 3500 (yY 1 4) (yS 3 3225 (yV 0 4) yC))))) (yS 4 3250 (yV 0 4) yC)) (yV 0 4))) (yV 0 4)) (yV 0 4)) (yS 1 1900 (yS 6 3600 (yS 7 4000 (yS 0 1750 (yS 3 3200 (yS 2 2350 (yS 1 1750 (yV 0 1) (yS 2 2275 (yY 0 1) (yY 2 4))) (yY 2 4)) (yS 4 3300 (yS 2 2350 (yS 2 2275 (yY 0 1) (yY 2 4)) (yY 2 4)) yC)) (yV 0 5)) (yS 0 1750 (yS 3 3200 (yS 6 3500 (yY 0 5) (yS 2 2350 (yS 1 1750 (yV 0 1) (yS 7 4100 (yS 4 3300 (yY 0 3) yC) yC)) (yS 1 1750 (yS 7 4100 (yS 5 3350 (yY 2 4) yC) yC) (yY 1 4)))) (yS 3 3300 (yS 2 2350 (yS 6 3500 (yS 1 1750 (yV 0 1) (yV 1 4)) yC) (yS 6 3500 (yS 1 1750 (yS 4 3300 (yV 0 5) yC) (yV 1 4)) yC)) yC)) (yV 0 5))) (yS 7 4000 (yS 3 3200 (yS 2 2350 (yS 0 1750 (yS 1 1750 (yV 0 1) (yS 4 3300 (yY 0 3) yC)) (yY 0 3)) (yS 6 3700 (yY 2 4) yC)) yC) yC)) (yS 6 3600 (yV 1 4) (yS 7 4000 (yS 3 3200 (yY 0 4) yC) yC)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree074_ok : check6 pieceT074 pieceB074 pieceTree074 = true := by decide +kernel
theorem pieceQ074 : NoBox pieceB074 := check6_sound pieceT074 pieceTree074 pieceT074_valid pieceB074 pieceTree074_ok
def pieceB075 : Box := packedBox #[1600,1600,2500,3000,3200,3200,3400,3800] #[1900,2200,2800,3400,3400,3400,3800,4216]
def pieceT075: TickTable := xN 3000 3400 198506 (xN 2500 4000 134148 (xN 2500 3300 206753 (xN 1900 3600 129110 (xN 1900 3300 184119 (xN 1600 3300 147255 xE xE) xE) (xN 2200 3600 163333 (xN 2200 3300 200629 xE xE) xE)) (xN 2500 3600 179599 (xN 2500 3500 189153 (xN 2500 3400 198185 xE xE) xE) (xN 2500 3800 158596 xE xE))) (xN 2800 3600 186428 (xN 2800 3300 206376 (xN 2500 4216 101146 (xN 2500 4100 120016 xE xE) xE) (xN 2800 3500 193461 (xN 2800 3400 200103 xE xE) xE)) (xN 2800 4100 144009 (xN 2800 4000 153668 (xN 2800 3800 171071 xE xE) xE) (xN 2800 4216 131792 xE xE)))) (xN 3400 3400 190050 (xN 3200 3600 186428 (xN 3000 4216 143326 (xN 3000 4100 153069 (xN 3000 4000 160860 xE xE) xE) (xN 3200 3500 190922 (xN 3200 3400 195073 xE xE) xE)) (xN 3200 5013 67232 (xN 3200 4100 158590 (xN 3200 3800 176401 xE xE) xE) (xN 3300 5013 81005 xE xE))) (xN 3400 4216 155042 (xN 3400 3800 175757 (xN 3400 3600 183586 (xN 3400 3500 186992 xE xE) xE) (xN 3400 4000 166569 xE xE)) (xN 4000 5013 123352 (xN 3600 5013 106552 (xN 3500 5013 99803 xE xE) xE) (xN 4100 5013 125753 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT075_valid : tableOK pieceT075 = true := by decide +kernel
def pieceTree075 : FiniteTree := yS 5 3300 (yV 0 4) (yS 1 1900 (yS 7 4000 (yY 2 4) (yS 6 3600 (yS 6 3500 (yY 2 4) (yS 3 3200 (yS 7 4100 (yY 2 4) yC) yC)) yC)) (yS 6 3600 (yV 1 4) (yS 7 4000 (yY 2 4) yC)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree075_ok : check6 pieceT075 pieceB075 pieceTree075 = true := by decide +kernel
theorem pieceQ075 : NoBox pieceB075 := check6_sound pieceT075 pieceTree075 pieceT075_valid pieceB075 pieceTree075_ok
def pieceB076 : Box := packedBox #[1900,1900,2200,3000,3200,3200,3400,3800] #[2200,2200,2800,3400,3400,3400,3800,4216]
def pieceT076: TickTable := xN 2200 3400 188979 (xN 1900 3400 167601 xE xE) (xN 2800 3400 200103 xE xE)
set_option maxRecDepth 60000 in
theorem pieceT076_valid : tableOK pieceT076 = true := by decide +kernel
def pieceTree076 : FiniteTree := yV 0 4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree076_ok : check6 pieceT076 pieceB076 pieceTree076 = true := by decide +kernel
theorem pieceQ076 : NoBox pieceB076 := check6_sound pieceT076 pieceTree076 pieceT076_valid pieceB076 pieceTree076_ok
def pieceB077 : Box := packedBox #[1000,1000,2200,2600,2600,2600,3800,3800] #[1300,1300,2800,3400,3400,3400,4216,4216]
def pieceT077: TickTable := xE
set_option maxRecDepth 60000 in
theorem pieceT077_valid : tableOK pieceT077 = true := by decide +kernel
def pieceTree077 : FiniteTree := yR
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree077_ok : check6 pieceT077 pieceB077 pieceTree077 = true := by decide +kernel
theorem pieceQ077 : NoBox pieceB077 := check6_sound pieceT077 pieceTree077 pieceT077_valid pieceB077 pieceTree077_ok
def pieceB078 : Box := packedBox #[1000,1300,2200,2600,2600,2600,3800,3800] #[1600,1600,2800,3000,3000,3000,4216,4216]
def pieceT078: TickTable := xN 2600 3000 228195 (xN 1600 3000 211374 (xN 1300 3000 171896 xE xE) (xN 2200 3000 232231 xE xE)) (xN 3000 3000 216345 (xN 2800 3000 223090 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT078_valid : tableOK pieceT078 = true := by decide +kernel
def pieceTree078 : FiniteTree := yV 1 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree078_ok : check6 pieceT078 pieceB078 pieceTree078 = true := by decide +kernel
theorem pieceQ078 : NoBox pieceB078 := check6_sound pieceT078 pieceTree078 pieceT078_valid pieceB078 pieceTree078_ok
def pieceB079 : Box := packedBox #[1000,1300,2200,2600,2600,3000,3800,3800] #[1600,1600,2800,3000,3000,3400,4000,4216]
def pieceT079: TickTable := xN 2500 3200 214899 (xN 1450 2650 267625 (xN 1300 1450 517155 (xN 1150 2650 247389 (xN 1000 2800 167769 (xN 1000 2500 274765 (xN 1000 1600 543350 xE xE) xE) (xN 1150 1600 509832 (xN 1150 1525 531521 xE xE) xE)) (xN 1225 1600 494814 (xN 1150 3000 131156 (xN 1150 2800 203965 xE xE) xE) (xN 1225 2650 254662 xE xE))) (xN 1300 2800 225386 (xN 1300 2500 292706 (xN 1300 1600 480650 (xN 1300 1525 498467 xE xE) xE) (xN 1300 2650 260253 xE xE)) (xN 1375 3000 185335 (xN 1375 2800 232812 (xN 1300 3000 171896 xE xE) xE) (xN 1450 1450 484254 xE xE)))) (xN 1600 1600 429714 (xN 1475 3200 149662 (xN 1450 3100 171769 (xN 1450 3000 195976 (xN 1450 2800 238663 xE xE) xE) (xN 1475 3000 199028 xE xE)) (xN 1525 3000 204505 (xN 1525 2800 243235 (xN 1525 2650 269835 xE xE) xE) (xN 1525 3200 159125 xE xE))) (xN 1600 3100 191967 (xN 1600 2800 246750 (xN 1600 2650 271267 (xN 1600 2500 294664 xE xE) xE) (xN 1600 3000 211374 xE xE)) (xN 2500 2800 243812 (xN 2200 2800 251149 (xN 1600 3200 170851 xE xE) xE) (xN 2500 3000 230052 xE xE))))) (xN 2800 3900 162657 (xN 2650 3900 156144 (xN 2600 3200 214581 (xN 2500 4000 134148 (xN 2500 3975 137450 (xN 2500 3900 146899 xE xE) xE) (xN 2600 3000 228195 xE xE)) (xN 2650 3000 227085 (xN 2650 2800 238597 (xN 2600 4000 142154 xE xE) xE) (xN 2650 3200 214205 xE xE))) (xN 2800 2800 232497 (xN 2650 4050 139898 (xN 2650 4000 145533 (xN 2650 3975 148264 xE xE) xE) (xN 2650 4100 134009 xE xE)) (xN 2800 3300 206376 (xN 2800 3200 212294 (xN 2800 3000 223090 xE xE) xE) (xN 2800 3400 200103 xE xE)))) (xN 3000 3975 162728 (xN 3000 3000 216345 (xN 2800 4050 148929 (xN 2800 4000 153668 (xN 2800 3975 155974 xE xE) xE) (xN 2800 4100 144009 xE xE)) (xN 3000 3400 198506 (xN 3000 3300 203488 (xN 3000 3200 208124 xE xE) xE) (xN 3000 3900 168155 xE xE))) (xN 3900 5013 120338 (xN 3300 5013 81005 (xN 3200 5013 67232 (xN 3000 4000 160860 xE xE) xE) (xN 3800 5013 116621 xE xE)) (xN 4050 5013 124624 (xN 4000 5013 123352 (xN 3975 5013 122659 xE xE) xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT079_valid : tableOK pieceT079 = true := by decide +kernel
def pieceTree079 : FiniteTree := yS 4 2800 (yV 0 3) (yS 2 2500 (yS 0 1300 (yY 0 1) (yV 0 1)) (yS 6 3900 (yS 0 1300 (yS 0 1150 yR (yS 7 4000 (yS 2 2650 (yS 5 3200 (yY 2 4) (yS 1 1450 yR (yS 3 2800 (yY 0 3) (yS 5 3300 (yV 2 4) yC)))) (yV 2 4)) (yS 1 1450 yR (yS 5 3200 (yS 1 1525 (yS 3 2800 (yY 0 3) (yS 2 2650 (yY 0 1) (yS 7 4100 (yV 2 4) (yS 1 1475 yR (yY 1 3))))) (yY 1 3)) (yS 3 2800 (yY 0 3) (yS 2 2650 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 7 4100 (yS 5 3300 (yV 2 4) yC) yC))))))) (yS 3 2800 (yV 0 3) (yS 7 4000 (yS 2 2650 (yY 0 3) (yV 2 4)) (yS 0 1450 (yS 5 3200 (yS 1 1450 (yS 2 2650 (yV 0 1) (yS 0 1375 yR (yY 0 3))) (yY 0 3)) (yS 1 1450 (yS 2 2650 (yV 0 1) (yS 0 1375 yR (yY 0 3))) (yY 0 3))) (yV 0 3))))) (yS 0 1300 (yS 7 4050 (yS 5 3200 (yS 0 1150 yR (yS 3 2800 (yS 1 1450 yR (yY 0 3)) (yS 7 3975 (yV 2 4) (yS 2 2650 (yS 1 1450 yR (yS 5 3100 (yV 1 3) (yS 0 1225 (yY 0 1) (yY 0 1)))) (yV 2 4))))) (yS 0 1150 yR (yS 3 2800 (yS 1 1450 yR (yY 0 3)) (yS 1 1450 yR (yS 2 2650 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 7 3975 (yV 2 4) yC)))))) yC) (yS 3 2800 (yV 0 3) (yS 5 3200 (yS 7 4050 (yS 2 2650 (yY 0 3) (yV 2 4)) yC) (yS 7 4050 (yS 2 2650 (yY 0 3) (yS 7 3975 (yV 2 4) yC)) yC))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree079_ok : check6 pieceT079 pieceB079 pieceTree079 = true := by decide +kernel
theorem pieceQ079 : NoBox pieceB079 := check6_sound pieceT079 pieceTree079 pieceT079_valid pieceB079 pieceTree079_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB080 : Box := packedBox #[1000,1300,2200,2600,3000,3000,3800,3800] #[1600,1600,2500,3400,3400,3400,4000,4216]
def pieceT080: TickTable := xN 1300 2500 292706 (xN 1000 2500 274765 (xN 1000 1600 543350 xE xE) (xN 1300 1600 480650 xE xE)) (xN 1600 2500 294664 (xN 1600 1600 429714 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT080_valid : tableOK pieceT080 = true := by decide +kernel
def pieceTree080 : FiniteTree := yS 3 3000 (yS 0 1300 (yY 0 1) (yV 0 1)) (yS 0 1300 (yY 0 1) (yV 0 1))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree080_ok : check6 pieceT080 pieceB080 pieceTree080 = true := by decide +kernel
theorem pieceQ080 : NoBox pieceB080 := check6_sound pieceT080 pieceTree080 pieceT080_valid pieceB080 pieceTree080_ok
def pieceB081 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3800,3800] #[1150,1600,2800,3000,3400,3400,3900,4216]
def pieceT081: TickTable := xE
set_option maxRecDepth 60000 in
theorem pieceT081_valid : tableOK pieceT081 = true := by decide +kernel
def pieceTree081 : FiniteTree := yR
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree081_ok : check6 pieceT081 pieceB081 pieceTree081 = true := by decide +kernel
theorem pieceQ081 : NoBox pieceB081 := check6_sound pieceT081 pieceTree081 pieceT081_valid pieceB081 pieceTree081_ok
def pieceB082 : Box := packedBox #[1150,1300,2500,2600,3000,3000,3800,3800] #[1300,1600,2800,3000,3400,3400,3900,4000]
def pieceT082: TickTable := xN 2650 3400 199878 (xN 1450 2650 267625 (xN 1225 2650 254662 (xN 1150 2650 247389 (xN 1150 1600 509832 xE xE) (xN 1225 1600 494814 xE xE)) (xN 1300 2650 260253 (xN 1300 1600 480650 xE xE) xE)) (xN 2500 4000 134148 (xN 2500 3900 146899 (xN 1600 2650 271267 xE xE) xE) (xN 2600 4000 142154 (xN 2600 3200 214581 xE xE) xE))) (xN 3000 3900 168155 (xN 2800 4000 153668 (xN 2650 4000 145533 (xN 2650 3900 156144 xE xE) (xN 2800 3900 162657 xE xE)) (xN 3000 3400 198506 (xN 3000 3200 208124 xE xE) xE)) (xN 3200 3900 170851 (xN 3200 3200 202331 (xN 3000 4000 160860 xE xE) xE) (xN 3400 3900 171335 (xN 3400 3400 190050 xE xE) xE)))
set_option maxRecDepth 60000 in
theorem pieceT082_valid : tableOK pieceT082 = true := by decide +kernel
def pieceTree082 : FiniteTree := yS 2 2650 (yS 5 3200 (yY 2 4) (yS 1 1450 yR (yS 4 3200 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 0 1225 (yY 0 1) (yY 0 1))))) (yY 2 4)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree082_ok : check6 pieceT082 pieceB082 pieceTree082 = true := by decide +kernel
theorem pieceQ082 : NoBox pieceB082 := check6_sound pieceT082 pieceTree082 pieceT082_valid pieceB082 pieceTree082_ok
def pieceB083 : Box := packedBox #[1150,1300,2500,2600,3000,3000,3800,4000] #[1300,1450,2800,3000,3200,3200,3900,4216]
def pieceT083: TickTable := xE
set_option maxRecDepth 60000 in
theorem pieceT083_valid : tableOK pieceT083 = true := by decide +kernel
def pieceTree083 : FiniteTree := yR
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree083_ok : check6 pieceT083 pieceB083 pieceTree083 = true := by decide +kernel
theorem pieceQ083 : NoBox pieceB083 := check6_sound pieceT083 pieceTree083 pieceT083_valid pieceB083 pieceTree083_ok
def pieceB084 : Box := packedBox #[1150,1450,2500,2600,3000,3000,3800,4000] #[1300,1600,2800,2800,3100,3100,3900,4216]
def pieceT084: TickTable := xN 2600 2800 240438 (xN 1600 3100 191967 (xN 1450 3100 171769 xE xE) (xN 2500 3100 222658 xE xE)) (xN 2800 3100 217864 (xN 2800 2800 232497 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT084_valid : tableOK pieceT084 = true := by decide +kernel
def pieceTree084 : FiniteTree := yV 1 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree084_ok : check6 pieceT084 pieceB084 pieceTree084 = true := by decide +kernel
theorem pieceQ084 : NoBox pieceB084 := check6_sound pieceT084 pieceTree084 pieceT084_valid pieceB084 pieceTree084_ok
def pieceB085 : Box := packedBox #[1150,1450,2500,2600,3000,3100,3800,4000] #[1300,1600,2650,2800,3200,3200,3900,4216]
def pieceT085: TickTable := xN 1300 1600 480650 (xN 1225 1600 494814 (xN 1150 2650 247389 (xN 1150 1600 509832 xE xE) xE) (xN 1225 2650 254662 xE xE)) (xN 1450 2650 267625 (xN 1300 2650 260253 xE xE) (xN 1600 2650 271267 xE xE))
set_option maxRecDepth 60000 in
theorem pieceT085_valid : tableOK pieceT085 = true := by decide +kernel
def pieceTree085 : FiniteTree := yS 0 1225 (yY 0 1) (yY 0 1)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree085_ok : check6 pieceT085 pieceB085 pieceTree085 = true := by decide +kernel
theorem pieceQ085 : NoBox pieceB085 := check6_sound pieceT085 pieceTree085 pieceT085_valid pieceB085 pieceTree085_ok
def pieceB086 : Box := packedBox #[1150,1450,2650,2650,3000,3100,3800,4000] #[1300,1600,2800,2800,3200,3200,3900,4100]
def pieceT086: TickTable := xN 2800 4100 144009 (xN 2650 4100 134009 (xN 2650 3900 156144 (xN 2650 3200 214205 xE xE) xE) (xN 2800 3900 162657 (xN 2800 3200 212294 xE xE) xE)) (xN 3200 3200 202331 (xN 3000 3900 168155 (xN 3000 3200 208124 xE xE) xE) (xN 3200 3900 170851 xE xE))
set_option maxRecDepth 60000 in
theorem pieceT086_valid : tableOK pieceT086 = true := by decide +kernel
def pieceTree086 : FiniteTree := yY 2 4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree086_ok : check6 pieceT086 pieceB086 pieceTree086 = true := by decide +kernel
theorem pieceQ086 : NoBox pieceB086 := check6_sound pieceT086 pieceTree086 pieceT086_valid pieceB086 pieceTree086_ok
def pieceB087 : Box := packedBox #[1150,1450,2650,2650,3000,3100,3800,4100] #[1300,1600,2800,2800,3200,3200,3900,4216]
def pieceT087: TickTable := xN 2650 3200 214205 (xN 1525 2675 265508 (xN 1250 3150 100595 (xN 1225 3150 88198 (xN 1225 2675 248480 (xN 1175 2675 243398 (xN 1175 1600 504719 xE xE) (xN 1225 1600 494814 xE xE)) (xN 1225 2725 235827 (xN 1225 2700 242205 xE xE) (xN 1225 3100 114294 xE xE))) (xN 1250 2675 250714 (xN 1225 3200 50733 (xN 1225 3175 71880 xE xE) (xN 1250 1600 490007 xE xE)) (xN 1250 2750 232231 (xN 1250 2700 244649 xE xE) xE))) (xN 1300 3175 109582 (xN 1300 2725 243205 (xN 1275 3200 85759 (xN 1250 3200 70875 xE xE) (xN 1300 2675 254644 xE xE)) (xN 1300 3100 139339 (xN 1300 2750 237361 xE xE) (xN 1300 3150 120248 xE xE))) (xN 1450 3100 171769 (xN 1450 2725 253385 (xN 1300 3200 97845 xE xE) (xN 1450 2800 238663 xE xE)) (xN 1450 3200 144311 (xN 1450 3150 158550 xE xE) xE)))) (xN 1600 2700 263241 (xN 1550 2675 266180 (xN 1525 3100 182961 (xN 1525 2750 252283 (xN 1525 2725 256735 xE xE) (xN 1525 2800 243235 xE xE)) (xN 1525 3175 165354 (xN 1525 3150 171390 xE xE) (xN 1525 3200 159125 xE xE))) (xN 1550 3200 163328 (xN 1550 3150 175063 (xN 1550 2700 261930 xE xE) (xN 1550 3175 169281 xE xE)) (xN 1600 2675 267270 (xN 1575 3200 167227 xE xE) xE))) (xN 1600 3200 170851 (xN 1600 3100 191967 (xN 1600 2750 255075 (xN 1600 2725 259176 xE xE) (xN 1600 2800 246750 xE xE)) (xN 1600 3175 176325 (xN 1600 3150 181661 xE xE) xE)) (xN 2650 3100 220819 (xN 2650 2750 241263 (xN 2650 2725 242563 xE xE) (xN 2650 2800 238597 xE xE)) (xN 2650 3175 215891 (xN 2650 3150 217556 xE xE) xE))))) (xN 2750 4216 128040 (xN 2725 2725 239210 (xN 2675 3175 215607 (xN 2650 4175 124623 (xN 2650 3850 161162 (xN 2650 3825 163605 xE xE) (xN 2650 4150 127832 xE xE)) (xN 2650 4216 119164 (xN 2650 4200 121325 xE xE) (xN 2675 2725 241468 xE xE))) (xN 2675 4216 121575 (xN 2675 3825 164659 (xN 2675 3200 213966 xE xE) (xN 2675 4175 126838 xE xE)) (xN 2700 4216 123852 (xN 2700 3200 213694 xE xE) xE))) (xN 2725 3850 164322 (xN 2725 3150 216474 (xN 2725 2800 235653 (xN 2725 2750 238046 xE xE) (xN 2725 3100 219472 xE xE)) (xN 2725 3200 213390 (xN 2725 3175 214943 xE xE) (xN 2725 3825 166578 xE xE))) (xN 2725 4216 126004 (xN 2725 4175 130915 (xN 2725 4150 133815 xE xE) (xN 2725 4200 127945 xE xE)) (xN 2750 4200 129916 (xN 2750 3200 213055 xE xE) xE)))) (xN 3150 3200 203922 (xN 2800 4216 131792 (xN 2800 3200 212294 (xN 2800 3100 217864 (xN 2800 2800 232497 xE xE) (xN 2800 3150 215122 xE xE)) (xN 2800 4150 138890 (xN 2800 3850 166931 xE xE) (xN 2800 4175 136250 xE xE))) (xN 3100 3825 174477 (xN 3000 3850 171633 (xN 3000 3200 208124 xE xE) (xN 3100 3200 205419 xE xE)) (xN 3100 5013 47154 (xN 3100 3850 172946 xE xE) xE))) (xN 3200 3200 202331 (xN 3175 3200 203138 (xN 3150 3850 173379 (xN 3150 3825 174831 xE xE) (xN 3150 5013 58353 xE xE)) (xN 3175 5013 63014 (xN 3175 3825 174956 xE xE) xE)) (xN 3850 5013 118575 (xN 3200 3850 173673 (xN 3200 3825 175048 xE xE) (xN 3825 5013 117623 xE xE)) (xN 4175 5013 127195 (xN 4100 5013 125753 xE xE) xE)))))
set_option maxRecDepth 60000 in
theorem pieceT087_valid : tableOK pieceT087 = true := by decide +kernel
def pieceTree087 : FiniteTree := yS 4 3100 (yS 1 1525 (yS 3 2725 (yS 0 1225 yR (yY 0 3)) (yS 0 1225 yR (yS 2 2725 (yY 0 4) (yS 6 3850 (yY 2 4) yC)))) (yY 1 3)) (yS 6 3850 (yS 3 2725 (yS 7 4150 (yY 2 4) (yS 1 1525 (yS 0 1225 yR (yS 5 3150 (yY 0 4) (yS 0 1250 yR (yS 4 3150 (yY 0 4) (yS 0 1275 yR (yY 0 4)))))) (yS 5 3150 (yV 1 3) (yS 0 1225 (yS 0 1175 yR (yS 4 3150 (yS 1 1550 yR (yY 1 3)) (yS 1 1550 yR (yS 3 2675 (yY 0 1) (yS 1 1575 yR (yV 1 3)))))) (yS 4 3150 (yY 0 4) (yS 3 2675 (yV 0 2) (yS 7 4175 (yY 2 4) (yS 2 2675 (yV 0 2) (yS 0 1250 (yS 1 1550 yR (yS 6 3825 (yS 5 3175 (yV 1 3) (yS 4 3175 (yY 1 3) (yS 3 2700 (yV 0 2) (yY 2 4)))) yC)) (yY 0 4)))))))))) (yS 7 4150 (yY 2 4) (yS 2 2725 (yS 7 4175 (yY 2 4) (yS 1 1525 (yS 0 1225 yR (yS 5 3150 (yY 0 4) (yS 0 1250 yR (yS 4 3150 (yY 0 4) (yS 0 1275 yR (yY 0 4)))))) (yS 5 3150 (yV 1 3) (yS 0 1225 (yS 0 1175 yR (yS 4 3150 (yS 1 1550 yR (yY 1 3)) (yS 1 1550 yR (yS 3 2750 (yS 2 2675 (yY 0 1) (yS 6 3825 (yY 2 4) yC)) (yS 6 3825 (yY 2 4) yC))))) (yS 5 3175 (yY 0 4) (yS 4 3150 (yS 6 3825 (yS 3 2750 (yY 0 4) (yY 2 4)) yC) (yS 6 3825 (yS 3 2750 (yS 7 4200 (yY 2 4) (yS 2 2675 (yS 0 1250 (yY 0 1) (yY 0 2)) (yY 2 4))) (yY 2 4)) yC))))))) (yY 2 4)))) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree087_ok : check6 pieceT087 pieceB087 pieceTree087 = true := by decide +kernel
theorem pieceQ087 : NoBox pieceB087 := check6_sound pieceT087 pieceTree087 pieceT087_valid pieceB087 pieceTree087_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB088 : Box := packedBox #[1150,1450,2500,2800,3000,3000,3800,4000] #[1300,1600,2800,3000,3200,3200,3900,4216]
def pieceT088: TickTable := xN 2800 3000 223090 (xN 1600 3150 181661 (xN 1300 2650 260253 (xN 1225 1600 494814 (xN 1150 2675 240516 (xN 1150 2650 247389 (xN 1150 1600 509832 xE xE) xE) (xN 1225 1525 514450 xE xE)) (xN 1300 1525 498467 (xN 1225 2675 248480 (xN 1225 2650 254662 xE xE) xE) (xN 1300 1600 480650 xE xE))) (xN 1525 2675 265508 (xN 1450 2675 262926 (xN 1450 2650 267625 (xN 1300 2675 254644 xE xE) xE) (xN 1450 3100 171769 xE xE)) (xN 1600 2675 267270 (xN 1600 2650 271267 (xN 1525 3150 171390 xE xE) xE) (xN 1600 3100 191967 xE xE)))) (xN 2650 4216 119164 (xN 2650 3825 163605 (xN 2650 3100 220819 (xN 2650 2900 233011 (xN 2500 3100 222658 xE xE) xE) (xN 2650 3150 217556 xE xE)) (xN 2650 4100 134009 (xN 2650 3900 156144 (xN 2650 3850 161162 xE xE) xE) (xN 2650 4150 127832 xE xE))) (xN 2725 3825 166578 (xN 2725 2900 230603 (xN 2675 4216 121575 (xN 2675 3850 162281 xE xE) xE) (xN 2725 3150 216474 xE xE)) (xN 2725 4216 126004 (xN 2725 3900 159696 (xN 2725 3850 164322 xE xE) xE) (xN 2800 2900 227970 xE xE))))) (xN 3000 3900 168155 (xN 2850 4216 135158 (xN 2800 3900 162657 (xN 2800 3200 212294 (xN 2800 3150 215122 (xN 2800 3100 217864 xE xE) xE) (xN 2800 3850 166931 xE xE)) (xN 2800 4216 131792 (xN 2800 4150 138890 (xN 2800 4100 144009 xE xE) xE) (xN 2850 3200 211416 xE xE))) (xN 2900 4216 138181 (xN 2900 3150 212927 (xN 2900 3100 215342 (xN 2900 2900 224124 xE xE) xE) (xN 2900 3200 210426 xE xE)) (xN 3000 3200 208124 (xN 3000 3100 212413 (xN 3000 3000 216345 xE xE) xE) (xN 3000 3850 171633 xE xE)))) (xN 3150 3825 174831 (xN 3100 3200 205419 (xN 3000 4216 143326 (xN 3000 4150 148969 (xN 3000 4100 153069 xE xE) xE) (xN 3100 3100 209099 xE xE)) (xN 3100 5013 47154 (xN 3100 3900 169811 (xN 3100 3850 172946 xE xE) xE) (xN 3150 3200 203922 xE xE))) (xN 3200 3850 173673 (xN 3200 3200 202331 (xN 3150 5013 58353 (xN 3150 3850 173379 xE xE) xE) (xN 3200 3825 175048 xE xE)) (xN 3850 5013 118575 (xN 3825 5013 117623 (xN 3200 3900 170851 xE xE) xE) (xN 4150 5013 126746 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT088_valid : tableOK pieceT088 = true := by decide +kernel
def pieceTree088 : FiniteTree := yS 5 3100 (yS 2 2650 (yV 1 3) (yS 3 2900 (yV 1 3) (yY 2 4))) (yS 2 2650 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 7 4100 (yY 2 4) (yS 4 3100 (yS 7 4150 (yY 2 4) (yS 3 2900 (yS 6 3850 (yS 2 2725 (yS 3 2850 (yY 2 4) (yY 2 4)) (yY 2 4)) yC) (yS 6 3850 (yY 2 4) yC))) (yS 7 4150 (yY 2 4) (yS 3 2900 (yS 2 2725 (yS 1 1525 (yS 0 1225 yR (yS 6 3850 (yS 2 2675 (yY 0 1) (yY 2 4)) yC)) (yS 5 3150 (yY 1 3) (yS 0 1225 (yS 6 3850 (yS 4 3150 (yS 3 2850 (yY 2 4) (yY 2 4)) (yS 2 2675 (yY 0 1) (yY 2 4))) yC) (yS 6 3850 (yS 4 3150 (yS 3 2850 (yY 2 4) (yY 2 4)) (yS 6 3825 (yY 2 4) yC)) yC)))) (yY 2 4)) (yS 6 3850 (yY 2 4) yC))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree088_ok : check6 pieceT088 pieceB088 pieceTree088 = true := by decide +kernel
theorem pieceQ088 : NoBox pieceB088 := check6_sound pieceT088 pieceTree088 pieceT088_valid pieceB088 pieceTree088_ok
def pieceB089 : Box := packedBox #[1150,1300,2500,2600,3000,3200,3800,4000] #[1300,1600,2800,3000,3200,3400,3900,4216]
def pieceT089: TickTable := xN 2800 3900 162657 (xN 1450 2650 267625 (xN 1225 2650 254662 (xN 1150 2650 247389 (xN 1150 1600 509832 xE xE) (xN 1225 1600 494814 xE xE)) (xN 1300 2650 260253 (xN 1300 1600 480650 xE xE) xE)) (xN 2650 4050 139898 (xN 2650 3300 207231 (xN 1600 2650 271267 xE xE) (xN 2650 3900 156144 xE xE)) (xN 2800 3300 206376 (xN 2650 4100 134009 xE xE) xE))) (xN 3200 3900 170851 (xN 3000 3900 168155 (xN 2800 4100 144009 (xN 2800 4050 148929 xE xE) (xN 3000 3300 203488 xE xE)) (xN 3200 3300 198879 (xN 3000 4100 153069 xE xE) xE)) (xN 4000 5013 123352 (xN 3300 5013 81005 (xN 3200 5013 67232 xE xE) (xN 3800 5013 116621 xE xE)) (xN 4100 5013 125753 (xN 4050 5013 124624 xE xE) xE)))
set_option maxRecDepth 60000 in
theorem pieceT089_valid : tableOK pieceT089 = true := by decide +kernel
def pieceTree089 : FiniteTree := yS 1 1450 yR (yS 3 2800 (yS 7 4100 (yS 2 2650 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 7 4050 (yS 5 3300 (yY 2 4) yC) yC)) yC) (yS 7 4100 (yS 2 2650 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 5 3300 (yY 2 4) yC)) yC))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree089_ok : check6 pieceT089 pieceB089 pieceTree089 = true := by decide +kernel
theorem pieceQ089 : NoBox pieceB089 := check6_sound pieceT089 pieceTree089 pieceT089_valid pieceB089 pieceTree089_ok
def pieceB090 : Box := packedBox #[1150,1300,2500,2600,3200,3200,3800,4000] #[1300,1600,2800,3000,3400,3400,3900,4216]
def pieceT090: TickTable := xN 3800 5013 116621 (xN 3200 5013 67232 xE xE) (xN 4000 5013 123352 xE xE)
set_option maxRecDepth 60000 in
theorem pieceT090_valid : tableOK pieceT090 = true := by decide +kernel
def pieceTree090 : FiniteTree := yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree090_ok : check6 pieceT090 pieceB090 pieceTree090 = true := by decide +kernel
theorem pieceQ090 : NoBox pieceB090 := check6_sound pieceT090 pieceTree090 pieceT090_valid pieceB090 pieceTree090_ok
def pieceB091 : Box := packedBox #[1300,1300,2500,2600,3000,3000,3800,3800] #[1600,1600,2800,3000,3400,3400,3900,4000]
def pieceT091: TickTable := xN 2800 3300 206376 (xN 2600 3200 214581 (xN 1450 2700 258180 (xN 1300 2700 248963 (xN 1300 2650 260253 (xN 1300 1450 517155 xE xE) xE) (xN 1450 2650 267625 (xN 1450 1450 484254 xE xE) xE)) (xN 1600 2800 246750 (xN 1600 2650 271267 (xN 1450 2800 238663 xE xE) xE) (xN 2500 4000 134148 (xN 2500 3900 146899 xE xE) xE))) (xN 2650 3900 156144 (xN 2600 3900 153407 (xN 2600 3400 199490 (xN 2600 3250 210953 xE xE) xE) (xN 2650 3400 199878 (xN 2600 4000 142154 xE xE) xE)) (xN 2700 4000 148555 (xN 2700 3300 207083 (xN 2650 4000 145533 xE xE) xE) (xN 2800 3250 209379 xE xE)))) (xN 3200 3400 195073 (xN 3000 3400 198506 (xN 3000 3200 208124 (xN 2800 4000 153668 (xN 2800 3900 162657 xE xE) xE) (xN 3000 3300 203488 (xN 3000 3250 205849 xE xE) xE)) (xN 3200 3200 202331 (xN 3000 4000 160860 (xN 3000 3900 168155 xE xE) xE) (xN 3200 3300 198879 (xN 3200 3250 200650 xE xE) xE))) (xN 3300 5013 81005 (xN 3250 5013 74643 (xN 3200 5013 67232 (xN 3200 3900 170851 xE xE) xE) (xN 3300 3900 171342 (xN 3300 3300 195995 xE xE) xE)) (xN 3800 5013 116621 (xN 3400 3900 171335 (xN 3400 3400 190050 xE xE) xE) (xN 3900 5013 120338 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT091_valid : tableOK pieceT091 = true := by decide +kernel
def pieceTree091 : FiniteTree := yS 5 3200 (yY 2 4) (yS 7 3900 (yY 2 4) (yS 4 3200 (yS 5 3300 (yS 3 2800 (yS 5 3250 (yY 2 4) yC) (yY 2 4)) yC) (yS 2 2650 (yS 3 2800 (yS 0 1450 (yS 1 1450 (yV 0 1) (yS 3 2700 (yV 0 2) (yS 5 3300 (yY 2 4) yC))) (yV 0 2)) (yS 5 3300 (yY 2 4) yC)) (yY 2 4))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree091_ok : check6 pieceT091 pieceB091 pieceTree091 = true := by decide +kernel
theorem pieceQ091 : NoBox pieceB091 := check6_sound pieceT091 pieceTree091 pieceT091_valid pieceB091 pieceTree091_ok
def pieceB092 : Box := packedBox #[1300,1300,2500,2600,3000,3000,3800,4000] #[1600,1600,2800,3000,3400,3400,3900,4216]
def pieceT092: TickTable := xN 2650 4050 139898 (xN 1525 2650 269835 (xN 1375 3100 157649 (xN 1300 2900 199998 (xN 1300 2575 276707 (xN 1300 1525 498467 (xN 1300 1450 517155 xE xE) (xN 1300 1600 480650 xE xE)) (xN 1300 2700 248963 (xN 1300 2650 260253 xE xE) (xN 1300 2800 225386 xE xE))) (xN 1375 2650 264492 (xN 1300 3200 97845 (xN 1300 3100 139339 xE xE) (xN 1375 1525 483361 xE xE)) (xN 1375 2900 210055 (xN 1375 2800 232812 xE xE) xE))) (xN 1450 2700 258180 (xN 1450 1600 454261 (xN 1450 1450 484254 (xN 1375 3200 124953 xE xE) (xN 1450 1525 468965 xE xE)) (xN 1450 2650 267625 (xN 1450 2575 281478 xE xE) xE)) (xN 1450 3100 171769 (xN 1450 2900 218063 (xN 1450 2800 238663 xE xE) (xN 1450 3000 195976 xE xE)) (xN 1450 3300 111144 (xN 1450 3200 144311 xE xE) xE)))) (xN 2500 3100 222658 (xN 1600 3100 191967 (xN 1600 2650 271267 (xN 1525 3200 159125 (xN 1525 3000 204505 xE xE) (xN 1600 2575 283079 xE xE)) (xN 1600 2900 229533 (xN 1600 2800 246750 xE xE) (xN 1600 3000 211374 xE xE))) (xN 2500 2800 243812 (xN 1600 3300 147255 (xN 1600 3200 170851 xE xE) (xN 2500 2650 253265 xE xE)) (xN 2500 3000 230052 (xN 2500 2900 237100 xE xE) xE))) (xN 2650 2900 233011 (xN 2575 4100 127615 (xN 2575 3850 157374 (xN 2500 3200 214899 xE xE) (xN 2575 3900 151916 xE xE)) (xN 2650 2800 238597 (xN 2650 2650 246333 xE xE) xE)) (xN 2650 3400 199878 (xN 2650 3100 220819 (xN 2650 3000 227085 xE xE) (xN 2650 3200 214205 xE xE)) (xN 2650 3900 156144 (xN 2650 3850 161162 xE xE) xE))))) (xN 3000 3200 208124 (xN 2800 3250 209379 (xN 2725 3900 159696 (xN 2700 3300 207083 (xN 2650 4150 127832 (xN 2650 4100 134009 xE xE) (xN 2650 4216 119164 xE xE)) (xN 2725 2900 230603 (xN 2700 4100 137714 xE xE) (xN 2725 3200 213390 xE xE))) (xN 2800 3000 223090 (xN 2800 2800 232497 (xN 2725 4216 126004 xE xE) (xN 2800 2900 227970 xE xE)) (xN 2800 3200 212294 (xN 2800 3100 217864 xE xE) xE))) (xN 2800 4150 138890 (xN 2800 3900 162657 (xN 2800 3400 200103 (xN 2800 3300 206376 xE xE) (xN 2800 3850 166931 xE xE)) (xN 2800 4100 144009 (xN 2800 4050 148929 xE xE) xE)) (xN 2900 3300 205164 (xN 2900 3200 210426 (xN 2800 4216 131792 xE xE) (xN 2900 3250 207838 xE xE)) (xN 2900 4216 138181 (xN 2900 4100 149056 xE xE) xE)))) (xN 3200 3250 200650 (xN 3100 3250 203445 (xN 3000 4100 153069 (xN 3000 3400 198506 (xN 3000 3300 203488 xE xE) (xN 3000 3900 168155 xE xE)) (xN 3000 4216 143326 (xN 3000 4150 148969 xE xE) (xN 3100 3200 205419 xE xE))) (xN 3100 3900 169811 (xN 3100 3400 197001 (xN 3100 3300 201384 xE xE) (xN 3100 3850 172946 xE xE)) (xN 3200 3200 202331 (xN 3100 5013 47154 xE xE) xE))) (xN 3300 5013 81005 (xN 3200 3900 170851 (xN 3200 3400 195073 (xN 3200 3300 198879 xE xE) (xN 3200 3850 173673 xE xE)) (xN 3250 5013 74643 (xN 3200 5013 67232 xE xE) xE)) (xN 4050 5013 124624 (xN 3850 5013 118575 (xN 3800 5013 116621 xE xE) (xN 4000 5013 123352 xE xE)) (xN 4150 5013 126746 (xN 4100 5013 125753 xE xE) xE)))))
set_option maxRecDepth 60000 in
theorem pieceT092_valid : tableOK pieceT092 = true := by decide +kernel
def pieceTree092 : FiniteTree := yS 5 3200 (yS 0 1450 (yS 3 2800 (yS 1 1450 (yS 2 2650 (yV 0 1) (yS 0 1375 yR (yY 0 4))) (yY 0 4)) (yS 5 3100 (yV 0 4) (yS 2 2650 (yS 1 1450 (yV 0 1) (yS 7 4100 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 1 1525 (yS 4 3100 (yY 0 4) (yS 0 1375 (yY 0 1) (yY 0 1))) (yY 0 4)))) (yS 7 4100 (yY 2 4) (yS 1 1450 (yS 7 4150 (yY 2 4) (yS 4 3100 (yS 0 1375 yR (yV 0 4)) (yS 0 1375 yR (yS 3 2900 (yY 0 4) (yS 6 3850 (yY 2 4) yC))))) (yS 7 4150 (yY 2 4) (yS 4 3100 (yY 0 4) (yS 0 1375 (yS 3 2900 (yS 2 2725 (yY 0 4) (yY 2 4)) (yS 6 3850 (yY 2 4) yC)) (yY 0 4))))))))) (yV 0 4)) (yS 4 3200 (yS 3 2800 (yS 7 4100 (yS 2 2650 (yS 0 1450 (yS 1 1450 (yV 0 1) (yS 3 2700 (yV 0 2) (yS 5 3300 (yS 4 3100 (yV 0 3) (yS 2 2575 (yY 0 1) (yS 6 3850 (yY 2 4) yC))) yC))) (yV 0 2)) (yS 7 4050 (yS 1 1450 (yS 4 3100 (yY 2 4) (yY 2 4)) (yS 4 3100 (yY 0 3) (yY 2 4))) yC)) yC) (yS 7 4100 (yS 2 2650 (yS 1 1450 (yV 0 1) (yS 0 1450 (yS 5 3300 (yS 4 3100 (yS 3 2900 (yY 0 3) (yS 2 2575 (yY 0 1) (yY 2 4))) (yS 2 2575 (yY 0 1) (yS 3 2900 (yS 5 3250 (yY 2 4) yC) (yY 2 4)))) yC) (yS 5 3300 (yY 0 4) yC))) (yS 5 3300 (yY 2 4) yC)) yC)) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree092_ok : check6 pieceT092 pieceB092 pieceTree092 = true := by decide +kernel
theorem pieceQ092 : NoBox pieceB092 := check6_sound pieceT092 pieceTree092 pieceT092_valid pieceB092 pieceTree092_ok
def pieceB093 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3900,3900] #[1300,1600,2800,3000,3400,3400,4000,4216]
def pieceT093: TickTable := xN 2800 2800 232497 (xN 1600 3100 191967 (xN 1300 1600 480650 (xN 1225 1600 494814 (xN 1150 2650 247389 (xN 1150 1600 509832 xE xE) xE) (xN 1225 2650 254662 xE xE)) (xN 1450 3100 171769 (xN 1450 2650 267625 (xN 1300 2650 260253 xE xE) xE) (xN 1600 2650 271267 xE xE))) (xN 2650 3200 214205 (xN 2600 2800 240438 (xN 2500 3975 137450 (xN 2500 3100 222658 xE xE) xE) (xN 2650 3100 220819 xE xE)) (xN 2650 4000 145533 (xN 2650 3975 148264 (xN 2650 3400 199878 xE xE) xE) (xN 2650 4050 139898 xE xE)))) (xN 3000 4050 157030 (xN 2800 4050 148929 (xN 2800 3975 155974 (xN 2800 3400 200103 (xN 2800 3200 212294 xE xE) xE) (xN 2800 4000 153668 xE xE)) (xN 3000 3975 162728 (xN 3000 3400 198506 (xN 3000 3200 208124 xE xE) xE) (xN 3000 4000 160860 xE xE))) (xN 3200 5013 67232 (xN 3200 3975 166441 (xN 3200 3400 195073 (xN 3200 3200 202331 xE xE) xE) (xN 3200 4000 164922 xE xE)) (xN 3975 5013 122659 (xN 3900 5013 120338 (xN 3300 5013 81005 xE xE) xE) (xN 4050 5013 124624 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT093_valid : tableOK pieceT093 = true := by decide +kernel
def pieceTree093 : FiniteTree := yS 4 3200 (yS 5 3200 (yS 7 4050 (yS 3 2800 (yS 0 1150 yR (yS 2 2650 (yS 1 1450 yR (yS 5 3100 (yV 1 3) (yS 0 1225 (yY 0 1) (yY 0 1)))) (yY 2 4))) (yS 7 3975 (yY 2 4) (yS 2 2650 (yS 0 1150 yR (yS 1 1450 yR (yS 0 1225 (yY 0 1) (yY 0 1)))) (yY 2 4)))) yC) (yS 7 4050 (yS 3 2800 (yS 0 1150 yR (yS 2 2650 (yS 1 1450 yR (yS 5 3300 (yS 0 1225 (yY 0 1) (yY 0 1)) yC)) (yS 7 3975 (yY 2 4) yC))) (yS 0 1150 yR (yS 2 2650 (yS 1 1450 yR (yS 5 3300 (yS 0 1225 (yY 0 1) (yY 0 1)) yC)) (yS 7 3975 (yY 2 4) yC)))) yC)) yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree093_ok : check6 pieceT093 pieceB093 pieceTree093 = true := by decide +kernel
theorem pieceQ093 : NoBox pieceB093 := check6_sound pieceT093 pieceTree093 pieceT093_valid pieceB093 pieceTree093_ok
def pieceB094 : Box := packedBox #[1300,1300,2500,2600,3000,3000,3900,3900] #[1600,1600,2800,3000,3400,3400,4000,4216]
def pieceT094: TickTable := xN 2650 2650 246333 (xN 1450 3300 111144 (xN 1450 1450 484254 (xN 1300 3100 139339 (xN 1300 2575 276707 (xN 1300 1600 480650 (xN 1300 1450 517155 xE xE) xE) (xN 1300 2700 248963 (xN 1300 2650 260253 xE xE) xE)) (xN 1375 2575 279559 (xN 1375 1600 467176 (xN 1300 3200 97845 xE xE) xE) (xN 1375 2800 232812 xE xE))) (xN 1450 2800 238663 (xN 1450 2650 267625 (xN 1450 2575 281478 (xN 1450 1600 454261 xE xE) xE) (xN 1450 2700 258180 xE xE)) (xN 1450 3100 171769 (xN 1450 3000 195976 (xN 1450 2900 218063 xE xE) xE) (xN 1450 3200 144311 xE xE)))) (xN 2500 2900 237100 (xN 1600 3100 191967 (xN 1600 2800 246750 (xN 1600 2650 271267 (xN 1600 2575 283079 xE xE) xE) (xN 1600 3000 211374 (xN 1600 2900 229533 xE xE) xE)) (xN 2500 2650 253265 (xN 1600 3300 147255 (xN 1600 3200 170851 xE xE) xE) (xN 2500 2800 243812 xE xE))) (xN 2575 3000 228705 (xN 2500 3200 214899 (xN 2500 3100 222658 (xN 2500 3000 230052 xE xE) xE) (xN 2500 3975 137450 xE xE)) (xN 2575 4000 140318 (xN 2575 3975 143310 (xN 2575 3100 221888 xE xE) xE) (xN 2575 4050 134123 xE xE))))) (xN 3000 3000 216345 (xN 2700 3975 151132 (xN 2650 3300 207231 (xN 2650 3000 227085 (xN 2650 2900 233011 (xN 2650 2800 238597 xE xE) xE) (xN 2650 3200 214205 (xN 2650 3100 220819 xE xE) xE)) (xN 2650 4050 139898 (xN 2650 4000 145533 (xN 2650 3975 148264 xE xE) xE) (xN 2700 3300 207083 xE xE))) (xN 2800 4000 153668 (xN 2800 3300 206376 (xN 2800 3200 212294 (xN 2800 2800 232497 xE xE) xE) (xN 2800 3975 155974 xE xE)) (xN 2900 3200 210426 (xN 2900 3000 219910 (xN 2800 4050 148929 xE xE) xE) (xN 2900 4050 153461 xE xE)))) (xN 3100 5013 47154 (xN 3000 4050 157030 (xN 3000 3975 162728 (xN 3000 3300 203488 (xN 3000 3200 208124 xE xE) xE) (xN 3000 4000 160860 xE xE)) (xN 3100 3975 164915 (xN 3100 3300 201384 (xN 3100 3200 205419 xE xE) xE) (xN 3100 4000 163230 xE xE))) (xN 3200 5013 67232 (xN 3200 3975 166441 (xN 3200 3300 198879 (xN 3200 3200 202331 xE xE) xE) (xN 3200 4000 164922 xE xE)) (xN 3975 5013 122659 (xN 3900 5013 120338 (xN 3300 5013 81005 xE xE) xE) (xN 4050 5013 124624 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT094_valid : tableOK pieceT094 = true := by decide +kernel
def pieceTree094 : FiniteTree := yS 4 3200 (yS 5 3200 (yS 7 4050 (yS 3 2800 (yS 0 1450 (yS 2 2650 (yS 1 1450 (yV 0 1) (yY 0 4)) (yY 2 4)) (yV 0 4)) (yS 7 3975 (yY 2 4) (yS 2 2650 (yS 0 1450 (yS 1 1450 (yV 0 1) (yS 3 2900 (yY 0 4) (yS 5 3100 (yV 1 3) (yS 2 2575 (yY 0 1) (yS 4 3100 (yY 0 4) (yY 2 4)))))) (yV 0 4)) (yY 2 4)))) yC) (yS 7 4050 (yS 3 2800 (yS 5 3300 (yS 2 2650 (yS 0 1450 (yS 1 1450 (yV 0 1) (yS 3 2700 (yV 0 2) (yS 4 3100 (yV 0 3) (yS 0 1375 (yS 7 3975 (yS 2 2575 (yY 0 1) (yY 2 4)) yC) (yV 0 2))))) (yV 0 2)) (yS 7 3975 (yY 2 4) yC)) yC) (yS 5 3300 (yS 2 2650 (yS 0 1450 (yS 1 1450 (yV 0 1) (yS 2 2575 (yY 0 1) (yS 4 3100 (yS 7 3975 (yV 2 4) yC) (yS 7 3975 (yY 2 4) yC)))) (yY 0 4)) (yS 7 3975 (yV 2 4) yC)) yC)) yC)) yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree094_ok : check6 pieceT094 pieceB094 pieceTree094 = true := by decide +kernel
theorem pieceQ094 : NoBox pieceB094 := check6_sound pieceT094 pieceTree094 pieceT094_valid pieceB094 pieceTree094_ok
def pieceB095 : Box := packedBox #[1000,1300,2500,3000,3000,3000,3800,3800] #[1300,1600,2800,3200,3400,3400,4000,4216]
def pieceT095: TickTable := xN 3000 3850 171633 (xN 2650 3850 161162 (xN 1300 2650 260253 (xN 1225 1600 494814 (xN 1150 2575 267372 (xN 1150 1600 509832 xE xE) (xN 1150 2650 247389 xE xE)) (xN 1300 1600 480650 (xN 1225 2650 254662 xE xE) (xN 1300 2575 276707 xE xE))) (xN 2500 3900 146899 (xN 1600 2575 283079 (xN 1450 2650 267625 xE xE) (xN 1600 2650 271267 xE xE)) (xN 2500 4000 134148 (xN 2500 3950 140672 xE xE) (xN 2575 4000 140318 xE xE)))) (xN 2800 3950 158239 (xN 2650 4100 134009 (xN 2650 3950 150941 (xN 2650 3900 156144 xE xE) (xN 2650 4000 145533 xE xE)) (xN 2800 3850 166931 (xN 2650 4216 119164 xE xE) (xN 2800 3900 162657 xE xE))) (xN 3000 3100 212413 (xN 2800 4100 144009 (xN 2800 4000 153668 xE xE) (xN 2800 4216 131792 xE xE)) (xN 3000 3400 198506 (xN 3000 3200 208124 xE xE) xE)))) (xN 3200 3850 173673 (xN 3100 3400 197001 (xN 3000 4100 153069 (xN 3000 3950 164566 (xN 3000 3900 168155 xE xE) (xN 3000 4000 160860 xE xE)) (xN 3100 3100 209099 (xN 3000 4216 143326 xE xE) (xN 3100 3200 205419 xE xE))) (xN 3100 4100 156207 (xN 3100 3950 166573 (xN 3100 3850 172946 xE xE) (xN 3100 4000 163230 xE xE)) (xN 3200 3200 202331 (xN 3100 4216 147445 xE xE) (xN 3200 3400 195073 xE xE)))) (xN 3400 3950 168995 (xN 3200 4100 158590 (xN 3200 3950 167936 (xN 3200 3900 170851 xE xE) (xN 3200 4000 164922 xE xE)) (xN 3200 5013 67232 (xN 3200 4216 150694 xE xE) (xN 3400 3400 190050 xE xE))) (xN 3950 5013 121927 (xN 3850 5013 118575 (xN 3800 5013 116621 xE xE) (xN 3900 5013 120338 xE xE)) (xN 4100 5013 125753 (xN 4000 5013 123352 xE xE) xE))))
set_option maxRecDepth 60000 in
theorem pieceT095_valid : tableOK pieceT095 = true := by decide +kernel
def pieceTree095 : FiniteTree := yS 0 1150 yR (yS 7 4000 (yS 7 3900 (yV 2 4) (yS 5 3200 (yS 4 3100 (yV 2 4) (yS 2 2650 (yS 2 2575 (yY 0 1) (yV 2 4)) (yV 2 4))) (yS 1 1450 yR (yS 4 3200 (yS 6 3900 (yY 2 4) (yS 2 2650 (yS 0 1225 (yY 0 1) (yY 0 1)) (yV 2 4))) (yS 7 3950 (yS 2 2650 (yS 3 3100 (yY 2 4) (yY 2 4)) (yV 2 4)) yC))))) (yS 4 3200 (yS 5 3200 (yS 1 1450 yR (yS 2 2650 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 7 4100 (yS 6 3900 (yV 2 4) (yS 3 3100 (yY 2 4) (yY 2 4))) (yS 6 3900 (yS 6 3850 (yS 5 3100 (yY 2 4) (yS 3 3100 (yY 2 4) (yY 2 4))) yC) yC)))) (yS 1 1450 yR (yS 2 2650 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 7 4100 (yS 6 3900 (yY 2 4) yC) yC)))) yC))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree095_ok : check6 pieceT095 pieceB095 pieceTree095 = true := by decide +kernel
theorem pieceQ095 : NoBox pieceB095 := check6_sound pieceT095 pieceTree095 pieceT095_valid pieceB095 pieceTree095_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB096 : Box := packedBox #[1300,1300,2500,3000,3000,3000,3800,3800] #[1600,1600,2800,3200,3400,3400,3900,4216]
def pieceT096: TickTable := xN 2600 4216 113896 (xN 1525 2650 269835 (xN 1375 1550 477893 (xN 1325 1550 487510 (xN 1300 2650 260253 (xN 1300 1600 480650 (xN 1300 1525 498467 (xN 1300 1450 517155 xE xE) xE) (xN 1300 2575 276707 xE xE)) (xN 1300 3150 120248 (xN 1300 3100 139339 xE xE) (xN 1300 3200 97845 xE xE))) (xN 1325 3200 108104 (xN 1325 2650 261802 (xN 1325 1600 476089 xE xE) (xN 1325 3150 128340 xE xE)) (xN 1350 2650 263212 (xN 1350 1600 471599 xE xE) (xN 1375 1525 483361 xE xE)))) (xN 1450 2575 281478 (xN 1375 3200 124953 (xN 1375 2650 264492 (xN 1375 2600 274582 (xN 1375 1600 467176 xE xE) xE) (xN 1375 3150 142136 xE xE)) (xN 1450 1525 468965 (xN 1450 1450 484254 xE xE) (xN 1450 1600 454261 xE xE))) (xN 1450 3150 158550 (xN 1450 2650 267625 (xN 1450 2600 276898 xE xE) (xN 1450 3100 171769 xE xE)) (xN 1525 1525 455148 (xN 1450 3200 144311 xE xE) (xN 1525 2600 278385 xE xE))))) (xN 2500 3100 222658 (xN 1600 2575 283079 (xN 1525 3200 159125 (xN 1525 3150 171390 (xN 1525 3100 182961 (xN 1525 3050 193967 xE xE) xE) (xN 1525 3175 165354 xE xE)) (xN 1550 3100 186178 (xN 1550 2650 270393 xE xE) (xN 1550 3200 163328 xE xE))) (xN 1600 3100 191967 (xN 1600 2650 271267 (xN 1600 2600 279169 xE xE) (xN 1600 3050 201850 xE xE)) (xN 1600 3175 176325 (xN 1600 3150 181661 xE xE) (xN 1600 3200 170851 xE xE)))) (xN 2575 3850 157374 (xN 2575 3050 225340 (xN 2500 4000 134148 (xN 2500 3900 146899 (xN 2500 3200 214899 xE xE) xE) (xN 2500 4050 127281 xE xE)) (xN 2575 3150 218347 (xN 2575 3100 221888 xE xE) (xN 2575 3200 214716 xE xE))) (xN 2575 4175 117156 (xN 2575 4100 127615 (xN 2575 3900 151916 xE xE) (xN 2575 4150 120746 xE xE)) (xN 2600 3200 214581 (xN 2600 3175 216360 xE xE) (xN 2600 3850 158712 xE xE)))))) (xN 3100 3200 205419 (xN 2800 3900 162657 (xN 2650 4050 139898 (xN 2650 3200 214205 (xN 2650 3150 217556 (xN 2650 3100 220819 (xN 2650 3050 223995 xE xE) xE) (xN 2650 3175 215891 xE xE)) (xN 2650 3900 156144 (xN 2650 3850 161162 xE xE) (xN 2650 4000 145533 xE xE))) (xN 2650 4216 119164 (xN 2650 4150 127832 (xN 2650 4100 134009 xE xE) (xN 2650 4175 124623 xE xE)) (xN 2800 3200 212294 (xN 2800 3100 217864 xE xE) (xN 2800 3850 166931 xE xE)))) (xN 3000 3900 168155 (xN 3000 3200 208124 (xN 2800 4216 131792 (xN 2800 4100 144009 (xN 2800 4000 153668 xE xE) xE) (xN 3000 3100 212413 xE xE)) (xN 3000 3400 198506 (xN 3000 3300 203488 xE xE) (xN 3000 3850 171633 xE xE))) (xN 3000 4216 143326 (xN 3000 4050 157030 (xN 3000 4000 160860 xE xE) (xN 3000 4100 153069 xE xE)) (xN 3050 4150 150850 (xN 3050 3200 206821 xE xE) (xN 3100 3100 209099 xE xE))))) (xN 3200 3900 170851 (xN 3100 5013 47154 (xN 3100 4100 156207 (xN 3100 3900 169811 (xN 3100 3850 172946 (xN 3100 3300 201384 xE xE) xE) (xN 3100 4050 159776 xE xE)) (xN 3100 4175 150622 (xN 3100 4150 152516 xE xE) (xN 3100 4216 147445 xE xE))) (xN 3200 3200 202331 (xN 3175 3850 173543 (xN 3175 3200 203138 xE xE) (xN 3175 4216 149956 xE xE)) (xN 3200 3400 195073 (xN 3200 3300 198879 xE xE) (xN 3200 3850 173673 xE xE)))) (xN 3300 3900 171342 (xN 3200 4175 153556 (xN 3200 4100 158590 (xN 3200 4050 161808 (xN 3200 4000 164922 xE xE) xE) (xN 3200 4150 155262 xE xE)) (xN 3200 5013 67232 (xN 3200 4216 150694 xE xE) (xN 3300 3400 192749 xE xE))) (xN 3850 5013 118575 (xN 3400 3400 190050 (xN 3300 5013 81005 xE xE) (xN 3800 5013 116621 xE xE)) (xN 4050 5013 124624 (xN 4000 5013 123352 xE xE) (xN 4100 5013 125753 xE xE))))))
set_option maxRecDepth 60000 in
theorem pieceT096_valid : tableOK pieceT096 = true := by decide +kernel
def pieceTree096 : FiniteTree := yS 7 4000 (yS 4 3200 (yY 2 4) (yS 2 2650 (yS 4 3300 (yY 2 4) yC) (yV 2 4))) (yS 4 3200 (yS 5 3200 (yS 0 1450 (yS 2 2650 (yS 1 1450 (yV 0 1) (yS 7 4100 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 5 3100 (yV 0 4) (yS 4 3100 (yS 1 1525 (yS 2 2575 (yV 0 1) (yS 0 1375 (yY 0 1) (yY 0 1))) (yV 0 4)) (yS 2 2575 (yY 0 1) (yS 3 3100 (yS 0 1375 (yS 1 1525 (yY 0 1) (yS 0 1325 (yY 0 1) (yS 7 4150 (yS 3 3050 (yY 0 4) (yY 2 4)) (yS 1 1550 (yY 0 1) (yY 0 4))))) (yY 0 4)) (yS 6 3850 (yS 1 1525 (yS 0 1375 (yY 0 1) (yY 0 1)) (yS 7 4150 (yY 2 4) (yS 0 1375 (yS 7 4175 (yY 2 4) (yS 5 3150 (yV 0 4) (yS 0 1325 (yY 0 1) (yS 4 3150 (yY 0 4) (yS 0 1350 (yY 0 1) (yY 0 1)))))) (yS 7 4175 (yY 2 4) (yS 5 3150 (yV 0 4) (yS 3 3150 (yV 0 4) (yS 2 2600 (yY 0 1) (yS 3 3175 (yY 0 4) (yY 2 4))))))))) yC))))))) (yS 7 4100 (yV 2 4) (yS 1 1450 (yS 6 3850 (yS 5 3100 (yY 2 4) (yS 3 3100 (yY 2 4) (yY 2 4))) yC) (yS 6 3850 (yS 5 3100 (yV 0 4) (yS 3 3100 (yY 2 4) (yY 2 4))) yC)))) (yV 0 4)) (yS 7 4100 (yS 2 2650 (yS 1 1450 (yV 0 1) (yS 0 1450 (yS 5 3300 (yS 4 3100 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 2 2575 (yY 0 1) (yY 2 4))) yC) (yS 4 3100 (yY 0 3) (yS 5 3300 (yS 7 4050 (yS 3 3100 (yY 2 4) (yY 2 4)) yC) yC)))) (yY 2 4)) yC)) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree096_ok : check6 pieceT096 pieceB096 pieceTree096 = true := by decide +kernel
theorem pieceQ096 : NoBox pieceB096 := check6_sound pieceT096 pieceTree096 pieceT096_valid pieceB096 pieceTree096_ok
def pieceB097 : Box := packedBox #[1300,1300,2500,3000,3000,3000,3900,3900] #[1600,1600,2800,3200,3400,3400,4000,4216]
def pieceT097: TickTable := xN 2650 4000 145533 (xN 1600 2650 271267 (xN 1450 1600 454261 (xN 1300 2650 260253 (xN 1300 1600 480650 (xN 1300 1450 517155 xE xE) (xN 1300 2575 276707 xE xE)) (xN 1450 1450 484254 (xN 1300 3100 139339 xE xE) xE)) (xN 1450 3100 171769 (xN 1450 2650 267625 (xN 1450 2575 281478 xE xE) xE) (xN 1600 2575 283079 (xN 1450 3200 144311 xE xE) xE))) (xN 2575 3975 143310 (xN 2500 3100 222658 (xN 1600 3200 170851 (xN 1600 3100 191967 xE xE) xE) (xN 2500 3975 137450 (xN 2500 3200 214899 xE xE) xE)) (xN 2650 3100 220819 (xN 2575 4050 134123 (xN 2575 4000 140318 xE xE) xE) (xN 2650 3975 148264 (xN 2650 3200 214205 xE xE) xE)))) (xN 3100 4050 159776 (xN 3000 4000 160860 (xN 3000 3200 208124 (xN 2800 4000 153668 (xN 2650 4050 139898 xE xE) (xN 2800 4050 148929 xE xE)) (xN 3000 3975 162728 (xN 3000 3300 203488 xE xE) xE)) (xN 3100 3300 201384 (xN 3100 3200 205419 (xN 3000 4050 157030 xE xE) xE) (xN 3100 4000 163230 (xN 3100 3975 164915 xE xE) xE))) (xN 3200 4050 161808 (xN 3200 3300 198879 (xN 3200 3200 202331 (xN 3100 5013 47154 xE xE) xE) (xN 3200 4000 164922 (xN 3200 3975 166441 xE xE) xE)) (xN 3900 5013 120338 (xN 3300 5013 81005 (xN 3200 5013 67232 xE xE) xE) (xN 4050 5013 124624 (xN 3975 5013 122659 xE xE) xE))))
set_option maxRecDepth 60000 in
theorem pieceT097_valid : tableOK pieceT097 = true := by decide +kernel
def pieceTree097 : FiniteTree := yS 5 3200 (yS 7 4050 (yS 2 2650 (yS 7 3975 (yV 2 4) (yS 1 1450 (yV 0 1) (yS 0 1450 (yS 5 3100 (yV 0 4) (yS 2 2575 (yY 0 1) (yS 4 3100 (yV 2 4) (yS 3 3100 (yY 2 4) (yY 2 4))))) (yV 0 4)))) (yV 2 4)) yC) (yS 4 3200 (yS 7 4050 (yS 5 3300 (yS 2 2650 (yS 1 1450 (yV 0 1) (yS 0 1450 (yS 2 2575 (yY 0 1) (yS 4 3100 (yS 7 3975 (yV 2 4) yC) (yS 7 3975 (yV 2 4) yC))) (yS 4 3100 (yY 0 3) (yS 3 3100 (yS 7 3975 (yY 2 4) yC) (yS 7 3975 (yV 2 4) yC))))) (yY 2 4)) yC) yC) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree097_ok : check6 pieceT097 pieceB097 pieceTree097 = true := by decide +kernel
theorem pieceQ097 : NoBox pieceB097 := check6_sound pieceT097 pieceTree097 pieceT097_valid pieceB097 pieceTree097_ok
def pieceB098 : Box := packedBox #[1000,1300,2500,3200,3200,3200,3800,3800] #[1600,1600,2800,3400,3400,3400,4000,4216]
def pieceT098: TickTable := xN 3200 5013 67232 (xN 2800 4000 153668 (xN 2650 3900 156144 (xN 2500 3900 146899 xE xE) (xN 2650 4000 145533 xE xE)) (xN 3200 3900 170851 (xN 3200 3400 195073 xE xE) (xN 3200 4000 164922 xE xE))) (xN 3800 5013 116621 (xN 3400 3900 171335 (xN 3400 3400 190050 xE xE) (xN 3400 4000 166569 xE xE)) (xN 4000 5013 123352 (xN 3900 5013 120338 xE xE) xE))
set_option maxRecDepth 60000 in
theorem pieceT098_valid : tableOK pieceT098 = true := by decide +kernel
def pieceTree098 : FiniteTree := yS 0 1300 (yS 7 4000 (yS 2 2650 (yS 7 3900 (yV 2 4) yC) (yV 2 4)) yC) (yS 7 4000 (yS 2 2650 (yS 7 3900 (yV 2 4) yC) (yV 2 4)) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree098_ok : check6 pieceT098 pieceB098 pieceTree098 = true := by decide +kernel
theorem pieceQ098 : NoBox pieceB098 := check6_sound pieceT098 pieceTree098 pieceT098_valid pieceB098 pieceTree098_ok
def pieceB099 : Box := packedBox #[1000,1300,2200,2600,2600,3000,4000,4000] #[1600,1600,2800,3400,3400,3400,4216,4216]
def pieceT099: TickTable := xN 4000 5013 123352 xE xE
set_option maxRecDepth 60000 in
theorem pieceT099_valid : tableOK pieceT099 = true := by decide +kernel
def pieceTree099 : FiniteTree := yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree099_ok : check6 pieceT099 pieceB099 pieceTree099 = true := by decide +kernel
theorem pieceQ099 : NoBox pieceB099 := check6_sound pieceT099 pieceTree099 pieceT099_valid pieceB099 pieceTree099_ok
def pieceB100 : Box := packedBox #[1000,1600,2200,2600,2600,2600,3800,3800] #[2200,2200,2800,3000,3000,3000,4216,4216]
def pieceT100: TickTable := xN 2600 3000 228195 (xN 2200 3000 232231 (xN 1600 3000 211374 xE xE) xE) (xN 3000 3000 216345 (xN 2800 3000 223090 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT100_valid : tableOK pieceT100 = true := by decide +kernel
def pieceTree100 : FiniteTree := yV 1 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree100_ok : check6 pieceT100 pieceB100 pieceTree100 = true := by decide +kernel
theorem pieceQ100 : NoBox pieceB100 := check6_sound pieceT100 pieceTree100 pieceT100_valid pieceB100 pieceTree100_ok
def pieceB101 : Box := packedBox #[1000,1600,2200,2600,2600,3000,3800,3800] #[1600,2200,2800,3000,3000,3400,4000,4216]
def pieceT101: TickTable := xN 2500 3300 206753 (xN 2200 3000 232231 (xN 1600 3200 170851 (xN 1600 3000 211374 xE xE) (xN 1600 3300 147255 xE xE)) (xN 2200 3300 200629 (xN 2200 3200 211667 xE xE) (xN 2500 3000 230052 xE xE))) (xN 3000 3000 216345 (xN 2800 3000 223090 (xN 2600 3000 228195 xE xE) (xN 2800 3300 206376 xE xE)) (xN 3800 5013 116621 (xN 3300 5013 81005 xE xE) xE))
set_option maxRecDepth 60000 in
theorem pieceT101_valid : tableOK pieceT101 = true := by decide +kernel
def pieceTree101 : FiniteTree := yS 5 3200 (yV 1 3) (yS 2 2500 (yS 5 3300 (yY 1 3) yC) (yS 5 3300 (yY 1 3) yC))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree101_ok : check6 pieceT101 pieceB101 pieceTree101 = true := by decide +kernel
theorem pieceQ101 : NoBox pieceB101 := check6_sound pieceT101 pieceTree101 pieceT101_valid pieceB101 pieceTree101_ok
def pieceB102 : Box := packedBox #[1000,1600,2200,2600,3000,3000,3800,3800] #[1600,2200,2800,3000,3200,3200,4000,4000]
def pieceT102: TickTable := xN 2600 2800 240438 (xN 1750 3100 205198 (xN 1300 3200 97845 (xN 1150 1750 469333 (xN 1000 2500 274765 (xN 1000 1750 494056 xE xE) (xN 1000 2575 250956 xE xE)) (xN 1300 1750 446995 (xN 1150 2575 267372 xE xE) (xN 1300 2500 292706 xE xE))) (xN 1600 3100 191967 (xN 1600 2575 283079 (xN 1600 2500 294664 xE xE) (xN 1600 3000 211374 xE xE)) (xN 1750 2500 292310 (xN 1600 3200 170851 xE xE) (xN 1750 2575 282356 xE xE)))) (xN 2500 3200 214899 (xN 2200 3000 232231 (xN 1900 3000 227508 (xN 1750 3200 188007 xE xE) (xN 1900 3200 199448 xE xE)) (xN 2500 2900 237100 (xN 2200 3200 211667 xE xE) (xN 2500 3000 230052 xE xE))) (xN 2575 2900 235181 (xN 2500 3950 140672 (xN 2500 3900 146899 xE xE) (xN 2500 4000 134148 xE xE)) (xN 2575 4000 140318 (xN 2575 3200 214716 xE xE) xE)))) (xN 2900 4000 157714 (xN 2800 3000 223090 (xN 2650 3000 227085 (xN 2600 3200 214581 (xN 2600 3000 228195 xE xE) (xN 2600 4000 142154 xE xE)) (xN 2650 4000 145533 (xN 2650 3200 214205 xE xE) (xN 2800 2800 232497 xE xE))) (xN 2800 3950 158239 (xN 2800 3200 212294 (xN 2800 3100 217864 xE xE) (xN 2800 3900 162657 xE xE)) (xN 2900 3200 210426 (xN 2800 4000 153668 xE xE) xE))) (xN 3000 4000 160860 (xN 3000 3100 212413 (xN 2950 4000 159391 (xN 2950 3200 209327 xE xE) (xN 3000 3000 216345 xE xE)) (xN 3000 3900 168155 (xN 3000 3200 208124 xE xE) (xN 3000 3950 164566 xE xE))) (xN 3200 3900 170851 (xN 3100 4000 163230 (xN 3100 3200 205419 xE xE) (xN 3200 3200 202331 xE xE)) (xN 3200 4000 164922 (xN 3200 3950 167936 xE xE) xE))))
set_option maxRecDepth 60000 in
theorem pieceT102_valid : tableOK pieceT102 = true := by decide +kernel
def pieceTree102 : FiniteTree := yS 2 2500 (yS 0 1300 (yS 1 1900 (yS 1 1750 (yY 0 1) (yV 1 3)) (yV 1 3)) (yY 0 4)) (yS 6 3900 (yY 2 4) (yS 1 1900 (yS 0 1300 (yS 3 2800 (yS 2 2650 (yV 1 3) (yY 2 4)) (yS 6 3950 (yY 2 4) (yS 2 2650 (yS 1 1750 (yS 0 1150 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 4 3100 (yY 1 3) (yS 3 2900 (yS 2 2575 (yY 1 3) (yY 2 4)) (yS 3 2950 (yY 2 4) (yY 2 4))))) (yV 1 3)) (yV 2 4)))) (yY 0 4)) (yV 1 3)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree102_ok : check6 pieceT102 pieceB102 pieceTree102 = true := by decide +kernel
theorem pieceQ102 : NoBox pieceB102 := check6_sound pieceT102 pieceTree102 pieceT102_valid pieceB102 pieceTree102_ok
def pieceB103 : Box := packedBox #[1000,1600,2200,2600,3000,3200,3800,3800] #[1600,2200,2800,3000,3400,3400,4000,4000]
def pieceT103: TickTable := xN 2500 3900 146899 (xN 1750 3150 196754 (xN 1450 2800 238663 (xN 1300 2800 225386 (xN 1000 2500 274765 (xN 1000 1900 448559 (xN 1000 1750 494056 xE xE) (xN 1000 2350 319660 xE xE)) (xN 1300 2500 292706 (xN 1300 1750 446995 xE xE) (xN 1300 2650 260253 xE xE))) (xN 1450 1750 426190 (xN 1300 3150 120248 (xN 1300 3000 171896 xE xE) (xN 1300 3250 68954 xE xE)) (xN 1450 2650 267625 (xN 1450 2500 295024 xE xE) xE))) (xN 1600 3000 211374 (xN 1600 2350 317322 (xN 1450 3300 111144 (xN 1450 3150 158550 xE xE) (xN 1600 1900 383793 xE xE)) (xN 1600 2650 271267 (xN 1600 2500 294664 xE xE) (xN 1600 2800 246750 xE xE))) (xN 1600 3300 147255 (xN 1600 3150 181661 (xN 1600 3125 186871 xE xE) (xN 1600 3250 159431 xE xE)) (xN 1750 3000 221322 (xN 1750 2500 292310 xE xE) xE)))) (xN 2200 3300 200629 (xN 1900 3000 227508 (xN 1900 2350 305093 (xN 1750 3250 178911 (xN 1750 3225 183506 xE xE) (xN 1750 3300 169406 xE xE)) (xN 1900 2650 271129 (xN 1900 2500 288407 xE xE) (xN 1900 2800 253097 xE xE))) (xN 1900 3250 191913 (xN 1900 3150 206751 (xN 1900 3125 210325 xE xE) (xN 1900 3225 195711 xE xE)) (xN 2200 3000 232231 (xN 1900 3300 184119 xE xE) xE))) (xN 2350 3900 133877 (xN 2350 3150 218729 (xN 2350 2800 248043 (xN 2350 2500 269921 xE xE) (xN 2350 3000 231838 xE xE)) (xN 2350 3300 204677 (xN 2350 3250 209475 xE xE) xE)) (xN 2500 3150 218825 (xN 2500 2800 243812 (xN 2500 2500 261977 xE xE) (xN 2500 3000 230052 xE xE)) (xN 2500 3300 206753 (xN 2500 3250 210876 xE xE) xE))))) (xN 3000 3300 203488 (xN 2650 3900 156144 (xN 2600 3400 199490 (xN 2600 3125 219851 (xN 2500 4000 134148 (xN 2500 3950 140672 xE xE) (xN 2600 2800 240438 xE xE)) (xN 2600 3250 210953 (xN 2600 3225 212779 xE xE) (xN 2600 3300 207231 xE xE))) (xN 2650 2800 238597 (xN 2600 3950 147895 (xN 2600 3900 153407 xE xE) (xN 2600 4000 142154 xE xE)) (xN 2650 3300 207231 (xN 2650 3250 210764 xE xE) xE))) (xN 2800 3250 209379 (xN 2800 3000 223090 (xN 2650 4000 145533 (xN 2650 3950 150941 xE xE) (xN 2800 2800 232497 xE xE)) (xN 2800 3150 215122 (xN 2800 3125 216504 xE xE) (xN 2800 3225 210848 xE xE))) (xN 2800 4000 153668 (xN 2800 3900 162657 (xN 2800 3300 206376 xE xE) (xN 2800 3950 158239 xE xE)) (xN 3000 3250 205849 (xN 3000 3150 210312 xE xE) xE)))) (xN 3250 3900 171162 (xN 3150 3900 170404 (xN 3000 4000 160860 (xN 3000 3900 168155 (xN 3000 3400 198506 xE xE) (xN 3000 3950 164566 xE xE)) (xN 3125 3900 170126 (xN 3125 3250 202782 xE xE) (xN 3150 3300 200180 xE xE))) (xN 3200 5013 67232 (xN 3150 4000 164156 (xN 3150 3950 167330 xE xE) (xN 3150 5013 58353 xE xE)) (xN 3250 3250 199112 (xN 3225 5013 71089 xE xE) xE))) (xN 3300 4000 166015 (xN 3300 3300 195995 (xN 3250 4000 165539 (xN 3250 3950 168398 xE xE) (xN 3250 5013 74643 xE xE)) (xN 3300 3950 168724 (xN 3300 3900 171342 xE xE) xE)) (xN 3800 5013 116621 (xN 3400 3400 190050 (xN 3300 5013 81005 xE xE) (xN 3400 3900 171335 xE xE)) (xN 3950 5013 121927 (xN 3900 5013 120338 xE xE) xE)))))
set_option maxRecDepth 60000 in
theorem pieceT103_valid : tableOK pieceT103 = true := by decide +kernel
def pieceTree103 : FiniteTree := yS 2 2500 (yS 5 3300 (yS 1 1900 (yS 2 2350 (yY 0 1) (yS 0 1300 (yS 1 1750 (yY 0 1) (yS 3 2800 (yS 5 3250 (yV 1 3) (yS 4 3150 (yV 1 3) (yS 4 3225 (yY 1 3) yC))) (yS 5 3250 (yY 1 3) (yS 4 3150 (yY 1 3) (yS 7 3900 (yY 2 4) yC))))) (yS 3 2800 (yV 0 2) (yS 4 3150 (yS 5 3250 (yY 0 4) (yS 1 1750 (yS 0 1450 (yY 0 1) (yV 0 3)) (yY 0 3))) (yS 7 3900 (yY 2 4) (yS 1 1750 (yS 0 1450 (yY 0 1) (yY 0 4)) (yS 5 3250 (yY 1 3) yC))))))) (yY 1 3)) yC) (yS 7 3900 (yY 2 4) (yS 1 1900 (yS 5 3300 (yS 0 1300 (yS 6 3900 (yS 3 2800 (yS 5 3250 (yS 2 2650 (yS 4 3125 (yY 1 3) (yY 2 4)) (yV 2 4)) yC) (yY 2 4)) (yS 3 2800 (yS 5 3250 (yS 2 2650 (yS 7 3950 (yY 2 4) yC) (yY 2 4)) yC) (yS 7 3950 (yY 2 4) yC))) (yS 0 1450 (yS 3 2800 (yS 2 2650 (yY 0 2) (yS 4 3150 (yY 0 3) (yY 2 4))) (yS 6 3900 (yY 2 4) (yS 4 3150 (yS 7 3950 (yY 2 4) yC) (yS 7 3950 (yY 2 4) yC)))) (yY 0 4))) yC) (yS 5 3300 (yY 1 3) yC)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree103_ok : check6 pieceT103 pieceB103 pieceTree103 = true := by decide +kernel
theorem pieceQ103 : NoBox pieceB103 := check6_sound pieceT103 pieceTree103 pieceT103_valid pieceB103 pieceTree103_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB104 : Box := packedBox #[1000,1600,2200,3000,3000,3000,3800,3800] #[1600,1900,2500,3200,3400,3400,3900,4000]
def pieceT104: TickTable := xN 2425 3250 210383 (xN 1600 2350 317322 (xN 1300 2500 292706 (xN 1075 2500 281570 (xN 1000 2425 297564 (xN 1000 1900 448559 (xN 1000 1750 494056 xE xE) (xN 1000 2350 319660 xE xE)) (xN 1075 1900 439881 (xN 1000 2500 274765 xE xE) xE)) (xN 1300 1750 446995 (xN 1150 2500 286598 (xN 1150 1900 431460 xE xE) xE) (xN 1300 2425 308360 (xN 1300 1900 415168 xE xE) xE))) (xN 1450 3300 111144 (xN 1450 2500 295024 (xN 1450 1900 399353 (xN 1450 1750 426190 xE xE) (xN 1450 2425 308332 xE xE)) (xN 1450 3200 144311 (xN 1450 3150 158550 xE xE) xE)) (xN 1525 3300 131706 (xN 1525 2500 295129 (xN 1525 1750 416185 xE xE) xE) (xN 1600 1900 383793 (xN 1600 1750 406376 xE xE) xE)))) (xN 1825 3250 186053 (xN 1750 2425 302107 (xN 1600 3200 170851 (xN 1600 2500 294664 (xN 1600 2425 306065 xE xE) (xN 1600 3150 181661 xE xE)) (xN 1600 3300 147255 (xN 1600 3225 165226 xE xE) xE)) (xN 1750 3225 183506 (xN 1750 3200 188007 (xN 1750 2500 292310 xE xE) xE) (xN 1825 3225 190216 (xN 1750 3250 178911 xE xE) xE))) (xN 1900 3250 191913 (xN 1900 3150 206751 (xN 1900 2425 296815 (xN 1900 2350 305093 xE xE) (xN 1900 2500 288407 xE xE)) (xN 1900 3225 195711 (xN 1900 3200 199448 xE xE) xE)) (xN 2350 3900 133877 (xN 2350 3200 214157 (xN 2350 3150 218729 xE xE) xE) (xN 2425 3200 214725 (xN 2425 3100 223104 xE xE) xE))))) (xN 3150 3300 200180 (xN 3000 3250 205849 (xN 2500 3250 210876 (xN 2500 3100 222658 (xN 2425 3900 140951 (xN 2425 3850 147508 xE xE) (xN 2425 4000 126814 xE xE)) (xN 2500 3200 214899 (xN 2500 3150 218825 xE xE) xE)) (xN 2500 4000 134148 (xN 2500 3900 146899 (xN 2500 3850 152864 xE xE) xE) (xN 3000 3200 208124 (xN 3000 3150 210312 xE xE) xE))) (xN 3100 3250 203445 (xN 3000 4000 160860 (xN 3000 3400 198506 (xN 3000 3300 203488 xE xE) (xN 3000 3900 168155 xE xE)) (xN 3100 3225 204443 (xN 3100 3200 205419 xE xE) xE)) (xN 3100 5013 47154 (xN 3100 4000 163230 (xN 3100 3900 169811 xE xE) xE) (xN 3150 3250 202095 (xN 3150 3150 205659 xE xE) xE)))) (xN 3225 3900 171023 (xN 3200 3400 195073 (xN 3200 3225 201502 (xN 3150 5013 58353 (xN 3150 3900 170404 xE xE) (xN 3200 3200 202331 xE xE)) (xN 3200 3300 198879 (xN 3200 3250 200650 xE xE) xE)) (xN 3200 4000 164922 (xN 3200 3900 170851 (xN 3200 3850 173673 xE xE) xE) (xN 3225 3250 199892 (xN 3200 5013 67232 xE xE) xE))) (xN 3300 5013 81005 (xN 3300 3300 195995 (xN 3250 5013 74643 (xN 3225 5013 71089 xE xE) xE) (xN 3300 3900 171342 (xN 3300 3850 173870 xE xE) xE)) (xN 3800 5013 116621 (xN 3400 3900 171335 (xN 3400 3400 190050 xE xE) xE) (xN 3900 5013 120338 (xN 3850 5013 118575 xE xE) xE)))))
set_option maxRecDepth 60000 in
theorem pieceT104_valid : tableOK pieceT104 = true := by decide +kernel
def pieceTree104 : FiniteTree := yS 2 2350 (yY 0 1) (yS 0 1300 (yS 2 2425 (yY 0 1) (yS 5 3200 (yY 2 4) (yS 7 3900 (yY 2 4) (yS 4 3200 (yS 5 3300 (yS 1 1750 (yY 0 1) (yS 5 3250 (yS 0 1150 (yS 3 3100 (yY 1 3) (yY 2 4)) (yS 3 3100 (yY 1 3) (yY 2 4))) yC)) yC) (yS 1 1750 (yY 0 1) (yS 0 1150 (yS 0 1075 (yY 0 1) (yY 0 1)) (yS 4 3300 (yS 5 3300 (yS 6 3850 (yY 2 4) yC) yC) yC))))))) (yS 7 3900 (yS 5 3200 (yV 2 4) (yS 5 3300 (yS 4 3150 (yV 2 4) (yY 2 4)) yC)) (yS 5 3200 (yS 1 1750 (yS 0 1450 (yY 0 1) (yV 0 4)) (yV 1 3)) (yS 5 3300 (yS 4 3150 (yS 0 1450 (yS 1 1750 (yY 0 1) (yS 5 3250 (yV 1 3) yC)) (yY 0 3)) (yS 4 3225 (yS 1 1750 (yS 2 2425 (yY 0 1) (yS 0 1450 (yY 0 1) (yS 0 1525 (yY 0 1) (yV 0 4)))) (yS 0 1450 (yS 3 3100 (yS 5 3250 (yS 2 2425 (yY 0 1) (yY 2 4)) yC) (yS 2 2425 (yY 0 1) (yS 1 1825 (yS 5 3250 (yY 2 4) yC) (yS 5 3250 (yY 1 3) yC)))) (yV 0 4))) yC)) yC))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree104_ok : check6 pieceT104 pieceB104 pieceTree104 = true := by decide +kernel
theorem pieceQ104 : NoBox pieceB104 := check6_sound pieceT104 pieceTree104 pieceT104_valid pieceB104 pieceTree104_ok
def pieceB105 : Box := packedBox #[1000,1900,2200,3000,3000,3000,3800,3800] #[1600,2200,2500,3200,3400,3400,3900,4000]
def pieceT105: TickTable := xN 2350 3300 204677 (xN 1975 2350 301389 (xN 1450 2350 321462 (xN 1300 2050 384420 (xN 1000 2350 319660 (xN 1000 2050 405193 xE xE) (xN 1300 1975 399700 xE xE)) (xN 1450 1975 386231 (xN 1300 2350 323763 xE xE) xE)) (xN 1900 3200 199448 (xN 1600 3300 147255 (xN 1450 3300 111144 xE xE) (xN 1900 2350 305093 xE xE)) (xN 1900 3300 184119 (xN 1900 3250 191913 xE xE) xE))) (xN 2200 3150 216984 (xN 2050 3300 194058 (xN 1975 3900 62326 (xN 1975 3300 189580 xE xE) (xN 2050 2350 297467 xE xE)) (xN 2200 3100 222179 (xN 2050 3900 85807 xE xE) xE)) (xN 2200 3900 115115 (xN 2200 3250 206218 (xN 2200 3200 211667 xE xE) (xN 2200 3300 200629 xE xE)) (xN 2350 3200 214157 (xN 2350 3100 223197 xE xE) xE)))) (xN 3150 3300 200180 (xN 3000 3200 208124 (xN 2500 3250 210876 (xN 2500 3150 218825 (xN 2350 3900 133877 xE xE) (xN 2500 3200 214899 xE xE)) (xN 3000 3150 210312 (xN 2500 3900 146899 xE xE) xE)) (xN 3100 3300 201384 (xN 3000 3300 203488 (xN 3000 3250 205849 xE xE) (xN 3000 3900 168155 xE xE)) (xN 3150 3150 205659 (xN 3100 3900 169811 xE xE) xE))) (xN 3250 5013 74643 (xN 3200 3250 200650 (xN 3150 5013 58353 (xN 3150 3900 170404 xE xE) (xN 3200 3200 202331 xE xE)) (xN 3200 3900 170851 (xN 3200 3300 198879 xE xE) xE)) (xN 3300 5013 81005 (xN 3300 3900 171342 (xN 3300 3300 195995 xE xE) xE) (xN 3900 5013 120338 (xN 3800 5013 116621 xE xE) xE))))
set_option maxRecDepth 60000 in
theorem pieceT105_valid : tableOK pieceT105 = true := by decide +kernel
def pieceTree105 : FiniteTree := yS 5 3200 (yV 1 3) (yS 0 1300 (yS 5 3300 (yS 4 3150 (yV 1 3) (yS 5 3250 (yY 1 3) (yS 2 2350 (yS 1 2050 (yY 0 1) (yS 0 1150 (yS 7 3900 (yY 1 5) yC) (yS 7 3900 (yY 1 5) yC))) (yS 7 3900 (yY 2 4) yC)))) yC) (yS 5 3300 (yS 4 3150 (yV 1 3) (yS 5 3250 (yY 1 3) (yS 2 2350 (yS 0 1450 (yS 1 2050 (yS 7 3900 (yS 3 3100 (yS 1 1975 (yY 0 1) (yY 1 3)) (yS 1 1975 (yY 0 1) (yY 1 5))) yC) (yS 7 3900 (yY 1 5) yC)) (yV 0 4)) (yS 7 3900 (yY 2 4) yC)))) yC))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree105_ok : check6 pieceT105 pieceB105 pieceTree105 = true := by decide +kernel
theorem pieceQ105 : NoBox pieceB105 := check6_sound pieceT105 pieceTree105 pieceT105_valid pieceB105 pieceTree105_ok
def pieceB106 : Box := packedBox #[1000,1600,2200,3000,3000,3000,3900,3900] #[1600,2200,2500,3200,3400,3400,4000,4000]
def pieceT106: TickTable := xN 1750 3250 178911 (xN 1375 3250 105274 (xN 1300 1750 446995 (xN 1075 1900 439881 (xN 1000 2050 405193 (xN 1000 1900 448559 (xN 1000 1750 494056 xE xE) xE) (xN 1000 2500 274765 (xN 1000 2350 319660 xE xE) xE)) (xN 1150 1900 431460 (xN 1150 1825 450144 (xN 1075 2500 281570 xE xE) xE) (xN 1150 2500 286598 xE xE))) (xN 1300 2425 308360 (xN 1300 1975 399700 (xN 1300 1900 415168 (xN 1300 1825 430904 xE xE) xE) (xN 1300 2350 323763 (xN 1300 2050 384420 xE xE) xE)) (xN 1375 1825 421682 (xN 1300 3100 139339 (xN 1300 2500 292706 xE xE) xE) (xN 1375 2500 294256 xE xE)))) (xN 1600 2350 317322 (xN 1450 2500 295024 (xN 1450 1975 386231 (xN 1450 1900 399353 (xN 1450 1750 426190 xE xE) xE) (xN 1450 2425 308332 (xN 1450 2350 321462 xE xE) xE)) (xN 1450 3300 111144 (xN 1450 3250 128703 (xN 1450 3200 144311 xE xE) xE) (xN 1600 1900 383793 xE xE))) (xN 1750 2350 311773 (xN 1600 3200 170851 (xN 1600 3100 191967 (xN 1600 2500 294664 xE xE) xE) (xN 1600 3300 147255 xE xE)) (xN 1750 3100 205198 (xN 1750 2500 292310 (xN 1750 2425 302107 xE xE) xE) (xN 1750 3200 188007 xE xE))))) (xN 2200 3300 200629 (xN 1900 3250 191913 (xN 1900 2350 305093 (xN 1825 3200 194304 (xN 1825 2500 290531 (xN 1750 3300 169406 xE xE) xE) (xN 1825 3300 177483 (xN 1825 3250 186053 xE xE) xE)) (xN 1900 3100 213849 (xN 1900 2500 288407 (xN 1900 2425 296815 xE xE) xE) (xN 1900 3200 199448 xE xE))) (xN 2050 3200 206985 (xN 1975 3300 189580 (xN 1975 2350 301389 (xN 1900 3300 184119 xE xE) xE) (xN 2050 2350 297467 xE xE)) (xN 2200 3100 222179 (xN 2200 2350 289018 (xN 2050 3300 194058 xE xE) xE) (xN 2200 3200 211667 xE xE)))) (xN 3000 3100 212413 (xN 2425 3250 210383 (xN 2350 3300 204677 (xN 2350 3200 214157 (xN 2350 3100 223197 xE xE) xE) (xN 2425 3200 214725 (xN 2425 3100 223104 xE xE) xE)) (xN 2500 3250 210876 (xN 2500 3200 214899 (xN 2500 3100 222658 xE xE) xE) (xN 2500 3300 206753 xE xE))) (xN 3200 3200 202331 (xN 3100 3200 205419 (xN 3100 3100 209099 (xN 3000 3200 208124 xE xE) xE) (xN 3100 5013 47154 xE xE)) (xN 3300 5013 81005 (xN 3250 5013 74643 (xN 3200 5013 67232 xE xE) xE) (xN 3900 5013 120338 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT106_valid : tableOK pieceT106 = true := by decide +kernel
def pieceTree106 : FiniteTree := yS 1 1900 (yS 4 3200 (yS 0 1300 (yS 1 1750 (yY 0 1) (yS 5 3200 (yV 1 3) (yS 2 2350 (yY 0 1) (yS 0 1150 (yS 0 1075 (yY 0 1) (yY 0 1)) (yS 5 3300 (yS 4 3100 (yY 1 3) (yS 1 1825 (yY 0 1) (yS 3 3100 (yY 1 3) (yS 5 3250 (yV 1 3) yC)))) yC))))) (yS 2 2350 (yY 0 1) (yS 5 3200 (yS 0 1450 (yS 1 1750 (yY 0 1) (yV 1 3)) (yV 0 4)) (yS 5 3300 (yS 1 1750 (yS 0 1450 (yY 0 1) (yY 0 4)) (yS 0 1450 (yS 4 3100 (yY 1 3) (yS 2 2425 (yY 0 1) (yS 3 3100 (yS 5 3250 (yY 1 3) yC) (yS 5 3250 (yS 1 1825 (yS 0 1375 (yY 0 1) (yV 0 4)) (yV 1 3)) yC)))) (yV 0 4))) yC)))) yC) (yS 5 3200 (yV 1 3) (yS 0 1300 (yS 4 3200 (yS 2 2350 (yS 1 2050 (yY 0 1) (yS 0 1150 (yS 5 3300 (yV 1 3) yC) (yS 5 3300 (yV 1 3) yC))) (yS 5 3300 (yY 1 3) yC)) yC) (yS 4 3200 (yS 2 2350 (yS 4 3100 (yY 0 3) (yS 1 2050 (yS 5 3300 (yS 0 1450 (yS 1 1975 (yY 0 1) (yV 1 3)) (yV 0 4)) yC) (yS 5 3300 (yV 1 3) yC))) (yS 5 3300 (yY 1 3) yC)) yC)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree106_ok : check6 pieceT106 pieceB106 pieceTree106 = true := by decide +kernel
theorem pieceQ106 : NoBox pieceB106 := check6_sound pieceT106 pieceTree106 pieceT106_valid pieceB106 pieceTree106_ok
def pieceB107 : Box := packedBox #[1000,1600,2500,3000,3000,3000,3800,3800] #[1600,2200,2800,3200,3400,3400,4000,4000]
def pieceT107: TickTable := xN 2800 3900 162657 (xN 2200 3300 200629 (xN 1750 2575 282356 (xN 1450 3200 144311 (xN 1150 1750 469333 (xN 1000 2575 250956 (xN 1000 1750 494056 xE xE) xE) (xN 1150 2575 267372 xE xE)) (xN 1600 3100 191967 (xN 1600 2575 283079 xE xE) (xN 1600 3200 170851 xE xE))) (xN 1900 3225 195711 (xN 1750 3200 188007 (xN 1750 3100 205198 xE xE) (xN 1900 3200 199448 xE xE)) (xN 2200 3200 211667 (xN 1900 3300 184119 xE xE) (xN 2200 3225 208960 xE xE)))) (xN 2575 4000 140318 (xN 2500 3300 206753 (xN 2500 3150 218825 (xN 2500 3100 222658 xE xE) (xN 2500 3200 214899 xE xE)) (xN 2500 3950 140672 (xN 2500 3900 146899 xE xE) (xN 2500 4000 134148 xE xE))) (xN 2650 4000 145533 (xN 2650 3200 214205 (xN 2650 3100 220819 xE xE) (xN 2650 3900 156144 xE xE)) (xN 2800 3200 212294 (xN 2800 3150 215122 xE xE) (xN 2800 3300 206376 xE xE))))) (xN 3150 4000 164156 (xN 3000 3900 168155 (xN 3000 3150 210312 (xN 2800 4000 153668 (xN 2800 3950 158239 xE xE) (xN 3000 3100 212413 xE xE)) (xN 3000 3225 206998 (xN 3000 3200 208124 xE xE) (xN 3000 3400 198506 xE xE))) (xN 3100 3200 205419 (xN 3000 4000 160860 (xN 3000 3950 164566 xE xE) (xN 3100 3100 209099 xE xE)) (xN 3150 3150 205659 (xN 3100 4000 163230 xE xE) (xN 3150 3200 203922 xE xE)))) (xN 3225 5013 71089 (xN 3200 3900 170851 (xN 3200 3225 201502 (xN 3200 3200 202331 xE xE) (xN 3200 3400 195073 xE xE)) (xN 3200 4000 164922 (xN 3200 3950 167936 xE xE) (xN 3200 5013 67232 xE xE))) (xN 3400 3400 190050 (xN 3300 3900 171342 (xN 3300 3400 192749 xE xE) (xN 3300 5013 81005 xE xE)) (xN 3900 5013 120338 (xN 3800 5013 116621 xE xE) (xN 3950 5013 121927 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT107_valid : tableOK pieceT107 = true := by decide +kernel
def pieceTree107 : FiniteTree := yS 7 3900 (yV 2 4) (yS 1 1900 (yS 6 3900 (yS 0 1300 (yS 4 3200 (yY 2 4) (yS 2 2650 (yS 4 3300 (yY 2 4) yC) (yV 2 4))) (yS 4 3200 (yY 2 4) (yS 2 2650 (yS 4 3300 (yY 2 4) yC) (yV 2 4)))) (yS 0 1300 (yS 4 3200 (yS 5 3200 (yS 6 3950 (yV 2 4) (yS 2 2650 (yS 1 1750 (yS 0 1150 (yS 2 2575 (yY 0 1) (yV 2 4)) (yS 4 3100 (yY 1 3) (yS 3 3100 (yY 2 4) (yS 3 3150 (yY 2 4) (yV 2 4))))) (yV 1 3)) (yV 2 4))) (yS 7 3950 (yV 2 4) yC)) yC) (yS 4 3200 (yS 5 3200 (yS 6 3950 (yV 2 4) (yS 2 2650 (yS 0 1450 (yS 1 1750 (yS 4 3100 (yY 1 3) (yS 3 3100 (yY 2 4) (yS 3 3150 (yY 2 4) (yV 2 4)))) (yV 1 3)) (yV 0 4)) (yV 2 4))) (yS 7 3950 (yV 2 4) yC)) yC))) (yS 5 3200 (yV 1 3) (yS 0 1300 (yS 5 3300 (yS 4 3150 (yV 1 3) (yS 4 3225 (yY 1 3) yC)) yC) (yS 5 3300 (yS 4 3150 (yV 1 3) (yS 4 3225 (yY 1 3) yC)) yC))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree107_ok : check6 pieceT107 pieceB107 pieceTree107 = true := by decide +kernel
theorem pieceQ107 : NoBox pieceB107 := check6_sound pieceT107 pieceTree107 pieceT107_valid pieceB107 pieceTree107_ok
def pieceB108 : Box := packedBox #[1000,1600,2200,3200,3200,3200,3800,3800] #[1600,2200,2800,3400,3400,3400,4000,4000]
def pieceT108: TickTable := xN 1900 3300 184119 (xN 1300 2500 292706 (xN 1075 2500 281570 (xN 1000 2350 319660 (xN 1000 1900 448559 (xN 1000 1750 494056 xE xE) (xN 1000 2050 405193 xE xE)) (xN 1075 1900 439881 (xN 1000 2500 274765 xE xE) xE)) (xN 1300 1975 399700 (xN 1150 2500 286598 (xN 1150 1900 431460 xE xE) (xN 1300 1750 446995 xE xE)) (xN 1300 2350 323763 (xN 1300 2050 384420 xE xE) xE))) (xN 1600 2350 317322 (xN 1450 2500 295024 (xN 1450 1975 386231 (xN 1450 1750 426190 xE xE) (xN 1450 2350 321462 xE xE)) (xN 1600 1900 383793 (xN 1450 3300 111144 xE xE) xE)) (xN 1750 2500 292310 (xN 1600 3300 147255 (xN 1600 2500 294664 xE xE) xE) (xN 1900 2500 288407 (xN 1900 2350 305093 xE xE) xE)))) (xN 2800 3900 162657 (xN 2200 3300 200629 (xN 2050 3300 194058 (xN 1975 3900 62326 (xN 1975 2350 301389 xE xE) (xN 2050 2350 297467 xE xE)) (xN 2200 3250 206218 (xN 2050 3900 85807 xE xE) xE)) (xN 2350 3300 204677 (xN 2350 3250 209475 (xN 2200 3900 115115 xE xE) xE) (xN 2500 3900 146899 (xN 2350 3900 133877 xE xE) xE))) (xN 3300 3900 171342 (xN 3200 5013 67232 (xN 3200 3400 195073 (xN 3200 3300 198879 xE xE) (xN 3200 3900 170851 xE xE)) (xN 3300 3300 195995 (xN 3250 5013 74643 xE xE) xE)) (xN 3400 3900 171335 (xN 3400 3400 190050 (xN 3300 5013 81005 xE xE) xE) (xN 3900 5013 120338 (xN 3800 5013 116621 xE xE) xE))))
set_option maxRecDepth 60000 in
theorem pieceT108_valid : tableOK pieceT108 = true := by decide +kernel
def pieceTree108 : FiniteTree := yS 2 2500 (yS 3 3300 (yS 1 1900 (yS 2 2350 (yY 0 1) (yS 0 1300 (yS 1 1750 (yY 0 1) (yS 0 1150 (yS 0 1075 (yY 0 1) (yY 0 1)) (yS 4 3300 (yS 7 3900 (yS 5 3300 (yV 2 4) yC) yC) yC))) (yS 4 3300 (yS 1 1750 (yS 0 1450 (yY 0 1) (yS 7 3900 (yS 5 3300 (yV 2 4) yC) yC)) (yS 5 3300 (yS 0 1450 (yS 7 3900 (yV 2 4) yC) (yS 7 3900 (yV 2 4) yC)) yC)) yC))) (yS 4 3300 (yS 0 1300 (yS 5 3300 (yS 2 2350 (yS 1 2050 (yY 0 1) (yS 0 1150 (yS 7 3900 (yY 1 5) yC) (yS 7 3900 (yY 1 5) yC))) (yS 7 3900 (yV 2 4) yC)) yC) (yS 5 3300 (yS 2 2350 (yS 6 3900 (yS 1 2050 (yS 7 3900 (yS 0 1450 (yS 1 1975 (yY 0 1) (yY 1 5)) (yS 3 3250 (yV 0 4) yC)) yC) (yS 7 3900 (yY 1 5) yC)) yC) (yS 7 3900 (yV 2 4) yC)) yC)) yC)) yC) (yS 7 3900 (yV 2 4) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree108_ok : check6 pieceT108 pieceB108 pieceTree108 = true := by decide +kernel
theorem pieceQ108 : NoBox pieceB108 := check6_sound pieceT108 pieceTree108 pieceT108_valid pieceB108 pieceTree108_ok
def pieceB109 : Box := packedBox #[1000,1600,2200,2600,3000,3000,3800,4000] #[1600,2200,2500,3000,3200,3400,4000,4216]
def pieceT109: TickTable := xN 1900 2500 288407 (xN 1450 3200 144311 (xN 1300 2500 292706 (xN 1000 2350 319660 (xN 1000 1900 448559 (xN 1000 1750 494056 xE xE) xE) (xN 1300 1750 446995 (xN 1000 2500 274765 xE xE) xE)) (xN 1450 1750 426190 (xN 1300 3200 97845 (xN 1300 2800 225386 xE xE) xE) (xN 1450 3000 195976 (xN 1450 2500 295024 xE xE) xE))) (xN 1600 3200 170851 (xN 1600 2500 294664 (xN 1600 2350 317322 (xN 1600 1900 383793 xE xE) xE) (xN 1600 3000 211374 (xN 1600 2800 246750 xE xE) xE)) (xN 1750 3300 169406 (xN 1750 3200 188007 (xN 1750 2500 292310 xE xE) xE) (xN 1900 2350 305093 xE xE)))) (xN 2500 3300 206753 (xN 2200 3300 200629 (xN 1900 3300 184119 (xN 1900 3200 199448 (xN 1900 3000 227508 xE xE) xE) (xN 2200 3200 211667 (xN 2200 3000 232231 xE xE) xE)) (xN 2350 3300 204677 (xN 2350 3200 214157 (xN 2350 3000 231838 xE xE) xE) (xN 2500 3200 214899 (xN 2500 3000 230052 xE xE) xE))) (xN 3200 5013 67232 (xN 2800 3200 212294 (xN 2600 3200 214581 (xN 2600 3000 228195 xE xE) xE) (xN 3000 3200 208124 (xN 3000 3000 216345 xE xE) xE)) (xN 3900 5013 120338 (xN 3800 5013 116621 (xN 3300 5013 81005 xE xE) xE) (xN 4000 5013 123352 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT109_valid : tableOK pieceT109 = true := by decide +kernel
def pieceTree109 : FiniteTree := yS 6 3900 (yS 1 1900 (yS 2 2350 (yY 0 1) (yS 0 1300 (yS 1 1750 (yY 0 1) (yS 5 3200 (yV 1 3) (yS 5 3300 (yY 1 3) yC))) (yS 5 3200 (yY 0 4) (yS 3 2800 (yV 0 2) (yS 0 1450 (yS 1 1750 (yY 0 1) (yS 5 3300 (yY 1 3) yC)) (yY 0 3)))))) (yS 5 3200 (yV 1 3) (yS 0 1300 (yS 5 3300 (yV 1 3) yC) (yS 5 3300 (yV 1 3) yC)))) (yS 1 1900 (yS 5 3200 (yS 0 1300 (yS 1 1750 (yY 0 1) (yV 1 3)) (yY 0 4)) yC) (yS 5 3200 (yV 1 3) yC))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree109_ok : check6 pieceT109 pieceB109 pieceTree109 = true := by decide +kernel
theorem pieceQ109 : NoBox pieceB109 := check6_sound pieceT109 pieceTree109 pieceT109_valid pieceB109 pieceTree109_ok
def pieceB110 : Box := packedBox #[1000,1600,2500,2600,3000,3000,3800,4000] #[1300,1750,2800,2800,3200,3200,3900,4216]
def pieceT110: TickTable := xN 2725 4216 126004 (xN 2650 2800 238597 (xN 1750 3200 188007 (xN 1675 3200 180307 (xN 1600 3200 170851 (xN 1600 3100 191967 xE xE) xE) (xN 1750 3100 205198 xE xE)) (xN 2600 2800 240438 (xN 2500 3200 214899 xE xE) (xN 2650 2725 242563 xE xE))) (xN 2725 2725 239210 (xN 2650 3900 156144 (xN 2650 3200 214205 (xN 2650 3100 220819 xE xE) xE) (xN 2650 4100 134009 xE xE)) (xN 2725 3200 213390 (xN 2725 2800 235653 xE xE) (xN 2725 3850 164322 xE xE)))) (xN 3000 3900 168155 (xN 2800 3900 162657 (xN 2800 3200 212294 (xN 2800 3100 217864 (xN 2800 2800 232497 xE xE) xE) (xN 2800 3850 166931 xE xE)) (xN 2800 4216 131792 (xN 2800 4100 144009 xE xE) (xN 3000 3200 208124 xE xE))) (xN 3200 3850 173673 (xN 3100 5013 47154 (xN 3100 3850 172946 (xN 3100 3200 205419 xE xE) xE) (xN 3200 3200 202331 xE xE)) (xN 3850 5013 118575 (xN 3200 3900 170851 xE xE) (xN 4100 5013 125753 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT110_valid : tableOK pieceT110 = true := by decide +kernel
def pieceTree110 : FiniteTree := yS 2 2650 (yV 1 3) (yS 0 1150 (yS 7 4100 (yY 2 4) (yS 5 3100 (yV 1 3) (yS 4 3100 (yV 1 3) (yS 3 2725 (yV 1 3) (yS 1 1675 (yS 2 2725 (yV 1 3) (yS 6 3850 (yY 2 4) yC)) (yV 1 3)))))) (yS 7 4100 (yY 2 4) (yS 5 3100 (yV 1 3) (yS 4 3100 (yV 1 3) (yS 3 2725 (yV 1 3) (yS 1 1675 (yS 2 2725 (yV 1 3) (yS 6 3850 (yY 2 4) yC)) (yV 1 3)))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree110_ok : check6 pieceT110 pieceB110 pieceTree110 = true := by decide +kernel
theorem pieceQ110 : NoBox pieceB110 := check6_sound pieceT110 pieceTree110 pieceT110_valid pieceB110 pieceTree110_ok
def pieceB111 : Box := packedBox #[1000,1600,2500,2800,3000,3000,3800,4000] #[1300,1750,2800,3000,3200,3200,3900,4216]
def pieceT111: TickTable := xN 2650 3850 161162 (xN 1625 3200 174226 (xN 1225 2625 260760 (xN 1150 2575 267372 (xN 1100 1675 498372 (xN 1075 2575 260279 (xN 1075 1675 503125 xE xE) (xN 1075 2650 237965 xE xE)) (xN 1150 1625 502842 (xN 1100 2650 241382 xE xE) (xN 1150 1675 489172 xE xE))) (xN 1225 1625 488467 (xN 1150 2625 254149 (xN 1150 2600 260806 xE xE) (xN 1150 2650 247389 xE xE)) (xN 1225 2600 266780 (xN 1225 1675 476030 xE xE) xE))) (xN 1600 2600 279169 (xN 1300 2575 276707 (xN 1300 1625 474875 (xN 1225 2650 254662 xE xE) (xN 1300 1675 463538 xE xE)) (xN 1300 2650 260253 (xN 1300 2600 271279 xE xE) (xN 1600 2575 283079 xE xE))) (xN 1600 3150 181661 (xN 1600 2650 271267 (xN 1600 2625 275232 xE xE) (xN 1600 3100 191967 xE xE)) (xN 1625 2650 271591 (xN 1600 3200 170851 xE xE) xE)))) (xN 2575 3850 157374 (xN 1750 3200 188007 (xN 1675 2650 272031 (xN 1675 2600 279347 (xN 1675 2575 282969 xE xE) (xN 1675 2625 275702 xE xE)) (xN 1675 3200 180307 (xN 1675 3150 189979 xE xE) (xN 1750 3100 205198 xE xE))) (xN 2575 2950 231985 (xN 2500 3200 214899 (xN 2500 3000 230052 xE xE) (xN 2575 2850 238293 xE xE)) (xN 2575 3200 214716 (xN 2575 3000 228705 xE xE) xE))) (xN 2625 4216 116608 (xN 2575 4175 117156 (xN 2575 4100 127615 (xN 2575 3900 151916 xE xE) (xN 2575 4150 120746 xE xE)) (xN 2600 4216 113896 (xN 2600 3825 161293 xE xE) (xN 2625 3850 159973 xE xE))) (xN 2650 3000 227085 (xN 2650 2900 233011 (xN 2650 2850 235847 xE xE) (xN 2650 2950 230090 xE xE)) (xN 2650 3825 163605 (xN 2650 3200 214205 xE xE) xE))))) (xN 2900 4216 138181 (xN 2800 3150 215122 (xN 2725 3825 166578 (xN 2650 4175 124623 (xN 2650 4100 134009 (xN 2650 3900 156144 xE xE) (xN 2650 4150 127832 xE xE)) (xN 2725 2900 230603 (xN 2650 4216 119164 xE xE) (xN 2725 3200 213390 xE xE))) (xN 2800 2900 227970 (xN 2725 4175 130915 (xN 2725 3900 159696 xE xE) (xN 2725 4216 126004 xE xE)) (xN 2800 3100 217864 (xN 2800 3000 223090 xE xE) xE))) (xN 2850 2900 226094 (xN 2800 4100 144009 (xN 2800 3850 166931 (xN 2800 3200 212294 xE xE) (xN 2800 3900 162657 xE xE)) (xN 2800 4175 136250 (xN 2800 4150 138890 xE xE) (xN 2800 4216 131792 xE xE))) (xN 2900 3200 210426 (xN 2900 2900 224124 (xN 2850 3200 211416 xE xE) (xN 2900 3150 212927 xE xE)) (xN 2900 4175 142137 (xN 2900 4150 144487 xE xE) xE)))) (xN 3100 5013 47154 (xN 3000 4100 153069 (xN 3000 3000 216345 (xN 2950 4175 144632 (xN 2950 3200 209327 xE xE) (xN 2950 4216 140894 xE xE)) (xN 3000 3150 210312 (xN 3000 3100 212413 xE xE) (xN 3000 3200 208124 xE xE))) (xN 3100 3200 205419 (xN 3000 4175 146864 (xN 3000 4150 148969 xE xE) (xN 3000 4216 143326 xE xE)) (xN 3100 3900 169811 (xN 3100 3850 172946 xE xE) xE))) (xN 3200 3850 173673 (xN 3150 3900 170404 (xN 3150 3825 174831 (xN 3150 3200 203922 xE xE) (xN 3150 3850 173379 xE xE)) (xN 3200 3200 202331 (xN 3150 5013 58353 xE xE) (xN 3200 3825 175048 xE xE))) (xN 4100 5013 125753 (xN 3825 5013 117623 (xN 3200 3900 170851 xE xE) (xN 3850 5013 118575 xE xE)) (xN 4175 5013 127195 (xN 4150 5013 126746 xE xE) xE)))))
set_option maxRecDepth 60000 in
theorem pieceT111_valid : tableOK pieceT111 = true := by decide +kernel
def pieceTree111 : FiniteTree := yS 4 3100 (yY 1 3) (yS 2 2650 (yS 1 1675 (yS 0 1150 (yS 0 1075 yR (yS 7 4100 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 0 1100 (yY 0 1) (yY 0 1)))) (yS 2 2575 (yY 0 1) (yS 7 4100 (yY 2 4) (yS 4 3150 (yY 1 3) (yS 3 2900 (yS 3 2850 (yY 1 3) (yS 0 1225 (yS 1 1625 (yY 0 1) (yV 1 3)) (yS 1 1625 (yY 0 1) (yV 1 3)))) (yS 6 3850 (yS 0 1225 (yS 7 4150 (yY 2 4) (yS 3 2950 (yS 1 1625 (yY 0 1) (yY 1 3)) (yS 7 4175 (yY 2 4) (yS 2 2600 (yY 0 1) (yS 2 2625 (yY 0 1) (yY 2 4)))))) (yS 7 4150 (yY 2 4) (yS 3 2950 (yS 1 1625 (yY 0 1) (yY 1 3)) (yS 7 4175 (yY 2 4) (yS 2 2600 (yY 0 1) (yS 6 3825 (yY 2 4) yC)))))) yC)))))) (yV 1 3)) (yS 7 4100 (yY 2 4) (yS 0 1150 (yS 7 4150 (yY 2 4) (yS 3 2900 (yS 1 1675 (yS 2 2725 (yS 1 1625 yR (yY 1 3)) (yY 2 4)) (yV 1 3)) (yS 6 3850 (yY 2 4) yC))) (yS 7 4150 (yY 2 4) (yS 3 2900 (yS 1 1675 (yS 2 2725 (yS 4 3150 (yY 1 3) (yS 0 1225 (yS 7 4175 (yY 2 4) (yS 6 3850 (yS 6 3825 (yY 2 4) yC) yC)) (yS 7 4175 (yY 2 4) (yS 6 3850 (yS 6 3825 (yY 2 4) yC) yC)))) (yY 2 4)) (yV 1 3)) (yS 6 3850 (yY 2 4) yC))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree111_ok : check6 pieceT111 pieceB111 pieceTree111 = true := by decide +kernel
theorem pieceQ111 : NoBox pieceB111 := check6_sound pieceT111 pieceTree111 pieceT111_valid pieceB111 pieceTree111_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB112 : Box := packedBox #[1000,1750,2500,2600,3000,3000,3800,4000] #[1300,1900,2800,3000,3200,3200,3900,4216]
def pieceT112: TickTable := xN 2600 3000 228195 (xN 1900 3200 199448 (xN 1750 3200 188007 xE xE) (xN 2500 3200 214899 xE xE)) (xN 3000 3000 216345 (xN 2800 3200 212294 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT112_valid : tableOK pieceT112 = true := by decide +kernel
def pieceTree112 : FiniteTree := yV 1 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree112_ok : check6 pieceT112 pieceB112 pieceTree112 = true := by decide +kernel
theorem pieceQ112 : NoBox pieceB112 := check6_sound pieceT112 pieceTree112 pieceT112_valid pieceB112 pieceTree112_ok
def pieceB113 : Box := packedBox #[1300,1600,2500,2600,3000,3000,3800,4000] #[1600,1900,2800,3000,3200,3200,3900,4216]
def pieceT113: TickTable := xN 1900 3200 199448 (xN 1600 3200 170851 (xN 1600 3000 211374 (xN 1300 3200 97845 xE xE) xE) (xN 1900 3000 227508 xE xE)) (xN 2800 3000 223090 (xN 2500 3200 214899 (xN 2500 3000 230052 xE xE) xE) (xN 2800 3200 212294 xE xE))
set_option maxRecDepth 60000 in
theorem pieceT113_valid : tableOK pieceT113 = true := by decide +kernel
def pieceTree113 : FiniteTree := yY 0 4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree113_ok : check6 pieceT113 pieceB113 pieceTree113 = true := by decide +kernel
theorem pieceQ113 : NoBox pieceB113 := check6_sound pieceT113 pieceTree113 pieceT113_valid pieceB113 pieceTree113_ok
def pieceB114 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3800,4000] #[1600,1900,2800,3000,3200,3400,3900,4216]
def pieceT114: TickTable := xN 2600 4050 136156 (xN 1675 3250 170182 (xN 1450 2650 267625 (xN 1300 2650 260253 (xN 1150 2575 267372 (xN 1000 2575 250956 (xN 1000 1750 494056 xE xE) (xN 1150 1750 469333 xE xE)) (xN 1150 2800 203965 (xN 1150 2700 233518 xE xE) (xN 1300 2575 276707 xE xE))) (xN 1300 3100 139339 (xN 1300 2800 225386 (xN 1300 2700 248963 xE xE) (xN 1300 3000 171896 xE xE)) (xN 1300 3250 68954 (xN 1300 3200 97845 xE xE) xE))) (xN 1600 2800 246750 (xN 1450 3200 144311 (xN 1450 3000 195976 (xN 1450 2800 238663 xE xE) (xN 1450 3100 171769 xE xE)) (xN 1600 2575 283079 (xN 1450 3250 128703 xE xE) (xN 1600 2650 271267 xE xE))) (xN 1600 3200 170851 (xN 1600 3000 211374 (xN 1600 2900 229533 xE xE) (xN 1600 3100 191967 xE xE)) (xN 1600 3300 147255 (xN 1600 3250 159431 xE xE) xE)))) (xN 2500 2900 237100 (xN 1750 3300 169406 (xN 1750 2900 236613 (xN 1750 2650 272216 (xN 1750 2575 282356 xE xE) (xN 1750 2800 251242 xE xE)) (xN 1750 3200 188007 (xN 1750 3100 205198 xE xE) (xN 1750 3250 178911 xE xE))) (xN 1900 3250 191913 (xN 1900 2800 253097 (xN 1900 2650 271129 xE xE) (xN 1900 3200 199448 xE xE)) (xN 2500 2800 243812 (xN 1900 3300 184119 xE xE) xE))) (xN 2575 3850 157374 (xN 2500 3300 206753 (xN 2500 3200 214899 (xN 2500 3000 230052 xE xE) (xN 2500 3250 210876 xE xE)) (xN 2500 4050 127281 (xN 2500 3900 146899 xE xE) (xN 2575 3200 214716 xE xE))) (xN 2600 3100 221564 (xN 2575 4050 134123 (xN 2575 3900 151916 xE xE) (xN 2575 4100 127615 xE xE)) (xN 2600 3250 210953 (xN 2600 3200 214581 xE xE) xE))))) (xN 2900 4050 153461 (xN 2700 3300 207083 (xN 2650 3850 161162 (xN 2650 3200 214205 (xN 2650 2900 233011 (xN 2650 2800 238597 xE xE) (xN 2650 3000 227085 xE xE)) (xN 2650 3300 207231 (xN 2650 3250 210764 xE xE) (xN 2650 3400 199878 xE xE))) (xN 2700 2800 236658 (xN 2650 4050 139898 (xN 2650 3900 156144 xE xE) (xN 2650 4100 134009 xE xE)) (xN 2700 3250 210434 (xN 2700 3100 219951 xE xE) xE))) (xN 2800 3300 206376 (xN 2800 3000 223090 (xN 2700 4100 137714 (xN 2700 4050 143247 xE xE) (xN 2800 2800 232497 xE xE)) (xN 2800 3200 212294 (xN 2800 3100 217864 xE xE) (xN 2800 3250 209379 xE xE))) (xN 2800 4100 144009 (xN 2800 3900 162657 (xN 2800 3400 200103 xE xE) (xN 2800 4050 148929 xE xE)) (xN 2900 3300 205164 (xN 2900 3250 207838 xE xE) xE)))) (xN 3100 3900 169811 (xN 3000 3900 168155 (xN 3000 3000 216345 (xN 2950 3300 204381 (xN 2900 4100 149056 xE xE) (xN 2950 4050 155356 xE xE)) (xN 3000 3250 205849 (xN 3000 3100 212413 xE xE) (xN 3000 3300 203488 xE xE))) (xN 3100 3300 201384 (xN 3000 4100 153069 (xN 3000 4050 157030 xE xE) (xN 3100 3250 203445 xE xE)) (xN 3100 3850 172946 (xN 3100 3400 197001 xE xE) xE))) (xN 3250 5013 74643 (xN 3200 3400 195073 (xN 3200 3250 200650 (xN 3100 5013 47154 xE xE) (xN 3200 3300 198879 xE xE)) (xN 3200 3900 170851 (xN 3200 3850 173673 xE xE) (xN 3200 5013 67232 xE xE))) (xN 4000 5013 123352 (xN 3800 5013 116621 (xN 3300 5013 81005 xE xE) (xN 3850 5013 118575 xE xE)) (xN 4100 5013 125753 (xN 4050 5013 124624 xE xE) xE)))))
set_option maxRecDepth 60000 in
theorem pieceT114_valid : tableOK pieceT114 = true := by decide +kernel
def pieceTree114 : FiniteTree := yS 0 1300 (yS 7 4100 (yS 3 2800 (yS 5 3300 (yS 2 2650 (yS 1 1750 (yS 0 1150 (yS 4 3100 (yY 1 3) (yS 3 2700 (yS 5 3250 (yS 2 2575 (yY 0 1) (yS 7 4050 (yY 2 4) yC)) yC) (yS 2 2575 (yY 0 1) (yS 1 1675 (yS 6 3850 (yY 2 4) yC) (yS 5 3250 (yV 1 3) yC))))) (yS 3 2700 (yV 0 2) (yS 4 3100 (yY 1 3) (yS 2 2575 (yY 0 2) (yS 1 1675 (yS 6 3850 (yY 2 4) yC) (yS 5 3250 (yV 1 3) yC)))))) (yY 1 3)) (yS 5 3250 (yY 2 4) yC)) yC) (yS 5 3300 (yS 2 2650 (yS 5 3250 (yS 1 1750 (yS 4 3100 (yY 1 3) (yS 0 1150 (yS 2 2575 (yY 0 1) (yS 3 2900 (yY 2 4) (yY 2 4))) (yS 7 4050 (yS 3 2900 (yY 2 4) (yY 2 4)) yC))) (yV 1 3)) yC) (yY 2 4)) yC)) yC) (yS 7 4100 (yS 3 2800 (yS 0 1450 (yS 2 2650 (yY 0 2) (yS 7 4050 (yS 1 1750 (yS 4 3100 (yV 0 3) (yY 2 4)) (yS 4 3100 (yV 0 3) (yY 2 4))) yC)) (yV 0 3)) (yS 5 3300 (yS 2 2650 (yS 0 1450 (yS 1 1750 (yS 4 3100 (yY 0 3) (yS 3 2900 (yS 5 3250 (yY 0 4) yC) (yS 7 4050 (yS 2 2575 (yS 3 2950 (yY 2 4) (yY 2 4)) (yY 2 4)) yC))) (yS 5 3250 (yV 1 3) yC)) (yY 0 3)) (yY 2 4)) yC)) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree114_ok : check6 pieceT114 pieceB114 pieceTree114 = true := by decide +kernel
theorem pieceQ114 : NoBox pieceB114 := check6_sound pieceT114 pieceTree114 pieceT114_valid pieceB114 pieceTree114_ok
def pieceB115 : Box := packedBox #[1000,1900,2500,2600,3000,3000,3800,4000] #[1600,2200,2800,3000,3200,3400,3900,4216]
def pieceT115: TickTable := xN 2650 3200 214205 (xN 2200 3400 188979 (xN 1900 3400 167601 (xN 1900 3300 184119 (xN 1900 3200 199448 xE xE) xE) (xN 2200 3300 200629 (xN 2200 3200 211667 xE xE) xE)) (xN 2600 3200 214581 (xN 2500 3400 198185 (xN 2500 3000 230052 xE xE) xE) (xN 2650 3000 227085 (xN 2650 2825 237233 xE xE) xE))) (xN 2825 3200 211869 (xN 2800 3200 212294 (xN 2800 2825 231399 (xN 2650 3400 199878 xE xE) xE) (xN 2825 3000 222333 (xN 2800 3400 200103 xE xE) xE)) (xN 3300 5013 81005 (xN 3000 3200 208124 (xN 3000 3000 216345 xE xE) xE) (xN 4000 5013 123352 (xN 3800 5013 116621 xE xE) xE)))
set_option maxRecDepth 60000 in
theorem pieceT115_valid : tableOK pieceT115 = true := by decide +kernel
def pieceTree115 : FiniteTree := yS 2 2650 (yY 1 3) (yS 0 1300 (yS 5 3200 (yV 1 3) (yS 3 2825 (yY 1 3) (yS 5 3300 (yV 1 3) yC))) (yS 5 3200 (yV 1 3) (yS 3 2825 (yY 1 3) (yS 5 3300 (yV 1 3) yC))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree115_ok : check6 pieceT115 pieceB115 pieceTree115 = true := by decide +kernel
theorem pieceQ115 : NoBox pieceB115 := check6_sound pieceT115 pieceTree115 pieceT115_valid pieceB115 pieceTree115_ok
def pieceB116 : Box := packedBox #[1000,1600,2500,2600,3000,3000,3900,4000] #[1600,2200,2800,3000,3200,3400,4000,4216]
def pieceT116: TickTable := xN 2650 3200 214205 (xN 1625 2650 271591 (xN 1300 1675 463538 (xN 1150 2575 267372 (xN 1150 1625 502842 (xN 1075 2575 260279 (xN 1075 1675 503125 xE xE) xE) (xN 1150 1675 489172 xE xE)) (xN 1225 2650 254662 (xN 1225 1625 488467 (xN 1150 2650 247389 xE xE) xE) (xN 1300 1625 474875 xE xE))) (xN 1600 2650 271267 (xN 1300 3200 97845 (xN 1300 2650 260253 (xN 1300 2575 276707 xE xE) xE) (xN 1600 2575 283079 xE xE)) (xN 1600 3100 191967 (xN 1600 3000 211374 xE xE) (xN 1600 3200 170851 xE xE)))) (xN 2500 3200 214899 (xN 1750 3200 188007 (xN 1675 3200 180307 (xN 1675 2575 282969 (xN 1625 3200 174226 xE xE) xE) (xN 1750 3100 205198 xE xE)) (xN 2200 3200 211667 (xN 1900 3200 199448 (xN 1900 3000 227508 xE xE) xE) (xN 2500 3000 230052 xE xE))) (xN 2600 3000 228195 (xN 2575 4050 134123 (xN 2575 4000 140318 (xN 2575 3200 214716 xE xE) xE) (xN 2600 2800 240438 xE xE)) (xN 2650 3000 227085 (xN 2650 2800 238597 xE xE) (xN 2650 3100 220819 xE xE))))) (xN 3000 3000 216345 (xN 2800 3000 223090 (xN 2725 3200 213390 (xN 2650 4050 139898 (xN 2650 4000 145533 (xN 2650 3950 150941 xE xE) xE) (xN 2650 4100 134009 xE xE)) (xN 2800 2800 232497 (xN 2725 4100 139420 (xN 2725 4000 149944 xE xE) xE) (xN 2800 2900 227970 xE xE))) (xN 2800 4100 144009 (xN 2800 3950 158239 (xN 2800 3200 212294 (xN 2800 3100 217864 xE xE) xE) (xN 2800 4000 153668 xE xE)) (xN 2900 3200 210426 (xN 2900 2900 224124 xE xE) (xN 2900 4050 153461 xE xE)))) (xN 3200 3200 202331 (xN 3000 4050 157030 (xN 3000 3950 164566 (xN 3000 3200 208124 (xN 3000 3100 212413 xE xE) xE) (xN 3000 4000 160860 xE xE)) (xN 3100 4000 163230 (xN 3100 3200 205419 (xN 3000 4100 153069 xE xE) xE) (xN 3100 5013 47154 xE xE))) (xN 3950 5013 121927 (xN 3200 5013 67232 (xN 3200 4000 164922 (xN 3200 3950 167936 xE xE) xE) (xN 3900 5013 120338 xE xE)) (xN 4050 5013 124624 (xN 4000 5013 123352 xE xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT116_valid : tableOK pieceT116 = true := by decide +kernel
def pieceTree116 : FiniteTree := yS 1 1900 (yS 5 3200 (yS 0 1300 (yS 1 1750 (yS 3 2800 (yS 2 2650 (yV 1 3) (yS 0 1150 (yS 7 4100 (yS 5 3100 (yV 1 3) (yS 2 2725 (yV 1 3) (yY 2 4))) yC) (yS 7 4100 (yS 5 3100 (yV 1 3) (yS 2 2725 (yV 1 3) (yY 2 4))) yC))) (yS 7 4100 (yS 2 2650 (yS 4 3100 (yY 1 3) (yS 0 1150 (yS 1 1675 (yS 3 2900 (yS 1 1625 yR (yV 1 3)) (yS 0 1075 yR (yS 2 2575 (yY 0 1) (yS 7 4050 (yY 2 4) yC)))) (yV 1 3)) (yS 1 1675 (yS 3 2900 (yS 2 2575 (yY 0 1) (yS 0 1225 (yS 1 1625 (yY 0 1) (yV 1 3)) (yS 1 1625 (yY 0 1) (yV 1 3)))) (yS 2 2575 (yY 0 1) (yS 0 1225 (yS 7 4050 (yY 2 4) yC) (yS 7 4050 (yY 2 4) yC)))) (yV 1 3)))) (yS 6 3950 (yY 2 4) yC)) yC)) (yV 1 3)) (yY 0 4)) yC) (yS 5 3200 (yV 1 3) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree116_ok : check6 pieceT116 pieceB116 pieceTree116 = true := by decide +kernel
theorem pieceQ116 : NoBox pieceB116 := check6_sound pieceT116 pieceTree116 pieceT116_valid pieceB116 pieceTree116_ok
def pieceB117 : Box := packedBox #[1000,1600,2200,2600,3200,3200,3800,4000] #[1600,2200,2800,3000,3400,3400,4000,4216]
def pieceT117: TickTable := xN 3800 5013 116621 (xN 3200 5013 67232 xE xE) (xN 4000 5013 123352 xE xE)
set_option maxRecDepth 60000 in
theorem pieceT117_valid : tableOK pieceT117 = true := by decide +kernel
def pieceTree117 : FiniteTree := yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree117_ok : check6 pieceT117 pieceB117 pieceTree117 = true := by decide +kernel
theorem pieceQ117 : NoBox pieceB117 := check6_sound pieceT117 pieceTree117 pieceT117_valid pieceB117 pieceTree117_ok
def pieceB118 : Box := packedBox #[1000,1600,2200,3000,3000,3000,3800,4000] #[1600,2200,2500,3200,3400,3400,4000,4216]
def pieceT118: TickTable := xN 1825 2425 299610 (xN 1375 2500 294256 (xN 1150 2425 305269 (xN 1000 2500 274765 (xN 1000 2050 405193 (xN 1000 1900 448559 (xN 1000 1750 494056 xE xE) xE) (xN 1000 2350 319660 xE xE)) (xN 1150 1825 450144 (xN 1075 2500 281570 (xN 1075 1900 439881 xE xE) xE) (xN 1150 1900 431460 xE xE))) (xN 1300 2050 384420 (xN 1300 1825 430904 (xN 1300 1750 446995 (xN 1150 2500 286598 xE xE) xE) (xN 1300 1900 415168 xE xE)) (xN 1300 2500 292706 (xN 1300 2425 308360 (xN 1300 2350 323763 xE xE) xE) (xN 1375 1825 421682 xE xE)))) (xN 1600 2350 317322 (xN 1450 2500 295024 (xN 1450 1900 399353 (xN 1450 1750 426190 (xN 1375 3250 105274 xE xE) xE) (xN 1450 2425 308332 xE xE)) (xN 1450 3300 111144 (xN 1450 3250 128703 (xN 1450 3200 144311 xE xE) xE) (xN 1600 1900 383793 xE xE))) (xN 1750 2500 292310 (xN 1600 3300 147255 (xN 1600 3200 170851 (xN 1600 2500 294664 xE xE) xE) (xN 1750 2425 302107 xE xE)) (xN 1750 3250 178911 (xN 1750 3200 188007 (xN 1750 3100 205198 xE xE) xE) (xN 1750 3300 169406 xE xE))))) (xN 2350 3300 204677 (xN 1900 3250 191913 (xN 1900 2350 305093 (xN 1825 3250 186053 (xN 1825 3200 194304 (xN 1825 2500 290531 xE xE) xE) (xN 1825 3300 177483 xE xE)) (xN 1900 3100 213849 (xN 1900 2500 288407 (xN 1900 2425 296815 xE xE) xE) (xN 1900 3200 199448 xE xE))) (xN 2200 3250 206218 (xN 2050 3300 194058 (xN 2050 2350 297467 (xN 1900 3300 184119 xE xE) xE) (xN 2200 3200 211667 xE xE)) (xN 2350 3200 214157 (xN 2350 3100 223197 (xN 2200 3300 200629 xE xE) xE) (xN 2350 3250 209475 xE xE)))) (xN 3100 5013 47154 (xN 2500 3300 206753 (xN 2500 3200 214899 (xN 2500 3100 222658 (xN 2425 3200 214725 xE xE) xE) (xN 2500 3250 210876 xE xE)) (xN 3100 3100 209099 (xN 3000 3200 208124 (xN 3000 3100 212413 xE xE) xE) (xN 3100 3200 205419 xE xE))) (xN 3800 5013 116621 (xN 3250 5013 74643 (xN 3200 5013 67232 (xN 3200 3200 202331 xE xE) xE) (xN 3300 5013 81005 xE xE)) (xN 4050 5013 124624 (xN 4000 5013 123352 (xN 3900 5013 120338 xE xE) xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT118_valid : tableOK pieceT118 = true := by decide +kernel
def pieceTree118 : FiniteTree := yS 4 3200 (yS 1 1900 (yS 2 2350 (yY 0 1) (yS 0 1300 (yS 1 1750 (yY 0 1) (yS 5 3200 (yV 1 3) (yS 7 4100 (yS 0 1150 (yS 0 1075 (yY 0 1) (yY 0 1)) (yS 5 3300 (yS 6 3900 (yS 4 3100 (yY 1 3) (yS 3 3100 (yS 1 1825 (yY 0 1) (yY 1 3)) (yS 1 1825 (yY 0 1) (yS 2 2425 (yY 0 1) (yS 5 3250 (yV 1 3) yC))))) yC) yC)) yC))) (yS 6 3900 (yS 5 3200 (yS 1 1750 (yS 0 1450 (yY 0 1) (yV 0 4)) (yV 1 3)) (yS 7 4100 (yS 1 1750 (yS 0 1450 (yY 0 1) (yS 5 3300 (yY 0 4) yC)) (yS 5 3300 (yS 0 1450 (yS 4 3100 (yY 1 3) (yS 3 3100 (yS 5 3250 (yY 1 3) yC) (yS 2 2425 (yY 0 1) (yS 1 1825 (yS 0 1375 (yY 0 1) (yS 7 4050 (yS 5 3250 (yV 0 4) yC) yC)) (yS 5 3250 (yV 1 3) yC))))) (yV 0 4)) yC)) yC)) (yS 5 3200 (yS 0 1450 (yS 1 1750 (yY 0 1) (yV 1 3)) (yV 0 4)) yC)))) (yS 5 3200 (yV 1 3) (yS 0 1300 (yS 5 3300 (yS 2 2350 (yS 1 2050 (yY 0 1) (yV 1 3)) (yY 1 3)) yC) (yS 5 3300 (yS 2 2350 (yS 5 3250 (yV 1 3) yC) (yY 1 3)) yC)))) yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree118_ok : check6 pieceT118 pieceB118 pieceTree118 = true := by decide +kernel
theorem pieceQ118 : NoBox pieceB118 := check6_sound pieceT118 pieceTree118 pieceT118_valid pieceB118 pieceTree118_ok
def pieceB119 : Box := packedBox #[1000,1600,2500,3000,3000,3000,3800,4000] #[1150,1750,2650,3200,3200,3200,3900,4216]
def pieceT119: TickTable := xN 2575 4175 117156 (xN 1600 3100 191967 (xN 1100 1675 498372 (xN 1075 1675 503125 (xN 1000 2575 250956 (xN 1000 1750 494056 (xN 1000 1700 509966 xE xE) xE) (xN 1000 2625 234316 (xN 1000 2600 242725 xE xE) xE)) (xN 1075 2600 252972 (xN 1075 1750 481325 (xN 1075 1700 495760 xE xE) xE) (xN 1075 2650 237965 (xN 1075 2625 245539 xE xE) xE))) (xN 1150 2600 260806 (xN 1150 1700 482477 (xN 1150 1675 489172 (xN 1100 2650 241382 xE xE) xE) (xN 1150 2575 267372 (xN 1150 1750 469333 xE xE) xE)) (xN 1600 2575 283079 (xN 1150 2650 247389 (xN 1150 2625 254149 xE xE) xE) (xN 1600 2650 271267 xE xE)))) (xN 1750 3150 196754 (xN 1675 3200 180307 (xN 1675 2600 279347 (xN 1600 3200 170851 (xN 1600 3150 181661 xE xE) xE) (xN 1675 2650 272031 (xN 1675 2625 275702 xE xE) xE)) (xN 1750 2575 282356 (xN 1700 3200 183049 (xN 1700 2625 275732 xE xE) xE) (xN 1750 3100 205198 (xN 1750 2600 278999 xE xE) xE))) (xN 2575 3200 214716 (xN 2500 3200 214899 (xN 2500 3100 222658 (xN 1750 3200 188007 xE xE) xE) (xN 2575 3150 218347 (xN 2575 3100 221888 xE xE) xE)) (xN 2575 4100 127615 (xN 2575 3900 151916 (xN 2575 3850 157374 xE xE) xE) (xN 2575 4150 120746 xE xE))))) (xN 3100 4175 150622 (xN 2650 4150 127832 (xN 2650 3100 220819 (xN 2600 4216 113896 (xN 2600 3850 158712 (xN 2600 3200 214581 xE xE) xE) (xN 2625 4216 116608 (xN 2625 3850 159973 xE xE) xE)) (xN 2650 3850 161162 (xN 2650 3200 214205 (xN 2650 3150 217556 xE xE) xE) (xN 2650 4100 134009 (xN 2650 3900 156144 xE xE) xE))) (xN 3100 3100 209099 (xN 3000 3100 212413 (xN 2650 4216 119164 (xN 2650 4175 124623 xE xE) xE) (xN 3000 4100 153069 (xN 3000 3200 208124 xE xE) xE)) (xN 3100 3900 169811 (xN 3100 3200 205419 (xN 3100 3150 207304 xE xE) xE) (xN 3100 4150 152516 xE xE)))) (xN 3175 3850 173543 (xN 3150 3900 170404 (xN 3150 3150 205659 (xN 3100 5013 47154 (xN 3100 4216 147445 xE xE) xE) (xN 3150 3850 173379 (xN 3150 3200 203922 xE xE) xE)) (xN 3150 5013 58353 (xN 3150 4216 149170 (xN 3150 4150 153982 xE xE) xE) (xN 3175 3200 203138 xE xE))) (xN 3200 4150 155262 (xN 3200 3850 173673 (xN 3200 3200 202331 (xN 3175 4216 149956 xE xE) xE) (xN 3200 4100 158590 (xN 3200 3900 170851 xE xE) xE)) (xN 3850 5013 118575 (xN 3200 4216 150694 (xN 3200 4175 153556 xE xE) xE) (xN 4150 5013 126746 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT119_valid : tableOK pieceT119 = true := by decide +kernel
def pieceTree119 : FiniteTree := yS 4 3100 (yY 1 3) (yS 7 4100 (yS 2 2575 (yY 0 1) (yY 2 4)) (yS 2 2575 (yY 0 1) (yS 3 3100 (yS 1 1675 (yS 0 1075 yR (yS 0 1100 (yY 0 1) (yY 0 1))) (yY 1 3)) (yS 5 3150 (yV 1 3) (yS 1 1675 (yS 0 1075 yR (yS 7 4150 (yS 3 3150 (yY 2 4) (yY 2 4)) (yS 0 1100 (yY 0 1) (yY 0 1)))) (yS 4 3150 (yV 1 3) (yS 0 1075 (yS 7 4150 (yY 2 4) (yS 6 3850 (yS 7 4175 (yY 2 4) (yS 3 3150 (yS 2 2600 (yY 0 1) (yS 1 1700 (yS 2 2625 (yY 0 1) (yY 2 4)) (yV 1 3))) (yS 2 2600 (yY 0 1) (yS 1 1700 (yS 2 2625 (yY 0 1) (yY 2 4)) (yS 3 3175 (yY 2 4) (yY 2 4)))))) yC)) (yS 7 4150 (yY 2 4) (yS 6 3850 (yS 7 4175 (yY 2 4) (yS 3 3150 (yS 2 2600 (yY 0 1) (yS 1 1700 (yS 2 2625 (yY 0 1) (yY 2 4)) (yV 1 3))) (yS 2 2600 (yY 0 1) (yS 1 1700 (yS 2 2625 (yY 0 1) (yY 2 4)) (yS 3 3175 (yY 2 4) (yY 2 4)))))) yC)))))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree119_ok : check6 pieceT119 pieceB119 pieceTree119 = true := by decide +kernel
theorem pieceQ119 : NoBox pieceB119 := check6_sound pieceT119 pieceTree119 pieceT119_valid pieceB119 pieceTree119_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB120 : Box := packedBox #[1150,1600,2500,3000,3000,3000,3800,4000] #[1300,1750,2650,3100,3100,3200,3900,4216]
def pieceT120: TickTable := xN 2500 3200 214899 (xN 1750 3100 205198 (xN 1600 3200 170851 (xN 1600 3100 191967 xE xE) xE) (xN 2500 3100 222658 (xN 1750 3200 188007 xE xE) xE)) (xN 3000 3100 212413 (xN 2650 3200 214205 (xN 2650 3100 220819 xE xE) xE) (xN 3100 3100 209099 xE xE))
set_option maxRecDepth 60000 in
theorem pieceT120_valid : tableOK pieceT120 = true := by decide +kernel
def pieceTree120 : FiniteTree := yY 1 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree120_ok : check6 pieceT120 pieceB120 pieceTree120 = true := by decide +kernel
theorem pieceQ120 : NoBox pieceB120 := check6_sound pieceT120 pieceTree120 pieceT120_valid pieceB120 pieceTree120_ok
def pieceB121 : Box := packedBox #[1150,1600,2500,3000,3100,3100,3800,4000] #[1300,1750,2650,3200,3200,3200,3900,4100]
def pieceT121: TickTable := xN 2575 4100 127615 (xN 1300 1750 446995 (xN 1225 1750 457928 (xN 1150 2575 267372 (xN 1150 1750 469333 xE xE) xE) (xN 1225 2575 272731 xE xE)) (xN 1750 2575 282356 (xN 1600 2575 283079 (xN 1300 2575 276707 xE xE) xE) (xN 2575 3900 151916 xE xE))) (xN 3100 3200 205419 (xN 3000 3200 208124 (xN 2650 4100 134009 (xN 2650 3900 156144 xE xE) xE) (xN 3000 4100 153069 xE xE)) (xN 3200 3900 170851 (xN 3200 3200 202331 (xN 3100 3900 169811 xE xE) xE) (xN 3200 4100 158590 xE xE)))
set_option maxRecDepth 60000 in
theorem pieceT121_valid : tableOK pieceT121 = true := by decide +kernel
def pieceTree121 : FiniteTree := yS 2 2575 (yS 3 3100 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 0 1225 (yY 0 1) (yY 0 1))) (yY 2 4)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree121_ok : check6 pieceT121 pieceB121 pieceTree121 = true := by decide +kernel
theorem pieceQ121 : NoBox pieceB121 := check6_sound pieceT121 pieceTree121 pieceT121_valid pieceB121 pieceTree121_ok
def pieceB122 : Box := packedBox #[1150,1600,2500,3000,3100,3100,3800,4100] #[1300,1750,2650,3150,3150,3150,3900,4216]
def pieceT122: TickTable := xN 2650 3150 217556 (xN 1750 3150 196754 (xN 1600 3150 181661 xE xE) (xN 2500 3150 218825 xE xE)) (xN 3150 3150 205659 (xN 3000 3150 210312 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT122_valid : tableOK pieceT122 = true := by decide +kernel
def pieceTree122 : FiniteTree := yV 1 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree122_ok : check6 pieceT122 pieceB122 pieceTree122 = true := by decide +kernel
theorem pieceQ122 : NoBox pieceB122 := check6_sound pieceT122 pieceTree122 pieceT122_valid pieceB122 pieceTree122_ok
def pieceB123 : Box := packedBox #[1150,1600,2500,3000,3100,3150,3800,4100] #[1300,1750,2650,3100,3200,3200,3900,4216]
def pieceT123: TickTable := xN 2575 3850 157374 (xN 1600 2575 283079 (xN 1225 1625 488467 (xN 1150 2650 247389 (xN 1150 2575 267372 (xN 1150 1675 489172 (xN 1150 1625 502842 xE xE) xE) (xN 1150 2625 254149 (xN 1150 2600 260806 xE xE) xE)) (xN 1175 2625 256550 (xN 1175 2600 262983 (xN 1175 1675 484710 xE xE) xE) (xN 1175 2650 250026 xE xE))) (xN 1300 1625 474875 (xN 1225 2625 260760 (xN 1225 2600 266780 (xN 1225 1675 476030 xE xE) xE) (xN 1225 2650 254662 xE xE)) (xN 1300 2600 271279 (xN 1300 2575 276707 (xN 1300 1675 463538 xE xE) xE) (xN 1300 2650 260253 xE xE)))) (xN 1675 2600 279347 (xN 1625 2625 275455 (xN 1600 2650 271267 (xN 1600 2625 275232 (xN 1600 2600 279169 xE xE) xE) (xN 1625 2600 279292 xE xE)) (xN 1625 3200 174226 (xN 1625 3150 184627 (xN 1625 2650 271591 xE xE) xE) (xN 1675 2575 282969 xE xE))) (xN 1750 3200 188007 (xN 1675 3150 189979 (xN 1675 2650 272031 (xN 1675 2625 275702 xE xE) xE) (xN 1675 3200 180307 xE xE)) (xN 2575 3100 221888 (xN 2500 3200 214899 (xN 2500 3100 222658 xE xE) xE) (xN 2575 3200 214716 xE xE))))) (xN 3050 4216 145503 (xN 2650 3850 161162 (xN 2625 3850 159973 (xN 2600 3825 161293 (xN 2575 4175 117156 (xN 2575 4150 120746 xE xE) xE) (xN 2600 4216 113896 xE xE)) (xN 2650 3200 214205 (xN 2650 3100 220819 (xN 2625 4216 116608 xE xE) xE) (xN 2650 3825 163605 xE xE))) (xN 3000 3200 208124 (xN 2650 4216 119164 (xN 2650 4175 124623 (xN 2650 4150 127832 xE xE) xE) (xN 3000 3150 210312 xE xE)) (xN 3000 4216 143326 (xN 3000 4175 146864 (xN 3000 4150 148969 xE xE) xE) (xN 3050 3200 206821 xE xE)))) (xN 3150 3825 174831 (xN 3100 4150 152516 (xN 3100 3200 205419 (xN 3100 3150 207304 (xN 3050 5013 31183 xE xE) xE) (xN 3100 3850 172946 xE xE)) (xN 3100 5013 47154 (xN 3100 4216 147445 (xN 3100 4175 150622 xE xE) xE) (xN 3150 3200 203922 xE xE))) (xN 3200 3850 173673 (xN 3200 3200 202331 (xN 3150 5013 58353 (xN 3150 3850 173379 xE xE) xE) (xN 3200 3825 175048 xE xE)) (xN 4100 5013 125753 (xN 3850 5013 118575 (xN 3825 5013 117623 xE xE) xE) (xN 4175 5013 127195 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT123_valid : tableOK pieceT123 = true := by decide +kernel
def pieceTree123 : FiniteTree := yS 1 1675 (yS 2 2575 (yY 0 1) (yS 6 3850 (yS 0 1225 (yS 7 4150 (yY 2 4) (yS 4 3150 (yS 1 1625 (yY 0 1) (yY 1 3)) (yS 7 4175 (yY 2 4) (yS 3 3050 (yS 0 1175 (yY 0 1) (yS 2 2600 (yY 0 1) (yS 2 2625 (yY 0 1) (yY 2 4)))) (yS 2 2600 (yY 0 1) (yS 1 1625 (yY 0 1) (yS 2 2625 (yY 0 1) (yY 2 4)))))))) (yS 7 4150 (yY 2 4) (yS 4 3150 (yS 1 1625 (yY 0 1) (yY 1 3)) (yS 7 4175 (yY 2 4) (yS 3 3050 (yS 1 1625 (yY 0 1) (yS 2 2600 (yY 0 1) (yS 6 3825 (yY 2 4) yC))) (yS 2 2600 (yY 0 1) (yS 1 1625 (yY 0 1) (yS 6 3825 (yY 2 4) yC)))))))) yC)) (yY 1 3)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree123_ok : check6 pieceT123 pieceB123 pieceTree123 = true := by decide +kernel
theorem pieceQ123 : NoBox pieceB123 := check6_sound pieceT123 pieceTree123 pieceT123_valid pieceB123 pieceTree123_ok
def pieceB124 : Box := packedBox #[1150,1600,2500,3100,3100,3150,3800,4100] #[1300,1750,2650,3200,3200,3200,3900,4216]
def pieceT124: TickTable := xN 2575 4150 120746 (xN 1300 1700 457967 (xN 1200 1675 480331 (xN 1150 2650 247389 (xN 1150 1750 469333 (xN 1150 1700 482477 (xN 1150 1675 489172 xE xE) xE) (xN 1150 2600 260806 (xN 1150 2575 267372 xE xE) xE)) (xN 1175 2650 250026 (xN 1175 2600 262983 (xN 1175 1675 484710 xE xE) xE) (xN 1200 1625 493163 xE xE))) (xN 1225 2575 272731 (xN 1225 1675 476030 (xN 1225 1625 488467 (xN 1200 2650 252444 xE xE) xE) (xN 1225 1750 457928 (xN 1225 1700 469927 xE xE) xE)) (xN 1300 1625 474875 (xN 1225 2650 254662 (xN 1225 2600 266780 xE xE) xE) (xN 1300 1675 463538 xE xE)))) (xN 1675 2650 272031 (xN 1600 2600 279169 (xN 1300 2600 271279 (xN 1300 2575 276707 (xN 1300 1750 446995 xE xE) xE) (xN 1600 2575 283079 (xN 1300 2650 260253 xE xE) xE)) (xN 1625 2650 271591 (xN 1625 2600 279292 (xN 1600 2650 271267 xE xE) xE) (xN 1675 2600 279347 xE xE))) (xN 1750 3200 188007 (xN 1700 3200 183049 (xN 1700 2600 279286 (xN 1675 3200 180307 xE xE) xE) (xN 1750 2575 282356 xE xE)) (xN 2575 3825 160029 (xN 2575 3200 214716 (xN 2575 3150 218347 xE xE) xE) (xN 2575 3850 157374 xE xE))))) (xN 3125 4216 148333 (xN 2650 4175 124623 (xN 2600 4216 113896 (xN 2600 3200 214581 (xN 2575 4216 111011 (xN 2575 4175 117156 xE xE) xE) (xN 2600 3850 158712 (xN 2600 3825 161293 xE xE) xE)) (xN 2650 3850 161162 (xN 2650 3825 163605 (xN 2650 3150 217556 xE xE) xE) (xN 2650 4150 127832 xE xE))) (xN 3100 4150 152516 (xN 3100 3200 205419 (xN 3100 3150 207304 (xN 2650 4216 119164 xE xE) xE) (xN 3100 3850 172946 xE xE)) (xN 3100 5013 47154 (xN 3100 4216 147445 (xN 3100 4175 150622 xE xE) xE) (xN 3125 3200 204682 xE xE)))) (xN 3200 3200 202331 (xN 3150 5013 58353 (xN 3150 3825 174831 (xN 3150 3200 203922 (xN 3150 3150 205659 xE xE) xE) (xN 3150 4216 149170 (xN 3150 3850 173379 xE xE) xE)) (xN 3175 3850 173543 (xN 3175 3825 174956 (xN 3175 3200 203138 xE xE) xE) (xN 3175 4216 149956 xE xE))) (xN 3200 4216 150694 (xN 3200 4150 155262 (xN 3200 3850 173673 (xN 3200 3825 175048 xE xE) xE) (xN 3200 4175 153556 xE xE)) (xN 4100 5013 125753 (xN 3850 5013 118575 (xN 3825 5013 117623 xE xE) xE) (xN 4175 5013 127195 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT124_valid : tableOK pieceT124 = true := by decide +kernel
def pieceTree124 : FiniteTree := yS 6 3850 (yS 2 2575 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 7 4150 (yY 2 4) (yS 1 1675 (yS 7 4175 (yY 2 4) (yS 0 1225 (yS 0 1175 (yY 0 1) (yS 4 3150 (yS 2 2600 (yY 0 1) (yY 2 4)) (yS 0 1200 (yY 0 1) (yS 3 3150 (yS 1 1625 (yY 0 1) (yY 0 1)) (yS 1 1625 (yY 0 1) (yY 0 1)))))) (yS 1 1625 (yY 0 1) (yS 4 3150 (yS 2 2600 (yY 0 1) (yY 2 4)) (yS 2 2600 (yY 0 1) (yS 3 3150 (yS 3 3125 (yY 2 4) (yY 2 4)) (yS 3 3175 (yY 2 4) (yY 2 4)))))))) (yS 7 4175 (yY 2 4) (yS 0 1225 (yS 4 3150 (yV 1 3) (yS 3 3150 (yS 6 3825 (yS 2 2600 (yS 1 1700 (yY 0 1) (yV 1 3)) (yY 2 4)) yC) (yS 6 3825 (yS 2 2600 (yS 3 3175 (yY 2 4) (yY 2 4)) (yY 2 4)) yC))) (yS 4 3150 (yV 1 3) (yS 3 3150 (yS 6 3825 (yS 2 2600 (yS 1 1700 (yY 0 1) (yV 1 3)) (yY 2 4)) yC) (yS 6 3825 (yS 2 2600 (yS 3 3175 (yY 2 4) (yY 2 4)) (yY 2 4)) yC)))))))) yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree124_ok : check6 pieceT124 pieceB124 pieceTree124 = true := by decide +kernel
theorem pieceQ124 : NoBox pieceB124 := check6_sound pieceT124 pieceTree124 pieceT124_valid pieceB124 pieceTree124_ok
def pieceB125 : Box := packedBox #[1000,1750,2500,3000,3000,3000,3800,4000] #[1300,1900,2650,3200,3200,3200,3900,4216]
def pieceT125: TickTable := xN 2650 3200 214205 (xN 1900 3200 199448 (xN 1750 3200 188007 xE xE) (xN 2500 3200 214899 xE xE)) (xN 3200 3200 202331 (xN 3000 3200 208124 xE xE) xE)
set_option maxRecDepth 60000 in
theorem pieceT125_valid : tableOK pieceT125 = true := by decide +kernel
def pieceTree125 : FiniteTree := yV 1 3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree125_ok : check6 pieceT125 pieceB125 pieceTree125 = true := by decide +kernel
theorem pieceQ125 : NoBox pieceB125 := check6_sound pieceT125 pieceTree125 pieceT125_valid pieceB125 pieceTree125_ok
def pieceB126 : Box := packedBox #[1000,1600,2650,3000,3000,3000,3800,4000] #[1300,1900,2800,3200,3200,3200,3900,4216]
def pieceT126: TickTable := xN 3000 3850 171633 (xN 2650 4216 119164 (xN 2650 3200 214205 (xN 1900 3200 199448 (xN 1750 3200 188007 xE xE) xE) (xN 2650 4100 134009 (xN 2650 3850 161162 xE xE) xE)) (xN 2800 4100 144009 (xN 2800 3850 166931 (xN 2800 3200 212294 xE xE) xE) (xN 3000 3200 208124 (xN 2800 4216 131792 xE xE) xE))) (xN 3200 3200 202331 (xN 3100 3200 205419 (xN 3000 4216 143326 (xN 3000 3900 168155 xE xE) xE) (xN 3100 4216 147445 (xN 3100 3850 172946 xE xE) xE)) (xN 3200 4216 150694 (xN 3200 3900 170851 (xN 3200 3850 173673 xE xE) xE) (xN 4100 5013 125753 (xN 3850 5013 118575 xE xE) xE)))
set_option maxRecDepth 60000 in
theorem pieceT126_valid : tableOK pieceT126 = true := by decide +kernel
def pieceTree126 : FiniteTree := yS 7 4100 (yV 2 4) (yS 1 1750 (yS 6 3850 (yS 0 1150 (yS 3 3100 (yY 2 4) (yY 2 4)) (yS 3 3100 (yY 2 4) (yY 2 4))) yC) (yV 1 3))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree126_ok : check6 pieceT126 pieceB126 pieceTree126 = true := by decide +kernel
theorem pieceQ126 : NoBox pieceB126 := check6_sound pieceT126 pieceTree126 pieceT126_valid pieceB126 pieceTree126_ok
def pieceB127 : Box := packedBox #[1000,1600,2500,3000,3000,3200,3800,4000] #[1300,1900,2800,3200,3200,3400,3900,4216]
def pieceT127: TickTable := xN 3000 3100 212413 (xN 2500 3300 206753 (xN 1750 3250 178911 (xN 1600 2575 283079 (xN 1150 1750 469333 (xN 1000 2575 250956 (xN 1000 1750 494056 xE xE) xE) (xN 1150 2575 267372 xE xE)) (xN 1750 3100 205198 (xN 1750 2575 282356 xE xE) (xN 1750 3200 188007 xE xE))) (xN 1900 3250 191913 (xN 1900 3100 213849 (xN 1750 3300 169406 xE xE) (xN 1900 3200 199448 xE xE)) (xN 2500 3100 222658 (xN 1900 3300 184119 xE xE) (xN 2500 3250 210876 xE xE)))) (xN 2650 3250 210764 (xN 2500 4100 120016 (xN 2500 3900 146899 (xN 2500 3850 152864 xE xE) (xN 2500 4050 127281 xE xE)) (xN 2575 4100 127615 (xN 2575 3900 151916 xE xE) (xN 2650 3100 220819 xE xE))) (xN 2650 4050 139898 (xN 2650 3850 161162 (xN 2650 3300 207231 xE xE) (xN 2650 3900 156144 xE xE)) (xN 2800 3900 162657 (xN 2650 4100 134009 xE xE) (xN 2800 4100 144009 xE xE))))) (xN 3100 5013 47154 (xN 3100 3100 209099 (xN 3000 3400 198506 (xN 3000 3250 205849 (xN 3000 3200 208124 xE xE) (xN 3000 3300 203488 xE xE)) (xN 3000 3900 168155 (xN 3000 3850 171633 xE xE) (xN 3000 4100 153069 xE xE))) (xN 3100 3850 172946 (xN 3100 3250 203445 (xN 3100 3200 205419 xE xE) (xN 3100 3300 201384 xE xE)) (xN 3100 4050 159776 (xN 3100 3900 169811 xE xE) (xN 3100 4100 156207 xE xE)))) (xN 3200 5013 67232 (xN 3200 3850 173673 (xN 3200 3300 198879 (xN 3200 3250 200650 xE xE) (xN 3200 3400 195073 xE xE)) (xN 3200 4050 161808 (xN 3200 3900 170851 xE xE) (xN 3200 4100 158590 xE xE))) (xN 3850 5013 118575 (xN 3300 5013 81005 (xN 3250 5013 74643 xE xE) (xN 3800 5013 116621 xE xE)) (xN 4050 5013 124624 (xN 4000 5013 123352 xE xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT127_valid : tableOK pieceT127 = true := by decide +kernel
def pieceTree127 : FiniteTree := yS 2 2650 (yS 7 4100 (yS 1 1750 (yS 5 3300 (yS 0 1150 (yS 2 2575 (yY 0 1) (yS 4 3100 (yY 2 4) (yY 2 4))) (yS 5 3250 (yS 4 3100 (yS 6 3850 (yY 2 4) yC) (yS 6 3850 (yY 2 4) yC)) yC)) yC) (yS 5 3300 (yS 0 1150 (yS 4 3100 (yY 1 3) (yS 3 3100 (yS 5 3250 (yY 1 3) yC) (yS 7 4050 (yY 2 4) yC))) (yS 4 3100 (yY 1 3) (yS 3 3100 (yS 5 3250 (yY 1 3) yC) (yS 7 4050 (yY 2 4) yC)))) yC)) yC) (yS 7 4100 (yY 2 4) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree127_ok : check6 pieceT127 pieceB127 pieceTree127 = true := by decide +kernel
theorem pieceQ127 : NoBox pieceB127 := check6_sound pieceT127 pieceTree127 pieceT127_valid pieceB127 pieceTree127_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB128 : Box := packedBox #[1300,1600,2500,3000,3000,3000,3800,4000] #[1600,1900,2800,3200,3200,3200,3900,4216]
def pieceT128: TickTable := xN 2575 4100 127615 (xN 1600 3200 170851 (xN 1375 1675 451573 (xN 1300 3150 120248 (xN 1300 2575 276707 (xN 1300 1750 446995 (xN 1300 1675 463538 (xN 1300 1625 474875 xE xE) xE) (xN 1300 2525 287416 xE xE)) (xN 1300 2625 265796 (xN 1300 2600 271279 xE xE) (xN 1300 2650 260253 xE xE))) (xN 1325 2575 277772 (xN 1325 1675 459497 (xN 1325 1625 470492 (xN 1300 3200 97845 xE xE) xE) (xN 1325 1750 443438 xE xE)) (xN 1325 3200 108104 (xN 1325 2650 261802 xE xE) (xN 1375 1625 461916 xE xE)))) (xN 1450 3200 144311 (xN 1375 3200 124953 (xN 1375 2625 269561 (xN 1375 2600 274582 (xN 1375 2575 279559 xE xE) xE) (xN 1375 3150 142136 xE xE)) (xN 1450 2525 290538 (xN 1450 1750 426190 xE xE) (xN 1450 3150 158550 xE xE))) (xN 1600 2650 271267 (xN 1600 2600 279169 (xN 1600 2575 283079 (xN 1600 2525 290825 xE xE) xE) (xN 1600 2625 275232 xE xE)) (xN 1600 3100 191967 (xN 1600 3050 201850 xE xE) (xN 1600 3150 181661 xE xE))))) (xN 1750 3150 196754 (xN 1675 3100 199268 (xN 1625 3200 174226 (xN 1625 3100 194571 (xN 1625 2650 271591 (xN 1625 2625 275455 xE xE) xE) (xN 1625 3150 184627 xE xE)) (xN 1675 2600 279347 (xN 1675 2575 282969 xE xE) (xN 1675 3050 208228 xE xE))) (xN 1750 2575 282356 (xN 1675 3200 180307 (xN 1675 3150 189979 (xN 1675 3125 194668 xE xE) xE) (xN 1750 2525 289011 xE xE)) (xN 1750 3100 205198 (xN 1750 3050 213376 xE xE) (xN 1750 3125 201011 xE xE)))) (xN 2525 3900 148667 (xN 2500 3150 218825 (xN 2500 3050 226399 (xN 1900 3200 199448 (xN 1750 3200 188007 xE xE) xE) (xN 2500 3100 222658 xE xE)) (xN 2500 3850 152864 (xN 2500 3200 214899 xE xE) (xN 2500 4100 120016 xE xE))) (xN 2575 3125 220129 (xN 2575 3050 225340 (xN 2525 4100 122701 xE xE) (xN 2575 3100 221888 xE xE)) (xN 2575 3825 160029 (xN 2575 3200 214716 xE xE) (xN 2575 3900 151916 xE xE)))))) (xN 3050 4100 154739 (xN 2650 3825 163605 (xN 2600 4216 113896 (xN 2600 3150 218117 (xN 2600 3100 221564 (xN 2575 4216 111011 (xN 2575 4150 120746 xE xE) xE) (xN 2600 3125 219851 xE xE)) (xN 2600 3825 161293 (xN 2600 3200 214581 xE xE) (xN 2600 3850 158712 xE xE))) (xN 2650 3050 223995 (xN 2625 3850 159973 (xN 2625 3200 214410 (xN 2625 3100 221207 xE xE) xE) (xN 2625 4216 116608 xE xE)) (xN 2650 3150 217556 (xN 2650 3100 220819 xE xE) (xN 2650 3200 214205 xE xE)))) (xN 2800 4216 131792 (xN 2650 4216 119164 (xN 2650 4100 134009 (xN 2650 3900 156144 (xN 2650 3850 161162 xE xE) xE) (xN 2650 4150 127832 xE xE)) (xN 2800 3850 166931 (xN 2800 3200 212294 xE xE) (xN 2800 4100 144009 xE xE))) (xN 3000 3900 168155 (xN 3000 3200 208124 (xN 3000 3100 212413 xE xE) (xN 3000 3850 171633 xE xE)) (xN 3000 4216 143326 (xN 3000 4100 153069 xE xE) (xN 3050 3200 206821 xE xE))))) (xN 3150 4216 149170 (xN 3100 4150 152516 (xN 3100 3200 205419 (xN 3050 5013 31183 (xN 3050 4216 145503 (xN 3050 4150 150850 xE xE) xE) (xN 3100 3100 209099 xE xE)) (xN 3100 3900 169811 (xN 3100 3850 172946 xE xE) (xN 3100 4100 156207 xE xE))) (xN 3150 3200 203922 (xN 3125 3200 204682 (xN 3100 5013 47154 (xN 3100 4216 147445 xE xE) xE) (xN 3125 4216 148333 xE xE)) (xN 3150 3850 173379 (xN 3150 3825 174831 xE xE) (xN 3150 3900 170404 xE xE)))) (xN 3200 3900 170851 (xN 3175 4216 149956 (xN 3175 3825 174956 (xN 3175 3200 203138 (xN 3150 5013 58353 xE xE) xE) (xN 3175 3850 173543 xE xE)) (xN 3200 3825 175048 (xN 3200 3200 202331 xE xE) (xN 3200 3850 173673 xE xE))) (xN 3825 5013 117623 (xN 3200 4150 155262 (xN 3200 4100 158590 xE xE) (xN 3200 4216 150694 xE xE)) (xN 4100 5013 125753 (xN 3850 5013 118575 xE xE) (xN 4150 5013 126746 xE xE))))))
set_option maxRecDepth 60000 in
theorem pieceT128_valid : tableOK pieceT128 = true := by decide +kernel
def pieceTree128 : FiniteTree := yS 2 2650 (yS 0 1450 (yS 1 1750 (yS 4 3100 (yY 1 3) (yS 7 4100 (yS 6 3850 (yY 2 4) (yS 3 3100 (yS 3 3050 (yY 0 4) (yS 2 2575 (yS 2 2525 (yY 0 1) (yY 2 4)) (yY 2 4))) (yS 4 3150 (yY 0 4) (yS 2 2575 (yS 2 2525 (yY 0 1) (yY 2 4)) (yY 2 4))))) (yS 0 1375 (yS 3 3100 (yS 1 1675 (yS 2 2575 (yY 0 1) (yS 3 3050 (yY 0 4) (yS 7 4150 (yY 2 4) (yS 4 3150 (yV 0 4) (yS 6 3850 (yS 2 2600 (yY 0 1) (yS 1 1625 (yS 0 1325 (yY 0 1) (yY 0 4)) (yS 2 2625 (yY 0 4) (yY 2 4)))) yC))))) (yY 1 3)) (yS 4 3150 (yY 0 4) (yS 2 2575 (yS 0 1325 (yY 0 1) (yS 1 1675 (yY 0 1) (yV 0 4))) (yS 7 4150 (yY 2 4) (yS 1 1675 (yS 6 3850 (yS 3 3150 (yS 2 2600 (yY 0 1) (yS 1 1625 (yS 0 1325 (yY 0 1) (yY 0 4)) (yS 3 3125 (yY 2 4) (yY 2 4)))) (yS 2 2600 (yY 0 1) (yS 1 1625 (yS 2 2625 (yY 0 1) (yY 2 4)) (yS 3 3175 (yY 2 4) (yY 2 4))))) yC) (yS 6 3850 (yS 3 3150 (yS 6 3825 (yS 2 2600 (yS 3 3125 (yY 0 4) (yY 2 4)) (yY 2 4)) yC) (yS 6 3825 (yS 2 2600 (yS 3 3175 (yY 2 4) (yY 2 4)) (yY 2 4)) yC)) yC)))))) (yV 0 4)))) (yV 1 3)) (yV 0 4)) (yS 7 4100 (yV 2 4) (yS 1 1750 (yS 6 3850 (yS 0 1450 (yS 3 3100 (yY 2 4) (yY 2 4)) (yV 0 4)) yC) (yV 1 3)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree128_ok : check6 pieceT128 pieceB128 pieceTree128 = true := by decide +kernel
theorem pieceQ128 : NoBox pieceB128 := check6_sound pieceT128 pieceTree128 pieceT128_valid pieceB128 pieceTree128_ok
def pieceB129 : Box := packedBox #[1300,1600,2500,3000,3000,3200,3800,4000] #[1600,1900,2800,3200,3200,3400,3900,4216]
def pieceT129: TickTable := xN 2650 4050 139898 (xN 1900 3250 191913 (xN 1600 3250 159431 (xN 1450 3250 128703 (xN 1450 3100 171769 (xN 1300 3250 68954 (xN 1300 3100 139339 xE xE) xE) (xN 1450 3200 144311 xE xE)) (xN 1600 3100 191967 (xN 1450 3300 111144 xE xE) (xN 1600 3200 170851 xE xE))) (xN 1750 3250 178911 (xN 1750 3100 205198 (xN 1600 3300 147255 xE xE) (xN 1750 3200 188007 xE xE)) (xN 1900 3100 213849 (xN 1750 3300 169406 xE xE) (xN 1900 3200 199448 xE xE)))) (xN 2500 4050 127281 (xN 2500 3250 210876 (xN 2500 3100 222658 (xN 1900 3300 184119 xE xE) (xN 2500 3200 214899 xE xE)) (xN 2500 3850 152864 (xN 2500 3300 206753 xE xE) (xN 2500 3900 146899 xE xE))) (xN 2650 3250 210764 (xN 2650 3100 220819 (xN 2500 4100 120016 xE xE) (xN 2650 3200 214205 xE xE)) (xN 2650 3850 161162 (xN 2650 3300 207231 xE xE) (xN 2650 3900 156144 xE xE))))) (xN 3100 5013 47154 (xN 3000 4100 153069 (xN 3000 3200 208124 (xN 2800 4100 144009 (xN 2800 3900 162657 (xN 2650 4100 134009 xE xE) xE) (xN 3000 3100 212413 xE xE)) (xN 3000 3400 198506 (xN 3000 3250 205849 xE xE) (xN 3000 3900 168155 xE xE))) (xN 3100 3300 201384 (xN 3100 3200 205419 (xN 3100 3100 209099 xE xE) (xN 3100 3250 203445 xE xE)) (xN 3100 3900 169811 (xN 3100 3850 172946 xE xE) (xN 3100 4050 159776 xE xE)))) (xN 3200 5013 67232 (xN 3200 3850 173673 (xN 3200 3300 198879 (xN 3200 3250 200650 xE xE) (xN 3200 3400 195073 xE xE)) (xN 3200 4050 161808 (xN 3200 3900 170851 xE xE) (xN 3200 4100 158590 xE xE))) (xN 3850 5013 118575 (xN 3300 5013 81005 (xN 3250 5013 74643 xE xE) (xN 3800 5013 116621 xE xE)) (xN 4050 5013 124624 (xN 4000 5013 123352 xE xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT129_valid : tableOK pieceT129 = true := by decide +kernel
def pieceTree129 : FiniteTree := yS 2 2650 (yS 7 4100 (yS 1 1750 (yS 5 3300 (yS 0 1450 (yS 5 3250 (yS 4 3100 (yY 0 4) (yS 6 3850 (yY 2 4) yC)) yC) (yY 0 4)) yC) (yS 5 3300 (yS 0 1450 (yS 4 3100 (yY 1 3) (yS 3 3100 (yS 5 3250 (yY 1 3) yC) (yS 7 4050 (yY 2 4) yC))) (yV 0 4)) yC)) yC) (yS 7 4100 (yY 2 4) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree129_ok : check6 pieceT129 pieceB129 pieceTree129 = true := by decide +kernel
theorem pieceQ129 : NoBox pieceB129 := check6_sound pieceT129 pieceTree129 pieceT129_valid pieceB129 pieceTree129_ok
def pieceB130 : Box := packedBox #[1000,1600,2500,3000,3000,3000,3900,4000] #[1600,1900,2800,3200,3200,3400,4000,4216]
def pieceT130: TickTable := xN 2575 3950 146238 (xN 1450 3200 144311 (xN 1300 1675 463538 (xN 1150 1750 469333 (xN 1000 2575 250956 (xN 1000 1750 494056 (xN 1000 1675 518101 xE xE) xE) (xN 1150 1675 489172 xE xE)) (xN 1225 1750 457928 (xN 1150 2575 267372 xE xE) (xN 1225 2575 272731 xE xE))) (xN 1325 3200 108104 (xN 1325 1750 443438 (xN 1300 2575 276707 (xN 1300 1750 446995 xE xE) xE) (xN 1325 2575 277772 xE xE)) (xN 1375 2575 279559 (xN 1375 1675 451573 xE xE) (xN 1375 3200 124953 xE xE)))) (xN 1750 3150 196754 (xN 1675 2575 282969 (xN 1600 3150 181661 (xN 1600 3100 191967 (xN 1600 2575 283079 xE xE) xE) (xN 1600 3200 170851 xE xE)) (xN 1750 2575 282356 (xN 1675 3200 180307 xE xE) (xN 1750 3100 205198 xE xE))) (xN 2500 3150 218825 (xN 1900 3200 199448 (xN 1750 3200 188007 xE xE) (xN 2500 3100 222658 xE xE)) (xN 2575 3100 221888 (xN 2500 3200 214899 xE xE) (xN 2575 3200 214716 xE xE))))) (xN 3100 3200 205419 (xN 2800 3200 212294 (xN 2650 3950 150941 (xN 2650 3150 217556 (xN 2650 3100 220819 (xN 2575 4100 127615 xE xE) xE) (xN 2650 3200 214205 xE xE)) (xN 2650 4100 134009 (xN 2650 4000 145533 xE xE) (xN 2800 3100 217864 xE xE))) (xN 3000 4000 160860 (xN 3000 3100 212413 (xN 2800 4100 144009 (xN 2800 4000 153668 xE xE) xE) (xN 3000 3200 208124 xE xE)) (xN 3100 3100 209099 (xN 3000 4100 153069 xE xE) (xN 3100 3150 207304 xE xE)))) (xN 3200 4000 164922 (xN 3150 3150 205659 (xN 3100 4100 156207 (xN 3100 4000 163230 (xN 3100 3950 166573 xE xE) xE) (xN 3100 5013 47154 xE xE)) (xN 3200 3200 202331 (xN 3150 5013 58353 xE xE) (xN 3200 3950 167936 xE xE))) (xN 3950 5013 121927 (xN 3200 5013 67232 (xN 3200 4100 158590 xE xE) (xN 3900 5013 120338 xE xE)) (xN 4050 5013 124624 (xN 4000 5013 123352 xE xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT130_valid : tableOK pieceT130 = true := by decide +kernel
def pieceTree130 : FiniteTree := yS 0 1300 (yS 5 3200 (yS 2 2650 (yS 1 1750 (yS 0 1150 (yS 7 4100 (yS 5 3100 (yV 1 3) (yS 4 3100 (yY 1 3) (yS 3 3100 (yS 1 1675 (yS 2 2575 (yY 0 1) (yS 6 3950 (yY 2 4) yC)) (yY 1 3)) (yS 2 2575 (yY 0 1) (yS 1 1675 (yS 6 3950 (yY 2 4) yC) (yS 6 3950 (yY 2 4) yC)))))) yC) (yS 7 4100 (yS 5 3100 (yV 1 3) (yS 4 3100 (yY 1 3) (yS 3 3100 (yS 1 1675 (yS 2 2575 (yY 0 1) (yS 6 3950 (yY 2 4) yC)) (yY 1 3)) (yS 5 3150 (yV 1 3) (yS 2 2575 (yS 0 1225 (yY 0 1) (yY 0 1)) (yS 6 3950 (yY 2 4) yC)))))) yC)) (yV 1 3)) (yS 1 1750 (yS 0 1150 (yS 7 4100 (yS 5 3100 (yV 1 3) (yS 3 3100 (yY 2 4) (yY 2 4))) yC) (yS 7 4100 (yS 5 3100 (yV 1 3) (yS 3 3100 (yY 2 4) (yY 2 4))) yC)) (yV 1 3))) yC) (yS 5 3200 (yS 2 2650 (yS 0 1450 (yS 1 1750 (yS 7 4100 (yS 5 3100 (yV 1 3) (yS 4 3100 (yY 1 3) (yS 3 3100 (yS 0 1375 (yS 2 2575 (yS 1 1675 (yY 0 1) (yY 1 3)) (yS 6 3950 (yY 2 4) yC)) (yV 0 4)) (yS 0 1375 (yS 2 2575 (yS 1 1675 (yY 0 1) (yS 7 4050 (yS 0 1325 (yY 0 1) (yV 0 4)) yC)) (yS 6 3950 (yY 2 4) yC)) (yV 0 4))))) yC) (yV 1 3)) (yV 0 4)) (yS 0 1450 (yS 1 1750 (yS 7 4100 (yS 5 3100 (yV 1 3) (yS 3 3100 (yY 2 4) (yY 2 4))) yC) (yV 1 3)) (yV 0 4))) yC)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree130_ok : check6 pieceT130 pieceB130 pieceTree130 = true := by decide +kernel
theorem pieceQ130 : NoBox pieceB130 := check6_sound pieceT130 pieceTree130 pieceT130_valid pieceB130 pieceTree130_ok
def pieceB131 : Box := packedBox #[1000,1900,2500,3000,3000,3000,3800,4000] #[1600,2200,2800,3200,3200,3400,4000,4216]
def pieceT131: TickTable := xN 2800 3200 212294 (xN 2200 3300 200629 (xN 1900 3300 184119 (xN 1900 3200 199448 xE xE) (xN 2200 3200 211667 xE xE)) (xN 2500 3300 206753 (xN 2500 3200 214899 xE xE) xE)) (xN 3300 5013 81005 (xN 3000 3200 208124 (xN 2800 3300 206376 xE xE) (xN 3200 3200 202331 xE xE)) (xN 4000 5013 123352 (xN 3800 5013 116621 xE xE) xE))
set_option maxRecDepth 60000 in
theorem pieceT131_valid : tableOK pieceT131 = true := by decide +kernel
def pieceTree131 : FiniteTree := yS 5 3200 (yV 1 3) (yS 0 1300 (yS 5 3300 (yY 1 3) yC) (yS 5 3300 (yY 1 3) yC))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree131_ok : check6 pieceT131 pieceB131 pieceTree131 = true := by decide +kernel
theorem pieceQ131 : NoBox pieceB131 := check6_sound pieceT131 pieceTree131 pieceT131_valid pieceB131 pieceTree131_ok
def pieceB132 : Box := packedBox #[1000,1600,2500,3000,3200,3200,3800,4000] #[1600,2200,2800,3200,3400,3400,4000,4216]
def pieceT132: TickTable := xN 3800 5013 116621 (xN 3200 5013 67232 xE xE) (xN 4000 5013 123352 xE xE)
set_option maxRecDepth 60000 in
theorem pieceT132_valid : tableOK pieceT132 = true := by decide +kernel
def pieceTree132 : FiniteTree := yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree132_ok : check6 pieceT132 pieceB132 pieceTree132 = true := by decide +kernel
theorem pieceQ132 : NoBox pieceB132 := check6_sound pieceT132 pieceTree132 pieceT132_valid pieceB132 pieceTree132_ok
def pieceB133 : Box := packedBox #[1000,1600,2200,3200,3200,3200,3800,4000] #[1600,2200,2800,3400,3400,3400,4000,4216]
def pieceT133: TickTable := xN 3800 5013 116621 (xN 3200 5013 67232 xE xE) (xN 4000 5013 123352 xE xE)
set_option maxRecDepth 60000 in
theorem pieceT133_valid : tableOK pieceT133 = true := by decide +kernel
def pieceTree133 : FiniteTree := yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree133_ok : check6 pieceT133 pieceB133 pieceTree133 = true := by decide +kernel
theorem pieceQ133 : NoBox pieceB133 := check6_sound pieceT133 pieceTree133 pieceT133_valid pieceB133 pieceTree133_ok
def pieceB134 : Box := packedBox #[1000,1600,2200,2600,2600,3000,4000,4000] #[1600,2200,2800,3400,3400,3400,4216,4216]
def pieceT134: TickTable := xN 4000 5013 123352 xE xE
set_option maxRecDepth 60000 in
theorem pieceT134_valid : tableOK pieceT134 = true := by decide +kernel
def pieceTree134 : FiniteTree := yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree134_ok : check6 pieceT134 pieceB134 pieceTree134 = true := by decide +kernel
theorem pieceQ134 : NoBox pieceB134 := check6_sound pieceT134 pieceTree134 pieceT134_valid pieceB134 pieceTree134_ok
def pieceB135 : Box := packedBox #[1600,1600,2200,2600,2600,3000,3800,3800] #[2200,2200,2800,3400,3400,3400,4216,4216]
def pieceT135: TickTable := xN 2350 3400 194705 (xN 1750 3400 148844 (xN 1600 3300 147255 (xN 1600 3000 211374 (xN 1600 2350 317322 (xN 1600 1750 406376 xE xE) xE) (xN 1600 3200 170851 xE xE)) (xN 1750 2350 311773 (xN 1750 1750 387181 (xN 1600 3400 119678 xE xE) xE) (xN 1750 3300 169406 xE xE))) (xN 2200 3200 211667 (xN 2200 2800 251149 (xN 1900 3400 167601 (xN 1900 3300 184119 xE xE) xE) (xN 2200 3000 232231 xE xE)) (xN 2200 3400 188979 (xN 2200 3300 200629 xE xE) (xN 2350 3300 204677 xE xE)))) (xN 3200 3300 198879 (xN 2800 2800 232497 (xN 2500 3300 206753 (xN 2500 3200 214899 (xN 2350 3900 133877 xE xE) xE) (xN 2500 3900 146899 xE xE)) (xN 2800 3300 206376 (xN 2800 3200 212294 (xN 2800 3000 223090 xE xE) xE) (xN 2800 3400 200103 xE xE))) (xN 3300 5013 81005 (xN 3300 3300 195995 (xN 3200 5013 67232 (xN 3200 3900 170851 xE xE) xE) (xN 3300 3900 171342 xE xE)) (xN 3900 5013 120338 (xN 3800 5013 116621 xE xE) (xN 4000 5013 123352 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT135_valid : tableOK pieceT135 = true := by decide +kernel
def pieceTree135 : FiniteTree := yS 5 3200 (yV 0 4) (yS 4 3000 (yV 0 3) (yS 4 3200 (yV 0 4) (yS 3 3000 (yS 4 3300 (yY 0 4) yC) (yS 0 1900 (yS 2 2500 (yS 6 4000 (yS 1 1900 (yS 7 4000 (yS 3 3200 (yS 5 3300 (yV 0 4) yC) (yS 3 3300 (yS 2 2350 (yS 0 1750 (yS 1 1750 (yV 0 1) (yS 5 3300 (yV 0 4) yC)) (yY 0 4)) (yS 5 3300 (yS 1 1750 (yS 7 3900 (yV 2 4) yC) (yV 0 4)) yC)) yC)) yC) (yS 4 3300 (yV 0 4) yC)) yC) (yS 5 3300 (yV 0 4) yC)) (yV 0 4)))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree135_ok : check6 pieceT135 pieceB135 pieceTree135 = true := by decide +kernel
theorem pieceQ135 : NoBox pieceB135 := check6_sound pieceT135 pieceTree135 pieceT135_valid pieceB135 pieceTree135_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB136 : Box := packedBox #[1000,1000,2800,2800,2800,2800,3400,3800] #[2200,2200,3400,3400,3400,3400,3800,4216]
def pieceT136: TickTable := xN 2875 2950 222976 (xN 2200 3400 188979 (xN 1900 3400 167601 (xN 1600 3400 119678 (xN 1600 3100 191967 (xN 1600 2950 220587 xE xE) xE) (xN 1900 2950 234101 xE xE)) (xN 2200 2950 237101 (xN 1900 3800 74146 xE xE) (xN 2200 3100 222179 xE xE))) (xN 2800 3400 200103 (xN 2800 2950 225574 (xN 2200 3800 133073 xE xE) (xN 2800 3100 217864 xE xE)) (xN 2800 4000 153668 (xN 2800 3800 171071 xE xE) (xN 2800 4216 131792 xE xE)))) (xN 2950 4216 140894 (xN 2950 3100 213927 (xN 2875 4216 136710 (xN 2875 3800 172884 (xN 2875 3400 199740 xE xE) xE) (xN 2950 2950 220164 xE xE)) (xN 2950 3800 174282 (xN 2950 3400 199089 xE xE) (xN 2950 4000 159391 xE xE))) (xN 3100 4216 147445 (xN 3100 3400 197001 (xN 3100 3100 209099 xE xE) (xN 3100 3800 175984 xE xE)) (xN 3400 3800 175757 (xN 3400 3400 190050 xE xE) (xN 3400 4216 155042 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT136_valid : tableOK pieceT136 = true := by decide +kernel
def pieceTree136 : FiniteTree := yS 1 1600 (yS 3 3100 (yS 5 3100 (yV 2 4) (yS 3 2950 (yS 4 3100 (yY 2 4) (yS 1 1300 yR (yS 0 1300 (yS 3 2875 (yY 2 4) (yY 2 4)) (yS 3 2875 (yY 2 4) (yY 2 4))))) (yY 2 4))) (yY 2 4)) (yS 3 3100 (yS 0 1600 (yS 3 2950 (yS 5 3100 (yV 1 3) (yS 4 3100 (yY 2 4) (yS 1 1900 (yS 7 4000 (yV 2 4) (yS 0 1300 (yS 3 2875 (yY 2 4) (yY 2 4)) (yS 3 2875 (yY 2 4) (yY 2 4)))) (yY 1 4)))) (yY 2 4)) (yS 3 2950 (yS 5 3100 (yV 0 3) (yS 4 3100 (yV 0 3) (yS 1 1900 (yS 2 2875 (yY 0 4) (yY 2 4)) (yV 0 4)))) (yY 2 4))) (yY 2 4))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree136_ok : check6 pieceT136 pieceB136 pieceTree136 = true := by decide +kernel
theorem pieceQ136 : NoBox pieceB136 := check6_sound pieceT136 pieceTree136 pieceT136_valid pieceB136 pieceTree136_ok
def pieceB137 : Box := packedBox #[1000,1000,2800,2800,2800,2800,3800,3800] #[1600,1600,3400,3400,3400,3400,4216,4216]
def pieceT137: TickTable := xN 3025 4100 153931 (xN 2800 3900 162657 (xN 1600 3100 191967 (xN 1450 2950 207238 (xN 1300 3100 139339 (xN 1300 2950 186365 xE xE) xE) (xN 1600 2950 220587 (xN 1450 3100 171769 xE xE) xE)) (xN 2800 3250 209379 (xN 2800 3100 217864 (xN 2800 2950 225574 xE xE) xE) (xN 2800 3400 200103 xE xE))) (xN 2950 3250 206897 (xN 2800 4216 131792 (xN 2800 4100 144009 (xN 2800 4000 153668 xE xE) xE) (xN 2950 3100 213927 (xN 2950 2950 220164 xE xE) xE)) (xN 2950 4100 151181 (xN 2950 4000 159391 (xN 2950 3900 167073 xE xE) xE) (xN 2950 4216 140894 xE xE)))) (xN 3250 3900 171162 (xN 3100 4000 163230 (xN 3100 3250 203445 (xN 3100 3100 209099 (xN 3025 4216 144445 xE xE) xE) (xN 3100 3900 169811 (xN 3100 3400 197001 xE xE) xE)) (xN 3100 5013 47154 (xN 3100 4216 147445 (xN 3100 4100 156207 xE xE) xE) (xN 3250 3250 199112 xE xE))) (xN 3400 4000 166569 (xN 3250 5013 74643 (xN 3250 4216 152032 (xN 3250 4000 165539 xE xE) xE) (xN 3400 3400 190050 xE xE)) (xN 4000 5013 123352 (xN 3900 5013 120338 (xN 3800 5013 116621 xE xE) xE) (xN 4100 5013 125753 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT137_valid : tableOK pieceT137 = true := by decide +kernel
def pieceTree137 : FiniteTree := yS 1 1300 yR (yS 5 3100 (yS 7 4000 (yV 2 4) (yS 0 1300 (yS 6 4000 (yS 5 2950 (yV 1 3) (yS 6 3900 (yV 2 4) (yS 4 2950 (yS 1 1450 yR (yV 1 3)) (yS 7 4100 (yV 2 4) yC)))) yC) (yS 6 4000 (yS 5 2950 (yV 1 3) (yS 3 2950 (yY 0 4) (yV 2 4))) yC))) (yS 6 4000 (yS 4 3100 (yS 7 4000 (yV 2 4) (yS 0 1300 (yS 0 1150 yR (yS 5 3250 (yS 7 4100 (yV 2 4) (yS 4 2950 (yS 6 3900 (yV 2 4) yC) (yS 6 3900 (yY 2 4) yC))) yC)) (yS 5 3250 (yS 4 2950 (yS 6 3900 (yV 2 4) (yS 1 1450 (yS 7 4100 (yV 2 4) yC) (yV 0 3))) (yS 6 3900 (yY 2 4) (yS 3 2950 (yS 7 4100 (yV 2 4) yC) (yS 7 4100 (yV 2 4) yC)))) yC))) (yS 7 4000 (yY 2 4) (yS 3 3100 (yS 4 3250 (yS 0 1300 (yS 0 1150 yR (yS 5 3250 (yS 7 4100 (yY 2 4) (yS 3 2950 (yS 6 3900 (yY 2 4) yC) (yS 6 3900 (yY 2 4) yC))) yC)) (yS 5 3250 (yS 3 2950 (yS 6 3900 (yY 2 4) (yS 1 1450 (yS 7 4100 (yY 2 4) yC) (yS 7 4100 (yY 2 4) yC))) (yS 6 3900 (yY 2 4) (yS 2 2950 (yS 7 4100 (yV 2 4) yC) (yY 2 4)))) yC)) yC) (yS 5 3250 (yS 0 1300 (yS 6 3900 (yV 2 4) (yS 2 3025 (yS 7 4100 (yV 2 4) yC) (yV 2 4))) (yS 6 3900 (yV 2 4) (yS 2 3025 (yS 7 4100 (yV 2 4) yC) (yV 2 4)))) yC)))) yC))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree137_ok : check6 pieceT137 pieceB137 pieceTree137 = true := by decide +kernel
theorem pieceQ137 : NoBox pieceB137 := check6_sound pieceT137 pieceTree137 pieceT137_valid pieceB137 pieceTree137_ok
def pieceB138 : Box := packedBox #[1000,1600,2800,2800,2800,2800,3800,3800] #[2200,2200,3400,3400,3400,3400,4216,4216]
def pieceT138: TickTable := xN 2950 4000 159391 (xN 2800 2950 225574 (xN 1900 2950 234101 (xN 1600 3100 191967 (xN 1600 2950 220587 (xN 1300 2950 186365 xE xE) xE) (xN 1600 3400 119678 (xN 1600 3250 159431 xE xE) xE)) (xN 2200 3250 206218 (xN 2200 3100 222179 (xN 1900 3250 191913 xE xE) xE) (xN 2200 3400 188979 xE xE))) (xN 2800 4100 144009 (xN 2800 3400 200103 (xN 2800 3250 209379 (xN 2800 3100 217864 xE xE) xE) (xN 2800 4000 153668 (xN 2800 3900 162657 xE xE) xE)) (xN 2950 3250 206897 (xN 2950 2950 220164 (xN 2800 4216 131792 xE xE) xE) (xN 2950 3900 167073 xE xE)))) (xN 3250 3900 171162 (xN 3100 4000 163230 (xN 3100 3250 203445 (xN 3100 3100 209099 (xN 2950 4216 140894 xE xE) xE) (xN 3100 3900 169811 (xN 3100 3400 197001 xE xE) xE)) (xN 3100 5013 47154 (xN 3100 4216 147445 (xN 3100 4100 156207 xE xE) xE) (xN 3250 3250 199112 xE xE))) (xN 3400 4000 166569 (xN 3250 4216 152032 (xN 3250 4100 159529 (xN 3250 4000 165539 xE xE) xE) (xN 3400 3400 190050 (xN 3250 5013 74643 xE xE) xE)) (xN 4000 5013 123352 (xN 3900 5013 120338 (xN 3800 5013 116621 xE xE) xE) (xN 4100 5013 125753 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT138_valid : tableOK pieceT138 = true := by decide +kernel
def pieceTree138 : FiniteTree := yS 5 3100 (yV 1 3) (yS 0 1600 (yS 6 4000 (yS 4 3100 (yS 7 4000 (yV 2 4) (yS 1 1900 (yS 5 3250 (yS 0 1300 (yS 7 4100 (yV 2 4) (yS 4 2950 (yY 1 3) (yS 6 3900 (yY 2 4) yC))) (yS 7 4100 (yV 2 4) (yS 4 2950 (yV 0 3) (yS 6 3900 (yY 2 4) yC)))) yC) (yS 5 3250 (yV 1 3) yC))) (yS 7 4000 (yY 2 4) (yS 3 3100 (yS 4 3250 (yS 1 1900 (yS 5 3250 (yS 0 1300 (yS 7 4100 (yY 2 4) (yS 3 2950 (yS 6 3900 (yY 2 4) yC) (yS 6 3900 (yY 2 4) yC))) (yS 7 4100 (yY 2 4) (yS 3 2950 (yS 6 3900 (yY 2 4) yC) (yS 6 3900 (yY 2 4) yC)))) yC) (yS 5 3250 (yS 0 1300 (yS 2 2950 (yV 1 3) (yY 2 4)) (yS 2 2950 (yV 1 3) (yY 2 4))) yC)) yC) (yS 5 3250 (yS 1 1900 (yS 6 3900 (yV 2 4) (yS 0 1300 (yS 7 4100 (yV 2 4) yC) (yS 7 4100 (yV 2 4) yC))) (yS 6 3900 (yV 2 4) (yS 0 1300 (yS 7 4100 (yV 2 4) yC) (yS 7 4100 (yV 2 4) yC)))) yC)))) yC) (yS 5 3250 (yV 0 4) (yS 4 3100 (yV 0 4) (yS 7 4000 (yY 2 4) yC))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree138_ok : check6 pieceT138 pieceB138 pieceTree138 = true := by decide +kernel
theorem pieceQ138 : NoBox pieceB138 := check6_sound pieceT138 pieceTree138 pieceT138_valid pieceB138 pieceTree138_ok
def pieceB139 : Box := packedBox #[1000,1000,2200,2600,2600,3400,3400,3400] #[1600,1600,3200,3200,3200,3800,3800,4216]
def pieceT139: TickTable := xN 2600 4000 142154 (xN 1600 2575 283079 (xN 1300 2750 237361 (xN 1150 2900 170808 (xN 1150 2575 267372 (xN 1150 1600 509832 (xN 1000 2450 290056 xE xE) xE) (xN 1150 2750 219089 xE xE)) (xN 1300 2575 276707 (xN 1300 1600 480650 (xN 1150 3050 106638 xE xE) xE) (xN 1300 2700 248963 xE xE))) (xN 1450 2575 281478 (xN 1300 2950 186365 (xN 1300 2900 199998 (xN 1300 2825 219236 xE xE) xE) (xN 1300 3050 156345 xE xE)) (xN 1600 1600 429714 (xN 1450 3050 184192 (xN 1450 2700 258180 xE xE) xE) (xN 1600 2450 302282 xE xE)))) (xN 2450 3600 177676 (xN 1600 3050 201850 (xN 1600 2900 229533 (xN 1600 2825 242521 (xN 1600 2700 263241 xE xE) xE) (xN 1600 2950 220587 xE xE)) (xN 2450 2900 238231 (xN 2450 2750 248768 (xN 2450 2700 252118 xE xE) xE) (xN 2450 3500 187739 xE xE))) (xN 2575 4100 127615 (xN 2450 4100 114124 (xN 2450 4000 129404 (xN 2450 3800 155481 xE xE) xE) (xN 2575 3600 182014 xE xE)) (xN 2600 3600 182704 (xN 2600 3500 191328 xE xE) (xN 2600 3800 163829 xE xE))))) (xN 2900 4000 157714 (xN 2700 4100 137714 (xN 2700 2950 228689 (xN 2700 2750 239142 (xN 2700 2700 241537 (xN 2600 4100 129868 xE xE) xE) (xN 2700 2900 231431 xE xE)) (xN 2700 3800 167928 (xN 2700 3600 184942 (xN 2700 3500 192733 xE xE) xE) (xN 2700 4000 148555 xE xE))) (xN 2825 3600 186693 (xN 2750 4100 141034 (xN 2750 3600 185773 (xN 2700 4216 123852 xE xE) xE) (xN 2825 2950 224732 xE xE)) (xN 2900 3500 193588 (xN 2825 4216 133520 xE xE) (xN 2900 3600 187254 xE xE)))) (xN 3200 3800 176401 (xN 3050 3500 192783 (xN 2950 3600 187442 (xN 2950 3500 193446 (xN 2900 4100 149056 xE xE) xE) (xN 2950 4216 140894 xE xE)) (xN 3200 3500 190922 (xN 3050 5013 31183 (xN 3050 3600 187409 xE xE) xE) (xN 3200 3600 186428 xE xE))) (xN 3600 5013 106552 (xN 3400 5013 91483 (xN 3200 4216 150694 (xN 3200 4100 158590 xE xE) xE) (xN 3500 5013 99803 xE xE)) (xN 4000 5013 123352 (xN 3800 5013 116621 xE xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT139_valid : tableOK pieceT139 = true := by decide +kernel
def pieceTree139 : FiniteTree := yS 1 1300 yR (yS 2 2700 (yS 2 2450 (yV 0 1) (yS 7 3800 (yS 5 3600 (yV 2 4) yC) (yS 5 3600 (yS 4 2900 (yS 0 1300 (yS 7 4000 (yS 0 1150 yR (yY 0 3)) (yS 0 1150 yR (yY 0 3))) (yV 0 3)) (yS 6 3600 (yS 3 2900 (yS 7 4000 (yY 2 4) (yS 0 1300 (yS 0 1150 yR (yS 4 3050 (yS 1 1450 yR (yS 3 2750 (yY 0 3) (yS 2 2575 (yY 0 1) (yS 7 4100 (yV 2 4) yC)))) (yS 1 1450 yR (yS 3 2750 (yS 2 2575 (yY 0 1) (yS 7 4100 (yS 5 3500 (yV 2 4) yC) yC)) (yS 2 2575 (yY 0 1) (yS 7 4100 (yY 2 4) yC)))))) (yS 7 4100 (yS 4 3050 (yS 6 3500 (yY 2 4) yC) (yS 6 3500 (yY 2 4) yC)) yC))) (yS 7 4000 (yV 2 4) (yS 0 1300 (yS 7 4100 (yY 2 4) yC) (yS 7 4100 (yY 2 4) yC)))) yC)) yC))) (yS 7 3800 (yV 2 4) (yS 0 1300 (yS 6 3600 (yS 4 2950 (yS 5 3500 (yV 2 4) yC) (yS 5 3500 (yY 2 4) yC)) yC) (yS 6 3600 (yS 4 2950 (yS 2 2825 (yY 0 3) (yV 2 4)) (yS 5 3500 (yY 2 4) yC)) yC))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree139_ok : check6 pieceT139 pieceB139 pieceTree139 = true := by decide +kernel
theorem pieceQ139 : NoBox pieceB139 := check6_sound pieceT139 pieceTree139 pieceT139_valid pieceB139 pieceTree139_ok
def pieceB140 : Box := packedBox #[1000,1600,2200,2600,2600,3400,3400,3400] #[1600,2200,3200,3200,3200,3600,3800,3800]
def pieceT140: TickTable := xN 2700 3800 167928 (xN 2600 3700 173562 (xN 2200 3800 133073 (xN 2200 3700 148944 (xN 2200 3600 163333 xE xE) xE) (xN 2600 3600 182704 xE xE)) (xN 2700 3600 184942 (xN 2600 3800 163829 xE xE) (xN 2700 3700 176691 xE xE))) (xN 3200 3800 176401 (xN 3200 3600 186428 (xN 2900 3700 180531 (xN 2900 3600 187254 xE xE) xE) (xN 3200 3700 181590 xE xE)) (xN 3600 5013 106552 (xN 3400 5013 91483 xE xE) (xN 3700 5013 112080 xE xE)))
set_option maxRecDepth 60000 in
theorem pieceT140_valid : tableOK pieceT140 = true := by decide +kernel
def pieceTree140 : FiniteTree := yS 2 2700 (yS 6 3600 (yY 2 4) (yS 4 2900 (yS 7 3700 (yV 2 4) yC) (yS 7 3700 (yV 2 4) yC))) (yV 2 4)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree140_ok : check6 pieceT140 pieceB140 pieceTree140 = true := by decide +kernel
theorem pieceQ140 : NoBox pieceB140 := check6_sound pieceT140 pieceTree140 pieceT140_valid pieceB140 pieceTree140_ok
def pieceB141 : Box := packedBox #[1000,1600,2200,2600,2600,3400,3400,3800] #[1600,2200,2700,3200,3200,3600,3800,4216]
def pieceT141: TickTable := xN 2325 3200 213873 (xN 1600 2700 263241 (xN 1300 2450 303174 (xN 1150 2450 299097 (xN 1000 2750 188598 (xN 1000 2450 290056 (xN 1000 1900 448559 xE xE) xE) (xN 1150 1900 431460 (xN 1000 2900 117393 xE xE) xE)) (xN 1300 1750 446995 (xN 1150 2900 170808 (xN 1150 2750 219089 xE xE) xE) (xN 1300 2325 328857 (xN 1300 1900 415168 xE xE) xE))) (xN 1450 3050 184192 (xN 1300 3050 156345 (xN 1300 2900 199998 (xN 1300 2750 237361 xE xE) xE) (xN 1450 2900 218063 (xN 1450 2750 248537 xE xE) xE)) (xN 1600 1900 383793 (xN 1600 1750 406376 (xN 1450 3200 144311 xE xE) xE) (xN 1600 2450 302282 (xN 1600 2325 321049 xE xE) xE)))) (xN 1900 2700 265211 (xN 1750 2450 298857 (xN 1600 3200 170851 (xN 1600 3050 201850 (xN 1600 2900 229533 xE xE) xE) (xN 1750 2325 314970 (xN 1600 3500 84246 xE xE) xE)) (xN 1750 3600 96744 (xN 1750 3500 125339 (xN 1750 2700 265337 xE xE) xE) (xN 1900 2450 294027 (xN 1900 2325 307826 xE xE) xE))) (xN 2200 2700 260086 (xN 1900 3200 199448 (xN 1900 3050 220762 (xN 1900 2900 240556 xE xE) xE) (xN 1900 3600 129110 (xN 1900 3500 149491 xE xE) xE)) (xN 2200 3200 211667 (xN 2200 3050 227259 (xN 2200 2900 241874 xE xE) xE) (xN 2200 3600 163333 xE xE))))) (xN 2700 4100 137714 (xN 2600 3500 191328 (xN 2450 3500 187739 (xN 2450 2750 248768 (xN 2450 2700 252118 (xN 2325 3600 171605 xE xE) xE) (xN 2450 3200 214825 (xN 2450 2900 238231 xE xE) xE)) (xN 2450 4100 114124 (xN 2450 4000 129404 (xN 2450 3600 177676 xE xE) xE) (xN 2600 3200 214581 (xN 2600 2900 234485 xE xE) xE))) (xN 2700 3050 222949 (xN 2700 2700 241537 (xN 2600 4100 129868 (xN 2600 3600 182704 xE xE) xE) (xN 2700 2900 231431 (xN 2700 2750 239142 xE xE) xE)) (xN 2700 3600 184942 (xN 2700 3500 192733 (xN 2700 3200 213694 xE xE) xE) (xN 2700 4000 148555 xE xE)))) (xN 3050 5013 31183 (xN 2900 3500 193588 (xN 2750 4100 141034 (xN 2750 3600 185773 (xN 2750 3500 193176 xE xE) xE) (xN 2900 3200 210426 (xN 2900 2900 224124 xE xE) xE)) (xN 3050 3500 192783 (xN 2900 4100 149056 (xN 2900 3600 187254 xE xE) xE) (xN 3050 4100 154739 (xN 3050 3600 187409 xE xE) xE))) (xN 3500 5013 99803 (xN 3200 3600 186428 (xN 3200 3500 190922 (xN 3200 3200 202331 xE xE) xE) (xN 3400 5013 91483 (xN 3200 4100 158590 xE xE) xE)) (xN 4000 5013 123352 (xN 3800 5013 116621 (xN 3600 5013 106552 xE xE) xE) (xN 4100 5013 125753 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT141_valid : tableOK pieceT141 = true := by decide +kernel
def pieceTree141 : FiniteTree := yS 6 3600 (yS 4 2900 (yS 0 1300 (yS 1 1900 (yS 0 1150 (yS 2 2450 (yY 0 1) (yS 6 3500 (yY 1 4) (yS 7 4000 (yS 3 2750 (yY 0 3) (yV 2 4)) yC))) (yV 0 3)) (yV 1 4)) (yV 0 3)) (yS 1 1900 (yS 3 2900 (yS 5 3500 (yS 0 1300 (yS 2 2450 (yS 7 4000 (yS 0 1150 (yY 0 1) (yY 0 1)) (yS 0 1150 (yY 0 1) (yY 0 1))) (yS 7 4000 (yV 2 4) (yS 1 1750 (yS 4 3050 (yS 7 4100 (yS 3 2750 (yS 6 3500 (yY 2 4) yC) (yY 2 4)) yC) (yS 7 4100 (yS 3 2750 (yS 6 3500 (yY 2 4) yC) (yY 2 4)) yC)) (yY 1 4)))) (yS 2 2450 (yY 0 2) (yS 7 4000 (yV 2 4) (yS 0 1450 (yS 4 3050 (yV 0 3) (yS 1 1750 (yS 3 2750 (yV 0 2) (yS 7 4100 (yY 2 4) yC)) (yY 1 4))) (yY 0 3))))) yC) (yS 5 3500 (yS 0 1300 (yS 2 2450 (yS 7 4000 (yS 0 1150 (yY 0 1) (yY 0 1)) (yS 0 1150 (yY 0 1) (yY 0 1))) (yS 7 4000 (yV 2 4) (yS 7 4100 (yY 2 4) yC))) (yS 4 3050 (yY 0 3) (yS 2 2450 (yS 1 1750 (yY 0 1) (yS 7 4000 (yS 2 2325 (yY 0 1) (yY 1 4)) (yS 2 2325 (yY 0 1) (yY 1 4)))) (yS 7 4000 (yV 2 4) (yS 3 3050 (yS 7 4100 (yY 2 4) yC) (yS 7 4100 (yY 2 4) yC)))))) yC)) (yY 1 4))) yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree141_ok : check6 pieceT141 pieceB141 pieceTree141 = true := by decide +kernel
theorem pieceQ141 : NoBox pieceB141 := check6_sound pieceT141 pieceTree141 pieceT141_valid pieceB141 pieceTree141_ok
def pieceB142 : Box := packedBox #[1000,1600,2700,2700,2700,3400,3400,3800] #[1600,2200,3200,3200,3200,3600,3800,4216]
def pieceT142: TickTable := xN 2950 3600 187442 (xN 2700 3200 213694 (xN 1900 3600 129110 (xN 1600 2950 220587 (xN 1300 2950 186365 xE xE) (xN 1900 2950 234101 xE xE)) (xN 2700 2950 228689 (xN 2200 3600 163333 xE xE) xE)) (xN 2700 4100 137714 (xN 2700 3800 167928 (xN 2700 3600 184942 xE xE) (xN 2700 4000 148555 xE xE)) (xN 2950 2950 220164 (xN 2700 4216 123852 xE xE) xE))) (xN 3200 4000 164922 (xN 3200 3200 202331 (xN 2950 4100 151181 (xN 2950 3800 174282 xE xE) (xN 2950 4216 140894 xE xE)) (xN 3200 3800 176401 (xN 3200 3600 186428 xE xE) xE)) (xN 3600 5013 106552 (xN 3400 5013 91483 (xN 3200 4216 150694 xE xE) xE) (xN 4100 5013 125753 (xN 4000 5013 123352 xE xE) xE)))
set_option maxRecDepth 60000 in
theorem pieceT142_valid : tableOK pieceT142 = true := by decide +kernel
def pieceTree142 : FiniteTree := yS 7 4000 (yV 2 4) (yS 1 1900 (yS 2 2950 (yS 0 1300 (yS 6 3600 (yS 4 2950 (yS 7 4100 (yV 2 4) yC) (yS 7 4100 (yV 2 4) yC)) yC) (yS 4 2950 (yV 0 3) (yS 3 2950 (yS 6 3600 (yS 1 1750 (yS 7 4100 (yV 2 4) yC) (yS 7 4100 (yV 2 4) yC)) yC) (yS 6 3600 (yY 2 4) yC)))) (yV 2 4)) (yS 6 3600 (yV 1 4) yC))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree142_ok : check6 pieceT142 pieceB142 pieceTree142 = true := by decide +kernel
theorem pieceQ142 : NoBox pieceB142 := check6_sound pieceT142 pieceTree142 pieceT142_valid pieceB142 pieceTree142_ok
def pieceB143 : Box := packedBox #[1600,1600,2200,2600,2600,3400,3400,3400] #[2200,2200,3200,3200,3200,3600,3800,4216]
def pieceT143: TickTable := xN 2700 3200 213694 (xN 2200 2700 260086 (xN 1900 2700 265211 (xN 1600 3050 201850 (xN 1600 2900 229533 (xN 1600 2450 302282 xE xE) (xN 1600 2950 220587 xE xE)) (xN 1900 2450 294027 (xN 1600 3200 170851 xE xE) xE)) (xN 1900 3050 220762 (xN 1900 2950 234101 (xN 1900 2900 240556 xE xE) xE) (xN 1900 3600 129110 (xN 1900 3200 199448 xE xE) xE))) (xN 2450 4000 129404 (xN 2450 3200 214825 (xN 2200 3600 163333 (xN 2200 3200 211667 xE xE) (xN 2450 2700 252118 xE xE)) (xN 2450 3800 155481 (xN 2450 3600 177676 xE xE) xE)) (xN 2600 3800 163829 (xN 2600 3600 182704 (xN 2450 4100 114124 xE xE) xE) (xN 2700 2950 228689 (xN 2700 2700 241537 xE xE) xE)))) (xN 3050 5013 31183 (xN 2900 4100 149056 (xN 2700 4100 137714 (xN 2700 3800 167928 (xN 2700 3600 184942 xE xE) (xN 2700 4000 148555 xE xE)) (xN 2900 3600 187254 (xN 2700 4216 123852 xE xE) xE)) (xN 2950 3800 174282 (xN 2950 3600 187442 (xN 2950 2950 220164 xE xE) xE) (xN 3050 3600 187409 (xN 2950 4216 140894 xE xE) xE))) (xN 3200 4216 150694 (xN 3200 3800 176401 (xN 3200 3600 186428 (xN 3200 3200 202331 xE xE) xE) (xN 3200 4100 158590 (xN 3200 4000 164922 xE xE) xE)) (xN 3800 5013 116621 (xN 3600 5013 106552 (xN 3400 5013 91483 xE xE) xE) (xN 4100 5013 125753 (xN 4000 5013 123352 xE xE) xE))))
set_option maxRecDepth 60000 in
theorem pieceT143_valid : tableOK pieceT143 = true := by decide +kernel
def pieceTree143 : FiniteTree := yS 0 1900 (yS 2 2700 (yS 1 1900 (yS 7 3800 (yS 2 2450 (yY 0 3) (yV 2 4)) (yS 2 2450 (yY 0 3) (yS 4 2900 (yV 0 3) (yS 3 2900 (yV 0 3) (yS 7 4000 (yS 6 3600 (yV 2 4) yC) (yS 6 3600 (yS 4 3050 (yV 0 3) (yS 7 4100 (yY 2 4) yC)) yC)))))) (yY 0 3)) (yS 7 3800 (yV 2 4) (yS 1 1900 (yS 7 4000 (yV 2 4) (yS 4 2950 (yV 0 3) (yS 2 2950 (yS 3 2950 (yV 0 3) (yS 6 3600 (yY 2 4) yC)) (yV 2 4)))) (yS 6 3600 (yV 1 4) yC)))) (yV 0 3)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree143_ok : check6 pieceT143 pieceB143 pieceTree143 = true := by decide +kernel
theorem pieceQ143 : NoBox pieceB143 := check6_sound pieceT143 pieceTree143 pieceT143_valid pieceB143 pieceTree143_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB144 : Box := packedBox #[1000,1600,2200,2600,2600,3600,3600,3600] #[2200,2200,3200,3200,3200,3800,3800,4216]
def pieceT144: TickTable := xN 3600 5013 106552 xE xE
set_option maxRecDepth 60000 in
theorem pieceT144_valid : tableOK pieceT144 = true := by decide +kernel
def pieceTree144 : FiniteTree := yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree144_ok : check6 pieceT144 pieceB144 pieceTree144 = true := by decide +kernel
theorem pieceQ144 : NoBox pieceB144 := check6_sound pieceT144 pieceTree144 pieceT144_valid pieceB144 pieceTree144_ok
def pieceB145 : Box := packedBox #[1000,1000,2200,2600,2600,3400,3800,3800] #[2200,2200,3200,3200,3200,3800,4216,4216]
def pieceT145: TickTable := xN 3800 5013 116621 (xN 3400 5013 91483 xE xE) xE
set_option maxRecDepth 60000 in
theorem pieceT145_valid : tableOK pieceT145 = true := by decide +kernel
def pieceTree145 : FiniteTree := yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree145_ok : check6 pieceT145 pieceB145 pieceTree145 = true := by decide +kernel
theorem pieceQ145 : NoBox pieceB145 := check6_sound pieceT145 pieceTree145 pieceT145_valid pieceB145 pieceTree145_ok
def pieceB146 : Box := packedBox #[1000,1000,2200,2600,3200,3400,3400,3400] #[1600,1600,2800,3400,3500,3800,3800,4216]
def pieceT146: TickTable := xN 2800 4000 153668 (xN 2500 3600 179599 (xN 1600 1600 429714 (xN 1300 1600 480650 (xN 1000 2500 274765 (xN 1000 1600 543350 xE xE) xE) (xN 1300 2500 292706 xE xE)) (xN 2200 3700 148944 (xN 2200 3600 163333 (xN 1600 2500 294664 xE xE) xE) (xN 2200 3800 133073 xE xE))) (xN 2600 4000 142154 (xN 2600 3700 173562 (xN 2600 3600 182704 (xN 2500 4000 134148 xE xE) xE) (xN 2600 3800 163829 xE xE)) (xN 2800 3700 178977 (xN 2800 3600 186428 xE xE) (xN 2800 3800 171071 xE xE)))) (xN 3400 3800 175757 (xN 3200 3700 181590 (xN 3000 4000 160860 (xN 3000 3700 181440 (xN 3000 3600 187492 xE xE) xE) (xN 3200 3600 186428 xE xE)) (xN 3400 3600 183586 (xN 3200 5013 67232 xE xE) (xN 3400 3700 179840 xE xE))) (xN 3600 5013 106552 (xN 3500 3600 181573 (xN 3400 5013 91483 (xN 3400 4000 166569 xE xE) xE) (xN 3500 3700 178342 xE xE)) (xN 3800 5013 116621 (xN 3700 5013 112080 xE xE) (xN 4000 5013 123352 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT146_valid : tableOK pieceT146 = true := by decide +kernel
def pieceTree146 : FiniteTree := yS 1 1300 yR (yS 7 3800 (yS 6 3600 (yY 2 4) (yS 3 3000 (yS 7 3700 (yV 2 4) yC) (yS 7 3700 (yV 2 4) yC))) (yS 7 4000 (yS 3 3000 (yS 5 3600 (yS 2 2500 (yS 0 1300 (yY 0 1) (yV 0 1)) (yS 6 3600 (yY 2 4) yC)) yC) (yS 5 3600 (yS 2 2500 (yS 0 1300 (yY 0 1) (yV 0 1)) (yS 6 3600 (yY 2 4) yC)) yC)) yC))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree146_ok : check6 pieceT146 pieceB146 pieceTree146 = true := by decide +kernel
theorem pieceQ146 : NoBox pieceB146 := check6_sound pieceT146 pieceTree146 pieceT146_valid pieceB146 pieceTree146_ok
def pieceB147 : Box := packedBox #[1000,1600,2200,2600,3200,3400,3400,3400] #[2200,2200,2800,3400,3500,3600,3800,4216]
def pieceT147: TickTable := xN 2600 3700 173562 (xN 2200 2800 251149 (xN 1750 2500 292310 (xN 1600 2350 317322 (xN 1600 1750 406376 (xN 1000 2350 319660 (xN 1000 1900 448559 xE xE) xE) (xN 1600 1900 383793 xE xE)) (xN 1750 1750 387181 (xN 1600 3000 211374 (xN 1600 2500 294664 xE xE) xE) (xN 1750 2350 311773 xE xE))) (xN 1900 2800 253097 (xN 1900 2350 305093 (xN 1750 3500 125339 (xN 1750 3000 221322 xE xE) xE) (xN 1900 2500 288407 xE xE)) (xN 1900 3600 129110 (xN 1900 3500 149491 (xN 1900 3000 227508 xE xE) xE) (xN 2200 2500 277043 xE xE)))) (xN 2350 4000 118019 (xN 2200 3700 148944 (xN 2200 3500 176600 (xN 2200 3350 194887 (xN 2200 3000 232231 xE xE) xE) (xN 2200 3600 163333 xE xE)) (xN 2350 3500 184170 (xN 2350 3350 199757 (xN 2200 3800 133073 xE xE) xE) (xN 2350 3600 172978 xE xE))) (xN 2500 3800 158596 (xN 2500 3600 179599 (xN 2500 3500 189153 (xN 2500 3350 202524 xE xE) xE) (xN 2500 3700 169448 xE xE)) (xN 2600 3500 191328 (xN 2600 3350 203411 (xN 2500 4000 134148 xE xE) xE) (xN 2600 3600 182704 xE xE))))) (xN 3200 4000 164922 (xN 3000 3700 181440 (xN 2800 3800 171071 (xN 2800 3000 223090 (xN 2600 4000 142154 (xN 2600 3800 163829 xE xE) xE) (xN 2800 3600 186428 xE xE)) (xN 3000 3500 193176 (xN 3000 3350 201040 (xN 2800 4000 153668 xE xE) xE) (xN 3000 3600 187492 xE xE))) (xN 3175 4000 164558 (xN 3175 3350 197611 (xN 3000 4000 160860 (xN 3000 3800 175004 xE xE) xE) (xN 3175 3500 191300 xE xE)) (xN 3200 3600 186428 (xN 3200 3500 190922 (xN 3175 5013 63014 xE xE) xE) (xN 3200 3700 181590 xE xE)))) (xN 3400 5013 91483 (xN 3350 5013 86565 (xN 3350 3500 188120 (xN 3350 3350 192976 (xN 3200 5013 67232 xE xE) xE) (xN 3350 4000 166356 xE xE)) (xN 3400 3800 175757 (xN 3400 3600 183586 (xN 3400 3500 186992 xE xE) xE) (xN 3400 4000 166569 xE xE))) (xN 3600 5013 106552 (xN 3500 3700 178342 (xN 3500 3600 181573 (xN 3500 3500 184460 xE xE) xE) (xN 3500 5013 99803 xE xE)) (xN 3800 5013 116621 (xN 3700 5013 112080 xE xE) (xN 4000 5013 123352 xE xE)))))
set_option maxRecDepth 60000 in
theorem pieceT147_valid : tableOK pieceT147 = true := by decide +kernel
def pieceTree147 : FiniteTree := yS 0 1600 (yS 7 3800 (yS 3 3000 (yS 6 3600 (yY 2 4) (yS 2 2500 (yS 7 3700 (yV 2 4) yC) (yV 2 4))) (yS 6 3600 (yY 2 4) (yS 2 2500 (yS 6 3700 (yY 2 4) yC) (yV 2 4)))) (yS 3 3000 (yS 7 4000 (yS 2 2500 (yS 6 3600 (yS 1 1900 (yS 2 2350 (yY 0 1) (yS 0 1300 (yS 6 3500 (yY 2 4) yC) (yS 6 3500 (yY 2 4) yC))) (yS 4 3350 (yY 1 4) yC)) yC) (yS 6 3600 (yY 2 4) yC)) yC) (yS 7 4000 (yS 2 2500 (yS 6 3600 (yS 1 1900 (yS 2 2350 (yY 0 1) (yS 0 1300 (yS 3 3200 (yY 2 4) (yY 2 4)) (yS 3 3200 (yY 2 4) (yY 2 4)))) (yS 6 3500 (yV 1 4) yC)) yC) (yS 6 3600 (yY 2 4) yC)) yC))) (yS 7 3800 (yS 3 3000 (yS 6 3600 (yY 2 4) (yS 2 2500 (yS 7 3700 (yV 2 4) yC) (yV 2 4))) (yS 6 3600 (yY 2 4) (yS 2 2500 (yS 6 3700 (yY 2 4) yC) (yV 2 4)))) (yS 3 3000 (yS 0 1900 (yS 2 2500 (yS 1 1900 (yS 7 4000 (yS 0 1750 (yY 0 2) (yV 0 2)) yC) (yY 0 2)) (yS 7 4000 (yS 1 1900 (yS 6 3600 (yY 2 4) yC) (yS 6 3600 (yV 1 4) yC)) yC)) (yY 0 3)) (yS 7 4000 (yS 2 2500 (yS 6 3600 (yS 1 1900 (yS 4 3350 (yS 3 3175 (yS 6 3500 (yS 2 2350 (yS 1 1750 (yV 0 1) (yY 1 4)) (yY 2 4)) yC) (yS 6 3500 (yS 2 2350 (yS 1 1750 (yV 0 1) (yY 1 4)) (yY 2 4)) yC)) yC) (yS 6 3500 (yV 1 4) yC)) yC) (yS 6 3600 (yY 2 4) yC)) yC)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree147_ok : check6 pieceT147 pieceB147 pieceTree147 = true := by decide +kernel
theorem pieceQ147 : NoBox pieceB147 := check6_sound pieceT147 pieceTree147 pieceT147_valid pieceB147 pieceTree147_ok
def pieceB148 : Box := packedBox #[1000,1600,2200,2600,3200,3600,3600,3600] #[2200,2200,2800,3400,3500,3800,3800,4216]
def pieceT148: TickTable := xN 3600 5013 106552 (xN 3200 5013 67232 xE xE) xE
set_option maxRecDepth 60000 in
theorem pieceT148_valid : tableOK pieceT148 = true := by decide +kernel
def pieceTree148 : FiniteTree := yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree148_ok : check6 pieceT148 pieceB148 pieceTree148 = true := by decide +kernel
theorem pieceQ148 : NoBox pieceB148 := check6_sound pieceT148 pieceTree148 pieceT148_valid pieceB148 pieceTree148_ok
def pieceB149 : Box := packedBox #[1000,1000,2200,2600,3500,3500,3500,3500] #[2200,2200,2800,3400,3800,3800,3800,4216]
def pieceT149: TickTable := xN 3500 5013 99803 xE xE
set_option maxRecDepth 60000 in
theorem pieceT149_valid : tableOK pieceT149 = true := by decide +kernel
def pieceTree149 : FiniteTree := yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree149_ok : check6 pieceT149 pieceB149 pieceTree149 = true := by decide +kernel
theorem pieceQ149 : NoBox pieceB149 := check6_sound pieceT149 pieceTree149 pieceT149_valid pieceB149 pieceTree149_ok
def pieceB150 : Box := packedBox #[1000,1000,2800,2800,3200,3400,3400,3400] #[2200,2200,3400,3400,3800,3800,3800,4216]
def pieceT150: TickTable := xN 3400 4000 166569 (xN 3200 3600 186428 (xN 3100 3800 175984 (xN 2800 4000 153668 (xN 2800 3800 171071 xE xE) xE) (xN 3100 4000 163230 xE xE)) (xN 3200 5013 67232 (xN 3200 3800 176401 xE xE) (xN 3400 3800 175757 xE xE))) (xN 3600 5013 106552 (xN 3500 3800 174775 (xN 3500 3600 181573 (xN 3400 5013 91483 xE xE) xE) (xN 3500 5013 99803 xE xE)) (xN 3800 5013 116621 (xN 3800 3800 169527 xE xE) (xN 4000 5013 123352 xE xE)))
set_option maxRecDepth 60000 in
theorem pieceT150_valid : tableOK pieceT150 = true := by decide +kernel
def pieceTree150 : FiniteTree := yS 7 3800 (yV 2 4) (yS 1 1600 (yS 1 1300 yR (yS 4 3500 (yS 7 4000 (yS 3 3100 (yS 5 3600 (yV 2 4) yC) (yV 2 4)) yC) yC)) (yS 4 3500 (yS 0 1600 (yS 7 4000 (yS 3 3100 (yS 5 3600 (yV 2 4) yC) (yV 2 4)) yC) (yS 7 4000 (yS 3 3100 (yS 5 3600 (yV 2 4) yC) (yV 2 4)) yC)) yC))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree150_ok : check6 pieceT150 pieceB150 pieceTree150 = true := by decide +kernel
theorem pieceQ150 : NoBox pieceB150 := check6_sound pieceT150 pieceTree150 pieceT150_valid pieceB150 pieceTree150_ok
def pieceB151 : Box := packedBox #[1000,1000,2200,2600,3200,3400,3800,3800] #[2200,2200,3400,3400,3800,3800,4216,4216]
def pieceT151: TickTable := xN 3400 5013 91483 (xN 3200 5013 67232 xE xE) (xN 3800 5013 116621 xE xE)
set_option maxRecDepth 60000 in
theorem pieceT151_valid : tableOK pieceT151 = true := by decide +kernel
def pieceTree151 : FiniteTree := yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree151_ok : check6 pieceT151 pieceB151 pieceTree151 = true := by decide +kernel
theorem pieceQ151 : NoBox pieceB151 := check6_sound pieceT151 pieceTree151 pieceT151_valid pieceB151 pieceTree151_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def pieceB152 : Box := packedBox #[1000,1000,2200,2600,2600,3800,3800,3800] #[2200,2200,3400,3400,4216,4216,4216,4216]
def pieceT152: TickTable := xN 3800 5013 116621 xE xE
set_option maxRecDepth 60000 in
theorem pieceT152_valid : tableOK pieceT152 = true := by decide +kernel
def pieceTree152 : FiniteTree := yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree152_ok : check6 pieceT152 pieceB152 pieceTree152 = true := by decide +kernel
theorem pieceQ152 : NoBox pieceB152 := check6_sound pieceT152 pieceTree152 pieceT152_valid pieceB152 pieceTree152_ok
def pieceB153 : Box := packedBox #[1000,2200,2200,2600,2600,2600,2600,3400] #[3400,3400,3400,3400,4216,4216,4216,4216]
def pieceT153: TickTable := xN 2800 3400 200103 (xN 2500 3200 214899 (xN 2200 3200 211667 (xN 1900 3400 167601 (xN 1600 3400 119678 (xN 1600 3000 211374 xE xE) xE) (xN 2200 3000 232231 (xN 2200 2800 251149 xE xE) xE)) (xN 2200 3800 133073 (xN 2200 3600 163333 (xN 2200 3400 188979 xE xE) xE) (xN 2200 4000 93882 xE xE))) (xN 2600 3800 163829 (xN 2600 3000 228195 (xN 2500 4000 134148 (xN 2500 3400 198185 xE xE) xE) (xN 2600 3400 199490 (xN 2600 3200 214581 xE xE) xE)) (xN 2800 3000 223090 (xN 2800 2800 232497 (xN 2600 4000 142154 xE xE) xE) (xN 2800 3200 212294 xE xE)))) (xN 3200 5013 67232 (xN 3000 3800 175004 (xN 2800 4000 153668 (xN 2800 3800 171071 (xN 2800 3600 186428 xE xE) xE) (xN 3000 3400 198506 (xN 3000 3000 216345 xE xE) xE)) (xN 3200 3400 195073 (xN 3200 3200 202331 (xN 3000 4000 160860 xE xE) xE) (xN 3200 4000 164922 xE xE))) (xN 3400 5013 91483 (xN 3400 3800 175757 (xN 3400 3600 183586 (xN 3400 3400 190050 xE xE) xE) (xN 3400 4000 166569 xE xE)) (xN 3800 5013 116621 (xN 3800 3800 169527 (xN 3600 5013 106552 xE xE) xE) (xN 4000 5013 123352 xE xE))))
set_option maxRecDepth 60000 in
theorem pieceT153_valid : tableOK pieceT153 = true := by decide +kernel
def pieceTree153 : FiniteTree := yS 6 3400 (yV 1 4) (yS 0 2200 (yS 7 3800 (yV 1 5) (yS 5 3400 (yS 6 3800 (yV 1 4) (yS 2 2800 (yS 4 3000 (yV 1 3) (yS 0 1600 (yS 4 3200 (yV 1 3) (yS 3 3000 (yS 7 4000 (yY 1 5) yC) (yS 7 4000 (yY 1 5) yC))) (yS 3 3000 (yV 0 4) (yS 2 2500 (yS 3 3200 (yV 0 4) (yS 0 1900 (yS 7 4000 (yY 1 5) yC) (yV 0 4))) (yV 0 4))))) (yS 6 4000 (yY 1 4) yC))) (yS 4 3400 (yS 2 2800 (yS 5 3800 (yS 0 1600 (yS 6 3800 (yS 4 3000 (yY 1 4) (yS 6 3600 (yV 1 4) yC)) yC) (yS 6 3800 (yS 4 3000 (yV 0 3) (yS 6 3600 (yV 1 4) yC)) yC)) yC) (yS 6 3800 (yS 1 2800 (yS 5 3600 (yV 1 4) yC) (yV 1 4)) yC)) yC))) (yS 6 3800 (yY 0 5) (yS 5 3400 (yV 0 4) yC)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree153_ok : check6 pieceT153 pieceB153 pieceTree153 = true := by decide +kernel
theorem pieceQ153 : NoBox pieceB153 := check6_sound pieceT153 pieceTree153 pieceT153_valid pieceB153 pieceTree153_ok
def pieceB154 : Box := packedBox #[1000,1000,1000,3400,3400,3400,3400,3400] #[4216,4216,4216,4216,4216,4216,4216,4216]
def pieceT154: TickTable := xN 3400 5013 91483 xE xE
set_option maxRecDepth 60000 in
theorem pieceT154_valid : tableOK pieceT154 = true := by decide +kernel
def pieceTree154 : FiniteTree := yC
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem pieceTree154_ok : check6 pieceT154 pieceB154 pieceTree154 = true := by decide +kernel
theorem pieceQ154 : NoBox pieceB154 := check6_sound pieceT154 pieceTree154 pieceT154_valid pieceB154 pieceTree154_ok
end
end A023393M6
namespace A023393M6
noncomputable section
open A023393M5
def jZ161 : Box := packedBox #[1000,1600,1900,2600,2600,2600,3400,3400] #[1900,1900,2200,3400,4216,4216,4216,4216]
theorem edgeArrllrrrrl : goLeft jZ161 5 3400 = pieceB006 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ8 : goRight jZ161 5 3400 = pieceB007 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllrrrrl : NoBox jZ161 := by
  apply glue _ 5 3400
  · rw [edgeArrllrrrrl]; exact pieceQ006
  · rw [jZ8]; exact pieceQ007
def jZ164 : Box := packedBox #[1000,1900,1900,2600,3000,3000,3400,3400] #[2200,2200,2200,3400,3400,3400,4216,4216]
theorem edgeArrllrrrrrlr : goLeft jZ164 0 1600 = pieceB009 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ11 : goRight jZ164 0 1600 = pieceB010 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllrrrrrlr : NoBox jZ164 := by
  apply glue _ 0 1600
  · rw [edgeArrllrrrrrlr]; exact pieceQ009
  · rw [jZ11]; exact pieceQ010
def jZ163 : Box := packedBox #[1000,1900,1900,2600,2600,2600,3400,3400] #[2200,2200,2200,3400,3400,3400,4216,4216]
theorem edgeArrllrrrrrl : goLeft jZ163 4 3000 = pieceB008 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ10 : goRight jZ163 4 3000 = jZ164 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllrrrrrl : NoBox jZ163 := by
  apply glue _ 4 3000
  · rw [edgeArrllrrrrrl]; exact pieceQ008
  · rw [jZ10]; exact topQrrllrrrrrlr
def jZ162 : Box := packedBox #[1000,1900,1900,2600,2600,2600,3400,3400] #[2200,2200,2200,3400,4216,4216,4216,4216]
theorem edgeArrllrrrrr : goLeft jZ162 5 3400 = jZ163 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ9 : goRight jZ162 5 3400 = pieceB011 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllrrrrr : NoBox jZ162 := by
  apply glue _ 5 3400
  · rw [edgeArrllrrrrr]; exact topQrrllrrrrrl
  · rw [jZ9]; exact pieceQ011
def jZ160 : Box := packedBox #[1000,1600,1900,2600,2600,2600,3400,3400] #[2200,2200,2200,3400,4216,4216,4216,4216]
theorem edgeArrllrrrr : goLeft jZ160 1 1900 = jZ161 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ7 : goRight jZ160 1 1900 = jZ162 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllrrrr : NoBox jZ160 := by
  apply glue _ 1 1900
  · rw [edgeArrllrrrr]; exact topQrrllrrrrl
  · rw [jZ7]; exact topQrrllrrrrr
def jZ159 : Box := packedBox #[1000,1600,1900,2600,2600,2600,2600,3400] #[2200,2200,2200,3400,4216,4216,4216,4216]
theorem edgeArrllrrr : goLeft jZ159 6 3400 = pieceB005 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ6 : goRight jZ159 6 3400 = jZ160 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllrrr : NoBox jZ159 := by
  apply glue _ 6 3400
  · rw [edgeArrllrrr]; exact pieceQ005
  · rw [jZ6]; exact topQrrllrrrr
def jZ158 : Box := packedBox #[1000,1600,1600,2600,2600,2600,2600,3400] #[2200,2200,2200,3400,4216,4216,4216,4216]
theorem edgeArrllrr : goLeft jZ158 2 1900 = pieceB004 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ5 : goRight jZ158 2 1900 = jZ159 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllrr : NoBox jZ158 := by
  apply glue _ 2 1900
  · rw [edgeArrllrr]; exact pieceQ004
  · rw [jZ5]; exact topQrrllrrr
def jZ157 : Box := packedBox #[1000,1600,1600,2600,2600,2600,2600,2600] #[2200,2200,2200,3400,4216,4216,4216,4216]
theorem edgeArrllr : goLeft jZ157 7 3400 = pieceB003 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ4 : goRight jZ157 7 3400 = jZ158 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrllr : NoBox jZ157 := by
  apply glue _ 7 3400
  · rw [edgeArrllr]; exact pieceQ003
  · rw [jZ4]; exact topQrrllrr
def jZ156 : Box := packedBox #[1000,1000,1000,2600,2600,2600,2600,2600] #[2200,2200,2200,3400,4216,4216,4216,4216]
theorem edgeArrll : goLeft jZ156 1 1600 = pieceB002 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ3 : goRight jZ156 1 1600 = jZ157 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrll : NoBox jZ156 := by
  apply glue _ 1 1600
  · rw [edgeArrll]; exact pieceQ002
  · rw [jZ3]; exact topQrrllr
def jZ180 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3400,4000] #[1600,1600,2800,3000,3400,3400,3600,4216]
theorem edgeArrlrrlrlrlllrrrrllr : goLeft jZ180 0 1300 = pieceB020 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ27 : goRight jZ180 0 1300 = pieceB021 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrllr : NoBox jZ180 := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlllrrrrllr]; exact pieceQ020
  · rw [jZ27]; exact pieceQ021
def jZ179 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3400,3800] #[1600,1600,2800,3000,3400,3400,3600,4216]
theorem edgeArrlrrlrlrlllrrrrll : goLeft jZ179 7 4000 = pieceB019 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ26 : goRight jZ179 7 4000 = jZ180 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrll : NoBox jZ179 := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrlllrrrrll]; exact pieceQ019
  · rw [jZ26]; exact topQrrlrrlrlrlllrrrrllr
def jZ178 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3400,3800] #[1600,1600,2800,3400,3400,3400,3600,4216]
theorem edgeArrlrrlrlrlllrrrrl : goLeft jZ178 3 3000 = jZ179 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ25 : goRight jZ178 3 3000 = pieceB022 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrl : NoBox jZ178 := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrlllrrrrl]; exact topQrrlrrlrlrlllrrrrll
  · rw [jZ25]; exact pieceQ022
def jZ185 : Box := packedBox #[1150,1300,2500,2600,3000,3000,3600,4000] #[1300,1600,2800,3000,3400,3400,3800,4216]
theorem edgeArrlrrlrlrlllrrrrrlrlr : goLeft jZ185 5 3200 = pieceB025 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ32 : goRight jZ185 5 3200 = pieceB026 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrlrlr : NoBox jZ185 := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrlllrrrrrlrlr]; exact pieceQ025
  · rw [jZ32]; exact pieceQ026
def jZ184 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3600,4000] #[1300,1600,2800,3000,3400,3400,3800,4216]
theorem edgeArrlrrlrlrlllrrrrrlrl : goLeft jZ184 0 1150 = pieceB024 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ31 : goRight jZ184 0 1150 = jZ185 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrlrl : NoBox jZ184 := by
  apply glue _ 0 1150
  · rw [edgeArrlrrlrlrlllrrrrrlrl]; exact pieceQ024
  · rw [jZ31]; exact topQrrlrrlrlrlllrrrrrlrlr
def jZ187 : Box := packedBox #[1300,1300,2500,2600,3000,3000,3600,4000] #[1600,1600,2800,3000,3200,3400,3800,4216]
theorem edgeArrlrrlrlrlllrrrrrlrrl : goLeft jZ187 5 3200 = pieceB027 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ34 : goRight jZ187 5 3200 = pieceB028 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrlrrl : NoBox jZ187 := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrlllrrrrrlrrl]; exact pieceQ027
  · rw [jZ34]; exact pieceQ028
def jZ186 : Box := packedBox #[1300,1300,2500,2600,3000,3000,3600,4000] #[1600,1600,2800,3000,3400,3400,3800,4216]
theorem edgeArrlrrlrlrlllrrrrrlrr : goLeft jZ186 4 3200 = jZ187 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ33 : goRight jZ186 4 3200 = pieceB029 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrlrr : NoBox jZ186 := by
  apply glue _ 4 3200
  · rw [edgeArrlrrlrlrlllrrrrrlrr]; exact topQrrlrrlrlrlllrrrrrlrrl
  · rw [jZ33]; exact pieceQ029
def jZ183 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3600,4000] #[1600,1600,2800,3000,3400,3400,3800,4216]
theorem edgeArrlrrlrlrlllrrrrrlr : goLeft jZ183 0 1300 = jZ184 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ30 : goRight jZ183 0 1300 = jZ186 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrlr : NoBox jZ183 := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlllrrrrrlr]; exact topQrrlrrlrlrlllrrrrrlrl
  · rw [jZ30]; exact topQrrlrrlrlrlllrrrrrlrr
def jZ182 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3600,3800] #[1600,1600,2800,3000,3400,3400,3800,4216]
theorem edgeArrlrrlrlrlllrrrrrl : goLeft jZ182 7 4000 = pieceB023 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ29 : goRight jZ182 7 4000 = jZ183 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrl : NoBox jZ182 := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrlllrrrrrl]; exact pieceQ023
  · rw [jZ29]; exact topQrrlrrlrlrlllrrrrrlr
def jZ189 : Box := packedBox #[1000,1300,2500,3000,3000,3000,3600,4000] #[1600,1600,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrlllrrrrrrr : goLeft jZ189 0 1300 = pieceB031 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ36 : goRight jZ189 0 1300 = pieceB032 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrrr : NoBox jZ189 := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlllrrrrrrr]; exact pieceQ031
  · rw [jZ36]; exact pieceQ032
def jZ188 : Box := packedBox #[1000,1300,2500,3000,3000,3000,3600,3800] #[1600,1600,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrlllrrrrrr : goLeft jZ188 7 4000 = pieceB030 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ35 : goRight jZ188 7 4000 = jZ189 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrrr : NoBox jZ188 := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrlllrrrrrr]; exact pieceQ030
  · rw [jZ35]; exact topQrrlrrlrlrlllrrrrrrr
def jZ181 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3600,3800] #[1600,1600,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrlllrrrrr : goLeft jZ181 3 3000 = jZ182 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ28 : goRight jZ181 3 3000 = jZ188 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrrr : NoBox jZ181 := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrlllrrrrr]; exact topQrrlrrlrlrlllrrrrrl
  · rw [jZ28]; exact topQrrlrrlrlrlllrrrrrr
def jZ177 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3400,3800] #[1600,1600,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrlllrrrr : goLeft jZ177 6 3600 = jZ178 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ24 : goRight jZ177 6 3600 = jZ181 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrrr : NoBox jZ177 := by
  apply glue _ 6 3600
  · rw [edgeArrlrrlrlrlllrrrr]; exact topQrrlrrlrlrlllrrrrl
  · rw [jZ24]; exact topQrrlrrlrlrlllrrrrr
def jZ176 : Box := packedBox #[1000,1300,2500,2600,2600,3000,3400,3800] #[1600,1600,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrlllrrr : goLeft jZ176 4 3000 = pieceB018 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ23 : goRight jZ176 4 3000 = jZ177 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrrr : NoBox jZ176 := by
  apply glue _ 4 3000
  · rw [edgeArrlrrlrlrlllrrr]; exact pieceQ018
  · rw [jZ23]; exact topQrrlrrlrlrlllrrrr
def jZ175 : Box := packedBox #[1000,1300,2200,2600,2600,3000,3400,3800] #[1600,1600,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrlllrr : goLeft jZ175 2 2500 = pieceB017 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ22 : goRight jZ175 2 2500 = jZ176 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllrr : NoBox jZ175 := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrlllrr]; exact pieceQ017
  · rw [jZ22]; exact topQrrlrrlrlrlllrrr
def jZ174 : Box := packedBox #[1000,1300,2200,2600,2600,2600,3400,3800] #[1600,1600,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrlllr : goLeft jZ174 5 3000 = pieceB016 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ21 : goRight jZ174 5 3000 = jZ175 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlllr : NoBox jZ174 := by
  apply glue _ 5 3000
  · rw [edgeArrlrrlrlrlllr]; exact pieceQ016
  · rw [jZ21]; exact topQrrlrrlrlrlllrr
def jZ173 : Box := packedBox #[1000,1000,2200,2600,2600,2600,3400,3800] #[1600,1600,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrlll : goLeft jZ173 1 1300 = pieceB015 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ20 : goRight jZ173 1 1300 = jZ174 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlll : NoBox jZ173 := by
  apply glue _ 1 1300
  · rw [edgeArrlrrlrlrlll]; exact pieceQ015
  · rw [jZ20]; exact topQrrlrrlrlrlllr
def jZ196 : Box := packedBox #[1000,1600,2200,2900,2900,3000,3400,3800] #[1600,1900,2800,3200,3200,3200,3800,4216]
theorem edgeArrlrrlrlrllrrllrlr : goLeft jZ196 1 1750 = pieceB036 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ43 : goRight jZ196 1 1750 = pieceB037 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrllrlr : NoBox jZ196 := by
  apply glue _ 1 1750
  · rw [edgeArrlrrlrlrllrrllrlr]; exact pieceQ036
  · rw [jZ43]; exact pieceQ037
def jZ195 : Box := packedBox #[1000,1600,2200,2600,2900,3000,3400,3800] #[1600,1900,2800,3200,3200,3200,3800,4216]
theorem edgeArrlrrlrlrllrrllrl : goLeft jZ195 3 2900 = pieceB035 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ42 : goRight jZ195 3 2900 = jZ196 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrllrl : NoBox jZ195 := by
  apply glue _ 3 2900
  · rw [edgeArrlrrlrlrllrrllrl]; exact pieceQ035
  · rw [jZ42]; exact topQrrlrrlrlrllrrllrlr
def jZ194 : Box := packedBox #[1000,1600,2200,2600,2900,3000,3400,3800] #[1600,2200,2800,3200,3200,3200,3800,4216]
theorem edgeArrlrrlrlrllrrllr : goLeft jZ194 1 1900 = jZ195 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ41 : goRight jZ194 1 1900 = pieceB038 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrllr : NoBox jZ194 := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrllrrllr]; exact topQrrlrrlrlrllrrllrl
  · rw [jZ41]; exact pieceQ038
def jZ193 : Box := packedBox #[1000,1600,2200,2600,2600,3000,3400,3800] #[1600,2200,2800,3200,3200,3200,3800,4216]
theorem edgeArrlrrlrlrllrrll : goLeft jZ193 4 2900 = pieceB034 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ40 : goRight jZ193 4 2900 = jZ194 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrll : NoBox jZ193 := by
  apply glue _ 4 2900
  · rw [edgeArrlrrlrlrllrrll]; exact pieceQ034
  · rw [jZ40]; exact topQrrlrrlrlrllrrllr
def jZ203 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3400,4000] #[1600,1900,2800,3000,3400,3400,3600,4216]
theorem edgeArrlrrlrlrllrrlrrlllrr : goLeft jZ203 0 1300 = pieceB042 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ50 : goRight jZ203 0 1300 = pieceB043 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrlllrr : NoBox jZ203 := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrllrrlrrlllrr]; exact pieceQ042
  · rw [jZ50]; exact pieceQ043
def jZ202 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3400,3800] #[1600,1900,2800,3000,3400,3400,3600,4216]
theorem edgeArrlrrlrlrllrrlrrlllr : goLeft jZ202 7 4000 = pieceB041 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ49 : goRight jZ202 7 4000 = jZ203 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrlllr : NoBox jZ202 := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrllrrlrrlllr]; exact pieceQ041
  · rw [jZ49]; exact topQrrlrrlrlrllrrlrrlllrr
def jZ201 : Box := packedBox #[1000,1600,2200,2600,3000,3200,3400,3800] #[1600,1900,2800,3000,3400,3400,3600,4216]
theorem edgeArrlrrlrlrllrrlrrlll : goLeft jZ201 2 2500 = pieceB040 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ48 : goRight jZ201 2 2500 = jZ202 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrlll : NoBox jZ201 := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrllrrlrrlll]; exact pieceQ040
  · rw [jZ48]; exact topQrrlrrlrlrllrrlrrlllr
def jZ200 : Box := packedBox #[1000,1600,2200,2600,3000,3200,3400,3800] #[1600,2200,2800,3000,3400,3400,3600,4216]
theorem edgeArrlrrlrlrllrrlrrll : goLeft jZ200 1 1900 = jZ201 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ47 : goRight jZ200 1 1900 = pieceB044 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrll : NoBox jZ200 := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrllrrlrrll]; exact topQrrlrrlrlrllrrlrrlll
  · rw [jZ47]; exact pieceQ044
def jZ205 : Box := packedBox #[1000,1600,2200,3000,3000,3200,3400,3800] #[1600,1900,2800,3400,3400,3400,3600,4216]
theorem edgeArrlrrlrlrllrrlrrlrl : goLeft jZ205 2 2500 = pieceB045 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ52 : goRight jZ205 2 2500 = pieceB046 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrlrl : NoBox jZ205 := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrllrrlrrlrl]; exact pieceQ045
  · rw [jZ52]; exact pieceQ046
def jZ204 : Box := packedBox #[1000,1600,2200,3000,3000,3200,3400,3800] #[1600,2200,2800,3400,3400,3400,3600,4216]
theorem edgeArrlrrlrlrllrrlrrlr : goLeft jZ204 1 1900 = jZ205 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ51 : goRight jZ204 1 1900 = pieceB047 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrlr : NoBox jZ204 := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrllrrlrrlr]; exact topQrrlrrlrlrllrrlrrlrl
  · rw [jZ51]; exact pieceQ047
def jZ199 : Box := packedBox #[1000,1600,2200,2600,3000,3200,3400,3800] #[1600,2200,2800,3400,3400,3400,3600,4216]
theorem edgeArrlrrlrlrllrrlrrl : goLeft jZ199 3 3000 = jZ200 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ46 : goRight jZ199 3 3000 = jZ204 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrl : NoBox jZ199 := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrllrrlrrl]; exact topQrrlrrlrlrllrrlrrll
  · rw [jZ46]; exact topQrrlrrlrlrllrrlrrlr
def jZ214 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3600,4100] #[1300,1900,2800,3000,3300,3300,3700,4216]
theorem edgeArrlrrlrlrllrrlrrrllrrlrll : goLeft jZ214 3 2800 = pieceB051 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ61 : goRight jZ214 3 2800 = pieceB052 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrllrrlrll : NoBox jZ214 := by
  apply glue _ 3 2800
  · rw [edgeArrlrrlrlrllrrlrrrllrrlrll]; exact pieceQ051
  · rw [jZ61]; exact pieceQ052
def jZ215 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3700,4100] #[1300,1900,2800,3000,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrllrrlrlr : goLeft jZ215 3 2800 = pieceB053 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ62 : goRight jZ215 3 2800 = pieceB054 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrllrrlrlr : NoBox jZ215 := by
  apply glue _ 3 2800
  · rw [edgeArrlrrlrlrllrrlrrrllrrlrlr]; exact pieceQ053
  · rw [jZ62]; exact pieceQ054
def jZ213 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3600,4100] #[1300,1900,2800,3000,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrllrrlrl : goLeft jZ213 6 3700 = jZ214 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ60 : goRight jZ213 6 3700 = jZ215 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrllrrlrl : NoBox jZ213 := by
  apply glue _ 6 3700
  · rw [edgeArrlrrlrlrllrrlrrrllrrlrl]; exact topQrrlrrlrlrllrrlrrrllrrlrll
  · rw [jZ60]; exact topQrrlrrlrlrllrrlrrrllrrlrlr
def jZ212 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3600,4100] #[1600,1900,2800,3000,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrllrrlr : goLeft jZ212 0 1300 = jZ213 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ59 : goRight jZ212 0 1300 = pieceB055 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrllrrlr : NoBox jZ212 := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrllrrlrrrllrrlr]; exact topQrrlrrlrlrllrrlrrrllrrlrl
  · rw [jZ59]; exact pieceQ055
def jZ211 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3600,4000] #[1600,1900,2800,3000,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrllrrl : goLeft jZ211 7 4100 = pieceB050 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ58 : goRight jZ211 7 4100 = jZ212 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrllrrl : NoBox jZ211 := by
  apply glue _ 7 4100
  · rw [edgeArrlrrlrlrllrrlrrrllrrl]; exact pieceQ050
  · rw [jZ58]; exact topQrrlrrlrlrllrrlrrrllrrlr
def jZ210 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3600,4000] #[1600,2200,2800,3000,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrllrr : goLeft jZ210 1 1900 = jZ211 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ57 : goRight jZ210 1 1900 = pieceB056 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrllrr : NoBox jZ210 := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrllrrlrrrllrr]; exact topQrrlrrlrlrllrrlrrrllrrl
  · rw [jZ57]; exact pieceQ056
def jZ209 : Box := packedBox #[1000,1600,2500,2600,3000,3200,3600,3800] #[1600,2200,2800,3000,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrllr : goLeft jZ209 7 4000 = pieceB049 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ56 : goRight jZ209 7 4000 = jZ210 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrllr : NoBox jZ209 := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrllrrlrrrllr]; exact pieceQ049
  · rw [jZ56]; exact topQrrlrrlrlrllrrlrrrllrr
def jZ208 : Box := packedBox #[1000,1600,2200,2600,3000,3200,3600,3800] #[1600,2200,2800,3000,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrll : goLeft jZ208 2 2500 = pieceB048 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ55 : goRight jZ208 2 2500 = jZ209 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrll : NoBox jZ208 := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrllrrlrrrll]; exact pieceQ048
  · rw [jZ55]; exact topQrrlrrlrlrllrrlrrrllr
def jZ207 : Box := packedBox #[1000,1600,2200,2600,3000,3200,3600,3800] #[1600,2200,2800,3000,3400,3400,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrl : goLeft jZ207 5 3300 = jZ208 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ54 : goRight jZ207 5 3300 = pieceB057 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrl : NoBox jZ207 := by
  apply glue _ 5 3300
  · rw [edgeArrlrrlrlrllrrlrrrl]; exact topQrrlrrlrlrllrrlrrrll
  · rw [jZ54]; exact pieceQ057
def jZ219 : Box := packedBox #[1000,1600,2200,3000,3000,3200,3600,3800] #[1600,1900,2500,3300,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrrlll : goLeft jZ219 0 1300 = pieceB058 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ66 : goRight jZ219 0 1300 = pieceB059 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlll : NoBox jZ219 := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrllrrlrrrrlll]; exact pieceQ058
  · rw [jZ66]; exact pieceQ059
def jZ218 : Box := packedBox #[1000,1600,2200,3000,3000,3200,3600,3800] #[1600,2200,2500,3300,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrrll : goLeft jZ218 1 1900 = jZ219 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ65 : goRight jZ218 1 1900 = pieceB060 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrll : NoBox jZ218 := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrllrrlrrrrll]; exact topQrrlrrlrlrllrrlrrrrlll
  · rw [jZ65]; exact pieceQ060
def jZ224 : Box := packedBox #[1000,1600,2500,3000,3000,3200,3600,4100] #[1300,1900,2800,3300,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrrlrrlrl : goLeft jZ224 6 3700 = pieceB063 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ71 : goRight jZ224 6 3700 = pieceB064 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlrrlrl : NoBox jZ224 := by
  apply glue _ 6 3700
  · rw [edgeArrlrrlrlrllrrlrrrrlrrlrl]; exact pieceQ063
  · rw [jZ71]; exact pieceQ064
def jZ226 : Box := packedBox #[1300,1600,2500,3000,3000,3200,3700,4100] #[1600,1900,2800,3300,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrrlrrlrrr : goLeft jZ226 4 3150 = pieceB066 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ73 : goRight jZ226 4 3150 = pieceB067 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlrrlrrr : NoBox jZ226 := by
  apply glue _ 4 3150
  · rw [edgeArrlrrlrlrllrrlrrrrlrrlrrr]; exact pieceQ066
  · rw [jZ73]; exact pieceQ067
def jZ225 : Box := packedBox #[1300,1600,2500,3000,3000,3200,3600,4100] #[1600,1900,2800,3300,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrrlrrlrr : goLeft jZ225 6 3700 = pieceB065 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ72 : goRight jZ225 6 3700 = jZ226 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlrrlrr : NoBox jZ225 := by
  apply glue _ 6 3700
  · rw [edgeArrlrrlrlrllrrlrrrrlrrlrr]; exact pieceQ065
  · rw [jZ72]; exact topQrrlrrlrlrllrrlrrrrlrrlrrr
def jZ223 : Box := packedBox #[1000,1600,2500,3000,3000,3200,3600,4100] #[1600,1900,2800,3300,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrrlrrlr : goLeft jZ223 0 1300 = jZ224 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ70 : goRight jZ223 0 1300 = jZ225 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlrrlr : NoBox jZ223 := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrllrrlrrrrlrrlr]; exact topQrrlrrlrlrllrrlrrrrlrrlrl
  · rw [jZ70]; exact topQrrlrrlrlrllrrlrrrrlrrlrr
def jZ222 : Box := packedBox #[1000,1600,2500,3000,3000,3200,3600,4000] #[1600,1900,2800,3300,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrrlrrl : goLeft jZ222 7 4100 = pieceB062 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ69 : goRight jZ222 7 4100 = jZ223 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlrrl : NoBox jZ222 := by
  apply glue _ 7 4100
  · rw [edgeArrlrrlrlrllrrlrrrrlrrl]; exact pieceQ062
  · rw [jZ69]; exact topQrrlrrlrlrllrrlrrrrlrrlr
def jZ221 : Box := packedBox #[1000,1600,2500,3000,3000,3200,3600,4000] #[1600,2200,2800,3300,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrrlrr : goLeft jZ221 1 1900 = jZ222 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ68 : goRight jZ221 1 1900 = pieceB068 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlrr : NoBox jZ221 := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrllrrlrrrrlrr]; exact topQrrlrrlrlrllrrlrrrrlrrl
  · rw [jZ68]; exact pieceQ068
def jZ220 : Box := packedBox #[1000,1600,2500,3000,3000,3200,3600,3800] #[1600,2200,2800,3300,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrrlr : goLeft jZ220 7 4000 = pieceB061 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ67 : goRight jZ220 7 4000 = jZ221 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrlr : NoBox jZ220 := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrllrrlrrrrlr]; exact pieceQ061
  · rw [jZ67]; exact topQrrlrrlrlrllrrlrrrrlrr
def jZ217 : Box := packedBox #[1000,1600,2200,3000,3000,3200,3600,3800] #[1600,2200,2800,3300,3300,3300,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrrl : goLeft jZ217 2 2500 = jZ218 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ64 : goRight jZ217 2 2500 = jZ220 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrrl : NoBox jZ217 := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrllrrlrrrrl]; exact topQrrlrrlrlrllrrlrrrrll
  · rw [jZ64]; exact topQrrlrrlrlrllrrlrrrrlr
def jZ216 : Box := packedBox #[1000,1600,2200,3000,3000,3200,3600,3800] #[1600,2200,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrllrrlrrrr : goLeft jZ216 5 3300 = jZ217 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ63 : goRight jZ216 5 3300 = pieceB069 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrrr : NoBox jZ216 := by
  apply glue _ 5 3300
  · rw [edgeArrlrrlrlrllrrlrrrr]; exact topQrrlrrlrlrllrrlrrrrl
  · rw [jZ63]; exact pieceQ069
def jZ206 : Box := packedBox #[1000,1600,2200,2600,3000,3200,3600,3800] #[1600,2200,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrllrrlrrr : goLeft jZ206 3 3000 = jZ207 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ53 : goRight jZ206 3 3000 = jZ216 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrrr : NoBox jZ206 := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrllrrlrrr]; exact topQrrlrrlrlrllrrlrrrl
  · rw [jZ53]; exact topQrrlrrlrlrllrrlrrrr
def jZ198 : Box := packedBox #[1000,1600,2200,2600,3000,3200,3400,3800] #[1600,2200,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrllrrlrr : goLeft jZ198 6 3600 = jZ199 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ45 : goRight jZ198 6 3600 = jZ206 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlrr : NoBox jZ198 := by
  apply glue _ 6 3600
  · rw [edgeArrlrrlrlrllrrlrr]; exact topQrrlrrlrlrllrrlrrl
  · rw [jZ45]; exact topQrrlrrlrlrllrrlrrr
def jZ197 : Box := packedBox #[1000,1600,2200,2600,2600,3200,3400,3800] #[1600,2200,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrllrrlr : goLeft jZ197 4 3000 = pieceB039 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ44 : goRight jZ197 4 3000 = jZ198 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrlr : NoBox jZ197 := by
  apply glue _ 4 3000
  · rw [edgeArrlrrlrlrllrrlr]; exact pieceQ039
  · rw [jZ44]; exact topQrrlrrlrlrllrrlrr
def jZ192 : Box := packedBox #[1000,1600,2200,2600,2600,3000,3400,3800] #[1600,2200,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrllrrl : goLeft jZ192 5 3200 = jZ193 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ39 : goRight jZ192 5 3200 = jZ197 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrl : NoBox jZ192 := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrllrrl]; exact topQrrlrrlrlrllrrll
  · rw [jZ39]; exact topQrrlrrlrlrllrrlr
def jZ232 : Box := packedBox #[1600,1600,2200,3000,3200,3200,3400,3800] #[1900,2200,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrllrrrrrrrl : goLeft jZ232 2 2500 = pieceB074 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ79 : goRight jZ232 2 2500 = pieceB075 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrrrrrrl : NoBox jZ232 := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrllrrrrrrrl]; exact pieceQ074
  · rw [jZ79]; exact pieceQ075
def jZ231 : Box := packedBox #[1600,1600,2200,3000,3200,3200,3400,3800] #[2200,2200,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrllrrrrrrr : goLeft jZ231 0 1900 = jZ232 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ78 : goRight jZ231 0 1900 = pieceB076 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrrrrrr : NoBox jZ231 := by
  apply glue _ 0 1900
  · rw [edgeArrlrrlrlrllrrrrrrr]; exact topQrrlrrlrlrllrrrrrrrl
  · rw [jZ78]; exact pieceQ076
def jZ230 : Box := packedBox #[1600,1600,2200,2600,3200,3200,3400,3800] #[2200,2200,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrllrrrrrr : goLeft jZ230 3 3000 = pieceB073 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ77 : goRight jZ230 3 3000 = jZ231 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrrrrr : NoBox jZ230 := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrllrrrrrr]; exact pieceQ073
  · rw [jZ77]; exact topQrrlrrlrlrllrrrrrrr
def jZ229 : Box := packedBox #[1600,1600,2200,2600,3000,3200,3400,3800] #[2200,2200,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrllrrrrr : goLeft jZ229 4 3200 = pieceB072 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ76 : goRight jZ229 4 3200 = jZ230 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrrrr : NoBox jZ229 := by
  apply glue _ 4 3200
  · rw [edgeArrlrrlrlrllrrrrr]; exact pieceQ072
  · rw [jZ76]; exact topQrrlrrlrlrllrrrrrr
def jZ228 : Box := packedBox #[1600,1600,2200,2600,2600,3200,3400,3800] #[2200,2200,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrllrrrr : goLeft jZ228 4 3000 = pieceB071 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ75 : goRight jZ228 4 3000 = jZ229 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrrr : NoBox jZ228 := by
  apply glue _ 4 3000
  · rw [edgeArrlrrlrlrllrrrr]; exact pieceQ071
  · rw [jZ75]; exact topQrrlrrlrlrllrrrrr
def jZ227 : Box := packedBox #[1600,1600,2200,2600,2600,3000,3400,3800] #[2200,2200,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrllrrr : goLeft jZ227 5 3200 = pieceB070 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ74 : goRight jZ227 5 3200 = jZ228 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrrr : NoBox jZ227 := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrllrrr]; exact pieceQ070
  · rw [jZ74]; exact topQrrlrrlrlrllrrrr
def jZ191 : Box := packedBox #[1000,1600,2200,2600,2600,3000,3400,3800] #[2200,2200,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrllrr : goLeft jZ191 0 1600 = jZ192 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ38 : goRight jZ191 0 1600 = jZ227 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllrr : NoBox jZ191 := by
  apply glue _ 0 1600
  · rw [edgeArrlrrlrlrllrr]; exact topQrrlrrlrlrllrrl
  · rw [jZ38]; exact topQrrlrrlrlrllrrr
def jZ190 : Box := packedBox #[1000,1600,2200,2600,2600,2600,3400,3800] #[2200,2200,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrllr : goLeft jZ190 5 3000 = pieceB033 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ37 : goRight jZ190 5 3000 = jZ191 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrllr : NoBox jZ190 := by
  apply glue _ 5 3000
  · rw [edgeArrlrrlrlrllr]; exact pieceQ033
  · rw [jZ37]; exact topQrrlrrlrlrllrr
def jZ172 : Box := packedBox #[1000,1000,2200,2600,2600,2600,3400,3800] #[2200,2200,2800,3400,3400,3400,3800,4216]
theorem edgeArrlrrlrlrll : goLeft jZ172 1 1600 = jZ173 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ19 : goRight jZ172 1 1600 = jZ190 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrll : NoBox jZ172 := by
  apply glue _ 1 1600
  · rw [edgeArrlrrlrlrll]; exact topQrrlrrlrlrlll
  · rw [jZ19]; exact topQrrlrrlrlrllr
def jZ250 : Box := packedBox #[1150,1450,2650,2650,3000,3100,3800,4000] #[1300,1600,2800,2800,3200,3200,3900,4216]
theorem edgeArrlrrlrlrlrlrrlrrlllrrllrlrr : goLeft jZ250 7 4100 = pieceB086 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ97 : goRight jZ250 7 4100 = pieceB087 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllrrllrlrr : NoBox jZ250 := by
  apply glue _ 7 4100
  · rw [edgeArrlrrlrlrlrlrrlrrlllrrllrlrr]; exact pieceQ086
  · rw [jZ97]; exact pieceQ087
def jZ249 : Box := packedBox #[1150,1450,2500,2600,3000,3100,3800,4000] #[1300,1600,2800,2800,3200,3200,3900,4216]
theorem edgeArrlrrlrlrlrlrrlrrlllrrllrlr : goLeft jZ249 2 2650 = pieceB085 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ96 : goRight jZ249 2 2650 = jZ250 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllrrllrlr : NoBox jZ249 := by
  apply glue _ 2 2650
  · rw [edgeArrlrrlrlrlrlrrlrrlllrrllrlr]; exact pieceQ085
  · rw [jZ96]; exact topQrrlrrlrlrlrlrrlrrlllrrllrlrr
def jZ248 : Box := packedBox #[1150,1450,2500,2600,3000,3000,3800,4000] #[1300,1600,2800,2800,3200,3200,3900,4216]
theorem edgeArrlrrlrlrlrlrrlrrlllrrllrl : goLeft jZ248 5 3100 = pieceB084 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ95 : goRight jZ248 5 3100 = jZ249 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllrrllrl : NoBox jZ248 := by
  apply glue _ 5 3100
  · rw [edgeArrlrrlrlrlrlrrlrrlllrrllrl]; exact pieceQ084
  · rw [jZ95]; exact topQrrlrrlrlrlrlrrlrrlllrrllrlr
def jZ247 : Box := packedBox #[1150,1450,2500,2600,3000,3000,3800,4000] #[1300,1600,2800,3000,3200,3200,3900,4216]
theorem edgeArrlrrlrlrlrlrrlrrlllrrllr : goLeft jZ247 3 2800 = jZ248 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ94 : goRight jZ247 3 2800 = pieceB088 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllrrllr : NoBox jZ247 := by
  apply glue _ 3 2800
  · rw [edgeArrlrrlrlrlrlrrlrrlllrrllr]; exact topQrrlrrlrlrlrlrrlrrlllrrllrl
  · rw [jZ94]; exact pieceQ088
def jZ246 : Box := packedBox #[1150,1300,2500,2600,3000,3000,3800,4000] #[1300,1600,2800,3000,3200,3200,3900,4216]
theorem edgeArrlrrlrlrlrlrrlrrlllrrll : goLeft jZ246 1 1450 = pieceB083 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ93 : goRight jZ246 1 1450 = jZ247 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllrrll : NoBox jZ246 := by
  apply glue _ 1 1450
  · rw [edgeArrlrrlrlrlrlrrlrrlllrrll]; exact pieceQ083
  · rw [jZ93]; exact topQrrlrrlrlrlrlrrlrrlllrrllr
def jZ245 : Box := packedBox #[1150,1300,2500,2600,3000,3000,3800,4000] #[1300,1600,2800,3000,3200,3400,3900,4216]
theorem edgeArrlrrlrlrlrlrrlrrlllrrl : goLeft jZ245 5 3200 = jZ246 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ92 : goRight jZ245 5 3200 = pieceB089 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllrrl : NoBox jZ245 := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrlrlrrlrrlllrrl]; exact topQrrlrrlrlrlrlrrlrrlllrrll
  · rw [jZ92]; exact pieceQ089
def jZ244 : Box := packedBox #[1150,1300,2500,2600,3000,3000,3800,4000] #[1300,1600,2800,3000,3400,3400,3900,4216]
theorem edgeArrlrrlrlrlrlrrlrrlllrr : goLeft jZ244 4 3200 = jZ245 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ91 : goRight jZ244 4 3200 = pieceB090 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllrr : NoBox jZ244 := by
  apply glue _ 4 3200
  · rw [edgeArrlrrlrlrlrlrrlrrlllrr]; exact topQrrlrrlrlrlrlrrlrrlllrrl
  · rw [jZ91]; exact pieceQ090
def jZ243 : Box := packedBox #[1150,1300,2500,2600,3000,3000,3800,3800] #[1300,1600,2800,3000,3400,3400,3900,4216]
theorem edgeArrlrrlrlrlrlrrlrrlllr : goLeft jZ243 7 4000 = pieceB082 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ90 : goRight jZ243 7 4000 = jZ244 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlllr : NoBox jZ243 := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrlrlrrlrrlllr]; exact pieceQ082
  · rw [jZ90]; exact topQrrlrrlrlrlrlrrlrrlllrr
def jZ242 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3800,3800] #[1300,1600,2800,3000,3400,3400,3900,4216]
theorem edgeArrlrrlrlrlrlrrlrrlll : goLeft jZ242 0 1150 = pieceB081 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ89 : goRight jZ242 0 1150 = jZ243 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlll : NoBox jZ242 := by
  apply glue _ 0 1150
  · rw [edgeArrlrrlrlrlrlrrlrrlll]; exact pieceQ081
  · rw [jZ89]; exact topQrrlrrlrlrlrlrrlrrlllr
def jZ251 : Box := packedBox #[1300,1300,2500,2600,3000,3000,3800,3800] #[1600,1600,2800,3000,3400,3400,3900,4216]
theorem edgeArrlrrlrlrlrlrrlrrllr : goLeft jZ251 7 4000 = pieceB091 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ98 : goRight jZ251 7 4000 = pieceB092 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrllr : NoBox jZ251 := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrlrlrrlrrllr]; exact pieceQ091
  · rw [jZ98]; exact pieceQ092
def jZ241 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3800,3800] #[1600,1600,2800,3000,3400,3400,3900,4216]
theorem edgeArrlrrlrlrlrlrrlrrll : goLeft jZ241 0 1300 = jZ242 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ88 : goRight jZ241 0 1300 = jZ251 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrll : NoBox jZ241 := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlrlrrlrrll]; exact topQrrlrrlrlrlrlrrlrrlll
  · rw [jZ88]; exact topQrrlrrlrlrlrlrrlrrllr
def jZ252 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3900,3900] #[1600,1600,2800,3000,3400,3400,4000,4216]
theorem edgeArrlrrlrlrlrlrrlrrlr : goLeft jZ252 0 1300 = pieceB093 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ99 : goRight jZ252 0 1300 = pieceB094 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrlr : NoBox jZ252 := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlrlrrlrrlr]; exact pieceQ093
  · rw [jZ99]; exact pieceQ094
def jZ240 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3800,3800] #[1600,1600,2800,3000,3400,3400,4000,4216]
theorem edgeArrlrrlrlrlrlrrlrrl : goLeft jZ240 6 3900 = jZ241 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ87 : goRight jZ240 6 3900 = jZ252 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrl : NoBox jZ240 := by
  apply glue _ 6 3900
  · rw [edgeArrlrrlrlrlrlrrlrrl]; exact topQrrlrrlrlrlrlrrlrrll
  · rw [jZ87]; exact topQrrlrrlrlrlrlrrlrrlr
def jZ255 : Box := packedBox #[1300,1300,2500,3000,3000,3000,3800,3800] #[1600,1600,2800,3200,3400,3400,4000,4216]
theorem edgeArrlrrlrlrlrlrrlrrrlr : goLeft jZ255 6 3900 = pieceB096 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ102 : goRight jZ255 6 3900 = pieceB097 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrrlr : NoBox jZ255 := by
  apply glue _ 6 3900
  · rw [edgeArrlrrlrlrlrlrrlrrrlr]; exact pieceQ096
  · rw [jZ102]; exact pieceQ097
def jZ254 : Box := packedBox #[1000,1300,2500,3000,3000,3000,3800,3800] #[1600,1600,2800,3200,3400,3400,4000,4216]
theorem edgeArrlrrlrlrlrlrrlrrrl : goLeft jZ254 0 1300 = pieceB095 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ101 : goRight jZ254 0 1300 = jZ255 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrrl : NoBox jZ254 := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlrlrrlrrrl]; exact pieceQ095
  · rw [jZ101]; exact topQrrlrrlrlrlrlrrlrrrlr
def jZ253 : Box := packedBox #[1000,1300,2500,3000,3000,3000,3800,3800] #[1600,1600,2800,3400,3400,3400,4000,4216]
theorem edgeArrlrrlrlrlrlrrlrrr : goLeft jZ253 3 3200 = jZ254 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ100 : goRight jZ253 3 3200 = pieceB098 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrrr : NoBox jZ253 := by
  apply glue _ 3 3200
  · rw [edgeArrlrrlrlrlrlrrlrrr]; exact topQrrlrrlrlrlrlrrlrrrl
  · rw [jZ100]; exact pieceQ098
def jZ239 : Box := packedBox #[1000,1300,2500,2600,3000,3000,3800,3800] #[1600,1600,2800,3400,3400,3400,4000,4216]
theorem edgeArrlrrlrlrlrlrrlrr : goLeft jZ239 3 3000 = jZ240 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ86 : goRight jZ239 3 3000 = jZ253 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlrr : NoBox jZ239 := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrlrlrrlrr]; exact topQrrlrrlrlrlrlrrlrrl
  · rw [jZ86]; exact topQrrlrrlrlrlrlrrlrrr
def jZ238 : Box := packedBox #[1000,1300,2200,2600,3000,3000,3800,3800] #[1600,1600,2800,3400,3400,3400,4000,4216]
theorem edgeArrlrrlrlrlrlrrlr : goLeft jZ238 2 2500 = pieceB080 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ85 : goRight jZ238 2 2500 = jZ239 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrlr : NoBox jZ238 := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrlrlrrlr]; exact pieceQ080
  · rw [jZ85]; exact topQrrlrrlrlrlrlrrlrr
def jZ237 : Box := packedBox #[1000,1300,2200,2600,2600,3000,3800,3800] #[1600,1600,2800,3400,3400,3400,4000,4216]
theorem edgeArrlrrlrlrlrlrrl : goLeft jZ237 4 3000 = pieceB079 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ84 : goRight jZ237 4 3000 = jZ238 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrrl : NoBox jZ237 := by
  apply glue _ 4 3000
  · rw [edgeArrlrrlrlrlrlrrl]; exact pieceQ079
  · rw [jZ84]; exact topQrrlrrlrlrlrlrrlr
def jZ236 : Box := packedBox #[1000,1300,2200,2600,2600,3000,3800,3800] #[1600,1600,2800,3400,3400,3400,4216,4216]
theorem edgeArrlrrlrlrlrlrr : goLeft jZ236 6 4000 = jZ237 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ83 : goRight jZ236 6 4000 = pieceB099 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlrr : NoBox jZ236 := by
  apply glue _ 6 4000
  · rw [edgeArrlrrlrlrlrlrr]; exact topQrrlrrlrlrlrlrrl
  · rw [jZ83]; exact pieceQ099
def jZ235 : Box := packedBox #[1000,1300,2200,2600,2600,2600,3800,3800] #[1600,1600,2800,3400,3400,3400,4216,4216]
theorem edgeArrlrrlrlrlrlr : goLeft jZ235 5 3000 = pieceB078 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ82 : goRight jZ235 5 3000 = jZ236 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrlr : NoBox jZ235 := by
  apply glue _ 5 3000
  · rw [edgeArrlrrlrlrlrlr]; exact pieceQ078
  · rw [jZ82]; exact topQrrlrrlrlrlrlrr
def jZ234 : Box := packedBox #[1000,1000,2200,2600,2600,2600,3800,3800] #[1600,1600,2800,3400,3400,3400,4216,4216]
theorem edgeArrlrrlrlrlrl : goLeft jZ234 1 1300 = pieceB077 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ81 : goRight jZ234 1 1300 = jZ235 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrl : NoBox jZ234 := by
  apply glue _ 1 1300
  · rw [edgeArrlrrlrlrlrl]; exact pieceQ077
  · rw [jZ81]; exact topQrrlrrlrlrlrlr
def jZ262 : Box := packedBox #[1000,1600,2200,2600,3000,3000,3800,3800] #[1600,2200,2800,3000,3400,3400,4000,4000]
theorem edgeArrlrrlrlrlrrrllrll : goLeft jZ262 5 3200 = pieceB102 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ109 : goRight jZ262 5 3200 = pieceB103 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrll : NoBox jZ262 := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrlrrrllrll]; exact pieceQ102
  · rw [jZ109]; exact pieceQ103
def jZ266 : Box := packedBox #[1000,1600,2200,3000,3000,3000,3800,3800] #[1600,2200,2500,3200,3400,3400,3900,4000]
theorem edgeArrlrrlrlrlrrrllrlrlll : goLeft jZ266 1 1900 = pieceB104 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ113 : goRight jZ266 1 1900 = pieceB105 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrlrlll : NoBox jZ266 := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrlrrrllrlrlll]; exact pieceQ104
  · rw [jZ113]; exact pieceQ105
def jZ265 : Box := packedBox #[1000,1600,2200,3000,3000,3000,3800,3800] #[1600,2200,2500,3200,3400,3400,4000,4000]
theorem edgeArrlrrlrlrlrrrllrlrll : goLeft jZ265 6 3900 = jZ266 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ112 : goRight jZ265 6 3900 = pieceB106 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrlrll : NoBox jZ265 := by
  apply glue _ 6 3900
  · rw [edgeArrlrrlrlrlrrrllrlrll]; exact topQrrlrrlrlrlrrrllrlrlll
  · rw [jZ112]; exact pieceQ106
def jZ264 : Box := packedBox #[1000,1600,2200,3000,3000,3000,3800,3800] #[1600,2200,2800,3200,3400,3400,4000,4000]
theorem edgeArrlrrlrlrlrrrllrlrl : goLeft jZ264 2 2500 = jZ265 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ111 : goRight jZ264 2 2500 = pieceB107 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrlrl : NoBox jZ264 := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrlrrrllrlrl]; exact topQrrlrrlrlrlrrrllrlrll
  · rw [jZ111]; exact pieceQ107
def jZ263 : Box := packedBox #[1000,1600,2200,3000,3000,3000,3800,3800] #[1600,2200,2800,3400,3400,3400,4000,4000]
theorem edgeArrlrrlrlrlrrrllrlr : goLeft jZ263 3 3200 = jZ264 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ110 : goRight jZ263 3 3200 = pieceB108 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrlr : NoBox jZ263 := by
  apply glue _ 3 3200
  · rw [edgeArrlrrlrlrlrrrllrlr]; exact topQrrlrrlrlrlrrrllrlrl
  · rw [jZ110]; exact pieceQ108
def jZ261 : Box := packedBox #[1000,1600,2200,2600,3000,3000,3800,3800] #[1600,2200,2800,3400,3400,3400,4000,4000]
theorem edgeArrlrrlrlrlrrrllrl : goLeft jZ261 3 3000 = jZ262 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ108 : goRight jZ261 3 3000 = jZ263 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrl : NoBox jZ261 := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrlrrrllrl]; exact topQrrlrrlrlrlrrrllrll
  · rw [jZ108]; exact topQrrlrrlrlrlrrrllrlr
def jZ275 : Box := packedBox #[1000,1600,2500,2600,3000,3000,3800,4000] #[1300,1750,2800,3000,3200,3200,3900,4216]
theorem edgeArrlrrlrlrlrrrllrrllrlllll : goLeft jZ275 3 2800 = pieceB110 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ122 : goRight jZ275 3 2800 = pieceB111 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrllrlllll : NoBox jZ275 := by
  apply glue _ 3 2800
  · rw [edgeArrlrrlrlrlrrrllrrllrlllll]; exact pieceQ110
  · rw [jZ122]; exact pieceQ111
def jZ274 : Box := packedBox #[1000,1600,2500,2600,3000,3000,3800,4000] #[1300,1900,2800,3000,3200,3200,3900,4216]
theorem edgeArrlrrlrlrlrrrllrrllrllll : goLeft jZ274 1 1750 = jZ275 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ121 : goRight jZ274 1 1750 = pieceB112 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrllrllll : NoBox jZ274 := by
  apply glue _ 1 1750
  · rw [edgeArrlrrlrlrlrrrllrrllrllll]; exact topQrrlrrlrlrlrrrllrrllrlllll
  · rw [jZ121]; exact pieceQ112
def jZ273 : Box := packedBox #[1000,1600,2500,2600,3000,3000,3800,4000] #[1600,1900,2800,3000,3200,3200,3900,4216]
theorem edgeArrlrrlrlrlrrrllrrllrlll : goLeft jZ273 0 1300 = jZ274 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ120 : goRight jZ273 0 1300 = pieceB113 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrllrlll : NoBox jZ273 := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlrrrllrrllrlll]; exact topQrrlrrlrlrlrrrllrrllrllll
  · rw [jZ120]; exact pieceQ113
def jZ272 : Box := packedBox #[1000,1600,2500,2600,3000,3000,3800,4000] #[1600,1900,2800,3000,3200,3400,3900,4216]
theorem edgeArrlrrlrlrlrrrllrrllrll : goLeft jZ272 5 3200 = jZ273 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ119 : goRight jZ272 5 3200 = pieceB114 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrllrll : NoBox jZ272 := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrlrrrllrrllrll]; exact topQrrlrrlrlrlrrrllrrllrlll
  · rw [jZ119]; exact pieceQ114
def jZ271 : Box := packedBox #[1000,1600,2500,2600,3000,3000,3800,4000] #[1600,2200,2800,3000,3200,3400,3900,4216]
theorem edgeArrlrrlrlrlrrrllrrllrl : goLeft jZ271 1 1900 = jZ272 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ118 : goRight jZ271 1 1900 = pieceB115 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrllrl : NoBox jZ271 := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrlrrrllrrllrl]; exact topQrrlrrlrlrlrrrllrrllrll
  · rw [jZ118]; exact pieceQ115
def jZ270 : Box := packedBox #[1000,1600,2500,2600,3000,3000,3800,4000] #[1600,2200,2800,3000,3200,3400,4000,4216]
theorem edgeArrlrrlrlrlrrrllrrllr : goLeft jZ270 6 3900 = jZ271 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ117 : goRight jZ270 6 3900 = pieceB116 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrllr : NoBox jZ270 := by
  apply glue _ 6 3900
  · rw [edgeArrlrrlrlrlrrrllrrllr]; exact topQrrlrrlrlrlrrrllrrllrl
  · rw [jZ117]; exact pieceQ116
def jZ269 : Box := packedBox #[1000,1600,2200,2600,3000,3000,3800,4000] #[1600,2200,2800,3000,3200,3400,4000,4216]
theorem edgeArrlrrlrlrlrrrllrrll : goLeft jZ269 2 2500 = pieceB109 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ116 : goRight jZ269 2 2500 = jZ270 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrll : NoBox jZ269 := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrlrrrllrrll]; exact pieceQ109
  · rw [jZ116]; exact topQrrlrrlrlrlrrrllrrllr
def jZ268 : Box := packedBox #[1000,1600,2200,2600,3000,3000,3800,4000] #[1600,2200,2800,3000,3400,3400,4000,4216]
theorem edgeArrlrrlrlrlrrrllrrl : goLeft jZ268 4 3200 = jZ269 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ115 : goRight jZ268 4 3200 = pieceB117 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrl : NoBox jZ268 := by
  apply glue _ 4 3200
  · rw [edgeArrlrrlrlrlrrrllrrl]; exact topQrrlrrlrlrlrrrllrrll
  · rw [jZ115]; exact pieceQ117
def jZ289 : Box := packedBox #[1150,1600,2500,3000,3100,3150,3800,4100] #[1300,1750,2650,3200,3200,3200,3900,4216]
theorem edgeArrlrrlrlrlrrrllrrrlrlllllllrrrr : goLeft jZ289 3 3100 = pieceB123 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ136 : goRight jZ289 3 3100 = pieceB124 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlllllllrrrr : NoBox jZ289 := by
  apply glue _ 3 3100
  · rw [edgeArrlrrlrlrlrrrllrrrlrlllllllrrrr]; exact pieceQ123
  · rw [jZ136]; exact pieceQ124
def jZ288 : Box := packedBox #[1150,1600,2500,3000,3100,3100,3800,4100] #[1300,1750,2650,3200,3200,3200,3900,4216]
theorem edgeArrlrrlrlrlrrrllrrrlrlllllllrrr : goLeft jZ288 5 3150 = pieceB122 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ135 : goRight jZ288 5 3150 = jZ289 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlllllllrrr : NoBox jZ288 := by
  apply glue _ 5 3150
  · rw [edgeArrlrrlrlrlrrrllrrrlrlllllllrrr]; exact pieceQ122
  · rw [jZ135]; exact topQrrlrrlrlrlrrrllrrrlrlllllllrrrr
def jZ287 : Box := packedBox #[1150,1600,2500,3000,3100,3100,3800,4000] #[1300,1750,2650,3200,3200,3200,3900,4216]
theorem edgeArrlrrlrlrlrrrllrrrlrlllllllrr : goLeft jZ287 7 4100 = pieceB121 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ134 : goRight jZ287 7 4100 = jZ288 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlllllllrr : NoBox jZ287 := by
  apply glue _ 7 4100
  · rw [edgeArrlrrlrlrlrrrllrrrlrlllllllrr]; exact pieceQ121
  · rw [jZ134]; exact topQrrlrrlrlrlrrrllrrrlrlllllllrrr
def jZ286 : Box := packedBox #[1150,1600,2500,3000,3000,3000,3800,4000] #[1300,1750,2650,3200,3200,3200,3900,4216]
theorem edgeArrlrrlrlrlrrrllrrrlrlllllllr : goLeft jZ286 4 3100 = pieceB120 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ133 : goRight jZ286 4 3100 = jZ287 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlllllllr : NoBox jZ286 := by
  apply glue _ 4 3100
  · rw [edgeArrlrrlrlrlrrrllrrrlrlllllllr]; exact pieceQ120
  · rw [jZ133]; exact topQrrlrrlrlrlrrrllrrrlrlllllllrr
def jZ285 : Box := packedBox #[1000,1600,2500,3000,3000,3000,3800,4000] #[1300,1750,2650,3200,3200,3200,3900,4216]
theorem edgeArrlrrlrlrlrrrllrrrlrlllllll : goLeft jZ285 0 1150 = pieceB119 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ132 : goRight jZ285 0 1150 = jZ286 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlllllll : NoBox jZ285 := by
  apply glue _ 0 1150
  · rw [edgeArrlrrlrlrlrrrllrrrlrlllllll]; exact pieceQ119
  · rw [jZ132]; exact topQrrlrrlrlrlrrrllrrrlrlllllllr
def jZ284 : Box := packedBox #[1000,1600,2500,3000,3000,3000,3800,4000] #[1300,1900,2650,3200,3200,3200,3900,4216]
theorem edgeArrlrrlrlrlrrrllrrrlrllllll : goLeft jZ284 1 1750 = jZ285 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ131 : goRight jZ284 1 1750 = pieceB125 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrllllll : NoBox jZ284 := by
  apply glue _ 1 1750
  · rw [edgeArrlrrlrlrlrrrllrrrlrllllll]; exact topQrrlrrlrlrlrrrllrrrlrlllllll
  · rw [jZ131]; exact pieceQ125
def jZ283 : Box := packedBox #[1000,1600,2500,3000,3000,3000,3800,4000] #[1300,1900,2800,3200,3200,3200,3900,4216]
theorem edgeArrlrrlrlrlrrrllrrrlrlllll : goLeft jZ283 2 2650 = jZ284 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ130 : goRight jZ283 2 2650 = pieceB126 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlllll : NoBox jZ283 := by
  apply glue _ 2 2650
  · rw [edgeArrlrrlrlrlrrrllrrrlrlllll]; exact topQrrlrrlrlrlrrrllrrrlrllllll
  · rw [jZ130]; exact pieceQ126
def jZ282 : Box := packedBox #[1000,1600,2500,3000,3000,3000,3800,4000] #[1300,1900,2800,3200,3200,3400,3900,4216]
theorem edgeArrlrrlrlrlrrrllrrrlrllll : goLeft jZ282 5 3200 = jZ283 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ129 : goRight jZ282 5 3200 = pieceB127 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrllll : NoBox jZ282 := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrlrrrllrrrlrllll]; exact topQrrlrrlrlrlrrrllrrrlrlllll
  · rw [jZ129]; exact pieceQ127
def jZ290 : Box := packedBox #[1300,1600,2500,3000,3000,3000,3800,4000] #[1600,1900,2800,3200,3200,3400,3900,4216]
theorem edgeArrlrrlrlrlrrrllrrrlrlllr : goLeft jZ290 5 3200 = pieceB128 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ137 : goRight jZ290 5 3200 = pieceB129 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlllr : NoBox jZ290 := by
  apply glue _ 5 3200
  · rw [edgeArrlrrlrlrlrrrllrrrlrlllr]; exact pieceQ128
  · rw [jZ137]; exact pieceQ129
def jZ281 : Box := packedBox #[1000,1600,2500,3000,3000,3000,3800,4000] #[1600,1900,2800,3200,3200,3400,3900,4216]
theorem edgeArrlrrlrlrlrrrllrrrlrlll : goLeft jZ281 0 1300 = jZ282 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ128 : goRight jZ281 0 1300 = jZ290 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrlll : NoBox jZ281 := by
  apply glue _ 0 1300
  · rw [edgeArrlrrlrlrlrrrllrrrlrlll]; exact topQrrlrrlrlrlrrrllrrrlrllll
  · rw [jZ128]; exact topQrrlrrlrlrlrrrllrrrlrlllr
def jZ280 : Box := packedBox #[1000,1600,2500,3000,3000,3000,3800,4000] #[1600,1900,2800,3200,3200,3400,4000,4216]
theorem edgeArrlrrlrlrlrrrllrrrlrll : goLeft jZ280 6 3900 = jZ281 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ127 : goRight jZ280 6 3900 = pieceB130 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrll : NoBox jZ280 := by
  apply glue _ 6 3900
  · rw [edgeArrlrrlrlrlrrrllrrrlrll]; exact topQrrlrrlrlrlrrrllrrrlrlll
  · rw [jZ127]; exact pieceQ130
def jZ279 : Box := packedBox #[1000,1600,2500,3000,3000,3000,3800,4000] #[1600,2200,2800,3200,3200,3400,4000,4216]
theorem edgeArrlrrlrlrlrrrllrrrlrl : goLeft jZ279 1 1900 = jZ280 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ126 : goRight jZ279 1 1900 = pieceB131 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlrl : NoBox jZ279 := by
  apply glue _ 1 1900
  · rw [edgeArrlrrlrlrlrrrllrrrlrl]; exact topQrrlrrlrlrlrrrllrrrlrll
  · rw [jZ126]; exact pieceQ131
def jZ278 : Box := packedBox #[1000,1600,2500,3000,3000,3000,3800,4000] #[1600,2200,2800,3200,3400,3400,4000,4216]
theorem edgeArrlrrlrlrlrrrllrrrlr : goLeft jZ278 4 3200 = jZ279 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ125 : goRight jZ278 4 3200 = pieceB132 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrlr : NoBox jZ278 := by
  apply glue _ 4 3200
  · rw [edgeArrlrrlrlrlrrrllrrrlr]; exact topQrrlrrlrlrlrrrllrrrlrl
  · rw [jZ125]; exact pieceQ132
def jZ277 : Box := packedBox #[1000,1600,2200,3000,3000,3000,3800,4000] #[1600,2200,2800,3200,3400,3400,4000,4216]
theorem edgeArrlrrlrlrlrrrllrrrl : goLeft jZ277 2 2500 = pieceB118 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ124 : goRight jZ277 2 2500 = jZ278 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrrl : NoBox jZ277 := by
  apply glue _ 2 2500
  · rw [edgeArrlrrlrlrlrrrllrrrl]; exact pieceQ118
  · rw [jZ124]; exact topQrrlrrlrlrlrrrllrrrlr
def jZ276 : Box := packedBox #[1000,1600,2200,3000,3000,3000,3800,4000] #[1600,2200,2800,3400,3400,3400,4000,4216]
theorem edgeArrlrrlrlrlrrrllrrr : goLeft jZ276 3 3200 = jZ277 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ123 : goRight jZ276 3 3200 = pieceB133 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrrr : NoBox jZ276 := by
  apply glue _ 3 3200
  · rw [edgeArrlrrlrlrlrrrllrrr]; exact topQrrlrrlrlrlrrrllrrrl
  · rw [jZ123]; exact pieceQ133
def jZ267 : Box := packedBox #[1000,1600,2200,2600,3000,3000,3800,4000] #[1600,2200,2800,3400,3400,3400,4000,4216]
theorem edgeArrlrrlrlrlrrrllrr : goLeft jZ267 3 3000 = jZ268 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ114 : goRight jZ267 3 3000 = jZ276 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllrr : NoBox jZ267 := by
  apply glue _ 3 3000
  · rw [edgeArrlrrlrlrlrrrllrr]; exact topQrrlrrlrlrlrrrllrrl
  · rw [jZ114]; exact topQrrlrrlrlrlrrrllrrr
def jZ260 : Box := packedBox #[1000,1600,2200,2600,3000,3000,3800,3800] #[1600,2200,2800,3400,3400,3400,4000,4216]
theorem edgeArrlrrlrlrlrrrllr : goLeft jZ260 7 4000 = jZ261 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ107 : goRight jZ260 7 4000 = jZ267 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrllr : NoBox jZ260 := by
  apply glue _ 7 4000
  · rw [edgeArrlrrlrlrlrrrllr]; exact topQrrlrrlrlrlrrrllrl
  · rw [jZ107]; exact topQrrlrrlrlrlrrrllrr
def jZ259 : Box := packedBox #[1000,1600,2200,2600,2600,3000,3800,3800] #[1600,2200,2800,3400,3400,3400,4000,4216]
theorem edgeArrlrrlrlrlrrrll : goLeft jZ259 4 3000 = pieceB101 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ106 : goRight jZ259 4 3000 = jZ260 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrll : NoBox jZ259 := by
  apply glue _ 4 3000
  · rw [edgeArrlrrlrlrlrrrll]; exact pieceQ101
  · rw [jZ106]; exact topQrrlrrlrlrlrrrllr
def jZ258 : Box := packedBox #[1000,1600,2200,2600,2600,3000,3800,3800] #[1600,2200,2800,3400,3400,3400,4216,4216]
theorem edgeArrlrrlrlrlrrrl : goLeft jZ258 6 4000 = jZ259 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ105 : goRight jZ258 6 4000 = pieceB134 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrrl : NoBox jZ258 := by
  apply glue _ 6 4000
  · rw [edgeArrlrrlrlrlrrrl]; exact topQrrlrrlrlrlrrrll
  · rw [jZ105]; exact pieceQ134
def jZ257 : Box := packedBox #[1000,1600,2200,2600,2600,3000,3800,3800] #[2200,2200,2800,3400,3400,3400,4216,4216]
theorem edgeArrlrrlrlrlrrr : goLeft jZ257 0 1600 = jZ258 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ104 : goRight jZ257 0 1600 = pieceB135 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrrr : NoBox jZ257 := by
  apply glue _ 0 1600
  · rw [edgeArrlrrlrlrlrrr]; exact topQrrlrrlrlrlrrrl
  · rw [jZ104]; exact pieceQ135
def jZ256 : Box := packedBox #[1000,1600,2200,2600,2600,2600,3800,3800] #[2200,2200,2800,3400,3400,3400,4216,4216]
theorem edgeArrlrrlrlrlrr : goLeft jZ256 5 3000 = pieceB100 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ103 : goRight jZ256 5 3000 = jZ257 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlrr : NoBox jZ256 := by
  apply glue _ 5 3000
  · rw [edgeArrlrrlrlrlrr]; exact pieceQ100
  · rw [jZ103]; exact topQrrlrrlrlrlrrr
def jZ233 : Box := packedBox #[1000,1000,2200,2600,2600,2600,3800,3800] #[2200,2200,2800,3400,3400,3400,4216,4216]
theorem edgeArrlrrlrlrlr : goLeft jZ233 1 1600 = jZ234 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ80 : goRight jZ233 1 1600 = jZ256 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrlr : NoBox jZ233 := by
  apply glue _ 1 1600
  · rw [edgeArrlrrlrlrlr]; exact topQrrlrrlrlrlrl
  · rw [jZ80]; exact topQrrlrrlrlrlrr
def jZ171 : Box := packedBox #[1000,1000,2200,2600,2600,2600,3400,3800] #[2200,2200,2800,3400,3400,3400,4216,4216]
theorem edgeArrlrrlrlrl : goLeft jZ171 6 3800 = jZ172 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ18 : goRight jZ171 6 3800 = jZ233 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrl : NoBox jZ171 := by
  apply glue _ 6 3800
  · rw [edgeArrlrrlrlrl]; exact topQrrlrrlrlrll
  · rw [jZ18]; exact topQrrlrrlrlrlr
def jZ292 : Box := packedBox #[1000,1000,2800,2800,2800,2800,3800,3800] #[2200,2200,3400,3400,3400,3400,4216,4216]
theorem edgeArrlrrlrlrrr : goLeft jZ292 1 1600 = pieceB137 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ139 : goRight jZ292 1 1600 = pieceB138 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrrr : NoBox jZ292 := by
  apply glue _ 1 1600
  · rw [edgeArrlrrlrlrrr]; exact pieceQ137
  · rw [jZ139]; exact pieceQ138
def jZ291 : Box := packedBox #[1000,1000,2800,2800,2800,2800,3400,3800] #[2200,2200,3400,3400,3400,3400,4216,4216]
theorem edgeArrlrrlrlrr : goLeft jZ291 6 3800 = pieceB136 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ138 : goRight jZ291 6 3800 = jZ292 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlrr : NoBox jZ291 := by
  apply glue _ 6 3800
  · rw [edgeArrlrrlrlrr]; exact pieceQ136
  · rw [jZ138]; exact topQrrlrrlrlrrr
def jZ170 : Box := packedBox #[1000,1000,2200,2600,2600,2600,3400,3800] #[2200,2200,3400,3400,3400,3400,4216,4216]
theorem edgeArrlrrlrlr : goLeft jZ170 2 2800 = jZ171 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ17 : goRight jZ170 2 2800 = jZ291 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrlr : NoBox jZ170 := by
  apply glue _ 2 2800
  · rw [edgeArrlrrlrlr]; exact topQrrlrrlrlrl
  · rw [jZ17]; exact topQrrlrrlrlrr
def jZ169 : Box := packedBox #[1000,1000,2200,2600,2600,2600,3400,3400] #[2200,2200,3400,3400,3400,3400,4216,4216]
theorem edgeArrlrrlrl : goLeft jZ169 7 3800 = pieceB014 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ16 : goRight jZ169 7 3800 = jZ170 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrl : NoBox jZ169 := by
  apply glue _ 7 3800
  · rw [edgeArrlrrlrl]; exact pieceQ014
  · rw [jZ16]; exact topQrrlrrlrlr
def jZ300 : Box := packedBox #[1000,1600,2200,2600,2600,3400,3400,3800] #[1600,2200,3200,3200,3200,3600,3800,4216]
theorem edgeArrlrrlrrlllrllr : goLeft jZ300 2 2700 = pieceB141 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ147 : goRight jZ300 2 2700 = pieceB142 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlllrllr : NoBox jZ300 := by
  apply glue _ 2 2700
  · rw [edgeArrlrrlrrlllrllr]; exact pieceQ141
  · rw [jZ147]; exact pieceQ142
def jZ299 : Box := packedBox #[1000,1600,2200,2600,2600,3400,3400,3400] #[1600,2200,3200,3200,3200,3600,3800,4216]
theorem edgeArrlrrlrrlllrll : goLeft jZ299 7 3800 = pieceB140 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ146 : goRight jZ299 7 3800 = jZ300 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlllrll : NoBox jZ299 := by
  apply glue _ 7 3800
  · rw [edgeArrlrrlrrlllrll]; exact pieceQ140
  · rw [jZ146]; exact topQrrlrrlrrlllrllr
def jZ298 : Box := packedBox #[1000,1600,2200,2600,2600,3400,3400,3400] #[2200,2200,3200,3200,3200,3600,3800,4216]
theorem edgeArrlrrlrrlllrl : goLeft jZ298 0 1600 = jZ299 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ145 : goRight jZ298 0 1600 = pieceB143 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlllrl : NoBox jZ298 := by
  apply glue _ 0 1600
  · rw [edgeArrlrrlrrlllrl]; exact topQrrlrrlrrlllrll
  · rw [jZ145]; exact pieceQ143
def jZ297 : Box := packedBox #[1000,1600,2200,2600,2600,3400,3400,3400] #[2200,2200,3200,3200,3200,3800,3800,4216]
theorem edgeArrlrrlrrlllr : goLeft jZ297 5 3600 = jZ298 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ144 : goRight jZ297 5 3600 = pieceB144 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlllr : NoBox jZ297 := by
  apply glue _ 5 3600
  · rw [edgeArrlrrlrrlllr]; exact topQrrlrrlrrlllrl
  · rw [jZ144]; exact pieceQ144
def jZ296 : Box := packedBox #[1000,1000,2200,2600,2600,3400,3400,3400] #[2200,2200,3200,3200,3200,3800,3800,4216]
theorem edgeArrlrrlrrlll : goLeft jZ296 1 1600 = pieceB139 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ143 : goRight jZ296 1 1600 = jZ297 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlll : NoBox jZ296 := by
  apply glue _ 1 1600
  · rw [edgeArrlrrlrrlll]; exact pieceQ139
  · rw [jZ143]; exact topQrrlrrlrrlllr
def jZ295 : Box := packedBox #[1000,1000,2200,2600,2600,3400,3400,3400] #[2200,2200,3200,3200,3200,3800,4216,4216]
theorem edgeArrlrrlrrll : goLeft jZ295 6 3800 = jZ296 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ142 : goRight jZ295 6 3800 = pieceB145 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrll : NoBox jZ295 := by
  apply glue _ 6 3800
  · rw [edgeArrlrrlrrll]; exact topQrrlrrlrrlll
  · rw [jZ142]; exact pieceQ145
def jZ305 : Box := packedBox #[1000,1600,2200,2600,3200,3400,3400,3400] #[2200,2200,2800,3400,3500,3800,3800,4216]
theorem edgeArrlrrlrrlrlllr : goLeft jZ305 5 3600 = pieceB147 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ152 : goRight jZ305 5 3600 = pieceB148 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlrlllr : NoBox jZ305 := by
  apply glue _ 5 3600
  · rw [edgeArrlrrlrrlrlllr]; exact pieceQ147
  · rw [jZ152]; exact pieceQ148
def jZ304 : Box := packedBox #[1000,1000,2200,2600,3200,3400,3400,3400] #[2200,2200,2800,3400,3500,3800,3800,4216]
theorem edgeArrlrrlrrlrlll : goLeft jZ304 1 1600 = pieceB146 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ151 : goRight jZ304 1 1600 = jZ305 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlrlll : NoBox jZ304 := by
  apply glue _ 1 1600
  · rw [edgeArrlrrlrrlrlll]; exact pieceQ146
  · rw [jZ151]; exact topQrrlrrlrrlrlllr
def jZ303 : Box := packedBox #[1000,1000,2200,2600,3200,3400,3400,3400] #[2200,2200,2800,3400,3800,3800,3800,4216]
theorem edgeArrlrrlrrlrll : goLeft jZ303 4 3500 = jZ304 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ150 : goRight jZ303 4 3500 = pieceB149 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlrll : NoBox jZ303 := by
  apply glue _ 4 3500
  · rw [edgeArrlrrlrrlrll]; exact topQrrlrrlrrlrlll
  · rw [jZ150]; exact pieceQ149
def jZ302 : Box := packedBox #[1000,1000,2200,2600,3200,3400,3400,3400] #[2200,2200,3400,3400,3800,3800,3800,4216]
theorem edgeArrlrrlrrlrl : goLeft jZ302 2 2800 = jZ303 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ149 : goRight jZ302 2 2800 = pieceB150 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlrl : NoBox jZ302 := by
  apply glue _ 2 2800
  · rw [edgeArrlrrlrrlrl]; exact topQrrlrrlrrlrll
  · rw [jZ149]; exact pieceQ150
def jZ301 : Box := packedBox #[1000,1000,2200,2600,3200,3400,3400,3400] #[2200,2200,3400,3400,3800,3800,4216,4216]
theorem edgeArrlrrlrrlr : goLeft jZ301 6 3800 = jZ302 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ148 : goRight jZ301 6 3800 = pieceB151 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrlr : NoBox jZ301 := by
  apply glue _ 6 3800
  · rw [edgeArrlrrlrrlr]; exact topQrrlrrlrrlrl
  · rw [jZ148]; exact pieceQ151
def jZ294 : Box := packedBox #[1000,1000,2200,2600,2600,3400,3400,3400] #[2200,2200,3400,3400,3800,3800,4216,4216]
theorem edgeArrlrrlrrl : goLeft jZ294 4 3200 = jZ295 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ141 : goRight jZ294 4 3200 = jZ301 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrrl : NoBox jZ294 := by
  apply glue _ 4 3200
  · rw [edgeArrlrrlrrl]; exact topQrrlrrlrrll
  · rw [jZ141]; exact topQrrlrrlrrlr
def jZ293 : Box := packedBox #[1000,1000,2200,2600,2600,3400,3400,3400] #[2200,2200,3400,3400,4216,4216,4216,4216]
theorem edgeArrlrrlrr : goLeft jZ293 5 3800 = jZ294 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ140 : goRight jZ293 5 3800 = pieceB152 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlrr : NoBox jZ293 := by
  apply glue _ 5 3800
  · rw [edgeArrlrrlrr]; exact topQrrlrrlrrl
  · rw [jZ140]; exact pieceQ152
def jZ168 : Box := packedBox #[1000,1000,2200,2600,2600,2600,3400,3400] #[2200,2200,3400,3400,4216,4216,4216,4216]
theorem edgeArrlrrlr : goLeft jZ168 5 3400 = jZ169 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ15 : goRight jZ168 5 3400 = jZ293 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrlr : NoBox jZ168 := by
  apply glue _ 5 3400
  · rw [edgeArrlrrlr]; exact topQrrlrrlrl
  · rw [jZ15]; exact topQrrlrrlrr
def jZ167 : Box := packedBox #[1000,1000,2200,2600,2600,2600,2600,3400] #[2200,2200,3400,3400,4216,4216,4216,4216]
theorem edgeArrlrrl : goLeft jZ167 6 3400 = pieceB013 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ14 : goRight jZ167 6 3400 = jZ168 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrrl : NoBox jZ167 := by
  apply glue _ 6 3400
  · rw [edgeArrlrrl]; exact pieceQ013
  · rw [jZ14]; exact topQrrlrrlr
def jZ166 : Box := packedBox #[1000,1000,2200,2600,2600,2600,2600,3400] #[3400,3400,3400,3400,4216,4216,4216,4216]
theorem edgeArrlrr : goLeft jZ166 1 2200 = jZ167 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ13 : goRight jZ166 1 2200 = pieceB153 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlrr : NoBox jZ166 := by
  apply glue _ 1 2200
  · rw [edgeArrlrr]; exact topQrrlrrl
  · rw [jZ13]; exact pieceQ153
def jZ165 : Box := packedBox #[1000,1000,2200,2600,2600,2600,2600,2600] #[3400,3400,3400,3400,4216,4216,4216,4216]
theorem edgeArrlr : goLeft jZ165 7 3400 = pieceB012 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ12 : goRight jZ165 7 3400 = jZ166 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrlr : NoBox jZ165 := by
  apply glue _ 7 3400
  · rw [edgeArrlr]; exact pieceQ012
  · rw [jZ12]; exact topQrrlrr
def jZ155 : Box := packedBox #[1000,1000,1000,2600,2600,2600,2600,2600] #[3400,3400,3400,3400,4216,4216,4216,4216]
theorem edgeArrl : goLeft jZ155 2 2200 = jZ156 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ2 : goRight jZ155 2 2200 = jZ165 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrrl : NoBox jZ155 := by
  apply glue _ 2 2200
  · rw [edgeArrl]; exact topQrrll
  · rw [jZ2]; exact topQrrlr
def jZ154 : Box := packedBox #[1000,1000,1000,2600,2600,2600,2600,2600] #[4216,4216,4216,4216,4216,4216,4216,4216]
theorem edgeArr : goLeft jZ154 3 3400 = jZ155 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ1 : goRight jZ154 3 3400 = pieceB154 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQrr : NoBox jZ154 := by
  apply glue _ 3 3400
  · rw [edgeArr]; exact topQrrl
  · rw [jZ1]; exact pieceQ154
def jZ153 : Box := packedBox #[1000,1000,1000,1000,2600,2600,2600,2600] #[4216,4216,4216,4216,4216,4216,4216,4216]
theorem edgeAr : goLeft jZ153 3 2600 = pieceB001 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem jZ0 : goRight jZ153 3 2600 = jZ154 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQr : NoBox jZ153 := by
  apply glue _ 3 2600
  · rw [edgeAr]; exact pieceQ001
  · rw [jZ0]; exact topQrr
def topB : Box := initialBox6
theorem edgeA : goLeft topB 4 2600 = pieceB000 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem edgeB : goRight topB 4 2600 = jZ153 := box_congr _ _ (by decide +kernel) (by decide +kernel)
theorem topQ : NoBox topB := by
  apply glue _ 4 2600
  · rw [edgeA]; exact pieceQ000
  · rw [edgeB]; exact topQr
theorem no_sorted_case6 (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1≤ r i) (hm : Monotone r) (hb : initialBox6.Holds r)
    (hθ : ∀ i, 0≤ θ i ∧ θ i≤ Real.pi)
    (hD : ∀ i j, i≠j → 4≤ A023393AngleTick6.D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4≤ A023393AngleTick6.D (r i) (r j) (-Real.cos (θ j-θ i))) : False :=
  sorted_from_closed topQ r θ hr hm hb hθ hD
end
end A023393M6

namespace A023393M6
noncomputable section
open A023393AngleTick6 A023393M5

theorem lower_than_eight : ∀ i : Fin 14,
    ¬ i ∈ ({8,9,10,11,12,13} : Finset (Fin 14)) → i.val < 8 := by decide

theorem high_if_last_six : ∀ i : Fin 14,
    i ∈ ({8,9,10,11,12,13} : Finset (Fin 14)) ↔ 8 ≤ i.val := by decide

theorem no_case_exactly_six
    (case6_verified : ∀ r θ : Fin 14 → ℝ,
      (∀ i, 1≤ r i) → Monotone r → initialBox6.Holds r →
      (∀ i, 0≤ θ i ∧ θ i≤ Real.pi) →
      (∀ i j, i≠j →
        4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
        4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) → False)
    (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
      (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ)))
    (hθ : ∀ i, 0≤ θ i ∧ θ i≤ Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hc : (Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))).card = 6) : False := by
  classical
  let R : ℝ := 5013/1000
  let Q : ℝ := 4216/1000
  obtain ⟨e,he⟩ := A023393Assignment.sorted_enumeration r 14 (Fintype.card_fin _)
  let rr (i : Fin 14) := r (e i)
  let tt (i : Fin 14) := θ (e i)
  let S := Finset.univ.filter (fun i => rr i = R)
  let S₀ := Finset.univ.filter (fun i => r i = R)
  let E : Finset (Fin 14) := {8,9,10,11,12,13}
  have hE : E.card = 6 := by decide
  have hmap : S.map e.toEmbedding = S₀ := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hix⟩ := Finset.mem_map.mp hx
      have hEq : rr i = R := (Finset.mem_filter.mp hi).2
      change e i = x at hix
      rw [← hix]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEq⟩
    · intro hx
      have hEq : r x = R := (Finset.mem_filter.mp hx).2
      refine Finset.mem_map.mpr ⟨e.symm x,?_,e.apply_symm_apply x⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change r (e (e.symm x)) = R
      simpa only [Equiv.apply_symm_apply] using hEq
  have hS : S.card = 6 := by
    rw [← Finset.card_map (f:=e.toEmbedding),hmap]
    exact hc
  have hSub : S ⊆ E := by
    intro i hi
    by_contra hh
    have hiL : i.val < 8 := lower_than_eight i hh
    have hir : rr i = R := (Finset.mem_filter.mp hi).2
    have hu : insert i E ⊆ S := by
      intro j hj
      rcases Finset.mem_insert.mp hj with hc | hE'
      · simpa only [hc] using hi
      · have hjL : 8 ≤ j.val := (high_if_last_six j).1 hE'
        have hjr : rr j = R := by
          refine le_antisymm (hr (e j)).2.1 ?_
          have hij : i ≤ j := le_of_lt (Fin.mk_lt_mk.mpr (hiL.trans_le hjL))
          exact hir.symm.trans_le (he hij)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjr⟩
    have h := Finset.card_le_card hu
    rw [Finset.card_insert_of_notMem hh,hE,hS] at h
    omega
  have hSE : S = E := Finset.eq_of_subset_of_card_le hSub (by rw [hE,hS])
  have hb : initialBox6.Holds rr := by
    intro i
    by_cases h : i.val < 8
    · have hN : ¬ i ∈ E := fun hl => (not_le_of_gt h) ((high_if_last_six i).1 hl)
      have hnr : rr i ≠ R := fun heq =>
        hN (hSE ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩ : i ∈ S))
      have hv := ((hr (e i)).2.2).resolve_right hnr
      simp only [initialBox6,if_pos h]
      exact ⟨by norm_num [rad]; exact (hr (e i)).1, hv.le⟩
    · have hiE : i ∈ E := (high_if_last_six i).2 (le_of_not_gt h)
      have hiS : i ∈ S := hSE.symm ▸ hiE
      have hEq : rr i = R := (Finset.mem_filter.mp hiS).2
      simp only [initialBox6,if_neg h,hEq]
      exact ⟨le_rfl,le_rfl⟩
  exact case6_verified rr tt (fun i => (hr (e i)).1) he hb (fun i => hθ (e i))
    (fun i j hn => hD _ _ (fun hi => hn (e.injective hi)))


end
end A023393M6

namespace A023393M6
open A023393AngleTick6
theorem no_case_exactly_six_unconditional (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
      (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ)))
    (hθ : ∀ i, 0≤ θ i ∧ θ i≤ Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hc : (Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))).card = 6) : False :=
  no_case_exactly_six no_sorted_case6 r θ hr hθ hD hc
end A023393M6

theorem OMA.solution : OMA.R_oeis_a023393_R1_H2_R2_H1_R1.H3 := by
  intro r θ hr hθ hD nOuter hc
  exact A023393M6.no_case_exactly_six_unconditional r θ hr hθ hD hc
