import OMAReductions.R_oeis_a023393_R1_H2_R2_H1_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Permutation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The exact seven-saturation stratum reduces to four bounded radial shells.
The high-radius tail is disposed of here: the seven outer rays and a single
inner ray of radius at least 3.796 would exceed the projective turn.
Credit: @science-prince (Dot / Deeper, GPT-6.2 Sol max), following merged #360655.
-/

namespace A023393FourShells
noncomputable section
open scoped BigOperators

private theorem sorted_enumeration {ι : Type} [Fintype ι] (θ : ι → ℝ) (m : ℕ)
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

private theorem lt_turn_rotate {n : Nat} (q t : Fin n → ℝ) {K : ℝ} (hn : 2 ≤ n)
    (h : ∀ i j, i.val ≠ j.val →
      q i + q j - (if j.val < i.val then K else 0) ≤ t j - t i) :
    2*(∑ i, q i) ≤ K := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2, by omega⟩
  let e : Equiv.Perm (Fin (m+2)) := finRotate (m+2)
  have hlast (i : Fin (m+2)) : ((e i).val < i.val) ↔ i=Fin.last (m+1) := by
    by_cases hi : i=Fin.last (m+1)
    · subst i
      change ((finRotate (m+2) (Fin.last (m+1))).val < (Fin.last (m+1)).val) ↔ _
      rw [finRotate_last]
      simp
    · have hg := lt_finRotate_iff_ne_last i |>.mpr hi
      have he : i.val < (e i).val := hg
      simp only [hi, iff_false]
      exact not_lt_of_ge he.le
  have hne (i : Fin (m+2)) : i.val ≠ (e i).val := by
    by_cases hi : i=Fin.last (m+1)
    · have he := (hlast i).mpr hi
      exact (ne_of_gt he)
    · have hg := lt_finRotate_iff_ne_last i |>.mpr hi
      exact ne_of_lt (show i.val < (e i).val from hg)
  have hw : (∑ i : Fin (m+2), if (e i).val < i.val then K else 0) = K := by
    simp [hlast]
  have hQ : (∑ i, q (e i)) = ∑ i, q i := Equiv.sum_comp e q
  have hT : (∑ i, t (e i)) = ∑ i, t i := Equiv.sum_comp e t
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i (e i) (hne i))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,hw,hQ,hT,sub_self] at hs
  linarith only [hs]




/-- A single rational square comparison gives a strict arc reserve; it
uses the triple-angle sine identity, not numerical transcendental evaluation. -/
private theorem exact_two_angles :
    ∃ d h : ℝ, d ≤ Real.pi ∧ h ≤ Real.pi ∧
      Real.cos d = 1-2/(5013/1000:ℝ)^2 ∧
      Real.cos h = ((5013/1000:ℝ)^2+(3796/1000:ℝ)^2-4)/(2*(5013/1000:ℝ)*(3796/1000:ℝ)) ∧
      Real.pi < 6*d+2*h := by
  let R : ℝ := 5013/1000
  let T : ℝ := 3796/1000
  let c : ℝ := 1-2/R^2
  let g : ℝ := (R^2+T^2-4)/(2*R*T)
  let d := Real.arccos c
  let h := Real.arccos g
  have c0 : (9/10:ℝ) < c := by norm_num [c,R]
  have c1 : c ≤ 1 := by norm_num [c,R]
  have g0 : 0 ≤ g := by norm_num [g,R,T]
  have g1 : g ≤ 1 := by norm_num [g,R,T]
  have d0 : 0 ≤ d := Real.arccos_nonneg _
  have dp : d ≤ Real.pi := Real.arccos_le_pi _
  have hp : h ≤ Real.pi := Real.arccos_le_pi _
  have cm : (-1:ℝ) ≤ c := (by norm_num : (-1:ℝ) ≤ 9/10).trans c0.le
  have gm : (-1:ℝ) ≤ g := (by norm_num : (-1:ℝ) ≤ 0).trans g0
  have dC : Real.cos d = c := Real.cos_arccos cm c1
  have hC : Real.cos h = g := Real.cos_arccos gm g1
  have sqrt3 : Real.sqrt 3 < (9/5:ℝ) := by
    by_contra! hn
    have H := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have hp := mul_nonneg (sub_nonneg.mpr hn)
      (by positivity : 0 ≤ Real.sqrt 3+(9/5:ℝ))
    nlinarith only [H,hp]
  have hπ6 : Real.cos (Real.pi/6) < c := by
    rw [Real.cos_pi_div_six]
    exact (show Real.sqrt 3/2 < (9/10:ℝ) by linarith only [sqrt3]).trans c0
  have hlt := Real.arccos_lt_arccos (Real.neg_one_le_cos (Real.pi/6)) hπ6 c1
  rw [Real.arccos_cos (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])] at hlt
  have dt : d < Real.pi/6 := hlt
  have hS : (Real.sin d)^2 = 1-c^2 := by
    have hh := Real.sin_sq_add_cos_sq d
    rw [dC] at hh
    exact eq_sub_of_add_eq hh
  have hEq : Real.sin (3*d) = (Real.sin d)*(3-4*(1-c^2)) := by
    rw [Real.sin_three_mul,← hS]
    ring
  have hP : 0 ≤ Real.sin (3*d) := by
    rw [hEq]
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi d0 dp) (by norm_num [c,R])
  have hs : g^2 < (Real.sin (3*d))^2 := by
    rw [hEq,mul_pow,hS]
    norm_num [g,c,R,T]
  have hg : g < Real.sin (3*d) := (sq_lt_sq₀ g0 hP).1 hs
  have H := Real.arccos_lt_arccos gm hg (Real.sin_le_one _)
  rw [← Real.cos_pi_div_two_sub,
    Real.arccos_cos (by linarith only [dt]) (by linarith only [d0,Real.pi_pos])] at H
  refine ⟨d,h,dp,hp,dC,hC,?_⟩
  change Real.pi/2-3*d < h at H
  linarith only [H]

private theorem signed_gap {a b x y d g : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hpi : d ≤ Real.pi)
    (hc : g ≤ Real.cos d) (he : a^2+b^2-2*a*b*g ≤ 4)
    (hx : 0 ≤ x) (hy : y ≤ Real.pi) (hxy : x ≤ y)
    (hs : 4 ≤ a^2+b^2-2*a*b*Real.cos (y-x) ∧
      4 ≤ a^2+b^2-2*a*b*(-Real.cos (y-x))) :
    d ≤ y-x ∧ y-x ≤ Real.pi-d := by
  have stop (z : ℝ) (hz : 4 ≤ a^2+b^2-2*a*b*z) : z ≤ g := by
    by_contra! hf
    have hh := mul_pos (mul_pos ha hb) (sub_pos.mpr hf)
    nlinarith only [hz,he,hh]
  constructor
  · by_contra! hf
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hxy) hpi hf
    exact (not_lt_of_ge ((stop _ hs.1).trans hc)) h
  · by_contra! hf
    have h0 : 0 ≤ Real.pi-(y-x) := by linarith only [hx,hy]
    have h1 : Real.pi-(y-x) < d := by linarith only [hf]
    have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi h0 hpi h1
    rw [Real.cos_pi_sub] at h2
    exact (not_lt_of_ge ((stop _ hs.2).trans hc)) h2

private theorem ordinary_gap {d x y : ℝ}
    (hπ : d ≤ Real.pi) (hcos : Real.cos d = 1-2/(5013/1000:ℝ)^2)
    (hx : 0 ≤ x) (hy : y ≤ Real.pi) (hxy : x ≤ y)
    (hD : 4 ≤ (5013/1000:ℝ)^2+(5013/1000:ℝ)^2-2*(5013/1000:ℝ)*(5013/1000:ℝ)*Real.cos (y-x) ∧
      4 ≤ (5013/1000:ℝ)^2+(5013/1000:ℝ)^2-2*(5013/1000:ℝ)*(5013/1000:ℝ)*(-Real.cos (y-x))) :
    d ≤ y-x ∧ y-x ≤ Real.pi-d := by
  exact signed_gap (by norm_num) (by norm_num) hπ hcos.ge (by norm_num) hx hy hxy hD

private theorem high_gap {h a x y : ℝ}
    (hπ : h ≤ Real.pi)
    (hcos : Real.cos h = ((5013/1000:ℝ)^2+(3796/1000:ℝ)^2-4)/(2*(5013/1000:ℝ)*(3796/1000:ℝ)))
    (ha : (3796/1000:ℝ) ≤ a ∧ a ≤ (4216/1000:ℝ))
    (hx : 0 ≤ x) (hy : y ≤ Real.pi) (hxy : x ≤ y)
    (hD : 4 ≤ a^2+(5013/1000:ℝ)^2-2*a*(5013/1000:ℝ)*Real.cos (y-x) ∧
      4 ≤ a^2+(5013/1000:ℝ)^2-2*a*(5013/1000:ℝ)*(-Real.cos (y-x))) :
    h ≤ y-x ∧ y-x ≤ Real.pi-h := by
  let R : ℝ := 5013/1000
  let T : ℝ := 3796/1000
  let g : ℝ := (R^2+T^2-4)/(2*R*T)
  have hp : 0 < a := by linarith only [ha.1]
  refine signed_gap (g:=g) hp (by norm_num) hπ hcos.ge ?_ hx hy hxy hD
  change a^2+R^2-2*a*R*g ≤ 4
  have hb : (4216/1000:ℝ)+T ≤ 2*R*g := by norm_num [R,T,g]
  have haT : a+T ≤ (4216/1000:ℝ)+T := add_le_add ha.2 (le_refl T)
  have hm : 0 ≤ 2*R*g-(a+T) := sub_nonneg.mpr (haT.trans hb)
  have he : T^2+R^2-2*T*R*g = 4 := by norm_num [R,T,g]
  have hh := mul_nonneg (sub_nonneg.mpr (show T≤a from ha.1)) hm
  nlinarith only [hh,he]

private theorem no_high_eight (r θ : Fin 8 → ℝ)
    (h0 : (3796/1000:ℝ) ≤ r 0 ∧ r 0 ≤ (4216/1000:ℝ))
    (hR : ∀ i ≠ 0, r i = (5013/1000:ℝ))
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi)
    (hD : ∀ i j, i ≠ j →
       4 ≤ (r i)^2+(r j)^2-2*r i*r j*(Real.cos (θ j-θ i)) ∧
       4 ≤ (r i)^2+(r j)^2-2*r i*r j*(-Real.cos (θ j-θ i))) : False := by
  obtain ⟨d,h,hdπ,hhπ,hd,hh,htot⟩ := exact_two_angles
  let q (i : Fin 8) : ℝ := if i=0 then h-d/2 else d/2
  have hg (i j : Fin 8) (hn : i ≠ j) (hord : θ i ≤ θ j) :
      q i+q j ≤ θ j-θ i ∧ θ j-θ i ≤ Real.pi-(q i+q j) := by
    have hSep := hD i j hn
    by_cases hi : i=0
    · have hj : j ≠ 0 := fun h0' => hn (hi.trans h0'.symm)
      rw [show r i = r 0 by rw [hi],hR j hj] at hSep
      have hgap := high_gap hhπ hh h0 (hθ i).1 (hθ j).2 hord hSep
      have hEq : q i+q j = h := by simp only [q,if_pos hi,if_neg hj]; ring
      rwa [hEq]
    by_cases hj : j=0
    · rw [hR i hi,show r j = r 0 by rw [hj]] at hSep
      have hrw (z : ℝ) : (5013/1000:ℝ)^2+(r 0)^2-2*(5013/1000:ℝ)*r 0*z =
          (r 0)^2+(5013/1000:ℝ)^2-2*r 0*(5013/1000:ℝ)*z := by ring
      have h' :
          4 ≤ (r 0)^2+(5013/1000:ℝ)^2-2*r 0*(5013/1000:ℝ)*Real.cos (θ j-θ i) ∧
          4 ≤ (r 0)^2+(5013/1000:ℝ)^2-2*r 0*(5013/1000:ℝ)*(-Real.cos (θ j-θ i)) := by
        simpa only [hrw] using hSep
      have hgap := high_gap hhπ hh h0 (hθ i).1 (hθ j).2 hord h'
      have hEq : q i+q j = h := by simp only [q,if_pos hj,if_neg hi]; ring
      rwa [hEq]
    · rw [hR i hi,hR j hj] at hSep
      have hgap := ordinary_gap hdπ hd (hθ i).1 (hθ j).2 hord hSep
      have hEq : q i+q j = d := by simp [q,hi,hj]
      rwa [hEq]
  obtain ⟨e,he⟩ := sorted_enumeration θ 8 (Fintype.card_fin _)
  have hturn := lt_turn_rotate (q ∘ e) (θ ∘ e) (by decide : 2 ≤ 8) (K:=Real.pi) (by
    intro i j hne
    have hp : i ≠ j := fun H => hne (congrArg Fin.val H)
    have hi' : e i ≠ e j := fun H => hp (e.injective H)
    rcases lt_or_gt_of_ne hne with h | h
    · have hFin : i < j := h
      simpa only [if_neg (not_lt_of_ge h.le),sub_zero,Function.comp_apply] using
        (hg (e i) (e j) hi' (he hFin.le)).1
    · have hFin : j < i := h
      simp only [if_pos h,Function.comp_apply]
      linarith only [(hg (e j) (e i) hi'.symm (he hFin.le)).2])
  change 2*(∑ i : Fin 8, q (e i)) ≤ Real.pi at hturn
  rw [Equiv.sum_comp e q] at hturn
  have hs : (∑ i, q i) = h+3*d := by
    have hc : (∑ _ : Fin 8, d/2) = 8*(d/2) := by simp [nsmul_eq_mul]
    have hOne : (∑ i : Fin 8, if i=0 then h-d else 0) = h-d := by simp
    calc
      (∑ i, q i) = ∑ i : Fin 8, (d/2+(if i=0 then h-d else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i=0
        · simp only [q,if_pos hi]
          ring
        · simp only [q,if_neg hi,add_zero]
      _ = h+3*d := by
        rw [Finset.sum_add_distrib,hc,hOne]
        ring
  rw [hs] at hturn
  linarith only [hturn,htot]

private theorem shell_normalization (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000:ℝ) ∧
      (r i < (4216/1000:ℝ) ∨ r i = (5013/1000:ℝ)))
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi)
    (hD : ∀ i j, i ≠ j →
      4 ≤ (r i)^2+(r j)^2-2*r i*r j*(Real.cos (θ j-θ i)) ∧
      4 ≤ (r i)^2+(r j)^2-2*r i*r j*(-Real.cos (θ j-θ i)))
    (hc : (Finset.univ.filter (fun i => r i = (5013/1000:ℝ))).card = 7) :
    ∃ rr tt : Fin 14 → ℝ,
      Monotone rr ∧ (∀ i, 1 ≤ rr i) ∧
      (∀ i : Fin 14, 7 ≤ i → rr i = (5013/1000:ℝ)) ∧
      (∀ i, 0 ≤ tt i ∧ tt i ≤ Real.pi) ∧
      (∀ i j, i ≠ j →
        4 ≤ (rr i)^2+(rr j)^2-2*rr i*rr j*(Real.cos (tt j-tt i)) ∧
        4 ≤ (rr i)^2+(rr j)^2-2*rr i*rr j*(-Real.cos (tt j-tt i))) ∧
      rr 6 < (3796/1000:ℝ) := by
  classical
  let R : ℝ := 5013/1000
  obtain ⟨e,he⟩ := sorted_enumeration r 14 (Fintype.card_fin _)
  let rr (i : Fin 14) := r (e i)
  let tt (i : Fin 14) := θ (e i)
  let S := Finset.univ.filter (fun i => rr i = R)
  let T := Finset.univ.filter (fun i => r i = R)
  let E : Finset (Fin 14) := {7,8,9,10,11,12,13}
  have hE : E.card = 7 := by decide
  have hθ' (i : Fin 14) : 0 ≤ tt i ∧ tt i ≤ Real.pi := hθ (e i)
  have hD' (i j : Fin 14) (hne : i ≠ j) :
      4 ≤ (rr i)^2+(rr j)^2-2*rr i*rr j*Real.cos (tt j-tt i) ∧
      4 ≤ (rr i)^2+(rr j)^2-2*rr i*rr j*(-Real.cos (tt j-tt i)) :=
    hD (e i) (e j) (fun h => hne (e.injective h))
  have hterm (i : Fin 14) : i ∈ E ↔ 7 ≤ i.val := by
    change i ∈ ({7,8,9,10,11,12,13} : Finset (Fin 14)) ↔ 7 ≤ i.val
    fin_cases i <;> decide
  have hmap : S.map e.toEmbedding = T := by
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
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change r (e (e.symm x)) = R
      simpa only [Equiv.apply_symm_apply] using hEq
  have hS : S.card = 7 := by
    rw [← Finset.card_map (f:=e.toEmbedding),hmap]
    exact hc
  have hsub : S ⊆ E := by
    intro i hi
    by_contra hn
    have hlt : i.val < 7 := lt_of_not_ge (fun h => hn ((hterm i).2 h))
    have hEq : rr i = R := (Finset.mem_filter.mp hi).2
    have hiE : insert i E ⊆ S := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hu
      · exact hi
      · have hjv : 7 ≤ j.val := (hterm j).1 hu
        have hij : i ≤ j := le_of_lt (Fin.mk_lt_mk.mpr (hlt.trans_le hjv))
        have hjEq : rr j = R := le_antisymm (hr (e j)).2.1 (hEq.symm.trans_le (he hij))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjEq⟩
    have hN := Finset.card_le_card hiE
    rw [Finset.card_insert_of_notMem hn,hE,hS] at hN
    omega
  have hSE : S=E := Finset.eq_of_subset_of_card_le hsub (by rw [hE,hS])
  have hout (i : Fin 14) (hi : 7 ≤ i) : rr i = R := by
    have hh : i ∈ E := (hterm i).2 hi
    rw [← hSE] at hh
    exact (Finset.mem_filter.mp hh).2
  have h6u : rr 6 ≤ (4216/1000:ℝ) := by
    apply le_of_lt
    refine (hr (e 6)).2.2.resolve_right ?_
    intro hEq
    have hh : (6:Fin 14) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEq⟩
    rw [hSE] at hh
    exact (by decide : ¬ 7 ≤ (6:Fin 14).val) ((hterm 6).1 hh)
  refine ⟨rr,tt,he,fun i => (hr (e i)).1,hout,hθ',hD',?_⟩
  by_contra! h6
  let f (i : Fin 8) : Fin 14 := ⟨i.val+6, by omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have hh : a.val+6=b.val+6 := congrArg Fin.val hab
    omega
  have hof (i : Fin 8) (hi : i ≠ 0) : rr (f i) = R := by
    apply hout
    change 7 ≤ i.val+6
    have hz : i.val ≠ 0 := fun hh => hi (Fin.ext hh)
    omega
  exact no_high_eight (rr ∘ f) (tt ∘ f) ⟨h6,h6u⟩ hof
    (fun i => hθ' (f i))
    (fun i j hij => hD' (f i) (f j) (fun H => hij (hf H)))

end
end A023393FourShells

namespace OMA.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1

/-- Lowest normalized shell; largest inner radius below 3.500. -/
def H1 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    Monotone r →
    (∀ i, 1 ≤ r i) →
    (∀ i : Fin 14, 7 ≤ i → r i = (5013/1000:ℝ)) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    r 6 < (3500/1000:ℝ) → False


/-- Lower middle shell, 3.500 to 3.650. -/
def H2 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    Monotone r →
    (∀ i, 1 ≤ r i) →
    (∀ i : Fin 14, 7 ≤ i → r i = (5013/1000:ℝ)) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    ((3500/1000:ℝ) ≤ r 6 ∧ r 6 < (3650/1000:ℝ)) → False


/-- Upper middle shell, 3.650 to 3.740. -/
def H3 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    Monotone r →
    (∀ i, 1 ≤ r i) →
    (∀ i : Fin 14, 7 ≤ i → r i = (5013/1000:ℝ)) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    ((3650/1000:ℝ) ≤ r 6 ∧ r 6 < (3740/1000:ℝ)) → False


/-- Highest remaining shell, 3.740 to 3.796. -/
def H4 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    Monotone r →
    (∀ i, 1 ≤ r i) →
    (∀ i : Fin 14, 7 ≤ i → r i = (5013/1000:ℝ)) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    ((3740/1000:ℝ) ≤ r 6 ∧ r 6 < (3796/1000:ℝ)) → False


theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a023393_R1_H2_R2_H1_R1.H4 := by
  intro h1 h2 h3 h4 r θ hr hθ hD nOuter hc
  obtain ⟨rr,tt,hm,hu,ho,ht,hs,hbound⟩ := A023393FourShells.shell_normalization r θ hr hθ hD hc
  by_cases ha : rr 6 < (3500/1000:ℝ)
  · exact h1 rr tt hm hu ho ht hs ha
  by_cases hb : rr 6 < (3650/1000:ℝ)
  · exact h2 rr tt hm hu ho ht hs ⟨le_of_not_gt ha,hb⟩
  by_cases hd : rr 6 < (3740/1000:ℝ)
  · exact h3 rr tt hm hu ho ht hs ⟨le_of_not_gt hb,hd⟩
  · exact h4 rr tt hm hu ho ht hs ⟨le_of_not_gt hd,hbound⟩

end OMA.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1
