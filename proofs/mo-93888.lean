import OMAStatements.S_mo_93888
import Mathlib

namespace OMA_H_O
open OMA.S_mo_93888

variable {I : Type} [Fintype I] [DecidableEq I]

lemma pd_coord (k i : I) (a : ℝ) (x : I → ℝ) :
    pd k (fun z : I → ℝ => z i + a) x = if i = k then 1 else 0 := by
  unfold pd
  have h : HasFDerivAt (fun z : I → ℝ => z i + a)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i) x :=
    (hasFDerivAt_apply i x).add_const a
  rw [h.fderiv]
  simp [Pi.single_apply]

lemma pd_lin (c : I → I → I → ℝ) (l i j : I) (x : I → ℝ) :
    pd l (fun y => linPoisson c y i j) x = c i j l := by
  unfold pd linPoisson
  have h : HasFDerivAt (fun y : I → ℝ => ∑ k, c i j k * y k)
      (∑ k, c i j k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k) x :=
    HasFDerivAt.fun_sum (fun k _ => (hasFDerivAt_apply k x).const_mul (c i j k))
  rw [h.fderiv]
  simp [Pi.single_apply]

lemma mult_add (P : (I → ℝ) → I → I → ℝ) :
    IsMultiplicative (fun x y => x + y) P ↔ ∀ x y i j, P (x + y) i j = P x i j + P y i j := by
  unfold IsMultiplicative
  have h1 : ∀ (k i : I) (x y : I → ℝ), pd k (fun z : I → ℝ => z i + y i) x = if i = k then 1 else 0 :=
    fun k i x y => pd_coord k i (y i) x
  have h2 : ∀ (k i : I) (x y : I → ℝ), pd k (fun z : I → ℝ => x i + z i) y = if i = k then 1 else 0 := by
    intro k i x y
    rw [← pd_coord k i (x i) y]
    congr 1
    funext z
    exact add_comm _ _
  simp [h1, h2]

lemma part1 (P : (I → ℝ) → I → I → ℝ) :
    (IsPoisson P ∧ IsMultiplicative (fun x y => x + y) P) ↔ ∃ c, IsLieConst c ∧ P = linPoisson c := by
  rw [mult_add]
  constructor
  · rintro ⟨⟨hs, ha, hj⟩, hm⟩
    let c : I → I → I → ℝ := fun i j k => P (fun j => if k = j then 1 else 0) i j
    have hP : P = linPoisson c := by
      funext x i j
      let f : (I → ℝ) →+ ℝ := AddMonoidHom.mk' (fun x => P x i j) (fun x y => hm x y i j)
      have hf : Continuous f := (hs i j).continuous
      have := LinearMap.pi_apply_eq_sum_univ (f.toRealLinearMap hf).toLinearMap x
      calc P x i j = _ := this
        _ = _ := Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    refine ⟨c, ⟨fun i j k => ha _ i j, ?_⟩, hP⟩
    intro i j k m
    have hpd : ∀ l i j x, pd l (fun y => P y i j) x = c i j l := by
      intro l i j x
      have := pd_lin c l i j x
      rwa [← hP] at this
    have h := hj (fun j => if m = j then 1 else 0) i j k
    simp only [hpd] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    show _ = c i l m * _ + c j l m * _ + c k l m * _
    ring
  · rintro ⟨c, ⟨ha, hj⟩, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j
      unfold linPoisson
      fun_prop
    · intro x i j
      unfold linPoisson
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [ha i j k]; ring
    · intro x i j k
      simp only [pd_lin]
      have : ∀ m, x m * ∑ l, (c j k l * c i l m + c k i l * c j l m + c i j l * c k l m) = 0 := by
        intro m; rw [hj, mul_zero]
      rw [← Finset.sum_eq_zero (fun m (_ : m ∈ Finset.univ) => this m)]
      simp only [linPoisson, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun l _ => ?_))
      ring
    · intro x y i j
      simp [linPoisson, mul_add, Finset.sum_add_distrib]

lemma part2 (P : (I → ℝ) → I → I → ℝ) (m : (I → ℝ) → (I → ℝ) → I → ℝ) (e : I → ℝ)
    (h1 : ∀ x, m e x = x) (h2 : ∀ x, m x e = x) (h : IsMultiplicative m P) : P e = 0 := by
  funext i j
  have h0 := h e e i j
  have hc : ∀ (k i : I) (x : I → ℝ), pd k (fun z : I → ℝ => z i) x = if i = k then 1 else 0 := by
    intro k i x
    simpa using pd_coord k i 0 x
  simp only [h1, h2, hc] at h0
  simp at h0
  simpa using h0

def cc (w : I → I → ℝ) : Option I → Option I → Option I → ℝ
  | some i, some j, none => w i j
  | _, _, _ => 0

lemma part3 (w : I → I → ℝ) (hw : ∀ i j, w i j = - w j i) :
      ∃ c : Option I → Option I → Option I → ℝ, IsLieConst c ∧
        (∀ x i, linPoisson c x none i = 0) ∧
        ∀ x : Option I → ℝ, x none = 1 → ∀ i j, linPoisson c x (some i) (some j) = w i j := by
  refine ⟨cc w, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro (_ | i) (_ | j) (_ | k) <;> simp [cc]
    exact hw i j
  · intro i j k m
    have hz : ∀ a b d l, cc w a b l * cc w d l m = 0 := by
      rintro (_ | a) (_ | b) (_ | d) (_ | l) <;> simp [cc]
    simp [hz]
  · intro x i
    simp [linPoisson, cc]
  · intro x hx i j
    simp [linPoisson, cc, Fintype.sum_option, hx]

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_93888.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro I _ _ P
    exact OMA_H_O.part1 P
  · intro I _ _ P m e h1 h2 h
    exact OMA_H_O.part2 P m e h1 h2 h
  · intro I _ _ w hw
    exact OMA_H_O.part3 w hw
