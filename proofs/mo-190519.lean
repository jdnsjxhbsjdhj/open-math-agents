import OMAStatements.S_mo_190519
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_190519

lemma mul_single {G : Type} [Group G] (c : G → G → Circle) (g h : G) (a b : ℂ) :
    mul c (Finsupp.single g a) (Finsupp.single h b)
      = Finsupp.single (g * h) (a * b * (c g h : ℂ)) := by
  unfold mul
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp

lemma zero_mul' {G : Type} [Group G] (c : G → G → Circle) (y : G →₀ ℂ) : mul c 0 y = 0 := by
  simp [mul]

lemma mul_zero' {G : Type} [Group G] (c : G → G → Circle) (x : G →₀ ℂ) : mul c x 0 = 0 := by
  simp [mul]

lemma add_mul' {G : Type} [Group G] (c : G → G → Circle) (x x' y : G →₀ ℂ) :
    mul c (x + x') y = mul c x y + mul c x' y := by
  classical
  unfold mul
  apply Finsupp.sum_add_index'
  · intro g; simp
  · intro g a b
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun h _ => ?_
    rw [← Finsupp.single_add]; congr 1; ring

lemma mul_add' {G : Type} [Group G] (c : G → G → Circle) (x y y' : G →₀ ℂ) :
    mul c x (y + y') = mul c x y + mul c x y' := by
  classical
  unfold mul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun g _ => ?_
  apply Finsupp.sum_add_index'
  · intro h; simp
  · intro h a b
    rw [← Finsupp.single_add]; congr 1; ring

lemma realizes_iff {G : Type} [Group G] (c : G → G → Circle) (ω : G → G → G → Circle) :
    Realizes c ω ↔ ∀ g h k, ω g h k * (c h k * c g (h * k)) = c g h * c (g * h) k := by
  unfold Realizes e
  refine forall_congr' fun g => forall_congr' fun h => forall_congr' fun k => ?_
  simp only [mul_single, Finsupp.smul_single, mul_assoc g h k, one_mul, mul_one, smul_eq_mul]
  rw [(Finsupp.single_injective _).eq_iff, ← Circle.coe_inj]
  push_cast
  exact eq_comm

lemma assoc_iff {G : Type} [Group G] (c : G → G → Circle) :
    (∀ x y z, mul c (mul c x y) z = mul c x (mul c y z)) ↔
        ∀ g h k, c g h * c (g * h) k = c h k * c g (h * k) := by
  constructor
  · intro H g h k
    have := (realizes_iff c (fun _ _ _ => 1)).1 (fun g h k => by simpa using H _ _ _) g h k
    simpa using this.symm
  · intro H x y z
    induction x using Finsupp.induction_linear with
    | zero => simp only [zero_mul']
    | add x x' h h' => simp only [add_mul', h, h']
    | single g a =>
      induction y using Finsupp.induction_linear with
      | zero => simp only [zero_mul', mul_zero']
      | add x x' h h' => simp only [add_mul', mul_add', h, h']
      | single h b =>
        induction z using Finsupp.induction_linear with
        | zero => simp only [mul_zero']
        | add x x' h h' => simp only [mul_add', h, h']
        | single k d =>
          simp only [mul_single, mul_assoc g h k]
          congr 1
          have := congrArg (fun z : Circle => (z : ℂ)) (H g h k)
          push_cast at this
          linear_combination a * b * d * this

lemma exists_u : ∃ u : Circle, u ^ 2 = 1 ∧ u ≠ 1 := by
  have h : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  refine ⟨Circle.exp Real.pi, ?_, ?_⟩
  · apply Circle.ext; rw [Circle.coe_pow, h]; norm_num
  · intro H; rw [H] at h; norm_num at h

end OMA_Helpers

open OMA.S_mo_190519 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_190519.main := by
  refine ⟨fun G _ c => assoc_iff c, fun G _ c ω => ?_, ?_⟩
  · have key : Realizes c ω ↔
        ∀ g h k, ω g h k = c g h * c (g * h) k / (c h k * c g (h * k)) := by
      rw [realizes_iff]
      simp only [eq_div_iff_mul_eq']
    refine ⟨key, fun H g h k l => ?_⟩
    have H := key.1 H
    simp only [H, mul_assoc g h k, mul_assoc h k l, mul_assoc g h (k * l), mul_assoc g (h * k) l]
    apply Circle.ext
    push_cast
    field_simp
  · obtain ⟨u, hu, hne⟩ := exists_u
    have huu : u * u = 1 := by rw [← sq, hu]
    refine ⟨fun g h k => if g = 1 ∨ h = 1 ∨ k = 1 then 1 else u, ?_, ?_, ?_⟩
    · have hc : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := by decide
      have h1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
      have h2 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
        decide
      generalize (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = a at hc h1 h2
      intro g h k l
      rcases hc g with rfl | rfl <;> rcases hc h with rfl | rfl <;>
        rcases hc k with rfl | rfl <;> rcases hc l with rfl | rfl <;>
        simp [h1, h2, huu]
    · intro g h k
      dsimp only
      split_ifs <;> simp [hu]
    · intro c H
      rw [realizes_iff] at H
      have h1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
      have h2 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
        decide
      generalize (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = a at h1 h2
      have e1 := H a a a
      have e2 := H 1 1 a
      have e3 := H a 1 1
      simp only [h1, h2, or_self, or_true, true_or, if_true, if_false, one_mul, mul_one] at e1 e2 e3
      have e2' : c 1 a = c 1 1 := mul_right_cancel e2
      have e3' : c 1 1 = c a 1 := mul_right_cancel e3
      rw [e2', e3', mul_comm (c a a)] at e1
      apply hne
      have : u * (c a 1 * c a a) = 1 * (c a 1 * c a a) := by
        rw [e1, one_mul, mul_comm]
      exact mul_right_cancel this
