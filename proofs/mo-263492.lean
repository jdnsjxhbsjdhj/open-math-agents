import OMAStatements.S_mo_263492
import Mathlib

namespace OMA_Helpers
open Finset OMA.S_mo_263492

variable {A : Type} [Ring A] [Algebra ℚ A] {n : ℕ} (γ : Fin n → A)
    (f : Fin n → Fin n → Fin n → ℚ)

lemma part1 (h : ∀ i j, γ i * γ j + γ j * γ i = if i = j then 2 else 0)
    (h1 : ∀ a b c, f b a c = -f a b c) (h2 : ∀ a b c, f a c b = -f a b c) (d : Fin n) :
    γ d * cubic γ f + cubic γ f * γ d = 6 * quad γ f d := by
  have key : ∀ a b c, γ d * (γ a * γ b * γ c) + (γ a * γ b * γ c) * γ d
      = (if d = a then 2 else 0) * (γ b * γ c) - γ a * (if d = b then 2 else 0) * γ c
        + γ a * γ b * (if d = c then 2 else 0) := by
    intro a b c
    rw [← h, ← h, ← h]; noncomm_ring
  have T1 : ∑ a, ∑ b, ∑ c, f a b c • ((if d = a then (2:A) else 0) * (γ b * γ c))
      = 2 * quad γ f d := by
    rw [Finset.sum_eq_single d]
    · simp [quad, Finset.mul_sum]
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  have T2 : ∑ a, ∑ b, ∑ c, f a b c • (γ a * (if d = b then (2:A) else 0) * γ c)
      = -(2 * quad γ f d) := by
    unfold quad
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single d]
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [h1 d a c, if_pos rfl, mul_smul_comm, neg_smul, mul_two, two_mul, add_mul]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have T3 : ∑ a, ∑ b, ∑ c, f a b c • (γ a * γ b * (if d = c then (2:A) else 0))
      = 2 * quad γ f d := by
    unfold quad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single d]
    · rw [h2 a d b, h1 d a b, neg_neg, if_pos rfl, mul_smul_comm, mul_two, two_mul]
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  have E : γ d * cubic γ f + cubic γ f * γ d
      = 2 * quad γ f d - -(2 * quad γ f d) + 2 * quad γ f d := by
    rw [← T2]; nth_rewrite 1 [← T1]; rw [← T3]
    simp only [cubic, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc, ← smul_add, ← smul_sub, key]
  rw [E]; noncomm_ring

lemma part2 (h : ∀ i j, γ i * γ j + γ j * γ i = if i = j then 2 else 0)
    (h2 : ∀ a b c, f a c b = -f a b c) (x y : Fin n) :
    quad γ f x * γ y - γ y * quad γ f x = -(4 * ∑ b, f x y b • γ b) := by
  have key : ∀ b c, (γ b * γ c) * γ y - γ y * (γ b * γ c)
      = γ b * (if y = c then 2 else 0) - (if y = b then 2 else 0) * γ c := by
    intro b c
    rw [← h, ← h]; noncomm_ring
  have T1 : ∑ b, ∑ c, f x b c • (γ b * (if y = c then (2:A) else 0))
      = -(2 * ∑ b, f x y b • γ b) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single y]
    · rw [h2 x y b, if_pos rfl, mul_smul_comm, neg_smul, mul_two, two_mul]
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  have T2 : ∑ b, ∑ c, f x b c • ((if y = b then (2:A) else 0) * γ c)
      = 2 * ∑ b, f x y b • γ b := by
    rw [Finset.sum_eq_single y]
    · simp [Finset.mul_sum]
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  have E : quad γ f x * γ y - γ y * quad γ f x
      = -(2 * ∑ b, f x y b • γ b) - 2 * ∑ b, f x y b • γ b := by
    rw [← T1, ← T2]
    simp only [quad, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc, ← smul_sub, key]
  rw [E]; noncomm_ring

lemma part3 (h : ∀ i j, γ i * γ j + γ j * γ i = if i = j then 2 else 0)
    (h1 : ∀ a b c, f b a c = -f a b c) (h2 : ∀ a b c, f a c b = -f a b c)
    (hJ : ∀ u v w d, ∑ e, (f u v e * f e w d + f v w e * f e u d + f w u e * f e v d) = 0)
    (x : Fin n) : quad γ f x * cubic γ f = cubic γ f * quad γ f x := by
  set L : Fin n → A := fun y => ∑ b, f x y b • γ b with hL
  have key : ∀ a b c, quad γ f x * (γ a * γ b * γ c) - (γ a * γ b * γ c) * quad γ f x
      = -(4 * (L a * γ b * γ c + γ a * L b * γ c + γ a * γ b * L c)) := by
    intro a b c
    have e : ∀ y, quad γ f x * γ y = γ y * quad γ f x - 4 * L y := by
      intro y
      have := part2 γ f h h2 x y
      rw [sub_eq_iff_eq_add] at this
      rw [this]; simp only [hL]; abel
    calc _ = (quad γ f x * γ a) * γ b * γ c - (γ a * γ b * γ c) * quad γ f x := by noncomm_ring
      _ = γ a * (quad γ f x * γ b) * γ c - 4 * L a * γ b * γ c
          - (γ a * γ b * γ c) * quad γ f x := by rw [e a]; noncomm_ring
      _ = γ a * γ b * (quad γ f x * γ c) - γ a * (4 * L b) * γ c - 4 * L a * γ b * γ c
          - (γ a * γ b * γ c) * quad γ f x := by rw [e b]; noncomm_ring
      _ = _ := by rw [e c]; noncomm_ring
  have T1 : ∑ a, ∑ b, ∑ c, f a b c • (L a * γ b * γ c)
      = ∑ a, ∑ b, ∑ c, (∑ e, f e b c * f x e a) • (γ a * γ b * γ c) := by
    simp only [hL, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul, Finset.sum_smul]
    calc _ = ∑ e, ∑ b, ∑ a, ∑ c, (f e b c * f x e a) • (γ a * γ b * γ c) :=
          Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ e, ∑ a, ∑ b, ∑ c, (f e b c * f x e a) • (γ a * γ b * γ c) :=
          Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = ∑ a, ∑ e, ∑ b, ∑ c, (f e b c * f x e a) • (γ a * γ b * γ c) := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ e, ∑ c, (f e b c * f x e a) • (γ a * γ b * γ c) :=
          Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have T2 : ∑ a, ∑ b, ∑ c, f a b c • (γ a * L b * γ c)
      = ∑ a, ∑ b, ∑ c, (∑ e, f a e c * f x e b) • (γ a * γ b * γ c) := by
    simp only [hL, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc,
      mul_smul_comm, smul_smul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc _ = ∑ e, ∑ b, ∑ c, (f a e c * f x e b) • (γ a * γ b * γ c) :=
          Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = ∑ b, ∑ e, ∑ c, (f a e c * f x e b) • (γ a * γ b * γ c) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun e _ => Finset.sum_comm
  have T3 : ∑ a, ∑ b, ∑ c, f a b c • (γ a * γ b * L c)
      = ∑ a, ∑ b, ∑ c, (∑ e, f a b e * f x e c) • (γ a * γ b * γ c) := by
    simp only [hL, Finset.mul_sum, Finset.smul_sum,
      mul_smul_comm, smul_smul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have Z : ∑ a, ∑ b, ∑ c, f a b c • (L a * γ b * γ c) + ∑ a, ∑ b, ∑ c, f a b c • (γ a * L b * γ c)
      + ∑ a, ∑ b, ∑ c, f a b c • (γ a * γ b * L c) = 0 := by
    rw [T1, T2, T3]
    simp only [← Finset.sum_add_distrib, ← add_smul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => ?_
    have cyc : ∀ p q r, f p q r = f q r p := by
      intro p q r; rw [h2 q p r, h1 p q r, neg_neg]
    have z : ∑ e, (f e b c * f x e a + f a e c * f x e b + f a b e * f x e c) = 0 := by
      rw [← hJ a b c x]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [cyc e b c, cyc x e a, ← cyc c a e, cyc x e b, cyc x e c]
      ring
    rw [z, zero_smul]
  rw [← sub_eq_zero]
  have E : quad γ f x * cubic γ f - cubic γ f * quad γ f x
      = -(4 * (∑ a, ∑ b, ∑ c, f a b c • (L a * γ b * γ c)
        + ∑ a, ∑ b, ∑ c, f a b c • (γ a * L b * γ c)
        + ∑ a, ∑ b, ∑ c, f a b c • (γ a * γ b * L c))) := by
    simp only [← Finset.sum_add_distrib, ← smul_add]
    generalize quad γ f x = Q at key ⊢
    simp only [cubic, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_neg, key]
  rw [E, Z]; simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_263492.main := by
  intro A _ _ n γ f h h1 h2 hJ
  have p1 := OMA_Helpers.part1 γ f h h1 h2
  have p3 := OMA_Helpers.part3 γ f h h1 h2 hJ
  refine ⟨p1, OMA_Helpers.part2 γ f h h2, p3, fun d => ?_⟩
  have a := p1 d
  have b := p3 d
  generalize OMA.S_mo_263492.cubic γ f = D at *
  generalize OMA.S_mo_263492.quad γ f d = Q at *
  have e : D * γ d = 6 * Q - γ d * D := by rw [← a]; abel
  calc D * D * γ d = D * (D * γ d) := by noncomm_ring
    _ = 6 * (D * Q) - D * (γ d * D) := by rw [e]; noncomm_ring
    _ = 6 * (D * Q) - (D * γ d) * D := by noncomm_ring
    _ = 6 * (D * Q) - 6 * (Q * D) + γ d * (D * D) := by rw [e]; noncomm_ring
    _ = _ := by rw [b]; noncomm_ring
