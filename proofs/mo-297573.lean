import OMAStatements.S_mo_297573
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_297573

lemma ab_append {ι : Type} (L M : List (ι × Bool)) : ab (L ++ M) = ab L + ab M := by
  induction L with
  | nil => simp [ab]
  | cons p t ih => obtain ⟨x, s⟩ := p; simp only [List.cons_append, ab, ih, add_assoc]

lemma capW_append {ι : Type} (α : ι → ℤ) (L M : List (ι × Bool)) :
    capW α (L ++ M) = capW α L + ev α L • ab M + capW α M := by
  induction L with
  | nil => simp [capW, ev]
  | cons p t ih =>
    obtain ⟨x, s⟩ := p
    simp only [List.cons_append, capW, ev, ih, ab_append, smul_add, add_smul]
    abel

lemma capW_step {ι : Type} (α : ι → ℤ) (L M : List (ι × Bool))
    (h : FreeGroup.Red.Step L M) : capW α L = capW α M := by
  cases h with
  | @not L₁ L₂ x b =>
    rw [capW_append, capW_append]
    have h1 : ab ((x, b) :: (x, !b) :: L₂) = ab L₂ := by
      cases b <;> ext i <;> simp [ab, sgn, Finsupp.single_apply] <;> split_ifs <;> simp
    have h2 : capW α ((x, b) :: (x, !b) :: L₂) = capW α L₂ := by
      cases b <;> ext i <;> simp [capW, ab, sgn, Finsupp.single_apply] <;>
        (try split_ifs) <;> ring
    rw [h1, h2]

noncomputable def C {ι : Type} (α : ι → ℤ) : FreeGroup ι → (ι →₀ ℤ) :=
  Quot.lift (capW α) (capW_step α)

lemma C_mk {ι : Type} (α : ι → ℤ) (L : List (ι × Bool)) :
    C α (FreeGroup.mk L) = capW α L := rfl

lemma one_zero {G : Type} [Group G] (a : G → ℤ) (ha : ∀ x y, a (x * y) = a x + a y) :
    a 1 = 0 := by
  have := ha 1 1
  rw [mul_one] at this
  omega

lemma hom_ev {ι G : Type} [Group G] (π : FreeGroup ι →* G) (a : G → ℤ) (α : ι → ℤ)
    (ha : ∀ x y, a (x * y) = a x + a y) (h : ∀ i, a (π (FreeGroup.of i)) = α i)
    (L : List (ι × Bool)) : a (π (FreeGroup.mk L)) = ev α L := by
  induction L with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one, one_zero a ha]; rfl
  | cons p t ih =>
    obtain ⟨x, s⟩ := p
    have e : (FreeGroup.mk ((x, s) :: t)) = FreeGroup.mk [(x, s)] * FreeGroup.mk t := rfl
    rw [e, map_mul, ha, ih]
    cases s with
    | true =>
      have : a (π (FreeGroup.mk [(x, true)])) = α x := h x
      simp [ev, sgn, this]
    | false =>
      have e2 : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ := rfl
      have h3 := ha (π (FreeGroup.of x)) (π (FreeGroup.of x))⁻¹
      rw [mul_inv_cancel, one_zero a ha, h] at h3
      rw [e2, map_inv]
      simp only [ev, sgn]
      simp
      omega

lemma pair_ab {ι : Type} (β : ι → ℤ) (L : List (ι × Bool)) : pair β (ab L) = ev β L := by
  induction L with
  | nil => simp [pair, ab, ev]
  | cons p t ih =>
    obtain ⟨x, s⟩ := p
    unfold pair at ih ⊢
    simp [ab, ev, ih]

end OMA_Helpers

open OMA.S_mo_297573 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_297573.main := by
  intro ι α
  refine ⟨C α, C_mk α, ?_, ?_⟩
  · intro x y
    have e : FreeGroup.of x * FreeGroup.of y * (FreeGroup.of x)⁻¹ * (FreeGroup.of y)⁻¹
      = FreeGroup.mk [(x, true), (y, true), (x, false), (y, false)] := rfl
    rw [e, C_mk]
    ext i
    simp [capW, ab, sgn]
    ring
  · intro G _ π a b β ha hb hα hβ
    have key : ∀ u v : FreeGroup ι,
        pair β (C α (u * v)) = pair β (C α u) + pair β (C α v) + a (π u) * b (π v) := by
      intro u v
      induction u using Quot.ind with | _ L =>
      induction v using Quot.ind with | _ M =>
      change pair β (capW α (L ++ M)) = pair β (capW α L) + pair β (capW α M)
        + a (π (FreeGroup.mk L)) * b (π (FreeGroup.mk M))
      rw [hom_ev π a α ha hα, hom_ev π b β hb hβ, capW_append, ← pair_ab β M]
      simp only [pair, map_add, map_smul, smul_eq_mul]
      ring
    have a1 := one_zero a ha
    have b1 := one_zero b hb
    have c1 : pair β (C α 1) = 0 := by
      have := key 1 1
      rw [mul_one, map_one, a1] at this
      omega
    refine ⟨key, ?_, ?_, ?_⟩
    · intro r r2 h h2
      rw [key, h, a1]; ring
    · intro g r h
      have h1 := key g g⁻¹
      rw [mul_inv_cancel, c1] at h1
      rw [key, key, map_mul, h, mul_one, b1]
      linarith
    · intro s hs x y
      have h1 := key (s x * s y * (s (x * y))⁻¹) (s (x * y))
      have h2 : π (s x * s y * (s (x * y))⁻¹) = 1 := by simp [hs]
      rw [h2, a1, inv_mul_cancel_right, key, hs, hs] at h1
      linarith
