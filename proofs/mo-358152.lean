import OMAStatements.S_mo_358152
import Mathlib

namespace OMA_Helpers
open Matrix

abbrev V := Fin 2 ⊕ Fin 2 → ZMod 2
abbrev G := Matrix.symplecticGroup (Fin 2) (ZMod 2)

/-- the symplectic form -/
def om (x y : V) : ZMod 2 := x ⬝ᵥ (Matrix.J (Fin 2) (ZMod 2) *ᵥ y)

lemma om_inv (g : G) (x y : V) : om (g.1 *ᵥ x) (g.1 *ᵥ y) = om x y := by
  have h := SymplecticGroup.mem_iff'.1 g.2
  unfold om
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, h]

def IsOdd (q : V → ZMod 2) : Prop :=
  (∀ x y, q (x + y) = q x + q y + om x y) ∧ Fintype.card {x // q x = 0} = 6

lemma mv_inv (g : G) (x : V) : g.1 *ᵥ ((g⁻¹).1 *ᵥ x) = x := by
  have h : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

def eqv (g : G) : V ≃ V where
  toFun x := g.1 *ᵥ x
  invFun x := (g⁻¹).1 *ᵥ x
  left_inv x := by simpa using mv_inv g⁻¹ x
  right_inv x := mv_inv g x

lemma odd_comp (g : G) (q : V → ZMod 2) (h : IsOdd q) : IsOdd (fun x => q (g.1 *ᵥ x)) := by
  refine ⟨fun x y => ?_, ?_⟩
  · simp only [Matrix.mulVec_add, h.1, om_inv]
  · rw [← h.2]
    exact Fintype.card_congr ((eqv g).subtypeEquiv (fun x => Iff.rfl))

abbrev X := {q : V → ZMod 2 // IsOdd q}

instance act : MulAction G X where
  smul g q := ⟨fun x => q.1 ((g⁻¹).1 *ᵥ x), odd_comp g⁻¹ q.1 q.2⟩
  one_smul q := by
    apply Subtype.ext
    funext x
    change q.1 (((1 : G)⁻¹).1 *ᵥ x) = q.1 x
    rw [inv_one]
    change q.1 ((1 : Matrix _ _ _) *ᵥ x) = q.1 x
    rw [Matrix.one_mulVec]
  mul_smul g h q := by
    apply Subtype.ext
    funext x
    change q.1 (((g * h)⁻¹).1 *ᵥ x) = q.1 ((h⁻¹).1 *ᵥ ((g⁻¹).1 *ᵥ x))
    rw [_root_.mul_inv_rev, Matrix.mulVec_mulVec]
    rfl

lemma smul_val (g : G) (q : X) (x : V) : (g • q).1 x = q.1 ((g⁻¹).1 *ᵥ x) := rfl

/-- form with given values on the basis -/
def Q (a b c d : ZMod 2) (x : V) : ZMod 2 :=
  a * x (.inl 0) + b * x (.inl 1) + c * x (.inr 0) + d * x (.inr 1)
    + x (.inl 0) * x (.inr 0) + x (.inl 1) * x (.inr 1)

def mk (a b c d : ZMod 2) : V := Sum.elim ![a, b] ![c, d]

lemma mk_eta (x : V) : x = mk (x (.inl 0)) (x (.inl 1)) (x (.inr 0)) (x (.inr 1)) := by
  funext i
  rcases i with i | i <;> fin_cases i <;> rfl

lemma om_mk (x y : V) : om x y = x (.inl 0) * y (.inr 0) + x (.inl 1) * y (.inr 1)
    + x (.inr 0) * y (.inl 0) + x (.inr 1) * y (.inl 1) := by
  rw [mk_eta x, mk_eta y]
  generalize x (.inl 0) = a
  generalize x (.inl 1) = b
  generalize x (.inr 0) = c
  generalize x (.inr 1) = d
  generalize y (.inl 0) = a'
  generalize y (.inl 1) = b'
  generalize y (.inr 0) = c'
  generalize y (.inr 1) = d'
  revert a b c d a' b' c' d'
  decide +kernel

lemma Q_polar (a b c d : ZMod 2) (x y : V) :
    Q a b c d (x + y) = Q a b c d x + Q a b c d y + om x y := by
  rw [om_mk]
  simp only [Q, Pi.add_apply]
  ring

lemma eq_Q (q : V → ZMod 2) (h : ∀ x y, q (x + y) = q x + q y + om x y) :
    q = Q (q (mk 1 0 0 0)) (q (mk 0 1 0 0)) (q (mk 0 0 1 0)) (q (mk 0 0 0 1)) := by
  have h0 : q 0 = 0 := by
    have := h 0 0
    simpa [om] using this
  have key : ∀ (e : V) (t : ZMod 2), q (t • e) = t * q e := by
    intro e t
    have : t = 0 ∨ t = 1 := by revert t; decide
    rcases this with rfl | rfl <;> simp [h0]
  funext x
  have hx : x = x (.inl 0) • mk 1 0 0 0 + x (.inl 1) • mk 0 1 0 0 + x (.inr 0) • mk 0 0 1 0
      + x (.inr 1) • mk 0 0 0 1 := by
    funext i
    rcases i with i | i <;> fin_cases i <;> simp [mk]
  conv_lhs => rw [hx]
  rw [h, h, h, key, key, key, key]
  simp only [om_mk, Q]
  simp [mk]
  ring

lemma card_Q : ∀ a b c d : ZMod 2, Fintype.card {x // Q a b c d x = 0} = 6 ↔
    a * c + b * d = 1 := by
  decide +kernel

def S0 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 0]
def M0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) := Matrix.fromBlocks 1 S0 0 1

lemma siegel_mem (S : Matrix (Fin 2) (Fin 2) (ZMod 2)) (h : S.transpose = S) :
    Matrix.fromBlocks 1 S 0 1 ∈ Matrix.symplecticGroup (Fin 2) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff]
  simp [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h]

lemma klingen_mem : ∀ a b c : ZMod 2,
    Matrix.fromBlocks !![1, a; 0, 1] !![c, b; b, 0] 0 !![1, 0; a, 1] *
      Matrix.J (Fin 2) (ZMod 2) *
      (Matrix.fromBlocks !![1, a; 0, 1] !![c, b; b, 0] 0 !![1, 0; a, 1]).transpose
      = Matrix.J (Fin 2) (ZMod 2) := by
  decide +kernel

def g0 : G := ⟨M0, siegel_mem S0 (by decide)⟩

lemma g0_inv : g0⁻¹ = g0 := by
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext
  change M0 * M0 = 1
  decide +kernel

lemma Q_g0 : ∀ a b c d : ZMod 2, ∀ x : V,
    Q a b c d (M0 *ᵥ x) = Q a b (c + a + 1) d x := by
  decide +kernel

def q1 : X := ⟨Q 0 1 0 1, Q_polar _ _ _ _, (card_Q _ _ _ _).2 (by decide)⟩
def q2 : X := ⟨Q 0 1 1 1, Q_polar _ _ _ _, (card_Q _ _ _ _).2 (by decide)⟩

lemma cases4 : ∀ a b c d : ZMod 2, a * c + b * d = 1 →
    (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨ a = 1 := by
  decide

lemma add_two : ∀ c : ZMod 2, c + 1 + 1 = c := by decide

lemma q12 : q1 ≠ q2 := by
  intro h
  have := congrFun (congrArg Subtype.val h) (mk 0 0 1 0)
  revert this
  change ¬ (Q 0 1 0 1 (mk 0 0 1 0) = Q 0 1 1 1 (mk 0 0 1 0))
  decide

lemma g0_smul (q : X) (a b c d : ZMod 2) (h : q.1 = Q a b c d) :
    (g0 • q).1 = Q a b (c + a + 1) d := by
  funext x
  rw [smul_val, g0_inv, h]
  exact Q_g0 a b c d x

open Classical in
noncomputable def chi : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G X)

open Classical in
lemma chi_g0 : chi g0 = -1 := by
  have h : MulAction.toPermHom G X g0 = Equiv.swap q1 q2 := by
    ext1 q
    rw [MulAction.toPermHom_apply, MulAction.toPerm_apply]
    have e1 : g0 • q1 = q2 := Subtype.ext (g0_smul q1 0 1 0 1 rfl)
    have e2 : g0 • q2 = q1 := Subtype.ext (g0_smul q2 0 1 1 1 rfl)
    obtain ⟨a, b, c, d, hq⟩ : ∃ a b c d, q.1 = Q a b c d := ⟨_, _, _, _, eq_Q q.1 q.2.1⟩
    have hc := q.2.2
    simp only [hq] at hc
    have hc' : a * c + b * d = 1 := (card_Q a b c d).1 (by convert hc)
    rcases cases4 a b c d hc' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | rfl
    · have : q = q1 := Subtype.ext hq
      rw [this, Equiv.swap_apply_left, e1]
    · have : q = q2 := Subtype.ext hq
      rw [this, Equiv.swap_apply_right, e2]
    · have hf : g0 • q = q := by
        apply Subtype.ext
        rw [g0_smul q _ _ _ _ hq, hq, add_two]
      have hv : q.1 (mk 1 0 0 0) = 1 := by
        rw [hq]; simp [Q, mk]
      rw [hf, Equiv.swap_apply_of_ne_of_ne]
      · rintro rfl
        revert hv
        change ¬ (Q 0 1 0 1 (mk 1 0 0 0) = 1)
        decide
      · rintro rfl
        revert hv
        change ¬ (Q 0 1 1 1 (mk 1 0 0 0) = 1)
        decide
  change Equiv.Perm.sign (MulAction.toPermHom G X g0) = -1
  rw [h, Equiv.Perm.sign_swap q12]

lemma fin (z : ℂ) (h : (((chi g0 : ℤˣ) : ℤ) : ℂ) * z = z) : z = 0 := by
  rw [chi_g0] at h
  push_cast at h
  linear_combination (-1 / 2 : ℂ) * h

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_358152.main := by
  refine ⟨?_, ?_, chi, fun z h => fin z (h g0 ?_), fun z h => fin z (h g0 ?_)⟩
  · rintro A ⟨S, hS, rfl⟩
    exact siegel_mem S hS
  · rintro A ⟨a, b, c, rfl⟩
    exact SymplecticGroup.mem_iff.2 (klingen_mem a b c)
  · exact ⟨S0, by decide, rfl⟩
  · refine ⟨0, 0, 1, ?_⟩
    change M0 = _
    decide +kernel
