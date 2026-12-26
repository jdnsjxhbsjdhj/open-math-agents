import OMAStatements.S_mo_432040
import Mathlib

open OMA.S_mo_432040 MvPolynomial

noncomputable section
namespace ConeExample

variable {n : ℕ}

private def vertex (n : ℕ) : Vec n
  | none => 1
  | some _ => 0

private def axis (i : Fin n) : Vec n
  | none => 0
  | some (j, k) => if j = i ∧ k = i then 1 else 0

private lemma vertex_ne (n : ℕ) : vertex n ≠ 0 := by
  intro h
  have := congrFun h none
  simp [vertex] at this

private lemma mem_point (x : Vec n) :
    x ∈ point (vertex n) ↔ ∀ i j, x (some (i, j)) = 0 := by
  constructor
  · rintro ⟨a, rfl⟩ i j
    simp [vertex]
  · intro h
    refine ⟨x none, ?_⟩
    funext t
    cases t with
    | none => simp [vertex]
    | some ij => simp [vertex, h]

-- The matrix part is a scalar multiple of a symmetric outer product.
-- Its first m rows and columns are allowed to be nonzero.
private def cone (n m : ℕ) : Set (Vec n) :=
  {x | (∀ i j k, x (some (i, j)) * x (some (k, k)) =
                   x (some (i, k)) * x (some (j, k))) ∧
       (∀ i j, m ≤ i.val → x (some (i, j)) = 0)}

private lemma all_zero {m : ℕ} {x : Vec n} (hx : x ∈ cone n m)
    (h : ∀ i, x (some (i, i)) = 0) : x ∈ point (vertex n) := by
  apply (mem_point x).mpr
  intro i j
  have e := hx.1 i i j
  rw [h i, zero_mul] at e
  exact mul_self_eq_zero.mp e.symm

private lemma closed (n m : ℕ) : ProjectiveClosed (cone n m) := by
  let P : Fin n → Fin n → Fin n → MvPolynomial (Coord n) ℂ := fun i j k =>
    X (some (i, j)) * X (some (k, k)) - X (some (i, k)) * X (some (j, k))
  let F : Set (MvPolynomial (Coord n) ℂ) := {f |
    (∃ i j k, f = P i j k) ∨ (∃ i j : Fin n, m ≤ i.val ∧ f = X (some (i, j)))}
  refine ⟨F, ?_, ?_⟩
  · rintro f (⟨i, j, k, rfl⟩ | ⟨i, j, _, rfl⟩)
    · exact ⟨1 + 1, ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
        ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))⟩
    · exact ⟨1, isHomogeneous_X ℂ _⟩
  · ext x
    constructor
    · rintro ⟨h, hs⟩ f (⟨i, j, k, rfl⟩ | ⟨i, j, hi, rfl⟩)
      · simp [P, h i j k]
      · simp [hs i j hi]
    · intro h
      constructor
      · intro i j k
        simpa [P, sub_eq_zero] using h (P i j k) (Or.inl ⟨i, j, k, rfl⟩)
      · intro i j hi
        simpa using h (X (some (i, j))) (Or.inr ⟨i, j, hi, rfl⟩)

-- Polynomial images of affine space cannot be covered by two proper
-- relatively closed subsets. Pull back one separating equation from each.
private lemma indecomposable {σ : Type} (p : Coord n → MvPolynomial σ ℂ)
    (A B : Set (Vec n)) (hA : ProjectiveClosed A) (hB : ProjectiveClosed B)
    (h : Set.range (fun z : σ → ℂ => eval z ∘ p) ⊆ A ∪ B) :
    Set.range (fun z : σ → ℂ => eval z ∘ p) ⊆ A ∨
    Set.range (fun z : σ → ℂ => eval z ∘ p) ⊆ B := by
  obtain ⟨F, _, rfl⟩ := hA
  obtain ⟨G, _, rfl⟩ := hB
  by_cases ha : ∀ f ∈ F, eval₂ C p f = 0
  · left
    rintro _ ⟨z, rfl⟩ f hf
    rw [eval_assoc, ha f hf, map_zero]
  right
  push Not at ha
  obtain ⟨f, hf, hn⟩ := ha
  rintro _ ⟨z, rfl⟩ g hg
  have hfg : eval₂ C p f * eval₂ C p g = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [map_mul, map_zero, ← eval_assoc, ← eval_assoc]
    rcases h ⟨w, rfl⟩ with hw | hw
    · exact mul_eq_zero_of_left (hw f hf) _
    · exact mul_eq_zero_of_right _ (hw g hg)
  rw [eval_assoc, (mul_eq_zero.mp hfg).resolve_left hn, map_zero]

private abbrev Param (n : ℕ) := Option (Option (Fin n))

private def entry (m : ℕ) (i : Fin n) : MvPolynomial (Param n) ℂ :=
  if i.val < m then X (some (some i)) else 0

private def param (n m : ℕ) : Coord n → MvPolynomial (Param n) ℂ
  | none => X none
  | some (i, j) => X (some none) * entry m i * entry m j

private lemma column {m : ℕ} {x : Vec n} (hx : x ∈ cone n m) (k : Fin n) :
    ∃ z : Param n → ℂ, z none = x none ∧ z (some none) = (x (some (k, k)))⁻¹ ∧
      ∀ i, eval z (entry m i) = x (some (i, k)) := by
  let z : Param n → ℂ
    | none => x none
    | some none => (x (some (k, k)))⁻¹
    | some (some i) => x (some (i, k))
  refine ⟨z, rfl, rfl, fun i => ?_⟩
  by_cases hi : i.val < m
  · simp [entry, hi, z]
  · simp [entry, hi, hx.2 i k (le_of_not_gt hi)]

private lemma parametrization (n m : ℕ) :
    cone n m = Set.range (fun z : Param n → ℂ => eval z ∘ param n m) := by
  ext x
  constructor
  · intro hx
    by_cases h : ∀ i, x (some (i, i)) = 0
    · let z : Param n → ℂ := fun i => if i = none then x none else 0
      refine ⟨z, ?_⟩
      funext t
      cases t with
      | none => simp [param, z]
      | some ij => simp [param, z, (mem_point x).mp (all_zero hx h)]
    push Not at h
    obtain ⟨k, hk⟩ := h
    obtain ⟨z, hz, hc, he⟩ := column hx k
    refine ⟨z, ?_⟩
    funext t
    cases t with
    | none => simp [param, hz]
    | some ij =>
      obtain ⟨i, j⟩ := ij
      simp only [Function.comp_apply, param, map_mul, eval_X, hc, he]
      rw [mul_assoc, ← hx.1 i j k, mul_comm (x (some (i, j))), inv_mul_cancel_left₀ hk]
  · rintro ⟨z, rfl⟩
    constructor
    · intro i j k
      simp only [Function.comp_apply, param, map_mul, eval_X]
      ring
    · intro i j hi
      simp [param, entry, not_lt.mpr hi]

private lemma on_axis (i : Fin n) {m : ℕ} (hi : i.val < m) (a b : ℂ) :
    (fun t => a * vertex n t + b * axis i t) ∈ cone n m := by
  constructor
  · intro j k l
    simp only [vertex, axis, mul_zero, zero_add]
    by_cases hj : j = i <;> by_cases hk : k = i <;> by_cases hl : l = i <;>
      simp [hj, hk, hl]
  · intro j k hj
    have hji : j ≠ i := by rintro rfl; omega
    simp [vertex, axis, hji]

private lemma variety (n m : ℕ) : ProjectiveVariety (cone n m) := by
  refine ⟨closed n m, ⟨vertex n, ?_, vertex_ne n⟩, ?_⟩
  · constructor <;> simp [vertex]
  · rw [parametrization]
    exact indecomposable (param n m)

private lemma chain (n : ℕ) : codimAtLeast n (point (vertex n)) (cone n n) := by
  refine ⟨fun i => cone n i.val, ?_, fun i => variety n i.val, ?_, rfl⟩
  · intro i j hij
    have hlt : i.val < j.val := hij
    refine ⟨fun x hx => ⟨hx.1, fun r s hr => hx.2 r s (by omega)⟩, ?_⟩
    intro h
    let k : Fin n := ⟨i.val, by omega⟩
    have hk : k.val < j.val := hlt
    have he := (h (on_axis k hk 0 1)).2 k k le_rfl
    simp [vertex, axis] at he
  · ext x
    rw [mem_point]
    exact ⟨fun hx i j => hx.2 i j (Nat.zero_le _), fun hx => by
      constructor <;> simp [hx]⟩

-- In a line missing the vertex, a nonzero vector u has a nonzero
-- diagonal entry. Cancel this entry in v. The resulting vector w has
-- a zero pivot column, so the equations for u + w force w = 0.
private lemma no_line (n : ℕ) :
    cyclesMissing (cone n n) (point (vertex n)) ⊆ (∅ : Set (ChowLine n)) := by
  rintro ⟨L, u, v, ⟨j, hj⟩, rfl⟩ ⟨⟨hL, _⟩, hmiss⟩
  change spanPair u v ⊆ cone n n at hL
  change spanPair u v ∩ point (vertex n) ⊆ ({0} : Set (Vec n)) at hmiss
  exfalso
  have hu : u ∈ spanPair u v := ⟨1, 0, by simp⟩
  have hdiag : ¬ ∀ i, u (some (i, i)) = 0 := by
    intro h
    have hz : u = 0 := hmiss ⟨hu, all_zero (hL hu) h⟩
    exact hj (by simp [minors, hz])
  push Not at hdiag
  obtain ⟨i, hi⟩ := hdiag
  let a := u (some (i, i))
  let b := v (some (i, i))
  let w : Vec n := fun t => -b * u t + a * v t
  have hw : w ∈ spanPair u v := ⟨-b, a, rfl⟩
  have hwi : w (some (i, i)) = 0 := by dsimp [w, a, b]; ring
  have hcol (k : Fin n) : w (some (k, i)) = 0 := by
    have he := (hL hw).1 k k i
    rw [hwi, mul_zero] at he
    exact mul_self_eq_zero.mp he.symm
  have hs : (u + w) ∈ spanPair u v := by
    refine ⟨1 - b, a, ?_⟩
    funext t
    simp only [Pi.add_apply, w]
    ring
  have hw0 : w = 0 := by
    refine hmiss ⟨hw, all_zero (hL hw) ?_⟩
    intro k
    have he := (hL hs).1 k k i
    simp only [Pi.add_apply, hcol, add_zero, ← (hL hu).1 k k i] at he
    exact add_left_cancel (show u (some (k, k)) + w (some (k, k)) =
      u (some (k, k)) + 0 by rw [add_zero]; exact mul_right_cancel₀ hi he)
  apply hj
  refine (mul_eq_zero.mp (show a * minors u v j = 0 from ?_)).resolve_left hi
  calc
    a * minors u v j = u j.1 * w j.2 - u j.2 * w j.1 := by unfold minors w; ring
    _ = 0 := by simp [hw0]

private lemma empty_closed (n : ℕ) : ChowClosed (∅ : Set (ChowLine n)) := by
  refine ⟨{1}, ?_, ?_⟩
  · intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact ⟨0, isHomogeneous_one _ _⟩
  · intro u v h
    simp

private lemma failure (n : ℕ) (i : Fin n) :
    ¬ chowDenseIn (cyclesMissing (cone n n) (point (vertex n)))
      (cyclesOutside (cone n n) (point (vertex n))) := by
  intro h
  have hm : ∃ j, minors (vertex n) (axis i) j ≠ 0 :=
    ⟨(none, some (i, i)), by simp [minors, vertex, axis]⟩
  have hout : lineOf (vertex n) (axis i) hm ∈ cyclesOutside (cone n n) (point (vertex n)) := by
    constructor
    · rintro _ ⟨a, b, rfl⟩
      exact on_axis i i.isLt a b
    · intro hsub
      have ha : axis i ∈ spanPair (vertex n) (axis i) := ⟨0, 1, by simp⟩
      have he := (mem_point _).mp (hsub ha) i i
      simp [axis] at he
  exact h ∅ (empty_closed n) (no_line n) hout

end ConeExample

open ConeExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432040.main) := by
  rintro ⟨B, h⟩
  exact failure (B + 1) 0 (h _ _ _ (vertex_ne _) (chain (B + 1)))
