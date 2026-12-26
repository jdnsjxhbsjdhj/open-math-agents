import OMAStatements.S_mo_344370
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.FieldTheory.Finite.Basic

theorem OMA.solution : type_of% @OMA.S_mo_344370.main := by
  decide

namespace BooleanUpdates
open OMA.S_mo_344370.BooleanUpdates
variable {V I : Type} (T : I → Bool → V → V)

/-- Exactly the indicators of sets closed upwards under directed paths. -/
theorem classify (f : V → Bool) :
    Solves T f ↔ ∀ x y, Path T x y → f x = true → f y = true := by
  constructor
  · intro h x y p
    induction p with
    | refl => exact id
    | @one y i _ ih =>
      intro hx
      have e := h i y
      rw [ih hx] at e
      exact e.symm
    | @zero y i _ ih =>
      intro hx
      have e := h i y
      cases hy : f y with
      | true => rfl
      | false => rw [hy, ih hx] at e; contradiction
  · intro h i x
    cases e : f x with
    | true => exact (h x _ (.one i (.refl x)) e).symm
    | false =>
      cases q : f (T i false x) with
      | false => rfl
      | true =>
        have := h _ x (.zero i (.refl _)) q
        rw [e] at this
        contradiction

theorem constantOnComponent (f : V → Bool) (hf : Solves T f)
    (x y : V) (p : Path T x y) (q : Path T y x) : f x = f y := by
  have a := (classify T f).mp hf x y p
  have b := (classify T f).mp hf y x q
  cases hx : f x <;> cases hy : f y <;> simp_all

/-- For any family of involutions, conditional invariance is full invariance. -/
theorem involutions (A : I → V → V) (h : ∀ i x, A i (A i x) = x) (f : V → Bool) :
    Solves (fun i b x => if b then A i x else x) f ↔ ∀ i x, f x = f (A i x) := by
  constructor
  · intro s i x
    have a := s i x
    have b := s i (A i x)
    cases hx : f x <;> cases hy : f (A i x) <;> simp [hx, hy, h] at a b ⊢
  · intro s i x
    change f x = f (if f x then A i x else x)
    split
    · exact s i x
    · rfl

theorem masks (n : Nat) (v : I → Fin n → Bool) (f : (Fin n → Bool) → Bool) :
    (∀ i x, f x = f (fun j => xor (x j) (f x && v i j))) ↔
    (∀ i x, f x = f (fun j => xor (x j) (v i j))) := by
  let A := fun i (x : Fin n → Bool) j => xor (x j) (v i j)
  have h : ∀ i x, A i (A i x) = x := by
    intro i x
    funext j
    unfold A
    cases x j <;> cases v i j <;> rfl
  rw [← involutions A h f]
  unfold Solves
  have eq : ∀ i x, (fun j => xor (x j) (f x && v i j)) =
      (if f x then A i x else x) := by
    intro i x
    cases e : f x <;> simp [A]
  exact Iff.intro (fun H i x => (H i x).trans (congrArg f (eq i x)))
    (fun H i x => (H i x).trans (congrArg f (eq i x).symm))

theorem three (f : Bool → Bool → Bool → Bool) :
    (∀ x y z, f x y z = f x (xor y (f x y z)) (xor z (f x y z))) ↔
    ∃ g : Bool → Bool → Bool, ∀ x y z, f x y z = g x (xor y z) := by
  constructor
  · intro h
    refine ⟨fun x b => f x false b, ?_⟩
    intro x y z
    cases y with
    | false => simp
    | true =>
      have a := h x true z
      have b := h x false (xor true z)
      cases p : f x true z with
      | true =>
        rw [p] at a
        cases z <;> exact a
      | false =>
        cases q : f x false (xor true z) with
        | false => exact q.symm
        | true =>
          rw [q] at b
          have r : true = f x true z := by cases z <;> exact b
          exact p.symm.trans (r.symm.trans q.symm)
  · rintro ⟨g,h⟩ x y z
    have e : ∀ b : Bool, xor (xor y b) (xor z b) = xor y z := by
      intro b; cases b <;> cases y <;> cases z <;> rfl
    rw [h x (xor y _) _, e, h]

end BooleanUpdates

-- Counting
namespace BooleanUpdates
open Module
noncomputable section
variable {n : ℕ} {I : Type}
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Vec (n : ℕ) := Fin n → ZMod 2

def bitEquiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun a := decide (a = 1)
  left_inv := by decide
  right_inv := by decide

def encode : Bits n ≃ Vec n := Equiv.piCongrRight (fun _ => bitEquiv)

theorem xor_add (x y : Bits n) :
    encode (fun j => xor (x j) (y j)) = encode x + encode y := by
  funext j
  change bitEquiv (xor (x j) (y j)) = bitEquiv (x j) + bitEquiv (y j)
  cases x j <;> cases y j <;> decide

variable (v : I → Bits n)
def maskSpace : Submodule (ZMod 2) (Vec n) :=
  Submodule.span (ZMod 2) (Set.range (fun i => encode (v i)))

abbrev Classes := Vec n ⧸ maskSpace v
def coset (x : Bits n) : Classes v := Submodule.Quotient.mk (encode x)

def IsSolution (f : Bits n → Bool) : Prop :=
  ∀ i x, f x = f (fun j => xor (x j) (f x && v i j))

def periods (g : Vec n → Bool) : Submodule (ZMod 2) (Vec n) where
  carrier := {a | ∀ x, g x = g (x + a)}
  zero_mem' := by intro x; rw [add_zero]
  add_mem' := by
    intro a b ha hb x
    rw [← add_assoc]
    exact (ha x).trans (hb (x + a))
  smul_mem' := by
    intro c a ha x
    have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases h c with rfl | rfl
    · rw [zero_smul, add_zero]
    · rw [one_smul]
      exact ha x

theorem solution_iff_cosets (f : Bits n → Bool) :
    IsSolution v f ↔ ∀ x y, coset v x = coset v y → f x = f y := by
  rw [IsSolution, masks]
  constructor
  · intro hf x y h
    have sub : maskSpace v ≤ periods (f ∘ encode.symm) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩ z
      obtain ⟨w, rfl⟩ := encode.surjective z
      rw [← xor_add]
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hf i w
    have hm := (Submodule.Quotient.eq (maskSpace v)).mp h
    have hp : ∀ z, (f ∘ encode.symm) z =
        (f ∘ encode.symm) (z + (encode x - encode y)) := sub hm
    simpa only [add_sub_cancel, add_sub_cancel_left, Function.comp_apply,
      Equiv.symm_apply_apply] using (hp (encode y)).symm
  · intro hf i x
    apply hf
    symm
    apply (Submodule.Quotient.eq (maskSpace v)).mpr
    rw [xor_add, add_sub_cancel_left]
    exact Submodule.subset_span ⟨i, rfl⟩

theorem class_dimension :
    finrank (ZMod 2) (Classes v) = n - finrank (ZMod 2) (maskSpace v) := by
  have h := (maskSpace v).finrank_quotient_add_finrank
  rw [show finrank (ZMod 2) (Vec n) = n by simp [Vec]] at h
  exact Nat.eq_sub_of_add_eq h

theorem coset_surjective : Function.Surjective (coset v) :=
  (Submodule.Quotient.mk_surjective (maskSpace v)).comp encode.surjective

abbrev Solutions := {f : Bits n → Bool // IsSolution v f}

def solutionEquiv : (Classes v → Bool) ≃ Solutions v := by
  let pull : (Classes v → Bool) → Solutions v := fun g =>
    ⟨g ∘ coset v, (solution_iff_cosets v _).mpr (fun _ _ h => congrArg g h)⟩
  apply Equiv.ofBijective pull
  constructor
  · intro g k h
    funext q
    obtain ⟨x, rfl⟩ := coset_surjective v q
    exact congrFun (congrArg Subtype.val h) x
  · intro f
    refine ⟨f.val ∘ Function.surjInv (coset_surjective v), ?_⟩
    apply Subtype.ext
    funext x
    exact (solution_iff_cosets v f.val).mp f.property _ _
      (Function.surjInv_eq (coset_surjective v) (coset v x))

theorem class_count :
    Nat.card (Classes v) = 2 ^ (n - finrank (ZMod 2) (maskSpace v)) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), class_dimension,
    Nat.card_eq_fintype_card, ZMod.card]

theorem solution_count :
    Nat.card (Solutions v) = 2 ^ (2 ^ (n - finrank (ZMod 2) (maskSpace v))) := by
  rw [← Nat.card_congr (solutionEquiv v), Nat.card_fun, class_count]
  simp

end
end BooleanUpdates
