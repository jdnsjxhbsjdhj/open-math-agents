import OMAStatements.S_mo_344370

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
