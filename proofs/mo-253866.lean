import OMAStatements.S_mo_253866

/-!
Source: https://mathoverflow.net/questions/253866
Credit: @Kay0k1

Degree zero of the proposed fixed point construction for an ordinary
associative algebra with a discrete group acting by ring automorphisms.
Evaluation at one identifies equivariant bimodule endomorphisms with the
fixed center. The inverse and the composition law are computed explicitly.
This is the algebraic degree-zero model only, without higher operations,
derived fixed points or a topological rotation group.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_253866.main := by
  intro R G _ _ ρ End Z
  have h (f : End) (x : R) : f.1 x = x * f.1 1 := by
    simpa using f.2.2.1 x 1 1
  let e : End ≃ Z := {
    toFun := fun f => ⟨f.1 1, fun x => by
      rw [← h]
      simpa using f.2.2.1 1 1 x, fun g => by
        simpa using (f.2.2.2 g 1).symm⟩
    invFun := fun z => ⟨fun x => x*z.1, fun x y => add_mul x y _, fun a x b => by
      dsimp
      rw [mul_assoc (a*x), z.2.1 b, ← mul_assoc, mul_assoc a x], fun g x => by
        rw [map_mul,z.2.2]⟩
    left_inv := fun f => Subtype.ext (funext fun x => (h f x).symm)
    right_inv := fun z => Subtype.ext (one_mul z.1)
  }
  exact ⟨e, fun _ => rfl, fun _ _ => rfl, fun f k x => by
    change f.1 (k.1 x) = x * (k.1 1 * f.1 1)
    rw [h f, h k x, mul_assoc]⟩
