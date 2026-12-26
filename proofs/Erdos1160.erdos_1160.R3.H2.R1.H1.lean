import OMAReductions.R_Erdos1160_erdos_1160_R3_H2_R1

open CategoryTheory

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R3_H2_R1.H1 := by
  classical
  intro k _
  let n := 2 ^ (k + 1)
  let q := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0})
  let S := q '' {G : FiniteGrp.{0} | Nat.card G = n}
  have reps : ∀ x : S, ∃ G : FiniteGrp.{0}, Nat.card G = n ∧ q G = x.val :=
    fun x => x.property
  choose G hG hq using reps
  let e (x : S) : G x ≃ Fin n := Finite.equivFinOfCardEq (hG x)
  let table (x : S) (i j : Fin n) := e x ((e x).symm i * (e x).symm j)
  change Finite S
  apply Finite.of_injective table
  intro x y h
  have mul : ∀ a b : G x, (e y).symm (e x (a * b)) =
      (e y).symm (e x a) * (e y).symm (e x b) := by
    intro a b
    apply (e y).injective
    simpa [table] using congrFun (congrFun h (e x a)) (e x b)
  let m : (G x).toGrp ≃* (G y).toGrp :=
    { (e x).trans (e y).symm with map_mul' := mul }
  apply Subtype.ext
  rw [← hq x, ← hq y]
  apply Quotient.sound
  exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) (X := G x) (Y := G y)
    (MulEquiv.toGrpIso m)⟩
