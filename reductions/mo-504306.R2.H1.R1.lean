import OMAReductions.R_mo_504306_R2
import Mathlib

-- Credit: @bigdegenenergy

/-! Bound window occupancy by finiteness for 52 fixed offsets. -/

namespace OMA.R_mo_504306_R2_H1_R1

-- Pasten, Powerful values of polynomials and a conjecture of Vojta, Theorem 2.1.
-- https://people.math.harvard.edu/~hpasten/preprints/PowJNT.pdf
-- The degree is three and the exponent is two, giving 52 fixed arguments.
def H1 : Prop :=
  ∀ z : Fin 52 → ℤ, Function.Injective z →
    {P : Cubic ℤ | P.a = 1 ∧ P.discr ≠ 0 ∧ ∀ i (p : ℕ), p.Prime →
      (p : ℤ) ∣ P.toPoly.eval (z i) → (p : ℤ) ^ 2 ∣ P.toPoly.eval (z i)}.Finite

def H2 : Prop :=
  ∀ A B c : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    ∃ P : Cubic ℤ, P.a = 1 ∧ P.discr ≠ 0 ∧
      (let x := P.b / 3
       let a := P.c - 3 * x ^ 2
       let b := P.d - x ^ 3 - a * x
       max a.natAbs b.natAbs = max A.natAbs B.natAbs) ∧
      ∀ z y : ℤ, y ^ 2 = (c + z) ^ 3 + A * (c + z) + B →
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P.toPoly.eval z → (p : ℤ) ^ 2 ∣ P.toPoly.eval z

theorem main : H1 → H2 → OMA.R_mo_504306_R2.H1 := by
  classical
  intro hfinite hshift
  refine ⟨51, by decide +kernel, ?_⟩
  intro D
  let candidates : Set (Cubic ℤ) :=
    ⋃ s : Fin 52 ↪ Fin D,
      {P | P.a = 1 ∧ P.discr ≠ 0 ∧ ∀ i (p : ℕ), p.Prime →
        (p : ℤ) ∣ P.toPoly.eval (s i).val → (p : ℤ) ^ 2 ∣ P.toPoly.eval (s i).val}
  have hcand : candidates.Finite := by
    apply Set.finite_iUnion
    intro s
    apply hfinite (fun i => (s i).val)
    intro i j hij
    apply s.injective
    apply Fin.ext
    exact Int.ofNat_inj.mp hij
  let height (P : Cubic ℤ) : ℕ :=
    let x := P.b / 3
    let a := P.c - 3 * x ^ 2
    let b := P.d - x ^ 3 - a * x
    max a.natAbs b.natAbs
  obtain ⟨M, hM⟩ := (hcand.image height).bddAbove
  refine ⟨M + 1, ?_⟩
  intro A B c hheight hdisc _ t y hy
  exact fun _ => by
    obtain ⟨P, hmonic, hsep, hmodel, hpower⟩ := hshift A B c hdisc
    have hmem : P ∈ candidates :=
      Set.mem_iUnion.mpr ⟨t.toEmbedding, hmonic, hsep, fun i => hpower _ _ (hy i).2⟩
    have hupper : height P ≤ M := hM ⟨_, hmem, rfl⟩
    change height P = max A.natAbs B.natAbs at hmodel
    omega

end OMA.R_mo_504306_R2_H1_R1
