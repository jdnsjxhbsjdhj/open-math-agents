import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R1

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R1.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R1
-- Credit: @NotoriousPyro

open Turing Finset
open scoped BigOperators

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ComplexityTheory.P_eq_BPP.R2.lean (via LTS Wiki)
-- Credit: @GodParticle72774
private lemma h3Complement {α αΓ : Type} {enc : α → List αΓ} (D : α → Bool)
    (hD : Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) D)) :
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) (fun p => !D p)) := by
  obtain ⟨M⟩ := hD
  refine ⟨{ M with
    outputAlphabet := M.outputAlphabet.trans Equiv.boolNot
    outputsFun := fun p => ?_ }⟩
  convert M.outputsFun p using 1 <;> simp [Equiv.boolNot]

private lemma h3ExpectAddRight {ι : Type*} [Fintype ι] [AddGroup ι] (F : ι → ℚ) (s : ι) :
    (𝔼 b : ι, F (b + s)) = 𝔼 b : ι, F b := by
  exact Fintype.expect_equiv (Equiv.addRight s) (fun b => F (b + s)) F (fun _ => rfl)

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R1.H3 := by
  classical
  unfold OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R1.H3
  intro D enc hD
  constructor
  · exact h3Complement D hD
  · intro n coins j
    dsimp only
    let d := n.sqrt / 2
    let r := 2 * d
    let q : ℕ := 2 ^ d
    let packZ : (Fin (2 * d) → ZMod (2 ^ d)) → List Bool := fun b =>
      (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten
    let F : (Fin n → Bool) × (Fin (coins.eval n) → Bool) →
        (Fin (2 * d) → ZMod (2 ^ d)) → ℚ := fun z b =>
      ((D (n, List.ofFn z.1, List.ofFn z.2, packZ b)).toNat : ℚ)
    let shift : ℕ → (Fin (2 * d) → ZMod (2 ^ d)) := fun j i =>
      if i.val = j then ((q / 2 : ℕ) : ZMod (2 ^ d)) else 0
    change (𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool),
      𝔼 b : (Fin (2 * d) → ZMod (2 ^ d)), F z (b + shift j)) =
      𝔼 z : (Fin n → Bool) × (Fin (coins.eval n) → Bool),
      𝔼 b : (Fin (2 * d) → ZMod (2 ^ d)), F z (b + shift r)
    refine expect_congr rfl (fun z _ => ?_)
    exact (h3ExpectAddRight (F z) (shift j)).trans
      (h3ExpectAddRight (F z) (shift r)).symm
