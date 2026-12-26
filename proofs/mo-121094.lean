import OMAStatements.S_mo_121094
import Mathlib

section
open OMA.S_mo_121094

theorem OMA.solution : type_of% @OMA.S_mo_121094.main := by
  intro k _
  have h2 (M : Matrix (Fin 2) (Fin 2) k) : M * nilN k = nilN k * M ↔ ∃ a b, M = toep k a b :=
    ⟨(⟨M 0 0, M 1 0, ·⟩) ∘ ?_ ∘ fun h => And.intro (congr_fun₂ h 0 0) (congr_fun₂ h 1 0), ?_⟩
  have hu (a b : k) : IsUnit (toep k a b) ↔ a ≠ 0 := ?_
  have hS : IsUnit (toep k 1 1).transpose := ?_
  -- φ (a, b) = toep a (a * b) is built as a hom into GL and cut down to the centralizer of nilN.
  refine ⟨?_, h2, hu, ⟨.codRestrict (.mk' (fun p : kˣ × Multiplicative k =>
      ((hu p.1 (p.1 * p.2.toAdd)).2 p.1.ne_zero).unit) fun _ _ => ?_) _ fun _ => (h2 _).2 ⟨_, _, rfl⟩,
      ⟨fun _ _ => ?_, fun ⟨g, hg⟩ => ?S⟩, fun _ _ => rfl⟩, ⟨_, hS, ?_⟩,
      mt (· hS.unit ((hu 1 1).2 one_ne_zero).unit) ?_, ?_, ?_⟩
  case S =>
    obtain ⟨a, b, e⟩ := (h2 g).1 hg
    have := (hu a b).1 (e ▸ g.isUnit)
    exact ⟨(.mk0 a this, .ofAdd (a⁻¹ * b)),
      Subtype.ext <| Units.ext <| e ▸ congr_arg (toep k a) (mul_inv_cancel_left₀ this b)⟩
  -- every remaining goal is an entrywise 2×2 computation
  all_goals simp +contextual [← Matrix.ext_iff, funext_iff, Fin.forall_fin_two, Subtype.ext_iff,
    Prod.ext_iff, Units.ext_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, nilN, toep, diagT,
    Matrix.mul_apply] <;> ring

end
