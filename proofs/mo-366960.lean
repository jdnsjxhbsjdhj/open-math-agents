import OMAStatements.S_mo_366960
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366960.main := by
  open TrivSqZeroExt Polynomial in
  refine ⟨fun K _ => by simp [TrivSqZeroExt.ext_iff], fun K R _ _ _ p => ⟨⟨
    fun φ => ⟨sndHom K K ∘ₗ φ.1.toLinearMap, fun a b => by simp [φ.2, mul_comm]⟩,
    fun D => ⟨⟨⟨⟨⟨fun r => inl (p r) + inr (D.1 r), ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩,
    fun φ => Subtype.ext <| by ext <;> simp [φ.2], fun _ => Subtype.ext <| by ext; simp⟩⟩,
    fun K _ a => ⟨⟨fun φ => (φ.1 X).snd,
    fun v => ⟨aeval (inl a + inr v), fun r => by rw [← fstHom_apply K, ← aeval_algHom_apply]; simp⟩,
    fun φ => Subtype.ext <| by ext <;> simp [φ.2], fun _ => by simp⟩⟩⟩
  all_goals have := D.2 1 1; simp_all [TrivSqZeroExt.ext_iff, D.2, Algebra.algebraMap_eq_smul_one, mul_comm]
