import OMAStatements.S_mo_413582
import Mathlib

namespace OMA_Helpers

open OMA.S_mo_413582

theorem mem_mk {K V : Type} [Field K] [AddCommGroup V] [Module K V] (v : V) (hv : v ≠ 0) :
    v ∈ (Projectivization.mk K v hv).submodule := by
  rw [Projectivization.submodule_mk]
  exact Submodule.mem_span_singleton_self v

theorem eq_mk {K V : Type} [Field K] [AddCommGroup V] [Module K V] (v : V) (hv : v ≠ 0)
    (L : Projectivization K V) (h : v ∈ L.submodule) : L = Projectivization.mk K v hv := by
  induction L using Projectivization.ind with
  | h w hw =>
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at h
    exact ((Projectivization.mk_eq_mk_iff' K v w hv hw).2 h).symm

theorem scalar_iff {K V : Type} [Field K] [AddCommGroup V] [Module K V] (g : V →ₗ[K] V) :
    (∀ p : Taut K V, g p.1.2 ∈ p.1.1.submodule) ↔ ∃ a : K, g = a • LinearMap.id := by
  constructor
  · intro h
    refine LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := g) fun v => ?_
    rw [LinearIndependent.pair_iff]
    intro hli
    by_cases hv : v = 0
    · exact one_ne_zero (hli 1 0 (by simp [hv])).1
    · have h1 := h ⟨(Projectivization.mk K v hv, v), mem_mk v hv⟩
      rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at h1
      obtain ⟨a, ha⟩ := h1
      have h2 := (hli a (-1) (by rw [ha]; simp)).2
      exact one_ne_zero (neg_eq_zero.1 h2)
  · rintro ⟨a, rfl⟩ p
    exact p.1.1.submodule.smul_mem a p.2

theorem id_iff {K V : Type} [Field K] [AddCommGroup V] [Module K V] (g : V →ₗ[K] V) :
    (∀ p : Taut K V, g p.1.2 = p.1.2) ↔ g = LinearMap.id := by
  constructor
  · intro h
    ext v
    by_cases hv : v = 0
    · simp [hv]
    · exact h ⟨(Projectivization.mk K v hv, v), mem_mk v hv⟩
  · rintro rfl p
    rfl

section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

open Classical in
noncomputable def down (h : Taut ℂ V → ℝ) (v : V) : ℝ :=
  if hv : v = 0 then 0 else h ⟨(Projectivization.mk ℂ v hv, v), mem_mk v hv⟩

theorem down_eq (h : Taut ℂ V → ℝ)
    (H : ∀ (p q : Taut ℂ V) (c : ℂ), q.1.1 = p.1.1 → q.1.2 = c • p.1.2 →
      h q = ‖c‖ ^ 2 * h p) (p : Taut ℂ V) : down h p.1.2 = h p := by
  obtain ⟨⟨L, v⟩, hp⟩ := p
  by_cases hv : v = 0
  · have := H ⟨(L, v), hp⟩ ⟨(L, v), hp⟩ 0 rfl (by simp [hv])
    rw [this]
    simp [down, hv]
  · obtain rfl := eq_mk v hv L hp
    simp [down, hv]

theorem down_smul (h : Taut ℂ V → ℝ)
    (H : ∀ (p q : Taut ℂ V) (c : ℂ), q.1.1 = p.1.1 → q.1.2 = c • p.1.2 →
      h q = ‖c‖ ^ 2 * h p) (c : ℂ) (v : V) : down h (c • v) = ‖c‖ ^ 2 * down h v := by
  by_cases hv : v = 0
  · simp [down, hv]
  · have h1 := down_eq h H ⟨(Projectivization.mk ℂ v hv, v), mem_mk v hv⟩
    have h2 := down_eq h H ⟨(Projectivization.mk ℂ v hv, c • v),
      Submodule.smul_mem _ c (mem_mk v hv)⟩
    dsimp only at h1 h2
    rw [h1, h2]
    exact H _ _ c rfl rfl

end

theorem basis_part (A : Type) [CommRing A] [Nontrivial A] (f : Polynomial A) (hf : f.Monic) :
    ∃ b : Module.Basis (Fin f.natDegree) A (AdjoinRoot f),
      (∀ i, b i = AdjoinRoot.root f ^ (i : ℕ)) ∧
      (Algebra.leftMulMatrix b (AdjoinRoot.root f)).charpoly = f := by
  refine ⟨(AdjoinRoot.powerBasis' hf).basis, fun i => (AdjoinRoot.powerBasis' hf).basis_eq_pow i, ?_⟩
  generalize (AdjoinRoot.powerBasis' hf).basis = b
  change Module.Basis (Fin f.natDegree) A (AdjoinRoot f) at b
  change (Algebra.leftMulMatrix b (AdjoinRoot.root f)).charpoly = f
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le hf (Matrix.charpoly_monic _) ?_ ?_
  · rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    apply Algebra.leftMulMatrix_injective b
    rw [← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_413582.main := by
  refine ⟨fun K V _ _ _ v hv => ⟨Projectivization.mk K v hv, mem_mk v hv, fun L hL => eq_mk v hv L hL⟩,
    fun K V _ _ _ g => ⟨scalar_iff g, id_iff g⟩, fun V _ _ => ?_, fun A _ _ f hf => basis_part A f hf⟩
  refine ⟨⟨fun h => ⟨down h.1, down_smul h.1 h.2⟩,
    fun F => ⟨fun p => F.1 p.1.2, fun p q c _ h2 => by dsimp only; rw [h2, F.2]⟩,
    fun h => ?_, fun F => ?_⟩, fun h p => down_eq h.1 h.2 p⟩
  · exact Subtype.ext (funext fun p => down_eq h.1 h.2 p)
  · refine Subtype.ext (funext fun v => ?_)
    by_cases hv : v = 0
    · have h0 : F.1 0 = 0 := by simpa using F.2 0 0
      subst hv
      simp [down, h0]
    · simp [down, hv]
