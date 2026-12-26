import OMAStatements.S_mo_272800

open OMA.S_mo_272800

namespace OMA.P272800

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {𝒜 : Set (H →L[ℂ] H)}

/-- The eigenspace of a bounded operator. -/
def Eig (A : H →L[ℂ] H) (μ : ℂ) : Submodule ℂ H := Module.End.eigenspace (A : H →ₗ[ℂ] H) μ

theorem mem_Eig {A : H →L[ℂ] H} {μ : ℂ} {x : H} : x ∈ Eig A μ ↔ A x = μ • x :=
  Module.End.mem_eigenspace_iff

theorem inv_sInf (S : Set (Submodule ℂ H)) (h : ∀ K ∈ S, Inv 𝒜 K) : Inv 𝒜 (sInf S) := by
  refine ⟨?_, fun T hT x hx => ?_⟩
  · rw [Submodule.coe_sInf]
    exact isClosed_biInter fun K hK => (h K hK).1
  · rw [Submodule.mem_sInf] at hx ⊢
    exact fun K hK => (h K hK).2 T hT x (hx K hK)

theorem inv_orth (hadj : ∀ T ∈ 𝒜, ContinuousLinearMap.adjoint T ∈ 𝒜) (K : Submodule ℂ H)
    (hK : Inv 𝒜 K) : Inv 𝒜 Kᗮ := by
  refine ⟨Submodule.isClosed_orthogonal K, fun T hT y hy => ?_⟩
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact (Submodule.mem_orthogonal K y).1 hy _ (hK.2 _ (hadj T hT) u hu)

theorem orth_self {K : Submodule ℂ H} {x : H} (h1 : x ∈ K) (h2 : x ∈ Kᗮ) : x = 0 :=
  inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal h1 h2)

theorem core (hadj : ∀ T ∈ 𝒜, ContinuousLinearMap.adjoint T ∈ 𝒜) (A : H →L[ℂ] H) (hA : A ∈ 𝒜) (μ : ℂ)
    (hfin : FiniteDimensional ℂ (Eig A μ)) :
    ∀ n : ℕ, ∀ W : Submodule ℂ H, Inv 𝒜 W → W ⊓ Eig A μ ≠ ⊥ → Module.finrank ℂ ↥(W ⊓ Eig A μ) ≤ n →
      ∃ K, Irred 𝒜 K ∧ K ≤ W := by
  haveI := hfin
  intro n
  induction n with
  | zero =>
    intro W _ hne hfr
    exact absurd (Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hfr)) hne
  | succ n ih =>
    intro W hW hne hfr
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hvW : v ∈ W := hv.1
    have hvE : A v = μ • v := mem_Eig.1 hv.2
    have hU : Inv 𝒜 (sInf {K | Inv 𝒜 K ∧ v ∈ K}) := inv_sInf _ fun K hK => hK.1
    have hvU : v ∈ sInf {K | Inv 𝒜 K ∧ v ∈ K} := Submodule.mem_sInf.2 fun K hK => hK.2
    have hUmin : ∀ K, Inv 𝒜 K → v ∈ K → sInf {K | Inv 𝒜 K ∧ v ∈ K} ≤ K := fun K h1 h2 => sInf_le ⟨h1, h2⟩
    have hUW : sInf {K | Inv 𝒜 K ∧ v ∈ K} ≤ W := hUmin W hW hvW
    by_cases hirr : ∀ K', Inv 𝒜 K' → K' ≤ sInf {K | Inv 𝒜 K ∧ v ∈ K} →
        K' = ⊥ ∨ K' = sInf {K | Inv 𝒜 K ∧ v ∈ K}
    · refine ⟨_, ⟨hU, ?_, hirr⟩, hUW⟩
      intro h
      rw [h] at hvU
      exact hv0 ((Submodule.mem_bot ℂ).1 hvU)
    · push_neg at hirr
      obtain ⟨K, hK, hKU, hKbot, hKne⟩ := hirr
      haveI : CompleteSpace K := hK.1.completeSpace_coe
      obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) v
      have hKo : Inv 𝒜 Kᗮ := inv_orth hadj K hK
      have hv2U : v2 ∈ sInf {K | Inv 𝒜 K ∧ v ∈ K} := by
        have e : v2 = v - v1 := by rw [hv12, add_sub_cancel_left]
        rw [e]
        exact Submodule.sub_mem _ hvU (hKU hv1)
      have ha : A v1 - μ • v1 ∈ K := K.sub_mem (hK.2 A hA v1 hv1) (K.smul_mem μ hv1)
      have hb : A v2 - μ • v2 ∈ Kᗮ := Kᗮ.sub_mem (hKo.2 A hA v2 hv2) (Kᗮ.smul_mem μ hv2)
      have hab : (A v1 - μ • v1) + (A v2 - μ • v2) = 0 := by
        have h := hvE
        rw [hv12, map_add, smul_add] at h
        rw [← sub_eq_zero] at h
        rw [← h]
        abel
      have ha0 : A v1 - μ • v1 = 0 := by
        apply orth_self ha
        rw [eq_neg_of_add_eq_zero_left hab]
        exact Kᗮ.neg_mem hb
      have hb0 : A v2 - μ • v2 = 0 := by
        rw [ha0, zero_add] at hab
        exact hab
      have hv1E : v1 ∈ Eig A μ := mem_Eig.2 (sub_eq_zero.1 ha0)
      have hv2E : v2 ∈ Eig A μ := mem_Eig.2 (sub_eq_zero.1 hb0)
      by_cases h1 : v1 = 0
      · exfalso
        have hvKo : v ∈ Kᗮ := by rw [hv12, h1, zero_add]; exact hv2
        have hle : K ≤ Kᗮ := hKU.trans (hUmin Kᗮ hKo hvKo)
        apply hKbot
        rw [Submodule.eq_bot_iff]
        exact fun x hx => orth_self hx (hle hx)
      · have h2 : v2 ≠ 0 := by
          intro h2
          apply hKne
          have hvK : v ∈ K := by rw [hv12, h2, add_zero]; exact hv1
          exact le_antisymm hKU (hUmin K hK hvK)
        have hne' : K ⊓ Eig A μ ≠ ⊥ := by
          intro h
          have hmem : v1 ∈ K ⊓ Eig A μ := ⟨hv1, hv1E⟩
          rw [h] at hmem
          exact h1 ((Submodule.mem_bot ℂ).1 hmem)
        have hlt : K ⊓ Eig A μ < W ⊓ Eig A μ := by
          rw [SetLike.lt_iff_le_and_exists]
          refine ⟨inf_le_inf_right _ (hKU.trans hUW), v2, ⟨hUW hv2U, hv2E⟩, ?_⟩
          intro hmem
          exact h2 (orth_self hmem.1 hv2)
        have hfr' : Module.finrank ℂ ↥(K ⊓ Eig A μ) ≤ n := by
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega
        obtain ⟨K0, hK0, hK0K⟩ := ih K hK hne' hfr'
        exact ⟨K0, hK0, hK0K.trans (hKU.trans hUW)⟩

theorem part1 (hcomp : ∀ T ∈ 𝒜, IsCompactOperator T)
    (hadj : ∀ T ∈ 𝒜, ContinuousLinearMap.adjoint T ∈ 𝒜) (hmul : ∀ T ∈ 𝒜, ∀ T' ∈ 𝒜, T * T' ∈ 𝒜)
    (hnd : ∀ x : H, x ≠ 0 → ∃ T ∈ 𝒜, T x ≠ 0) (W : Submodule ℂ H) (hW : Inv 𝒜 W) (hW0 : W ≠ ⊥) :
    ∃ K, Irred 𝒜 K ∧ K ≤ W := by
  obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  obtain ⟨T, hT, hTx⟩ := hnd x hx0
  have hA : ContinuousLinearMap.adjoint T * T ∈ 𝒜 := hmul _ (hadj T hT) _ hT
  have hAsym : ((ContinuousLinearMap.adjoint T * T : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := by
    intro y z
    show inner ℂ (ContinuousLinearMap.adjoint T (T y)) z = inner ℂ y (ContinuousLinearMap.adjoint T (T z))
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hAx : (ContinuousLinearMap.adjoint T * T) x ≠ 0 := by
    intro h
    apply hTx
    have h2 : inner ℂ (ContinuousLinearMap.adjoint T (T x)) x = 0 := by
      have h3 : ContinuousLinearMap.adjoint T (T x) = 0 := h
      rw [h3, inner_zero_left]
    rw [ContinuousLinearMap.adjoint_inner_left] at h2
    exact inner_self_eq_zero.1 h2
  have hWinv : ∀ v ∈ W, (ContinuousLinearMap.adjoint T * T) v ∈ W := hW.2 _ hA
  haveI : CompleteSpace W := hW.1.completeSpace_coe
  have hSc : IsCompactOperator ((ContinuousLinearMap.adjoint T * T).restrict hWinv) :=
    (hcomp _ hA).restrict' hWinv
  have hSs : ((ContinuousLinearMap.adjoint T * T).restrict hWinv).IsSymmetric :=
    hAsym.restrict_invariant hWinv
  have hS0 : (ContinuousLinearMap.adjoint T * T).restrict hWinv ≠ 0 := by
    intro h
    apply hAx
    have h2 : ((((ContinuousLinearMap.adjoint T * T).restrict hWinv) ⟨x, hxW⟩ : W) : H) = 0 := by
      rw [h]
      rfl
    exact h2
  have hex := (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hSc hSs).not.2 hS0
  push_neg at hex
  obtain ⟨μ, hμ, hμ0⟩ := hex
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  have hw1 : ((ContinuousLinearMap.adjoint T * T).restrict hWinv) w = μ • w :=
    Module.End.mem_eigenspace_iff.1 hw.1
  have hw2 : (ContinuousLinearMap.adjoint T * T) (w : H) = μ • (w : H) := congrArg Subtype.val hw1
  have hfin : FiniteDimensional ℂ (Eig (ContinuousLinearMap.adjoint T * T) μ) :=
    ContinuousLinearMap.finite_dimensional_eigenspace (hcomp _ hA) μ hμ0
  have hne : W ⊓ Eig (ContinuousLinearMap.adjoint T * T) μ ≠ ⊥ := by
    intro h
    have hmem : (w : H) ∈ W ⊓ Eig (ContinuousLinearMap.adjoint T * T) μ := ⟨w.2, mem_Eig.2 hw2⟩
    rw [h] at hmem
    exact hw.2 (Subtype.ext ((Submodule.mem_bot ℂ).1 hmem))
  exact core hadj _ hA μ hfin _ W hW hne le_rfl

theorem part2 (hadj : ∀ T ∈ 𝒜, ContinuousLinearMap.adjoint T ∈ 𝒜)
    (h1 : ∀ W : Submodule ℂ H, Inv 𝒜 W → W ≠ ⊥ → ∃ K, Irred 𝒜 K ∧ K ≤ W) :
    ∃ F : Set (Submodule ℂ H), (∀ K ∈ F, Irred 𝒜 K) ∧
      (∀ K ∈ F, ∀ K' ∈ F, K ≠ K' → ∀ x ∈ K, ∀ y ∈ K', inner ℂ x y = 0) ∧
      (∀ v : H, (∀ K ∈ F, ∀ x ∈ K, inner ℂ x v = 0) → v = 0) := by
  obtain ⟨m, hm⟩ := zorn_subset {F : Set (Submodule ℂ H) | (∀ K ∈ F, Irred 𝒜 K) ∧
      (∀ K ∈ F, ∀ K' ∈ F, K ≠ K' → ∀ x ∈ K, ∀ y ∈ K', inner ℂ x y = 0)} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro K ⟨F, hF, hK⟩
      exact (hc hF).1 K hK
    · rintro K ⟨F, hF, hK⟩ K' ⟨F', hF', hK'⟩ hne
      rcases hchain.total hF hF' with h | h
      · exact (hc hF').2 K (h hK) K' hK' hne
      · exact (hc hF).2 K hK K' (h hK') hne)
  have hmP := hm.prop
  refine ⟨m, hmP.1, hmP.2, ?_⟩
  intro v hv
  by_contra hv0
  have hWinv : Inv 𝒜 (sInf ((fun K : Submodule ℂ H => Kᗮ) '' m)) := by
    apply inv_sInf
    rintro _ ⟨K, hK, rfl⟩
    exact inv_orth hadj K (hmP.1 K hK).1
  have hWle : ∀ K ∈ m, sInf ((fun K : Submodule ℂ H => Kᗮ) '' m) ≤ Kᗮ :=
    fun K hK => sInf_le ⟨K, hK, rfl⟩
  have hvW : v ∈ sInf ((fun K : Submodule ℂ H => Kᗮ) '' m) := by
    rw [Submodule.mem_sInf]
    rintro _ ⟨K, hK, rfl⟩
    rw [Submodule.mem_orthogonal]
    exact hv K hK
  have hW0 : sInf ((fun K : Submodule ℂ H => Kᗮ) '' m) ≠ ⊥ := by
    intro h
    rw [h] at hvW
    exact hv0 ((Submodule.mem_bot ℂ).1 hvW)
  obtain ⟨K0, hK0, hK0W⟩ := h1 _ hWinv hW0
  have hnot : K0 ∉ m := by
    intro hmem
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0.2.1
    exact hx0 (orth_self hx (hWle K0 hmem (hK0W hx)))
  have hins : insert K0 m ∈ {F : Set (Submodule ℂ H) | (∀ K ∈ F, Irred 𝒜 K) ∧
      (∀ K ∈ F, ∀ K' ∈ F, K ≠ K' → ∀ x ∈ K, ∀ y ∈ K', inner ℂ x y = 0)} := by
    refine ⟨?_, ?_⟩
    · rintro K (rfl | hK)
      · exact hK0
      · exact hmP.1 K hK
    · rintro K (rfl | hK) K' (rfl | hK') hne x hx y hy
      · exact absurd rfl hne
      · exact inner_eq_zero_symm.1
          (Submodule.inner_right_of_mem_orthogonal hy (hWle K' hK' (hK0W hx)))
      · exact Submodule.inner_right_of_mem_orthogonal hx (hWle K hK (hK0W hy))
      · exact hmP.2 K hK K' hK' hne x hx y hy
  have heq := hm.eq_of_subset hins (Set.subset_insert K0 m)
  apply hnot
  rw [heq]
  exact Set.mem_insert K0 m

end OMA.P272800

theorem OMA.solution : type_of% @OMA.S_mo_272800.main := by
  intro H _ _ _ 𝒜 hcomp hadj hmul hnd
  have h1 := OMA.P272800.part1 hcomp hadj hmul hnd
  exact ⟨h1, OMA.P272800.part2 hadj h1⟩
