import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1

-- Credit: @zebramaster

/-!
Proof of `HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2`.

Since `xs` is a `B`-regular sequence generating `maximalIdeal B`, the residue field `B ⧸ m` has
projective dimension `xs.length`. By induction on `IsFiniteLength`, every finite-length `B`-module
has projective dimension at most `xs.length`. Applying this to `U ⧸ (Ideal.ofList s • ⊤)` and
combining with `ModuleCat.projectiveDimension_quotient_eq_add_length_of_isWeaklyRegular` forces
`projectiveDimension U ≤ 0`, so `U` is projective and hence free over the local ring `B`.
Projecting onto a basis coordinate of the nontrivial free module `U` descends `K • ⊤ ≤ J • ⊤` to
`K ≤ J`.
-/

namespace HasseWeilH2Proof

open CategoryTheory Abelian IsLocalRing Module RingTheory.Sequence

private lemma hasProjectiveDimensionLT_of_isFiniteLength
    {B : Type} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    {d : ℕ} (hk : HasProjectiveDimensionLT (ModuleCat.of B (B ⧸ maximalIdeal B)) (d + 1)) :
    ∀ {M : Type} [AddCommGroup M] [Module B M],
      IsFiniteLength B M → HasProjectiveDimensionLT (ModuleCat.of B M) (d + 1) := by
  intro M _ _ hfl
  induction hfl with
  | @of_subsingleton M _ _ _ =>
    have hz : Limits.IsZero (ModuleCat.of B M) :=
      ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    have : HasProjectiveDimensionLT (ModuleCat.of B M) 0 := hz.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge (ModuleCat.of B M) 0 (d + 1) (Nat.zero_le _)
  | @of_simple_quotient M _ _ N hsimp _ ih =>
    let f : M →ₗ[B] M ⧸ N := N.mkQ
    let S : ShortComplex (ModuleCat.{0} B) := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer (Submodule.mkQ_surjective N)
    have hker : LinearMap.ker f = N := Submodule.ker_mkQ N
    have e1 : S.X₁ ≅ ModuleCat.of B N :=
      (LinearEquiv.ofEq (LinearMap.ker f) N hker).toModuleIso
    have h1 : HasProjectiveDimensionLT S.X₁ (d + 1) :=
      hasProjectiveDimensionLT_of_iso e1.symm (d + 1)
    obtain ⟨I, hImax, ⟨eI⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
    have hIeq : I = maximalIdeal B := IsLocalRing.eq_maximalIdeal hImax
    have e3 : S.X₃ ≅ ModuleCat.of B (B ⧸ maximalIdeal B) :=
      (eI.trans (Submodule.quotEquivOfEq I (maximalIdeal B) hIeq)).toModuleIso
    have h3 : HasProjectiveDimensionLT S.X₃ (d + 1) :=
      hasProjectiveDimensionLT_of_iso e3.symm (d + 1)
    exact hS.hasProjectiveDimensionLT_X₂ (d + 1) h1 h3

private lemma free_of_full_depth
    {B U : Type} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [AddCommGroup U] [Module B U] [Module.Finite B U] [Nontrivial U]
    (xs s : List B)
    (hxs : RingTheory.Sequence.IsRegular B xs)
    (hxs_eq : Ideal.ofList xs = maximalIdeal B)
    (hlen : s.length = xs.length)
    (hsmem : ∀ x ∈ s, x ∈ maximalIdeal B)
    (hsreg : IsWeaklyRegular U s)
    (hfl : IsFiniteLength B (U ⧸ (Ideal.ofList s • ⊤ : Submodule B U))) :
    Module.Free B U := by
  have hk_dim : projectiveDimension (ModuleCat.of B (B ⧸ maximalIdeal B)) =
      (xs.length : WithBot ℕ∞) := by
    have h1 := ModuleCat.projectiveDimension_quotient_eq_length.{0} xs hxs
    have e : ModuleCat.of B (Shrink.{0} (B ⧸ Ideal.ofList xs)) ≅
        ModuleCat.of B (B ⧸ maximalIdeal B) :=
      ((Shrink.linearEquiv B _).trans (Submodule.quotEquivOfEq _ _ hxs_eq)).toModuleIso
    rw [← projectiveDimension_eq_of_iso e]
    exact h1
  have hk_lt : HasProjectiveDimensionLT (ModuleCat.of B (B ⧸ maximalIdeal B)) (xs.length + 1) := by
    have hle : projectiveDimension (ModuleCat.of B (B ⧸ maximalIdeal B)) ≤ xs.length := by
      rw [hk_dim]
    exact (projectiveDimension_le_iff _ _).mp hle
  have hQ_lt : HasProjectiveDimensionLT
      (ModuleCat.of B (U ⧸ (Ideal.ofList s • ⊤ : Submodule B U))) (xs.length + 1) :=
    hasProjectiveDimensionLT_of_isFiniteLength hk_lt hfl
  have hQ_le : projectiveDimension (ModuleCat.of B (U ⧸ (Ideal.ofList s • ⊤ : Submodule B U))) ≤
      (xs.length : WithBot ℕ∞) :=
    (projectiveDimension_le_iff _ _).mpr hQ_lt
  have hQ_eq : projectiveDimension (ModuleCat.of B (U ⧸ (Ideal.ofList s • ⊤ : Submodule B U))) =
      projectiveDimension (ModuleCat.of B U) + (s.length : WithBot ℕ∞) :=
    ModuleCat.projectiveDimension_quotient_eq_add_length_of_isWeaklyRegular
      (ModuleCat.of B U) s hsreg hsmem
  rw [hQ_eq, hlen] at hQ_le
  have hU_le : projectiveDimension (ModuleCat.of B U) ≤ 0 := by
    have hU_le' : projectiveDimension (ModuleCat.of B U) + (xs.length : WithBot ℕ∞) ≤
        (0 : WithBot ℕ∞) + (xs.length : WithBot ℕ∞) := by
      simpa using hQ_le
    exact ENat.WithBot.add_le_add_natCast_right_iff.mp hU_le'
  have hU_lt1 : HasProjectiveDimensionLT (ModuleCat.of B U) 1 :=
    (projectiveDimension_le_iff _ 0).mp hU_le
  have hproj_cat : Projective (ModuleCat.of B U) :=
    projective_iff_hasProjectiveDimensionLT_one.mpr hU_lt1
  have : Module.Projective B U := (IsProjective.iff_projective U).mpr hproj_cat
  exact Module.free_of_flat_of_isLocalRing

theorem main :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro B U _ _ _ _ _ _ _ xs s hxs hxs_eq hlen hsmem hsreg hfl K J hKJ
  have : Module.Free B U := free_of_full_depth xs s hxs hxs_eq hlen hsmem hsreg hfl
  let b := Module.Free.chooseBasis B U
  have hne : Nonempty (Module.Free.ChooseBasisIndex B U) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : IsEmpty (Module.Free.ChooseBasisIndex B U) := hemp
    have : Subsingleton U := b.repr.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton U
  obtain ⟨i₀⟩ := hne
  intro a ha
  have hmem : a • b i₀ ∈ K • (⊤ : Submodule B U) :=
    Submodule.smul_mem_smul ha trivial
  have hmemJ : a • b i₀ ∈ J • (⊤ : Submodule B U) := hKJ hmem
  have hcoord : ∀ u ∈ J • (⊤ : Submodule B U), b.coord i₀ u ∈ J := by
    intro u hu
    refine Submodule.smul_induction_on hu ?_ ?_
    · intro r hr v _
      rw [map_smul, smul_eq_mul]
      exact J.mul_mem_right _ hr
    · intro x y hx hy
      rw [map_add]
      exact J.add_mem hx hy
  have hval := hcoord (a • b i₀) hmemJ
  simpa [map_smul, Basis.coord_apply, Basis.repr_self] using hval

end HasseWeilH2Proof

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 :=
  HasseWeilH2Proof.main
