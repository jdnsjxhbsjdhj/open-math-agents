import OMAStatements.S_mo_413119
import Mathlib

universe u

theorem OMA.solution : type_of% @OMA.S_mo_413119.main := by
  open Algebra TrivSqZeroExt in
  intro k S R _ _ _ _ _ _ _ f sq nil
  have h1 : FormallyEtale S R → nil := by
    intro _ Bt B _ _ _ _ π hπ hn
    constructor
    intro g1 g2 h
    let := (g2.comp f).toAlgebra
    ext x
    exact congr($(FormallyUnramified.ext' (R := S) (A := R) _ hn ⟨g1, fun s => congr($h.1.2 s)⟩
      ⟨g2, fun _ => rfl⟩ fun x => congr($h.1.1 x)) x)
    rintro ⟨⟨a, b⟩, hab⟩
    let := b.toAlgebra
    let := (π.comp b).toAlgebra
    let A : R →ₐ[S] B := ⟨a, fun s => congr($hab s)⟩
    let P : Bt →ₐ[S] B := ⟨π, fun _ => rfl⟩
    let L := FormallySmooth.liftOfSurjective A P hπ hn
    exact ⟨L.restrictScalars k, by ext x; exacts [FormallySmooth.liftOfSurjective_apply A P hπ hn x, L.commutes x]⟩
  have h2 : nil → sq := fun h _ _ _ _ _ _ π hπ h0 => h _ _ π hπ ⟨2, h0⟩
  have h3 : sq → FormallyEtale S R := by
    rw [FormallyEtale.iff_comp_bijective]
    intro h B _ _ I hI
    let := compHom B (algebraMap k S)
    have : IsScalarTower k S B := .of_algebraMap_eq' rfl
    have hb := h _ _ (Ideal.Quotient.mkₐ k I) Quot.mk_surjective (by simpa using hI)
    refine ⟨fun g1 g2 hg => AlgHom.restrictScalars_injective k (hb.1 (by ext x; exacts [congr($hg x), by simp [f]])), fun a => ?_⟩
    obtain ⟨g, hg⟩ := hb.2 ⟨(a.restrictScalars k, IsScalarTower.toAlgHom k S B), AlgHom.ext a.commutes⟩
    exact ⟨⟨g, fun s => congr($hg.1.2 s)⟩, by ext x; exact congr($hg.1.1 x)⟩
  exact ⟨⟨fun h => ⟨inferInstance, h.1, h.2⟩, (·.2.elim .mk)⟩, ⟨h2 ∘ h1, h3⟩, ⟨h1, h3 ∘ h2⟩,
    fun _ h => one_ne_zero congr(($((h _ k (fstHom k k k) fst_surjective (kerIdeal_sq k k)).1
      (a₁ := .id k _) (a₂ := (ofId k _).comp (fstHom k k k)) rfl) (.inr 1)).snd)⟩
