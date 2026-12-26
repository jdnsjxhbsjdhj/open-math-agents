import OMAReductions.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

-- Credit: @bigdegenenergy
open OMA.S_mo_106971 CategoryTheory
open scoped Topology unitInterval Simplicial Classical

namespace OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1

noncomputable section

/-- Every locally trivial continuous map has relative cube homotopy lifting. -/
def H1 : Prop :=
  ∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)),
    (∀ b : B, ∃ (V : Set B) (_ : IsOpen V) (_ : b ∈ V) (Z : Type) (_ : TopologicalSpace Z)
      (e : {e : E // p e ∈ V} ≃ₜ V × Z), ∀ x, (e x).1.val = p x.val) →
    ∀ (n : ℕ) (g : C(I^Fin n, E)) (h : C(I × (I^Fin n), B)),
      (∀ t, h (0, t) = p (g t)) →
      (∀ s t, t ∈ Cube.boundary (Fin n) → h (s, t) = p (g t)) →
      ∃ l : C(I × (I^Fin n), E),
        (∀ t, l (0, t) = g t) ∧
        (∀ s t, t ∈ Cube.boundary (Fin n) → l (s, t) = g t) ∧
        (∀ s t, p (l (s, t)) = h (s, t))

/-- Subcomplex realizations are closed embeddings, preimages match on realizations, and every compact subset lies in a finite subcomplex. -/
def H2 : Prop :=
  let rel (S : SSet.{0}) (a b : Σ k : ℕ, Σ _ : S _⦋k⦌, Delta k) : Prop :=
    ∃ (m k : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌) (u : S _⦋k⦌) (t : Delta m),
      a = ⟨m, S.map f.op u, t⟩ ∧ b = ⟨k, u, stdSimplex.map f.toOrderHom t⟩
  let realMap {A B : SSet.{0}} (φ : A ⟶ B) : C(Quot (rel A), Quot (rel B)) :=
    ⟨Quot.map (fun c => ⟨c.1, φ.app _ c.2.1, c.2.2⟩) (by
      rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
      exact ⟨m, k, f, φ.app _ u, t,
        congrArg (fun x => (⟨m, x, t⟩ : Σ k, Σ _ : B _⦋k⦌, Delta k))
          (ConcreteCategory.congr_hom (φ.naturality f.op) u), rfl⟩),
      continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
        change Continuous fun t : Delta k => (⟨k, φ.app _ u, t⟩ : Σ k, Σ _ : B _⦋k⦌, Delta k)
        exact continuous_sigmaMk.comp (continuous_sigmaMk (i := φ.app _ u)))⟩
  (∀ (S : SSet.{0}) (A : S.Subcomplex), Topology.IsClosedEmbedding (realMap A.ι)) ∧
  (∀ (M B : SSet.{0}) (q : M ⟶ B) (A : B.Subcomplex) (z : Quot (rel M)),
    realMap q z ∈ Set.range (realMap A.ι) →
    z ∈ Set.range (realMap (A.preimage q).ι)) ∧
  (∀ (B : SSet.{0}) (K : Set (Quot (rel B))), IsCompact K →
    ∃ A : B.Subcomplex, A.toSSet.Finite ∧ K ⊆ Set.range (realMap A.ι))

/-- The geometric realization of a simplex-wise trivial map over a finite simplicial set is locally trivial. -/
def H3 : Prop :=
  let rel (S : SSet.{0}) (a b : Σ k : ℕ, Σ _ : S _⦋k⦌, Delta k) : Prop :=
    ∃ (m k : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌) (u : S _⦋k⦌) (t : Delta m),
      a = ⟨m, S.map f.op u, t⟩ ∧ b = ⟨k, u, stdSimplex.map f.toOrderHom t⟩
  let realMap {A B : SSet.{0}} (φ : A ⟶ B) : C(Quot (rel A), Quot (rel B)) :=
    ⟨Quot.map (fun c => ⟨c.1, φ.app _ c.2.1, c.2.2⟩) (by
      rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
      exact ⟨m, k, f, φ.app _ u, t,
        congrArg (fun x => (⟨m, x, t⟩ : Σ k, Σ _ : B _⦋k⦌, Delta k))
          (ConcreteCategory.congr_hom (φ.naturality f.op) u), rfl⟩),
      continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
        change Continuous fun t : Delta k => (⟨k, φ.app _ u, t⟩ : Σ k, Σ _ : B _⦋k⦌, Delta k)
        exact continuous_sigmaMk.comp (continuous_sigmaMk (i := φ.app _ u)))⟩
  ∀ (M B : SSet.{0}) [B.Finite] (q : M ⟶ B),
    (∀ (k : ℕ) (s : Δ[k] ⟶ B),
      ∃ (F : SSet.{0}) (e : CategoryTheory.Limits.pullback q s ≅ Δ[k] ⨯ F),
        e.hom ≫ CategoryTheory.Limits.prod.fst = CategoryTheory.Limits.pullback.snd q s) →
    ∀ b : Quot (rel B),
      ∃ (V : Set (Quot (rel B))) (_ : IsOpen V) (_ : b ∈ V)
        (Z : Type) (_ : TopologicalSpace Z)
        (e : {e : Quot (rel M) // realMap q e ∈ V} ≃ₜ V × Z),
        ∀ x, (e x).1.val = realMap q x.val

theorem main : H1 → H2 → H3 → OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3
  dsimp only at h1 h2 h3 ⊢
  obtain ⟨hEmb, hPre, hComp⟩ := h2
  intro M B q hq n g h hg0 hgbd
  let rel (S : SSet.{0}) (a b : Σ k : ℕ, Σ _ : S _⦋k⦌, Delta k) : Prop :=
    ∃ (m k : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌) (u : S _⦋k⦌) (t : Delta m),
      a = ⟨m, S.map f.op u, t⟩ ∧ b = ⟨k, u, stdSimplex.map f.toOrderHom t⟩
  let realMap {X Y : SSet.{0}} (φ : X ⟶ Y) : C(Quot (rel X), Quot (rel Y)) :=
    ⟨Quot.map (fun c => ⟨c.1, φ.app _ c.2.1, c.2.2⟩) (by
      rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
      exact ⟨m, k, f, φ.app _ u, t,
        congrArg (fun x => (⟨m, x, t⟩ : Σ k, Σ _ : Y _⦋k⦌, Delta k))
          (ConcreteCategory.congr_hom (φ.naturality f.op) u), rfl⟩),
      continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
        change Continuous fun t : Delta k => (⟨k, φ.app _ u, t⟩ : Σ k, Σ _ : Y _⦋k⦌, Delta k)
        exact continuous_sigmaMk.comp (continuous_sigmaMk (i := φ.app _ u)))⟩
  obtain ⟨A, hAfin, hKsub⟩ := hComp B (Set.range h) (isCompact_range h.continuous)
  let MA : M.Subcomplex := A.preimage q
  let qA : (MA : SSet.{0}) ⟶ (A : SSet.{0}) :=
    { app := fun m => TypeCat.ofHom fun x => ⟨q.app m x.val, x.property⟩
      naturality := fun m₁ m₂ f => by
        ext ⟨x, hx⟩
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (q.naturality f) x }
  have hcomm_sq : qA ≫ A.ι = MA.ι ≫ q := by
    ext m ⟨x, hx⟩; rfl
  have hcomm_real : ∀ z : Quot (rel MA), realMap A.ι (realMap qA z) = realMap q (realMap MA.ι z) := by
    intro z
    refine Quot.inductionOn z fun ⟨k, x, t⟩ => rfl
  have hqA : ∀ (k : ℕ) (s : Δ[k] ⟶ (A : SSet.{0})),
      ∃ (F : SSet.{0}) (e : Limits.pullback qA s ≅ Δ[k] ⨯ F),
        e.hom ≫ Limits.prod.fst = Limits.pullback.snd qA s := by
    intro k s
    obtain ⟨F, e, he⟩ := hq k (s ≫ A.ι)
    let toPB : Limits.pullback qA s ⟶ Limits.pullback q (s ≫ A.ι) :=
      Limits.pullback.lift (Limits.pullback.fst qA s ≫ MA.ι) (Limits.pullback.snd qA s) (by
        rw [Category.assoc, ← hcomm_sq, ← Category.assoc, Limits.pullback.condition, Category.assoc])
    have hcond_app : ∀ (m : SimplexCategoryᵒᵖ) (u : (Limits.pullback q (s ≫ A.ι)).obj m),
        q.app m ((Limits.pullback.fst q (s ≫ A.ι)).app m u) =
          (s.app m ((Limits.pullback.snd q (s ≫ A.ι)).app m u)).val := fun m u => by
      have hc := ConcreteCategory.congr_hom
        (congrArg (fun f : Limits.pullback q (s ≫ A.ι) ⟶ B => f.app m)
          (Limits.pullback.condition (f := q) (g := s ≫ A.ι))) u
      exact hc
    let toMA : Limits.pullback q (s ≫ A.ι) ⟶ (MA : SSet.{0}) :=
      { app := fun m => TypeCat.ofHom fun u => ⟨(Limits.pullback.fst q (s ≫ A.ι)).app m u, by
          change q.app m ((Limits.pullback.fst q (s ≫ A.ι)).app m u) ∈ A.obj m
          rw [hcond_app m u]
          exact (s.app m ((Limits.pullback.snd q (s ≫ A.ι)).app m u)).property⟩
        naturality := fun m₁ m₂ f => by
          ext u
          apply Subtype.ext
          exact ConcreteCategory.congr_hom ((Limits.pullback.fst q (s ≫ A.ι)).naturality f) u }
    let fromPB : Limits.pullback q (s ≫ A.ι) ⟶ Limits.pullback qA s :=
      Limits.pullback.lift toMA (Limits.pullback.snd q (s ≫ A.ι)) (by
        ext m u
        apply Subtype.ext
        exact hcond_app m u)
    have htoMA_ι : toMA ≫ MA.ι = Limits.pullback.fst q (s ≫ A.ι) := by ext m u; rfl
    let isoPB : Limits.pullback qA s ≅ Limits.pullback q (s ≫ A.ι) :=
      { hom := toPB
        inv := fromPB
        hom_inv_id := by
          apply Limits.pullback.hom_ext
          · dsimp only [toPB, fromPB]
            rw [Category.assoc, Category.id_comp, Limits.pullback.lift_fst]
            apply (cancel_mono MA.ι).mp
            rw [Category.assoc, htoMA_ι, Limits.pullback.lift_fst]
          · dsimp only [toPB, fromPB]
            rw [Category.assoc, Category.id_comp, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
        inv_hom_id := by
          apply Limits.pullback.hom_ext
          · dsimp only [toPB, fromPB]
            rw [Category.assoc, Category.id_comp, Limits.pullback.lift_fst, ← Category.assoc,
              Limits.pullback.lift_fst, htoMA_ι]
          · dsimp only [toPB, fromPB]
            rw [Category.assoc, Category.id_comp, Limits.pullback.lift_snd, Limits.pullback.lift_snd] }
    refine ⟨F, isoPB.trans e, ?_⟩
    simp only [Iso.trans_hom, Category.assoc, he, isoPB, toPB, Limits.pullback.lift_snd]
  have htriv : ∀ b : Quot (rel A),
      ∃ (V : Set (Quot (rel A))) (_ : IsOpen V) (_ : b ∈ V)
        (Z : Type) (_ : TopologicalSpace Z)
        (e : {e : Quot (rel MA) // realMap qA e ∈ V} ≃ₜ V × Z),
        ∀ x, (e x).1.val = realMap qA x.val :=
    @h3 MA A hAfin qA hqA
  -- Lift h to hA : C(I × I^Fin n, Quot (rel A))
  have hh_mem : ∀ x : I × (I^Fin n), h x ∈ Set.range (realMap A.ι) := fun x => hKsub ⟨x, rfl⟩
  let hA_fun : I × (I^Fin n) → Quot (rel A) := fun x => (hh_mem x).choose
  have hhA_spec : ∀ x, realMap A.ι (hA_fun x) = h x := fun x => (hh_mem x).choose_spec
  have hA_cont : Continuous hA_fun := by
    rw [(hEmb B A).isInducing.continuous_iff]
    have heq : (realMap A.ι ∘ hA_fun) = h := funext hhA_spec
    rw [heq]; exact h.continuous
  let hA : C(I × (I^Fin n), Quot (rel A)) := ⟨hA_fun, hA_cont⟩
  -- Lift g to gA : C(I^Fin n, Quot (rel MA))
  have hg_mem : ∀ t : I^Fin n, g t ∈ Set.range (realMap MA.ι) := fun t =>
    hPre M B q A (g t) ((hg0 t).symm ▸ hh_mem (0, t))
  let gA_fun : (I^Fin n) → Quot (rel MA) := fun t => (hg_mem t).choose
  have hgA_spec : ∀ t, realMap MA.ι (gA_fun t) = g t := fun t => (hg_mem t).choose_spec
  have gA_cont : Continuous gA_fun := by
    rw [(hEmb M MA).isInducing.continuous_iff]
    have heq : (realMap MA.ι ∘ gA_fun) = g := funext hgA_spec
    rw [heq]; exact g.continuous
  let gA : C(I^Fin n, Quot (rel MA)) := ⟨gA_fun, gA_cont⟩
  have hA0 : ∀ t, hA (0, t) = realMap qA (gA t) := fun t =>
    (hEmb B A).injective ((hhA_spec (0, t)).trans ((hg0 t).trans
      ((congrArg (realMap q) (hgA_spec t).symm).trans (hcomm_real (gA t)).symm)))
  have hAbd : ∀ s t, t ∈ Cube.boundary (Fin n) → hA (s, t) = realMap qA (gA t) := fun s t ht =>
    (hEmb B A).injective ((hhA_spec (s, t)).trans ((hgbd s t ht).trans
      ((congrArg (realMap q) (hgA_spec t).symm).trans (hcomm_real (gA t)).symm)))
  obtain ⟨lA, hlA0, hlAbd, hlAq⟩ := h1 (Quot (rel MA)) (Quot (rel A)) (realMap qA) htriv n gA hA hA0 hAbd
  let l : C(I × (I^Fin n), Quot (rel M)) := (realMap MA.ι).comp lA
  refine ⟨l, ?_, ?_, ?_⟩
  · intro t
    change realMap MA.ι (lA (0, t)) = g t
    rw [hlA0 t]
    exact hgA_spec t
  · intro s t ht
    change realMap MA.ι (lA (s, t)) = g t
    rw [hlAbd s t ht]
    exact hgA_spec t
  · intro s t
    change realMap q (realMap MA.ι (lA (s, t))) = h (s, t)
    rw [← hcomm_real, hlAq s t]
    exact hhA_spec (s, t)

end

end OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
