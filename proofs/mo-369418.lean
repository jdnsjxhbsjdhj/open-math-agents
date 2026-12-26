import OMAStatements.S_mo_369418
import Mathlib

namespace OMA_Helpers

open OMA.S_mo_369418 CategoryTheory Diffeology ContDiff MonoidalCategory Simplicial

/-- The time coordinate on an extended simplex given by a vertex map to `{0,1}`. -/
noncomputable def time {n : ℕ} (a : Fin (n + 1) → Fin 2) (x : ESimplex n) : ℝ :=
  ∑ i, x.1 i * ((a i : ℕ) : ℝ)

lemma time_push {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) (a : Fin (n + 1) → Fin 2)
    (x : ESimplex m) : time a (x.push φ) = time (fun i => a (φ i)) x := by
  unfold time ESimplex.push
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ite_mul]

lemma time_smooth {m n : ℕ} (a : Fin (n + 1) → Fin 2) (f : E m → ESimplex n)
    (hf : ContDiff ℝ ∞ (fun z => (f z).1)) : ContDiff ℝ ∞ (fun z => time a (f z)) := by
  unfold time
  exact ContDiff.sum fun i _ => (contDiff_pi.1 hf i).mul contDiff_const

/-- The vertex map of a simplex of the standard interval. -/
def vtx {Δ : SimplexCategoryᵒᵖ} (a : (Δ[1] : SSet.{0}).obj Δ) (i : Fin (Δ.unop.len + 1)) : Fin 2 :=
  (SSet.stdSimplex.objEquiv a).toOrderHom i

lemma vtx_map {Δ Δ' : SimplexCategoryᵒᵖ} (φ : Δ ⟶ Δ') (a : (Δ[1] : SSet.{0}).obj Δ) :
    vtx ((Δ[1] : SSet.{0}).map φ a) = fun i => vtx a (φ.unop.toOrderHom i) := rfl

noncomputable def hmap {X Y : Type} [DiffeologicalSpace X] [DiffeologicalSpace Y] (H : X → ℝ → Y)
    (hH : ∀ (n : ℕ) (p : E n → X) (t : E n → ℝ), IsPlot p → ContDiff ℝ ∞ t →
      IsPlot fun z => H (p z) (t z)) : Sing X ⊗ Δ[1] ⟶ Sing Y where
  app Δ := ↾fun s => ⟨fun x => H (s.1.1 x) (time (vtx s.2) x),
    fun m f hf => hH m _ _ (s.1.2 m f hf) (time_smooth _ f hf)⟩
  naturality Δ Δ' φ := by
    ext s
    refine Subtype.ext (funext fun x => ?_)
    exact congrArg (H (s.1.1 (x.push φ.unop.toOrderHom)))
      (time_push φ.unop.toOrderHom (vtx s.2) x).symm

theorem part1 {X Y : Type} [DiffeologicalSpace X] [DiffeologicalSpace Y] (f g : X → Y)
    (hf : DSmooth f) (hg : DSmooth g) (h : SmoothlyHomotopic f g) :
    Nonempty (SSet.Homotopy (Sing.map f hf) (Sing.map g hg)) := by
  obtain ⟨H, hH, h0, h1⟩ := h
  refine ⟨{ h := hmap H hH, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · ext Δ s
    refine Subtype.ext (funext fun x => ?_)
    refine Eq.trans (congrArg (H (s.1 x)) ?_) (h0 _)
    change (∑ i, x.1 i * (((0 : Fin 2) : ℕ) : ℝ)) = 0
    simp
  · ext Δ s
    refine Subtype.ext (funext fun x => ?_)
    refine Eq.trans (congrArg (H (s.1 x)) ?_) (h1 _)
    change (∑ i, x.1 i * (((1 : Fin 2) : ℕ) : ℝ)) = 1
    simpa using x.2
  · ext _ ⟨⟨_, ⟨⟩⟩, _⟩

theorem contr (n : ℕ) : SmoothlyHomotopic (fun _ : E n => (0 : E n)) (fun x => x) :=
  ⟨fun x t => t • x, fun _ _ _ hp ht => (ht.smul hp.contDiff).isPlot, by simp, by simp⟩

theorem rec_eq {X Y : Type} [DiffeologicalSpace X] [DiffeologicalSpace Y]
    (η : plots X ⟶ plots Y) : ∃ f : X → Y, ∃ hf : DSmooth f, plots.map f hf = η := by
  let f : X → Y := fun x => (η.app (Opposite.op ⟨0⟩) ⟨fun _ => x, isPlot_const⟩).1 0
  have key : ∀ (U : CartSpᵒᵖ) (p : (plots X).obj U) (z : E U.unop.dim),
      (η.app U p).1 z = f (p.1 z) := by
    intro U p z
    let c : (⟨0⟩ : CartSp) ⟶ U.unop := ⟨fun _ => z, contDiff_const⟩
    have h := ConcreteCategory.congr_hom (η.naturality c.op) p
    exact (congrFun (congrArg Subtype.val h) (0 : E 0)).symm
  have hf : DSmooth f := by
    intro n p hp
    have h := (η.app (Opposite.op ⟨n⟩) ⟨p, hp⟩).2
    have e : (η.app (Opposite.op ⟨n⟩) ⟨p, hp⟩).1 = f ∘ p :=
      funext fun z => key (Opposite.op ⟨n⟩) ⟨p, hp⟩ z
    rw [e] at h
    exact h
  refine ⟨f, hf, ?_⟩
  ext U p
  exact Subtype.ext (funext fun z => (key U p z).symm)

theorem map_inj {X Y : Type} [DiffeologicalSpace X] [DiffeologicalSpace Y] {f g : X → Y}
    {hf : DSmooth f} {hg : DSmooth g} (h : plots.map f hf = plots.map g hg) : f = g := by
  funext x
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⟨0⟩))
    (⟨fun _ => x, isPlot_const⟩ : {p : E 0 → X // IsPlot p})
  exact congrFun (congrArg Subtype.val h1) (0 : E 0)

theorem dim_le {m n : ℕ} (e : plots (E m) ≅ plots (E n)) : m ≤ n := by
  obtain ⟨f, hf, h1⟩ := rec_eq e.hom
  obtain ⟨g, hg, h2⟩ := rec_eq e.inv
  have h3 : (fun x => g (f x)) = fun x => x := by
    refine map_inj (hf := hg.comp hf) (hg := dSmooth_id') ?_
    have h4 := e.hom_inv_id
    rw [← h1, ← h2] at h4
    exact h4
  have df : DifferentiableAt ℝ f 0 := (hf.contDiff.differentiable (by simp)) 0
  have dg : DifferentiableAt ℝ g (f 0) := (hg.contDiff.differentiable (by simp)) _
  have h5 := dg.hasFDerivAt.comp (0 : E m) df.hasFDerivAt
  have h6 : (fderiv ℝ g (f 0)).comp (fderiv ℝ f 0) = ContinuousLinearMap.id ℝ (E m) := by
    refine h5.unique ?_
    change HasFDerivAt (fun x => g (f x)) _ _
    rw [h3]
    exact hasFDerivAt_id _
  have h7 : Function.Injective (fderiv ℝ f 0).toLinearMap :=
    Function.LeftInverse.injective (g := fderiv ℝ g (f 0)) fun v => DFunLike.congr_fun h6 v
  simpa using LinearMap.finrank_le_finrank_of_injective h7

end OMA_Helpers

open OMA.S_mo_369418 CategoryTheory Diffeology OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_369418.main := by
  refine ⟨fun X Y _ _ f g hf hg h => part1 f g hf hg h, fun m n => ?_, fun X Y _ _ => ⟨?_, ?_⟩,
    fun m n hmn => ⟨fun e => hmn (le_antisymm (dim_le e) (dim_le e.symm))⟩⟩
  · exact ⟨Sing.map (fun _ => 0) dSmooth_const, Sing.map (fun _ => 0) dSmooth_const,
      part1 _ _ dSmooth_const dSmooth_id' (contr m), part1 _ _ dSmooth_const dSmooth_id' (contr n)⟩
  · intro f g h
    exact Subtype.ext (map_inj h)
  · intro η
    obtain ⟨f, hf, h⟩ := rec_eq η
    exact ⟨⟨f, hf⟩, h⟩
