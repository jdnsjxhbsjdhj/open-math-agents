import Mathlib

/-!
# What the smooth singular simplicial set of a diffeological space remembers

Source: https://mathoverflow.net/questions/369418

The question asks what the path infinity-groupoid of a smooth space X, presented by the smooth singular
simplicial set `Sing X`, models, and expects it to be the same thing as the smooth infinity-stack given
by X. Main compares the two constructions for arbitrary diffeological spaces.

1. `Sing` turns smooth homotopies into simplicial homotopies, so it only sees smooth homotopy type.
2. For all m and n, `Sing (ℝ^m)` and `Sing (ℝ^n)` are homotopy equivalent simplicial sets.
3. The stack of X, the presheaf of plots on the category of Cartesian spaces and smooth maps, remembers X
   completely: smooth maps X → Y are the same as maps of presheaves of plots.
4. For m ≠ n the presheaves of plots of ℝ^m and ℝ^n are not isomorphic.

So the expected identification of `Sing X` with the stack of X fails already for ℝ and ℝ^2: `Sing X` is a
homotopical shadow of X, while the smooth structure is carried by the stack.

The stack of a diffeological space takes values in sets, so for it equivalence means isomorphism. The
theorem does not treat model structures on diffeological spaces, a Quillen equivalence, or the thin path
n-groupoids, and does not prove that `Sing X` is a Kan complex.
-/

namespace OMA.S_mo_369418

open CategoryTheory Diffeology ContDiff

/-- The Cartesian space `ℝ^n`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The extended `n`-simplex: the affine hyperplane `x_0 + ... + x_n = 1`. -/
def ESimplex (n : ℕ) : Type := {x : Fin (n + 1) → ℝ // ∑ i, x i = 1}

/-- The affine map of extended simplices that sends the vertex `i` to the vertex `φ i`. -/
def ESimplex.push {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) (x : ESimplex m) : ESimplex n :=
  ⟨fun j => ∑ i, if φ i = j then x.1 i else 0, by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact x.2⟩

/-- Smooth `n`-simplices of `X`: maps on the extended simplex, with its subspace diffeology, that send
plots to plots. -/
def SmoothSimplex (X : Type) [DiffeologicalSpace X] (n : ℕ) : Type :=
  {σ : ESimplex n → X // ∀ (m : ℕ) (f : E m → ESimplex n),
    ContDiff ℝ ∞ (fun z => (f z).1) → IsPlot (σ ∘ f)}

/-- The smooth singular simplicial set of a diffeological space. -/
def Sing (X : Type) [DiffeologicalSpace X] : SSet.{0} where
  obj Δ := SmoothSimplex X Δ.unop.len
  map φ := ↾fun σ => ⟨fun x => σ.1 (x.push φ.unop.toOrderHom),
    fun m f hf => σ.2 m (fun z => (f z).push φ.unop.toOrderHom) (by
      refine contDiff_pi.2 fun j => ?_
      change ContDiff ℝ ∞ (fun z => ∑ i, if φ.unop.toOrderHom i = j then (f z).1 i else 0)
      refine ContDiff.sum fun i _ => ?_
      by_cases h : φ.unop.toOrderHom i = j
      · simp only [h, if_true]; exact contDiff_pi.1 hf i
      · simp only [h, if_false]; exact contDiff_const)⟩
  map_id Δ := by
    ext σ
    refine Subtype.ext (funext fun x => congrArg σ.1 (Subtype.ext (funext fun j => ?_)))
    change (∑ i, if i = j then x.1 i else 0) = x.1 j
    simp
  map_comp φ ψ := by
    ext σ
    refine Subtype.ext (funext fun x => congrArg σ.1 (Subtype.ext (funext fun j => ?_)))
    change (∑ i, if φ.unop.toOrderHom (ψ.unop.toOrderHom i) = j then x.1 i else 0) =
      ∑ l, if φ.unop.toOrderHom l = j then ∑ i, (if ψ.unop.toOrderHom i = l then x.1 i else 0) else 0
    simp only [← Finset.sum_filter]
    rw [Finset.sum_comm' (t' := Finset.univ.filter fun i => φ.unop.toOrderHom (ψ.unop.toOrderHom i) = j)
      (s' := fun i => {ψ.unop.toOrderHom i}) (by
        intro l i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h2 ▸ h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1 ▸ h2, h1.symm⟩)]
    simp

/-- The map of smooth singular simplicial sets induced by a smooth map. -/
def Sing.map {X Y : Type} [DiffeologicalSpace X] [DiffeologicalSpace Y] (f : X → Y) (hf : DSmooth f) :
    Sing X ⟶ Sing Y where
  app Δ := ↾fun σ => ⟨fun x => f (σ.1 x), fun m g hg => hf m _ (σ.2 m g hg)⟩

/-- `f` and `g` are smoothly homotopic: there is a map `X × ℝ → Y`, smooth for the product diffeology,
that restricts to `f` at time `0` and to `g` at time `1`. -/
def SmoothlyHomotopic {X Y : Type} [DiffeologicalSpace X] [DiffeologicalSpace Y] (f g : X → Y) : Prop :=
  ∃ H : X → ℝ → Y,
    (∀ (n : ℕ) (p : E n → X) (t : E n → ℝ), IsPlot p → ContDiff ℝ ∞ t → IsPlot fun z => H (p z) (t z)) ∧
    (∀ x, H x 0 = f x) ∧ ∀ x, H x 1 = g x

/-- The category of Cartesian spaces `ℝ^n` and smooth maps. -/
structure CartSp where
  dim : ℕ

instance : Category CartSp where
  Hom U V := {f : E U.dim → E V.dim // ContDiff ℝ ∞ f}
  id U := ⟨fun z => z, contDiff_id⟩
  comp f g := ⟨fun z => g.1 (f.1 z), g.2.comp f.2⟩

/-- The smooth stack given by `X`: the presheaf of plots of `X` on Cartesian spaces. -/
def plots (X : Type) [DiffeologicalSpace X] : CartSpᵒᵖ ⥤ Type where
  obj U := {p : E U.unop.dim → X // IsPlot p}
  map f := ↾fun p => ⟨fun z => p.1 (f.unop.1 z), isPlot_reparam p.2 f.unop.2⟩

/-- The map of presheaves of plots induced by a smooth map. -/
def plots.map {X Y : Type} [DiffeologicalSpace X] [DiffeologicalSpace Y] (f : X → Y) (hf : DSmooth f) :
    plots X ⟶ plots Y where
  app U := ↾fun p => ⟨fun z => f (p.1 z), hf _ _ p.2⟩

theorem main :
    (∀ (X Y : Type) [DiffeologicalSpace X] [DiffeologicalSpace Y] (f g : X → Y) (hf : DSmooth f)
      (hg : DSmooth g), SmoothlyHomotopic f g → Nonempty (SSet.Homotopy (Sing.map f hf) (Sing.map g hg))) ∧
    (∀ m n : ℕ, ∃ (a : Sing (E m) ⟶ Sing (E n)) (b : Sing (E n) ⟶ Sing (E m)),
      Nonempty (SSet.Homotopy (a ≫ b) (𝟙 _)) ∧ Nonempty (SSet.Homotopy (b ≫ a) (𝟙 _))) ∧
    (∀ (X Y : Type) [DiffeologicalSpace X] [DiffeologicalSpace Y],
      Function.Bijective fun f : {f : X → Y // DSmooth f} => plots.map f.1 f.2) ∧
    ∀ m n : ℕ, m ≠ n → IsEmpty (plots (E m) ≅ plots (E n)) := by
  sorry

end OMA.S_mo_369418
