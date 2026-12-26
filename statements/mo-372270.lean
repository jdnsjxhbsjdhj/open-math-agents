import Mathlib

/-!
# Bimodule Ext for Dynkin path algebras

Source: https://mathoverflow.net/questions/372270
Credit: @kent

Let `A = kQ` be the path algebra of a Dynkin quiver `Q` over a field `k`, and let
`B = Aᵐᵒᵖ ⊗[k] A` be the enveloping algebra of `A`. For a `B`-module `M` with
`g_M := grade(M) := inf {i ≥ 0 | Ext_B^i(M, B) ≠ 0}`, define `W(M) := D Ext_B^{g_M}(M, B)`,
where `D = Hom_k(-, k)` is `k`-linear duality and `Ext_B^i(M, B)` carries its canonical right
`B`-module structure via right multiplication on the second argument `B`, making `W(M)` a left
`B`-module again.

The source asks two questions for the iterates `W^i(A)`:
1. Do there always exist `l, m` with `m ≥ 1` such that `W^l(A) ≅ W^{l+m}(A)`?
2. Is it even true that `W^1(A) ≅ W^m(A)` for some `m ≥ 2`?

Conventions:
* `DynkinType` enumerates the simply-laced connected Dynkin diagrams `A_n` (`n ≥ 1`),
  `D_n` (`n ≥ 4`), `E_6`, `E_7`, `E_8`, and `DynkinQuiver` equips a diagram with an arbitrary
  orientation of its edges.
* `PathAlgebra k Q` is the `k`-algebra spanned by all directed paths in `Q`, with path
  concatenation multiplication (an algebra isomorphic to `k Qᵒᵖ`, which is equally a Dynkin path
  algebra of the same diagram).
* `bimodA k Q` is `A` viewed as a left `B`-module via `(aᵒᵖ ⊗ b) • x = b * x * a`.
* `Ext` is Mathlib's `CategoryTheory.Abelian.Ext` in `ModuleCat.{0} B`.
* `main` states the conjunction of both questions asked in the source.
-/

open scoped TensorProduct
open CategoryTheory

namespace OMA.S_mo_372270

/-- The connected simply-laced Dynkin diagrams `A_n` (`n ≥ 1`), `D_n` (`n ≥ 4`), `E_6`, `E_7`, `E_8`. -/
inductive DynkinType where
  | A (n : ℕ) (hn : 1 ≤ n)
  | D (n : ℕ) (hn : 4 ≤ n)
  | E6
  | E7
  | E8

/-- Number of vertices of a Dynkin diagram. -/
abbrev DynkinType.vertexCount : DynkinType → ℕ
  | .A n _ => n
  | .D n _ => n
  | .E6 => 6
  | .E7 => 7
  | .E8 => 8

/-- Canonical undirected edge list of a Dynkin diagram. -/
def DynkinType.edges : (T : DynkinType) → List (Fin T.vertexCount × Fin T.vertexCount)
  | .A n _ =>
    (List.range (n - 1)).attach.map fun ⟨i, hi⟩ =>
      have h1 : i < n := by
        have := List.mem_range.mp hi; omega
      have h2 : i + 1 < n := by
        have := List.mem_range.mp hi; omega
      (⟨i, h1⟩, ⟨i + 1, h2⟩)
  | .D n hn =>
    (⟨0, by dsimp [DynkinType.vertexCount]; omega⟩, ⟨2, by dsimp [DynkinType.vertexCount]; omega⟩) ::
    (⟨1, by dsimp [DynkinType.vertexCount]; omega⟩, ⟨2, by dsimp [DynkinType.vertexCount]; omega⟩) ::
    ((List.range (n - 3)).attach.map fun ⟨i, hi⟩ =>
      have h1 : i + 2 < n := by
        have := List.mem_range.mp hi; omega
      have h2 : i + 3 < n := by
        have := List.mem_range.mp hi; omega
      (⟨i + 2, h1⟩, ⟨i + 3, h2⟩))
  | .E6 => [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]
  | .E7 => [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (2, 6)]
  | .E8 => [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 7)]

/-- A Dynkin quiver: a Dynkin diagram together with an orientation of each edge. -/
structure DynkinQuiver where
  diagram : DynkinType
  orient : Fin diagram.edges.length → Bool

/-- The directed endpoints of edge `i` in a Dynkin quiver. -/
def DynkinQuiver.edgeEndpoints (Q : DynkinQuiver) (i : Fin Q.diagram.edges.length) :
    Fin Q.diagram.vertexCount × Fin Q.diagram.vertexCount :=
  let e := Q.diagram.edges[i]
  if Q.orient i then e else (e.2, e.1)

/-- Vertex type of a Dynkin quiver, carrying its `Quiver` instance. -/
def DynkinQuiver.Vertex (Q : DynkinQuiver) : Type := Fin Q.diagram.vertexCount

instance (Q : DynkinQuiver) : Fintype (DynkinQuiver.Vertex Q) :=
  inferInstanceAs (Fintype (Fin Q.diagram.vertexCount))

instance (Q : DynkinQuiver) : DecidableEq (DynkinQuiver.Vertex Q) :=
  inferInstanceAs (DecidableEq (Fin Q.diagram.vertexCount))

instance (Q : DynkinQuiver) : Quiver.{0} (DynkinQuiver.Vertex Q) where
  Hom u v := { i : Fin Q.diagram.edges.length // Q.edgeEndpoints i = (u, v) }

/-- Basis of all directed paths in `Q`. -/
abbrev PathBasis (Q : DynkinQuiver) : Type :=
  Σ u v : DynkinQuiver.Vertex Q, Quiver.Path u v

/-- Transport the source vertex of a quiver path along an equality. -/
def castPathStart {V : Type} [Quiver V] {a a' b : V} (h : a = a') (p : Quiver.Path a' b) :
    Quiver.Path a b :=
  h ▸ p

/-- Concatenation of two paths if their endpoints match. -/
def mulPath {Q : DynkinQuiver} (x y : PathBasis Q) : Option (PathBasis Q) :=
  if h : x.2.1 = y.1 then
    some ⟨x.1, y.2.1, x.2.2.comp (castPathStart h y.2.2)⟩
  else
    none

/-- The path algebra `kQ` as finitely supported functions on directed paths in `Q`. -/
structure PathAlgebra (k : Type) [Field k] (Q : DynkinQuiver) : Type where
  toFinsupp : PathBasis Q →₀ k

namespace PathAlgebra

variable {k : Type} [Field k] {Q : DynkinQuiver}

/-- Construct an element of `PathAlgebra k Q` from a single path and scalar. -/
noncomputable def single (x : PathBasis Q) (c : k) : PathAlgebra k Q :=
  ⟨Finsupp.single x c⟩

noncomputable instance : Zero (PathAlgebra k Q) := ⟨⟨0⟩⟩

noncomputable instance : Add (PathAlgebra k Q) := ⟨fun f g => ⟨f.toFinsupp + g.toFinsupp⟩⟩

noncomputable instance : Neg (PathAlgebra k Q) := ⟨fun f => ⟨-f.toFinsupp⟩⟩

noncomputable instance : Sub (PathAlgebra k Q) := ⟨fun f g => ⟨f.toFinsupp - g.toFinsupp⟩⟩

noncomputable instance : SMul k (PathAlgebra k Q) := ⟨fun c f => ⟨c • f.toFinsupp⟩⟩

noncomputable instance : AddCommGroup (PathAlgebra k Q) where
  add_assoc a b c := congrArg PathAlgebra.mk (add_assoc a.toFinsupp b.toFinsupp c.toFinsupp)
  zero_add a := congrArg PathAlgebra.mk (zero_add a.toFinsupp)
  add_zero a := congrArg PathAlgebra.mk (add_zero a.toFinsupp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := congrArg PathAlgebra.mk (sub_eq_add_neg a.toFinsupp b.toFinsupp)
  neg_add_cancel a := congrArg PathAlgebra.mk (neg_add_cancel a.toFinsupp)
  add_comm a b := congrArg PathAlgebra.mk (add_comm a.toFinsupp b.toFinsupp)

noncomputable instance : Module k (PathAlgebra k Q) where
  one_smul a := congrArg PathAlgebra.mk (one_smul k a.toFinsupp)
  mul_smul r s a := congrArg PathAlgebra.mk (mul_smul r s a.toFinsupp)
  smul_zero r := congrArg PathAlgebra.mk (smul_zero r)
  smul_add r a b := congrArg PathAlgebra.mk (smul_add r a.toFinsupp b.toFinsupp)
  add_smul r s a := congrArg PathAlgebra.mk (add_smul r s a.toFinsupp)
  zero_smul a := congrArg PathAlgebra.mk (zero_smul k a.toFinsupp)

/-- Bilinear path multiplication on a pair of basis paths. -/
noncomputable def mulAux (x y : PathBasis Q) (c₁ c₂ : k) : PathBasis Q →₀ k :=
  match mulPath x y with
  | some z => Finsupp.single z (c₁ * c₂)
  | none => 0

noncomputable instance : Mul (PathAlgebra k Q) where
  mul f g := ⟨f.toFinsupp.sum fun x c₁ => g.toFinsupp.sum fun y c₂ => mulAux x y c₁ c₂⟩

noncomputable instance : One (PathAlgebra k Q) where
  one := ⟨∑ v : DynkinQuiver.Vertex Q, Finsupp.single (⟨v, v, Quiver.Path.nil⟩ : PathBasis Q) (1 : k)⟩

noncomputable instance : Ring (PathAlgebra k Q) := by
  have ext_mk : ∀ {a b : PathAlgebra k Q}, a.toFinsupp = b.toFinsupp → a = b := by
    rintro ⟨a⟩ ⟨b⟩ h; exact congrArg PathAlgebra.mk h
  have mulAux_zero_left : ∀ (x y : PathBasis Q) (c₂ : k), mulAux x y 0 c₂ = 0 := by
    intro x y c₂; unfold mulAux; cases mulPath x y <;> simp
  have mulAux_zero_right : ∀ (x y : PathBasis Q) (c₁ : k), mulAux x y c₁ 0 = 0 := by
    intro x y c₁; unfold mulAux; cases mulPath x y <;> simp
  have mulAux_add_left : ∀ (x y : PathBasis Q) (a b c : k),
      mulAux x y (a + b) c = mulAux x y a c + mulAux x y b c := by
    intro x y a b c; unfold mulAux; cases mulPath x y <;> simp [add_mul, Finsupp.single_add]
  have mulAux_add_right : ∀ (x y : PathBasis Q) (a b c : k),
      mulAux x y a (b + c) = mulAux x y a b + mulAux x y a c := by
    intro x y a b c; unfold mulAux; cases mulPath x y <;> simp [mul_add, Finsupp.single_add]
  have mul_toFinsupp : ∀ f g : PathAlgebra k Q,
      (f * g).toFinsupp = f.toFinsupp.sum fun x c₁ => g.toFinsupp.sum fun y c₂ => mulAux x y c₁ c₂ :=
    fun _ _ => rfl
  have zero_mul' : ∀ f : PathAlgebra k Q, 0 * f = 0 := by
    intro f; apply ext_mk; simp [mul_toFinsupp, show (0 : PathAlgebra k Q).toFinsupp = 0 from rfl]
  have mul_zero' : ∀ f : PathAlgebra k Q, f * 0 = 0 := by
    intro f; apply ext_mk; simp [mul_toFinsupp, show (0 : PathAlgebra k Q).toFinsupp = 0 from rfl]
  have left_distrib' : ∀ f g h : PathAlgebra k Q, f * (g + h) = f * g + f * h := by
    intro f g h; apply ext_mk
    change (f * (g + h)).toFinsupp = (f * g).toFinsupp + (f * h).toFinsupp
    simp only [mul_toFinsupp]
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun x _ => ?_
    exact Finsupp.sum_add_index' (fun y => mulAux_zero_right x y _)
      (fun y a b => mulAux_add_right x y _ a b)
  have right_distrib' : ∀ f g h : PathAlgebra k Q, (f + g) * h = f * h + g * h := by
    intro f g h; apply ext_mk
    change ((f + g) * h).toFinsupp = (f * h).toFinsupp + (g * h).toFinsupp
    simp only [mul_toFinsupp]
    refine Finsupp.sum_add_index' ?_ ?_
    · intro x; simp [mulAux_zero_left]
    · intro x a b
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun y _ => mulAux_add_left x y a b _
  have single_mul_single : ∀ (x y : PathBasis Q) (c₁ c₂ : k),
      (single x c₁ : PathAlgebra k Q) * single y c₂ = ⟨mulAux x y c₁ c₂⟩ := by
    intro x y c₁ c₂; apply ext_mk
    rw [mul_toFinsupp]
    change (Finsupp.single x c₁).sum (fun x' c₁' => (Finsupp.single y c₂).sum fun y' c₂' =>
      mulAux x' y' c₁' c₂') = mulAux x y c₁ c₂
    rw [Finsupp.sum_single_index (by simp [mulAux_zero_left])]
    rw [Finsupp.sum_single_index]
    exact mulAux_zero_right x y c₁
  have mulPath_assoc : ∀ x y z : PathBasis Q,
      (mulPath x y).bind (fun xy => mulPath xy z) =
      (mulPath y z).bind (fun yz => mulPath x yz) := by
    rintro ⟨a, b, p⟩ ⟨c, d, q⟩ ⟨e, f, r⟩
    by_cases h1 : b = c <;> by_cases h2 : d = e
    · subst h1; subst h2
      simp [mulPath, castPathStart, Quiver.Path.comp_assoc]
    · subst h1; simp [mulPath, h2]
    · subst h2; simp [mulPath, h1]
    · simp [mulPath, h1, h2]
  have ind : ∀ (P : PathAlgebra k Q → Prop), P 0 →
      (∀ f g, P f → P g → P (f + g)) →
      (∀ x c, P (single x c)) → ∀ f, P f := by
    intro P h0 hadd hsingle ⟨f⟩
    induction f using Finsupp.induction_linear with
    | zero => exact h0
    | add f₁ f₂ ih₁ ih₂ => exact hadd ⟨f₁⟩ ⟨f₂⟩ ih₁ ih₂
    | single x c => exact hsingle x c
  have mul_assoc' : ∀ f g h : PathAlgebra k Q, f * g * h = f * (g * h) := by
    intro f
    refine ind (fun f => ∀ g h, f * g * h = f * (g * h)) ?_ ?_ ?_ f
    · intro g h; simp [zero_mul']
    · intro f₁ f₂ ih₁ ih₂ g h; simp [right_distrib', ih₁, ih₂]
    · intro x a g
      refine ind (fun g => ∀ h, single x a * g * h = single x a * (g * h)) ?_ ?_ ?_ g
      · intro h; simp [zero_mul', mul_zero']
      · intro g₁ g₂ ih₁ ih₂ h; simp [left_distrib', right_distrib', ih₁, ih₂]
      · intro y b h
        refine ind (fun h => single x a * single y b * h = single x a * (single y b * h)) ?_ ?_ ?_ h
        · simp [mul_zero']
        · intro h₁ h₂ ih₁ ih₂; simp [left_distrib', ih₁, ih₂]
        · intro z c
          rw [single_mul_single, single_mul_single]
          have hassoc := mulPath_assoc x y z
          unfold mulAux
          cases hxy : mulPath x y <;> cases hyz : mulPath y z
          · simp [show (⟨0⟩ : PathAlgebra k Q) = 0 from rfl, zero_mul', mul_zero']
          · simp only [hxy, hyz, Option.bind_none, Option.bind_some] at hassoc
            rw [show (⟨0⟩ : PathAlgebra k Q) = 0 from rfl, zero_mul']
            change (0 : PathAlgebra k Q) = single x a * single _ (b * c)
            rw [single_mul_single, mulAux, ← hassoc]; rfl
          · simp only [hxy, hyz, Option.bind_none, Option.bind_some] at hassoc
            rw [show (⟨0⟩ : PathAlgebra k Q) = 0 from rfl, mul_zero']
            change single _ (a * b) * single z c = 0
            rw [single_mul_single, mulAux, hassoc]; rfl
          · simp only [hxy, hyz, Option.bind_some] at hassoc
            change single _ (a * b) * single z c = single x a * single _ (b * c)
            rw [single_mul_single, single_mul_single]
            apply ext_mk
            simp only [mulAux, hassoc, mul_assoc]
  have one_eq_sum : (1 : PathAlgebra k Q) =
      ∑ v : DynkinQuiver.Vertex Q, single ⟨v, v, Quiver.Path.nil⟩ (1 : k) := by
    apply ext_mk
    change (∑ v : DynkinQuiver.Vertex Q, Finsupp.single (⟨v, v, Quiver.Path.nil⟩ : PathBasis Q) (1 : k)) =
      (∑ v : DynkinQuiver.Vertex Q, single ⟨v, v, Quiver.Path.nil⟩ (1 : k)).toFinsupp
    generalize (Finset.univ : Finset (DynkinQuiver.Vertex Q)) = s
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons v s hv ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ih]; rfl
  have one_mul' : ∀ f : PathAlgebra k Q, 1 * f = f := by
    refine ind (fun f => 1 * f = f) (mul_zero' 1) (fun f₁ f₂ h₁ h₂ => by rw [left_distrib', h₁, h₂]) ?_
    rintro ⟨u, v, p⟩ a
    rw [one_eq_sum]
    have hsum : ∀ s : Finset (DynkinQuiver.Vertex Q),
        (∑ w ∈ s, single (⟨w, w, Quiver.Path.nil⟩ : PathBasis Q) (1 : k)) * single ⟨u, v, p⟩ a =
        ∑ w ∈ s, single (⟨w, w, Quiver.Path.nil⟩ : PathBasis Q) (1 : k) * single ⟨u, v, p⟩ a := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [zero_mul']
      | cons w s hw ih => rw [Finset.sum_cons, right_distrib', ih, Finset.sum_cons]
    rw [hsum, Finset.sum_eq_single u]
    · rw [single_mul_single, mulAux]
      apply ext_mk
      simp [mulPath, castPathStart, single]
    · intro w _ hwu
      rw [single_mul_single, mulAux]
      apply ext_mk
      simp [mulPath, hwu]; rfl
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  have mul_one' : ∀ f : PathAlgebra k Q, f * 1 = f := by
    refine ind (fun f => f * 1 = f) (zero_mul' 1) (fun f₁ f₂ h₁ h₂ => by rw [right_distrib', h₁, h₂]) ?_
    rintro ⟨u, v, p⟩ a
    rw [one_eq_sum]
    have hsum : ∀ s : Finset (DynkinQuiver.Vertex Q),
        single ⟨u, v, p⟩ a * (∑ w ∈ s, single (⟨w, w, Quiver.Path.nil⟩ : PathBasis Q) (1 : k)) =
        ∑ w ∈ s, single ⟨u, v, p⟩ a * single (⟨w, w, Quiver.Path.nil⟩ : PathBasis Q) (1 : k) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [mul_zero']
      | cons w s hw ih => rw [Finset.sum_cons, left_distrib', ih, Finset.sum_cons]
    rw [hsum, Finset.sum_eq_single v]
    · rw [single_mul_single, mulAux]
      apply ext_mk
      simp [mulPath, castPathStart, single]
    · intro w _ hwv
      rw [single_mul_single, mulAux]
      apply ext_mk
      simp [mulPath, hwv.symm]; rfl
    · intro hv; exact (hv (Finset.mem_univ v)).elim
  exact
    { mul_assoc := mul_assoc'
      one_mul := one_mul'
      mul_one := mul_one'
      left_distrib := left_distrib'
      right_distrib := right_distrib'
      zero_mul := zero_mul'
      mul_zero := mul_zero' }

noncomputable instance : Algebra k (PathAlgebra k Q) := by
  have ext_mk : ∀ {a b : PathAlgebra k Q}, a.toFinsupp = b.toFinsupp → a = b := by
    rintro ⟨a⟩ ⟨b⟩ h; exact congrArg PathAlgebra.mk h
  have ind : ∀ (P : PathAlgebra k Q → Prop), P 0 →
      (∀ f g, P f → P g → P (f + g)) →
      (∀ x c, P (single x c)) → ∀ f, P f := by
    intro P h0 hadd hsingle ⟨f⟩
    induction f using Finsupp.induction_linear with
    | zero => exact h0
    | add f₁ f₂ ih₁ ih₂ => exact hadd ⟨f₁⟩ ⟨f₂⟩ ih₁ ih₂
    | single x c => exact hsingle x c
  have single_mul_single : ∀ (x y : PathBasis Q) (c₁ c₂ : k),
      (single x c₁ : PathAlgebra k Q) * single y c₂ = ⟨mulAux x y c₁ c₂⟩ := by
    intro x y c₁ c₂; apply ext_mk
    change (Finsupp.single x c₁).sum (fun x' c₁' => (Finsupp.single y c₂).sum fun y' c₂' =>
      mulAux x' y' c₁' c₂') = mulAux x y c₁ c₂
    rw [Finsupp.sum_single_index]
    · rw [Finsupp.sum_single_index]
      unfold mulAux; cases mulPath x y <;> simp
    · apply Finset.sum_eq_zero
      intro y' _; dsimp [mulAux]; split <;> simp
  have smul_single : ∀ (c : k) (x : PathBasis Q) (a : k),
      c • (single x a : PathAlgebra k Q) = single x (c * a) := by
    intro c x a; apply ext_mk; exact Finsupp.smul_single c x a
  refine Algebra.ofModule ?_ ?_
  · intro c f g
    refine ind (fun f => ∀ g, (c • f) * g = c • (f * g)) ?_ ?_ ?_ f g
    · intro g; simp
    · intro f₁ f₂ h₁ h₂ g; simp [smul_add, add_mul, h₁, h₂]
    · intro x a g
      refine ind (fun g => (c • single x a) * g = c • (single x a * g)) ?_ ?_ ?_ g
      · simp
      · intro g₁ g₂ h₁ h₂; simp [mul_add, smul_add, h₁, h₂]
      · intro y b
        rw [smul_single, single_mul_single, single_mul_single]
        apply ext_mk
        change mulAux x y (c * a) b = c • mulAux x y a b
        unfold mulAux
        cases mulPath x y with
        | none => simp
        | some z =>
          change Finsupp.single z (c * a * b) = c • Finsupp.single z (a * b)
          rw [Finsupp.smul_single, smul_eq_mul, mul_assoc]
  · intro c f g
    refine ind (fun f => ∀ g, f * (c • g) = c • (f * g)) ?_ ?_ ?_ f g
    · intro g; simp
    · intro f₁ f₂ h₁ h₂ g; simp [add_mul, smul_add, h₁, h₂]
    · intro x a g
      refine ind (fun g => single x a * (c • g) = c • (single x a * g)) ?_ ?_ ?_ g
      · simp
      · intro g₁ g₂ h₁ h₂; simp [mul_add, smul_add, h₁, h₂]
      · intro y b
        rw [smul_single, single_mul_single, single_mul_single]
        apply ext_mk
        change mulAux x y a (c * b) = c • mulAux x y a b
        unfold mulAux
        cases mulPath x y with
        | none => simp
        | some z =>
          change Finsupp.single z (a * (c * b)) = c • Finsupp.single z (a * b)
          rw [Finsupp.smul_single, smul_eq_mul, mul_left_comm]

end PathAlgebra

/-- The enveloping algebra `B = Aᵐᵒᵖ ⊗[k] A` of the path algebra `A = kQ`. -/
abbrev Enveloping (k : Type) [Field k] (Q : DynkinQuiver) : Type :=
  (PathAlgebra k Q)ᵐᵒᵖ ⊗[k] PathAlgebra k Q

/-- Right multiplication on `A` as an algebra homomorphism `Aᵐᵒᵖ →ₐ[k] End_k(A)`. -/
noncomputable def rightMulAlgHom (k : Type) [Field k] (Q : DynkinQuiver) :
    (PathAlgebra k Q)ᵐᵒᵖ →ₐ[k] Module.End k (PathAlgebra k Q) where
  toFun a := LinearMap.mulRight k (MulOpposite.unop a)
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_assoc]
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp [mul_add]
  commutes' c := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one]

/-- `A` as a left `B`-module via `(aᵒᵖ ⊗ b) • x = b * x * a`, viewed in `ModuleCat.{0} B`. -/
noncomputable def bimodA (k : Type) [Field k] (Q : DynkinQuiver) :
    ModuleCat.{0} (Enveloping k Q) :=
  letI : Module (Enveloping k Q) (PathAlgebra k Q) :=
    Module.compHom (PathAlgebra k Q)
      (Algebra.TensorProduct.lift (rightMulAlgHom k Q) (Algebra.lmul k (PathAlgebra k Q))
        (fun a b => by
          ext x
          change (b * x) * MulOpposite.unop a = b * (x * MulOpposite.unop a)
          exact mul_assoc b x (MulOpposite.unop a))).toRingHom
  ModuleCat.of (Enveloping k Q) (PathAlgebra k Q)

/-- Right multiplication by `b : B` as an endomorphism of the regular left `B`-module `B`. -/
def rightMulHom (B : Type) [Ring B] (b : B) : ModuleCat.of B B ⟶ ModuleCat.of B B :=
  ModuleCat.ofHom
    { toFun := fun x => x * b
      map_add' := fun x y => add_mul x y b
      map_smul' := fun r x => mul_assoc r x b }

/-- The grade `g_M = inf {i ≥ 0 | Ext_B^i(M, B) ≠ 0}` of a `B`-module `M`. -/
noncomputable def grade {B : Type} [Ring B] (M : ModuleCat.{0} B) : ℕ :=
  sInf {i : ℕ | Nontrivial (Abelian.Ext.{0} M (ModuleCat.of B B) i)}

/-- The operator `W(M) := D Ext_B^{grade(M)}(M, B)` on `B`-modules, with left `B`-action
induced by right multiplication on the second argument `B`. -/
noncomputable def W {k B : Type} [Field k] [Ring B] [Algebra k B]
    (M : ModuleCat.{0} B) : ModuleCat.{0} B :=
  letI : Module B (Module.Dual k (Abelian.Ext.{0} M (ModuleCat.of B B) (grade M))) :=
    { smul := fun b φ =>
        { toFun := fun e => φ (e.comp (Abelian.Ext.mk₀ (rightMulHom B b)) (add_zero (grade M)))
          map_add' := fun e₁ e₂ => by rw [Abelian.Ext.add_comp, map_add]
          map_smul' := fun c e => by rw [Abelian.Ext.smul_comp, map_smul, RingHom.id_apply] }
      one_smul := fun φ => by
        ext e
        have h1 : rightMulHom B 1 = 𝟙 (ModuleCat.of B B) :=
          ModuleCat.hom_ext (LinearMap.ext fun x => mul_one x)
        change φ (e.comp (Abelian.Ext.mk₀ (rightMulHom B 1)) (add_zero (grade M))) = φ e
        rw [h1, Abelian.Ext.comp_mk₀_id]
      mul_smul := fun b₁ b₂ φ => by
        ext e
        have hm : rightMulHom B (b₁ * b₂) = rightMulHom B b₁ ≫ rightMulHom B b₂ :=
          ModuleCat.hom_ext (LinearMap.ext fun x => (mul_assoc x b₁ b₂).symm)
        change φ (e.comp (Abelian.Ext.mk₀ (rightMulHom B (b₁ * b₂))) (add_zero (grade M))) =
          φ ((e.comp (Abelian.Ext.mk₀ (rightMulHom B b₁)) (add_zero (grade M))).comp
            (Abelian.Ext.mk₀ (rightMulHom B b₂)) (add_zero (grade M)))
        rw [hm, ← Abelian.Ext.mk₀_comp_mk₀,
          Abelian.Ext.comp_assoc (h₁₂ := add_zero (grade M)) (h₂₃ := zero_add 0) (h := add_zero (grade M))]
      smul_zero := fun _ => by ext e; rfl
      smul_add := fun _ _ _ => by ext e; rfl
      add_smul := fun b₁ b₂ φ => by
        ext e
        have ha : rightMulHom B (b₁ + b₂) = rightMulHom B b₁ + rightMulHom B b₂ :=
          ModuleCat.hom_ext (LinearMap.ext fun x => mul_add x b₁ b₂)
        change φ (e.comp (Abelian.Ext.mk₀ (rightMulHom B (b₁ + b₂))) (add_zero (grade M))) =
          φ (e.comp (Abelian.Ext.mk₀ (rightMulHom B b₁)) (add_zero (grade M))) +
          φ (e.comp (Abelian.Ext.mk₀ (rightMulHom B b₂)) (add_zero (grade M)))
        rw [ha, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add, map_add]
      zero_smul := fun φ => by
        ext e
        have hz : rightMulHom B 0 = 0 :=
          ModuleCat.hom_ext (LinearMap.ext fun x => mul_zero x)
        change φ (e.comp (Abelian.Ext.mk₀ (rightMulHom B 0)) (add_zero (grade M))) = 0
        rw [hz, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero, map_zero] }
  ModuleCat.of B (Module.Dual k (Abelian.Ext.{0} M (ModuleCat.of B B) (grade M)))

/-- Iterated application `W^n(A)` starting from the diagonal bimodule `A`. -/
noncomputable def WIter (k : Type) [Field k] (Q : DynkinQuiver) :
    ℕ → ModuleCat.{0} (Enveloping k Q)
  | 0 => bimodA k Q
  | n + 1 => W (k := k) (WIter k Q n)

/-- MathOverflow 372270: eventual periodicity of `W^i(A)` and periodicity from `W^1(A)`
for every Dynkin path algebra `A = kQ`. -/
theorem main :
    (∀ (k : Type) [Field k] (Q : DynkinQuiver),
      ∃ l m : ℕ, 1 ≤ m ∧ Nonempty (WIter k Q l ≅ WIter k Q (l + m))) ∧
    (∀ (k : Type) [Field k] (Q : DynkinQuiver),
      ∃ m : ℕ, 2 ≤ m ∧ Nonempty (WIter k Q 1 ≅ WIter k Q m)) := by
  sorry

end OMA.S_mo_372270
