import OMAReductions.R_mo_265770_R1_H3_R1
import Mathlib

/-!
# Combinatorial minimal-counterexample sub-reduction (`mo-265770.R1.H3.R1.H2`)

Following Bartholdi, Ionin, Kuzminskiy, and Mikhailov (arXiv:2612.22493), we reduce
`OMA.R_mo_265770_R1_H3_R1.H2` into four self-contained combinatorial operations on
reduced counterexamples:

- `H1`: Constructing an initial reduced counterexample (finite connected combinatorial
  2-complex with `H_1(X; ℚ) = 0`, lift to `G_Y`, and nontrivial rational 2-cycle) from
  a nontrivial identity among relations `L`.
- `H2`: Whitehead automorphism simplification at a dart-partition cut of `turnGraph d`.
- `H3`: Balanced subpresentation collapse via balanced subpresentation triviality.
- `H4`: Edge-splitting Tietze expansion when an interior dart has `< d + 1` marked lifts.

Inside `main`, we unconditionally prove well-foundedness of the colexicographic measure,
extract a minimal counterexample, prove Euler-characteristic surplus `nE < nV + nF`,
cut-vertex freedom, involution-invariance of turn-graph components, the interior-dart
bound `2 * F_lvl d ≤ |I_d|`, and assemble the full witness for `OMA.R_mo_265770_R1_H3_R1.H2`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_265770_R1_H3_R1_H2_R1

open scoped Classical
open Finset Fintype Function FreeGroup FreeAbelianGroup Subgroup Multiplicative Finsupp

/-- Hypothesis 1: A nontrivial identity among relations yields a reduced counterexample. -/
def H1 : Prop :=
let ab (R : Set (FreeGroup ℕ)) := FreeAbelianGroup.lift fun r : R => (FreeGroup.lift (ofAdd ∘ FreeAbelianGroup.of) r.1).toAdd
let cyc {α : Type} (l : List α) := l.zip (l.rotate 1)
∀ (R : Set (FreeGroup ℕ)), normalClosure R = ⊤ → Injective (ab R) →
∀ (S : Finset (FreeGroup ℕ)), (S : Set _) ⊆ R →
∀ L : List (FreeGroup ℕ × ↥(S : Set (FreeGroup ℕ)) × Bool),
(L.map fun t => t.1 * (if t.2.2 then t.2.1.1 else t.2.1.1⁻¹) * t.1⁻¹).prod = 1 →
(L.map fun t => (if t.2.2 then (1 : ℤ) else -1) • FreeAbelianGroup.of (PresentedGroup.mk (S : Set (FreeGroup ℕ)) t.1, t.2.1)).sum ≠ 0 →
∃ (R' : Set (FreeGroup ℕ)) (v e f : ℕ) (s t : Fin e → Fin v) (g : Fin e → ℕ) (b : Fin f → List (Fin e × Bool)),
let w σ := (b σ).map (Prod.map g id)
let ec σ i : ℚ := ((b σ).count (i, true) : ℚ) - (b σ).count (i, false)
let q (a c : Fin e → Fin v) (x : Fin e × Bool) := if x.2 then a x.1 else c x.1
normalClosure R' = ⊤ ∧ Injective (ab R') ∧
(∀ σ, w σ ≠ [] ∧ mk (w σ) ∈ R' ∧ (∀ p ∈ cyc (w σ), p.1 ≠ (p.2.1, !p.2.2)) ∧ ∀ p ∈ cyc (b σ), q t s p.1 = q s t p.2) ∧
(∀ σ τ, mk (w σ) = mk (w τ) → w σ = w τ) ∧
(∀ z : Fin v → ℚ, (∀ i, z (t i) = z (s i)) → ∀ x y, z x = z y) ∧
(∀ i, ∃ σ c, (i, c) ∈ b σ) ∧ (∀ x, ∃ i, s i = x ∨ t i = x) ∧
(∀ z : Fin e → ℚ, (∀ x, (∑ i, if t i = x then z i else 0) = ∑ i, if s i = x then z i else 0) → ∃ c : Fin f → ℚ, ∀ i, ∑ σ, c σ * ec σ i = z i) ∧
∃ (lv : Fin v → PresentedGroup (Set.range (mk ∘ w))) (c : Fin f → ℚ),
(∀ i, lv (t i) = lv (s i) * PresentedGroup.of (g i)) ∧ (∀ i, ∑ σ, c σ * ec σ i = 0) ∧
(∑ σ, single ((b σ).head?.map (lv ∘ q s t), w σ) (c σ)) ≠ 0

/-- Hypothesis 2: Whitehead automorphism simplification at a dart-partition cut of `turnGraph d`. -/
def H2 : Prop :=
let ab (R : Set (FreeGroup ℕ)) := FreeAbelianGroup.lift fun r : R => (FreeGroup.lift (ofAdd ∘ FreeAbelianGroup.of) r.1).toAdd
let cyc {α : Type} (l : List α) := l.zip (l.rotate 1)
let CE (M : ℕ → ℕ × ℕ) (R : Set (FreeGroup ℕ)) (v e f : ℕ) (s t : Fin e → Fin v) (g : Fin e → ℕ) (b : Fin f → List (Fin e × Bool)) :=
let w σ := (b σ).map (Prod.map g id)
let ec σ i : ℚ := ((b σ).count (i, true) : ℚ) - (b σ).count (i, false)
let q (a c : Fin e → Fin v) (x : Fin e × Bool) := if x.2 then a x.1 else c x.1
normalClosure R = ⊤ ∧ Injective (ab R) ∧
(∀ σ, w σ ≠ [] ∧ mk (w σ) ∈ R ∧ (∀ p ∈ cyc (w σ), p.1 ≠ (p.2.1, !p.2.2)) ∧ ∀ p ∈ cyc (b σ), q t s p.1 = q s t p.2) ∧
(∀ σ τ, mk (w σ) = mk (w τ) → w σ = w τ) ∧
(∀ z : Fin v → ℚ, (∀ i, z (t i) = z (s i)) → ∀ x y, z x = z y) ∧
(∀ i, ∃ σ c, (i, c) ∈ b σ) ∧ (∀ x, ∃ i, s i = x ∨ t i = x) ∧
(∀ d, let F := (univ.image w).filter fun u => d < (univ.filter (w · = u)).card; let L := ∑ u ∈ F, u.length; M d = (L, L - (F.biUnion (·.toFinset.image (·.1))).card)) ∧
(∀ z : Fin e → ℚ, (∀ x, (∑ i, if t i = x then z i else 0) = ∑ i, if s i = x then z i else 0) → ∃ c : Fin f → ℚ, ∀ i, ∑ σ, c σ * ec σ i = z i) ∧
∃ (lv : Fin v → PresentedGroup (Set.range (mk ∘ w))) (c : Fin f → ℚ),
(∀ i, lv (t i) = lv (s i) * PresentedGroup.of (g i)) ∧ (∀ i, ∑ σ, c σ * ec σ i = 0) ∧
(∑ σ, single ((b σ).head?.map (lv ∘ q s t), w σ) (c σ)) ≠ 0
∀ M R v e f s t g b, CE M R v e f s t g b → ∀ (d a : ℕ) (p : Bool) (A : Finset (ℕ × Bool)), (a, p) ∉ A → (a, !p) ∉ A →
let w σ := (b σ).map (Prod.map g id)
let adj x y := ∃ r, d < (univ.filter (w · = r)).card ∧ (((x.1,!x.2),y) ∈ cyc r ∨ ((y.1,!y.2),x) ∈ cyc r)
(∀ x ∈ A, ∀ y, adj x y → y ∈ A ∨ y = (a, p)) → (∃ x ∈ A, adj x (a, p)) →
∃ M' R' v' e' f' s' t' g' b', CE M' R' v' e' f' s' t' g' b' ∧ ∃ m, Prod.Lex (·<·) (·<·) (M' m) (M m) ∧ ∀ m', m < m' → M' m' = M m'

/-- Hypothesis 3: Balanced subpresentation collapse via balanced subpresentation triviality. -/
def H3 : Prop :=
let ab (R : Set (FreeGroup ℕ)) := FreeAbelianGroup.lift fun r : R => (FreeGroup.lift (ofAdd ∘ FreeAbelianGroup.of) r.1).toAdd
let cyc {α : Type} (l : List α) := l.zip (l.rotate 1)
let CE (M : ℕ → ℕ × ℕ) (R : Set (FreeGroup ℕ)) (v e f : ℕ) (s t : Fin e → Fin v) (g : Fin e → ℕ) (b : Fin f → List (Fin e × Bool)) :=
let w σ := (b σ).map (Prod.map g id)
let ec σ i : ℚ := ((b σ).count (i, true) : ℚ) - (b σ).count (i, false)
let q (a c : Fin e → Fin v) (x : Fin e × Bool) := if x.2 then a x.1 else c x.1
normalClosure R = ⊤ ∧ Injective (ab R) ∧
(∀ σ, w σ ≠ [] ∧ mk (w σ) ∈ R ∧ (∀ p ∈ cyc (w σ), p.1 ≠ (p.2.1, !p.2.2)) ∧ ∀ p ∈ cyc (b σ), q t s p.1 = q s t p.2) ∧
(∀ σ τ, mk (w σ) = mk (w τ) → w σ = w τ) ∧
(∀ z : Fin v → ℚ, (∀ i, z (t i) = z (s i)) → ∀ x y, z x = z y) ∧
(∀ i, ∃ σ c, (i, c) ∈ b σ) ∧ (∀ x, ∃ i, s i = x ∨ t i = x) ∧
(∀ d, let F := (univ.image w).filter fun u => d < (univ.filter (w · = u)).card; let L := ∑ u ∈ F, u.length; M d = (L, L - (F.biUnion (·.toFinset.image (·.1))).card)) ∧
(∀ z : Fin e → ℚ, (∀ x, (∑ i, if t i = x then z i else 0) = ∑ i, if s i = x then z i else 0) → ∃ c : Fin f → ℚ, ∀ i, ∑ σ, c σ * ec σ i = z i) ∧
∃ (lv : Fin v → PresentedGroup (Set.range (mk ∘ w))) (c : Fin f → ℚ),
(∀ i, lv (t i) = lv (s i) * PresentedGroup.of (g i)) ∧ (∀ i, ∑ σ, c σ * ec σ i = 0) ∧
(∑ σ, single ((b σ).head?.map (lv ∘ q s t), w σ) (c σ)) ≠ 0
(∀ R, normalClosure R = ⊤ → Injective (ab R) → ∀ (F : Finset (FreeGroup ℕ)) (E : Finset ℕ), (F : Set _) ⊆ R → F.card = E.card → ∀ (r : F → FreeGroup E), (∀ x, FreeGroup.map Subtype.val (r x) = x.1) → Subsingleton (PresentedGroup (Set.range r))) →
∀ M R v e f s t g b, CE M R v e f s t g b → ∀ (Fs : Finset _) (Es : Finset ℕ),
(∀ u ∈ Fs, ∃ σ, (b σ).map (Prod.map g id) = u) → Fs.Nonempty → Fs.card = Es.card → (∀ u ∈ Fs, ∀ p ∈ u, p.1 ∈ Es) →
∃ M' R' v' e' f' s' t' g' b', CE M' R' v' e' f' s' t' g' b' ∧ ∃ m, Prod.Lex (·<·) (·<·) (M' m) (M m) ∧ ∀ m', m < m' → M' m' = M m'

/-- Hypothesis 4: Edge-splitting Tietze expansion when an interior dart has `< d + 1` marked lifts. -/
def H4 : Prop :=
let ab (R : Set (FreeGroup ℕ)) := FreeAbelianGroup.lift fun r : R => (FreeGroup.lift (ofAdd ∘ FreeAbelianGroup.of) r.1).toAdd
let cyc {α : Type} (l : List α) := l.zip (l.rotate 1)
let CE (M : ℕ → ℕ × ℕ) (R : Set (FreeGroup ℕ)) (v e f : ℕ) (s t : Fin e → Fin v) (g : Fin e → ℕ) (b : Fin f → List (Fin e × Bool)) :=
let w σ := (b σ).map (Prod.map g id)
let ec σ i : ℚ := ((b σ).count (i, true) : ℚ) - (b σ).count (i, false)
let q (a c : Fin e → Fin v) (x : Fin e × Bool) := if x.2 then a x.1 else c x.1
normalClosure R = ⊤ ∧ Injective (ab R) ∧
(∀ σ, w σ ≠ [] ∧ mk (w σ) ∈ R ∧ (∀ p ∈ cyc (w σ), p.1 ≠ (p.2.1, !p.2.2)) ∧ ∀ p ∈ cyc (b σ), q t s p.1 = q s t p.2) ∧
(∀ σ τ, mk (w σ) = mk (w τ) → w σ = w τ) ∧
(∀ z : Fin v → ℚ, (∀ i, z (t i) = z (s i)) → ∀ x y, z x = z y) ∧
(∀ i, ∃ σ c, (i, c) ∈ b σ) ∧ (∀ x, ∃ i, s i = x ∨ t i = x) ∧
(∀ d, let F := (univ.image w).filter fun u => d < (univ.filter (w · = u)).card; let L := ∑ u ∈ F, u.length; M d = (L, L - (F.biUnion (·.toFinset.image (·.1))).card)) ∧
(∀ z : Fin e → ℚ, (∀ x, (∑ i, if t i = x then z i else 0) = ∑ i, if s i = x then z i else 0) → ∃ c : Fin f → ℚ, ∀ i, ∑ σ, c σ * ec σ i = z i) ∧
∃ (lv : Fin v → PresentedGroup (Set.range (mk ∘ w))) (c : Fin f → ℚ),
(∀ i, lv (t i) = lv (s i) * PresentedGroup.of (g i)) ∧ (∀ i, ∑ σ, c σ * ec σ i = 0) ∧
(∑ σ, single ((b σ).head?.map (lv ∘ q s t), w σ) (c σ)) ≠ 0
∀ M R v e f s t g b, CE M R v e f s t g b → ∀ d (o : ℕ × Bool → ℕ) u,
let w σ := (b σ).map (Prod.map g id)
let adj x y := ∃ r, d < (univ.filter (w · = r)).card ∧ (((x.1,!x.2),y) ∈ cyc r ∨ ((y.1,!y.2),x) ∈ cyc r)
let part x y := ∃ σ, (x,(y.1,!y.2)) ∈ cyc (b σ) ∨ (y,(x.1,!x.2)) ∈ cyc (b σ)
let lb (x : Fin e × Bool) := (g x.1,!x.2)
(∃ x, adj u x ∧ o x < o u) → (∃ x, adj u x ∧ o u < o x) →
(univ.filter fun x => lb x = u ∧ (∃ y, part x y ∧ o (lb y) < o u) ∧ (∃ y, part x y ∧ o u < o (lb y))).card ≤ d →
∃ M' R' v' e' f' s' t' g' b', CE M' R' v' e' f' s' t' g' b' ∧ ∃ m, Prod.Lex (·<·) (·<·) (M' m) (M m) ∧ ∀ m', m < m' → M' m' = M m'

section InternalProofs

private def BalTriv : Prop :=
  ∀ (R : Set (FreeGroup ℕ)), normalClosure R = ⊤ →
    Injective (FreeAbelianGroup.lift fun r : R => (FreeGroup.lift (ofAdd ∘ FreeAbelianGroup.of) r.1).toAdd) →
    ∀ (F : Finset (FreeGroup ℕ)) (E : Finset ℕ), (F : Set _) ⊆ R → F.card = E.card →
    ∀ (r : F → FreeGroup E), (∀ x, FreeGroup.map Subtype.val (r x) = x.1) →
      Subsingleton (PresentedGroup (Set.range r))

private def cycPairs {α : Type*} (l : List α) : List (α × α) := l.zip (l.rotate 1)

private lemma mem_cycPairs_iff {α : Type*} {l : List α} {a b : α} :
    (a, b) ∈ cycPairs l ↔
      ∃ (i : ℕ) (hi : i < l.length),
        l[i] = a ∧ l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)) = b := by
  unfold cycPairs
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, heq⟩
    have hlen : (l.zip (l.rotate 1)).length = l.length := by simp
    have hi' : i < l.length := hlen ▸ hi
    refine ⟨i, hi', ?_, ?_⟩
    · have h1 := congrArg Prod.fst heq
      simpa [List.getElem_zip] using h1
    · have h2 := congrArg Prod.snd heq
      simp only [List.getElem_zip, List.getElem_rotate] at h2
      exact h2
  · rintro ⟨i, hi, ha, hb⟩
    refine ⟨i, by simp [hi], ?_⟩
    apply Prod.ext
    · simpa [List.getElem_zip] using ha
    · simpa [List.getElem_zip, List.getElem_rotate] using hb

private lemma map_zip_prod {α β γ δ : Type*} (f : α → γ) (g : β → δ) :
    ∀ (l₁ : List α) (l₂ : List β), (l₁.zip l₂).map (Prod.map f g) = (l₁.map f).zip (l₂.map g)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, b :: bs => by simp [map_zip_prod f g as bs]

private lemma map_cycPairs {α β : Type*} (f : α → β) (l : List α) :
    (cycPairs l).map (Prod.map f f) = cycPairs (l.map f) := by
  unfold cycPairs
  rw [map_zip_prod, List.map_rotate]

private structure CEData where
  R : Set (FreeGroup ℕ)
  v : ℕ
  e : ℕ
  f : ℕ
  s : Fin e → Fin v
  t : Fin e → Fin v
  g : Fin e → ℕ
  b : Fin f → List (Fin e × Bool)
  hR_top : normalClosure R = ⊤
  hR_ind : Injective (FreeAbelianGroup.lift fun r : R => (FreeGroup.lift (ofAdd ∘ FreeAbelianGroup.of) r.1).toAdd)
  hface : ∀ σ,
    let w := (b σ).map (Prod.map g id)
    w ≠ [] ∧ mk w ∈ R ∧
    (∀ p ∈ cycPairs w, p.1 ≠ (p.2.1, !p.2.2)) ∧
    (∀ p ∈ cycPairs (b σ), (if p.1.2 then t p.1.1 else s p.1.1) = (if p.2.2 then s p.2.1 else t p.2.1))
  hw_inj : ∀ σ τ, mk ((b σ).map (Prod.map g id)) = mk ((b τ).map (Prod.map g id)) →
    (b σ).map (Prod.map g id) = (b τ).map (Prod.map g id)
  hconn : ∀ z : Fin v → ℚ, (∀ i, z (t i) = z (s i)) → ∀ x y, z x = z y
  hE_used : ∀ i, ∃ σ c, (i, c) ∈ b σ
  hV_used : ∀ x, ∃ i, s i = x ∨ t i = x
  hH1 : ∀ z : Fin e → ℚ,
    (∀ x, (∑ i, if t i = x then z i else 0) = ∑ i, if s i = x then z i else 0) →
    ∃ c : Fin f → ℚ, ∀ i, ∑ σ, c σ * (((b σ).count (i, true) : ℚ) - (b σ).count (i, false)) = z i
  lv : Fin v → PresentedGroup (Set.range (mk ∘ fun σ => (b σ).map (Prod.map g id)))
  c : Fin f → ℚ
  hlv : ∀ i, lv (t i) = lv (s i) * PresentedGroup.of (g i)
  hcz : ∀ i, ∑ σ, c σ * (((b σ).count (i, true) : ℚ) - (b σ).count (i, false)) = 0
  hcne : (∑ σ, single ((b σ).head?.map (lv ∘ fun x => if x.2 then s x.1 else t x.1), (b σ).map (Prod.map g id)) (c σ)) ≠ 0

private def CEData.w (C : CEData) (σ : Fin C.f) : List (ℕ × Bool) :=
  (C.b σ).map (Prod.map C.g id)

private def CEData.faceMult (C : CEData) (u : List (ℕ × Bool)) : ℕ :=
  (Finset.univ.filter fun σ : Fin C.f => C.w σ = u).card

private def CEData.levelFaces (C : CEData) (d : ℕ) : Finset (List (ℕ × Bool)) :=
  (Finset.univ.image C.w).filter fun u => d < C.faceMult u

private def CEData.measAt (C : CEData) (d : ℕ) : ℕ × ℕ :=
  let F := C.levelFaces d
  let L := ∑ u ∈ F, u.length
  (L, L - (F.biUnion (·.toFinset.image (·.1))).card)

private def CEData.usedEdges (C : CEData) : Finset ℕ := Finset.univ.image C.g

private abbrev CEData.DartType (C : CEData) : Type := ↥C.usedEdges × Bool

private def CEData.dartVal (C : CEData) (u : C.DartType) : ℕ × Bool := (u.1.1, u.2)

private lemma CEData.dartVal_inj (C : CEData) : Function.Injective C.dartVal := by
  rintro ⟨⟨a₁, h₁⟩, b₁⟩ ⟨⟨a₂, h₂⟩, b₂⟩ h
  simp only [CEData.dartVal, Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1) h.2

private def CEData.dVert (C : CEData) (x : Fin C.e × Bool) : Fin C.v :=
  if x.2 then C.t x.1 else C.s x.1

private def CEData.dLab (C : CEData) (x : Fin C.e × Bool) : C.DartType :=
  (⟨C.g x.1, Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, rfl⟩⟩, !x.2)

private def CEData.partner (C : CEData) (x y : Fin C.e × Bool) : Prop :=
  ∃ σ, (x, (y.1, !y.2)) ∈ cycPairs (C.b σ) ∨ (y, (x.1, !x.2)) ∈ cycPairs (C.b σ)

private def CEData.rawAdj (C : CEData) (d : ℕ) (x y : ℕ × Bool) : Prop :=
  ∃ r, d < C.faceMult r ∧ (((x.1, !x.2), y) ∈ cycPairs r ∨ ((y.1, !y.2), x) ∈ cycPairs r)

private def CEData.turnGraph (C : CEData) (d : Fin C.f) : SimpleGraph C.DartType where
  Adj u v := C.rawAdj d.1 (C.dartVal u) (C.dartVal v)
  symm := ⟨fun _ _ ⟨r, hr, h⟩ => ⟨r, hr, h.symm⟩⟩
  loopless := ⟨by
    intro u ⟨r, hr, h⟩
    have hpos : 0 < C.faceMult r := by omega
    obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
    have hwσ : C.w σ = r := (Finset.mem_filter.mp hσ).2
    have hcr := (C.hface σ).2.2.1
    rw [show (C.b σ).map (Prod.map C.g id) = r from hwσ] at hcr
    rcases h with h1 | h2
    · have := hcr _ h1; simp [CEData.dartVal] at this
    · have := hcr _ h2; simp [CEData.dartVal] at this⟩

private def FuncLt (f₁ f₂ : ℕ → ℕ × ℕ) : Prop :=
  ∃ m, Prod.Lex (· < ·) (· < ·) (f₁ m) (f₂ m) ∧ ∀ m', m < m' → f₁ m' = f₂ m'

private def MeasLt (C₁ C₂ : CEData) : Prop := FuncLt C₁.measAt C₂.measAt

private lemma not_prodLex_zero (p : ℕ × ℕ) : ¬ Prod.Lex (· < ·) (· < ·) p (0, 0) := by
  intro h; cases h with
  | left _ _ hlt => exact Nat.not_lt_zero _ hlt
  | right _ hlt => exact Nat.not_lt_zero _ hlt

private lemma funcLt_vanish {N : ℕ} {f₁ f₂ : ℕ → ℕ × ℕ}
    (hvan : ∀ d, N ≤ d → f₂ d = (0, 0)) (hlt : FuncLt f₁ f₂) :
    ∀ d, N ≤ d → f₁ d = (0, 0) := by
  obtain ⟨k, hk, hgt⟩ := hlt
  have hkN : k < N := by
    by_contra hge
    rw [hvan k (Nat.le_of_not_lt hge)] at hk
    exact not_prodLex_zero _ hk
  intro d hd
  rw [hgt d (lt_of_lt_of_le hkN hd), hvan d hd]

private lemma acc_funcLt_bounded :
    ∀ (N : ℕ) (f : ℕ → ℕ × ℕ), (∀ d, N ≤ d → f d = (0, 0)) → Acc FuncLt f := by
  intro N
  induction N with
  | zero =>
    intro f hvan
    refine Acc.intro f fun g ⟨k, hk, _⟩ => ?_
    rw [hvan k (Nat.zero_le k)] at hk
    exact absurd hk (not_prodLex_zero _)
  | succ N ih =>
    have hwf_pair : WellFounded (Prod.Lex (α := ℕ) (β := ℕ) (· < ·) (· < ·)) :=
      WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
    intro f hvan
    suffices ∀ (v : ℕ × ℕ) (g : ℕ → ℕ × ℕ),
        (∀ d, N + 1 ≤ d → g d = (0, 0)) → g N = v → Acc FuncLt g from
      this (f N) f hvan rfl
    intro v
    induction v using hwf_pair.induction with
    | h v ih_v =>
      intro g hg_van hgN
      let restr : (ℕ → ℕ × ℕ) → (ℕ → ℕ × ℕ) := fun h d => if d < N then h d else (0, 0)
      have hrestr_van : ∀ h d, N ≤ d → restr h d = (0, 0) := fun h d hd => by
        simp [restr, Nat.not_lt.mpr hd]
      have hacc_r : Acc FuncLt (restr g) := ih (restr g) (hrestr_van g)
      suffices ∀ (r : ℕ → ℕ × ℕ), Acc FuncLt r →
          ∀ (h : ℕ → ℕ × ℕ), (∀ d, N + 1 ≤ d → h d = (0, 0)) → h N = v → restr h = r →
          Acc FuncLt h from
        this (restr g) hacc_r g hg_van hgN rfl
      intro r hr
      induction hr with
      | intro r _ ih_r =>
        intro h hh_van hhN hrh
        refine Acc.intro h fun h' hh' => ?_
        have hh'_van := funcLt_vanish hh_van hh'
        obtain ⟨k, hk, hgt⟩ := hh'
        have hk_le : k ≤ N := by
          by_contra hgtN
          rw [hh_van k (Nat.lt_of_not_ge hgtN)] at hk
          exact not_prodLex_zero _ hk
        rcases eq_or_lt_of_le hk_le with rfl | hk_lt
        · rw [hhN] at hk; exact ih_v (h' k) hk h' hh'_van rfl
        · have hh'N : h' N = v := (hgt N hk_lt).trans hhN
          have hlt_r : FuncLt (restr h') r := by
            rw [← hrh]
            refine ⟨k, by simp only [restr, if_pos hk_lt]; exact hk, fun d' hd' => ?_⟩
            by_cases hdN : d' < N
            · simp only [restr, if_pos hdN]; exact hgt d' hd'
            · simp only [restr, if_neg hdN]
          exact ih_r (restr h') hlt_r h' hh'_van hh'N rfl

private lemma ce_measAt_vanish (C : CEData) : ∀ d, C.f ≤ d → C.measAt d = (0, 0) := by
  intro d hd
  have hle : ∀ u, C.faceMult u ≤ C.f := fun u => (Finset.card_filter_le _ _).trans (by simp)
  have hempty : C.levelFaces d = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := hle u
    omega
  simp [CEData.measAt, hempty]

private lemma wf_measLt : WellFounded MeasLt :=
  ⟨fun C => InvImage.accessible CEData.measAt (acc_funcLt_bounded C.f C.measAt (ce_measAt_vanish C))⟩

private lemma exists_minimal_ce (hne : Nonempty CEData) :
    ∃ C : CEData, ∀ C' : CEData, ¬ MeasLt C' C := by
  obtain ⟨C₀⟩ := hne
  induction C₀ using wf_measLt.induction with
  | h C ih =>
    by_cases hex : ∃ C', MeasLt C' C
    · obtain ⟨C', hC'⟩ := hex
      exact ih C' hC'
    · push Not at hex
      exact ⟨C, hex⟩

private lemma ce_v_pos (C : CEData) : 0 < C.v := by
  have hf_pos : 0 < C.f := by
    by_contra hf0
    have hf : C.f = 0 := by omega
    apply C.hcne
    exact Finset.sum_eq_zero fun σ _ => Fin.elim0 (hf ▸ σ)
  let σ₀ : Fin C.f := ⟨0, hf_pos⟩
  have hne : C.b σ₀ ≠ [] := by
    intro h
    have hw := (C.hface σ₀).1
    simp [h] at hw
  cases hb : C.b σ₀ with
  | nil => exact absurd hb hne
  | cons p _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (C.s p.1).isLt

private lemma euler_surplus (C : CEData) : C.e < C.v + C.f := by
  let A : Matrix (Fin C.v) (Fin C.e) ℚ :=
    fun x i => (if C.t i = x then (1 : ℚ) else 0) - (if C.s i = x then 1 else 0)
  let d1 : (Fin C.e → ℚ) →ₗ[ℚ] (Fin C.v → ℚ) := A.mulVecLin
  let d2 : (Fin C.f → ℚ) →ₗ[ℚ] (Fin C.e → ℚ) :=
    { toFun := fun c i => ∑ σ : Fin C.f, c σ * (((C.b σ).count (i, true) : ℚ) - (C.b σ).count (i, false))
      map_add' := fun _ _ => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by ext i; simp [mul_assoc, Finset.mul_sum] }
  have hd1_apply : ∀ (z : Fin C.e → ℚ) (x : Fin C.v),
      d1 z x = (∑ i : Fin C.e, if C.t i = x then z i else 0) -
               (∑ i : Fin C.e, if C.s i = x then z i else 0) := by
    intro z x
    change A.mulVec z x = _
    simp only [Matrix.mulVec, dotProduct, A, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  have hker_le : LinearMap.ker d1 ≤ LinearMap.range d2 := by
    intro z hz
    have hz' : ∀ x, (∑ i, if C.t i = x then z i else 0) = ∑ i, if C.s i = x then z i else 0 := by
      intro x
      have hx : d1 z x = 0 := congrFun hz x
      rw [hd1_apply] at hx
      exact sub_eq_zero.mp hx
    obtain ⟨c, hc⟩ := C.hH1 z hz'
    exact ⟨c, funext hc⟩
  have hv_pos := ce_v_pos C
  have hspan_le : Submodule.span ℚ {(fun _ : Fin C.v => (1 : ℚ))} ≤ LinearMap.ker A.transpose.mulVecLin := by
    rw [Submodule.span_singleton_le_iff_mem]
    ext i
    change A.transpose.mulVec (fun _ => 1) i = 0
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose, Matrix.of_apply, A, mul_one, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  have h1ne : (fun _ : Fin C.v => (1 : ℚ)) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hv_pos⟩
    norm_num at this
  have hker_T_ge : 1 ≤ Module.finrank ℚ (LinearMap.ker A.transpose.mulVecLin) := by
    calc 1 = Module.finrank ℚ (Submodule.span ℚ {(fun _ : Fin C.v => (1 : ℚ))}) :=
          (finrank_span_singleton h1ne).symm
      _ ≤ Module.finrank ℚ (LinearMap.ker A.transpose.mulVecLin) :=
          Submodule.finrank_mono hspan_le
  have hrk_T := LinearMap.finrank_range_add_finrank_ker A.transpose.mulVecLin
  rw [Module.finrank_fin_fun] at hrk_T
  have hrk_eq : Module.finrank ℚ (LinearMap.range d1) = Module.finrank ℚ (LinearMap.range A.transpose.mulVecLin) := by
    change A.rank = A.transpose.rank
    exact (Matrix.rank_transpose A).symm
  have hrk_d1 := LinearMap.finrank_range_add_finrank_ker d1
  rw [Module.finrank_fin_fun, hrk_eq] at hrk_d1
  have hker_d1_le : Module.finrank ℚ (LinearMap.ker d1) ≤ C.f := by
    calc Module.finrank ℚ (LinearMap.ker d1)
        ≤ Module.finrank ℚ (LinearMap.range d2) := Submodule.finrank_mono hker_le
      _ ≤ Module.finrank ℚ (Fin C.f → ℚ) := LinearMap.finrank_range_le d2
      _ = C.f := Module.finrank_fin_fun ℚ
  omega

private lemma sum_levelFaces_card (C : CEData) :
    ∑ d : Fin C.f, (C.levelFaces d.1).card = C.f := by
  let imgs := Finset.univ.image C.w
  calc ∑ d : Fin C.f, (C.levelFaces d.1).card
      = ∑ d : Fin C.f, ∑ u ∈ imgs, if d.1 < C.faceMult u then 1 else 0 := by
        refine Finset.sum_congr rfl fun d _ => by simp [CEData.levelFaces, imgs]
    _ = ∑ u ∈ imgs, ∑ d : Fin C.f, if d.1 < C.faceMult u then 1 else 0 := Finset.sum_comm
    _ = ∑ u ∈ imgs, C.faceMult u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hle : C.faceMult u ≤ C.f := (Finset.card_filter_le _ _).trans (by simp)
        rw [← Finset.card_filter]
        have hbij : ((Finset.univ.filter fun d : Fin C.f => d.1 < C.faceMult u).image Fin.val) =
            Finset.range (C.faceMult u) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          exact ⟨fun ⟨d, hd, hk⟩ => hk ▸ hd, fun hk => ⟨⟨k, lt_of_lt_of_le hk hle⟩, hk, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
    _ = C.f := by
        have hpart : ∑ u ∈ imgs, (Finset.univ.filter fun σ : Fin C.f => C.w σ = u).card =
            (Finset.univ : Finset (Fin C.f)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext σ; simp [imgs]
          · intro u₁ _ u₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]; intro σ h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        simpa [CEData.faceMult] using hpart

private lemma turnGraph_mono (C : CEData) {i j : Fin C.f} (hij : i ≤ j) :
    C.turnGraph j ≤ C.turnGraph i := fun _ _ ⟨r, hr, ht⟩ =>
  ⟨r, lt_of_le_of_lt hij hr, ht⟩

private lemma partner_dVert (C : CEData) {x y : Fin C.e × Bool} (h : C.partner x y) :
    C.dVert x = C.dVert y := by
  obtain ⟨σ, hp⟩ := h
  have hcl := (C.hface σ).2.2.2
  rcases hp with h1 | h2
  · have := hcl _ h1
    cases hy : y.2 <;> simp [CEData.dVert, hy] at this ⊢ <;> exact this
  · have := hcl _ h2
    cases hx : x.2 <;> simp [CEData.dVert, hx] at this ⊢ <;> exact this.symm

private lemma two_distinct_darts_at_vert (C : CEData) (v : Fin C.v) :
    ∃ x₁ x₂ : Fin C.e × Bool, C.dVert x₁ = v ∧ C.dVert x₂ = v ∧ C.dLab x₁ ≠ C.dLab x₂ := by
  obtain ⟨e, he⟩ := C.hV_used v
  obtain ⟨σ, b, hmem⟩ := C.hE_used e
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  let L := C.b σ
  have hpos : 0 < L.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hstep_end : (if (L[i]).2 then C.t (L[i]).1 else C.s (L[i]).1) = v ∨
      (if (L[i]).2 then C.s (L[i]).1 else C.t (L[i]).1) = v := by
    rw [hget]
    cases b <;> rcases he with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inl h2
  have hpair : ∃ p ∈ cycPairs L, (if p.1.2 then C.t p.1.1 else C.s p.1.1) = v := by
    rcases hstep_end with hdst | hsrc
    · let nxt := (i + 1) % L.length
      have hnxt : nxt < L.length := Nat.mod_lt _ hpos
      refine ⟨(L[i], L[nxt]), mem_cycPairs_iff.mpr ⟨i, hi, rfl, rfl⟩, hdst⟩
    · let k := (i + L.length - 1) % L.length
      have hk : k < L.length := Nat.mod_lt _ hpos
      have hi' : i < L.length := hi
      have hknxt : (k + 1) % L.length = i := by
        have h1 : (i + L.length - 1) % L.length + 1 ≡ (i + L.length - 1) + 1 [MOD L.length] :=
          Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
        have h2 : i + L.length - 1 + 1 = i + L.length := by omega
        rw [h2] at h1
        change ((i + L.length - 1) % L.length + 1) % L.length = i
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi']
      have hmem_p : (L[k], L[i]) ∈ cycPairs L := by
        refine mem_cycPairs_iff.mpr ⟨k, hk, rfl, ?_⟩
        have hq := congrArg (fun idx => L[idx]?) hknxt
        simp only [List.getElem?_eq_getElem (Nat.mod_lt _ hpos), List.getElem?_eq_getElem hi',
          Option.some.injEq] at hq
        exact hq
      have hcl := (C.hface σ).2.2.2 _ hmem_p
      exact ⟨(L[k], L[i]), hmem_p, hcl.trans hsrc⟩
  obtain ⟨⟨a, c⟩, hac, hav⟩ := hpair
  have hcl := (C.hface σ).2.2.2 _ hac
  refine ⟨a, (c.1, !c.2), hav, ?_, ?_⟩
  · cases hc : c.2 <;> simp [CEData.dVert, hc] at hcl ⊢ <;> exact hcl.symm.trans hav
  · intro heq
    have h1 := congrArg C.dartVal heq
    simp only [CEData.dartVal, CEData.dLab, Bool.not_not] at h1
    have hmem_w : ((C.g a.1, a.2), (C.g c.1, c.2)) ∈ cycPairs (C.w σ) := by
      have hmap := map_cycPairs (Prod.map C.g id) (C.b σ)
      rw [CEData.w, ← hmap, List.mem_map]
      exact ⟨(a, c), hac, rfl⟩
    have hcr := (C.hface σ).2.2.1 _ hmem_w
    simp only at hcr
    apply hcr
    have hf := congrArg Prod.fst h1
    have hs := congrArg Prod.snd h1
    apply Prod.ext
    · exact hf
    · cases ha2 : a.2 <;> cases hc2 : c.2 <;> simp [ha2, hc2] at hs ⊢

private lemma rawAdj_mem_used (C : CEData) (d : ℕ) {u v : ℕ × Bool}
    (h : C.rawAdj d u v) : u.1 ∈ C.usedEdges ∧ v.1 ∈ C.usedEdges := by
  obtain ⟨r, hr, hpq⟩ := h
  have hpos : 0 < C.faceMult r := by omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
  have hwσ : C.w σ = r := (Finset.mem_filter.mp hσ).2
  have hmem : ∀ p ∈ r, p.1 ∈ C.usedEdges := by
    intro p hp
    rw [← hwσ, CEData.w, List.mem_map] at hp
    obtain ⟨s, _, hs⟩ := hp
    rw [← congrArg Prod.fst hs]
    exact Finset.mem_image.mpr ⟨s.1, Finset.mem_univ _, rfl⟩
  rcases hpq with h1 | h2
  · obtain ⟨i, hi, ha, hb⟩ := mem_cycPairs_iff.mp h1
    have hu := hmem _ (ha ▸ List.getElem_mem hi)
    have hv := hmem _ (hb ▸ List.getElem_mem (Nat.mod_lt _ (by omega)))
    exact ⟨hu, hv⟩
  · obtain ⟨i, hi, ha, hb⟩ := mem_cycPairs_iff.mp h2
    have hv := hmem _ (ha ▸ List.getElem_mem hi)
    have hu := hmem _ (hb ▸ List.getElem_mem (Nat.mod_lt _ (by omega)))
    exact ⟨hu, hv⟩

private lemma ce_of_isCE {M : ℕ → ℕ × ℕ} {R : Set (FreeGroup ℕ)} {v e f : ℕ}
    {s t : Fin e → Fin v} {g : Fin e → ℕ} {b : Fin f → List (Fin e × Bool)}
    (h1 : normalClosure R = ⊤)
    (h2 : Injective (FreeAbelianGroup.lift fun r : R => (FreeGroup.lift (ofAdd ∘ FreeAbelianGroup.of) r.1).toAdd))
    (h3 : ∀ σ : Fin f,
      let w := (b σ).map (Prod.map g id)
      w ≠ [] ∧ mk w ∈ R ∧ (∀ p ∈ cycPairs w, p.1 ≠ (p.2.1, !p.2.2)) ∧
      ∀ p ∈ cycPairs (b σ), (if p.1.2 then t p.1.1 else s p.1.1) = (if p.2.2 then s p.2.1 else t p.2.1))
    (h4 : ∀ σ τ : Fin f, mk ((b σ).map (Prod.map g id)) = mk ((b τ).map (Prod.map g id)) →
      (b σ).map (Prod.map g id) = (b τ).map (Prod.map g id))
    (h5 : ∀ z : Fin v → ℚ, (∀ i, z (t i) = z (s i)) → ∀ x y, z x = z y)
    (h6 : ∀ i : Fin e, ∃ σ c, (i, c) ∈ b σ)
    (h7 : ∀ x : Fin v, ∃ i, s i = x ∨ t i = x)
    (h8 : ∀ d, let F := (univ.image fun σ => (b σ).map (Prod.map g id)).filter fun u =>
        d < (univ.filter ((fun σ => (b σ).map (Prod.map g id)) · = u)).card
      let L := ∑ u ∈ F, u.length
      M d = (L, L - (F.biUnion (·.toFinset.image (·.1))).card))
    (h9 : ∀ z : Fin e → ℚ, (∀ x, (∑ i, if t i = x then z i else 0) = ∑ i, if s i = x then z i else 0) →
      ∃ c : Fin f → ℚ, ∀ i, ∑ σ, c σ * (((b σ).count (i, true) : ℚ) - (b σ).count (i, false)) = z i)
    (h10 : ∃ (lv : Fin v → PresentedGroup (Set.range (mk ∘ fun σ => (b σ).map (Prod.map g id)))) (c : Fin f → ℚ),
      (∀ i, lv (t i) = lv (s i) * PresentedGroup.of (g i)) ∧
      (∀ i, ∑ σ, c σ * (((b σ).count (i, true) : ℚ) - (b σ).count (i, false)) = 0) ∧
      (∑ σ, single ((b σ).head?.map (lv ∘ fun x => if x.2 then s x.1 else t x.1), (b σ).map (Prod.map g id)) (c σ)) ≠ 0) :
    ∃ C : CEData, C.measAt = M := by
  obtain ⟨lv, c, hlv, hcz, hcne⟩ := h10
  refine ⟨⟨R, v, e, f, s, t, g, b, h1, h2, h3, h4, h5, h6, h7, h9, lv, c, hlv, hcz, hcne⟩, ?_⟩
  ext d
  · exact (congrArg Prod.fst (h8 d)).symm
  · exact (congrArg Prod.snd (h8 d)).symm

private lemma ce_h2_app (h2 : H2) (C : CEData) (d : ℕ) (a : ℕ) (p : Bool)
    (A : Finset (ℕ × Bool)) (h1 : (a, p) ∉ A) (h1' : (a, !p) ∉ A)
    (hcl : ∀ x ∈ A, ∀ y, C.rawAdj d x y → y ∈ A ∨ y = (a, p))
    (hedge : ∃ x ∈ A, C.rawAdj d x (a, p)) :
    ∃ C' : CEData, MeasLt C' C := by
  dsimp [H2] at h2
  have hce := h2 C.measAt C.R C.v C.e C.f C.s C.t C.g C.b
    ⟨C.hR_top, C.hR_ind, C.hface, C.hw_inj, C.hconn, C.hE_used, C.hV_used,
      fun _ => rfl, C.hH1, C.lv, C.c, C.hlv, C.hcz, C.hcne⟩
    d a p A h1 h1' hcl hedge
  obtain ⟨M', R', v', e', f', s', t', g', b', hbody, hlt⟩ := hce
  rcases hbody with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  obtain ⟨C', hC'⟩ := ce_of_isCE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  exact ⟨C', by unfold MeasLt FuncLt; rw [hC']; exact hlt⟩

private lemma ce_h3_app (h3 : H3) (hBal : BalTriv) (C : CEData)
    (Fs : Finset (List (ℕ × Bool))) (Es : Finset ℕ)
    (hact : ∀ u ∈ Fs, ∃ σ, C.w σ = u) (hne : Fs.Nonempty) (hcard : Fs.card = Es.card)
    (hsupp : ∀ u ∈ Fs, ∀ p ∈ u, p.1 ∈ Es) :
    ∃ C' : CEData, MeasLt C' C := by
  dsimp [H3] at h3
  have hce := h3 hBal C.measAt C.R C.v C.e C.f C.s C.t C.g C.b
    ⟨C.hR_top, C.hR_ind, C.hface, C.hw_inj, C.hconn, C.hE_used, C.hV_used,
      fun _ => rfl, C.hH1, C.lv, C.c, C.hlv, C.hcz, C.hcne⟩
    Fs Es hact hne hcard hsupp
  obtain ⟨M', R', v', e', f', s', t', g', b', hbody, hlt⟩ := hce
  rcases hbody with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  obtain ⟨C', hC'⟩ := ce_of_isCE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  exact ⟨C', by unfold MeasLt FuncLt; rw [hC']; exact hlt⟩

private lemma ce_h4_app (h4 : H4) (C : CEData) (d : Fin C.f)
    (ord : C.DartType ≃ Fin (Fintype.card C.DartType)) (u : C.DartType)
    (hlo : ∃ v, (C.turnGraph d).Adj u v ∧ ord v < ord u)
    (hhi : ∃ v, (C.turnGraph d).Adj u v ∧ ord u < ord v)
    (hlt_card : (Finset.univ.filter fun x : Fin C.e × Bool =>
      C.dLab x = u ∧
      (∃ y, C.partner x y ∧ ord (C.dLab y) < ord u) ∧
      (∃ y, C.partner x y ∧ ord u < ord (C.dLab y))).card < d.1 + 1) :
    ∃ C' : CEData, MeasLt C' C := by
  dsimp [H4] at h4
  let o : ℕ × Bool → ℕ := fun p => if hp : p.1 ∈ C.usedEdges then (ord (⟨p.1, hp⟩, p.2)).1 else 0
  have ho_eq : ∀ v : C.DartType, o (C.dartVal v) = (ord v).1 := fun v => by
    simp [o, CEData.dartVal, v.1.2]
  have hlo' : ∃ x, C.rawAdj d.1 (C.dartVal u) x ∧ o x < o (C.dartVal u) := by
    obtain ⟨v, hadj, hlt⟩ := hlo
    exact ⟨C.dartVal v, hadj, by rw [ho_eq v, ho_eq u]; exact hlt⟩
  have hhi' : ∃ x, C.rawAdj d.1 (C.dartVal u) x ∧ o (C.dartVal u) < o x := by
    obtain ⟨v, hadj, hlt⟩ := hhi
    exact ⟨C.dartVal v, hadj, by rw [ho_eq v, ho_eq u]; exact hlt⟩
  have hfilt_eq :
      (Finset.univ.filter fun x : Fin C.e × Bool =>
        (C.g x.1, !x.2) = C.dartVal u ∧
        (∃ y, C.partner x y ∧ o (C.g y.1, !y.2) < o (C.dartVal u)) ∧
        (∃ y, C.partner x y ∧ o (C.dartVal u) < o (C.g y.1, !y.2))) =
      (Finset.univ.filter fun x : Fin C.e × Bool =>
        C.dLab x = u ∧
        (∃ y, C.partner x y ∧ ord (C.dLab y) < ord u) ∧
        (∃ y, C.partner x y ∧ ord u < ord (C.dLab y))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlab : (C.g x.1, !x.2) = C.dartVal u ↔ C.dLab x = u :=
      ⟨fun h => C.dartVal_inj h, congrArg C.dartVal⟩
    have hy1 : ∀ y, o (C.g y.1, !y.2) < o (C.dartVal u) ↔ ord (C.dLab y) < ord u := fun y => by
      change o (C.dartVal (C.dLab y)) < o (C.dartVal u) ↔ _
      rw [ho_eq (C.dLab y), ho_eq u]; rfl
    have hy2 : ∀ y, o (C.dartVal u) < o (C.g y.1, !y.2) ↔ ord u < ord (C.dLab y) := fun y => by
      change o (C.dartVal u) < o (C.dartVal (C.dLab y)) ↔ _
      rw [ho_eq (C.dLab y), ho_eq u]; rfl
    simp only [hlab, hy1, hy2]
  have hle' : (Finset.univ.filter fun x : Fin C.e × Bool =>
      (C.g x.1, !x.2) = C.dartVal u ∧
      (∃ y, C.partner x y ∧ o (C.g y.1, !y.2) < o (C.dartVal u)) ∧
      (∃ y, C.partner x y ∧ o (C.dartVal u) < o (C.g y.1, !y.2))).card ≤ d.1 := by
    rw [hfilt_eq]; exact Nat.le_of_lt_succ hlt_card
  have hce := h4 C.measAt C.R C.v C.e C.f C.s C.t C.g C.b
    ⟨C.hR_top, C.hR_ind, C.hface, C.hw_inj, C.hconn, C.hE_used, C.hV_used,
      fun _ => rfl, C.hH1, C.lv, C.c, C.hlv, C.hcz, C.hcne⟩
    d.1 o (C.dartVal u) hlo' hhi' (by simpa [CEData.partner, cycPairs] using hle')
  obtain ⟨M', R', v', e', f', s', t', g', b', hbody, hlt⟩ := hce
  rcases hbody with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  obtain ⟨C', hC'⟩ := ce_of_isCE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  exact ⟨C', by unfold MeasLt FuncLt; rw [hC']; exact hlt⟩

private lemma minimal_no_cut_vertex (h2 : H2) (C : CEData)
    (hmin : ∀ C' : CEData, ¬ MeasLt C' C) (d : Fin C.f) :
    ∀ u v w : C.DartType,
      (C.turnGraph d).Reachable u v → (C.turnGraph d).Reachable u w →
      ∀ (huv : v ≠ u) (huw : w ≠ u),
        ((C.turnGraph d).induce {x | x ≠ u}).Reachable ⟨v, huv⟩ ⟨w, huw⟩ := by
  intro u v w hrv hrw huv huw
  by_contra hnot
  let G := C.turnGraph d
  let Gu := G.induce {x : C.DartType | x ≠ u}
  let A₁ : Finset C.DartType :=
    Finset.univ.filter fun x => ∃ hxu : x ≠ u, Gu.Reachable ⟨v, huv⟩ ⟨x, hxu⟩
  let A₂ : Finset C.DartType :=
    Finset.univ.filter fun x => G.Reachable u x ∧ x ≠ u ∧ x ∉ A₁
  have hvA₁ : v ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, SimpleGraph.Reachable.refl _⟩
  have hwA₂ : w ∈ A₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrw, huw, fun hm =>
    hnot (Finset.mem_filter.mp hm).2.2⟩
  have huA₁ : u ∉ A₁ := fun hm => (Finset.mem_filter.mp hm).2.1 rfl
  have huA₂ : u ∉ A₂ := fun hm => (Finset.mem_filter.mp hm).2.2.1 rfl
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2.2.2 h1
  have hclosed₁ : ∀ x ∈ A₁, ∀ y : C.DartType, G.Adj x y → y ∈ A₁ ∨ y = u := by
    intro x hx y hxy
    by_cases hyu : y = u
    · exact Or.inr hyu
    · left; obtain ⟨hxu, hrx⟩ := (Finset.mem_filter.mp hx).2
      have hxy' : Gu.Adj ⟨x, hxu⟩ ⟨y, hyu⟩ := hxy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyu, hrx.trans hxy'.reachable⟩
  have hclosed₂ : ∀ x ∈ A₂, ∀ y : C.DartType, G.Adj x y → y ∈ A₂ ∨ y = u := by
    intro x hx y hxy
    by_cases hyu : y = u
    · exact Or.inr hyu
    · left; obtain ⟨hrx, hxu, hxnot⟩ := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx.trans hxy.reachable, hyu, fun hyA₁ => ?_⟩
      obtain ⟨_, hry⟩ := (Finset.mem_filter.mp hyA₁).2
      have hxy' : Gu.Adj ⟨y, hyu⟩ ⟨x, hxu⟩ := hxy.symm
      exact hxnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu, hry.trans hxy'.reachable⟩)
  have hedge_of_closed : ∀ (A : Finset C.DartType), A.Nonempty → u ∉ A →
      (∀ x ∈ A, G.Reachable u x) → (∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y = u) →
      ∃ x ∈ A, G.Adj x u := by
    intro A ⟨x₀, hx₀⟩ huA hreach hcl
    obtain ⟨p⟩ := (hreach x₀ hx₀).symm
    have hstep : ∀ {a b : C.DartType} (q : G.Walk a b), a ∈ A → b = u → ∃ x ∈ A, G.Adj x u := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact absurd (hb ▸ ha) huA
      | @cons a b c hab q' ih =>
        intro ha hc
        rcases hcl a ha b hab with hbA | rfl
        · exact ih hbA hc
        · exact ⟨a, ha, hab⟩
    exact hstep p hx₀ rfl
  have hreachA₁ : ∀ x ∈ A₁, G.Reachable u x := by
    intro x hx; obtain ⟨_, ⟨p⟩⟩ := (Finset.mem_filter.mp hx).2
    exact hrv.trans ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
  have hreachA₂ : ∀ x ∈ A₂, G.Reachable u x := fun x hx => (Finset.mem_filter.mp hx).2.1
  let u_inv : C.DartType := (u.1, !u.2)
  have hrun : ∀ (A : Finset C.DartType), u ∉ A → u_inv ∉ A →
      (∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y = u) → (∃ x ∈ A, G.Adj x u) → False := by
    intro A huA hinvA hcl ⟨x₀, hx₀, hx₀u⟩
    let Araw : Finset (ℕ × Bool) := A.image C.dartVal
    have h1 : (u.1.1, u.2) ∉ Araw := fun hm => by
      obtain ⟨z, hzA, hzv⟩ := Finset.mem_image.mp hm
      exact huA (C.dartVal_inj (show C.dartVal z = C.dartVal u from hzv) ▸ hzA)
    have h1' : (u.1.1, !u.2) ∉ Araw := fun hm => by
      obtain ⟨z, hzA, hzv⟩ := Finset.mem_image.mp hm
      exact hinvA (C.dartVal_inj (show C.dartVal z = C.dartVal u_inv from hzv) ▸ hzA)
    have hcl_raw : ∀ x ∈ Araw, ∀ y, C.rawAdj d.1 x y → y ∈ Araw ∨ y = (u.1.1, u.2) := by
      intro x hx y hxy
      obtain ⟨x', hx'A, rfl⟩ := Finset.mem_image.mp hx
      have hy_used := (rawAdj_mem_used C d.1 hxy).2
      let y' : C.DartType := (⟨y.1, hy_used⟩, y.2)
      have hxy' : G.Adj x' y' := by simpa [G, CEData.turnGraph, CEData.dartVal, y'] using hxy
      rcases hcl x' hx'A y' hxy' with hyA | hyu
      · exact Or.inl (Finset.mem_image.mpr ⟨y', hyA, rfl⟩)
      · exact Or.inr (congrArg C.dartVal hyu)
    have hx₀u' : C.rawAdj d.1 (C.dartVal x₀) (u.1.1, u.2) := hx₀u
    obtain ⟨C', hlt⟩ := ce_h2_app h2 C d.1 u.1.1 u.2 Araw h1 h1' hcl_raw
      ⟨C.dartVal x₀, Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩, hx₀u'⟩
    exact hmin C' hlt
  by_cases hinv : u_inv ∈ A₁
  · exact hrun A₂ huA₂ (Finset.disjoint_left.mp hdisj hinv) hclosed₂
      (hedge_of_closed A₂ ⟨w, hwA₂⟩ huA₂ hreachA₂ hclosed₂)
  · exact hrun A₁ huA₁ hinv hclosed₁
      (hedge_of_closed A₁ ⟨v, hvA₁⟩ huA₁ hreachA₁ hclosed₁)

private lemma minimal_comp_inv_closed (h2 : H2) (C : CEData)
    (hmin : ∀ C' : CEData, ¬ MeasLt C' C) (d : Fin C.f)
    (u w : C.DartType) (hadj : (C.turnGraph d).Adj u w) :
    (C.turnGraph d).Reachable u (u.1, !u.2) := by
  by_contra hnot
  let G := C.turnGraph d
  let A : Finset C.DartType := Finset.univ.filter fun x => G.Reachable u x ∧ x ≠ u
  let Araw : Finset (ℕ × Bool) := A.image C.dartVal
  have h1 : (u.1.1, u.2) ∉ Araw := fun hm => by
    obtain ⟨z, hzA, hzv⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_filter.mp hzA).2.2 (C.dartVal_inj hzv)
  have h1' : (u.1.1, !u.2) ∉ Araw := fun hm => by
    obtain ⟨z, hzA, hzv⟩ := Finset.mem_image.mp hm
    have hzeq : z = (u.1, !u.2) := C.dartVal_inj hzv
    exact hnot (hzeq ▸ (Finset.mem_filter.mp hzA).2.1)
  have hcl : ∀ x ∈ Araw, ∀ y, C.rawAdj d.1 x y → y ∈ Araw ∨ y = (u.1.1, u.2) := by
    intro x hx y hxy
    obtain ⟨x', hx'A, rfl⟩ := Finset.mem_image.mp hx
    have hy_used := (rawAdj_mem_used C d.1 hxy).2
    let y' : C.DartType := (⟨y.1, hy_used⟩, y.2)
    by_cases hyu : y' = u
    · exact Or.inr (congrArg C.dartVal hyu)
    · left
      refine Finset.mem_image.mpr ⟨y', ?_, rfl⟩
      have hxy' : G.Adj x' y' := by simpa [G, CEData.turnGraph, CEData.dartVal, y'] using hxy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hx'A).2.1.trans hxy'.reachable, hyu⟩
  have hwA : w ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.reachable, hadj.ne'⟩
  have hwu : C.rawAdj d.1 (C.dartVal w) (u.1.1, u.2) := hadj.symm
  obtain ⟨C', hlt⟩ := ce_h2_app h2 C d.1 u.1.1 u.2 Araw h1 h1' hcl
    ⟨C.dartVal w, Finset.mem_image.mpr ⟨w, hwA, rfl⟩, hwu⟩
  exact hmin C' hlt

private lemma ab_coord_zero_outside {E : Finset ℕ} (w : List (ℕ × Bool))
    (hw : ∀ p ∈ w, p.1 ∈ E) (a : ℕ) (ha : a ∉ E) :
    FreeAbelianGroup.equivFinsupp ℕ
      ((FreeGroup.lift (ofAdd ∘ FreeAbelianGroup.of) (mk w)).toAdd) a = 0 := by
  induction w with
  | nil => change FreeAbelianGroup.equivFinsupp ℕ 0 a = 0; simp
  | cons p tl ih =>
    have hp : p.1 ∈ E := hw p (List.mem_cons_self ..)
    have htl : ∀ q ∈ tl, q.1 ∈ E := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    have hmk : mk (p :: tl) = mk [p] * mk tl := rfl
    rw [hmk, MonoidHom.map_mul, toAdd_mul, map_add, Finsupp.add_apply, ih htl, add_zero]
    cases p with
    | mk n b =>
      have hna : n ≠ a := fun h => ha (h ▸ hp)
      cases b
      · have h1 : mk [(n, false)] = (FreeGroup.of n)⁻¹ := rfl
        rw [h1, MonoidHom.map_inv, FreeGroup.lift_apply_of, Function.comp_apply, toAdd_inv, toAdd_ofAdd,
          map_neg, Finsupp.neg_apply]
        simp [FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of, hna]
      · have h1 : mk [(n, true)] = FreeGroup.of n := rfl
        rw [h1, FreeGroup.lift_apply_of, Function.comp_apply, toAdd_ofAdd]
        simp [FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of, hna]

private lemma card_faces_le_card_edges (C : CEData)
    (Fs : Finset (List (ℕ × Bool))) (Es : Finset ℕ)
    (hact : ∀ u ∈ Fs, ∃ σ, C.w σ = u) (hsupp : ∀ u ∈ Fs, ∀ p ∈ u, p.1 ∈ Es) :
    Fs.card ≤ Es.card := by
  have hmemR : ∀ u : Fs, mk u.1 ∈ C.R := fun u => by
    obtain ⟨σ, hσ⟩ := hact u.1 u.2
    rw [← hσ]; exact (C.hface σ).2.1
  have hinj_mk : ∀ u₁ u₂ : Fs, mk u₁.1 = mk u₂.1 → u₁ = u₂ := fun u₁ u₂ h => by
    obtain ⟨σ₁, hσ₁⟩ := hact u₁.1 u₁.2
    obtain ⟨σ₂, hσ₂⟩ := hact u₂.1 u₂.2
    apply Subtype.ext
    rw [← hσ₁, ← hσ₂]
    exact C.hw_inj σ₁ σ₂ (by change mk (C.w σ₁) = mk (C.w σ₂); rwa [hσ₁, hσ₂])
  let abVec : List (ℕ × Bool) → FreeAbelianGroup ℕ := fun u =>
    (FreeGroup.lift (ofAdd ∘ FreeAbelianGroup.of) (mk u)).toAdd
  let Φ : (Fs → ℚ) →ₗ[ℚ] (Es → ℚ) :=
    { toFun := fun c a => ∑ u : Fs, c u * (FreeAbelianGroup.equivFinsupp ℕ (abVec u.1) a.1 : ℚ)
      map_add' := fun _ _ => by ext a; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by ext a; simp [mul_assoc, Finset.mul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let D : ℕ := ∏ u : Fs, (c u).den
    have hD_pos : 0 < D := Finset.prod_pos fun u _ => (c u).pos
    let z : Fs → ℤ := fun u => (c u).num * ((D / (c u).den : ℕ) : ℤ)
    have hz_eq : ∀ u : Fs, (z u : ℚ) = (D : ℚ) * c u := by
      intro u
      have hdvd : (c u).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ u)
      have hden_ne : ((c u).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c u).pos.ne'
      have h1 : (D : ℚ) * c u = ((c u).num : ℚ) * ((D : ℚ) / (c u).den) := by
        calc (D : ℚ) * c u = (D : ℚ) * (((c u).num : ℚ) / (c u).den) := by rw [Rat.num_div_den]
          _ = ((c u).num : ℚ) * ((D : ℚ) / (c u).den) := by ring
      rw [h1]
      simp only [z, Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_div hdvd hden_ne]
    have hsum_all : ∀ a : ℕ, ∑ u : Fs, z u * FreeAbelianGroup.equivFinsupp ℕ (abVec u.1) a = 0 := by
      intro a
      by_cases ha : a ∈ Es
      · have hq : (∑ u : Fs, z u * FreeAbelianGroup.equivFinsupp ℕ (abVec u.1) a : ℚ) = 0 := by
          have hca := congrFun hc ⟨a, ha⟩
          simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hca
          calc (∑ u : Fs, z u * FreeAbelianGroup.equivFinsupp ℕ (abVec u.1) a : ℚ)
              = ∑ u : Fs, ((D : ℚ) * c u) * (FreeAbelianGroup.equivFinsupp ℕ (abVec u.1) a : ℚ) := by
                refine Finset.sum_congr rfl fun u _ => by rw [hz_eq u]
            _ = (D : ℚ) * ∑ u : Fs, c u * (FreeAbelianGroup.equivFinsupp ℕ (abVec u.1) a : ℚ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
            _ = 0 := by rw [hca, mul_zero]
        exact_mod_cast hq
      · refine Finset.sum_eq_zero fun u _ => ?_
        rw [ab_coord_zero_outside u.1 (hsupp u.1 u.2) a ha, mul_zero]
    have hlift_zero :
        FreeAbelianGroup.lift (fun r : C.R => (FreeGroup.lift (ofAdd ∘ FreeAbelianGroup.of) r.1).toAdd)
          (∑ u : Fs, z u • FreeAbelianGroup.of (⟨mk u.1, hmemR u⟩ : C.R)) = 0 := by
      apply (FreeAbelianGroup.equivFinsupp ℕ).injective
      ext a
      rw [map_sum, map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.zero_apply]
      have hterm : ∀ u : Fs,
          (FreeAbelianGroup.equivFinsupp ℕ
            ((FreeAbelianGroup.lift fun r : C.R => (FreeGroup.lift (ofAdd ∘ FreeAbelianGroup.of) r.1).toAdd)
              (z u • FreeAbelianGroup.of (⟨mk u.1, hmemR u⟩ : C.R)))) a =
          z u * FreeAbelianGroup.equivFinsupp ℕ (abVec u.1) a := by
        intro u
        rw [map_zsmul, map_zsmul, Finsupp.smul_apply, smul_eq_mul, FreeAbelianGroup.lift_apply_of]
      rw [Finset.sum_congr rfl fun u _ => hterm u]
      exact hsum_all a
    have hker := C.hR_ind (hlift_zero.trans (map_zero _).symm)
    ext u
    have hcoeff := congrArg (fun x => FreeAbelianGroup.equivFinsupp C.R x ⟨mk u.1, hmemR u⟩) hker
    simp only [map_sum, map_zsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      map_zero, Finsupp.zero_apply, FreeAbelianGroup.equivFinsupp_apply,
      FreeAbelianGroup.toFinsupp_of] at hcoeff
    have hsingle : (∑ k : Fs, z k * Finsupp.single (⟨mk k.1, hmemR k⟩ : C.R) (1 : ℤ) ⟨mk u.1, hmemR u⟩) = z u := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro k _ hku
        have hne : (⟨mk k.1, hmemR k⟩ : C.R) ≠ ⟨mk u.1, hmemR u⟩ := fun h =>
          hku (hinj_mk k u (congrArg Subtype.val h))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ u) h
    rw [hsingle] at hcoeff
    have hq : (D : ℚ) * c u = 0 := by rw [← hz_eq u, hcoeff]; simp
    exact (mul_eq_zero.mp hq).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hfr := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using hfr

private lemma interior_card_eq_sum_comp_sub_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ord : V ≃ Fin (Fintype.card V)) :
    (Finset.univ.filter fun u : V =>
      (∃ v : V, G.Reachable u v ∧ ord v < ord u) ∧
      (∃ v : V, G.Reachable u v ∧ ord u < ord v)).card =
    ∑ K ∈ (Finset.univ.image fun u : V => Finset.univ.filter fun v : V => G.Reachable u v),
      (K.card - 2) := by
  let comp : V → Finset V := fun u => Finset.univ.filter fun v : V => G.Reachable u v
  let comps : Finset (Finset V) := Finset.univ.image comp
  let I : Finset V := Finset.univ.filter fun u : V =>
    (∃ v : V, G.Reachable u v ∧ ord v < ord u) ∧ (∃ v : V, G.Reachable u v ∧ ord u < ord v)
  have hcomp_mem : ∀ u, u ∈ comp u := fun u =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u⟩
  have hcomp_eq : ∀ u v, v ∈ comp u → comp v = comp u := by
    intro u v hv; have huv := (Finset.mem_filter.mp hv).2
    ext w; simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hvw => huv.trans hvw, fun huw => huv.symm.trans huw⟩
  have hdisj : (comps : Set (Finset V)).PairwiseDisjoint (fun K => K ∩ I) := by
    intro K₁ hK₁ K₂ hK₂ hne
    rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hK₁
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hK₂
    exact hne ((hcomp_eq u₁ x (Finset.mem_inter.mp hx₁).1).symm.trans (hcomp_eq u₂ x (Finset.mem_inter.mp hx₂).1))
  have hI_eq : I = comps.biUnion (fun K => K ∩ I) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun hx => ⟨comp x, Finset.mem_image_of_mem comp (Finset.mem_univ x), hcomp_mem x, hx⟩,
      fun ⟨_, _, _, hx⟩ => hx⟩
  change I.card = ∑ K ∈ comps, (K.card - 2)
  rw [hI_eq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun K hK => ?_
  obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hK
  have hne : (comp u₀).Nonempty := ⟨u₀, hcomp_mem u₀⟩
  let ordNat : V → ℕ := fun v => (ord v).1
  obtain ⟨uMin, huMin, hMin⟩ := Finset.exists_min_image (comp u₀) ordNat hne
  obtain ⟨uMax, huMax, hMax⟩ := Finset.exists_max_image (comp u₀) ordNat hne
  by_cases hcard : 2 ≤ (comp u₀).card
  · have hMin_ne_Max : uMin ≠ uMax := by
      intro heq
      have hsub : comp u₀ ⊆ {uMin} := fun x hx => by
        have a1 := hMin x hx; have a2 := hMax x hx; rw [← heq] at a2
        dsimp only [ordNat] at a1 a2
        exact Finset.mem_singleton.mpr (ord.injective (Fin.ext (by omega)))
      have := Finset.card_le_card hsub; simp at this; omega
    have hKI : comp u₀ ∩ I = comp u₀ \ {uMin, uMax} := by
      ext x
      simp only [Finset.mem_inter, I, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hx, ⟨v₁, hr₁, hlt₁⟩, ⟨v₂, hr₂, hlt₂⟩⟩
        refine ⟨hx, ?_, ?_⟩
        · rintro rfl
          exact not_lt.mpr (hMin v₁ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hr₁⟩)) hlt₁
        · rintro rfl
          exact not_lt.mpr (hMax v₂ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hr₂⟩)) hlt₂
      · rintro ⟨hx, hxMin, hxMax⟩
        have hr_min : G.Reachable x uMin :=
          (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp huMin).2
        have hr_max : G.Reachable x uMax :=
          (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp huMax).2
        have hlt_min : ord uMin < ord x := lt_of_le_of_ne (hMin x hx)
          (fun h => hxMin (ord.injective h).symm)
        have hlt_max : ord x < ord uMax := lt_of_le_of_ne (hMax x hx)
          (fun h => hxMax (ord.injective h))
        exact ⟨hx, ⟨uMin, hr_min, hlt_min⟩, ⟨uMax, hr_max, hlt_max⟩⟩
    rw [hKI]
    have hpair : ({uMin, uMax} : Finset V) ⊆ comp u₀ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hs := Finset.card_sdiff_add_card_eq_card hpair
    rw [Finset.card_pair hMin_ne_Max] at hs
    omega
  · have hKI_empty : comp u₀ ∩ I = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxK, hxI⟩ := Finset.mem_inter.mp hx
      obtain ⟨⟨v₁, hr₁, hlt₁⟩, _⟩ := (Finset.mem_filter.mp hxI).2
      have hv₁ : v₁ ∈ comp u₀ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxK).2.trans hr₁⟩
      have hne1 : v₁ ≠ x := fun h => ne_of_lt hlt₁ (congrArg ord h)
      have hpair : ({v₁, x} : Finset V) ⊆ comp u₀ := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have := Finset.card_le_card hpair; rw [Finset.card_pair hne1] at this; omega
    rw [hKI_empty, Finset.card_empty]; omega

private lemma minimal_interior_bound (hBal : BalTriv) (h2 : H2) (h3 : H3)
    (C : CEData) (hmin : ∀ C' : CEData, ¬ MeasLt C' C)
    (ord : C.DartType ≃ Fin (Fintype.card C.DartType)) (d : Fin C.f) :
    2 * (C.levelFaces d.1).card ≤
      (Finset.univ.filter fun u : C.DartType =>
        (∃ v : C.DartType, (C.turnGraph d).Reachable u v ∧ ord v < ord u) ∧
        (∃ v : C.DartType, (C.turnGraph d).Reachable u v ∧ ord u < ord v)).card := by
  rw [interior_card_eq_sum_comp_sub_two (C.turnGraph d) ord]
  let G := C.turnGraph d
  let comp : C.DartType → Finset C.DartType :=
    fun u => Finset.univ.filter fun v : C.DartType => G.Reachable u v
  let comps : Finset (Finset C.DartType) := Finset.univ.image comp
  have hact_lvl : ∀ r ∈ C.levelFaces d.1, ∃ σ, C.w σ = r := by
    intro r hr
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).1
    exact ⟨σ, hσ⟩
  have hne_lvl : ∀ r ∈ C.levelFaces d.1, r ≠ [] := by
    intro r hr; obtain ⟨σ, rfl⟩ := hact_lvl r hr; exact (C.hface σ).1
  have hlen_ge2 : ∀ r ∈ C.levelFaces d.1, 2 ≤ r.length := by
    intro r hr
    have hpos : 0 < r.length := List.length_pos_of_ne_nil (hne_lvl r hr)
    by_contra hlt
    have hlen1 : r.length = 1 := by omega
    cases hr_eq : r with
    | nil => exact hne_lvl r hr hr_eq
    | cons p tl =>
      have htl : tl = [] := by
        rw [hr_eq] at hlen1; exact List.eq_nil_of_length_eq_zero (by simpa using hlen1)
      subst htl
      obtain ⟨σ, hσ⟩ := hact_lvl [p] (hr_eq ▸ hr)
      obtain ⟨C', hC'⟩ := ce_h3_app h3 hBal C {[p]} {p.1}
        (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact ⟨σ, hσ⟩)
        (Finset.singleton_nonempty _) (by simp)
        (fun u hu q hq => by
          rw [Finset.mem_singleton.mp hu, List.mem_singleton] at hq; subst hq; simp)
      exact hmin C' hC'
  have hmem_used : ∀ r ∈ C.levelFaces d.1, ∀ p ∈ r, p.1 ∈ C.usedEdges := by
    intro r hr p hp
    obtain ⟨σ, hσ⟩ := hact_lvl r hr
    rw [← hσ, CEData.w, List.mem_map] at hp
    obtain ⟨s, _, hs⟩ := hp
    rw [← congrArg Prod.fst hs]
    exact Finset.mem_image.mpr ⟨s.1, Finset.mem_univ _, rfl⟩
  have hface_comp : ∀ r ∈ C.levelFaces d.1, ∃ K ∈ comps,
      ∀ p ∈ r, ∀ (hp : p.1 ∈ C.usedEdges), ((⟨p.1, hp⟩, p.2) : C.DartType) ∈ K := by
    intro r hr
    have hge2 := hlen_ge2 r hr
    have h0 : 0 < r.length := by omega
    let p₀ := r[0]'h0
    let u₀ : C.DartType := (⟨p₀.1, hmem_used r hr p₀ (List.getElem_mem h0)⟩, p₀.2)
    refine ⟨comp u₀, Finset.mem_image_of_mem comp (Finset.mem_univ u₀), ?_⟩
    have hidx : ∀ k (hk : k < r.length),
        G.Reachable u₀ (⟨(r[k]).1, hmem_used r hr r[k] (List.getElem_mem hk)⟩, (r[k]).2) := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl u₀
      | succ k ih =>
        intro hk
        have hk' : k < r.length := Nat.lt_of_succ_lt hk
        let uk : C.DartType := (⟨(r[k]).1, hmem_used r hr r[k] (List.getElem_mem hk')⟩, (r[k]).2)
        let uk_inv : C.DartType := (uk.1, !uk.2)
        let u_nxt : C.DartType := (⟨(r[k + 1]).1, hmem_used r hr r[k + 1] (List.getElem_mem hk)⟩, (r[k + 1]).2)
        have hadj_step : G.Adj uk_inv u_nxt := by
          have hmod : (k + 1) % r.length = k + 1 := Nat.mod_eq_of_lt hk
          exact ⟨r, (Finset.mem_filter.mp hr).2, Or.inl (mem_cycPairs_iff.mpr ⟨k, hk',
            by simp [CEData.dartVal, uk_inv, uk], by simp [CEData.dartVal, u_nxt, hmod]⟩)⟩
        have hinv_reach : G.Reachable uk_inv uk := by
          have := minimal_comp_inv_closed h2 C hmin d uk_inv u_nxt hadj_step
          simpa [uk_inv] using this
        exact (ih hk').trans (hinv_reach.symm.trans hadj_step.reachable)
    intro p hp _
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx k hk⟩
  let faceOf : Finset C.DartType → Finset (List (ℕ × Bool)) := fun K =>
    (C.levelFaces d.1).filter fun r =>
      ∀ p ∈ r, ∀ (hp : p.1 ∈ C.usedEdges), ((⟨p.1, hp⟩, p.2) : C.DartType) ∈ K
  have hpart : (C.levelFaces d.1).card = ∑ K ∈ comps, (faceOf K).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext r
      simp only [Finset.mem_biUnion, faceOf, Finset.mem_filter]
      exact ⟨fun hr => let ⟨K, hK, hKr⟩ := hface_comp r hr; ⟨K, hK, hr, hKr⟩, fun ⟨_, _, hr, _⟩ => hr⟩
    · intro K₁ hK₁ K₂ hK₂ hne
      rw [Function.onFun, Finset.disjoint_left]; intro r hr₁ hr₂
      have hr := (Finset.mem_filter.mp hr₁).1
      have h0 : 0 < r.length := List.length_pos_of_ne_nil (hne_lvl r hr)
      let p₀ := r[0]'h0
      have hp₀ := hmem_used r hr p₀ (List.getElem_mem h0)
      have hm₁ := (Finset.mem_filter.mp hr₁).2 p₀ (List.getElem_mem h0) hp₀
      have hm₂ := (Finset.mem_filter.mp hr₂).2 p₀ (List.getElem_mem h0) hp₀
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hK₁
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hK₂
      have hr₁' := (Finset.mem_filter.mp hm₁).2
      have hr₂' := (Finset.mem_filter.mp hm₂).2
      apply hne; ext x
      simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hr₂'.trans (hr₁'.symm.trans h), fun h => hr₁'.trans (hr₂'.symm.trans h)⟩
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_le_sum fun K hK => ?_
  by_cases hFne : (faceOf K).Nonempty
  · let E_K : Finset ℕ := K.image (fun u : C.DartType => u.1.1)
    have hK_ge2 : 2 ≤ K.card := by
      obtain ⟨r, hr⟩ := hFne
      have hr_lvl := (Finset.mem_filter.mp hr).1
      have hr_K := (Finset.mem_filter.mp hr).2
      have h0 : 0 < r.length := List.length_pos_of_ne_nil (hne_lvl r hr_lvl)
      have h1 : 1 < r.length := by have := hlen_ge2 r hr_lvl; omega
      let p₀ := r[0]'h0; let p₁ := r[1]'h1
      let u_in : C.DartType := (⟨p₀.1, hmem_used r hr_lvl p₀ (List.getElem_mem h0)⟩, !p₀.2)
      let u_out : C.DartType := (⟨p₁.1, hmem_used r hr_lvl p₁ (List.getElem_mem h1)⟩, p₁.2)
      have hadj : G.Adj u_in u_out := by
        have hmod : (0 + 1) % r.length = 1 := Nat.mod_eq_of_lt h1
        exact ⟨r, (Finset.mem_filter.mp hr_lvl).2, Or.inl (mem_cycPairs_iff.mpr ⟨0, h0,
          by simp [CEData.dartVal, u_in, p₀], by simp [CEData.dartVal, u_out, p₁, hmod]⟩)⟩
      have hu_out_K : u_out ∈ K := hr_K p₁ (List.getElem_mem h1) u_out.1.2
      obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hK
      have hu_in_K : u_in ∈ comp u₀ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu_out_K).2.trans hadj.symm.reachable⟩
      have hpair : ({u_in, u_out} : Finset C.DartType) ⊆ comp u₀ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card hpair; rwa [Finset.card_pair hadj.ne] at this
    have hK_inv : ∀ u ∈ K, (u.1, !u.2) ∈ K := by
      intro u hu
      obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hK
      have hu_reach := (Finset.mem_filter.mp hu).2
      have hex_ne : ∃ v ∈ comp u₀, v ≠ u := by
        by_contra hnone; push Not at hnone
        have := Finset.card_le_card (show comp u₀ ⊆ {u} from fun v hv => Finset.mem_singleton.mpr (hnone v hv))
        simp at this; omega
      obtain ⟨v, hv, hvu⟩ := hex_ne
      obtain ⟨p⟩ := hu_reach.symm.trans (Finset.mem_filter.mp hv).2
      have hex_adj : ∃ w, G.Adj u w := by
        cases p with
        | nil => exact absurd rfl hvu
        | @cons _ w _ huw _ => exact ⟨w, huw⟩
      obtain ⟨w, huw⟩ := hex_adj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_reach.trans (minimal_comp_inv_closed h2 C hmin d u w huw)⟩
    have hK_card : K.card = 2 * E_K.card := by
      have hbij : K = E_K.biUnion fun a => K.filter fun u => u.1.1 = a := by
        ext u; simp only [Finset.mem_biUnion, Finset.mem_filter, E_K, Finset.mem_image]
        exact ⟨fun hu => ⟨u.1.1, ⟨u, hu, rfl⟩, hu, rfl⟩, fun ⟨_, _, hu, _⟩ => hu⟩
      rw [hbij, Finset.card_biUnion]
      · have h2each : ∀ a ∈ E_K, (K.filter fun u : C.DartType => u.1.1 = a).card = 2 := by
          intro a ha; obtain ⟨u, huK, rfl⟩ := Finset.mem_image.mp ha
          let u₁ : C.DartType := (u.1, true)
          let u₂ : C.DartType := (u.1, false)
          have hu₁ : u₁ ∈ K := by
            cases hb : u.2
            · have := hK_inv u huK; simpa [u₁, hb] using this
            · convert huK; exact Prod.ext rfl hb.symm
          have hu₂ : u₂ ∈ K := by
            cases hb : u.2
            · convert huK; exact Prod.ext rfl hb.symm
            · have := hK_inv u huK; simpa [u₂, hb] using this
          have hset : (K.filter fun v : C.DartType => v.1.1 = u.1.1) = {u₁, u₂} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hv1⟩; cases hb : v.2
              · exact Or.inr (Prod.ext (Subtype.ext hv1) hb)
              · exact Or.inl (Prod.ext (Subtype.ext hv1) hb)
            · rintro (rfl | rfl) <;> exact ⟨‹_›, rfl⟩
          rw [hset, Finset.card_pair]
          intro heq; have := congrArg Prod.snd heq; simp [u₁, u₂] at this
        rw [Finset.sum_congr rfl h2each]; simp [mul_comm]
      · intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hact_K : ∀ r ∈ faceOf K, ∃ σ, C.w σ = r := fun r hr =>
      hact_lvl r (Finset.mem_filter.mp hr).1
    have hsupp : ∀ r ∈ faceOf K, ∀ p ∈ r, p.1 ∈ E_K := by
      intro r hr p hp
      have hr_lvl := (Finset.mem_filter.mp hr).1
      have hp_used := hmem_used r hr_lvl p hp
      exact Finset.mem_image.mpr ⟨(⟨p.1, hp_used⟩, p.2), (Finset.mem_filter.mp hr).2 p hp hp_used, rfl⟩
    have hle : (faceOf K).card ≤ E_K.card := card_faces_le_card_edges C (faceOf K) E_K hact_K hsupp
    have hne_eq : (faceOf K).card ≠ E_K.card := by
      intro heq
      obtain ⟨C', hlt⟩ := ce_h3_app h3 hBal C (faceOf K) E_K hact_K hFne heq hsupp
      exact hmin C' hlt
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty]; simp

end InternalProofs

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_265770_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 hBal R hR_top hR_ind S hSR L hprod hsum
  dsimp [H1] at h1
  obtain ⟨R', v, e, f, s, t, g, b, hbody⟩ := h1 R hR_top hR_ind S hSR L hprod hsum
  rcases hbody with ⟨a1, a2, a3, a4, a5, a6, a7, a8, lv, c, hlv, hcz, hcne⟩
  have hne : Nonempty CEData :=
    ⟨⟨R', v, e, f, s, t, g, b, a1, a2, a3, a4, a5, a6, a7, a8, lv, c, hlv, hcz, hcne⟩⟩
  obtain ⟨C, hmin⟩ := exists_minimal_ce hne
  refine ⟨C.DartType, inferInstance, inferInstance, C.v, C.e, C.f, C.f,
    C.turnGraph, (fun d => (C.levelFaces d.1).card), C.dVert, C.dLab, C.partner,
    euler_surplus C, sum_levelFaces_card C, fun _ _ hij => turnGraph_mono C hij,
    minimal_no_cut_vertex h2 C hmin, two_distinct_darts_at_vert C,
    fun _ _ hp => partner_dVert C hp, fun ord d => ?_⟩
  refine ⟨minimal_interior_bound hBal h2 h3 C hmin ord d, fun u hlo hhi => ?_⟩
  by_contra hlt
  obtain ⟨C', hC'⟩ := ce_h4_app h4 C d ord u hlo hhi (Nat.lt_of_not_ge hlt)
  exact hmin C' hC'

end OMA.R_mo_265770_R1_H3_R1_H2_R1
