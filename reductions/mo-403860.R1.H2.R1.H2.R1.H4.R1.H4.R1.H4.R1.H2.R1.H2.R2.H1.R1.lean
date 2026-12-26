import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy
/-!
Emitter / assembler split for mo-403860.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.

The target asks for two polynomial-time machines `emit` and `fin` that share one
SCC / tight-cut decomposition of the input matrix. We fix an explicit interface:
a decomposition record `Dec m` (nodes, SCC blocks with their embeddings, and an
optional recorded tight-cut split for every node), and an explicit bit encoding
`encD A D` of the matrix together with the record, sent as the context string.

- H1 (decomposition emitter): a polynomial-time `emit` that, for every admissible
  matrix, outputs a valid decomposition record (SCC blocks are exactly the strong
  components, pairwise disjoint, every node has a true diagonal, and every node of
  size at least 4 that is not 2-strongly connected carries a recorded split into
  two later nodes), encoded as `pack (encD A D) nodes`.
- H2 (sign assembler): a polynomial-time `fin` that, for every valid decomposition
  record, reads the context `encD A D` and the brace answers and returns the
  failure flag or the assembled signing, as required by the target.
-/

open OMA.S_mo_403860

namespace OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1

private def encS {n : ℕ} (S : Fin n → Fin n → ℤ) : List Bool :=
  encode (fun (i : Fin n) (j : Fin (2 * n)) =>
    if h : j.1 < n then decide (S i ⟨j.1, h⟩ = 1) else decide (S i ⟨j.1 - n, by omega⟩ = -1))

private def delimit (l : List Bool) : List Bool :=
  l.flatMap (fun b => [true, b]) ++ [false]

private abbrev is2SC {n : ℕ} (B : Fin n → Fin n → Bool) : Prop :=
  4 ≤ n ∧ ∀ w u v : Fin n, u ≠ w → v ≠ w →
    Relation.ReflTransGen (fun i j => i ≠ w ∧ j ≠ w ∧ B i j = true) u v

private abbrev isSplit {n n1 n2 : ℕ} (B : Fin n → Fin n → Bool) (B1 : Fin n1 → Fin n1 → Bool)
    (B2 : Fin n2 → Fin n2 → Bool) (inX : Fin n → Bool) (w : Fin n)
    (e1 : Fin n1 ≃ {i : Fin n // inX i = true ∨ i = w}) (w1 : Fin n1)
    (e2 : Fin n2 ≃ {i : Fin n // i = w ∨ inX i = false}) (w2 : Fin n2) : Prop :=
  inX w = false ∧ (e1 w1).1 = w ∧ (e2 w2).1 = w ∧
  (∀ x y, inX x = true → y ≠ w → inX y = false → B x y = false) ∧
  (B1 = fun a b => if a = w1 then decide (∃ i, inX i = false ∧ B i (e1 b).1 = true) else B (e1 a).1 (e1 b).1) ∧
  (B2 = fun a b => if b = w2 then decide (∃ j, (inX j = true ∨ j = w) ∧ B (e2 a).1 j = true) else B (e2 a).1 (e2 b).1)

private abbrev sgn {n : ℕ} (B : Fin n → Fin n → Bool) (S : Fin n → Fin n → ℤ) : Prop :=
  ∀ i j, (B i j = false → S i j = 0) ∧ (B i j = true → S i j = 1 ∨ S i j = -1)

private abbrev pack (ctx : List Bool) (qs : List (List Bool)) : List Bool :=
  delimit ctx ++ (qs.map delimit).flatten

private abbrev tcCase {N : ℕ} {sz : Fin N → ℕ} (nd : ∀ t : Fin N, Fin (sz t) → Fin (sz t) → Bool)
    (sig : ∀ t : Fin N, Fin (sz t) → Fin (sz t) → ℤ) (t : Fin N) : Prop :=
  ∃ i1 i2 inX w e1 w1 e2 w2, t.1 < i1.1 ∧ t.1 < i2.1 ∧ isSplit (nd t) (nd i1) (nd i2) inX w e1 w1 e2 w2 ∧
    (∀ i j, (nd t i j = false → sig t i j = 0) ∧ (i = j → sig t i j = 1)) ∧
    (∀ a b, nd t (e1 a).1 (e1 b).1 = true → sig t (e1 a).1 (e1 b).1 = sig i1 a b) ∧
    (∀ a b, nd t (e2 a).1 (e2 b).1 = true → sig t (e2 a).1 (e2 b).1 = sig i2 a b) ∧
    (∀ a b, (e2 a).1 ≠ w → (e1 b).1 ≠ w → nd t (e2 a).1 (e1 b).1 = true →
      sig t (e2 a).1 (e1 b).1 = sig i1 w1 b * sig i2 a w2)

/-- A recorded tight-cut split of node `t` into two nodes `i1`, `i2`. -/
private structure SplitD {N : ℕ} (sz : Fin N → ℕ) (t : Fin N) where
  i1 : Fin N
  i2 : Fin N
  inX : Fin (sz t) → Bool
  w : Fin (sz t)
  e1 : Fin (sz i1) ≃ {i : Fin (sz t) // inX i = true ∨ i = w}
  w1 : Fin (sz i1)
  e2 : Fin (sz i2) ≃ {i : Fin (sz t) // i = w ∨ inX i = false}
  w2 : Fin (sz i2)

/-- A decomposition record for an `m × m` matrix. -/
private structure Dec (m : ℕ) where
  N : ℕ
  r : ℕ
  sz : Fin N → ℕ
  nd : ∀ t : Fin N, Fin (sz t) → Fin (sz t) → Bool
  sid : Fin r → Fin N
  emb : ∀ c : Fin r, Fin (sz (sid c)) ↪ Fin m
  spl : ∀ t : Fin N, Option (SplitD sz t)

private def natE (n : ℕ) : List Bool := List.replicate n true ++ [false]

private def splitE {N : ℕ} {sz : Fin N → ℕ} {t : Fin N} : Option (SplitD sz t) → List Bool
  | none => [false]
  | some s => true :: (natE s.i1.1 ++ natE s.i2.1 ++ List.ofFn s.inX ++ natE s.w.1 ++
      (List.ofFn fun a => natE (s.e1 a).1.1).flatten ++ natE s.w1.1 ++
      (List.ofFn fun a => natE (s.e2 a).1.1).flatten ++ natE s.w2.1)

/-- The context string: the matrix, then all sizes, then nodes with their splits, then SCC blocks. -/
private def encD {m : ℕ} (A : Fin m → Fin m → Bool) (D : Dec m) : List Bool :=
  encode A ++ natE D.N ++ natE D.r ++ (List.ofFn fun t => natE (D.sz t)).flatten ++
    (List.ofFn fun t => encode (D.nd t) ++ splitE (D.spl t)).flatten ++
    (List.ofFn fun c => natE (D.sid c).1 ++ (List.ofFn fun a => natE (D.emb c a).1).flatten).flatten

private abbrev Valid {m : ℕ} (A : Fin m → Fin m → Bool) (D : Dec m) : Prop :=
  (∀ u, ∃ c, u ∈ Set.range (D.emb c)) ∧
  (∀ c, ∃ u, ∀ v, Relation.ReflTransGen (fun i j => A i j = true) u v ∧
    Relation.ReflTransGen (fun i j => A i j = true) v u ↔ v ∈ Set.range (D.emb c)) ∧
  (∀ c, D.nd (D.sid c) = fun a b => A (D.emb c a) (D.emb c b)) ∧
  (∀ t : Fin D.N, (∃ c, D.sid c = t) ∨ ∃ p i1 i2 inX w e1 w1 e2 w2,
    p.1 < i1.1 ∧ p.1 < i2.1 ∧ (t = i1 ∨ t = i2) ∧ isSplit (D.nd p) (D.nd i1) (D.nd i2) inX w e1 w1 e2 w2) ∧
  (∀ c c' a b, D.emb c a = D.emb c' b → c = c') ∧
  (∀ t i, D.nd t i i = true) ∧
  (∀ t, D.sz t ≤ 3 ∨ is2SC (D.nd t) ∨ ∃ s, D.spl t = some s ∧ t.1 < s.i1.1 ∧ t.1 < s.i2.1 ∧
    isSplit (D.nd t) (D.nd s.i1) (D.nd s.i2) s.inX s.w s.e1 s.w1 s.e2 s.w2)

private abbrev FinOK {m : ℕ} (A : Fin m → Fin m → Bool) (N : ℕ) (sz : Fin N → ℕ)
    (nd : ∀ t : Fin N, Fin (sz t) → Fin (sz t) → Bool) (r : ℕ) (sid : Fin r → Fin N)
    (emb : ∀ c : Fin r, Fin (sz (sid c)) ↪ Fin m) (fin : List Bool → List Bool) (ctx : List Bool) : Prop :=
  ∀ res : Fin N → List Bool,
    (∀ t, is2SC (nd t) → (∃ S, sgn (nd t) S ∧ res t = true :: encS S) ∨ res t = false :: []) →
    ((∃ t, (sz t = 3 ∧ ∀ a b, nd t a b = true) ∨ (is2SC (nd t) ∧ res t = false :: [])) →
      fin (pack ctx (List.ofFn res)) = false :: true :: encode A) ∧
    ((∀ t, ¬(sz t = 3 ∧ ∀ a b, nd t a b = true) ∧ ¬(is2SC (nd t) ∧ res t = false :: [])) →
      ∃ (sig : ∀ t : Fin N, Fin (sz t) → Fin (sz t) → ℤ) (S : Fin m → Fin m → ℤ),
        (∀ t, (sz t ≤ 3 ∧ sgn (nd t) (sig t) ∧ Matrix.det (sig t) = matchings (nd t) ∧ ∀ i, sig t i i = 1) ∨
          (is2SC (nd t) ∧ ∃ S0, sgn (nd t) S0 ∧ res t = true :: encS S0 ∧ sig t = fun i j => S0 i i * S0 i j) ∨
          tcCase nd sig t) ∧
        (∀ i j, A i j = false → S i j = 0) ∧ (∀ c a b, S (emb c a) (emb c b) = sig (sid c) a b) ∧
        fin (pack ctx (List.ofFn res)) = true :: encS S)

def H1 : Prop :=
  ∃ emit : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id emit) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool), 8 ≤ m → (∀ i, A i i = true) → 2 ≤ matchings A →
      (∀ i j, A i j = true → ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i = j) →
      ∃ D : Dec m, Valid A D ∧
        emit (encode A) = true :: pack (encD A D) (List.ofFn fun t : Fin D.N => encode (D.nd t))

def H2 : Prop :=
  ∃ fin : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id fin) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool) (D : Dec m), 8 ≤ m → (∀ i, A i i = true) → 2 ≤ matchings A →
      (∀ i j, A i j = true → ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i = j) →
      Valid A D → FinOK A D.N D.sz D.nd D.r D.sid D.emb fin (encD A D)

theorem main : H1 → H2 → OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨emit, hemit, hE⟩ ⟨fin, hfin, hF⟩
  refine ⟨emit, fin, hemit, hfin, ?_⟩
  intro m A hm hd hm2 hcov
  obtain ⟨D, hV, hemit_eq⟩ := hE m A hm hd hm2 hcov
  have hFD := hF m A D hm hd hm2 hcov hV
  obtain ⟨h1, h2, h3, h4, -, -, -⟩ := hV
  exact ⟨D.N, D.r, D.sz, D.nd, D.sid, D.emb, encD A D, h1, h2, h3, h4, hemit_eq, hFD⟩

end OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1
