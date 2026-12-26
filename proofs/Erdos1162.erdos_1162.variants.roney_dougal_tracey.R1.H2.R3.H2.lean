import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3
import Mathlib

-- Credit: @bigdegenenergy

/-!
Elementary proof of `Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R3.H2`:
For every `δ > 0`, every uniprimitive permutation group `B ≤ S_n` of sufficiently large degree `n`
satisfies `log₂ |B| ≤ δ * n / log₂ n` (in fact `O(n^(3/4) (log n)^2)`, following Babai 1981).

Proof outline (pure Finset combinatorics, zero CFSG):
1. Define the universal distinguishing set `D x y := {z | ¬ ∃ g : B, g • x = y ∧ g • z = z}`.
   It is symmetric, `B`-invariant, satisfies the triangle inequality `D u v ⊆ D u w ∪ D w v`,
   and subsumes both symmetric differences of any `B`-invariant relation and distance inequalities
   in any `B`-invariant graph.
2. Since `B` is uniprimitive, pick a nontrivial `B_0`-orbit `Δ` of size `d₀ ≤ (n - 1) / 2`.
   Either `n ≤ 16 * d₀^2`, or taking a distance ball in the connected orbital graph of `Δ`
   produces a `B`-invariant relation `R` with `2 * d ≤ n` and `n ≤ 16 * d^2`.
3. Double counting gives a pair `(u, v)` with `d ≤ (D u v).card`.
   Let `m = min_{x ≠ y} (D x y).card`, achieved at `(x*, y*)`, and let `H*` be the connected
   orbital graph of `{x*, y*}` of diameter `L`.
   Along a shortest path of length `L`, every vertex distinguishes the first edge, so `L + 1 ≤ m`.
   Along a shortest path from `u` to `v`, the triangle inequality gives `d ≤ L * m ≤ m^2`.
   Hence `n ≤ 16 * m^4`.
4. A greedy hitting set of size `t ≤ 2 n ln n / m + 2 = O(n^(3/4) log n)` forms a base of `B`,
   so `|B| ≤ n^t` and `log₂ |B| ≤ t * log₂ n = O(n^(3/4) (log n)^2) = o(n / log₂ n)`.
-/

namespace OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H2

open Filter Finset
open scoped Classical

section GraphDist

variable {n : ℕ}

/-- Existence of a walk of length at most `k` from `u` to `v` in `adj`. -/
private def HasWalkLe (adj : Fin n → Fin n → Prop) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => HasWalkLe adj k u v ∨ ∃ w : Fin n, HasWalkLe adj k u w ∧ adj w v

private lemma hasWalkLe_mono {adj : Fin n → Fin n → Prop} {k m : ℕ} (hkm : k ≤ m)
    {u v : Fin n} (h : HasWalkLe adj k u v) : HasWalkLe adj m u v := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private lemma hasWalkLe_refl (adj : Fin n → Fin n → Prop) (k : ℕ) (u : Fin n) :
    HasWalkLe adj k u u :=
  hasWalkLe_mono (Nat.zero_le k) rfl

private lemma hasWalkLe_trans {adj : Fin n → Fin n → Prop} {k1 k2 : ℕ} {u v w : Fin n}
    (h1 : HasWalkLe adj k1 u v) (h2 : HasWalkLe adj k2 v w) :
    HasWalkLe adj (k1 + k2) u w := by
  induction k2 generalizing w with
  | zero =>
    change v = w at h2
    subst h2; simpa using h1
  | succ k2 ih =>
    rcases h2 with h2 | ⟨z, hz, hzw⟩
    · exact hasWalkLe_mono (by omega) (ih h2)
    · rw [← Nat.add_assoc]
      exact Or.inr ⟨z, ih hz, hzw⟩

private lemma hasWalkLe_symm {adj : Fin n → Fin n → Prop}
    (hsym : ∀ x y, adj x y → adj y x) {k : ℕ} {u v : Fin n}
    (h : HasWalkLe adj k u v) : HasWalkLe adj k v u := by
  induction k generalizing v with
  | zero => exact h.symm
  | succ k ih =>
    rcases h with h | ⟨w, hw, hwv⟩
    · exact Or.inl (ih h)
    · have h1 : HasWalkLe adj 1 v w := Or.inr ⟨v, rfl, hsym w v hwv⟩
      have h2 : HasWalkLe adj k w u := ih hw
      have h3 := hasWalkLe_trans h1 h2
      rwa [Nat.add_comm] at h3

private lemma hasWalkLe_of_reflTransGen {adj : Fin n → Fin n → Prop} {u v : Fin n}
    (h : Relation.ReflTransGen adj u v) : ∃ k : ℕ, HasWalkLe adj k u v := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hab ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, Or.inr ⟨_, hk, hab⟩⟩

private lemma reflTransGen_of_hasWalkLe {adj : Fin n → Fin n → Prop} {k : ℕ} {u v : Fin n}
    (h : HasWalkLe adj k u v) : Relation.ReflTransGen adj u v := by
  induction k generalizing v with
  | zero => rw [h]
  | succ k ih =>
    rcases h with h | ⟨w, hw, hwv⟩
    · exact ih h
    · exact (ih hw).tail hwv

private lemma hasWalkLe_inv {B : Subgroup (Equiv.Perm (Fin n))} {adj : Fin n → Fin n → Prop}
    (hinv : ∀ g : B, ∀ x y, adj (g • x) (g • y) ↔ adj x y)
    (g : B) {k : ℕ} {u v : Fin n} :
    HasWalkLe adj k (g • u) (g • v) ↔ HasWalkLe adj k u v := by
  induction k generalizing v with
  | zero =>
    change g • u = g • v ↔ u = v
    exact ⟨fun h => by simpa using congrArg (g⁻¹ • ·) h, fun h => by rw [h]⟩
  | succ k ih =>
    constructor
    · rintro (h | ⟨w, hw, hwv⟩)
      · exact Or.inl (ih.mp h)
      · refine Or.inr ⟨g⁻¹ • w, ?_, ?_⟩
        · exact ih.mp (by simpa using hw)
        · exact (hinv g (g⁻¹ • w) v).mp (by simpa using hwv)
    · rintro (h | ⟨w, hw, hwv⟩)
      · exact Or.inl (ih.mpr h)
      · exact Or.inr ⟨g • w, ih.mpr hw, (hinv g w v).mpr hwv⟩

private lemma connected_of_isPreprimitive {B : Subgroup (Equiv.Perm (Fin n))}
    [MulAction.IsPreprimitive B (Fin n)] {adj : Fin n → Fin n → Prop}
    (hsym : ∀ x y, adj x y → adj y x)
    (hinv : ∀ g : B, ∀ x y, adj (g • x) (g • y) ↔ adj x y)
    (hne : ∃ x y : Fin n, x ≠ y ∧ adj x y) :
    ∀ u v : Fin n, ∃ k : ℕ, HasWalkLe adj k u v := by
  obtain ⟨x0, y0, hne0, hadj0⟩ := hne
  let C : Set (Fin n) := {y | Relation.ReflTransGen adj x0 y}
  have hrtg_symm : ∀ a b, Relation.ReflTransGen adj a b → Relation.ReflTransGen adj b a := by
    intro a b h
    obtain ⟨k, hk⟩ := hasWalkLe_of_reflTransGen h
    exact reflTransGen_of_hasWalkLe (hasWalkLe_symm hsym hk)
  have hrtg_smul : ∀ (g : B) (a b : Fin n),
      Relation.ReflTransGen adj (g • a) (g • b) ↔ Relation.ReflTransGen adj a b := by
    intro g a b
    constructor <;> intro h
    · obtain ⟨k, hk⟩ := hasWalkLe_of_reflTransGen h
      exact reflTransGen_of_hasWalkLe ((hasWalkLe_inv hinv g).mp hk)
    · obtain ⟨k, hk⟩ := hasWalkLe_of_reflTransGen h
      exact reflTransGen_of_hasWalkLe ((hasWalkLe_inv hinv g).mpr hk)
  have hblock : MulAction.IsBlock B C := by
    rw [MulAction.isBlock_iff_smul_eq_of_nonempty]
    rintro g ⟨w, ⟨a, ha, rfl⟩, hwC⟩
    have hgx0 : Relation.ReflTransGen adj x0 (g • x0) :=
      hwC.trans (hrtg_symm _ _ ((hrtg_smul g x0 a).mpr ha))
    ext z
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hgx0.trans ((hrtg_smul g x0 b).mpr hb)
    · intro hz
      refine ⟨g⁻¹ • z, ?_, by simp⟩
      have h1 : Relation.ReflTransGen adj (g • x0) z := (hrtg_symm _ _ hgx0).trans hz
      exact (hrtg_smul g x0 (g⁻¹ • z)).mp (by simpa using h1)
  have hCuniv : C = Set.univ := by
    rcases MulAction.IsPreprimitive.isTrivialBlock_of_isBlock hblock with hsub | huniv
    · exfalso
      exact hne0 (hsub (Relation.ReflTransGen.refl) (Relation.ReflTransGen.single hadj0))
    · exact huniv
  intro u v
  have hu : Relation.ReflTransGen adj x0 u := by change u ∈ C; rw [hCuniv]; trivial
  have hv : Relation.ReflTransGen adj x0 v := by change v ∈ C; rw [hCuniv]; trivial
  exact hasWalkLe_of_reflTransGen ((hrtg_symm _ _ hu).trans hv)

private noncomputable def graphDist (adj : Fin n → Fin n → Prop)
    (hconn : ∀ u v : Fin n, ∃ k : ℕ, HasWalkLe adj k u v) (u v : Fin n) : ℕ := by
  classical
  exact Nat.find (hconn u v)

private lemma graphDist_spec {adj : Fin n → Fin n → Prop}
    (hconn : ∀ u v : Fin n, ∃ k : ℕ, HasWalkLe adj k u v) (u v : Fin n) :
    HasWalkLe adj (graphDist adj hconn u v) u v := by
  classical
  exact Nat.find_spec (hconn u v)

private lemma graphDist_le {adj : Fin n → Fin n → Prop}
    (hconn : ∀ u v : Fin n, ∃ k : ℕ, HasWalkLe adj k u v) {u v : Fin n} {k : ℕ}
    (h : HasWalkLe adj k u v) : graphDist adj hconn u v ≤ k := by
  classical
  exact Nat.find_min' (hconn u v) h

private lemma graphDist_eq_zero_iff {adj : Fin n → Fin n → Prop}
    (hconn : ∀ u v : Fin n, ∃ k : ℕ, HasWalkLe adj k u v) (u v : Fin n) :
    graphDist adj hconn u v = 0 ↔ u = v := by
  constructor
  · intro h
    have hs := graphDist_spec hconn u v
    rw [h] at hs
    exact hs
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (graphDist_le hconn (k := 0) rfl)

private lemma graphDist_triangle {adj : Fin n → Fin n → Prop}
    (hconn : ∀ u v : Fin n, ∃ k : ℕ, HasWalkLe adj k u v) (u v w : Fin n) :
    graphDist adj hconn u w ≤ graphDist adj hconn u v + graphDist adj hconn v w :=
  graphDist_le hconn (hasWalkLe_trans (graphDist_spec hconn u v) (graphDist_spec hconn v w))

private lemma graphDist_symm {adj : Fin n → Fin n → Prop}
    (hsym : ∀ x y, adj x y → adj y x)
    (hconn : ∀ u v : Fin n, ∃ k : ℕ, HasWalkLe adj k u v) (u v : Fin n) :
    graphDist adj hconn u v = graphDist adj hconn v u :=
  le_antisymm
    (graphDist_le hconn (hasWalkLe_symm hsym (graphDist_spec hconn v u)))
    (graphDist_le hconn (hasWalkLe_symm hsym (graphDist_spec hconn u v)))

private lemma graphDist_inv {B : Subgroup (Equiv.Perm (Fin n))} {adj : Fin n → Fin n → Prop}
    (hinv : ∀ g : B, ∀ x y, adj (g • x) (g • y) ↔ adj x y)
    (hconn : ∀ u v : Fin n, ∃ k : ℕ, HasWalkLe adj k u v) (g : B) (u v : Fin n) :
    graphDist adj hconn (g • u) (g • v) = graphDist adj hconn u v :=
  le_antisymm
    (graphDist_le hconn ((hasWalkLe_inv hinv g).mpr (graphDist_spec hconn u v)))
    (graphDist_le hconn ((hasWalkLe_inv hinv g).mp (graphDist_spec hconn (g • u) (g • v))))

private lemma graphDist_le_n {adj : Fin n → Fin n → Prop}
    (hconn : ∀ u v : Fin n, ∃ k : ℕ, HasWalkLe adj k u v) (u v : Fin n) :
    graphDist adj hconn u v ≤ n := by
  classical
  -- Any shortest walk visits distinct vertices; more simply, ball size grows strictly until it reaches v
  have hgrow : ∀ k : ℕ,
      (∃ w, graphDist adj hconn u w = k) →
      k + 1 ≤ (Finset.univ.filter (fun w => graphDist adj hconn u w ≤ k)).card := by
    intro k
    induction k with
    | zero =>
      rintro ⟨w, hw⟩
      have hmem : u ∈ Finset.univ.filter (fun w => graphDist adj hconn u w ≤ 0) := by
        simp [(graphDist_eq_zero_iff hconn u u).mpr rfl]
      exact Finset.card_pos.mpr ⟨u, hmem⟩
    | succ k ih =>
      rintro ⟨w, hw⟩
      have hwalk := graphDist_spec hconn u w
      rw [hw] at hwalk
      rcases hwalk with hprev | ⟨z, hz, hzw⟩
      · have := graphDist_le hconn hprev; omega
      · have hdz : graphDist adj hconn u z = k := by
          have h1 : graphDist adj hconn u z ≤ k := graphDist_le hconn hz
          have h2 : graphDist adj hconn u w ≤ graphDist adj hconn u z + 1 :=
            graphDist_le hconn (Or.inr ⟨z, graphDist_spec hconn u z, hzw⟩)
          omega
        have hk := ih ⟨z, hdz⟩
        have hsub : Finset.univ.filter (fun x => graphDist adj hconn u x ≤ k) ⊂
            Finset.univ.filter (fun x => graphDist adj hconn u x ≤ k + 1) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨w, ?_, ?_⟩
            · simp [hw]
            · simp [hw]
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            omega
        have hlt := Finset.card_lt_card hsub
        omega
  have h1 := hgrow (graphDist adj hconn u v) ⟨v, rfl⟩
  have h2 : (Finset.univ.filter (fun w => graphDist adj hconn u w ≤ graphDist adj hconn u v)).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun w => graphDist adj hconn u w ≤ graphDist adj hconn u v))
  omega

private lemma exists_geodesic {adj : Fin n → Fin n → Prop}
    (hconn : ∀ u v : Fin n, ∃ k : ℕ, HasWalkLe adj k u v) (u v : Fin n) :
    ∃ f : Fin (graphDist adj hconn u v + 1) → Fin n,
      f ⟨0, by omega⟩ = u ∧
      (∀ i : Fin (graphDist adj hconn u v + 1), graphDist adj hconn u (f i) = i.val) ∧
      (∀ i : ℕ, (hi : i < graphDist adj hconn u v) →
        adj (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) := by
  set d := graphDist adj hconn u v with hd_def
  have haux : ∀ k : ℕ, ∀ w : Fin n, graphDist adj hconn u w = k →
      ∃ f : Fin (k + 1) → Fin n,
        f ⟨0, by omega⟩ = u ∧
        f ⟨k, by omega⟩ = w ∧
        (∀ i : Fin (k + 1), graphDist adj hconn u (f i) = i.val) ∧
        (∀ i : ℕ, (hi : i < k) → adj (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) := by
    intro k
    induction k with
    | zero =>
      intro w hw
      have hwu : u = w := (graphDist_eq_zero_iff hconn u w).mp hw
      subst hwu
      refine ⟨fun _ => u, rfl, rfl, fun i => ?_, fun i hi => by omega⟩
      have hi0 : i.val = 0 := by omega
      rw [hi0]; exact (graphDist_eq_zero_iff hconn u u).mpr rfl
    | succ k ih =>
      intro w hw
      have hwalk := graphDist_spec hconn u w
      rw [hw] at hwalk
      rcases hwalk with hprev | ⟨z, hz, hzw⟩
      · exfalso; have := graphDist_le hconn hprev; omega
      · have hdz : graphDist adj hconn u z = k := by
          have h1 : graphDist adj hconn u z ≤ k := graphDist_le hconn hz
          have h2 : graphDist adj hconn u w ≤ graphDist adj hconn u z + 1 :=
            graphDist_le hconn (Or.inr ⟨z, graphDist_spec hconn u z, hzw⟩)
          omega
        obtain ⟨f, hf0, hfk, hfdist, hfadj⟩ := ih z hdz
        let f' : Fin (k + 2) → Fin n := fun i =>
          if h : i.val ≤ k then f ⟨i.val, by omega⟩ else w
        refine ⟨f', ?_, ?_, ?_, ?_⟩
        · dsimp only [f']; rw [dif_pos (Nat.zero_le k)]; exact hf0
        · dsimp only [f']; rw [dif_neg (by omega : ¬ k + 1 ≤ k)]
        · intro i
          dsimp only [f']
          split_ifs with h
          · exact hfdist ⟨i.val, by omega⟩
          · have hik : i.val = k + 1 := by omega
            rw [hik]; exact hw
        · intro i hi
          dsimp only [f']
          by_cases hik : i < k
          · simp only [dif_pos (by omega : i ≤ k), dif_pos (by omega : i + 1 ≤ k)]
            exact hfadj i hik
          · have hik' : i = k := by omega
            simp only [dif_pos (by omega : i ≤ k), dif_neg (by omega : ¬ i + 1 ≤ k)]
            have hfi : f ⟨i, by omega⟩ = z := by
              have : (⟨i, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hik'
              rw [this]; exact hfk
            rw [hfi]
            exact hzw
  obtain ⟨f, hf0, _, hfdist, hfadj⟩ := haux d v rfl
  exact ⟨f, hf0, hfdist, hfadj⟩

end GraphDist

section UniprimitiveBound

variable {n : ℕ} (B : Subgroup (Equiv.Perm (Fin n)))

/-- Universal distinguishing set for a pair `(x, y)`. -/
private noncomputable def distSet (x y : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun z => ¬ ∃ g : B, g • x = y ∧ g • z = z)

private lemma mem_distSet {x y z : Fin n} :
    z ∈ distSet B x y ↔ ¬ ∃ g : B, g • x = y ∧ g • z = z := by
  classical
  simp [distSet]

private lemma distSet_symm (x y : Fin n) : distSet B x y = distSet B y x := by
  ext z
  simp only [mem_distSet]
  constructor <;> intro h ⟨g, h1, h2⟩ <;> apply h
  · exact ⟨g⁻¹, by rw [← h1, inv_smul_smul], by conv_lhs => rw [← h2]; exact inv_smul_smul g z⟩
  · exact ⟨g⁻¹, by rw [← h1, inv_smul_smul], by conv_lhs => rw [← h2]; exact inv_smul_smul g z⟩

private lemma distSet_card_smul (g : B) (x y : Fin n) :
    (distSet B (g • x) (g • y)).card = (distSet B x y).card := by
  refine Finset.card_bij (fun z _ => g⁻¹ • z) ?_ ?_ ?_
  · intro z hz
    rw [mem_distSet] at hz ⊢
    rintro ⟨h, h1, h2⟩
    apply hz
    refine ⟨g * h * g⁻¹, ?_, ?_⟩
    · rw [mul_smul, mul_smul, inv_smul_smul, h1]
    · rw [mul_smul, mul_smul, h2, smul_inv_smul]
  · intro a _ b _ h
    simpa using congrArg (g • ·) h
  · intro z hz
    refine ⟨g • z, ?_, by simp⟩
    rw [mem_distSet] at hz ⊢
    rintro ⟨h, h1, h2⟩
    apply hz
    refine ⟨g⁻¹ * h * g, ?_, ?_⟩
    · rw [mul_smul, mul_smul, h1, inv_smul_smul]
    · rw [mul_smul, mul_smul, h2, inv_smul_smul]

private lemma distSet_triangle (u v w : Fin n) :
    (distSet B u w).card ≤ (distSet B u v).card + (distSet B v w).card := by
  classical
  have hsub : distSet B u w ⊆ distSet B u v ∪ distSet B v w := by
    intro z hz
    rw [Finset.mem_union, mem_distSet, mem_distSet]
    rw [mem_distSet] at hz
    by_contra h
    push_neg at h
    obtain ⟨⟨g1, h1x, h1z⟩, ⟨g2, h2x, h2z⟩⟩ := h
    apply hz
    exact ⟨g2 * g1, by rw [mul_smul, h1x, h2x], by rw [mul_smul, h1z, h2z]⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma distSet_walk_bound {adj : Fin n → Fin n → Prop} {m : ℕ}
    (hm : ∀ a b, adj a b → (distSet B a b).card ≤ m)
    {k : ℕ} {u v : Fin n} (hwalk : HasWalkLe adj k u v) :
    (distSet B u v).card ≤ k * m := by
  induction k generalizing v with
  | zero =>
    change u = v at hwalk
    subst hwalk
    have hempty : distSet B u u = ∅ := by
      ext z; simp only [mem_distSet, Finset.notMem_empty, iff_false, not_not]
      exact ⟨1, by simp, by simp⟩
    rw [hempty]; simp
  | succ k ih =>
    rcases hwalk with h | ⟨w, hw, hwv⟩
    · exact (ih h).trans (Nat.mul_le_mul_right m (Nat.le_succ k))
    · calc (distSet B u v).card ≤ (distSet B u w).card + (distSet B w v).card :=
              distSet_triangle B u w v
        _ ≤ k * m + m := Nat.add_le_add (ih hw) (hm w v hwv)
        _ = (k + 1) * m := by ring

private lemma card_le_of_hitting_distSet (S : Finset (Fin n))
    (hhit : ∀ x y : Fin n, x ≠ y → ∃ z ∈ S, z ∈ distSet B x y) :
    Nat.card B ≤ n ^ S.card := by
  let f : B → (S → Fin n) := fun g z => g • z.1
  have hinj : Function.Injective f := by
    intro g1 g2 h
    have hfix : ∀ z ∈ S, (g2⁻¹ * g1) • z = z := by
      intro z hz
      have h1 : g1 • z = g2 • z := congrFun h ⟨z, hz⟩
      rw [mul_smul, h1, inv_smul_smul]
    have heq : g2⁻¹ * g1 = 1 := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      by_contra hne
      have hne' : x ≠ (g2⁻¹ * g1) • x := fun h => hne h.symm
      obtain ⟨z, hzS, hzD⟩ := hhit x ((g2⁻¹ * g1) • x) hne'
      exact (mem_distSet B).mp hzD ⟨g2⁻¹ * g1, rfl, hfix z hzS⟩
    have := congrArg (g2 * ·) heq
    simpa [mul_assoc] using this
  calc Nat.card B ≤ Nat.card (S → Fin n) := Nat.card_le_card_of_injective f hinj
    _ = n ^ S.card := by simp [Nat.card_fun, Nat.card_fin]

private lemma exists_balanced_rel [MulAction.IsPreprimitive B (Fin n)]
    (hnot2 : ¬ MulAction.IsMultiplyPretransitive B (Fin n) 2) (hn : 4 ≤ n) :
    ∃ (R : Fin n → Fin n → Prop) (d : ℕ),
      (∀ g : B, ∀ x y, R (g • x) (g • y) ↔ R x y) ∧
      (∀ x : Fin n, (Finset.univ.filter (fun y => R x y)).card = d) ∧
      2 * d ≤ n ∧ n ≤ 16 * d ^ 2 := by
  let x0 : Fin n := ⟨0, by omega⟩
  let stab : Subgroup B := MulAction.stabilizer B x0
  have hnot_trans : ∃ y1 y2 : Fin n, y1 ≠ x0 ∧ y2 ≠ x0 ∧
      ¬ ∃ g : stab, g • y1 = y2 := by
    by_contra hall
    push_neg at hall
    apply hnot2
    rw [MulAction.is_two_pretransitive_iff]
    intro a b c d hab hcd
    obtain ⟨g1, hg1⟩ := MulAction.exists_smul_eq B a x0
    obtain ⟨g2, hg2⟩ := MulAction.exists_smul_eq B c x0
    have hb' : g1 • b ≠ x0 := fun h =>
      hab (by have := congrArg (g1⁻¹ • ·) (hg1.trans h.symm); simpa using this)
    have hd' : g2 • d ≠ x0 := fun h =>
      hcd (by have := congrArg (g2⁻¹ • ·) (hg2.trans h.symm); simpa using this)
    obtain ⟨s, hs⟩ := hall (g1 • b) (g2 • d) hb' hd'
    refine ⟨g2⁻¹ * s.1 * g1, ?_, ?_⟩
    · have hs0 : s.1 • x0 = x0 := s.2
      rw [mul_smul, mul_smul, hg1, hs0, ← hg2, inv_smul_smul]
    · rw [mul_smul, mul_smul]
      change g2⁻¹ • (s • (g1 • b)) = d
      rw [hs, inv_smul_smul]
  obtain ⟨y1, y2, hy1, hy2, hdisj_orb⟩ := hnot_trans
  let O1 : Finset (Fin n) := Finset.univ.filter (fun y => ∃ g : stab, g • y1 = y)
  let O2 : Finset (Fin n) := Finset.univ.filter (fun y => ∃ g : stab, g • y2 = y)
  have hO1_ne : O1.Nonempty := ⟨y1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, one_smul _ _⟩⟩⟩
  have hO2_ne : O2.Nonempty := ⟨y2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, one_smul _ _⟩⟩⟩
  have hO1_no0 : x0 ∉ O1 := by
    simp only [O1, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨g, hg⟩
    apply hy1
    have hg0 : g.1 • x0 = x0 := g.2
    have : g.1 • y1 = g.1 • x0 := by rw [hg0]; exact hg
    simpa using congrArg (g.1⁻¹ • ·) this
  have hO2_no0 : x0 ∉ O2 := by
    simp only [O2, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨g, hg⟩
    apply hy2
    have hg0 : g.1 • x0 = x0 := g.2
    have : g.1 • y2 = g.1 • x0 := by rw [hg0]; exact hg
    simpa using congrArg (g.1⁻¹ • ·) this
  have hdisj : Disjoint O1 O2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [O1, O2, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
    obtain ⟨g1, hg1⟩ := hz1
    obtain ⟨g2, hg2⟩ := hz2
    apply hdisj_orb
    refine ⟨g2⁻¹ * g1, ?_⟩
    rw [mul_smul, hg1, ← hg2, inv_smul_smul]
  have hsum_le : O1.card + O2.card ≤ n - 1 := by
    have hsub : O1 ∪ O2 ⊆ Finset.univ.erase x0 := by
      intro z hz
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ z⟩
      rcases Finset.mem_union.mp hz with h | h
      · exact fun heq => hO1_no0 (heq ▸ h)
      · exact fun heq => hO2_no0 (heq ▸ h)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ x0),
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hΔ : ∃ Δ : Finset (Fin n), Δ.Nonempty ∧ x0 ∉ Δ ∧ 2 * Δ.card ≤ n - 1 ∧
      (∀ g : B, g • x0 = x0 → ∀ y, y ∈ Δ ↔ g • y ∈ Δ) := by
    by_cases h12 : O1.card ≤ O2.card
    · refine ⟨O1, hO1_ne, hO1_no0, by omega, fun g hg y => ?_⟩
      simp only [O1, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, rfl⟩; exact ⟨⟨g, hg⟩ * s, by rw [mul_smul]; rfl⟩
      · rintro ⟨s, hs⟩; refine ⟨⟨g, hg⟩⁻¹ * s, ?_⟩
        change g⁻¹ • (s.1 • y1) = y
        change s.1 • y1 = g • y at hs
        rw [hs, inv_smul_smul]
    · refine ⟨O2, hO2_ne, hO2_no0, by omega, fun g hg y => ?_⟩
      simp only [O2, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, rfl⟩; exact ⟨⟨g, hg⟩ * s, by rw [mul_smul]; rfl⟩
      · rintro ⟨s, hs⟩; refine ⟨⟨g, hg⟩⁻¹ * s, ?_⟩
        change g⁻¹ • (s.1 • y2) = y
        change s.1 • y2 = g • y at hs
        rw [hs, inv_smul_smul]
  obtain ⟨Δ, hΔ_ne, hΔ_no0, hΔ_le, hΔ_stab⟩ := hΔ
  let d0 := Δ.card
  have hd0_pos : 1 ≤ d0 := Finset.card_pos.mpr hΔ_ne
  let R0 (x y : Fin n) : Prop := ∃ g : B, g • x = x0 ∧ g • y ∈ Δ
  have hR0_inv : ∀ g : B, ∀ x y, R0 (g • x) (g • y) ↔ R0 x y := by
    intro g x y
    constructor
    · rintro ⟨h, h1, h2⟩
      exact ⟨h * g, by rw [mul_smul]; exact h1, by rw [mul_smul]; exact h2⟩
    · rintro ⟨h, h1, h2⟩
      exact ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul]; exact h1,
        by rw [mul_smul, inv_smul_smul]; exact h2⟩
  have hR0_x0 : ∀ y, R0 x0 y ↔ y ∈ Δ := by
    intro y
    constructor
    · rintro ⟨g, hg0, hgy⟩
      exact (hΔ_stab g hg0 y).mpr hgy
    · intro hy
      exact ⟨1, by simp, by simpa using hy⟩
  have hR0_card : ∀ x : Fin n, (Finset.univ.filter (fun y => R0 x y)).card = d0 := by
    intro x
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq B x x0
    have hbij : (Finset.univ.filter (fun y => R0 x y)).card =
        (Finset.univ.filter (fun y => R0 x0 y)).card := by
      refine Finset.card_bij (fun y _ => g • y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [← hg]; exact (hR0_inv g x y).mpr hy
      · intro a _ b _ h; simpa using congrArg (g⁻¹ • ·) h
      · intro y hy
        refine ⟨g⁻¹ • y, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [← hg] at hy
        exact (hR0_inv g x (g⁻¹ • y)).mp (by simpa using hy)
    rw [hbij]
    have heq : Finset.univ.filter (fun y => R0 x0 y) = Δ := by
      ext y; simp [hR0_x0]
    rw [heq]
  by_cases hbig : n ≤ 16 * d0 ^ 2
  · have h2d0 : 2 * d0 ≤ n := by omega
    refine ⟨R0, d0, hR0_inv, ?_, h2d0, hbig⟩
    intro x
    convert hR0_card x
  · -- Small degree d0: grow a distance ball in the undirected orbital graph E
    let E (x y : Fin n) : Prop := R0 x y ∨ R0 y x
    have hE_sym : ∀ x y, E x y → E y x := fun x y h => h.symm
    have hE_inv : ∀ g : B, ∀ x y, E (g • x) (g • y) ↔ E x y := fun g x y => by
      simp only [E, hR0_inv]
    have hE_ne : ∃ x y : Fin n, x ≠ y ∧ E x y := by
      obtain ⟨y, hy⟩ := hΔ_ne
      exact ⟨x0, y, fun h => hΔ_no0 (h ▸ hy), Or.inl ((hR0_x0 y).mpr hy)⟩
    have hE_conn := connected_of_isPreprimitive hE_sym hE_inv hE_ne
    -- Column sum of R0 equals d0 for every x
    have hR0_in_card : ∀ x : Fin n, (Finset.univ.filter (fun y => R0 y x)).card = d0 := by
      have hall_eq : ∀ x : Fin n, (Finset.univ.filter (fun y => R0 y x)).card =
          (Finset.univ.filter (fun y => R0 y x0)).card := by
        intro x
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq B x x0
        refine Finset.card_bij (fun y _ => g • y) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rw [← hg]; exact (hR0_inv g y x).mpr hy
        · intro a _ b _ h; simpa using congrArg (g⁻¹ • ·) h
        · intro y hy
          refine ⟨g⁻¹ • y, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rw [← hg] at hy
          exact (hR0_inv g (g⁻¹ • y) x).mp (by simpa using hy)
      have hsum : ∑ x : Fin n, (Finset.univ.filter (fun y => R0 y x)).card =
          ∑ x : Fin n, (Finset.univ.filter (fun y => R0 x y)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      have hlhs : ∑ x : Fin n, (Finset.univ.filter (fun y => R0 y x)).card =
          n * (Finset.univ.filter (fun y => R0 y x0)).card := by
        simp [hall_eq]
      have hrhs : ∑ x : Fin n, (Finset.univ.filter (fun y => R0 x y)).card = n * d0 := by
        simp [hR0_card]
      have heq0 : (Finset.univ.filter (fun y => R0 y x0)).card = d0 := by
        have hmul : n * (Finset.univ.filter (fun y => R0 y x0)).card = n * d0 := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
      intro x; rw [hall_eq x, heq0]
    have hE_deg : ∀ x : Fin n, (Finset.univ.filter (fun y => E x y)).card ≤ 2 * d0 := by
      intro x
      have hsub : Finset.univ.filter (fun y => E x y) ⊆
          Finset.univ.filter (fun y => R0 x y) ∪ Finset.univ.filter (fun y => R0 y x) := by
        intro y hy
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E] at hy ⊢
        exact hy
      calc (Finset.univ.filter (fun y => E x y)).card
          ≤ (Finset.univ.filter (fun y => R0 x y) ∪ Finset.univ.filter (fun y => R0 y x)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter (fun y => R0 x y)).card +
            (Finset.univ.filter (fun y => R0 y x)).card := Finset.card_union_le _ _
        _ = 2 * d0 := by rw [hR0_card x, hR0_in_card x]; ring
    let Ball (r : ℕ) (x : Fin n) : Finset (Fin n) :=
      Finset.univ.filter (fun y => graphDist E hE_conn x y ≤ r)
    have hBall_eq : ∀ r : ℕ, ∀ x : Fin n, (Ball r x).card = (Ball r x0).card := by
      intro r x
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq B x x0
      refine Finset.card_bij (fun y _ => g • y) ?_ ?_ ?_
      · intro y hy
        simp only [Ball, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [← hg, graphDist_inv hE_inv]; exact hy
      · intro a _ b _ h; simpa using congrArg (g⁻¹ • ·) h
      · intro y hy
        refine ⟨g⁻¹ • y, ?_, by simp⟩
        simp only [Ball, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [← hg] at hy
        rwa [← graphDist_inv hE_inv hE_conn g x (g⁻¹ • y), smul_inv_smul]
    have hBall0 : (Ball 0 x0).card = 1 := by
      have heq : Ball 0 x0 = {x0} := by
        ext y
        simp only [Ball, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Nat.le_zero, graphDist_eq_zero_iff]
        exact eq_comm
      rw [heq, Finset.card_singleton]
    have hBalln : (Ball n x0).card = n := by
      have heq : Ball n x0 = Finset.univ := by
        ext y
        simp only [Ball, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact graphDist_le_n hE_conn x0 y
      rw [heq, Finset.card_univ, Fintype.card_fin]
    have hBall_step : ∀ r : ℕ, (Ball (r + 1) x0).card ≤ (Ball r x0).card * (1 + 2 * d0) := by
      intro r
      have hsub : Ball (r + 1) x0 ⊆
          Ball r x0 ∪ (Ball r x0).biUnion (fun w => Finset.univ.filter (fun y => E w y)) := by
        intro y hy
        simp only [Ball, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hwalk := hasWalkLe_mono hy (graphDist_spec hE_conn x0 y)
        rcases hwalk with hprev | ⟨w, hw, hwy⟩
        · exact Finset.mem_union_left _ (by simp [Ball, graphDist_le hE_conn hprev])
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          exact ⟨w, by simp [Ball, graphDist_le hE_conn hw], by simp [hwy]⟩
      calc (Ball (r + 1) x0).card
          ≤ (Ball r x0 ∪ (Ball r x0).biUnion (fun w => Finset.univ.filter (fun y => E w y))).card :=
            Finset.card_le_card hsub
        _ ≤ (Ball r x0).card +
            ((Ball r x0).biUnion (fun w => Finset.univ.filter (fun y => E w y))).card :=
            Finset.card_union_le _ _
        _ ≤ (Ball r x0).card + ∑ w ∈ Ball r x0, (Finset.univ.filter (fun y => E w y)).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ (Ball r x0).card + ∑ _w ∈ Ball r x0, (2 * d0) :=
            Nat.add_le_add_left (Finset.sum_le_sum fun w _ => hE_deg w) _
        _ = (Ball r x0).card * (1 + 2 * d0) := by simp [Finset.sum_const]; ring
    have hex_jump : ∃ r : ℕ, 2 * (Ball r x0).card ≤ n ∧ n < 2 * (Ball (r + 1) x0).card := by
      have hex_big : ∃ r : ℕ, n < 2 * (Ball r x0).card := ⟨n, by rw [hBalln]; omega⟩
      let r1 := Nat.find hex_big
      have hr1_spec : n < 2 * (Ball r1 x0).card := Nat.find_spec hex_big
      have hr1_pos : 0 < r1 := by
        by_contra h0
        have hr0 : r1 = 0 := by omega
        rw [hr0, hBall0] at hr1_spec; omega
      have hprev : ¬ n < 2 * (Ball (r1 - 1) x0).card :=
        Nat.find_min hex_big (by omega : r1 - 1 < r1)
      refine ⟨r1 - 1, by omega, ?_⟩
      rwa [Nat.sub_add_cancel hr1_pos]
    obtain ⟨r, hr_le, hr_gt⟩ := hex_jump
    let R (x y : Fin n) : Prop := graphDist E hE_conn x y ≤ r
    let d := (Ball r x0).card
    have hR_inv : ∀ g : B, ∀ x y, R (g • x) (g • y) ↔ R x y := fun g x y => by
      simp only [R, graphDist_inv hE_inv]
    have hR_card : ∀ x : Fin n, (Finset.univ.filter (fun y => R x y)).card = d := hBall_eq r
    have hsq_bound : (1 + 2 * d0) ^ 2 < n := by
      have h1 : (1 + 2 * d0) ^ 2 ≤ (3 * d0) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (3 * d0) ^ 2 = 9 * d0 ^ 2 := by ring
      omega
    have hnd : n ≤ 16 * d ^ 2 := by
      have hstep := hBall_step r
      have h1 : n < 2 * (d * (1 + 2 * d0)) := lt_of_lt_of_le hr_gt (Nat.mul_le_mul_left 2 hstep)
      have h2 : n ^ 2 < (2 * (d * (1 + 2 * d0))) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
      have h3 : (2 * (d * (1 + 2 * d0))) ^ 2 = 4 * d ^ 2 * (1 + 2 * d0) ^ 2 := by ring
      have h4 : 4 * d ^ 2 * (1 + 2 * d0) ^ 2 ≤ 4 * d ^ 2 * n :=
        Nat.mul_le_mul_left (4 * d ^ 2) hsq_bound.le
      have h5 : n * n < (4 * d ^ 2) * n := by nlinarith
      have h6 : n < 4 * d ^ 2 := Nat.lt_of_mul_lt_mul_right h5
      omega
    refine ⟨R, d, hR_inv, ?_, hr_le, hnd⟩
    intro x
    convert hR_card x

private lemma min_distSet_fourth_power [MulAction.IsPreprimitive B (Fin n)]
    (hnot2 : ¬ MulAction.IsMultiplyPretransitive B (Fin n) 2) (hn : 4 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ n ≤ 16 * m ^ 4 ∧ ∀ x y : Fin n, x ≠ y → m ≤ (distSet B x y).card := by
  classical
  obtain ⟨R, d, hR_inv, hR_card, h2d, hnd⟩ := exists_balanced_rel B hnot2 hn
  -- Column sum of R equals d
  have hR_col : ∀ z : Fin n, (Finset.univ.filter (fun x => R x z)).card = d := by
    let x0 : Fin n := ⟨0, by omega⟩
    have hall : ∀ z : Fin n, (Finset.univ.filter (fun x => R x z)).card =
        (Finset.univ.filter (fun x => R x x0)).card := by
      intro z
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq B z x0
      refine Finset.card_bij (fun x _ => g • x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [← hg]; exact (hR_inv g x z).mpr hx
      · intro a _ b _ h; simpa using congrArg (g⁻¹ • ·) h
      · intro x hx
        refine ⟨g⁻¹ • x, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [← hg] at hx
        exact (hR_inv g (g⁻¹ • x) z).mp (by simpa using hx)
    have hsum : ∑ z : Fin n, (Finset.univ.filter (fun x => R x z)).card =
        ∑ x : Fin n, (Finset.univ.filter (fun z => R x z)).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
    have hlhs : ∑ z : Fin n, (Finset.univ.filter (fun x => R x z)).card =
        n * (Finset.univ.filter (fun x => R x x0)).card := by
      simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hrhs : ∑ x : Fin n, (Finset.univ.filter (fun z => R x z)).card = n * d := by
      simp only [hR_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have heq0 : (Finset.univ.filter (fun x => R x x0)).card = d := by
      rw [hlhs, hrhs] at hsum
      exact Nat.eq_of_mul_eq_mul_left (by omega) hsum
    intro z; rw [hall z, heq0]
  -- Double counting symmetric differences of R
  have hdouble : ∑ x : Fin n, ∑ y : Fin n,
      (Finset.univ.filter (fun z => ¬ (R x z ↔ R y z))).card = n * (2 * d * (n - d)) := by
    have hinner : ∀ z : Fin n,
        ∑ x : Fin n, ∑ y : Fin n, (if ¬ (R x z ↔ R y z) then 1 else 0) = 2 * d * (n - d) := by
      intro z
      let A := Finset.univ.filter (fun x => R x z)
      let Ac := Finset.univ.filter (fun x => ¬ R x z)
      have hA : A.card = d := hR_col z
      have hAc : Ac.card = n - d := by
        have htot : A.card + Ac.card = n := by
          simpa [A, Ac, Fintype.card_fin] using
            Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun x => R x z)
        omega
      have hrow : ∀ x : Fin n, ∑ y : Fin n, (if ¬ (R x z ↔ R y z) then 1 else 0) =
          if R x z then Ac.card else A.card := by
        intro x
        by_cases hx : R x z
        · simp only [hx, true_iff, if_true, Ac, Finset.card_filter]
        · simp only [hx, false_iff, not_not, if_false, A, Finset.card_filter]
      simp_rw [hrow]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      simp only [smul_eq_mul]
      change A.card * Ac.card + Ac.card * A.card = 2 * d * (n - d)
      rw [hA, hAc]; ring
    calc ∑ x : Fin n, ∑ y : Fin n, (Finset.univ.filter (fun z => ¬ (R x z ↔ R y z))).card
        = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (if ¬ (R x z ↔ R y z) then 1 else 0) := by
            simp only [Finset.card_filter]
      _ = ∑ x : Fin n, ∑ z : Fin n, ∑ y : Fin n, (if ¬ (R x z ↔ R y z) then 1 else 0) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ z : Fin n, ∑ x : Fin n, ∑ y : Fin n, (if ¬ (R x z ↔ R y z) then 1 else 0) :=
            Finset.sum_comm
      _ = ∑ _z : Fin n, (2 * d * (n - d)) := Finset.sum_congr rfl fun z _ => hinner z
      _ = n * (2 * d * (n - d)) := by simp
  have hex_big_pair : ∃ u v : Fin n, d ≤ (distSet B u v).card := by
    have hsum_ge : n * n * d ≤ ∑ x : Fin n, ∑ y : Fin n, (distSet B x y).card := by
      have hsub : ∀ x y : Fin n, (Finset.univ.filter (fun z => ¬ (R x z ↔ R y z))).card ≤
          (distSet B x y).card := by
        intro x y
        apply Finset.card_le_card
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rw [mem_distSet]
        rintro ⟨g, hgx, hgz⟩
        apply hz
        have h1 : R y z ↔ R (g • x) (g • z) := by rw [hgx, hgz]
        rw [h1, hR_inv g x z]
      have h1 : n * (2 * d * (n - d)) ≤ ∑ x : Fin n, ∑ y : Fin n, (distSet B x y).card := by
        rw [← hdouble]
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hsub x y
      have h2 : n * n * d ≤ n * (2 * d * (n - d)) := by
        calc n * n * d = n * d * n := by ring
          _ ≤ n * d * (2 * (n - d)) := Nat.mul_le_mul_left _ (by omega)
          _ = n * (2 * d * (n - d)) := by ring
      exact h2.trans h1
    by_contra hall
    push_neg at hall
    have hsum_lt : ∑ x : Fin n, ∑ y : Fin n, (distSet B x y).card < n * n * d := by
      have hlt_each : ∀ x y : Fin n, (distSet B x y).card + 1 ≤ d := fun x y => hall x y
      have hle : ∑ x : Fin n, ∑ y : Fin n, ((distSet B x y).card + 1) ≤ ∑ _x : Fin n, ∑ _y : Fin n, d :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hlt_each x y
      have hconst1 : ∑ _x : Fin n, ∑ _y : Fin n, (1 : ℕ) = n * n := by simp
      have hconstd : ∑ _x : Fin n, ∑ _y : Fin n, d = n * (n * d) := by simp
      have hsplit : ∑ x : Fin n, ∑ y : Fin n, ((distSet B x y).card + 1) =
          (∑ x : Fin n, ∑ y : Fin n, (distSet B x y).card) + n * n := by
        simp only [Finset.sum_add_distrib, hconst1]
      rw [hsplit, hconstd] at hle
      have hn_pos : 0 < n * n := by nlinarith
      have hassoc : n * (n * d) = n * n * d := by ring
      omega
    omega
  obtain ⟨u, v, huv⟩ := hex_big_pair
  -- Pick a pair (x*, y*) with x* ≠ y* minimizing (distSet B x y).card
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hpairs_ne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩
  obtain ⟨pmin, hpmin_mem, hpmin_le⟩ := Finset.exists_min_image pairs (fun p => (distSet B p.1 p.2).card) hpairs_ne
  set xstar := pmin.1
  set ystar := pmin.2
  have hxy_ne : xstar ≠ ystar := (Finset.mem_filter.mp hpmin_mem).2
  set m := (distSet B xstar ystar).card
  let Hstar (a b : Fin n) : Prop :=
    ∃ g : B, (g • xstar = a ∧ g • ystar = b) ∨ (g • xstar = b ∧ g • ystar = a)
  have hH_sym : ∀ a b, Hstar a b → Hstar b a := by
    rintro a b ⟨g, h | h⟩
    · exact ⟨g, Or.inr h⟩
    · exact ⟨g, Or.inl h⟩
  have hH_inv : ∀ g : B, ∀ a b, Hstar (g • a) (g • b) ↔ Hstar a b := by
    intro g a b
    constructor
    · rintro ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨g⁻¹ * h, Or.inl ⟨by rw [mul_smul, h1, inv_smul_smul], by rw [mul_smul, h2, inv_smul_smul]⟩⟩
      · exact ⟨g⁻¹ * h, Or.inr ⟨by rw [mul_smul, h1, inv_smul_smul], by rw [mul_smul, h2, inv_smul_smul]⟩⟩
    · rintro ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨g * h, Or.inl ⟨by rw [mul_smul, h1], by rw [mul_smul, h2]⟩⟩
      · exact ⟨g * h, Or.inr ⟨by rw [mul_smul, h1], by rw [mul_smul, h2]⟩⟩
  have hH_ne : ∃ a b : Fin n, a ≠ b ∧ Hstar a b :=
    ⟨xstar, ystar, hxy_ne, ⟨1, Or.inl ⟨by simp, by simp⟩⟩⟩
  have hH_conn := connected_of_isPreprimitive hH_sym hH_inv hH_ne
  have hH_edge_dist : ∀ a b, Hstar a b → (distSet B a b).card = m := by
    rintro a b ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact distSet_card_smul B g xstar ystar
    · rw [distSet_symm]; exact distSet_card_smul B g xstar ystar
  -- Diameter L of Hstar
  let allPairs : Finset (Fin n × Fin n) := Finset.univ
  have hallPairs_ne : allPairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨pmax, _, hpmax_ge⟩ := Finset.exists_max_image allPairs
    (fun p => graphDist Hstar hH_conn p.1 p.2) hallPairs_ne
  set L := graphDist Hstar hH_conn pmax.1 pmax.2
  have hL_pos : 1 ≤ L := by
    have h1 : 1 ≤ graphDist Hstar hH_conn xstar ystar := by
      by_contra h0
      have hz : graphDist Hstar hH_conn xstar ystar = 0 := by omega
      exact hxy_ne ((graphDist_eq_zero_iff hH_conn xstar ystar).mp hz)
    exact h1.trans (hpmax_ge (xstar, ystar) (Finset.mem_univ _))
  -- Geodesic of length L gives L + 1 ≤ m
  obtain ⟨f, hf0, hfdist, hfadj⟩ := exists_geodesic hH_conn pmax.1 pmax.2
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 := hfdist i
    have h2 := hfdist j
    rw [hij] at h1
    exact Fin.ext (h1.symm.trans h2)
  have hf_edge : Hstar (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := hfadj 0 (by omega)
  have hf_in_D : ∀ i : Fin (L + 1), f i ∈ distSet B (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
    intro i
    rw [mem_distSet]
    rintro ⟨g, hg01, hgi⟩
    have hd_eq : graphDist Hstar hH_conn (f ⟨0, by omega⟩) (f i) =
        graphDist Hstar hH_conn (f ⟨1, by omega⟩) (f i) := by
      calc graphDist Hstar hH_conn (f ⟨0, by omega⟩) (f i)
          = graphDist Hstar hH_conn (g • f ⟨0, by omega⟩) (g • f i) :=
              (graphDist_inv hH_inv hH_conn g _ _).symm
        _ = graphDist Hstar hH_conn (f ⟨1, by omega⟩) (f i) := by rw [hg01, hgi]
    have hd0 : graphDist Hstar hH_conn (f ⟨0, by omega⟩) (f i) = i.val := by
      rw [hf0]; exact hfdist i
    by_cases hi0 : i.val = 0
    · have hfi : f i = f ⟨0, by omega⟩ := congrArg f (Fin.ext hi0)
      rw [hfi] at hd_eq
      have h00 : graphDist Hstar hH_conn (f ⟨0, by omega⟩) (f ⟨0, by omega⟩) = 0 :=
        (graphDist_eq_zero_iff hH_conn _ _).mpr rfl
      rw [h00] at hd_eq
      have h10 : f ⟨1, by omega⟩ = f ⟨0, by omega⟩ :=
        (graphDist_eq_zero_iff hH_conn _ _).mp hd_eq.symm
      have := hf_inj h10
      have := congrArg Fin.val this; dsimp at this; omega
    · have hwalk1 : ∀ j : ℕ, (hj : j + 1 ≤ L) →
          HasWalkLe Hstar j (f ⟨1, by omega⟩) (f ⟨j + 1, by omega⟩) := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          exact Or.inr ⟨f ⟨j + 1, by omega⟩, ih (by omega), hfadj (j + 1) (by omega)⟩
      have hd1_le : graphDist Hstar hH_conn (f ⟨1, by omega⟩) (f i) ≤ i.val - 1 := by
        have hfin : f i = f ⟨(i.val - 1) + 1, by omega⟩ := congrArg f (Fin.ext (by dsimp; omega))
        rw [hfin]
        exact graphDist_le hH_conn (hwalk1 (i.val - 1) (by omega))
      omega
  have hLm : L + 1 ≤ m := by
    have hcard_img : (Finset.univ.image f).card = L + 1 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hsub : Finset.univ.image f ⊆ distSet B (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hf_in_D i
    have hle := Finset.card_le_card hsub
    rw [hcard_img, hH_edge_dist (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) hf_edge] at hle
    exact hle
  -- Shortest path from u to v gives d ≤ L * m
  have hduv : d ≤ L * m := by
    have hdist_le_L : graphDist Hstar hH_conn u v ≤ L := hpmax_ge (u, v) (Finset.mem_univ _)
    have h1 : (distSet B u v).card ≤ graphDist Hstar hH_conn u v * m :=
      distSet_walk_bound B (fun a b hab => (hH_edge_dist a b hab).le) (graphDist_spec hH_conn u v)
    calc d ≤ (distSet B u v).card := huv
      _ ≤ graphDist Hstar hH_conn u v * m := h1
      _ ≤ L * m := Nat.mul_le_mul_right m hdist_le_L
  have hdm2 : d ≤ m ^ 2 := by
    have : L * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
    nlinarith
  have hm4 : n ≤ 16 * m ^ 4 := by
    have h1 : d ^ 2 ≤ (m ^ 2) ^ 2 := Nat.pow_le_pow_left hdm2 2
    nlinarith
  refine ⟨m, by omega, hm4, fun x y hxy => ?_⟩
  exact hpmin_le (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)

private lemma greedy_hitting_set (m : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n)
    (hmin : ∀ x y : Fin n, x ≠ y → m ≤ (distSet B x y).card) :
    ∀ t : ℕ, ∃ S : Finset (Fin n), S.card ≤ t ∧
      ((Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ≠ p.2 ∧ ∀ z ∈ S, z ∉ distSet B p.1 p.2)).card : ℝ) ≤
        (n : ℝ) ^ 2 * (1 - (m : ℝ) / (n : ℝ)) ^ t := by
  classical
  intro t
  induction t with
  | zero =>
    refine ⟨∅, le_rfl, ?_⟩
    simp only [pow_zero, mul_one]
    have hle : (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ≠ p.2 ∧ ∀ z ∈ (∅ : Finset (Fin n)), z ∉ distSet B p.1 p.2)).card ≤ n ^ 2 := by
      calc _ ≤ Fintype.card (Fin n × Fin n) := Finset.card_le_univ _
        _ = n ^ 2 := by simp [sq]
    exact_mod_cast hle
  | succ t ih =>
    obtain ⟨S, hScard, hFcard⟩ := ih
    let F := Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ≠ p.2 ∧ ∀ z ∈ S, z ∉ distSet B p.1 p.2)
    have hsum : F.card * m ≤ ∑ z : Fin n, (F.filter (fun p => z ∈ distSet B p.1 p.2)).card := by
      calc F.card * m = ∑ _p ∈ F, m := by simp
        _ ≤ ∑ p ∈ F, (distSet B p.1 p.2).card :=
            Finset.sum_le_sum fun p hp => hmin p.1 p.2 (Finset.mem_filter.mp hp).2.1
        _ = ∑ p ∈ F, ∑ z : Fin n, (if z ∈ distSet B p.1 p.2 then 1 else 0) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            have hfilt : (Finset.univ.filter (fun z : Fin n => z ∈ distSet B p.1 p.2)) = distSet B p.1 p.2 := by
              ext z; simp
            conv_lhs => rw [← hfilt, Finset.card_filter]
        _ = ∑ z : Fin n, ∑ p ∈ F, (if z ∈ distSet B p.1 p.2 then 1 else 0) := Finset.sum_comm
        _ = ∑ z : Fin n, (F.filter (fun p => z ∈ distSet B p.1 p.2)).card := by
            simp only [Finset.card_filter]
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨z0, _, hz0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun z => (F.filter (fun p => z ∈ distSet B p.1 p.2)).card) huniv_ne
    have hhit_ge : F.card * m ≤ n * (F.filter (fun p => z0 ∈ distSet B p.1 p.2)).card := by
      calc F.card * m ≤ ∑ z : Fin n, (F.filter (fun p => z ∈ distSet B p.1 p.2)).card := hsum
        _ ≤ ∑ _z : Fin n, (F.filter (fun p => z0 ∈ distSet B p.1 p.2)).card :=
            Finset.sum_le_sum fun z _ => hz0_max z (Finset.mem_univ z)
        _ = n * (F.filter (fun p => z0 ∈ distSet B p.1 p.2)).card := by simp
    let S' := insert z0 S
    let F' := Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ≠ p.2 ∧ ∀ z ∈ S', z ∉ distSet B p.1 p.2)
    have hF'_eq : F' = F.filter (fun p => z0 ∉ distSet B p.1 p.2) := by
      ext p
      simp only [F', F, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hne, hall⟩
        exact ⟨⟨hne, fun z hz => hall z (Or.inr hz)⟩, hall z0 (Or.inl rfl)⟩
      · rintro ⟨⟨hne, hall⟩, hz0⟩
        refine ⟨hne, fun z hz => ?_⟩
        rcases hz with rfl | hz
        · exact hz0
        · exact hall z hz
    have hF'_add : F'.card + (F.filter (fun p => z0 ∈ distSet B p.1 p.2)).card = F.card := by
      rw [hF'_eq, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hstep_r : (F'.card : ℝ) ≤ (1 - (m : ℝ) / (n : ℝ)) * (F.card : ℝ) := by
      have h1 : (n : ℝ) * (F'.card : ℝ) ≤ ((n : ℝ) - (m : ℝ)) * (F.card : ℝ) := by
        have hnat : n * (F.filter (fun p => z0 ∈ distSet B p.1 p.2)).card ≥ F.card * m := hhit_ge
        have hnat' : (F.card : ℝ) * (m : ℝ) ≤ (n : ℝ) * ((F.filter (fun p => z0 ∈ distSet B p.1 p.2)).card : ℝ) := by
          exact_mod_cast hnat
        have hadd' : (F'.card : ℝ) + ((F.filter (fun p => z0 ∈ distSet B p.1 p.2)).card : ℝ) = (F.card : ℝ) := by
          exact_mod_cast hF'_add
        nlinarith
      have h2 : (1 - (m : ℝ) / (n : ℝ)) * (F.card : ℝ) = ((n : ℝ) - (m : ℝ)) * (F.card : ℝ) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [h2, le_div_iff₀ hn_pos]
      linarith
    have h1m_nn : 0 ≤ 1 - (m : ℝ) / (n : ℝ) := by
      have hm_le_n : m ≤ n := by
        have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        exact (hmin _ _ hne).trans
          (by simpa [Fintype.card_fin] using Finset.card_le_univ (distSet B _ _))
      rw [sub_nonneg, div_le_one hn_pos]
      exact_mod_cast hm_le_n
    refine ⟨S', (Finset.card_insert_le z0 S).trans (Nat.add_le_add_right hScard 1), ?_⟩
    calc (F'.card : ℝ) ≤ (1 - (m : ℝ) / (n : ℝ)) * (F.card : ℝ) := hstep_r
      _ ≤ (1 - (m : ℝ) / (n : ℝ)) * ((n : ℝ) ^ 2 * (1 - (m : ℝ) / (n : ℝ)) ^ t) :=
          mul_le_mul_of_nonneg_left hFcard h1m_nn
      _ = (n : ℝ) ^ 2 * (1 - (m : ℝ) / (n : ℝ)) ^ (t + 1) := by rw [pow_succ]; ring

private lemma logb2_le_forty_rpow {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ 40 * (n : ℝ) ^ ((1 : ℝ) / 20) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_nonneg hn0 _
  have h1 := Real.log_le_rpow_div hn0 (show (0 : ℝ) < 1 / 20 by norm_num)
  have h2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma uniprimitive_log_bound [MulAction.IsPreprimitive B (Fin n)]
    (hnot2 : ¬ MulAction.IsMultiplyPretransitive B (Fin n) 2) (hn : 4 ≤ n) :
    Real.logb 2 (Nat.card B : ℝ) ≤
      (4 * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.logb 2 (n : ℝ) + 2) * Real.logb 2 (n : ℝ) := by
  classical
  obtain ⟨m, hm1, hm4, hmin⟩ := min_distSet_fourth_power B hnot2 hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  let t : ℕ := ⌈2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ)⌉₊ + 1
  obtain ⟨S, hScard, hFcard⟩ := greedy_hitting_set B m hm1 (by omega) hmin t
  let F := Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ ∀ z ∈ S, z ∉ distSet B p.1 p.2)
  have h1m_le_exp : 1 - (m : ℝ) / (n : ℝ) ≤ Real.exp (-(m : ℝ) / (n : ℝ)) := by
    have h := Real.add_one_le_exp (-(m : ℝ) / (n : ℝ))
    have hneg : -(m : ℝ) / (n : ℝ) = -((m : ℝ) / (n : ℝ)) := neg_div _ _
    linarith
  have h1m_nn : 0 ≤ 1 - (m : ℝ) / (n : ℝ) := by
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hm_le_n : m ≤ n := (hmin _ _ hne).trans
      (by simpa [Fintype.card_fin] using Finset.card_le_univ (distSet B _ _))
    rw [sub_nonneg, div_le_one hn_pos]
    exact_mod_cast hm_le_n
  have ht_gt : 2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ) < (t : ℝ) := by
    have hc : 2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ) ≤
        (⌈2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have ht_cast : (t : ℝ) = (⌈2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ)⌉₊ : ℝ) + 1 := by
      dsimp only [t]; push_cast; ring
    linarith
  have hFlt1 : (F.card : ℝ) < 1 := by
    have hexp_lt : Real.exp (-(t : ℝ) * ((m : ℝ) / (n : ℝ))) < ((n : ℝ) ^ 2)⁻¹ := by
      have harg : -(t : ℝ) * ((m : ℝ) / (n : ℝ)) < -2 * Real.log (n : ℝ) := by
        have hmul := (div_lt_iff₀ hm_pos).mp ht_gt
        have h2 : 2 * Real.log (n : ℝ) < ((t : ℝ) * (m : ℝ)) / (n : ℝ) := by
          rw [lt_div_iff₀ hn_pos]; linarith
        have hdiv : -(t : ℝ) * ((m : ℝ) / (n : ℝ)) = -(((t : ℝ) * (m : ℝ)) / (n : ℝ)) := by ring
        linarith
      calc Real.exp (-(t : ℝ) * ((m : ℝ) / (n : ℝ)))
          < Real.exp (-2 * Real.log (n : ℝ)) := Real.exp_lt_exp.mpr harg
        _ = (Real.exp (2 * Real.log (n : ℝ)))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
        _ = ((n : ℝ) ^ 2)⁻¹ := by
            congr 1
            rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos]
            norm_cast
    calc (F.card : ℝ) ≤ (n : ℝ) ^ 2 * (1 - (m : ℝ) / (n : ℝ)) ^ t := hFcard
      _ ≤ (n : ℝ) ^ 2 * (Real.exp (-(m : ℝ) / (n : ℝ))) ^ t :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1m_nn h1m_le_exp t) (sq_nonneg _)
      _ = (n : ℝ) ^ 2 * Real.exp (-(t : ℝ) * ((m : ℝ) / (n : ℝ))) := by
          rw [← Real.exp_nat_mul]
          congr 2; ring
      _ < (n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ :=
          mul_lt_mul_of_pos_left hexp_lt (pow_pos hn_pos 2)
      _ = 1 := mul_inv_cancel₀ (pow_pos hn_pos 2).ne'
  have hFempty : F = ∅ := by
    have h0 : F.card = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne)
      linarith
    exact Finset.card_eq_zero.mp h0
  have hhit : ∀ x y : Fin n, x ≠ y → ∃ z ∈ S, z ∈ distSet B x y := by
    intro x y hxy
    by_contra hno
    push_neg at hno
    have hmem : (x, y) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hno⟩
    rw [hFempty] at hmem
    exact Finset.notMem_empty _ hmem
  have hBcard : Nat.card B ≤ n ^ t :=
    (card_le_of_hitting_distSet B S hhit).trans (Nat.pow_le_pow_right (by omega) hScard)
  have hBpos : (0 : ℝ) < (Nat.card B : ℝ) := by exact_mod_cast Nat.card_pos (α := B)
  have hlogB : Real.logb 2 (Nat.card B : ℝ) ≤ (t : ℝ) * Real.logb 2 (n : ℝ) := by
    have h1 : (Nat.card B : ℝ) ≤ (n : ℝ) ^ t := by exact_mod_cast hBcard
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hBpos h1
    rwa [Real.logb_pow] at h2
  have hm_lb : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (m : ℝ) := by
    have hm4' : (n : ℝ) ≤ (2 * (m : ℝ)) ^ (4 : ℕ) := by
      have : (n : ℝ) ≤ 16 * (m : ℝ) ^ 4 := by exact_mod_cast hm4
      linarith [show (2 * (m : ℝ)) ^ (4 : ℕ) = 16 * (m : ℝ) ^ 4 by ring]
    have h1 := Real.rpow_le_rpow hn_pos.le hm4' (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast (2 * (m : ℝ)) 4, ← Real.rpow_mul (by positivity)] at h1
    simpa using h1
  have hlog_le_logb : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    unfold Real.logb
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    exact le_div_iff₀ hl2_pos |>.mpr (by nlinarith)
  have ht_le : (t : ℝ) ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.logb 2 (n : ℝ) + 2 := by
    have hceil : (⌈2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ)⌉₊ : ℝ) ≤
        2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have ht_cast : (t : ℝ) = (⌈2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ)⌉₊ : ℝ) + 1 := by
      dsimp only [t]; push_cast; ring
    have hfrac : 2 * (n : ℝ) * Real.log (n : ℝ) / (m : ℝ) ≤
        4 * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.logb 2 (n : ℝ) := by
      rw [div_le_iff₀ hm_pos]
      have hpow_mul : (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) := le_trans hlogn_nn hlog_le_logb
      calc 2 * (n : ℝ) * Real.log (n : ℝ)
          ≤ 2 * (n : ℝ) * Real.logb 2 (n : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_le_logb (by positivity)
        _ = 2 * ((n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) * Real.logb 2 (n : ℝ) := by
            rw [hpow_mul]
        _ ≤ 2 * ((n : ℝ) ^ ((3 : ℝ) / 4) * (2 * (m : ℝ))) * Real.logb 2 (n : ℝ) := by
            have h1 : (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) ≤
                (n : ℝ) ^ ((3 : ℝ) / 4) * (2 * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hm_lb (Real.rpow_nonneg hn_pos.le ((3 : ℝ) / 4))
            have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul_of_nonneg_right h2 hlogb_nn
        _ = 4 * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.logb 2 (n : ℝ) * (m : ℝ) := by ring
    linarith
  have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) := le_trans hlogn_nn hlog_le_logb
  exact hlogB.trans (mul_le_mul_of_nonneg_right ht_le hlogb_nn)

end UniprimitiveBound

end OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H2

theorem OMA.solution :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3.H2 := by
  intro δ hδ
  let C : ℝ := 259200
  let N0 : ℕ := max 16 (⌈(C / δ) ^ (10 : ℕ)⌉₊ + 1)
  filter_upwards [Filter.eventually_ge_atTop N0] with n hn B hprim hnot2
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  have hlog40 := OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H2.logb2_le_forty_rpow hn1
  have hmain := OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H2.uniprimitive_log_bound B hnot2 hn4
  rw [le_div_iff₀ hlog_pos]
  have h1 : Real.logb 2 (Nat.card B : ℝ) * Real.logb 2 (n : ℝ) ≤
      4 * (n : ℝ) ^ ((3 : ℝ) / 4) * (Real.logb 2 (n : ℝ)) ^ 3 +
        2 * (Real.logb 2 (n : ℝ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hmain hlog_pos.le
    linarith [show (4 * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.logb 2 (n : ℝ) + 2) *
        Real.logb 2 (n : ℝ) * Real.logb 2 (n : ℝ) =
        4 * (n : ℝ) ^ ((3 : ℝ) / 4) * (Real.logb 2 (n : ℝ)) ^ 3 +
        2 * (Real.logb 2 (n : ℝ)) ^ 2 by ring]
  have hpow3 : (Real.logb 2 (n : ℝ)) ^ 3 ≤ 64000 * (n : ℝ) ^ ((3 : ℝ) / 20) := by
    have hp := pow_le_pow_left₀ hlog_pos.le hlog40 3
    have hr : (40 * (n : ℝ) ^ ((1 : ℝ) / 20)) ^ 3 = 64000 * ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ (3 : ℕ) := by ring
    rw [hr, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 20)) 3, ← Real.rpow_mul hn_pos.le] at hp
    norm_num at hp
    exact hp
  have hpow2 : (Real.logb 2 (n : ℝ)) ^ 2 ≤ 1600 * (n : ℝ) ^ ((1 : ℝ) / 10) := by
    have hp := pow_le_pow_left₀ hlog_pos.le hlog40 2
    have hr : (40 * (n : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 = 1600 * ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ (2 : ℕ) := by ring
    rw [hr, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 20)) 2, ← Real.rpow_mul hn_pos.le] at hp
    norm_num at hp
    exact hp
  have ht1 : 4 * (n : ℝ) ^ ((3 : ℝ) / 4) * (Real.logb 2 (n : ℝ)) ^ 3 ≤
      256000 * (n : ℝ) ^ ((9 : ℝ) / 10) := by
    calc 4 * (n : ℝ) ^ ((3 : ℝ) / 4) * (Real.logb 2 (n : ℝ)) ^ 3
        ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 4) * (64000 * (n : ℝ) ^ ((3 : ℝ) / 20)) :=
          mul_le_mul_of_nonneg_left hpow3 (by positivity)
      _ = 256000 * ((n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 20)) := by ring
      _ = 256000 * (n : ℝ) ^ ((9 : ℝ) / 10) := by
          rw [← Real.rpow_add hn_pos]; norm_num
  have ht2 : 2 * (Real.logb 2 (n : ℝ)) ^ 2 ≤ 3200 * (n : ℝ) ^ ((9 : ℝ) / 10) := by
    have hge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hmono : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (n : ℝ) ^ ((9 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
    calc 2 * (Real.logb 2 (n : ℝ)) ^ 2 ≤ 2 * (1600 * (n : ℝ) ^ ((1 : ℝ) / 10)) :=
          mul_le_mul_of_nonneg_left hpow2 (by norm_num)
      _ ≤ 2 * (1600 * (n : ℝ) ^ ((9 : ℝ) / 10)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by norm_num)) (by norm_num)
      _ = 3200 * (n : ℝ) ^ ((9 : ℝ) / 10) := by ring
  have hCn : C ≤ δ * (n : ℝ) ^ ((1 : ℝ) / 10) := by
    have hpow10 : (C / δ) ^ (10 : ℕ) ≤ (n : ℝ) := by
      have ha : (C / δ) ^ (10 : ℕ) ≤ (⌈(C / δ) ^ (10 : ℕ)⌉₊ : ℝ) := Nat.le_ceil _
      have hb : (⌈(C / δ) ^ (10 : ℕ)⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right 16 _) hn)
      linarith
    have hr := Real.rpow_le_rpow (by positivity) hpow10 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
    rw [← Real.rpow_natCast (C / δ) 10, ← Real.rpow_mul (by positivity)] at hr
    norm_num at hr
    have hmul := (div_le_iff₀ hδ).mp hr
    linarith
  have hfinal : C * (n : ℝ) ^ ((9 : ℝ) / 10) ≤ δ * (n : ℝ) := by
    calc C * (n : ℝ) ^ ((9 : ℝ) / 10)
        ≤ (δ * (n : ℝ) ^ ((1 : ℝ) / 10)) * (n : ℝ) ^ ((9 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_right hCn (Real.rpow_nonneg hn_pos.le _)
      _ = δ * ((n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((9 : ℝ) / 10)) := by ring
      _ = δ * (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hCdef : (256000 : ℝ) + 3200 = C := by dsimp only [C]; norm_num
  linarith
