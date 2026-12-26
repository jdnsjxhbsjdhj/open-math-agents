import OMAStatements.S_beltway_ring_distances_polynomial_time
import Mathlib

/-!
Reduction of `beltway-ring-distances-polynomial-time` to the canonical sorted
integer beltway problem `CoreBeltway` (where points lie in `{0, ..., L - 1}`
with `b 0 = 0`, `D` is sorted, complement-paired under `d ↦ L - d`, and satisfies
`2 * D.sum = n * (n - 1) * L`), together with the exact polynomial-time
composition principle (`TM2ComputableInPolyTime.comp`, currently `proof_wanted`
in Mathlib) and the sorting reduction between `Beltway` and `CoreBeltway`.

Inside this file we prove the full mathematical equivalence between the real
circle definition `Beltway` (using `toIcoMod` on `ℝ / Lℤ`) and the canonical
integer multiset formulation (including complement symmetry, exact sum identity,
and invariance under sorting `D`).
-/

namespace OMA.R_beltway_ring_distances_polynomial_time_R1

open OMA.S_beltway_ring_distances_polynomial_time
open scoped BigOperators

private lemma mod_sub_eq_toIcoMod {L : ℕ} (hL : 0 < L) {x y : ℕ} (hx : x < L) (hy : y < L) :
    toIcoMod (show (0 : ℝ) < L by exact_mod_cast hL) 0 ((x : ℝ) - (y : ℝ)) =
      (((x + L - y) % L : ℕ) : ℝ) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hlt : ((x + L - y) % L) < L := Nat.mod_lt _ hL
  have hmem : ((((x + L - y) % L : ℕ) : ℝ)) ∈ Set.Ico (0 : ℝ) (0 + L) := by
    refine ⟨by positivity, ?_⟩
    rw [zero_add]
    exact_mod_cast hlt
  have hdiff : ∃ k : ℤ, ((x : ℝ) - (y : ℝ)) - ((((x + L - y) % L : ℕ) : ℝ)) = k • (L : ℝ) := by
    by_cases hyx : y ≤ x
    · have heq : (x + L - y) % L = x - y := by
        rw [show x + L - y = (x - y) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [heq, Nat.cast_sub hyx]
      exact ⟨0, by simp⟩
    · have heq : (x + L - y) % L = x + L - y := Nat.mod_eq_of_lt (by omega)
      rw [heq, Nat.cast_sub (by omega), Nat.cast_add]
      exact ⟨-1, by simp⟩
  have h1 : toIcoMod hLr 0 ((((x + L - y) % L : ℕ) : ℝ)) = toIcoMod hLr 0 ((x : ℝ) - (y : ℝ)) :=
    (toIcoMod_eq_toIcoMod hLr (a := 0)).mpr hdiff
  have h2 : toIcoMod hLr 0 ((((x + L - y) % L : ℕ) : ℝ)) = ((((x + L - y) % L : ℕ) : ℝ)) :=
    (toIcoMod_eq_self hLr).mpr hmem
  rw [← h1, h2]

private lemma toIcoMod_sub_eq {L : ℝ} (hL : 0 < L) (a b c : ℝ) :
    toIcoMod hL 0 (toIcoMod hL 0 (a - c) - toIcoMod hL 0 (b - c)) = toIcoMod hL 0 (a - b) := by
  refine (toIcoMod_eq_toIcoMod hL (a := 0)).mpr ?_
  refine ⟨toIcoDiv hL 0 (a - c) - toIcoDiv hL 0 (b - c), ?_⟩
  rw [sub_zsmul]
  change (a - b) - ((a - c - toIcoDiv hL 0 (a - c) • L) - (b - c - toIcoDiv hL 0 (b - c) • L)) = _
  ring

private lemma toIcoMod_zero_self {L : ℝ} (hL : 0 < L) : toIcoMod hL 0 0 = 0 :=
  (toIcoMod_eq_self hL).mpr ⟨le_refl 0, by linarith⟩

/-- Exact equivalence between the real-circle `Beltway` condition and the integer lattice
formulation on `{0, ..., L - 1}` with `b 0 = 0`, together with complement symmetry and the
exact sum identity `2 * D.sum = n * (n - 1) * L`. -/
theorem beltway_iff_integer (L : ℕ) (D : List ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hlen : D.length = n * (n - 1)) (hbound : ∀ d ∈ D, 0 < d ∧ d < L) :
    (∃ (hL : (0 : ℝ) < L) (a : Fin n → ℝ), (∀ i j, i ≠ j → toIcoMod hL 0 (a i - a j) ≠ 0) ∧
        arcs (L : ℝ) hL a = (D : Multiset ℕ).map fun d => (d : ℝ)) ↔
    (0 < L ∧ D.Pairwise (fun _ _ => True) ∧
      ((D : Multiset ℕ).map fun d => L - d) = (D : Multiset ℕ) ∧
      2 * D.sum = n * (n - 1) * L ∧
      ∃ b : Fin n → ℕ, b ⟨0, by omega⟩ = 0 ∧ (∀ i, b i < L) ∧ Function.Injective b ∧
        ((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).val.map
          fun p => (b p.1 + L - b p.2) % L) = (D : Multiset ℕ)) := by
  constructor
  · rintro ⟨hLr, a, hdist, harcs⟩
    have harcs' : arcs (L : ℝ) hLr a = (D : Multiset ℕ).map (Nat.cast : ℕ → ℝ) := by
      rw [harcs]
      simp
      rfl
    have hL : 0 < L := by exact_mod_cast hLr
    have hnat_exists : ∀ i : Fin n, ∃ k : ℕ, k < L ∧ toIcoMod hLr 0 (a i - a ⟨0, by omega⟩) = (k : ℝ) := by
      intro i
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi
        refine ⟨0, hL, ?_⟩
        simp
      · have hmem : toIcoMod hLr 0 (a i - a ⟨0, by omega⟩) ∈ arcs (L : ℝ) hLr a := by
          unfold arcs
          refine Multiset.mem_map.mpr ⟨(i, ⟨0, by omega⟩), ?_, rfl⟩
          simp [hi]
        rw [harcs'] at hmem
        obtain ⟨d, hdD, hdeq⟩ := Multiset.mem_map.mp hmem
        have hd : d ∈ D := Multiset.mem_coe.mp hdD
        exact ⟨d, (hbound d hd).2, hdeq.symm⟩
    choose b hb_lt hb_eq using hnat_exists
    have hb0 : b ⟨0, by omega⟩ = 0 := by
      have := hb_eq ⟨0, by omega⟩
      simp at this
      exact_mod_cast this.symm
    have hbinj : Function.Injective b := by
      intro i j hij
      by_contra hne
      have heq : toIcoMod hLr 0 (a i - a ⟨0, by omega⟩) = toIcoMod hLr 0 (a j - a ⟨0, by omega⟩) := by
        rw [hb_eq i, hb_eq j, hij]
      have hz : toIcoMod hLr 0 (a i - a j) = 0 := by
        rw [← toIcoMod_sub_eq hLr (a i) (a j) (a ⟨0, by omega⟩), heq, sub_self, toIcoMod_zero_self hLr]
      exact hdist i j hne hz
    have hmarcs : ((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).val.map
        fun p => (b p.1 + L - b p.2) % L) = (D : Multiset ℕ) := by
      have hmap : (((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).val.map
          fun p => (b p.1 + L - b p.2) % L).map (Nat.cast : ℕ → ℝ)) =
          ((D : Multiset ℕ).map (Nat.cast : ℕ → ℝ)) := by
        rw [← harcs', Multiset.map_map]
        unfold arcs
        refine Multiset.map_congr rfl fun p _ => ?_
        change (((b p.1 + L - b p.2) % L : ℕ) : ℝ) = toIcoMod hLr 0 (a p.1 - a p.2)
        rw [← mod_sub_eq_toIcoMod hL (hb_lt p.1) (hb_lt p.2), ← hb_eq p.1, ← hb_eq p.2,
          toIcoMod_sub_eq]
      exact Multiset.map_injective Nat.cast_injective hmap
    have hcomp : ((D : Multiset ℕ).map fun d => L - d) = (D : Multiset ℕ) := by
      rw [← hmarcs, Multiset.map_map]
      have hswap : ((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).val.map
          fun p => (b p.2 + L - b p.1) % L) =
          ((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).val.map
          fun p => (b p.1 + L - b p.2) % L) := by
        let S := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
        have hS : S.val.map Prod.swap = S.val := by
          have himg : S.image Prod.swap = S := by
            ext ⟨u, v⟩; simp [S, ne_comm]
          have hinj : Function.Injective (Prod.swap : Fin n × Fin n → Fin n × Fin n) :=
            fun a b h => by simpa using congrArg Prod.swap h
          calc S.val.map Prod.swap
              = (S.val.map Prod.swap).dedup := (Multiset.dedup_eq_self.mpr (S.nodup.map hinj)).symm
            _ = (S.image Prod.swap).val := by rfl
            _ = S.val := by rw [himg]
        conv_rhs => rw [← hS, Multiset.map_map]
        rfl
      conv_rhs => rw [← hswap]
      refine Multiset.map_congr rfl fun p hp => ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hne_b : b p.1 ≠ b p.2 := fun h => hne (hbinj h)
      have h1 := hb_lt p.1
      have h2 := hb_lt p.2
      dsimp only [Function.comp_apply]
      by_cases hle : b p.2 ≤ b p.1
      · have e1 : (b p.1 + L - b p.2) % L = b p.1 - b p.2 := by
          rw [show b p.1 + L - b p.2 = (b p.1 - b p.2) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have e2 : (b p.2 + L - b p.1) % L = b p.2 + L - b p.1 := Nat.mod_eq_of_lt (by omega)
        rw [e1, e2]; omega
      · have e1 : (b p.1 + L - b p.2) % L = b p.1 + L - b p.2 := Nat.mod_eq_of_lt (by omega)
        have e2 : (b p.2 + L - b p.1) % L = b p.2 - b p.1 := by
          rw [show b p.2 + L - b p.1 = (b p.2 - b p.1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [e1, e2]; omega
    have hsum : 2 * D.sum = n * (n - 1) * L := by
      have h1 : ((D : Multiset ℕ).map fun d => L - d).sum + (D : Multiset ℕ).sum =
          ((D : Multiset ℕ).map fun _ => L).sum := by
        have haux : ∀ l : List ℕ, (∀ d ∈ l, d < L) →
            (l.map fun d => L - d).sum + l.sum = l.length * L := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a t ih =>
            intro h
            have ha : a < L := h a List.mem_cons_self
            have ht := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
            omega
        simpa [Multiset.map_coe, Multiset.sum_coe, Multiset.card_coe] using haux D (fun d hd => (hbound d hd).2)
      rw [hcomp] at h1
      simp only [Multiset.sum_coe, Multiset.map_coe, List.map_const', List.sum_replicate,
        smul_eq_mul, hlen] at h1
      omega
    exact ⟨hL, List.pairwise_iff_get.mpr (fun _ _ _ => trivial), hcomp, hsum, b, hb0, hb_lt, hbinj, hmarcs⟩
  · rintro ⟨hL, _, _, _, b, _, hblt, hbinj, hmarcs⟩
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    refine ⟨hLr, fun i => (b i : ℝ), ?_, ?_⟩
    · intro i j hne
      rw [mod_sub_eq_toIcoMod hL (hblt i) (hblt j)]
      have hne_b : b i ≠ b j := fun h => hne (hbinj h)
      have hbi := hblt i
      have hbj := hblt j
      have hpos : 0 < (b i + L - b j) % L := by
        by_cases hle : b j ≤ b i
        · rw [show b i + L - b j = (b i - b j) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)]
          omega
      exact_mod_cast hpos.ne'
    · have hgoal : arcs (L : ℝ) hLr (fun i => (b i : ℝ)) =
          ((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).val.map
            fun p => (b p.1 + L - b p.2) % L).map (Nat.cast : ℕ → ℝ) := by
        rw [Multiset.map_map]
        unfold arcs
        refine Multiset.map_congr rfl fun p _ => ?_
        exact mod_sub_eq_toIcoMod hL (hblt p.1) (hblt p.2)
      rw [hgoal, hmarcs]
      simp
      rfl

/-- Dichotomy for the canonical sorted integer beltway problem: valid `(L, D)` with `D` sorted,
complement-paired under `d ↦ L - d`, exact sum identity, and an integer realization `b : Fin n → ℕ`
with `b 0 = 0`. -/
def H1 : Prop :=
  let CoreBeltway : List Bool → Prop := fun s =>
    ∃ (L : ℕ) (D : List ℕ) (n : ℕ) (hn : 2 ≤ n), s = encInstance L D ∧ 0 < L ∧
      D.length = n * (n - 1) ∧ D.Pairwise (· ≤ ·) ∧
      (∀ d ∈ D, 0 < d ∧ d < L) ∧
      ((D : Multiset ℕ).map fun d => L - d) = (D : Multiset ℕ) ∧
      2 * D.sum = n * (n - 1) * L ∧
      ∃ b : Fin n → ℕ, b ⟨0, by omega⟩ = 0 ∧ (∀ i, b i < L) ∧ Function.Injective b ∧
        ((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).val.map
          fun p => (b p.1 + L - b p.2) % L) = (D : Multiset ℕ)
  InP CoreBeltway ∨ NPHard CoreBeltway

/-- Polynomial-time composition for `Turing.TM2ComputableInPolyTime` on binary strings
(currently listed as `proof_wanted` in Mathlib). -/
def H2 : Prop :=
  (∀ (f : List Bool → List Bool) (g : List Bool → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f) →
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) g) →
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) (g ∘ f))) ∧
  (∀ (f g : List Bool → List Bool),
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f) →
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) g) →
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (g ∘ f)))

/-- Bidirectional polynomial-time reduction between `Beltway` and the canonical sorted integer
formulation (validating the encoding and sorting the distance list). -/
def H3 : Prop :=
  let CoreBeltway : List Bool → Prop := fun s =>
    ∃ (L : ℕ) (D : List ℕ) (n : ℕ) (hn : 2 ≤ n), s = encInstance L D ∧ 0 < L ∧
      D.length = n * (n - 1) ∧ D.Pairwise (· ≤ ·) ∧
      (∀ d ∈ D, 0 < d ∧ d < L) ∧
      ((D : Multiset ℕ).map fun d => L - d) = (D : Multiset ℕ) ∧
      2 * D.sum = n * (n - 1) * L ∧
      ∃ b : Fin n → ℕ, b ⟨0, by omega⟩ = 0 ∧ (∀ i, b i < L) ∧ Function.Injective b ∧
        ((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).val.map
          fun p => (b p.1 + L - b p.2) % L) = (D : Multiset ℕ)
  PolyReduces Beltway CoreBeltway ∧ PolyReduces CoreBeltway Beltway

theorem main : H1 → H2 → H3 → type_of% @OMA.S_beltway_ring_distances_polynomial_time.main := by
  rintro (⟨g, hg, hiff⟩ | hnp) ⟨hcompBool, hcompList⟩ ⟨⟨f1, hf1, hred1⟩, ⟨f2, hf2, hred2⟩⟩
  · left
    exact ⟨g ∘ f1, hcompBool f1 g hf1 hg, fun s => (hred1 s).trans (hiff (f1 s))⟩
  · right
    intro A hA
    obtain ⟨g, hg, hredA⟩ := hnp A hA
    exact ⟨f2 ∘ g, hcompList g f2 hg hf2, fun s => (hredA s).trans (hred2 (g s))⟩

end OMA.R_beltway_ring_distances_polynomial_time_R1
