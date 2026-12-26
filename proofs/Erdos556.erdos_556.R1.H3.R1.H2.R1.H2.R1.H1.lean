import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H2.R1.H2.R1.H1`

Self-contained proof of the 2-colour circumference Ramsey bound on `K_{3k+1}` (`k >= 5`):
for every graph `G` on `3*k + 1` vertices, either `G` or `Gᶜ` contains a cycle of length
at least `2*k + 1`.

More generally, we prove by strong induction on `r + s` that for all `r >= s >= 3` with
`(r, s) ≠ (3, 3)` and `(r, s) ≠ (4, 4)`, every 2-colouring of `K_{r + (s - 1)/2}` contains
a Red cycle of length `>= r` or a Blue cycle of length `>= s`.
-/

namespace CircumferenceRamsey

open SimpleGraph Finset

/- ### Part 1: Woodall's Hopping Lemma on `Option (Fin M)` -/

section Woodall

variable {M : ℕ} [NeZero M]

/-- A bijection `π : Fin M → Fin M` represents a Hamiltonian path of `G` on `Fin M`. -/
private def IsHamPath (G : SimpleGraph (Option (Fin M))) (π : Fin M → Fin M) : Prop :=
  Function.Bijective π ∧
  ∀ k : Fin M, (hk : k.val + 1 < M) → G.Adj (some (π k)) (some (π ⟨k.val + 1, hk⟩))

/-- `π` preserves both cycle edges `y - 1 — y` and `y — y + 1` of every vertex `y ∈ S`. -/
private def Preserves (S : Finset (Fin M)) (π : Fin M → Fin M) : Prop :=
  ∀ y ∈ S, ∀ k : Fin M, π k = y →
    (∃ h0 : 0 < k.val, π ⟨k.val - 1, by omega⟩ = y - 1 ∨ π ⟨k.val - 1, by omega⟩ = y + 1) ∧
    (∃ h1 : k.val + 1 < M, π ⟨k.val + 1, h1⟩ = y - 1 ∨ π ⟨k.val + 1, h1⟩ = y + 1)

/-- Reversing a Hamiltonian path `π`. -/
private def revPath (π : Fin M → Fin M) : Fin M → Fin M :=
  fun k => π ⟨M - 1 - k.val, by omega⟩

private lemma revPath_isHamPath {G : SimpleGraph (Option (Fin M))} {π : Fin M → Fin M}
    (hπ : IsHamPath G π) : IsHamPath G (revPath π) := by
  have hM0 : 0 < M := NeZero.pos M
  refine ⟨?_, ?_⟩
  · have hinv : Function.Bijective (fun k : Fin M => (⟨M - 1 - k.val, by omega⟩ : Fin M)) := by
      refine Function.bijective_iff_has_inverse.mpr ⟨fun k => ⟨M - 1 - k.val, by omega⟩, ?_, ?_⟩ <;>
      · intro k; have := k.isLt; ext; dsimp; omega
    exact hπ.1.comp hinv
  · intro k hk
    have h := (hπ.2 ⟨M - 1 - (k.val + 1), by omega⟩ (by dsimp; omega)).symm
    have heq : (⟨M - 1 - (k.val + 1) + 1, by omega⟩ : Fin M) = ⟨M - 1 - k.val, by omega⟩ := by
      ext; dsimp; omega
    rw [heq] at h
    exact h

private lemma revPath_preserves {S : Finset (Fin M)} {π : Fin M → Fin M}
    (hP : Preserves S π) : Preserves S (revPath π) := by
  have hM0 : 0 < M := NeZero.pos M
  intro y hy k hky
  have hklt := k.isLt
  have ⟨⟨h0, ha0⟩, ⟨h1, ha1⟩⟩ := hP y hy ⟨M - 1 - k.val, by omega⟩ hky
  dsimp only at h0 h1
  constructor
  · refine ⟨by omega, ?_⟩
    have heq : (⟨M - 1 - (k.val - 1), by omega⟩ : Fin M) = ⟨M - 1 - k.val + 1, by omega⟩ := by
      ext; dsimp; omega
    simpa only [revPath, heq] using ha1
  · refine ⟨by omega, ?_⟩
    have heq : (⟨M - 1 - (k.val + 1), by omega⟩ : Fin M) = ⟨M - 1 - k.val - 1, by omega⟩ := by
      ext; dsimp; omega
    simpa only [revPath, heq] using ha0

/-- Prefix reversal of `π` on `[0, r - 1]`, deleting `π (r - 1) — π r` and adding `π 0 — π r`. -/
private def prefRev (π : Fin M → Fin M) (r : ℕ) (hr : r < M) : Fin M → Fin M :=
  fun k => if hk : k.val < r then π ⟨r - 1 - k.val, by omega⟩ else π k

omit [NeZero M] in
private lemma prefRev_isHamPath {G : SimpleGraph (Option (Fin M))} {π : Fin M → Fin M}
    (hπ : IsHamPath G π) {r : ℕ} (hr0 : 0 < r) (hr : r < M)
    (hadj : G.Adj (some (π ⟨0, by omega⟩)) (some (π ⟨r, hr⟩))) :
    IsHamPath G (prefRev π r hr) := by
  refine ⟨?_, ?_⟩
  · let f : Fin M → Fin M := fun k => if k.val < r then ⟨r - 1 - k.val, by omega⟩ else k
    have hbij : Function.Bijective f := by
      refine Function.bijective_iff_has_inverse.mpr ⟨f, ?_, ?_⟩ <;>
      · intro k; ext; dsimp only [f]; by_cases h : k.val < r
        · rw [if_pos h, if_pos (by dsimp; omega)]; dsimp; omega
        · rw [if_neg h, if_neg h]
    have hcomp : prefRev π r hr = π ∘ f := by
      funext k; dsimp only [prefRev, f, Function.comp]
      by_cases h : k.val < r
      · rw [dif_pos h, if_pos h]
      · rw [dif_neg h, if_neg h]
    rw [hcomp]; exact hπ.1.comp hbij
  · intro k hk
    dsimp only [prefRev]
    by_cases h1 : k.val + 1 < r
    · rw [dif_pos (by omega), dif_pos h1]
      have h := (hπ.2 ⟨r - 1 - (k.val + 1), by omega⟩ (by dsimp; omega)).symm
      have heq : (⟨r - 1 - (k.val + 1) + 1, by omega⟩ : Fin M) = ⟨r - 1 - k.val, by omega⟩ := by
        ext; dsimp; omega
      rwa [heq] at h
    · by_cases h2 : k.val + 1 = r
      · rw [dif_pos (by omega), dif_neg (by omega)]
        have heq1 : (⟨r - 1 - k.val, by omega⟩ : Fin M) = ⟨0, by omega⟩ := by ext; dsimp; omega
        have heq2 : (⟨k.val + 1, hk⟩ : Fin M) = ⟨r, hr⟩ := by ext; dsimp; omega
        rw [heq1, heq2]; exact hadj
      · rw [dif_neg (by omega), dif_neg (by omega)]
        exact hπ.2 k hk

/-- Every vertex other than `π (r - 1)` and `π r` retains its exact pair of path neighbours
under `prefRev π r hr`. -/
private lemma prefRev_preserves {S : Finset (Fin M)} {π : Fin M → Fin M}
    (hP : Preserves S π) {r : ℕ} (hr0 : 0 < r) (hr : r < M)
    (hw : π ⟨r - 1, by omega⟩ ∉ S) (hy : π ⟨r, hr⟩ ∉ S) :
    Preserves S (prefRev π r hr) := by
  intro u hu k hku
  dsimp only [prefRev] at hku
  by_cases hkr : k.val < r
  · rw [dif_pos hkr] at hku
    have ⟨⟨h0, ha0⟩, ⟨h1, ha1⟩⟩ := hP u hu ⟨r - 1 - k.val, by omega⟩ hku
    dsimp only at h0 h1
    have hkn0 : k.val ≠ 0 := by
      intro hk0; apply hw
      have heq : (⟨r - 1 - k.val, by omega⟩ : Fin M) = ⟨r - 1, by omega⟩ := by ext; dsimp; omega
      rw [← heq, hku]; exact hu
    have hk_lt : k.val + 1 < r := by omega
    constructor
    · refine ⟨by omega, ?_⟩
      dsimp only [prefRev]; rw [dif_pos (by omega)]
      have heq : (⟨r - 1 - (k.val - 1), by omega⟩ : Fin M) = ⟨r - 1 - k.val + 1, by omega⟩ := by
        ext; dsimp; omega
      simpa only [heq] using ha1
    · refine ⟨by omega, ?_⟩
      dsimp only [prefRev]; rw [dif_pos hk_lt]
      have heq : (⟨r - 1 - (k.val + 1), by omega⟩ : Fin M) = ⟨r - 1 - k.val - 1, by omega⟩ := by
        ext; dsimp; omega
      simpa only [heq] using ha0
  · rw [dif_neg hkr] at hku
    have hkr_gt : r < k.val := by
      have hne : k.val ≠ r := by
        intro heq; apply hy
        have : k = ⟨r, hr⟩ := Fin.ext heq
        rw [← this, hku]; exact hu
      omega
    have ⟨⟨h0, ha0⟩, ⟨h1, ha1⟩⟩ := hP u hu k hku
    constructor
    · refine ⟨by omega, ?_⟩
      dsimp only [prefRev]; rw [dif_neg (by omega)]; exact ha0
    · refine ⟨h1, ?_⟩
      dsimp only [prefRev]; rw [dif_neg (by omega)]; exact ha1

/-- Woodall's inductive sets `X_j` and `Y_j` on `Fin M` for `G` on `Option (Fin M)`. -/
private def woodallXY (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj] :
    ℕ → Finset (Fin M) × Finset (Fin M)
  | 0 => (∅, ∅)
  | j + 1 =>
    let prevY := (woodallXY G j).2
    let Xj := Finset.univ.filter (fun u : Fin M =>
      G.Adj none (some u) ∨ ∃ y ∈ prevY, G.Adj (some y) (some u))
    let Yj := Finset.univ.filter (fun v : Fin M => v - 1 ∈ Xj ∧ v + 1 ∈ Xj)
    (Xj, Yj)

private def wX (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj] (j : ℕ) : Finset (Fin M) :=
  (woodallXY G j).1

private def wY (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj] (j : ℕ) : Finset (Fin M) :=
  (woodallXY G j).2

private lemma mem_wX_succ (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj] (j : ℕ) (u : Fin M) :
    u ∈ wX G (j + 1) ↔ G.Adj none (some u) ∨ ∃ y ∈ wY G j, G.Adj (some y) (some u) := by
  simp only [wX, wY, woodallXY, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_wY_succ (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj] (j : ℕ) (v : Fin M) :
    v ∈ wY G (j + 1) ↔ v - 1 ∈ wX G (j + 1) ∧ v + 1 ∈ wX G (j + 1) := by
  simp only [wX, wY, woodallXY, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma wX_mono (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj] :
    ∀ j : ℕ, wX G j ⊆ wX G (j + 1) ∧ wY G j ⊆ wY G (j + 1) := by
  intro j
  induction j with
  | zero => exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  | succ j ih =>
    have hX : wX G (j + 1) ⊆ wX G (j + 2) := by
      intro u hu
      rw [mem_wX_succ] at hu ⊢
      rcases hu with h0 | ⟨y, hy, hadj⟩
      · exact Or.inl h0
      · exact Or.inr ⟨y, ih.2 hy, hadj⟩
    have hY : wY G (j + 1) ⊆ wY G (j + 2) := by
      intro v hv
      rw [mem_wY_succ] at hv ⊢
      exact ⟨hX hv.1, hX hv.2⟩
    exact ⟨hX, hY⟩

private lemma wX_mono_le (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj]
    {i j : ℕ} (hij : i ≤ j) : wX G i ⊆ wX G j ∧ wY G i ⊆ wY G j := by
  induction hij with
  | refl => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  | @step m _ ih => exact ⟨ih.1.trans (wX_mono G m).1, ih.2.trans (wX_mono G m).2⟩

/-- Core cyclic path `v, v + 1, ..., v - 1` on `Fin M`, preserving all vertices outside `{v, v - 1}`. -/
private lemma cycPath_props {G : SimpleGraph (Option (Fin M))} (hM3 : 3 ≤ M)
    (hcyc : ∀ i : Fin M, G.Adj (some i) (some (i + 1))) (v : Fin M) :
    let π : Fin M → Fin M := fun k => v + k
    IsHamPath G π ∧
    v + ⟨0, by omega⟩ = v ∧
    v + ⟨M - 1, by omega⟩ = v - 1 ∧
    ∀ S : Finset (Fin M), v ∉ S → v - 1 ∉ S → Preserves S π := by
  intro π
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Function.bijective_iff_has_inverse.mpr ⟨fun x => x - v, fun x => add_sub_cancel_left v x, fun x => by dsimp only [π]; abel⟩
  · intro k hk
    have heq : (⟨k.val + 1, hk⟩ : Fin M) = k + 1 := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt hk]
    show G.Adj (some (v + k)) (some (v + ⟨k.val + 1, hk⟩))
    rw [heq, ← add_assoc]; exact hcyc (v + k)
  · show v + ⟨0, by omega⟩ = v; exact add_zero v
  · show v + ⟨M - 1, by omega⟩ = v - 1
    have h1 : (⟨M - 1, by omega⟩ : Fin M) + 1 = 0 := by
      ext; simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < M)]; rw [show M - 1 + 1 = M by omega, Nat.mod_self]
    have : v + ⟨M - 1, by omega⟩ + 1 = v := by rw [add_assoc, h1, add_zero]
    exact eq_sub_of_add_eq this
  · intro S hv hv1 y hy k hky
    have hklt := k.isLt
    have hk0 : 0 < k.val := by
      by_contra h0; push Not at h0
      have : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this] at hky
      have hvy : v = y := by simpa [π] using hky
      exact hv (hvy ▸ hy)
    have hk1 : k.val + 1 < M := by
      by_contra h1; push Not at h1
      have : k = ⟨M - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this] at hky
      have hm1 : v + ⟨M - 1, by omega⟩ = v - 1 := by
        have h' : (⟨M - 1, by omega⟩ : Fin M) + 1 = 0 := by
          ext; simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < M)]; rw [show M - 1 + 1 = M by omega, Nat.mod_self]
        exact eq_sub_of_add_eq (by rw [add_assoc, h', add_zero])
      have hv1y : v - 1 = y := hm1.symm.trans hky
      exact hv1 (hv1y ▸ hy)
    constructor
    · refine ⟨hk0, Or.inl ?_⟩
      show v + ⟨k.val - 1, by omega⟩ = y - 1
      rw [← hky]; dsimp only [π]
      have : (⟨k.val - 1, by omega⟩ : Fin M) + 1 = k := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]
      exact eq_sub_of_add_eq (by rw [add_assoc, this])
    · refine ⟨hk1, Or.inr ?_⟩
      show v + ⟨k.val + 1, hk1⟩ = y + 1
      rw [← hky]; dsimp only [π]
      have : (⟨k.val + 1, hk1⟩ : Fin M) = k + 1 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt hk1]
      rw [this, ← add_assoc]

set_option maxHeartbeats 800000 in
/-- Woodall's Hopping Lemma (Lemma 2.4). -/
theorem woodall_hopping (G : SimpleGraph (Option (Fin M))) [DecidableRel G.Adj]
    (hM3 : 3 ≤ M)
    (hcyc : ∀ i : Fin M, G.Adj (some i) (some (i + 1)))
    (hnoham : ¬ ∃ f : Fin (M + 1) → Option (Fin M),
      Function.Bijective f ∧ ∀ k : Fin (M + 1), G.Adj (f k) (f (k + 1))) :
    ∀ j : ℕ, 1 ≤ j →
      (∀ π : Fin M → Fin M, IsHamPath G π → Preserves (wY G (j - 1)) π →
        π ⟨0, by omega⟩ ∈ wX G j → π ⟨M - 1, by omega⟩ ∈ wX G j → False) ∧
      (∀ v : Fin M, v ∈ wX G j → v + 1 ∈ wX G j → False) ∧
      Disjoint (wX G j) (wY G (j - 1)) ∧
      Disjoint (wX G j) (wY G j) ∧
      (∀ a b : Fin M, a ≠ b → a + 1 ∈ wX G j → b + 1 ∈ wX G j → ¬ G.Adj (some a) (some b)) := by
  have hMpos : 0 < M := by omega
  have hclose_none : ∀ π : Fin M → Fin M, IsHamPath G π →
      G.Adj none (some (π ⟨0, hMpos⟩)) → G.Adj none (some (π ⟨M - 1, by omega⟩)) → False := by
    intro π hπ h0 h1
    apply hnoham
    have : NeZero (M + 1) := ⟨by omega⟩
    let f : Fin (M + 1) → Option (Fin M) := fun k =>
      if hk : k.val < M then some (π ⟨k.val, hk⟩) else none
    refine ⟨f, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro a b hab
        have haL := a.isLt; have hbL := b.isLt
        ext; dsimp only [f] at hab
        by_cases ha : a.val < M <;> by_cases hb : b.val < M
        · rw [dif_pos ha, dif_pos hb] at hab
          have heq := congrArg Fin.val (hπ.1.1 (Option.some.inj hab))
          exact heq
        · rw [dif_pos ha, dif_neg hb] at hab; exact False.elim (Option.some_ne_none _ hab)
        · rw [dif_neg ha, dif_pos hb] at hab; exact False.elim (Option.some_ne_none _ hab.symm)
        · omega
      · intro o
        cases o with
        | none => exact ⟨⟨M, by omega⟩, by simp [f]⟩
        | some v =>
          obtain ⟨k, rfl⟩ := hπ.1.2 v
          exact ⟨⟨k.val, by omega⟩, by simp [f, k.isLt]⟩
    · intro k
      have hkL := k.isLt
      by_cases hkM : k.val = M
      · have hk1 : (k + 1 : Fin (M + 1)) = ⟨0, by omega⟩ := by
          ext; simp [Fin.val_add, hkM, Nat.mod_eq_of_lt (by omega : 1 < M + 1)]
        rw [hk1]; dsimp only [f]; rw [dif_neg (by omega), dif_pos hMpos]; exact h0
      · have hk1_val : (k + 1 : Fin (M + 1)).val = k.val + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M + 1), Nat.mod_eq_of_lt (by omega : k.val + 1 < M + 1)]
        by_cases hkM1 : k.val + 1 = M
        · have hf1 : f k = some (π ⟨M - 1, by omega⟩) := by
            dsimp only [f]; rw [dif_pos (by omega)]; congr 2; ext; dsimp; omega
          have hf2 : f (k + 1) = none := by dsimp only [f]; rw [hk1_val, dif_neg (by omega)]
          rw [hf1, hf2]; exact h1.symm
        · have hf1 : f k = some (π ⟨k.val, by omega⟩) := by dsimp only [f]; rw [dif_pos (by omega)]
          have hf2 : f (k + 1) = some (π ⟨k.val + 1, by omega⟩) := by
            dsimp only [f]; rw [dif_pos (by omega)]; congr 2; ext; dsimp; exact hk1_val
          rw [hf1, hf2]; exact hπ.2 ⟨k.val, by omega⟩ (by dsimp; omega)
  have hmain : ∀ j : ℕ, 1 ≤ j →
      (∀ π : Fin M → Fin M, IsHamPath G π → Preserves (wY G (j - 1)) π →
        π ⟨0, hMpos⟩ ∈ wX G j → π ⟨M - 1, by omega⟩ ∈ wX G j → False) ∧
      (∀ v : Fin M, v ∈ wX G j → v + 1 ∈ wX G j → False) ∧
      Disjoint (wX G j) (wY G (j - 1)) ∧
      Disjoint (wX G j) (wY G j) := by
    intro j
    induction j with
    | zero => intro h0; omega
    | succ j ih =>
      intro _
      have hPa : ∀ π : Fin M → Fin M, IsHamPath G π → Preserves (wY G j) π →
          π ⟨0, hMpos⟩ ∈ wX G (j + 1) → π ⟨M - 1, by omega⟩ ∈ wX G (j + 1) → False := by
        intro π hπ hP ha hb
        cases j with
        | zero =>
          rw [mem_wX_succ] at ha hb; simp only [wY, woodallXY, Finset.notMem_empty, false_and, exists_false, or_false] at ha hb
          exact hclose_none π hπ ha hb
        | succ j' =>
          have ⟨hPa_prev, _, _, hDisj_prev⟩ := ih (by omega)
          have hsubY : wY G j' ⊆ wY G (j' + 1) := (wX_mono G j').2
          have hP_prev : Preserves (wY G j') π := fun u hu => hP u (hsubY hu)
          by_cases ha_old : π ⟨0, hMpos⟩ ∈ wX G (j' + 1)
          · by_cases hb_old : π ⟨M - 1, by omega⟩ ∈ wX G (j' + 1)
            · exact hPa_prev π hπ hP_prev ha_old hb_old
            · have hb_mem := hb
              rw [mem_wX_succ] at hb_mem
              rcases hb_mem with hnone | ⟨y, hy, hadj_yb⟩
              · exact hb_old (by rw [mem_wX_succ]; exact Or.inl hnone)
              · have hy_not_old : y ∉ wY G j' := fun hy' =>
                  hb_old (by rw [mem_wX_succ]; exact Or.inr ⟨y, hy', hadj_yb⟩)
                let ρ := revPath π
                have hρ := revPath_isHamPath hπ
                have hPρ := revPath_preserves hP
                obtain ⟨ky, hky⟩ := hρ.1.2 y
                have ⟨⟨hky0, hleft⟩, _⟩ := hPρ y hy ky hky
                have hadj0 : G.Adj (some (ρ ⟨0, hMpos⟩)) (some (ρ ky)) := by
                  have h0eq : ρ ⟨0, hMpos⟩ = π ⟨M - 1, by omega⟩ := rfl
                  change G.Adj (some (ρ ⟨0, hMpos⟩)) (some (revPath π ky))
                  rw [h0eq, hky]; exact hadj_yb.symm
                have hwX : ρ ⟨ky.val - 1, by omega⟩ ∈ wX G (j' + 1) := by
                  have hy_def := hy
                  rw [mem_wY_succ] at hy_def
                  change revPath π ⟨ky.val - 1, by omega⟩ ∈ wX G (j' + 1)
                  rcases hleft with h1 | h2
                  · rw [h1]; exact hy_def.1
                  · rw [h2]; exact hy_def.2
                have hw_notY : ρ ⟨ky.val - 1, by omega⟩ ∉ wY G j' := fun hwY =>
                  Finset.disjoint_left.mp hDisj_prev hwX (hsubY hwY)
                let ρ' := prefRev ρ ky.val ky.isLt
                have hρ' := prefRev_isHamPath hρ hky0 ky.isLt hadj0
                have hPρ' := prefRev_preserves (fun u hu => hPρ u (hsubY hu)) hky0 ky.isLt hw_notY (by rwa [hky])
                have h0' : ρ' ⟨0, hMpos⟩ ∈ wX G (j' + 1) := by
                  dsimp only [ρ', prefRev]; rw [dif_pos hky0]
                  have heq : (⟨ky.val - 1 - 0, by omega⟩ : Fin M) = ⟨ky.val - 1, by omega⟩ := by ext; simp
                  rw [heq]; exact hwX
                have h1' : ρ' ⟨M - 1, by omega⟩ ∈ wX G (j' + 1) := by
                  dsimp only [ρ', prefRev]; rw [dif_neg (by omega)]
                  have heq : ρ ⟨M - 1, by omega⟩ = π ⟨0, hMpos⟩ := by
                    dsimp only [ρ, revPath]; congr 1; ext; dsimp; omega
                  rw [heq]; exact ha_old
                exact hPa_prev ρ' hρ' hPρ' h0' h1'
          · have ha_mem := ha
            rw [mem_wX_succ] at ha_mem
            rcases ha_mem with hnone | ⟨y, hy, hadj_ya⟩
            · exact ha_old (by rw [mem_wX_succ]; exact Or.inl hnone)
            · have hy_not_old : y ∉ wY G j' := fun hy' =>
                ha_old (by rw [mem_wX_succ]; exact Or.inr ⟨y, hy', hadj_ya⟩)
              obtain ⟨ky, hky⟩ := hπ.1.2 y
              have ⟨⟨hky0, hleft⟩, ⟨hky1, hright⟩⟩ := hP y hy ky hky
              have hadj0 : G.Adj (some (π ⟨0, hMpos⟩)) (some (π ky)) := by rw [hky]; exact hadj_ya.symm
              have hwX : π ⟨ky.val - 1, by omega⟩ ∈ wX G (j' + 1) := by
                have hy_def := hy
                rw [mem_wY_succ] at hy_def
                rcases hleft with h1 | h2
                · rw [h1]; exact hy_def.1
                · rw [h2]; exact hy_def.2
              have hw_notY : π ⟨ky.val - 1, by omega⟩ ∉ wY G j' := fun hwY =>
                Finset.disjoint_left.mp hDisj_prev hwX (hsubY hwY)
              let π1 := prefRev π ky.val ky.isLt
              have hπ1 := prefRev_isHamPath hπ hky0 ky.isLt hadj0
              have hP1_old := prefRev_preserves hP_prev hky0 ky.isLt hw_notY (by rwa [hky])
              have h1_start : π1 ⟨0, hMpos⟩ ∈ wX G (j' + 1) := by
                dsimp only [π1, prefRev]; rw [dif_pos hky0]
                have heq : (⟨ky.val - 1 - 0, by omega⟩ : Fin M) = ⟨ky.val - 1, by omega⟩ := by ext; simp
                rw [heq]; exact hwX
              have h1_end_eq : π1 ⟨M - 1, by omega⟩ = π ⟨M - 1, by omega⟩ := by
                dsimp only [π1, prefRev]; rw [dif_neg (by omega)]
              by_cases hb_old : π ⟨M - 1, by omega⟩ ∈ wX G (j' + 1)
              · exact hPa_prev π1 hπ1 hP1_old h1_start (by rwa [h1_end_eq])
              · have hb_mem := hb
                rw [mem_wX_succ] at hb_mem
                rcases hb_mem with hnone | ⟨y', hy', hadj_yb⟩
                · exact hb_old (by rw [mem_wX_succ]; exact Or.inl hnone)
                · have hy'_not_old : y' ∉ wY G j' := fun hy'' =>
                    hb_old (by rw [mem_wX_succ]; exact Or.inr ⟨y', hy'', hadj_yb⟩)
                  let ρ := revPath π1
                  have hρ := revPath_isHamPath hπ1
                  have hPρ_old := revPath_preserves hP1_old
                  obtain ⟨ky', hky'⟩ := hρ.1.2 y'
                  have hky'_pos_and_X : ∃ h0 : 0 < ky'.val, ρ ⟨ky'.val - 1, by omega⟩ ∈ wX G (j' + 1) := by
                    by_cases hy'eq : y' = y
                    · have hky'_val : ky'.val = M - 1 - ky.val := by
                        have h1 : revPath π1 ⟨M - 1 - ky.val, by omega⟩ = y' := by
                          rw [hy'eq]
                          dsimp only [revPath, π1, prefRev]
                          have heq : M - 1 - (M - 1 - ky.val) = ky.val := by omega
                          rw [dif_neg (by omega)]
                          have heq2 : (⟨M - 1 - (M - 1 - ky.val), by omega⟩ : Fin M) = ky := Fin.ext heq
                          rw [heq2]; exact hky
                        exact congrArg Fin.val (hρ.1.1 (Eq.trans hky' h1.symm))
                      refine ⟨by omega, ?_⟩
                      have hval : ρ ⟨ky'.val - 1, by omega⟩ = π ⟨ky.val + 1, hky1⟩ := by
                        dsimp only [ρ, revPath, π1, prefRev]
                        rw [dif_neg (by omega)]
                        congr 1; ext; dsimp; omega
                      rw [hval]
                      have hy_def := hy
                      rw [mem_wY_succ] at hy_def
                      rcases hright with h1 | h2
                      · rw [h1]; exact hy_def.1
                      · rw [h2]; exact hy_def.2
                    · have hP1_y' : Preserves {y'} π1 := by
                        apply prefRev_preserves (fun u hu => hP u (by rw [Finset.mem_singleton.mp hu]; exact hy')) hky0 ky.isLt
                        · intro hmem; rw [Finset.mem_singleton] at hmem
                          exact Finset.disjoint_left.mp hDisj_prev hwX (hmem ▸ hy')
                        · intro hmem; rw [Finset.mem_singleton] at hmem; rw [hky] at hmem; exact hy'eq hmem.symm
                      have hPρ_y' := revPath_preserves hP1_y'
                      have ⟨⟨h0, hleft'⟩, _⟩ := hPρ_y' y' (Finset.mem_singleton_self y') ky' hky'
                      refine ⟨h0, ?_⟩
                      have hy'_def := hy'
                      rw [mem_wY_succ] at hy'_def
                      change revPath π1 ⟨ky'.val - 1, by omega⟩ ∈ wX G (j' + 1)
                      rcases hleft' with h1 | h2
                      · rw [h1]; exact hy'_def.1
                      · rw [h2]; exact hy'_def.2
                  obtain ⟨hky'0, hw'X⟩ := hky'_pos_and_X
                  have hadj0' : G.Adj (some (ρ ⟨0, hMpos⟩)) (some (ρ ky')) := by
                    have h0eq : ρ ⟨0, hMpos⟩ = π ⟨M - 1, by omega⟩ := h1_end_eq
                    change G.Adj (some (ρ ⟨0, hMpos⟩)) (some (revPath π1 ky'))
                    rw [h0eq, hky']; exact hadj_yb.symm
                  have hw'_notY : ρ ⟨ky'.val - 1, by omega⟩ ∉ wY G j' := fun hwY =>
                    Finset.disjoint_left.mp hDisj_prev hw'X (hsubY hwY)
                  let ρ' := prefRev ρ ky'.val ky'.isLt
                  have hρ' := prefRev_isHamPath hρ hky'0 ky'.isLt hadj0'
                  have hPρ' := prefRev_preserves hPρ_old hky'0 ky'.isLt hw'_notY (by rwa [hky'])
                  have h0' : ρ' ⟨0, hMpos⟩ ∈ wX G (j' + 1) := by
                    dsimp only [ρ', prefRev]; rw [dif_pos hky'0]
                    have heq : (⟨ky'.val - 1 - 0, by omega⟩ : Fin M) = ⟨ky'.val - 1, by omega⟩ := by ext; simp
                    rw [heq]; exact hw'X
                  have h1' : ρ' ⟨M - 1, by omega⟩ ∈ wX G (j' + 1) := by
                    dsimp only [ρ', prefRev]; rw [dif_neg (by omega)]
                    have heq : ρ ⟨M - 1, by omega⟩ = π1 ⟨0, hMpos⟩ := by
                      dsimp only [ρ, revPath]; congr 1; ext; dsimp; omega
                    rw [heq]; exact h1_start
                  exact hPa_prev ρ' hρ' hPρ' h0' h1'
      have hDisj_prev_step : Disjoint (wX G (j + 1)) (wY G j) := by
        cases j with
        | zero => exact Finset.disjoint_empty_right _
        | succ j' =>
          have ⟨hPa_prev, _, _, hDisj_prev⟩ := ih (by omega)
          have hsubY : wY G j' ⊆ wY G (j' + 1) := (wX_mono G j').2
          refine Finset.disjoint_left.mpr (fun v hvX hvY => ?_)
          have hv_not_oldX : v ∉ wX G (j' + 1) := fun h => Finset.disjoint_left.mp hDisj_prev h hvY
          have hvX_mem := hvX
          rw [mem_wX_succ] at hvX_mem
          rcases hvX_mem with hnone | ⟨y, hy, hadj_yv⟩
          · exact hv_not_oldX (by rw [mem_wX_succ]; exact Or.inl hnone)
          · have hy_not_old : y ∉ wY G j' := fun hy' =>
              hv_not_oldX (by rw [mem_wX_succ]; exact Or.inr ⟨y, hy', hadj_yv⟩)
            have hv_not_oldY : v ∉ wY G j' := fun hv' => by
              have hyX : y ∈ wX G (j' + 1) := by
                rw [mem_wX_succ]
                exact Or.inr ⟨v, hv', hadj_yv.symm⟩
              exact Finset.disjoint_left.mp hDisj_prev hyX hy
            have hv_def := hvY
            rw [mem_wY_succ] at hv_def
            have hv1_oldX : v - 1 ∈ wX G (j' + 1) := hv_def.1
            have hv1_not_Y : v - 1 ∉ wY G (j' + 1) := fun h => Finset.disjoint_left.mp hDisj_prev hv1_oldX h
            have ⟨hπc, hc0, hc1, hPc⟩ := cycPath_props hM3 hcyc v
            let πc : Fin M → Fin M := fun k => v + k
            have hPc_old : Preserves (wY G j') πc := hPc (wY G j') hv_not_oldY (fun h => hv1_not_Y (hsubY h))
            have hy_ne_v : y ≠ v := fun h => G.ne_of_adj hadj_yv (congrArg some h)
            have hy_ne_v1 : y ≠ v - 1 := fun h => hv1_not_Y (h ▸ hy)
            have hPc_y : Preserves {y} πc :=
              hPc {y} (Finset.notMem_singleton.mpr hy_ne_v.symm) (Finset.notMem_singleton.mpr hy_ne_v1.symm)
            obtain ⟨ky, hky⟩ := hπc.1.2 y
            have ⟨⟨hky0, hleft⟩, _⟩ := hPc_y y (Finset.mem_singleton_self y) ky hky
            have hadj0 : G.Adj (some (πc ⟨0, hMpos⟩)) (some (πc ky)) := by
              change G.Adj (some (v + ⟨0, hMpos⟩)) (some ((fun k => v + k) ky))
              rw [hc0, hky]; exact hadj_yv.symm
            have hwX : πc ⟨ky.val - 1, by omega⟩ ∈ wX G (j' + 1) := by
              have hy_def := hy
              rw [mem_wY_succ] at hy_def
              rcases hleft with h1 | h2
              · rw [h1]; exact hy_def.1
              · rw [h2]; exact hy_def.2
            have hw_notY : πc ⟨ky.val - 1, by omega⟩ ∉ wY G j' := fun h =>
              Finset.disjoint_left.mp hDisj_prev hwX (hsubY h)
            let π' := prefRev πc ky.val ky.isLt
            have hπ' := prefRev_isHamPath hπc hky0 ky.isLt hadj0
            have hP' := prefRev_preserves hPc_old hky0 ky.isLt hw_notY (by change (fun k => v + k) ky ∉ _; rw [hky]; exact hy_not_old)
            have h0' : π' ⟨0, hMpos⟩ ∈ wX G (j' + 1) := by
              dsimp only [π', prefRev]; rw [dif_pos hky0]
              have heq : (⟨ky.val - 1 - 0, by omega⟩ : Fin M) = ⟨ky.val - 1, by omega⟩ := by ext; simp
              rw [heq]; exact hwX
            have h1' : π' ⟨M - 1, by omega⟩ ∈ wX G (j' + 1) := by
              dsimp only [π', prefRev]; rw [dif_neg (by omega)]
              change v + ⟨M - 1, by omega⟩ ∈ wX G (j' + 1); rw [hc1]; exact hv1_oldX
            exact hPa_prev π' hπ' hP' h0' h1'
      have hPb : ∀ v : Fin M, v ∈ wX G (j + 1) → v + 1 ∈ wX G (j + 1) → False := by
        intro v hv hv1
        have ⟨hπc, hc0, hc1, hPc⟩ := cycPath_props hM3 hcyc (v + 1)
        have h1notY : v + 1 ∉ wY G j := fun h => Finset.disjoint_left.mp hDisj_prev_step hv1 h
        have hv_eq : v + 1 - 1 = v := add_sub_cancel_right v 1
        have h0notY : v + 1 - 1 ∉ wY G j := by rw [hv_eq]; exact fun h => Finset.disjoint_left.mp hDisj_prev_step hv h
        exact hPa (fun k => (v + 1) + k) hπc (hPc (wY G j) h1notY h0notY)
          (by show (v + 1) + ⟨0, hMpos⟩ ∈ _; rw [hc0]; exact hv1)
          (by show (v + 1) + ⟨M - 1, by omega⟩ ∈ _; rw [hc1, hv_eq]; exact hv)
      have hDisj_cur : Disjoint (wX G (j + 1)) (wY G (j + 1)) := by
        refine Finset.disjoint_left.mpr (fun v hvX hvY => ?_)
        rw [mem_wY_succ] at hvY
        exact hPb v hvX hvY.2
      exact ⟨hPa, hPb, hDisj_prev_step, hDisj_cur⟩
  intro j hj
  have ⟨hPa, hPb, hDisj_prev, hDisj_cur⟩ := hmain j hj
  refine ⟨hPa, hPb, hDisj_prev, hDisj_cur, ?_⟩
  intro a b hab ha1 hb1 hadj_ab
  have ha1_nY : a + 1 ∉ wY G (j - 1) := fun h => Finset.disjoint_left.mp hDisj_prev ha1 h
  have hb1_nY : b + 1 ∉ wY G (j - 1) := fun h => Finset.disjoint_left.mp hDisj_prev hb1 h
  have ha_nY : a ∉ wY G (j - 1) := by
    intro haY
    have hbX : b ∈ wX G j := by
      cases j with
      | zero => omega
      | succ j' =>
        rw [mem_wX_succ]
        exact Or.inr ⟨a, haY, hadj_ab⟩
    exact hPb b hbX hb1
  have hb_nY : b ∉ wY G (j - 1) := by
    intro hbY
    have haX : a ∈ wX G j := by
      cases j with
      | zero => omega
      | succ j' =>
        rw [mem_wX_succ]
        exact Or.inr ⟨b, hbY, hadj_ab.symm⟩
    exact hPb a haX ha1
  set s := (b - a).val
  have hs_pos : 0 < s := by
    by_contra h0; push Not at h0
    exact hab (sub_eq_zero.mp (Fin.ext (by omega : (b - a).val = 0))).symm
  have hs_lt : s < M := (b - a).isLt
  let π : Fin M → Fin M := fun k =>
    if k.val < s then a + 1 + k
    else a - ⟨k.val - s, by omega⟩
  have hπ_bij : Function.Bijective π := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun x =>
      if hx : (x - (a + 1)).val < s then ⟨(x - (a + 1)).val, by omega⟩
      else ⟨s + (a - x).val, by
        have hax : (a - x).val < M - s := by
          have hlt1 := (x - (a + 1)).isLt
          have hlt2 := (a - x).isLt
          by_contra hge; push Not at hge
          have h1 : (x - (a + 1)).val = M - 1 - (a - x).val := by
            have hsum : (x - (a + 1)) + (a - x) + 1 = 0 := by abel
            have hval := congrArg Fin.val hsum
            simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M)] at hval
            have hmod : ((x - (a + 1)).val + (a - x).val + 1) % M = 0 := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hval; exact hval
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
            have hq1 : q = 1 := by nlinarith
            rw [hq1, mul_one] at hq; omega
          omega
        omega⟩, ?_, ?_⟩
    · intro k
      have hkL := k.isLt
      by_cases hks : k.val < s
      · have hπk : π k = a + 1 + k := by dsimp only [π]; rw [if_pos hks]
        rw [hπk]; dsimp only
        have hsub : (a + 1 + k - (a + 1)).val < s := by rwa [add_sub_cancel_left]
        rw [dif_pos hsub]; ext; dsimp; rw [add_sub_cancel_left]
      · have hπk : π k = a - ⟨k.val - s, by omega⟩ := by dsimp only [π]; rw [if_neg hks]
        rw [hπk]; dsimp only
        have hax : a - (a - ⟨k.val - s, by omega⟩) = ⟨k.val - s, by omega⟩ := by abel
        have hnot : ¬ ((a - ⟨k.val - s, by omega⟩) - (a + 1)).val < s := by
          have hval : ((a - ⟨k.val - s, by omega⟩) - (a + 1)).val = M - 1 - (k.val - s) := by
            have hsum : ((a - ⟨k.val - s, by omega⟩) - (a + 1)) + ⟨k.val - s, by omega⟩ + 1 = 0 := by abel
            have hv := congrArg Fin.val hsum
            simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M)] at hv
            have hlt1 := ((a - ⟨k.val - s, by omega⟩) - (a + 1)).isLt
            have hlt2 : k.val - s < M := by omega
            have hmod : (((a - ⟨k.val - s, by omega⟩) - (a + 1)).val + (k.val - s) + 1) % M = 0 := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hv; exact hv
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
            have hq1 : q = 1 := by nlinarith
            rw [hq1, mul_one] at hq; omega
          omega
        rw [dif_neg hnot]; ext; dsimp; rw [hax]; dsimp; omega
    · intro x
      dsimp only
      by_cases hx : (x - (a + 1)).val < s
      · rw [dif_pos hx]; dsimp only [π]; rw [if_pos hx]
        have hmk : (⟨(x - (a + 1)).val, by omega⟩ : Fin M) = x - (a + 1) := Fin.ext rfl
        rw [hmk]; abel
      · rw [dif_neg hx]; dsimp only [π]
        rw [if_neg (by omega)]
        have hmk : (⟨s + (a - x).val - s, by omega⟩ : Fin M) = a - x := by ext; dsimp; omega
        rw [hmk]; abel
  have hπ_ham : IsHamPath G π := by
    refine ⟨hπ_bij, ?_⟩
    intro k hk
    by_cases h1 : k.val + 1 < s
    · dsimp only [π]; rw [if_pos (by omega), if_pos h1]
      have heq : (⟨k.val + 1, hk⟩ : Fin M) = k + 1 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt hk]
      rw [heq, ← add_assoc]; exact hcyc (a + 1 + k)
    · by_cases h2 : k.val + 1 = s
      · dsimp only [π]; rw [if_pos (by omega), if_neg (by omega)]
        have hleft : a + 1 + k = b := by
          have hk_eq : (1 : Fin M) + k = b - a := by
            ext; simp [Fin.val_add, s, Nat.mod_eq_of_lt (by omega : 1 < M), show 1 + k.val = s by omega, Nat.mod_eq_of_lt hs_lt]
          rw [add_assoc, hk_eq]; abel
        have hright : a - ⟨k.val + 1 - s, by omega⟩ = a := by
          have : (⟨k.val + 1 - s, by omega⟩ : Fin M) = 0 := by ext; dsimp; omega
          rw [this, sub_zero]
        rw [hleft, hright]; exact hadj_ab.symm
      · dsimp only [π]; rw [if_neg (by omega), if_neg (by omega)]
        have h := (hcyc (a - ⟨k.val + 1 - s, by omega⟩)).symm
        have heq : a - ⟨k.val + 1 - s, by omega⟩ + 1 = a - ⟨k.val - s, by omega⟩ := by
          have h1' : (⟨k.val - s, by omega⟩ : Fin M) + 1 = ⟨k.val + 1 - s, by omega⟩ := by
            ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M)]; rw [show k.val - s + 1 = k.val + 1 - s by omega, Nat.mod_eq_of_lt (by omega : k.val + 1 - s < M)]
          rw [← h1']; abel
        rwa [heq] at h
  have hπ_pres : Preserves (wY G (j - 1)) π := by
    intro y hy k hky
    have hk_ne0 : k.val ≠ 0 := by
      intro hk0; apply ha1_nY
      have : π k = a + 1 := by dsimp only [π]; rw [if_pos (by omega)]; have : k = 0 := Fin.ext hk0; rw [this, add_zero]
      rw [← this, hky]; exact hy
    have hk_ne_s1 : k.val ≠ s - 1 := by
      intro hks1; apply hb_nY
      have : π k = b := by
        dsimp only [π]; rw [if_pos (by omega)]
        have hk_eq : (1 : Fin M) + k = b - a := by
          ext; simp [Fin.val_add, s, Nat.mod_eq_of_lt (by omega : 1 < M), show 1 + k.val = s by omega, Nat.mod_eq_of_lt hs_lt]
        rw [add_assoc, hk_eq]; abel
      rw [← this, hky]; exact hy
    have hk_ne_s : k.val ≠ s := by
      intro hks; apply ha_nY
      have : π k = a := by
        dsimp only [π]; rw [if_neg (by omega)]
        have : (⟨k.val - s, by omega⟩ : Fin M) = 0 := by ext; dsimp; omega
        rw [this, sub_zero]
      rw [← this, hky]; exact hy
    have hk_ne_last : k.val ≠ M - 1 := by
      intro hkM; apply hb1_nY
      have : π k = b + 1 := by
        dsimp only [π]; rw [if_neg (by omega)]
        have hsum : (⟨k.val - s, by omega⟩ : Fin M) + (b - a) + 1 = 0 := by
          ext; simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < M)]
          rw [Nat.mod_add_mod, show k.val - s + (b - a).val + 1 = M by omega, Nat.mod_self]
        have h2 : - (⟨k.val - s, by omega⟩ : Fin M) = b - a + 1 := by
          apply neg_eq_of_add_eq_zero_right; rw [← add_assoc]; exact hsum
        rw [sub_eq_add_neg, h2]; abel
      rw [← this, hky]; exact hy
    by_cases hks : k.val < s
    · dsimp only [π] at hky; rw [if_pos hks] at hky
      constructor
      · refine ⟨by omega, Or.inl ?_⟩
        dsimp only [π]; rw [if_pos (by omega), ← hky]
        have h1 : (⟨k.val - 1, by omega⟩ : Fin M) + 1 = k := by
          ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M)]
          rw [show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]
        exact eq_sub_of_add_eq (by rw [add_assoc (a + 1), h1])
      · refine ⟨by omega, Or.inr ?_⟩
        dsimp only [π]; rw [if_pos (by omega), ← hky]
        have h1 : (⟨k.val + 1, by omega⟩ : Fin M) = k + 1 := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : k.val + 1 < M)]
        rw [h1]; abel
    · dsimp only [π] at hky; rw [if_neg hks] at hky
      constructor
      · refine ⟨by omega, Or.inr ?_⟩
        dsimp only [π]; rw [if_neg (by omega), ← hky]
        have h1 : (⟨k.val - 1 - s, by omega⟩ : Fin M) + 1 = ⟨k.val - s, by omega⟩ := by
          ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M)]
          rw [show k.val - 1 - s + 1 = k.val - s by omega, Nat.mod_eq_of_lt (by omega : k.val - s < M)]
        rw [← h1]; abel
      · refine ⟨by omega, Or.inl ?_⟩
        dsimp only [π]; rw [if_neg (by omega), ← hky]
        have h1 : (⟨k.val - s, by omega⟩ : Fin M) + 1 = ⟨k.val + 1 - s, by omega⟩ := by
          ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M)]
          rw [show k.val - s + 1 = k.val + 1 - s by omega, Nat.mod_eq_of_lt (by omega : k.val + 1 - s < M)]
        rw [← h1]; abel
  have hπ0 : π ⟨0, hMpos⟩ = a + 1 := by
    dsimp only [π]; rw [if_pos hs_pos]; exact add_zero (a + 1)
  have hπ1 : π ⟨M - 1, by omega⟩ = b + 1 := by
    dsimp only [π]; rw [if_neg (by omega)]
    have hsum : (⟨M - 1 - s, by omega⟩ : Fin M) + (b - a) + 1 = 0 := by
      ext; simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < M)]
      rw [Nat.mod_add_mod, show M - 1 - s + (b - a).val + 1 = M by omega, Nat.mod_self]
    have h2 : - (⟨M - 1 - s, by omega⟩ : Fin M) = b - a + 1 := by
      apply neg_eq_of_add_eq_zero_right; rw [← add_assoc]; exact hsum
    rw [sub_eq_add_neg, h2]; abel
  exact hPa π hπ_ham hπ_pres (by rw [hπ0]; exact ha1) (by rw [hπ1]; exact hb1)

end Woodall

/- ### Part 2: Cycle Constructors and Bipartite Woodall Spanning Cycle -/

section CycleHelpers

/-- Build `cycleGraph L ⊑ G` from an injective map `f : Fin L → V` with cyclic adjacencies. -/
private lemma cycle_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL3 : 3 ≤ L) [NeZero L]
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨f, ?_⟩, hfinj⟩
  intro a b hab
  have hsub : (a - b : Fin L) = 1 ∨ (b - a : Fin L) = 1 := by
    cases L with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ k =>
        simpa [cycleGraph] using hab
  rcases hsub with h | h
  · have ha : a = b + 1 := by rw [← h]; abel
    rw [ha]; exact (hfadj b).symm
  · have hb : b = a + 1 := by rw [← h]; abel
    rw [hb]; exact hfadj a

/-- Extract an injective cyclic map `f : Fin L → V` from `cycleGraph L ⊑ G` (`L >= 3`). -/
private lemma fin_of_cycle {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL3 : 3 ≤ L) [NeZero L]
    (hc : cycleGraph L ⊑ G) :
    ∃ f : Fin L → V, Function.Injective f ∧ ∀ i : Fin L, G.Adj (f i) (f (i + 1)) := by
  obtain ⟨emb⟩ := hc
  refine ⟨emb.toHom, emb.injective', fun i => emb.toHom.map_rel ?_⟩
  cases L with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      have h1 : ((i + 1 : Fin (k + 2)) - i) = 1 := add_sub_cancel_left i 1
      simpa [cycleGraph] using Or.inr h1

/-- Transport a cycle embedding along a graph inequality `G ≤ H`. -/
private lemma cycle_mono {V : Type*} {G H : SimpleGraph V} {L : ℕ} (hL3 : 3 ≤ L)
    (hle : G ≤ H) (hc : cycleGraph L ⊑ G) : cycleGraph L ⊑ H := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨f, hfinj, hfadj⟩ := fin_of_cycle hL3 hc
  exact cycle_of_fin_adj hL3 f hfinj (fun i => hle (hfadj i))

/-- Reversing a cyclic map `f : Fin L → V`. -/
private lemma cycle_rev {V : Type*} {G : SimpleGraph V} {L : ℕ} (_hL3 : 3 ≤ L) [NeZero L]
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    let f' : Fin L → V := fun i => f (-i)
    Function.Injective f' ∧ ∀ i : Fin L, G.Adj (f' i) (f' (i + 1)) := by
  refine ⟨fun a b hab => neg_injective (hfinj hab), fun i => ?_⟩
  have h := (hfadj (-(i + 1))).symm
  have heq : -(i + 1) + 1 = -i := by abel
  rw [heq] at h
  exact h

/-- Shifting a cyclic map `f : Fin L → V` by `s : Fin L`. -/
private lemma cycle_shift {V : Type*} {G : SimpleGraph V} {L : ℕ} (_hL3 : 3 ≤ L) [NeZero L]
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) (s : Fin L) :
    let f' : Fin L → V := fun i => f (s + i)
    Function.Injective f' ∧ ∀ i : Fin L, G.Adj (f' i) (f' (i + 1)) := by
  refine ⟨fun a b hab => add_left_cancel (hfinj hab), fun i => ?_⟩
  have h := hfadj (s + i)
  rwa [add_assoc] at h

/-- A bipartite graph has no odd cycle (in `Fin M`). -/
private lemma bip_no_odd_cycle {V : Type*} {F : SimpleGraph V} {X W : Finset V}
    (hdisj : Disjoint X W)
    (hbip : ∀ u v : V, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X))
    {M : ℕ} (hModd : M % 2 = 1) (hM3 : 3 ≤ M) [NeZero M]
    (f : Fin M → V) (hfadj : ∀ k : Fin M, F.Adj (f k) (f (k + 1))) : False := by
  have h0mem : f 0 ∈ X ∨ f 0 ∈ W := by
    rcases hbip _ _ (hfadj 0) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hpar : ∀ (P Q : Finset V), Disjoint P Q →
      (∀ u v, F.Adj u v → (u ∈ P ∧ v ∈ Q) ∨ (u ∈ Q ∧ v ∈ P)) →
      f 0 ∈ P → False := by
    intro P Q hPQ hbipPQ hf0
    have hstep : ∀ n : ℕ, (hn : n < M) →
        (n % 2 = 0 → f ⟨n, hn⟩ ∈ P) ∧ (n % 2 = 1 → f ⟨n, hn⟩ ∈ Q) := by
      intro n
      induction n with
      | zero => intro _; exact ⟨fun _ => hf0, fun h => by omega⟩
      | succ n ih =>
        intro hn
        have ⟨he, ho⟩ := ih (by omega)
        have hadj := hfadj ⟨n, by omega⟩
        have hsucc : (⟨n, by omega⟩ + 1 : Fin M) = ⟨n + 1, hn⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt hn]
        rw [hsucc] at hadj
        rcases hbipPQ _ _ hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨fun h0 => False.elim (Finset.disjoint_left.mp hPQ h1 (ho (by omega))),
            fun _ => h2⟩
        · exact ⟨fun _ => h2,
            fun h1' => False.elim (Finset.disjoint_left.mp hPQ (he (by omega)) h1)⟩
    have hlast : f ⟨M - 1, by omega⟩ ∈ P := (hstep (M - 1) (by omega)).1 (by omega)
    have hwrap := hfadj ⟨M - 1, by omega⟩
    have h0eq : (⟨M - 1, by omega⟩ + 1 : Fin M) = 0 := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), show M - 1 + 1 = M by omega]
    rw [h0eq] at hwrap
    rcases hbipPQ _ _ hwrap with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Finset.disjoint_left.mp hPQ hf0 h2
    · exact Finset.disjoint_left.mp hPQ hlast h1
  rcases h0mem with hX | hW
  · exact hpar X W hdisj hbip hX
  · exact hpar W X hdisj.symm (fun u v h => (hbip u v h).symm) hW

/-- Parity alternation along a cycle in a bipartite graph starting in `X`. -/
private lemma bip_cycle_parity {V : Type*} {F : SimpleGraph V} {X W : Finset V}
    (hdisj : Disjoint X W)
    (hbip : ∀ u v : V, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X))
    {M : ℕ} (hM2 : 2 ≤ M) [NeZero M] (g : Fin M → V) (hg0 : g ⟨0, by omega⟩ ∈ X)
    (hgadj : ∀ i : Fin M, F.Adj (g i) (g (i + 1))) :
    ∀ i : Fin M, (i.val % 2 = 0 → g i ∈ X) ∧ (i.val % 2 = 1 → g i ∈ W) := by
  intro i
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact ⟨fun _ => hg0, fun h => by dsimp at h; omega⟩
  | succ k ih =>
    have ⟨he, ho⟩ := ih (by omega)
    have hadj := hgadj ⟨k, by omega⟩
    have hsucc : (⟨k, by omega⟩ + 1 : Fin M) = ⟨k + 1, hk⟩ := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt hk]
    rw [hsucc] at hadj
    rcases hbip _ _ hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun h0 => False.elim (Finset.disjoint_left.mp hdisj h1 (ho (by dsimp at h0 ⊢; omega))),
        fun _ => h2⟩
    · exact ⟨fun _ => h2,
        fun h1' => False.elim (Finset.disjoint_left.mp hdisj (he (by dsimp at h1' ⊢; omega)) h1)⟩

/-- Partitioning a finset by a predicate and its negation sums to its cardinality. -/
private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp))]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

end CycleHelpers

section BipSpanningCycle

set_option maxHeartbeats 1200000 in
/-- Bipartite Woodall Spanning Cycle Lemma: if `F` is a bipartite graph on disjoint `(X, W)`
with `3 <= X.card`, `2 * X.card - 2 <= W.card`, every `x ∈ X` has degree `>= d` in `W`, and
`W.card + 2 <= 2 * d`, then `F` contains a cycle of length `2 * X.card`. -/
private theorem bip_spanning_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (X W : Finset V) (hdisj : Disjoint X W)
    (hbip : ∀ u v : V, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X))
    (hX3 : 3 ≤ X.card) (hWL : 2 * X.card - 2 ≤ W.card)
    (d : ℕ) (hdeg : ∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card)
    (h2d : W.card + 2 ≤ 2 * d) :
    cycleGraph (2 * X.card) ⊑ F := by
  classical
  have hcommon : ∀ u ∈ X, ∀ v ∈ X,
      2 ≤ ((W.filter (F.Adj u)) ∩ (W.filter (F.Adj v))).card := by
    intro u hu v hv
    have h1 := hdeg u hu
    have h2 := hdeg v hv
    have hunion : ((W.filter (F.Adj u)) ∪ (W.filter (F.Adj v))).card ≤ W.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ W) (Finset.filter_subset _ W))
    have hinc := Finset.card_union_add_card_inter (W.filter (F.Adj u)) (W.filter (F.Adj v))
    omega
  -- Predicate: `F` has a cycle of length `2 * r` starting in `X`
  let HasCyc : ℕ → Prop := fun r =>
    ∃ (hr2 : 2 ≤ r),
      haveI : NeZero (2 * r) := ⟨by omega⟩
      ∃ g : Fin (2 * r) → V, Function.Injective g ∧ g ⟨0, by omega⟩ ∈ X ∧
        ∀ i : Fin (2 * r), F.Adj (g i) (g (i + 1))
  -- Existence of a `C_4` (`r = 2`): pick two distinct vertices in `X` and two common neighbours in `W`
  have hhas2 : HasCyc 2 := by
    obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    obtain ⟨x2, hx2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx1]; omega : 0 < (X.erase x1).card)
    have hx2 : x2 ∈ X := Finset.mem_of_mem_erase hx2'
    have hx12 : x1 ≠ x2 := (Finset.ne_of_mem_erase hx2').symm
    set S := (W.filter (F.Adj x1)) ∩ (W.filter (F.Adj x2))
    have hS2 : 2 ≤ S.card := hcommon x1 hx1 x2 hx2
    obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨w2, hw2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw1]; omega : 0 < (S.erase w1).card)
    have hw2 : w2 ∈ S := Finset.mem_of_mem_erase hw2'
    have hw12 : w1 ≠ w2 := (Finset.ne_of_mem_erase hw2').symm
    have hw1_1 : w1 ∈ W ∧ F.Adj x1 w1 := Finset.mem_filter.mp (Finset.mem_inter.mp hw1).1
    have hw1_2 : w1 ∈ W ∧ F.Adj x2 w1 := Finset.mem_filter.mp (Finset.mem_inter.mp hw1).2
    have hw2_1 : w2 ∈ W ∧ F.Adj x1 w2 := Finset.mem_filter.mp (Finset.mem_inter.mp hw2).1
    have hw2_2 : w2 ∈ W ∧ F.Adj x2 w2 := Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2
    let g : Fin 4 → V := fun i =>
      if i.val = 0 then x1 else if i.val = 1 then w1 else if i.val = 2 then x2 else w2
    refine ⟨le_rfl, g, ?_, by simp [g, hx1], ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [g] at hab ⊢
      all_goals try rfl
      all_goals try exact absurd hab hx12
      all_goals try exact absurd hab.symm hx12
      all_goals try exact absurd hab hw12
      all_goals try exact absurd hab.symm hw12
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj hx1 (hab ▸ hw1_1.1))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj hx1 (hab ▸ hw2_1.1))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj hx2 (hab ▸ hw1_1.1))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj hx2 (hab ▸ hw2_1.1))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj hx1 (hab.symm ▸ hw1_1.1))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj hx1 (hab.symm ▸ hw2_1.1))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj hx2 (hab.symm ▸ hw1_1.1))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj hx2 (hab.symm ▸ hw2_1.1))
    · intro i
      fin_cases i
      · exact hw1_1.2
      · exact hw1_2.2.symm
      · exact hw2_2.2
      · exact hw2_1.2.symm
  -- Every `r` with `HasCyc r` satisfies `r <= X.card`
  have hr_le : ∀ r, HasCyc r → r ≤ X.card := by
    intro r ⟨hr2, g, hginj, hg0, hgadj⟩
    haveI : NeZero (2 * r) := ⟨by omega⟩
    have hpar := bip_cycle_parity hdisj hbip (by omega) g hg0 hgadj
    let ev : Fin r → V := fun i => g ⟨2 * i.val, by omega⟩
    have hev_inj : Function.Injective ev := fun a b hab => Fin.ext (by
      have := congrArg Fin.val (hginj hab); dsimp at this; omega)
    have hsub : (Finset.univ.image ev) ⊆ X := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact (hpar ⟨2 * i.val, by omega⟩).1 (by dsimp; omega)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hev_inj, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  let S_r := (Finset.range (X.card + 1)).filter HasCyc
  have hSr_ne : S_r.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hhas2⟩⟩
  set r := S_r.max' hSr_ne
  have hr_mem : HasCyc r := (Finset.mem_filter.mp (Finset.max'_mem S_r hSr_ne)).2
  have hr_ge2 : 2 ≤ r := hr_mem.1
  have hr_leX : r ≤ X.card := hr_le r hr_mem
  have hr_max : ∀ r', HasCyc r' → r' ≤ r := fun r' hr' =>
    Finset.le_max' S_r r' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hr_le r' hr'; omega), hr'⟩)
  obtain ⟨hr_ge2', g, hginj, hg0, hgadj⟩ := hr_mem
  haveI : NeZero (2 * r) := ⟨by omega⟩
  by_cases hdone : r = X.card
  · rw [← hdone]
    exact cycle_of_fin_adj (by omega) g hginj hgadj
  · exfalso
    have hr_lt : r < X.card := by omega
    have hpar := bip_cycle_parity hdisj hbip (by omega) g hg0 hgadj
    let xv : Fin r → V := fun i => g ⟨2 * i.val, by omega⟩
    let wv : Fin r → V := fun i => g ⟨2 * i.val + 1, by omega⟩
    have hxv_inj : Function.Injective xv := fun a b hab => Fin.ext (by
      have := congrArg Fin.val (hginj hab); dsimp at this; omega)
    have hwv_inj : Function.Injective wv := fun a b hab => Fin.ext (by
      have := congrArg Fin.val (hginj hab); dsimp at this; omega)
    have hxv_X : ∀ i : Fin r, xv i ∈ X := fun i => (hpar ⟨2 * i.val, by omega⟩).1 (by dsimp; omega)
    have hwv_W : ∀ i : Fin r, wv i ∈ W := fun i => (hpar ⟨2 * i.val + 1, by omega⟩).2 (by dsimp; omega)
    let Xin : Finset V := Finset.univ.image xv
    let Win : Finset V := Finset.univ.image wv
    have hXin_sub : Xin ⊆ X := fun u hu => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hxv_X i
    have hWin_sub : Win ⊆ W := fun u hu => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hwv_W i
    have hXin_card : Xin.card = r := by
      rw [Finset.card_image_of_injective _ hxv_inj, Finset.card_univ, Fintype.card_fin]
    have hWin_card : Win.card = r := by
      rw [Finset.card_image_of_injective _ hwv_inj, Finset.card_univ, Fintype.card_fin]
    -- Pick `z ∈ X \ Xin`
    have hex_z : (X \ Xin).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hXin_sub]; omega)
    obtain ⟨z, hz⟩ := hex_z
    have hzX : z ∈ X := (Finset.mem_sdiff.mp hz).1
    have hz_notin : z ∉ Xin := (Finset.mem_sdiff.mp hz).2
    let Wout : Finset V := W \ Win
    -- Define the bipartite hopping sets `(Xb j, Yb j)` on `X` and `Win`
    let hopStep : Finset V × Finset V → Finset V × Finset V := fun p =>
      let Y' := Win.filter (fun w => ∃ x ∈ p.1, F.Adj x w)
      let X' := p.1 ∪ (Finset.univ.filter (fun i : Fin r =>
        wv i ∈ Y' ∧ wv ⟨(i.val + r - 1) % r, Nat.mod_lt _ (by omega)⟩ ∈ Y')).image xv
      (X', Y')
    let Xb : ℕ → Finset V := fun j => (hopStep^[j] ({z}, ∅)).1
    let Yb : ℕ → Finset V := fun j => (hopStep^[j] ({z}, ∅)).2
    have hXb_zero : Xb 0 = {z} := rfl
    have hYb_zero : Yb 0 = ∅ := rfl
    have hXb_succ : ∀ j, Yb (j + 1) = Win.filter (fun w => ∃ x ∈ Xb j, F.Adj x w) ∧
        Xb (j + 1) = Xb j ∪ (Finset.univ.filter (fun i : Fin r =>
          wv i ∈ Yb (j + 1) ∧ wv ⟨(i.val + r - 1) % r, Nat.mod_lt _ (by omega)⟩ ∈ Yb (j + 1))).image xv := by
      intro j
      simp only [Xb, Yb, Function.iterate_succ_apply', hopStep, and_self]
    have hXb_mono : ∀ j, Xb j ⊆ Xb (j + 1) := fun j => by
      rw [(hXb_succ j).2]; exact Finset.subset_union_left
    have hYb_mono : ∀ j, Yb j ⊆ Yb (j + 1) := by
      intro j
      induction j with
      | zero => rw [hYb_zero]; exact Finset.empty_subset _
      | succ j _ =>
        intro w hw
        rw [(hXb_succ j).1] at hw
        rw [(hXb_succ (j + 1)).1]
        obtain ⟨hwWin, x, hx, hxw⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hwWin, x, hXb_mono j hx, hxw⟩
    have hYb_mono_le : ∀ {a b}, a ≤ b → Yb a ⊆ Yb b := by
      intro a b hab
      induction hab with
      | refl => exact Finset.Subset.rfl
      | step _ ih => exact ih.trans (hYb_mono _)
    have hYb_sub : ∀ j, Yb j ⊆ Win := by
      intro j
      cases j with
      | zero => rw [hYb_zero]; exact Finset.empty_subset _
      | succ j => rw [(hXb_succ j).1]; exact Finset.filter_subset _ _
    set Y := Yb r
    let Yidx : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => wv i ∈ Y)
    let Yminus : Finset V := Yidx.image xv
    have hYidx_card : Yidx.card = Y.card := by
      have heq : Yidx.image wv = Y := by
        ext w; simp only [Finset.mem_image, Yidx, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hw
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hYb_sub r hw)
          exact ⟨i, hw, rfl⟩
      rw [← heq, Finset.card_image_of_injective _ hwv_inj]
    have hYminus_card : Yminus.card = Y.card := by
      rw [← hYidx_card]
      exact Finset.card_image_of_injective _ hxv_inj
    have hz_not_Yminus : z ∉ Yminus := by
      intro hz'
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz'
      exact hz_notin (hi ▸ Finset.mem_image_of_mem xv (Finset.mem_univ _))
    -- External neighbourhoods in `Wout` of `{z} ∪ Yminus` are pairwise disjoint!
    have hdisj_ext : ∀ u ∈ insert z Yminus, ∀ v ∈ insert z Yminus, u ≠ v →
        Disjoint (Wout.filter (F.Adj u)) (Wout.filter (F.Adj v)) := by
      intro u hu v hv huv
      refine Finset.disjoint_left.mpr (fun w0 hw0u hw0v => ?_)
      have hw0_Wout : w0 ∈ Wout := (Finset.mem_filter.mp hw0u).1
      have hw0_W : w0 ∈ W := (Finset.mem_sdiff.mp hw0_Wout).1
      have hw0_notWin : w0 ∉ Win := (Finset.mem_sdiff.mp hw0_Wout).2
      have huw0 : F.Adj u w0 := (Finset.mem_filter.mp hw0u).2
      have hvw0 : F.Adj v w0 := (Finset.mem_filter.mp hw0v).2
      let M := 2 * r
      have hM3 : 3 ≤ M := by omega
      have : NeZero M := ⟨by omega⟩
      let toV : Option (Fin M) → V := fun o =>
        match o with
        | none => z
        | some k => g k
      have htoV_inj : Function.Injective toV := by
        intro a b hab
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some kb =>
            dsimp only [toV] at hab
            by_cases hpk : kb.val % 2 = 0
            · exact False.elim (hz_notin (by
                rw [hab]; exact Finset.mem_image.mpr ⟨⟨kb.val / 2, by omega⟩, Finset.mem_univ _, by
                  dsimp [xv]; congr 1; ext; dsimp; omega⟩))
            · exact False.elim (Finset.disjoint_left.mp hdisj hzX (hab ▸ (hpar kb).2 (by omega)))
        | some ka =>
          cases b with
          | none =>
            dsimp only [toV] at hab
            by_cases hpk : ka.val % 2 = 0
            · exact False.elim (hz_notin (by
                rw [← hab]; exact Finset.mem_image.mpr ⟨⟨ka.val / 2, by omega⟩, Finset.mem_univ _, by
                  dsimp [xv]; congr 1; ext; dsimp; omega⟩))
            · exact False.elim (Finset.disjoint_left.mp hdisj hzX (hab.symm ▸ (hpar ka).2 (by omega)))
          | some kb =>
            exact congrArg some (hginj hab)
      have hlocate : ∀ x ∈ insert z Yminus, ∃ o : Option (Fin M), toV o = x ∧
          (o = none ∨ ∃ a : Fin r, o = some ⟨2 * a.val, by omega⟩ ∧ wv a ∈ Y) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxY
        · exact ⟨none, rfl, Or.inl rfl⟩
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxY
          exact ⟨some ⟨2 * a.val, by omega⟩, rfl, Or.inr ⟨a, rfl, (Finset.mem_filter.mp ha).2⟩⟩
      obtain ⟨ou, hou_eq, hou_pos⟩ := hlocate u hu
      obtain ⟨ov, hov_eq, hov_pos⟩ := hlocate v hv
      have houv : ou ≠ ov := fun h => huv (hou_eq.symm.trans (h ▸ hov_eq))
      have hou_X : toV ou ∈ X := by
        rcases hou_pos with rfl | ⟨a, rfl, _⟩
        · exact hzX
        · exact hxv_X a
      have hov_X : toV ov ∈ X := by
        rcases hov_pos with rfl | ⟨a, rfl, _⟩
        · exact hzX
        · exact hxv_X a
      -- Auxiliary graph `Gstar` on `Option (Fin M)`: edges of `F` plus the single edge `{ou, ov}`
      let Gstar : SimpleGraph (Option (Fin M)) :=
        { Adj := fun a b =>
            a ≠ b ∧ (F.Adj (toV a) (toV b) ∨ (a = ou ∧ b = ov) ∨ (a = ov ∧ b = ou))
          symm := ⟨by
            intro a b ⟨hne, h⟩
            refine ⟨hne.symm, ?_⟩
            rcases h with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl h1.symm
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          loopless := ⟨fun a h => h.1 rfl⟩ }
      have hG_cyc : ∀ i : Fin M, Gstar.Adj (some i) (some (i + 1)) := by
        intro i
        have hne : (some i : Option (Fin M)) ≠ some (i + 1) := by
          intro h; have h1 := Option.some.inj h
          have : (1 : Fin M) = 0 := by
            have := congrArg (fun x => x - i) h1; simpa using this.symm
          have hv := congrArg Fin.val this
          simp [Nat.mod_eq_of_lt (by omega : 1 < M)] at hv
        exact ⟨hne, Or.inl (hgadj i)⟩
      -- `Gstar` has no Hamiltonian cycle on `Option (Fin M)` (otherwise replacing `{ou, ov}` by `u - w0 - v` gives a `2*(r+1)` cycle in `F`)
      have hG_noham : ¬ ∃ f : Fin (M + 1) → Option (Fin M),
          Function.Bijective f ∧ ∀ k : Fin (M + 1), Gstar.Adj (f k) (f (k + 1)) := by
        rintro ⟨f, hfbij, hfadj⟩
        have : NeZero (M + 1) := ⟨by omega⟩
        -- `f` cannot use only `F`-edges because `M + 1 = 2*r + 1` is odd and `F` is bipartite!
        have hex_edge : ∃ k0 : Fin (M + 1),
            (f k0 = ou ∧ f (k0 + 1) = ov) ∨ (f k0 = ov ∧ f (k0 + 1) = ou) := by
          by_contra hnone; push Not at hnone
          have hallF : ∀ k : Fin (M + 1), F.Adj (toV (f k)) (toV (f (k + 1))) := by
            intro k
            rcases (hfadj k).2 with hF | h1 | h2
            · exact hF
            · exact False.elim ((hnone k).1 h1.1 h1.2)
            · exact False.elim ((hnone k).2 h2.1 h2.2)
          exact bip_no_odd_cycle hdisj hbip (by omega) (by omega) (fun k => toV (f k)) hallF
        obtain ⟨k0, hk0⟩ := hex_edge
        -- Every OTHER step `k ≠ k0` of `f` must be an `F`-edge (by injectivity of `f`)!
        have hother : ∀ k : Fin (M + 1), k ≠ k0 → F.Adj (toV (f k)) (toV (f (k + 1))) := by
          intro k hkne
          rcases (hfadj k).2 with hF | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hF
          · exfalso
            rcases hk0 with ⟨ha, _⟩ | ⟨ha, hb⟩
            · exact hkne (hfbij.1 (h1.trans ha.symm))
            · have hk1 : k + 1 = k0 := hfbij.1 (h2.trans ha.symm)
              have hkk : k = k0 + 1 := hfbij.1 (h1.trans hb.symm)
              have h2eq : (1 : Fin (M + 1)) + 1 = 0 := by
                have h3 : k0 + (1 + 1) = k0 := by rw [← add_assoc, ← hkk]; exact hk1
                have := congrArg (fun x => x - k0) h3
                simpa using this
              have hv := congrArg Fin.val h2eq
              simp only [Fin.val_add, Fin.val_one', Fin.val_zero,
                Nat.mod_eq_of_lt (by omega : 1 < M + 1)] at hv
              rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < M + 1)] at hv; omega
          · exfalso
            rcases hk0 with ⟨ha, hb⟩ | ⟨ha, _⟩
            · have hkk : k = k0 + 1 := hfbij.1 (h1.trans hb.symm)
              have hk1 : k + 1 = k0 := hfbij.1 (h2.trans ha.symm)
              have h2eq : (1 : Fin (M + 1)) + 1 = 0 := by
                have h3 : k0 + (1 + 1) = k0 := by rw [← add_assoc, ← hkk]; exact hk1
                have := congrArg (fun x => x - k0) h3
                simpa using this
              have hv := congrArg Fin.val h2eq
              simp only [Fin.val_add, Fin.val_one', Fin.val_zero,
                Nat.mod_eq_of_lt (by omega : 1 < M + 1)] at hv
              rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < M + 1)] at hv; omega
            · exact hkne (hfbij.1 (h1.trans ha.symm))
        -- Build a cycle of length `2 * (r + 1) = M + 2` in `F` by inserting `w0` between `f k0` and `f (k0 + 1)`!
        have hw0_not_toV : ∀ o : Option (Fin M), toV o ≠ w0 := by
          intro o ho
          cases o with
          | none => dsimp [toV] at ho; exact Finset.disjoint_left.mp hdisj hzX (ho.symm ▸ hw0_W)
          | some k =>
            dsimp [toV] at ho
            by_cases hpk : k.val % 2 = 0
            · exact Finset.disjoint_left.mp hdisj ((hpar k).1 hpk) (ho.symm ▸ hw0_W)
            · exact hw0_notWin (ho ▸ Finset.mem_image.mpr ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, by
                dsimp [wv]; congr 1; ext; dsimp; omega⟩)
        have : NeZero (2 * (r + 1)) := ⟨by omega⟩
        let gnew : Fin (2 * (r + 1)) → V := fun j =>
          if hj : j.val < M + 1 then toV (f (k0 + 1 + ⟨j.val, hj⟩)) else w0
        have hgnew_inj : Function.Injective gnew := by
          intro a b hab
          have ha := a.isLt; have hb := b.isLt
          dsimp only [gnew] at hab
          by_cases ha1 : a.val < M + 1 <;> by_cases hb1 : b.val < M + 1
          · rw [dif_pos ha1, dif_pos hb1] at hab
            have h1 := add_left_cancel (hfbij.1 (htoV_inj hab))
            exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this; exact this)
          · rw [dif_pos ha1, dif_neg hb1] at hab
            exact absurd hab (hw0_not_toV _)
          · rw [dif_neg ha1, dif_pos hb1] at hab
            exact absurd hab.symm (hw0_not_toV _)
          · exact Fin.ext (by omega)
        have hgnew_0 : gnew ⟨0, by omega⟩ ∈ X := by
          dsimp only [gnew]; rw [dif_pos (by omega)]
          have h0eq : (⟨0, by omega⟩ : Fin (M + 1)) = 0 := rfl
          rw [h0eq, add_zero]
          rcases hk0 with ⟨_, h2⟩ | ⟨_, h2⟩
          · rw [h2]; exact hov_X
          · rw [h2]; exact hou_X
        have hgnew_adj : ∀ j : Fin (2 * (r + 1)), F.Adj (gnew j) (gnew (j + 1)) := by
          intro j
          have hj := j.isLt
          have hmod : (j + 1 : Fin (2 * (r + 1))).val =
              if j.val + 1 < 2 * (r + 1) then j.val + 1 else 0 := by
            simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * (r + 1))]
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : j.val + 1 = 2 * (r + 1) := by omega
              rw [this, Nat.mod_self]
          by_cases hj1 : j.val < M
          · have hjs : (j + 1 : Fin (2 * (r + 1))).val = j.val + 1 := by rw [hmod, if_pos (by omega)]
            dsimp only [gnew]
            rw [dif_pos (by omega), dif_pos (by omega)]
            have hne_k0 : k0 + 1 + ⟨j.val, by omega⟩ ≠ k0 := by
              intro h
              have h1 : (1 : Fin (M + 1)) + ⟨j.val, by omega⟩ = 0 := by
                have := congrArg (fun x => x - k0) h
                simpa [add_assoc] using this
              have hv := congrArg Fin.val h1
              simp only [Fin.val_add, Fin.val_one', Fin.val_zero,
                Nat.mod_eq_of_lt (by omega : 1 < M + 1)] at hv
              rw [Nat.mod_eq_of_lt (by omega : 1 + j.val < M + 1)] at hv; omega
            have hstep := hother (k0 + 1 + ⟨j.val, by omega⟩) hne_k0
            have hidx : (k0 + 1 + ⟨j.val, by omega⟩ : Fin (M + 1)) + 1 =
                k0 + 1 + ⟨(j + 1).val, by omega⟩ := by
              rw [add_assoc]; congr 1; ext
              simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M + 1), hjs]
              exact Nat.mod_eq_of_lt (by omega)
            rwa [hidx] at hstep
          · by_cases hj2 : j.val = M
            · have hjs : (j + 1 : Fin (2 * (r + 1))).val = M + 1 := by rw [hmod, if_pos (by omega)]; omega
              dsimp only [gnew]
              rw [dif_pos (by omega), dif_neg (by omega)]
              have hidx : (k0 + 1 + ⟨j.val, by omega⟩ : Fin (M + 1)) = k0 := by
                have h1 : (1 : Fin (M + 1)) + ⟨j.val, by omega⟩ = 0 := by
                  ext; simp only [Fin.val_add, Fin.val_one', Fin.val_zero,
                    Nat.mod_eq_of_lt (by omega : 1 < M + 1), hj2]
                  rw [show 1 + M = M + 1 by omega, Nat.mod_self]
                rw [add_assoc, h1, add_zero]
              rw [hidx]
              rcases hk0 with ⟨h1, _⟩ | ⟨h1, _⟩
              · rw [h1, hou_eq]; exact huw0
              · rw [h1, hov_eq]; exact hvw0
            · have hj3 : j.val = M + 1 := by omega
              have hjs : (j + 1 : Fin (2 * (r + 1))).val = 0 := by rw [hmod, if_neg (by omega)]
              dsimp only [gnew]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hidx : (k0 + 1 + ⟨(j + 1).val, by omega⟩ : Fin (M + 1)) = k0 + 1 := by
                have h0 : (⟨(j + 1).val, by omega⟩ : Fin (M + 1)) = 0 := Fin.ext hjs
                rw [h0, add_zero]
              rw [hidx]
              rcases hk0 with ⟨_, h2⟩ | ⟨_, h2⟩
              · rw [h2, hov_eq]; exact hvw0.symm
              · rw [h2, hou_eq]; exact huw0.symm
        have hle := hr_max (r + 1) ⟨by omega, gnew, hgnew_inj, hgnew_0, hgnew_adj⟩
        omega
      -- Relate `(Xb j, Yb j)` to Woodall's `(wX Gstar j, wY Gstar j)`!
      have hhop_rel : ∀ j : ℕ,
          (∀ i : Fin r, wv i ∈ Yb j → (⟨2 * i.val + 1, by omega⟩ : Fin M) ∈ wX Gstar j) ∧
          (∀ i : Fin r, xv i ∈ Xb j → j ≥ 1 → (⟨2 * i.val, by omega⟩ : Fin M) ∈ wY Gstar j) := by
        intro j
        induction j with
        | zero =>
          refine ⟨fun i hi => by rw [hYb_zero] at hi; exact absurd hi (Finset.notMem_empty _),
            fun _ _ h => by omega⟩
        | succ j ih =>
          have hX_step : ∀ i : Fin r, wv i ∈ Yb (j + 1) →
              (⟨2 * i.val + 1, by omega⟩ : Fin M) ∈ wX Gstar (j + 1) := by
            intro i hi
            rw [(hXb_succ j).1] at hi
            obtain ⟨_, x, hx, hxw⟩ := Finset.mem_filter.mp hi
            have hne_o : ∀ a b : Option (Fin M), F.Adj (toV a) (toV b) → Gstar.Adj a b := fun a b h =>
              ⟨fun hab => F.ne_of_adj h (congrArg toV hab), Or.inl h⟩
            cases j with
            | zero =>
              rw [hXb_zero, Finset.mem_singleton] at hx; subst hx
              rw [mem_wX_succ]
              exact Or.inl (hne_o none (some ⟨2 * i.val + 1, by omega⟩) hxw)
            | succ j' =>
              -- Either `x = z` or `x = xv a` for some `a`
              by_cases hxz : x = z
              · subst hxz
                have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin M) ∈ wX Gstar 1 := by
                  rw [mem_wX_succ]; exact Or.inl (hne_o none (some ⟨2 * i.val + 1, by omega⟩) hxw)
                exact (wX_mono_le Gstar (by omega : 1 ≤ j' + 2)).1 h1
              · have hx_in_Xin : x ∈ Xin := by
                  have hsub : ∀ t, Xb t ⊆ insert z Xin := by
                    intro t
                    induction t with
                    | zero => rw [hXb_zero]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self z Xin)
                    | succ t iht =>
                      rw [(hXb_succ t).2]
                      refine Finset.union_subset iht (fun u hu => ?_)
                      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
                      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem xv (Finset.mem_univ a))
                  exact (Finset.mem_insert.mp (hsub (j' + 1) hx)).resolve_left hxz
                obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx_in_Xin
                have haY : (⟨2 * a.val, by omega⟩ : Fin M) ∈ wY Gstar (j' + 1) :=
                  ih.2 a hx (by omega)
                rw [mem_wX_succ]
                exact Or.inr ⟨⟨2 * a.val, by omega⟩, haY,
                  hne_o (some ⟨2 * a.val, by omega⟩) (some ⟨2 * i.val + 1, by omega⟩) hxw⟩
          refine ⟨hX_step, fun i hi _ => ?_⟩
          rw [(hXb_succ j).2] at hi
          rcases Finset.mem_union.mp hi with hi_old | hi_new
          · cases j with
            | zero =>
              rw [hXb_zero, Finset.mem_singleton] at hi_old
              exact False.elim (hz_notin (hi_old ▸ Finset.mem_image_of_mem xv (Finset.mem_univ i)))
            | succ j' =>
              exact (wX_mono Gstar (j' + 1)).2 (ih.2 i hi_old (by omega))
          · obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hi_new
            have hai : a = i := hxv_inj haeq
            subst hai
            have ⟨ha1, ha2⟩ := (Finset.mem_filter.mp ha).2
            rw [mem_wY_succ]
            have hplus : (⟨2 * a.val, by omega⟩ : Fin M) + 1 = ⟨2 * a.val + 1, by omega⟩ := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M),
                Nat.mod_eq_of_lt (by omega : 2 * a.val + 1 < M)]
            have hminus : (⟨2 * a.val, by omega⟩ : Fin M) - 1 =
                ⟨2 * ((a.val + r - 1) % r) + 1, by have := Nat.mod_lt (a.val + r - 1) (by omega : 0 < r); omega⟩ := by
              have hsum : (⟨2 * ((a.val + r - 1) % r) + 1, by
                  have := Nat.mod_lt (a.val + r - 1) (by omega : 0 < r); omega⟩ : Fin M) + 1 =
                  ⟨2 * a.val, by omega⟩ := by
                ext
                simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M)]
                by_cases ha0 : a.val = 0
                · have hm : (a.val + r - 1) % r = r - 1 := by rw [ha0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                  rw [hm, ha0]; simp only [mul_zero]
                  have : 2 * (r - 1) + 1 + 1 = M := by omega
                  rw [this, Nat.mod_self]
                · have hm : (a.val + r - 1) % r = a.val - 1 := by
                    have : a.val + r - 1 = (a.val - 1) + r := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hm]
                  have : 2 * (a.val - 1) + 1 + 1 = 2 * a.val := by omega
                  rw [this, Nat.mod_eq_of_lt (by omega)]
              exact (eq_sub_of_add_eq hsum).symm
            exact ⟨by rw [hminus]; exact hX_step _ ha2, by rw [hplus]; exact hX_step _ ha1⟩
      -- Apply Woodall's Hopping Lemma to `Gstar` at `j = r`!
      have hwh := woodall_hopping Gstar hM3 hG_cyc hG_noham r (by omega)
      have hPb := hwh.2.1
      have hPredIndep := hwh.2.2.2.2
      have hG_ou_ov : Gstar.Adj ou ov := ⟨houv, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      rcases hou_pos with rfl | ⟨a, rfl, haY⟩
      · rcases hov_pos with rfl | ⟨b, rfl, hbY⟩
        · exact houv rfl
        · have hb1 : (⟨2 * b.val, by omega⟩ : Fin M) + 1 ∈ wX Gstar r := by
            have heq : (⟨2 * b.val, by omega⟩ : Fin M) + 1 = ⟨2 * b.val + 1, by omega⟩ := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M),
                Nat.mod_eq_of_lt (by omega : 2 * b.val + 1 < M)]
            rw [heq]; exact (hhop_rel r).1 b hbY
          have hb0 : (⟨2 * b.val, by omega⟩ : Fin M) ∈ wX Gstar r := by
            apply (wX_mono_le Gstar (by omega : 1 ≤ r)).1
            rw [mem_wX_succ]; exact Or.inl hG_ou_ov
          exact hPb _ hb0 hb1
      · rcases hov_pos with rfl | ⟨b, rfl, hbY⟩
        · have ha1 : (⟨2 * a.val, by omega⟩ : Fin M) + 1 ∈ wX Gstar r := by
            have heq : (⟨2 * a.val, by omega⟩ : Fin M) + 1 = ⟨2 * a.val + 1, by omega⟩ := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M),
                Nat.mod_eq_of_lt (by omega : 2 * a.val + 1 < M)]
            rw [heq]; exact (hhop_rel r).1 a haY
          have ha0 : (⟨2 * a.val, by omega⟩ : Fin M) ∈ wX Gstar r := by
            apply (wX_mono_le Gstar (by omega : 1 ≤ r)).1
            rw [mem_wX_succ]; exact Or.inl hG_ou_ov.symm
          exact hPb _ ha0 ha1
        · have hab_ne : (⟨2 * a.val, by omega⟩ : Fin M) ≠ ⟨2 * b.val, by omega⟩ := fun h =>
            houv (congrArg some h)
          have ha1 : (⟨2 * a.val, by omega⟩ : Fin M) + 1 ∈ wX Gstar r := by
            have heq : (⟨2 * a.val, by omega⟩ : Fin M) + 1 = ⟨2 * a.val + 1, by omega⟩ := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M),
                Nat.mod_eq_of_lt (by omega : 2 * a.val + 1 < M)]
            rw [heq]; exact (hhop_rel r).1 a haY
          have hb1 : (⟨2 * b.val, by omega⟩ : Fin M) + 1 ∈ wX Gstar r := by
            have heq : (⟨2 * b.val, by omega⟩ : Fin M) + 1 = ⟨2 * b.val + 1, by omega⟩ := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M),
                Nat.mod_eq_of_lt (by omega : 2 * b.val + 1 < M)]
            rw [heq]; exact (hhop_rel r).1 b hbY
          exact hPredIndep _ _ hab_ne ha1 hb1 hG_ou_ov
    -- Now count external neighbours in `Wout`!
    set s := Y.card
    have hs_le_r : s ≤ r := by
      calc s = Y.card := rfl
        _ ≤ Win.card := Finset.card_le_card (hYb_sub r)
        _ = r := hWin_card
    have hWout_card : Wout.card = W.card - r := by
      rw [Finset.card_sdiff_of_subset hWin_sub, hWin_card]
    -- Show `1 <= s`: if `s = 0` then `z` has `>= d` neighbours in `Wout`, while any `x ∈ Xin` has
    -- `>= 2` common neighbours with `z`, so `z` must share a neighbour in `Wout` with `xv 0`?
    -- Actually even simpler: if `s = 0`, `z` has all `>= d` neighbours in `Wout`, so `d <= W.card - r`,
    -- AND pick `x0 = xv 0`: `x0` has `>= 2` common neighbours with `z`, all of which lie in `Wout`
    -- (since `z` has NO neighbours in `Win`!), impossible? Wait: `xv 0` is NOT in `Yminus` if `s = 0`!
    -- Instead, `z` has `<= Wout.card = W.card - r` neighbours if `s = 0`:
    -- wait `d <= W.card - r` with `2*d >= W.card + 2` only gives `r <= W.card - d <= d - 2`.
    -- Better: if `s = 0`, `z` has ZERO neighbours in `Win`, so ALL `>= 2` common neighbours of `z`
    -- and `xv 0` lie in `Wout`; wait that's fine! What if `s = 0`?
    -- If `s = 0`, `z` and `xv 0` share `w1 ∈ Wout`, AND `z` and `xv 1` share `w2 ∈ Wout`?
    -- WAIT: if `z` has a neighbour in `Win` then `s >= 1`; if `z` has NO neighbour in `Win`,
    -- then `W.filter (F.Adj z) ⊆ Wout`, and EVERY `x ∈ Xin` has `|N(x) ∩ N(z)| >= 2`,
    -- so EVERY `x ∈ Xin` has `>= 2` neighbours in `Wout`!
    -- Pick `w1 ∈ N(z) ∩ N(xv 0) ⊆ Wout`, and pick `w2 ∈ (N(z) ∩ N(xv 1)) \ {w1} ⊆ Wout` (exists since `|N(z) ∩ N(xv 1)| >= 2`!)
    -- Replace edge `xv 0 - wv 0 - xv 1` on `C*` by `xv 0 - w1 - z - w2 - xv 1`!!
    -- Length increases by `+2` (`2*r + 2 = 2*(r + 1)`), CONTRADICTING maximality of `r`!!
    have hs1 : 1 ≤ s := by
      by_contra hs0
      have hYemp : Y = ∅ := Finset.card_eq_zero.mp (by omega)
      have hz_no_Win : ∀ w ∈ Win, ¬ F.Adj z w := by
        intro w hw hzw
        have hwY1 : w ∈ Yb 1 := by
          rw [(hXb_succ 0).1]
          exact Finset.mem_filter.mpr ⟨hw, z, Finset.mem_singleton_self z, hzw⟩
        have hwY : w ∈ Y := hYb_mono_le (by omega : 1 ≤ r) hwY1
        rw [hYemp] at hwY; exact Finset.notMem_empty w hwY
      have h0X : xv ⟨0, by omega⟩ ∈ X := hxv_X ⟨0, by omega⟩
      have h1X : xv ⟨1, by omega⟩ ∈ X := hxv_X ⟨1, by omega⟩
      set S0 := (W.filter (F.Adj z)) ∩ (W.filter (F.Adj (xv ⟨0, by omega⟩)))
      set S1 := (W.filter (F.Adj z)) ∩ (W.filter (F.Adj (xv ⟨1, by omega⟩)))
      have hS0 : 2 ≤ S0.card := hcommon z hzX (xv ⟨0, by omega⟩) h0X
      have hS1 : 2 ≤ S1.card := hcommon z hzX (xv ⟨1, by omega⟩) h1X
      obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by omega : 0 < S0.card)
      obtain ⟨w2, hw2'⟩ := Finset.card_pos.mp (by
        have := Finset.card_erase_le (s := S1) (a := w1)
        by_cases hm : w1 ∈ S1
        · rw [Finset.card_erase_of_mem hm]; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega : 0 < (S1.erase w1).card)
      have hw2 : w2 ∈ S1 := Finset.mem_of_mem_erase hw2'
      have hw12 : w1 ≠ w2 := (Finset.ne_of_mem_erase hw2').symm
      have hw1z : w1 ∈ W ∧ F.Adj z w1 := Finset.mem_filter.mp (Finset.mem_inter.mp hw1).1
      have hw1x : F.Adj (xv ⟨0, by omega⟩) w1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw1).2).2
      have hw2z : w2 ∈ W ∧ F.Adj z w2 := Finset.mem_filter.mp (Finset.mem_inter.mp hw2).1
      have hw2x : F.Adj (xv ⟨1, by omega⟩) w2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).2
      have hw1_notWin : w1 ∉ Win := fun h => hz_no_Win w1 h hw1z.2
      have hw2_notWin : w2 ∉ Win := fun h => hz_no_Win w2 h hw2z.2
      -- Replace `g 1 = wv 0` between `g 0 = xv 0` and `g 2 = xv 1` by `[w1, z, w2]` -> cycle of length `2*(r+1)`!
      have : NeZero (2 * (r + 1)) := ⟨by omega⟩
      let gnew : Fin (2 * (r + 1)) → V := fun j =>
        if j.val = 0 then g ⟨0, by omega⟩
        else if j.val = 1 then w1
        else if j.val = 2 then z
        else if j.val = 3 then w2
        else g ⟨j.val - 2, by have := j.isLt; omega⟩
      have hnot_g : ∀ u, (u = w1 ∨ u = w2 ∨ u = z) → ∀ k : Fin (2 * r), g k ≠ u := by
        intro u hu k hk
        by_cases hpk : k.val % 2 = 0
        · have hgX : g k ∈ X := (hpar k).1 hpk
          rcases hu with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp hdisj hgX (hk ▸ hw1z.1)
          · exact Finset.disjoint_left.mp hdisj hgX (hk ▸ hw2z.1)
          · exact hz_notin (hk ▸ Finset.mem_image.mpr ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, by
              dsimp [xv]; congr 1; ext; dsimp; omega⟩)
        · have hgW : g k ∈ Win := Finset.mem_image.mpr ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, by
            dsimp [wv]; congr 1; ext; dsimp; omega⟩
          rcases hu with rfl | rfl | rfl
          · exact hw1_notWin (hk ▸ hgW)
          · exact hw2_notWin (hk ▸ hgW)
          · exact Finset.disjoint_left.mp hdisj hzX (hk ▸ hWin_sub hgW)
      have hzw1 : z ≠ w1 := fun h => Finset.disjoint_left.mp hdisj hzX (h ▸ hw1z.1)
      have hzw2 : z ≠ w2 := fun h => Finset.disjoint_left.mp hdisj hzX (h ▸ hw2z.1)
      have hgnew_inj : Function.Injective gnew := by
        intro a b hab
        have ha := a.isLt; have hb := b.isLt
        dsimp only [gnew] at hab
        split_ifs at hab with ha0 hb0 hb1 hb2 hb3 ha1 hb1' hb2' hb3' ha2 hb2'' hb3'' ha3 hb3'''
        all_goals try exact Fin.ext (by omega)
        all_goals try exact absurd hab (hnot_g _ (Or.inl rfl) _)
        all_goals try exact absurd hab.symm (hnot_g _ (Or.inl rfl) _)
        all_goals try exact absurd hab (hnot_g _ (Or.inr (Or.inl rfl)) _)
        all_goals try exact absurd hab.symm (hnot_g _ (Or.inr (Or.inl rfl)) _)
        all_goals try exact absurd hab (hnot_g _ (Or.inr (Or.inr rfl)) _)
        all_goals try exact absurd hab.symm (hnot_g _ (Or.inr (Or.inr rfl)) _)
        all_goals try exact absurd hab hw12
        all_goals try exact absurd hab.symm hw12
        all_goals try exact absurd hab hzw1
        all_goals try exact absurd hab.symm hzw1
        all_goals try exact absurd hab hzw2
        all_goals try exact absurd hab.symm hzw2
        all_goals (have h1 := congrArg Fin.val (hginj hab); dsimp at h1; exact Fin.ext (by omega))
      have hgnew_adj : ∀ j : Fin (2 * (r + 1)), F.Adj (gnew j) (gnew (j + 1)) := by
        intro j
        have hj := j.isLt
        have hmod : (j + 1 : Fin (2 * (r + 1))).val =
            if j.val + 1 < 2 * (r + 1) then j.val + 1 else 0 := by
          simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * (r + 1))]
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · have : j.val + 1 = 2 * (r + 1) := by omega
            rw [this, Nat.mod_self]
        by_cases hj0 : j.val = 0
        · have hjs : (j + 1 : Fin (2 * (r + 1))).val = 1 := by rw [hmod, if_pos (by omega), hj0]
          dsimp only [gnew]; rw [if_pos hj0, if_neg (by omega), if_pos hjs]; exact hw1x
        · by_cases hj1 : j.val = 1
          · have hjs : (j + 1 : Fin (2 * (r + 1))).val = 2 := by rw [hmod, if_pos (by omega), hj1]
            dsimp only [gnew]; rw [if_neg (by omega), if_pos hj1, if_neg (by omega), if_neg (by omega), if_pos hjs]
            exact hw1z.2.symm
          · by_cases hj2 : j.val = 2
            · have hjs : (j + 1 : Fin (2 * (r + 1))).val = 3 := by rw [hmod, if_pos (by omega), hj2]
              dsimp only [gnew]
              rw [if_neg (by omega), if_neg (by omega), if_pos hj2,
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hjs]
              exact hw2z.2
            · by_cases hj3 : j.val = 3
              · have hjs : (j + 1 : Fin (2 * (r + 1))).val = 4 := by rw [hmod, if_pos (by omega), hj3]
                dsimp only [gnew]
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hj3,
                    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                have heq : (⟨(j + 1).val - 2, by omega⟩ : Fin (2 * r)) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [heq]; exact hw2x.symm
              · by_cases hjl : j.val + 1 < 2 * (r + 1)
                · have hjs : (j + 1 : Fin (2 * (r + 1))).val = j.val + 1 := by rw [hmod, if_pos hjl]
                  dsimp only [gnew]
                  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                  have hstep := hgadj ⟨j.val - 2, by omega⟩
                  have hidx : (⟨j.val - 2, by omega⟩ + 1 : Fin (2 * r)) = ⟨(j + 1).val - 2, by omega⟩ := by
                    ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * r), hjs]
                    rw [show j.val - 2 + 1 = j.val + 1 - 2 by omega, Nat.mod_eq_of_lt (by omega)]
                  rwa [hidx] at hstep
                · have hjs : (j + 1 : Fin (2 * (r + 1))).val = 0 := by rw [hmod, if_neg hjl]
                  dsimp only [gnew]
                  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hjs]
                  have hstep := hgadj ⟨2 * r - 1, by omega⟩
                  have h1 : (⟨j.val - 2, by omega⟩ : Fin (2 * r)) = ⟨2 * r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  have h2 : (⟨2 * r - 1, by omega⟩ + 1 : Fin (2 * r)) = ⟨0, by omega⟩ := by
                    ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * r), show 2 * r - 1 + 1 = 2 * r by omega]
                  rw [h1, ← h2]; exact hstep
      have hle := hr_max (r + 1) ⟨by omega, gnew, hgnew_inj, by dsimp [gnew]; exact hg0, hgnew_adj⟩
      omega
    -- Now the Woodall external-neighbour count: `(d - s) + s * (d - r) <= W.card - r`!
    have hdisj_sum : (∑ u ∈ insert z Yminus, (Wout.filter (F.Adj u)).card) ≤ Wout.card := by
      rw [← Finset.card_biUnion (fun u hu v hv huv => hdisj_ext u hu v hv huv)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
    rw [Finset.sum_insert hz_not_Yminus] at hdisj_sum
    have hz_Wout_ge : d - s ≤ (Wout.filter (F.Adj z)).card := by
      have hsub : W.filter (F.Adj z) ⊆ (Wout.filter (F.Adj z)) ∪ Y := by
        intro w hw
        have ⟨hwW, hzw⟩ := Finset.mem_filter.mp hw
        by_cases hwWin : w ∈ Win
        · exact Finset.mem_union_right _ (hYb_mono_le (by omega : 1 ≤ r) (by
            rw [(hXb_succ 0).1]; exact Finset.mem_filter.mpr ⟨hwWin, z, Finset.mem_singleton_self z, hzw⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwW, hwWin⟩, hzw⟩)
      have h1 := hdeg z hzX
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hY_Wout_ge : s * (d - r) ≤ ∑ u ∈ Yminus, (Wout.filter (F.Adj u)).card := by
      calc s * (d - r) = ∑ _u ∈ Yminus, (d - r) := by simp [hYminus_card, s]
        _ ≤ ∑ u ∈ Yminus, (Wout.filter (F.Adj u)).card := by
          apply Finset.sum_le_sum
          intro u hu
          have huX : u ∈ X := by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hxv_X i
          have hsub : W.filter (F.Adj u) ⊆ (Wout.filter (F.Adj u)) ∪ Win := by
            intro w hw
            have ⟨hwW, huw⟩ := Finset.mem_filter.mp hw
            by_cases hwWin : w ∈ Win
            · exact Finset.mem_union_right _ hwWin
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwW, hwWin⟩, huw⟩)
          have h1 := hdeg u huX
          have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          omega
    -- Pure integer arithmetic contradiction from `(d - s) + s * (d - r) <= W.card - r`!
    set w := X.card
    have hd_ge_w : w ≤ d := by omega
    have hr_le_d : r ≤ d := by omega
    have hs_le_d : s ≤ d := by omega
    have hr_le_W : r ≤ W.card := by omega
    have htotal : (d - s) + s * (d - r) ≤ W.card - r := by omega
    have hstep1 : (s + 1) * d + r ≤ s + s * r + W.card := by
      have hmul : s * (d - r) + s * r = s * d := by rw [← Nat.mul_add, Nat.sub_add_cancel hr_le_d]
      have hsd : (s + 1) * d = s * d + d := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hmono_r : (s - 1) * r ≤ (s - 1) * (w - 1) := Nat.mul_le_mul_left _ (by omega)
    have hlin : (s + 1) * d + (w - 1) ≤ s + s * (w - 1) + W.card := by
      have heq1 : (s - 1) * r + r = s * r := by
        have : s - 1 + 1 = s := by omega
        calc (s - 1) * r + r = (s - 1 + 1) * r := by rw [Nat.add_mul, Nat.one_mul]
          _ = s * r := by rw [this]
      have heq2 : (s - 1) * (w - 1) + (w - 1) = s * (w - 1) := by
        have : s - 1 + 1 = s := by omega
        calc (s - 1) * (w - 1) + (w - 1) = (s - 1 + 1) * (w - 1) := by rw [Nat.add_mul, Nat.one_mul]
          _ = s * (w - 1) := by rw [this]
      omega
    -- Cast to `ℤ` and close the affine combination of `s = 1` and `s = w - 1`!
    have hlinZ : ((s : ℤ) + 1) * (d : ℤ) + ((w : ℤ) - 1) ≤
        (s : ℤ) + (s : ℤ) * ((w : ℤ) - 1) + (W.card : ℤ) := by
      have := Int.ofNat_le.mpr hlin
      push_cast [Nat.cast_sub (by omega : 1 ≤ w)] at this
      linarith
    have h2dZ : (W.card : ℤ) + 2 ≤ 2 * (d : ℤ) := by exact_mod_cast h2d
    have hWLZ : 2 * (w : ℤ) - 2 ≤ (W.card : ℤ) := by
      have := Int.ofNat_le.mpr hWL
      push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * w)] at this
      linarith
    have hs1Z : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs1
    have hswZ : (s : ℤ) ≤ (w : ℤ) - 1 := by
      have : s ≤ w - 1 := by omega
      have := Int.ofNat_le.mpr this
      push_cast [Nat.cast_sub (by omega : 1 ≤ w)] at this
      linarith
    have hw3Z : (3 : ℤ) ≤ (w : ℤ) := by exact_mod_cast hX3
    nlinarith

end BipSpanningCycle

/- ### Part 3: Moon-Moser / Bipartite Ore Hamiltonian Cycle Theorem -/

section BipOre

/-- An alternating spanning cycle of disjoint `(A, B)` of equal size `m` in `F`. -/
private def HasBipHamCycle {V : Type*} (F : SimpleGraph V) (A B : Finset V) (m : ℕ) [NeZero m] : Prop :=
  ∃ (a : Fin m → V) (b : Fin m → V),
    Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧
    (∀ i, F.Adj (a i) (b i)) ∧ (∀ i, F.Adj (b i) (a (i + 1)))

/-- Adding a single undirected edge `{u, v}` to `F`. -/
private def addEdge {V : Type*} (F : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := F.Adj x y ∨ (x ≠ y ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))
  symm := ⟨by
    intro x y h
    rcases h with h1 | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h1.symm
    · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun x h => by rcases h with h1 | ⟨hne, _⟩; exact F.ne_of_adj h1 rfl; exact hne rfl⟩

/-- Moon-Moser / Bipartite Ore Theorem: if `A, B` are disjoint finsets of equal size `m >= 2`
and every non-adjacent `(u, v) ∈ A × B` satisfies `d_F(u, B) + d_F(v, A) >= m + 1`, then
`F` contains an alternating spanning cycle of `(A, B)`. -/
private theorem bipartite_ore_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (A B : Finset V) (hdisj : Disjoint A B) {m : ℕ} (hm2 : 2 ≤ m) [NeZero m]
    (hA : A.card = m) (hB : B.card = m)
    (hore : ∀ u ∈ A, ∀ v ∈ B, ¬ F.Adj u v →
      m + 1 ≤ (B.filter (F.Adj u)).card + (A.filter (F.Adj v)).card) :
    HasBipHamCycle F A B m := by
  classical
  -- Strong induction on the number of missing bipartite edges in `A ×ˢ B`
  suffices h : ∀ miss : ℕ, ∀ (F : SimpleGraph V) [DecidableRel F.Adj],
      ((A ×ˢ B).filter (fun p => ¬ F.Adj p.1 p.2)).card ≤ miss →
      (∀ u ∈ A, ∀ v ∈ B, ¬ F.Adj u v →
        m + 1 ≤ (B.filter (F.Adj u)).card + (A.filter (F.Adj v)).card) →
      HasBipHamCycle F A B m by
    exact h ((A ×ˢ B).filter (fun p => ¬ F.Adj p.1 p.2)).card F le_rfl hore
  intro miss
  induction miss with
  | zero =>
    intro F _ hmiss _
    have hall : ∀ u ∈ A, ∀ v ∈ B, F.Adj u v := by
      intro u hu v hv
      by_contra hno
      have hmem : (u, v) ∈ (A ×ˢ B).filter (fun p => ¬ F.Adj p.1 p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hno⟩
      have hpos := Finset.card_pos.mpr ⟨(u, v), hmem⟩
      omega
    have eA := A.equivFinOfCardEq hA
    have eB := B.equivFinOfCardEq hB
    refine ⟨fun i => (eA.symm i).1, fun i => (eB.symm i).1,
      Subtype.val_injective.comp eA.symm.injective,
      Subtype.val_injective.comp eB.symm.injective,
      fun i => (eA.symm i).2, fun i => (eB.symm i).2,
      fun i => hall _ (eA.symm i).2 _ (eB.symm i).2,
      fun i => (hall _ (eA.symm (i + 1)).2 _ (eB.symm i).2).symm⟩
  | succ miss ih =>
    intro F _ hmiss hore
    by_cases hcomplete : ((A ×ˢ B).filter (fun p => ¬ F.Adj p.1 p.2)).card = 0
    · exact ih F (by omega) hore
    · by_contra hnoham
      -- Pick any missing edge `(u0, v0) ∈ A × B`
      obtain ⟨⟨u0, v0⟩, huv0⟩ := Finset.card_pos.mp (by omega : 0 < ((A ×ˢ B).filter (fun p => ¬ F.Adj p.1 p.2)).card)
      have ⟨hmem0, hnadj0⟩ := Finset.mem_filter.mp huv0
      have ⟨hu0, hv0⟩ := Finset.mem_product.mp hmem0
      have huv0_ne : u0 ≠ v0 := fun h => Finset.disjoint_left.mp hdisj hu0 (h ▸ hv0)
      let F' := addEdge F u0 v0
      have hmiss' : ((A ×ˢ B).filter (fun p => ¬ F'.Adj p.1 p.2)).card ≤ miss := by
        have hss : (A ×ˢ B).filter (fun p => ¬ F'.Adj p.1 p.2) ⊂
            (A ×ˢ B).filter (fun p => ¬ F.Adj p.1 p.2) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨(u0, v0), huv0, ?_⟩
            simp only [Finset.mem_filter, not_and, not_not]
            intro _; exact Or.inr ⟨huv0_ne, Or.inl ⟨rfl, rfl⟩⟩
          · intro p hp
            have ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨hp1, fun hadj => hp2 (Or.inl hadj)⟩
        have := Finset.card_lt_card hss
        omega
      have hore' : ∀ u ∈ A, ∀ v ∈ B, ¬ F'.Adj u v →
          m + 1 ≤ (B.filter (F'.Adj u)).card + (A.filter (F'.Adj v)).card := by
        intro u hu v hv hno'
        have hno : ¬ F.Adj u v := fun h => hno' (Or.inl h)
        have h1 : (B.filter (F.Adj u)).card ≤ (B.filter (F'.Adj u)).card :=
          Finset.card_le_card (fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, Or.inl (Finset.mem_filter.mp hw).2⟩)
        have h2 : (A.filter (F.Adj v)).card ≤ (A.filter (F'.Adj v)).card :=
          Finset.card_le_card (fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, Or.inl (Finset.mem_filter.mp hw).2⟩)
        have := hore u hu v hv hno
        omega
      -- By IH, `F'` has a spanning alternating cycle `(a, b)`!
      obtain ⟨a, b, hainj, hbinj, haA, hbB, hab1, hab2⟩ := ih F' hmiss' hore'
      -- Since `F` has no spanning alternating cycle, `(a, b)` MUST use the edge `{u0, v0}`!
      have hex_use : (∃ i : Fin m, a i = u0 ∧ b i = v0) ∨ (∃ i : Fin m, b i = v0 ∧ a (i + 1) = u0) := by
        by_contra hnone; push Not at hnone
        apply hnoham
        refine ⟨a, b, hainj, hbinj, haA, hbB, ?_, ?_⟩
        · intro i
          rcases hab1 i with hF | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact hF
          · exact False.elim (hnone.1 i h1 h2)
          · exact False.elim (Finset.disjoint_left.mp hdisj (haA i) (h1 ▸ hv0))
        · intro i
          rcases hab2 i with hF | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact hF
          · exact False.elim (Finset.disjoint_left.mp hdisj hu0 (h1 ▸ hbB i))
          · exact False.elim (hnone.2 i h1 h2)
      -- Extract an alternating spanning path `(u, v)` in `F` with `u 0 = u0`, `v (m - 1) = v0`!
      have hex_path : ∃ (u v : Fin m → V),
          Function.Injective u ∧ Function.Injective v ∧
          (∀ i, u i ∈ A) ∧ (∀ i, v i ∈ B) ∧
          u ⟨0, by omega⟩ = u0 ∧ v ⟨m - 1, by omega⟩ = v0 ∧
          (∀ i : Fin m, F.Adj (u i) (v i)) ∧
          (∀ (i : ℕ) (hi : i + 1 < m), F.Adj (v ⟨i, by omega⟩) (u ⟨i + 1, hi⟩)) := by
        rcases hex_use with ⟨i0, hi0a, hi0b⟩ | ⟨i0, hi0b, hi0a⟩
        · -- Edge `a i0 - b i0` is `{u0, v0}`: reverse orientation starting at `a i0 = u0`, ending at `b i0 = v0`!
          -- Sequence: `a i0, b (i0 - 1), a (i0 - 1), ..., a (i0 + 1), b i0`
          let u : Fin m → V := fun k => a (i0 - k)
          let v : Fin m → V := fun k => b (i0 - 1 - k)
          refine ⟨u, v,
            fun x y hxy => by have := hainj hxy; exact sub_right_injective this,
            fun x y hxy => by have := hbinj hxy; exact sub_right_injective this,
            fun k => haA _, fun k => hbB _,
            by simp [u, hi0a],
            by
              dsimp only [v]
              have heq : i0 - 1 - (⟨m - 1, by omega⟩ : Fin m) = i0 := by
                have h1 : (1 : Fin m) + ⟨m - 1, by omega⟩ = 0 := by
                  ext; simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < m)]
                  rw [show 1 + (m - 1) = m by omega, Nat.mod_self]
                calc i0 - 1 - ⟨m - 1, by omega⟩ = i0 - (1 + ⟨m - 1, by omega⟩) := by abel
                  _ = i0 - 0 := by rw [h1]
                  _ = i0 := sub_zero i0
              rw [heq, hi0b],
            ?_, ?_⟩
          · intro k
            have h := (hab2 (i0 - 1 - k)).symm
            have hidx : (i0 - 1 - k) + 1 = i0 - k := by abel
            rw [hidx] at h
            rcases h with hF | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact hF
            · exfalso
              have hne : i0 - 1 - k ≠ i0 := by
                intro heq
                have hk0 : (1 : Fin m) + k = 0 := by
                  have := congrArg (fun x => i0 - x) heq
                  simpa [sub_sub] using this
                have h1' : a (i0 - k) = u0 := h1
                have hk_zero : i0 - k = i0 := hainj (h1'.trans hi0a.symm)
                have hk0' : k = 0 := by
                  have := congrArg (fun x => i0 - x) hk_zero; simpa using this
                rw [hk0'] at hk0
                have hv := congrArg Fin.val hk0
                simp [Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
              exact hne (hbinj (h2.trans hi0b.symm))
            · exact False.elim (Finset.disjoint_left.mp hdisj (haA _) (h1 ▸ hv0))
          · intro i hi
            have h := hab1 (i0 - 1 - ⟨i, by omega⟩)
            have hidx : i0 - 1 - (⟨i, by omega⟩ : Fin m) = i0 - ⟨i + 1, hi⟩ := by
              have h1 : (1 : Fin m) + ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by
                ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]
                rw [show 1 + i = i + 1 by omega, Nat.mod_eq_of_lt hi]
              calc i0 - 1 - ⟨i, by omega⟩ = i0 - (1 + ⟨i, by omega⟩) := by abel
                _ = i0 - ⟨i + 1, hi⟩ := by rw [h1]
            change F.Adj (b (i0 - 1 - ⟨i, by omega⟩)) (a (i0 - ⟨i + 1, hi⟩))
            rw [← hidx]
            rcases h.symm with hF | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact hF
            · exact False.elim (Finset.disjoint_left.mp hdisj hu0 (h1 ▸ hbB _))
            · exfalso
              have heq := hbinj (h1.trans hi0b.symm)
              have hzero : (⟨i + 1, hi⟩ : Fin m) = 0 := by
                rw [hidx] at heq
                simpa using congrArg (fun x => i0 - x) heq
              have hv := congrArg Fin.val hzero
              dsimp at hv; omega
        · -- Edge `b i0 - a (i0 + 1)` is `{u0, v0}`: forward starting at `a (i0 + 1) = u0`, ending at `b i0 = v0`!
          let u : Fin m → V := fun k => a (i0 + 1 + k)
          let v : Fin m → V := fun k => b (i0 + 1 + k)
          refine ⟨u, v,
            fun x y hxy => add_left_cancel (hainj hxy),
            fun x y hxy => add_left_cancel (hbinj hxy),
            fun k => haA _, fun k => hbB _,
            by simp [u, hi0a],
            by
              dsimp only [v]
              have heq : i0 + 1 + (⟨m - 1, by omega⟩ : Fin m) = i0 := by
                have h1 : (1 : Fin m) + ⟨m - 1, by omega⟩ = 0 := by
                  ext; simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < m)]
                  rw [show 1 + (m - 1) = m by omega, Nat.mod_self]
                rw [add_assoc, h1, add_zero]
              rw [heq, hi0b],
            ?_, ?_⟩
          · intro k
            rcases hab1 (i0 + 1 + k) with hF | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact hF
            · exfalso
              have hk0 : i0 + 1 + k = i0 + 1 := hainj (h1.trans hi0a.symm)
              have hk1 : i0 + 1 + k = i0 := hbinj (h2.trans hi0b.symm)
              have h10 : (1 : Fin m) = 0 := by
                have := congrArg (fun x => x - i0) (hk0.symm.trans hk1); simpa using this
              have hv := congrArg Fin.val h10
              simp [Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
            · exact False.elim (Finset.disjoint_left.mp hdisj (haA _) (h1 ▸ hv0))
          · intro i hi
            have h := hab2 (i0 + 1 + ⟨i, by omega⟩)
            have hidx : (i0 + 1 + ⟨i, by omega⟩ : Fin m) + 1 = i0 + 1 + ⟨i + 1, hi⟩ := by
              rw [add_assoc]; congr 1; ext
              simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hi]
            change F.Adj (b (i0 + 1 + ⟨i, by omega⟩)) (a (i0 + 1 + ⟨i + 1, hi⟩))
            rw [← hidx]
            rcases h with hF | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact hF
            · exact False.elim (Finset.disjoint_left.mp hdisj hu0 (h1 ▸ hbB _))
            · exfalso
              have heq := hbinj (h1.trans hi0b.symm)
              have h1eq : (1 : Fin m) + ⟨i, by omega⟩ = 0 := by
                have := congrArg (fun x => x - i0) heq; simpa [add_assoc] using this
              have hv := congrArg Fin.val h1eq
              simp only [Fin.val_add, Fin.val_one', Fin.val_zero,
                Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
              rw [show 1 + i = i + 1 by omega, Nat.mod_eq_of_lt hi] at hv; omega
      obtain ⟨u, v, huinj, hvinj, huA, hvB, hu0eq, hv0eq, huv_adj, hvu_adj⟩ := hex_path
      -- Pigeonhole on `S_A = {i | F.Adj (u 0) (v i)}` and `S_B = {i | F.Adj (v (m-1)) (u i)}`
      let SA : Finset (Fin m) := Finset.univ.filter (fun i => F.Adj (u ⟨0, by omega⟩) (v i))
      let SB : Finset (Fin m) := Finset.univ.filter (fun i => F.Adj (v ⟨m - 1, by omega⟩) (u i))
      have hSA_card : (B.filter (F.Adj u0)).card ≤ SA.card := by
        have hBimg : Finset.univ.image v = B :=
          Finset.eq_of_subset_of_card_le (fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hvB i)
            (by rw [Finset.card_image_of_injective _ hvinj, Finset.card_univ, Fintype.card_fin, hB])
        have himg : SA.image v = B.filter (F.Adj u0) := by
          ext x; simp only [Finset.mem_image, SA, Finset.mem_filter, Finset.mem_univ, true_and, hu0eq]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨hvB i, hi⟩
          · rintro ⟨hxB, hxadj⟩
            rw [← hBimg] at hxB
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxB
            exact ⟨i, hxadj, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ hvinj]
      have hSB_card : (A.filter (F.Adj v0)).card ≤ SB.card := by
        have hAimg : Finset.univ.image u = A :=
          Finset.eq_of_subset_of_card_le (fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact huA i)
            (by rw [Finset.card_image_of_injective _ huinj, Finset.card_univ, Fintype.card_fin, hA])
        have himg : SB.image u = A.filter (F.Adj v0) := by
          ext x; simp only [Finset.mem_image, SB, Finset.mem_filter, Finset.mem_univ, true_and, hv0eq]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨huA i, hi⟩
          · rintro ⟨hxA, hxadj⟩
            rw [← hAimg] at hxA
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
            exact ⟨i, hxadj, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ huinj]
      have hinter_ne : (SA ∩ SB).Nonempty := by
        apply Finset.card_pos.mp
        have hunion : (SA ∪ SB).card ≤ m := by
          calc (SA ∪ SB).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = m := by rw [Finset.card_univ, Fintype.card_fin]
        have hinc := Finset.card_union_add_card_inter SA SB
        have := hore u0 hu0 v0 hv0 hnadj0
        omega
      obtain ⟨i, hi⟩ := hinter_ne
      have hiA : F.Adj (u ⟨0, by omega⟩) (v i) := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
      have hiB : F.Adj (v ⟨m - 1, by omega⟩) (u i) := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      have hi0 : 0 < i.val := by
        by_contra h0
        have : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this, hu0eq, hv0eq] at hiB
        exact hnadj0 hiB.symm
      have him : i.val < m - 1 := by
        have := i.isLt
        by_contra hm1
        have : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this, hu0eq, hv0eq] at hiA
        exact hnadj0 hiA
      -- Reverse suffix `[i+1..m-1]` of `u` and `[i..m-1]` of `v` to close the alternating cycle in `F`!
      let a' : Fin m → V := fun j =>
        if hj : j.val ≤ i.val then u j else u ⟨m + i.val - j.val, by have := j.isLt; omega⟩
      let b' : Fin m → V := fun j =>
        if hj : j.val < i.val then v j else v ⟨m - 1 + i.val - j.val, by have := j.isLt; omega⟩
      apply hnoham
      refine ⟨a', b', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x y hxy
        have hx := x.isLt; have hy := y.isLt
        dsimp only [a'] at hxy
        split_ifs at hxy with hx1 hy1 hy1'
        · exact huinj hxy
        · have := congrArg Fin.val (huinj hxy); dsimp at this; omega
        · have := congrArg Fin.val (huinj hxy); dsimp at this; omega
        · have := congrArg Fin.val (huinj hxy); dsimp at this; exact Fin.ext (by omega)
      · intro x y hxy
        have hx := x.isLt; have hy := y.isLt
        dsimp only [b'] at hxy
        split_ifs at hxy with hx1 hy1 hy1'
        · exact hvinj hxy
        · have := congrArg Fin.val (hvinj hxy); dsimp at this; omega
        · have := congrArg Fin.val (hvinj hxy); dsimp at this; omega
        · have := congrArg Fin.val (hvinj hxy); dsimp at this; exact Fin.ext (by omega)
      · intro j; dsimp only [a']; split_ifs <;> exact huA _
      · intro j; dsimp only [b']; split_ifs <;> exact hvB _
      · intro j
        have hj := j.isLt
        dsimp only [a', b']
        by_cases hj1 : j.val < i.val
        · rw [dif_pos (by omega), dif_pos hj1]; exact huv_adj j
        · by_cases hj2 : j.val = i.val
          · rw [dif_pos (by omega), dif_neg (by omega)]
            have h1 : j = i := Fin.ext hj2
            have h2 : (⟨m - 1 + i.val - j.val, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h2, h1]; exact hiB.symm
          · rw [dif_neg (by omega), dif_neg (by omega)]
            have h := (hvu_adj (m - 1 + i.val - j.val) (by omega)).symm
            have h1 : (⟨m - 1 + i.val - j.val + 1, by omega⟩ : Fin m) = ⟨m + i.val - j.val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rwa [h1] at h
      · intro j
        have hj := j.isLt
        have hmod : (j + 1 : Fin m).val = if j.val + 1 < m then j.val + 1 else 0 := by
          simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · have : j.val + 1 = m := by omega
            rw [this, Nat.mod_self]
        dsimp only [a', b']
        by_cases hj1 : j.val < i.val
        · have hjs : (j + 1 : Fin m).val = j.val + 1 := by rw [hmod, if_pos (by omega)]
          rw [dif_pos hj1, dif_pos (by omega)]
          have h := hvu_adj j.val (by omega)
          have h1 : (⟨j.val + 1, by omega⟩ : Fin m) = j + 1 := Fin.ext hjs.symm
          rwa [h1] at h
        · by_cases hjl : j.val + 1 < m
          · have hjs : (j + 1 : Fin m).val = j.val + 1 := by rw [hmod, if_pos hjl]
            rw [dif_neg hj1, dif_neg (by omega)]
            have h1 : (⟨m + i.val - (j + 1).val, by omega⟩ : Fin m) = ⟨m - 1 + i.val - j.val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [h1]; exact (huv_adj ⟨m - 1 + i.val - j.val, by omega⟩).symm
          · have hjs : (j + 1 : Fin m).val = 0 := by rw [hmod, if_neg hjl]
            rw [dif_neg hj1, dif_pos (by omega)]
            have h1 : (⟨m - 1 + i.val - j.val, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            have h2 : j + 1 = ⟨0, by omega⟩ := Fin.ext hjs
            rw [h1, h2]; exact hiA.symm

end BipOre

/- ### Part 4: Longest-Cycle Obstruction Lemmas and Core Extension -/

section LongestCycleObs

/-- If a subset `S ⊆ Fin L` contains no consecutive pair `(i, i + 1)`, then `2 * S.card <= L`. -/
private lemma no_consec_card_le {L : ℕ} (_hL2 : 2 ≤ L) [NeZero L]
    (S : Finset (Fin L)) (hno : ∀ i ∈ S, i + 1 ∉ S) : 2 * S.card ≤ L := by
  let S1 := S.image (fun i : Fin L => i + 1)
  have hS1_card : S1.card = S.card :=
    Finset.card_image_of_injective S (fun a b h => add_right_cancel h)
  have hdisj : Disjoint S S1 := by
    refine Finset.disjoint_left.mpr (fun x hx hx1 => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx1
    exact hno i hi hx
  have hunion : (S ∪ S1).card ≤ L := by
    calc (S ∪ S1).card ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = L := by rw [Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisj, hS1_card] at hunion
  omega

/-- On an even cycle `Fin (2 * m)` (`m >= 2`), a non-consecutive subset `S` of size `m` is either
all even indices or all odd indices. -/
private lemma even_max_indep {m : ℕ} (hm2 : 2 ≤ m) [NeZero (2 * m)]
    (S : Finset (Fin (2 * m))) (hno : ∀ i ∈ S, i + 1 ∉ S) (hcard : S.card = m) :
    (∀ i : Fin (2 * m), i ∈ S ↔ i.val % 2 = 0) ∨
    (∀ i : Fin (2 * m), i ∈ S ↔ i.val % 2 = 1) := by
  -- Every pair `{2*t, 2*t + 1}` contains at most 1 element of `S`; since `S.card = m`, it has exact size 1!
  have hpair_ge : ∀ t : Fin m, (⟨2 * t.val, by omega⟩ : Fin (2 * m)) ∈ S ∨
      (⟨2 * t.val + 1, by omega⟩ : Fin (2 * m)) ∈ S := by
    by_contra hnot; push Not at hnot
    obtain ⟨t0, ht0e, ht0o⟩ := hnot
    -- Map every `i ∈ S` to `⟨i.val / 2, _⟩ ∈ Fin m \ {t0}` -> `S.card <= m - 1`!
    have hle : S.card ≤ ((Finset.univ : Finset (Fin m)).erase t0).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin (2 * m) => (⟨i.val / 2, by have := i.isLt; omega⟩ : Fin m)) ?_ ?_
      · intro i hi
        rw [Finset.mem_coe] at hi
        refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩)
        intro heq
        have hval := congrArg Fin.val heq
        dsimp at hval
        by_cases hp : i.val % 2 = 0
        · exact ht0e ((show (⟨2 * t0.val, by omega⟩ : Fin (2 * m)) = i from Fin.ext (by dsimp; omega)) ▸ hi)
        · exact ht0o ((show (⟨2 * t0.val + 1, by omega⟩ : Fin (2 * m)) = i from Fin.ext (by dsimp; omega)) ▸ hi)
      · intro a ha b hb hab
        rw [Finset.mem_coe] at ha hb
        have hval := congrArg Fin.val hab; dsimp at hval
        by_contra hne
        have ha_lt := a.isLt; have hb_lt := b.isLt
        have hne_val : a.val ≠ b.val := fun h => hne (Fin.ext h)
        by_cases hlt : a.val < b.val
        · have hb1 : a + 1 = b := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), Nat.mod_eq_of_lt (by omega : a.val + 1 < 2 * m)]; omega
          exact hno a ha (hb1 ▸ hb)
        · have ha1 : b + 1 = a := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), Nat.mod_eq_of_lt (by omega : b.val + 1 < 2 * m)]; omega
          exact hno b hb (ha1 ▸ ha)
    rw [Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hsucc : ∀ (k : ℕ) (hk : k + 1 < 2 * m),
      (⟨k, by omega⟩ : Fin (2 * m)) + 1 = ⟨k + 1, hk⟩ := fun k hk => by
    ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), Nat.mod_eq_of_lt hk]
  by_cases h0 : (⟨0, by omega⟩ : Fin (2 * m)) ∈ S
  · left
    -- Backward induction from `2*m - 1 ∉ S` (since `(2*m - 1) + 1 = 0 ∈ S`)!
    have hback : ∀ d : ℕ, (hd : d < m) →
        (⟨2 * (m - 1 - d) + 1, by omega⟩ : Fin (2 * m)) ∉ S ∧
        (⟨2 * (m - 1 - d), by omega⟩ : Fin (2 * m)) ∈ S := by
      intro d
      induction d with
      | zero =>
        intro _
        have hlast_not : (⟨2 * (m - 1 - 0) + 1, by omega⟩ : Fin (2 * m)) ∉ S := by
          intro hmem
          have h1 : (⟨2 * (m - 1 - 0) + 1, by omega⟩ : Fin (2 * m)) + 1 = ⟨0, by omega⟩ := by
            ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
            rw [show 2 * (m - 1 - 0) + 1 + 1 = 2 * m by omega, Nat.mod_self]
          exact hno _ hmem (h1.symm ▸ h0)
        exact ⟨hlast_not, (hpair_ge ⟨m - 1, by omega⟩).resolve_right (by simpa using hlast_not)⟩
      | succ d ih =>
        intro hd
        have ⟨_, hprev_even⟩ := ih (by omega)
        have hodd_not : (⟨2 * (m - 1 - (d + 1)) + 1, by omega⟩ : Fin (2 * m)) ∉ S := by
          intro hmem
          have h1 : (⟨2 * (m - 1 - (d + 1)) + 1, by omega⟩ : Fin (2 * m)) + 1 =
              ⟨2 * (m - 1 - d), by omega⟩ := by
            rw [hsucc _ (by omega)]; ext; dsimp; omega
          exact hno _ hmem (h1.symm ▸ hprev_even)
        exact ⟨hodd_not, (hpair_ge ⟨m - 1 - (d + 1), by omega⟩).resolve_right (by simpa using hodd_not)⟩
    intro i
    have hi := i.isLt
    have hd : m - 1 - i.val / 2 < m := by omega
    have ⟨hodd, heven⟩ := hback (m - 1 - i.val / 2) hd
    have hsub_eq : m - 1 - (m - 1 - i.val / 2) = i.val / 2 := by omega
    constructor
    · intro hiS
      by_contra hne
      have hi_eq : i = ⟨2 * (m - 1 - (m - 1 - i.val / 2)) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hodd (hi_eq ▸ hiS)
    · intro hp
      have hi_eq : i = ⟨2 * (m - 1 - (m - 1 - i.val / 2)), by omega⟩ := Fin.ext (by dsimp; omega)
      exact hi_eq ▸ heven
  · right
    -- Forward induction from `0 ∉ S -> 1 ∈ S -> 2 ∉ S -> ...`!
    have hfwd : ∀ t : ℕ, (ht : t < m) →
        (⟨2 * t, by omega⟩ : Fin (2 * m)) ∉ S ∧
        (⟨2 * t + 1, by omega⟩ : Fin (2 * m)) ∈ S := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨h0, (hpair_ge ⟨0, by omega⟩).resolve_left (by simpa using h0)⟩
      | succ t ih =>
        intro ht
        have ⟨_, hprev_odd⟩ := ih (by omega)
        have heven_not : (⟨2 * (t + 1), by omega⟩ : Fin (2 * m)) ∉ S := by
          have h1 : (⟨2 * t + 1, by omega⟩ : Fin (2 * m)) + 1 = ⟨2 * (t + 1), by omega⟩ := by
            rw [hsucc _ (by omega)]; ext; dsimp; omega
          rw [← h1]; exact hno _ hprev_odd
        exact ⟨heven_not, (hpair_ge ⟨t + 1, ht⟩).resolve_left (by simpa using heven_not)⟩
    intro i
    have hi := i.isLt
    have ⟨heven, hodd⟩ := hfwd (i.val / 2) (by omega)
    constructor
    · intro hiS
      by_contra hne
      have hi_eq : i = ⟨2 * (i.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      exact heven (hi_eq ▸ hiS)
    · intro hp
      have hi_eq : i = ⟨2 * (i.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hi_eq ▸ hodd

/-- On an odd cycle `Fin (2 * m + 1)` (`m >= 2`), a non-consecutive subset `S` of size `m`
has a cyclic shift `s` such that `s + i ∈ S ↔ i.val % 2 = 1`. -/
private lemma odd_max_indep {m : ℕ} (hm2 : 2 ≤ m)
    (S : Finset (Fin (2 * m + 1))) (hno : ∀ i ∈ S, i + 1 ∉ S) (hcard : S.card = m) :
    ∃ s : Fin (2 * m + 1), ∀ i : Fin (2 * m + 1), (s + i) ∈ S ↔ i.val % 2 = 1 := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  -- Complement `T = univ \ S` has size `m + 1`, so by `no_consec_card_le`, `T` contains two consecutive elements!
  let T := (Finset.univ : Finset (Fin (2 * m + 1))) \ S
  have hTcard : T.card = m + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard]; omega
  have hex_consec : ∃ a : Fin (2 * m + 1), a ∈ T ∧ a + 1 ∈ T := by
    by_contra hnone; push Not at hnone
    have hle := no_consec_card_le (by omega) T hnone
    omega
  obtain ⟨a, haT, ha1T⟩ := hex_consec
  set s := a + 1
  have hs0 : s + 0 ∉ S := by rw [add_zero]; exact (Finset.mem_sdiff.mp ha1T).2
  have hs_last : s + ⟨2 * m, by omega⟩ ∉ S := by
    have heq : s + (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) = a := by
      have h1 : (1 : Fin (2 * m + 1)) + ⟨2 * m, by omega⟩ = 0 := by
        ext; simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]
        rw [show 1 + 2 * m = 2 * m + 1 by omega, Nat.mod_self]
      dsimp only [s]; rw [add_assoc, h1, add_zero]
    rw [heq]; exact (Finset.mem_sdiff.mp haT).2
  let S' : Finset (Fin (2 * m + 1)) := Finset.univ.filter (fun i => s + i ∈ S)
  have hS'_card : S'.card = m := by
    have himg : S'.image (fun i => s + i) = S := by
      ext x; simp only [Finset.mem_image, S', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx; exact ⟨x - s, by simpa using hx, by abel⟩
    calc S'.card = (S'.image (fun i => s + i)).card :=
          (Finset.card_image_of_injective _ (fun x y h => add_left_cancel h)).symm
      _ = S.card := congrArg Finset.card himg
      _ = m := hcard
  have hS'_no : ∀ i ∈ S', i + 1 ∉ S' := by
    intro i hi hi1
    have h1 : s + i ∈ S := (Finset.mem_filter.mp hi).2
    have h2 : s + (i + 1) ∈ S := (Finset.mem_filter.mp hi1).2
    rw [← add_assoc] at h2
    exact hno (s + i) h1 h2
  have hS'_0 : (⟨0, by omega⟩ : Fin (2 * m + 1)) ∉ S' := fun h => hs0 (Finset.mem_filter.mp h).2
  have hS'_last : (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) ∉ S' := fun h => hs_last (Finset.mem_filter.mp h).2
  -- Every `i ∈ S'` has `1 <= i.val <= 2*m - 1`, so `i.val / 2`? Map `i ↦ (i.val - 1) / 2 ∈ Fin m`!
  -- Wait: pairs `{1, 2}, {3, 4}, ..., {2*m-3, 2*m-2}` plus singleton `{2*m-1}`:
  -- Each of the `m` buckets `t ∈ Fin m` (bucket `t` = `{2*t + 1, 2*t + 2}` for `t < m - 1`, and `{2*m - 1}` for `t = m - 1`)
  -- contains AT MOST 1 element of `S'`; since `S'.card = m`, each bucket contains EXACTLY 1 element of `S'`!
  have hsucc : ∀ (k : ℕ) (hk : k + 1 < 2 * m + 1),
      (⟨k, by omega⟩ : Fin (2 * m + 1)) + 1 = ⟨k + 1, hk⟩ := fun k hk => by
    ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1), Nat.mod_eq_of_lt hk]
  have hbucket : ∀ t : Fin m,
      (⟨2 * t.val + 1, by omega⟩ : Fin (2 * m + 1)) ∈ S' ∨
      (t.val + 1 < m ∧ (⟨2 * t.val + 2, by omega⟩ : Fin (2 * m + 1)) ∈ S') := by
    by_contra hnot; push Not at hnot
    obtain ⟨t0, ht0_1, ht0_2⟩ := hnot
    have hle : S'.card ≤ ((Finset.univ : Finset (Fin m)).erase t0).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin (2 * m + 1) =>
        (⟨(i.val - 1) / 2, by have := i.isLt; omega⟩ : Fin m)) ?_ ?_
      · intro i hi
        rw [Finset.mem_coe] at hi
        have hi0 : 0 < i.val := by
          by_contra h0; exact hS'_0 ((show (⟨0, by omega⟩ : Fin (2 * m + 1)) = i from Fin.ext (by dsimp; omega)) ▸ hi)
        have hi_lt : i.val < 2 * m := by
          have := i.isLt
          by_contra hge; exact hS'_last ((show (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) = i from Fin.ext (by dsimp; omega)) ▸ hi)
        refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩)
        intro heq
        have hval := congrArg Fin.val heq; dsimp at hval
        by_cases hp : (i.val - 1) % 2 = 0
        · exact ht0_1 ((show (⟨2 * t0.val + 1, by omega⟩ : Fin (2 * m + 1)) = i from Fin.ext (by dsimp; omega)) ▸ hi)
        · exact ht0_2 (by omega) ((show (⟨2 * t0.val + 2, by omega⟩ : Fin (2 * m + 1)) = i from Fin.ext (by dsimp; omega)) ▸ hi)
      · intro x hx y hy hxy
        rw [Finset.mem_coe] at hx hy
        have hx0 : 0 < x.val := by by_contra h0; exact hS'_0 ((show (⟨0, by omega⟩ : Fin (2 * m + 1)) = x from Fin.ext (by dsimp; omega)) ▸ hx)
        have hy0 : 0 < y.val := by by_contra h0; exact hS'_0 ((show (⟨0, by omega⟩ : Fin (2 * m + 1)) = y from Fin.ext (by dsimp; omega)) ▸ hy)
        have hx_lt : x.val < 2 * m := by have := x.isLt; by_contra h; exact hS'_last ((show (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) = x from Fin.ext (by dsimp; omega)) ▸ hx)
        have hy_lt : y.val < 2 * m := by have := y.isLt; by_contra h; exact hS'_last ((show (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) = y from Fin.ext (by dsimp; omega)) ▸ hy)
        have hval := congrArg Fin.val hxy; dsimp at hval
        by_contra hne
        have hne_val : x.val ≠ y.val := fun h => hne (Fin.ext h)
        by_cases hlt : x.val < y.val
        · have hy1 : x + 1 = y := by
            rw [show x = ⟨x.val, x.isLt⟩ from rfl, hsucc x.val (by omega)]; ext; dsimp; omega
          exact hS'_no x hx (hy1 ▸ hy)
        · have hx1 : y + 1 = x := by
            rw [show y = ⟨y.val, y.isLt⟩ from rfl, hsucc y.val (by omega)]; ext; dsimp; omega
          exact hS'_no y hy (hx1 ▸ hx)
    rw [Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ, Fintype.card_fin] at hle
    omega
  -- Backward induction from `t = m - 1` (`2*m - 1 ∈ S'`)!
  have hback : ∀ d : ℕ, (hd : d < m) →
      (⟨2 * (m - 1 - d) + 1, by omega⟩ : Fin (2 * m + 1)) ∈ S' ∧
      (⟨2 * (m - 1 - d), by omega⟩ : Fin (2 * m + 1)) ∉ S' := by
    intro d
    induction d with
    | zero =>
      intro _
      have hodd : (⟨2 * (m - 1 - 0) + 1, by omega⟩ : Fin (2 * m + 1)) ∈ S' := by
        rcases hbucket ⟨m - 1, by omega⟩ with h1 | ⟨h2, _⟩
        · simpa using h1
        · dsimp at h2; omega
      have heven : (⟨2 * (m - 1 - 0), by omega⟩ : Fin (2 * m + 1)) ∉ S' := by
        intro hmem
        have h1 : (⟨2 * (m - 1 - 0), by omega⟩ : Fin (2 * m + 1)) + 1 = ⟨2 * (m - 1 - 0) + 1, by omega⟩ :=
          hsucc _ (by omega)
        exact hS'_no _ hmem (h1.symm ▸ hodd)
      exact ⟨hodd, heven⟩
    | succ d ih =>
      intro hd
      have ⟨_, hprev_even_not⟩ := ih (by omega)
      have hodd : (⟨2 * (m - 1 - (d + 1)) + 1, by omega⟩ : Fin (2 * m + 1)) ∈ S' := by
        rcases hbucket ⟨m - 1 - (d + 1), by omega⟩ with h1 | ⟨_, h2⟩
        · exact h1
        · exfalso; apply hprev_even_not; convert h2 using 1; ext; dsimp; omega
      have heven : (⟨2 * (m - 1 - (d + 1)), by omega⟩ : Fin (2 * m + 1)) ∉ S' := by
        intro hmem
        have h1 : (⟨2 * (m - 1 - (d + 1)), by omega⟩ : Fin (2 * m + 1)) + 1 =
            ⟨2 * (m - 1 - (d + 1)) + 1, by omega⟩ := hsucc _ (by omega)
        exact hS'_no _ hmem (h1.symm ▸ hodd)
      exact ⟨hodd, heven⟩
  refine ⟨s, fun i => ?_⟩
  have hi := i.isLt
  by_cases hlast : i.val = 2 * m
  · have hi_eq : i = ⟨2 * m, by omega⟩ := Fin.ext hlast
    rw [hi_eq]
    exact ⟨fun h => False.elim (hs_last h), fun h => by dsimp at h; omega⟩
  · have ⟨hodd, heven⟩ := hback (m - 1 - i.val / 2) (by omega)
    have hsub_eq : m - 1 - (m - 1 - i.val / 2) = i.val / 2 := by omega
    constructor
    · intro hiS
      have hiS' : i ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiS⟩
      by_contra hne
      have hi_eq : i = ⟨2 * (m - 1 - (m - 1 - i.val / 2)), by omega⟩ := Fin.ext (by dsimp; omega)
      exact heven (hi_eq ▸ hiS')
    · intro hp
      have hi_eq : i = ⟨2 * (m - 1 - (m - 1 - i.val / 2)) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hiS' : i ∈ S' := hi_eq.symm ▸ hodd
      exact (Finset.mem_filter.mp hiS').2

/-- (P1) No consecutive Red neighbours on a longest Red cycle `f : Fin L → V`. -/
private lemma no_consec_red {V : Type*} {R : SimpleGraph V} {L : ℕ} (hL3 : 3 ≤ L) [NeZero L]
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, R.Adj (f i) (f (i + 1)))
    (hnoR : ∀ c, L + 1 ≤ c → ¬ (cycleGraph c ⊑ R))
    {x : V} (hx_out : ∀ i : Fin L, f i ≠ x)
    (i : Fin L) (h1 : R.Adj x (f i)) (h2 : R.Adj x (f (i + 1))) : False := by
  -- Shift so `i = 0`, then insert `x` between `f' 0` and `f' 1`!
  let f' : Fin L → V := fun t => f (i + t)
  have hf'inj : Function.Injective f' := (cycle_shift hL3 f hfinj hfadj i).1
  have hf'adj : ∀ t : Fin L, R.Adj (f' t) (f' (t + 1)) := (cycle_shift hL3 f hfinj hfadj i).2
  have hx_out' : ∀ t : Fin L, f' t ≠ x := fun t => hx_out (i + t)
  have h1' : R.Adj x (f' ⟨0, by omega⟩) := by simpa [f'] using h1
  have h2' : R.Adj x (f' ⟨1, by omega⟩) := by
    have : (⟨1, by omega⟩ : Fin L) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < L)])
    simpa [f', this] using h2
  -- Build cycle `[f' 0, x, f' 1, f' 2, ..., f' (L - 1)]` of length `L + 1`!
  let g : Fin (L + 1) → V := fun j =>
    if j.val = 0 then f' ⟨0, by omega⟩
    else if j.val = 1 then x
    else f' ⟨j.val - 1, by have := j.isLt; omega⟩
  apply hnoR (L + 1) le_rfl
  refine cycle_of_fin_adj (by omega) g ?_ ?_
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt; dsimp only [g] at hab
    split_ifs at hab with ha0 hb0 hb1 ha1 hb1'
    all_goals try exact Fin.ext (by omega)
    all_goals try exact absurd hab (hx_out' _)
    all_goals try exact absurd hab.symm (hx_out' _)
    all_goals (have := congrArg Fin.val (hf'inj hab); dsimp at this; exact Fin.ext (by omega))
  · intro j
    have hj := j.isLt
    have hmod : (j + 1 : Fin (L + 1)).val = if j.val + 1 < L + 1 then j.val + 1 else 0 := by
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L + 1)]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have : j.val + 1 = L + 1 := by omega
        rw [this, Nat.mod_self]
    by_cases hj0 : j.val = 0
    · have hjs : (j + 1 : Fin (L + 1)).val = 1 := by rw [hmod, if_pos (by omega), hj0]
      dsimp only [g]; rw [if_pos hj0, if_neg (by omega), if_pos hjs]; exact h1'.symm
    · by_cases hj1 : j.val = 1
      · have hjs : (j + 1 : Fin (L + 1)).val = 2 := by rw [hmod, if_pos (by omega), hj1]
        dsimp only [g]; rw [if_neg (by omega), if_pos hj1, if_neg (by omega), if_neg (by omega)]
        have : (⟨(j + 1).val - 1, by omega⟩ : Fin L) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this]; exact h2'
      · by_cases hjl : j.val + 1 < L + 1
        · have hjs : (j + 1 : Fin (L + 1)).val = j.val + 1 := by rw [hmod, if_pos hjl]
          dsimp only [g]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have hstep := hf'adj ⟨j.val - 1, by omega⟩
          have hidx : (⟨j.val - 1, by omega⟩ + 1 : Fin L) = ⟨(j + 1).val - 1, by omega⟩ := by
            ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L), hjs]
            rw [show j.val - 1 + 1 = j.val + 1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          rwa [hidx] at hstep
        · have hjs : (j + 1 : Fin (L + 1)).val = 0 := by rw [hmod, if_neg hjl]
          dsimp only [g]; rw [if_neg (by omega), if_neg (by omega), if_pos hjs]
          have hstep := hf'adj ⟨L - 1, by omega⟩
          have h1e : (⟨j.val - 1, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have h2e : (⟨L - 1, by omega⟩ + 1 : Fin L) = ⟨0, by omega⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), show L - 1 + 1 = L by omega]
          rw [h1e, ← h2e]; exact hstep

/-- (P2) Predecessor/Successor Independence on a longest Red cycle `f : Fin L → V`:
if `x ∉ Im(f)` is Red-adjacent to `f i` and `f j` (`i ≠ j`), then `¬ R.Adj (f (i + 1)) (f (j + 1))`. -/
private lemma pred_indep_cycle {V : Type*} {R : SimpleGraph V} {L : ℕ} (hL3 : 3 ≤ L) [NeZero L]
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, R.Adj (f i) (f (i + 1)))
    (hnoR : ∀ c, L + 1 ≤ c → ¬ (cycleGraph c ⊑ R))
    {x : V} (hx_out : ∀ i : Fin L, f i ≠ x)
    {i j : Fin L} (hij : i ≠ j)
    (hi : R.Adj x (f i)) (hj : R.Adj x (f j)) :
    ¬ R.Adj (f (i + 1)) (f (j + 1)) := by
  intro hadj
  -- Shift so `i = 0`, and let `k = j - i` (`2 <= k.val <= L - 2` by `no_consec_red`)!
  let f' : Fin L → V := fun t => f (i + t)
  have hf'inj : Function.Injective f' := (cycle_shift hL3 f hfinj hfadj i).1
  have hf'adj : ∀ t : Fin L, R.Adj (f' t) (f' (t + 1)) := (cycle_shift hL3 f hfinj hfadj i).2
  have hx_out' : ∀ t : Fin L, f' t ≠ x := fun t => hx_out (i + t)
  set k : Fin L := j - i
  have hk_eq : i + k = j := add_sub_cancel i j
  have h0 : R.Adj x (f' ⟨0, by omega⟩) := by simpa [f'] using hi
  have hk : R.Adj x (f' k) := by simpa [f', hk_eq] using hj
  have hadj' : R.Adj (f' ⟨1, by omega⟩) (f' (k + 1)) := by
    have h1 : (⟨1, by omega⟩ : Fin L) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < L)])
    have h2 : i + (k + 1) = j + 1 := by rw [← add_assoc, hk_eq]
    simpa [f', h1, h2] using hadj
  have hk_ne0 : k.val ≠ 0 := by
    intro h; exact hij (by have : k = 0 := Fin.ext h; rw [← hk_eq, this, add_zero])
  have hk_ne1 : k.val ≠ 1 := by
    intro h
    have h1 : k = (⟨0, by omega⟩ : Fin L) + 1 := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), h]
    exact no_consec_red hL3 f' hf'inj hf'adj hnoR hx_out' ⟨0, by omega⟩ h0 (h1 ▸ hk)
  have hk_ne_last : k.val ≠ L - 1 := by
    intro h
    have h1 : k + 1 = ⟨0, by omega⟩ := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), show k.val + 1 = L by omega]
    exact no_consec_red hL3 f' hf'inj hf'adj hnoR hx_out' k hk (h1.symm ▸ h0)
  have hk_lt := k.isLt
  -- Build cycle of length `L + 1`:
  -- `0 -> x`, `1 -> f' 0`, `2..L-k -> f' (L-1), ..., f' (k+1)`, `L-k+1..L -> f' 1, ..., f' k`!
  let s := L - k.val
  have hs_ge : 2 ≤ s := by omega
  have hs_le : s ≤ L - 2 := by omega
  let g : Fin (L + 1) → V := fun t =>
    if ht0 : t.val = 0 then x
    else if ht1 : t.val = 1 then f' ⟨0, by omega⟩
    else if hts : t.val ≤ s then f' ⟨L + 1 - t.val, by have := t.isLt; omega⟩
    else f' ⟨t.val - s, by have := t.isLt; omega⟩
  apply hnoR (L + 1) le_rfl
  refine cycle_of_fin_adj (by omega) g ?_ ?_
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt; dsimp only [g] at hab
    split_ifs at hab with ha0 hb0 hb1 hbs ha1 hb1' hbs' has hbs''
    all_goals try exact Fin.ext (by omega)
    all_goals try exact absurd hab.symm (hx_out' _)
    all_goals try exact absurd hab (hx_out' _)
    all_goals (have := congrArg Fin.val (hf'inj hab); dsimp at this; exact Fin.ext (by omega))
  · intro t
    have ht := t.isLt
    have hmod : (t + 1 : Fin (L + 1)).val = if t.val + 1 < L + 1 then t.val + 1 else 0 := by
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L + 1)]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have : t.val + 1 = L + 1 := by omega
        rw [this, Nat.mod_self]
    by_cases ht0 : t.val = 0
    · have hts : (t + 1 : Fin (L + 1)).val = 1 := by rw [hmod, if_pos (by omega), ht0]
      dsimp only [g]; rw [dif_pos ht0, dif_neg (by omega), dif_pos hts]; exact h0
    · by_cases ht1 : t.val = 1
      · have hts : (t + 1 : Fin (L + 1)).val = 2 := by rw [hmod, if_pos (by omega), ht1]
        dsimp only [g]; rw [dif_neg (by omega), dif_pos ht1, dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        have hstep := (hf'adj ⟨L - 1, by omega⟩).symm
        have h1e : (⟨L - 1, by omega⟩ + 1 : Fin L) = ⟨0, by omega⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), show L - 1 + 1 = L by omega]
        have h2e : (⟨L + 1 - (t + 1).val, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1e] at hstep; rw [h2e]; exact hstep
      · by_cases hts_lt : t.val < s
        · have hts : (t + 1 : Fin (L + 1)).val = t.val + 1 := by rw [hmod, if_pos (by omega)]
          dsimp only [g]
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega),
              dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          have hstep := (hf'adj ⟨L + 1 - (t + 1).val, by omega⟩).symm
          have h1e : (⟨L + 1 - (t + 1).val, by omega⟩ + 1 : Fin L) = ⟨L + 1 - t.val, by omega⟩ := by
            ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L), hts]
            rw [show L + 1 - (t.val + 1) + 1 = L + 1 - t.val by omega, Nat.mod_eq_of_lt (by omega)]
          rwa [h1e] at hstep
        · by_cases hts_eq : t.val = s
          · have hts : (t + 1 : Fin (L + 1)).val = s + 1 := by rw [hmod, if_pos (by omega)]; omega
            dsimp only [g]
            rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega),
                dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            have h1e : (⟨L + 1 - t.val, by omega⟩ : Fin L) = k + 1 := by
              ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
              rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < L)]; omega
            have h2e : (⟨(t + 1).val - s, by omega⟩ : Fin L) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1e, h2e]; exact hadj'.symm
          · by_cases htl : t.val + 1 < L + 1
            · have hts : (t + 1 : Fin (L + 1)).val = t.val + 1 := by rw [hmod, if_pos htl]
              dsimp only [g]
              rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
                  dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
              have hstep := hf'adj ⟨t.val - s, by omega⟩
              have h1e : (⟨t.val - s, by omega⟩ + 1 : Fin L) = ⟨(t + 1).val - s, by omega⟩ := by
                ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L), hts]
                rw [show t.val - s + 1 = t.val + 1 - s by omega, Nat.mod_eq_of_lt (by omega)]
              rwa [h1e] at hstep
            · have hts : (t + 1 : Fin (L + 1)).val = 0 := by rw [hmod, if_neg htl]
              dsimp only [g]
              rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hts]
              have h1e : (⟨t.val - s, by omega⟩ : Fin L) = k := Fin.ext (by dsimp; omega)
              rw [h1e]; exact hk.symm

/-- (P3a) If `x, y ∉ Im(f)` (`x ≠ y`) have `R.Adj x (f i)` and `R.Adj y (f (i + 1))`, then `¬ R.Adj x y`. -/
private lemma red_edge_gap1 {V : Type*} {R : SimpleGraph V} {L : ℕ} (hL3 : 3 ≤ L) [NeZero L]
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, R.Adj (f i) (f (i + 1)))
    (hnoR : ∀ c, L + 1 ≤ c → ¬ (cycleGraph c ⊑ R))
    {x y : V} (hxy : x ≠ y) (hx_out : ∀ i : Fin L, f i ≠ x) (hy_out : ∀ i : Fin L, f i ≠ y)
    (i : Fin L) (hx : R.Adj x (f i)) (hy : R.Adj y (f (i + 1))) :
    ¬ R.Adj x y := by
  intro hadj
  let f' : Fin L → V := fun t => f (i + t)
  have hf'inj : Function.Injective f' := (cycle_shift hL3 f hfinj hfadj i).1
  have hf'adj : ∀ t : Fin L, R.Adj (f' t) (f' (t + 1)) := (cycle_shift hL3 f hfinj hfadj i).2
  have hx_out' : ∀ t : Fin L, f' t ≠ x := fun t => hx_out (i + t)
  have hy_out' : ∀ t : Fin L, f' t ≠ y := fun t => hy_out (i + t)
  have hx' : R.Adj x (f' ⟨0, by omega⟩) := by simpa [f'] using hx
  have hy' : R.Adj y (f' ⟨1, by omega⟩) := by
    have : (⟨1, by omega⟩ : Fin L) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < L)])
    simpa [f', this] using hy
  -- Insert `[x, y]` between `f' 0` and `f' 1` -> cycle of length `L + 2`!
  let g : Fin (L + 2) → V := fun t =>
    if t.val = 0 then f' ⟨0, by omega⟩
    else if t.val = 1 then x
    else if t.val = 2 then y
    else f' ⟨t.val - 2, by have := t.isLt; omega⟩
  apply hnoR (L + 2) (by omega)
  refine cycle_of_fin_adj (by omega) g ?_ ?_
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt; dsimp only [g] at hab
    split_ifs at hab with ha0 hb0 hb1 hb2 ha1 hb1' hb2' ha2 hb2''
    all_goals try exact Fin.ext (by omega)
    all_goals try exact absurd hab hxy
    all_goals try exact absurd hab.symm hxy
    all_goals try exact absurd hab (hx_out' _)
    all_goals try exact absurd hab.symm (hx_out' _)
    all_goals try exact absurd hab (hy_out' _)
    all_goals try exact absurd hab.symm (hy_out' _)
    all_goals (have := congrArg Fin.val (hf'inj hab); dsimp at this; exact Fin.ext (by omega))
  · intro t
    have ht := t.isLt
    have hmod : (t + 1 : Fin (L + 2)).val = if t.val + 1 < L + 2 then t.val + 1 else 0 := by
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L + 2)]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have : t.val + 1 = L + 2 := by omega
        rw [this, Nat.mod_self]
    by_cases ht0 : t.val = 0
    · have hts : (t + 1 : Fin (L + 2)).val = 1 := by rw [hmod, if_pos (by omega), ht0]
      dsimp only [g]; rw [if_pos ht0, if_neg (by omega), if_pos hts]; exact hx'.symm
    · by_cases ht1 : t.val = 1
      · have hts : (t + 1 : Fin (L + 2)).val = 2 := by rw [hmod, if_pos (by omega), ht1]
        dsimp only [g]; rw [if_neg (by omega), if_pos ht1, if_neg (by omega), if_neg (by omega), if_pos hts]
        exact hadj
      · by_cases ht2 : t.val = 2
        · have hts : (t + 1 : Fin (L + 2)).val = 3 := by rw [hmod, if_pos (by omega), ht2]
          dsimp only [g]
          rw [if_neg (by omega), if_neg (by omega), if_pos ht2,
              if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have : (⟨(t + 1).val - 2, by omega⟩ : Fin L) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; exact hy'
        · by_cases htl : t.val + 1 < L + 2
          · have hts : (t + 1 : Fin (L + 2)).val = t.val + 1 := by rw [hmod, if_pos htl]
            dsimp only [g]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            have hstep := hf'adj ⟨t.val - 2, by omega⟩
            have hidx : (⟨t.val - 2, by omega⟩ + 1 : Fin L) = ⟨(t + 1).val - 2, by omega⟩ := by
              ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L), hts]
              rw [show t.val - 2 + 1 = t.val + 1 - 2 by omega, Nat.mod_eq_of_lt (by omega)]
            rwa [hidx] at hstep
          · have hts : (t + 1 : Fin (L + 2)).val = 0 := by rw [hmod, if_neg htl]
            dsimp only [g]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hts]
            have hstep := hf'adj ⟨L - 1, by omega⟩
            have h1e : (⟨t.val - 2, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have h2e : (⟨L - 1, by omega⟩ + 1 : Fin L) = ⟨0, by omega⟩ := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), show L - 1 + 1 = L by omega]
            rw [h1e, ← h2e]; exact hstep

/-- (P3b) If `x, y ∉ Im(f)` (`x ≠ y`) have `R.Adj x (f i)` and `R.Adj y (f (i + 2))`, then `¬ R.Adj x y`. -/
private lemma red_edge_gap2 {V : Type*} {R : SimpleGraph V} {L : ℕ} (hL4 : 4 ≤ L) [NeZero L]
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, R.Adj (f i) (f (i + 1)))
    (hnoR : ∀ c, L + 1 ≤ c → ¬ (cycleGraph c ⊑ R))
    {x y : V} (hxy : x ≠ y) (hx_out : ∀ i : Fin L, f i ≠ x) (hy_out : ∀ i : Fin L, f i ≠ y)
    (i : Fin L) (hx : R.Adj x (f i)) (hy : R.Adj y (f (i + 2))) :
    ¬ R.Adj x y := by
  intro hadj
  let f' : Fin L → V := fun t => f (i + t)
  have hf'inj : Function.Injective f' := (cycle_shift (by omega) f hfinj hfadj i).1
  have hf'adj : ∀ t : Fin L, R.Adj (f' t) (f' (t + 1)) := (cycle_shift (by omega) f hfinj hfadj i).2
  have hx_out' : ∀ t : Fin L, f' t ≠ x := fun t => hx_out (i + t)
  have hy_out' : ∀ t : Fin L, f' t ≠ y := fun t => hy_out (i + t)
  have hx' : R.Adj x (f' ⟨0, by omega⟩) := by simpa [f'] using hx
  have hy' : R.Adj y (f' ⟨2, by omega⟩) := by
    have : (⟨2, by omega⟩ : Fin L) = 2 := Fin.ext (by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < L)])
    simpa [f', this] using hy
  -- Replace `f' 1` by `[x, y]` between `f' 0` and `f' 2` -> cycle of length `L + 1`!
  let g : Fin (L + 1) → V := fun t =>
    if t.val = 0 then f' ⟨0, by omega⟩
    else if t.val = 1 then x
    else if t.val = 2 then y
    else f' ⟨t.val - 1, by have := t.isLt; omega⟩
  apply hnoR (L + 1) le_rfl
  refine cycle_of_fin_adj (by omega) g ?_ ?_
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt; dsimp only [g] at hab
    split_ifs at hab with ha0 hb0 hb1 hb2 ha1 hb1' hb2' ha2 hb2''
    all_goals try exact Fin.ext (by omega)
    all_goals try exact absurd hab hxy
    all_goals try exact absurd hab.symm hxy
    all_goals try exact absurd hab (hx_out' _)
    all_goals try exact absurd hab.symm (hx_out' _)
    all_goals try exact absurd hab (hy_out' _)
    all_goals try exact absurd hab.symm (hy_out' _)
    all_goals (have := congrArg Fin.val (hf'inj hab); dsimp at this; exact Fin.ext (by omega))
  · intro t
    have ht := t.isLt
    have hmod : (t + 1 : Fin (L + 1)).val = if t.val + 1 < L + 1 then t.val + 1 else 0 := by
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L + 1)]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have : t.val + 1 = L + 1 := by omega
        rw [this, Nat.mod_self]
    by_cases ht0 : t.val = 0
    · have hts : (t + 1 : Fin (L + 1)).val = 1 := by rw [hmod, if_pos (by omega), ht0]
      dsimp only [g]; rw [if_pos ht0, if_neg (by omega), if_pos hts]; exact hx'.symm
    · by_cases ht1 : t.val = 1
      · have hts : (t + 1 : Fin (L + 1)).val = 2 := by rw [hmod, if_pos (by omega), ht1]
        dsimp only [g]; rw [if_neg (by omega), if_pos ht1, if_neg (by omega), if_neg (by omega), if_pos hts]
        exact hadj
      · by_cases ht2 : t.val = 2
        · have hts : (t + 1 : Fin (L + 1)).val = 3 := by rw [hmod, if_pos (by omega), ht2]
          dsimp only [g]
          rw [if_neg (by omega), if_neg (by omega), if_pos ht2,
              if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have : (⟨(t + 1).val - 1, by omega⟩ : Fin L) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; exact hy'
        · by_cases htl : t.val + 1 < L + 1
          · have hts : (t + 1 : Fin (L + 1)).val = t.val + 1 := by rw [hmod, if_pos htl]
            dsimp only [g]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            have hstep := hf'adj ⟨t.val - 1, by omega⟩
            have hidx : (⟨t.val - 1, by omega⟩ + 1 : Fin L) = ⟨(t + 1).val - 1, by omega⟩ := by
              ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L), hts]
              rw [show t.val - 1 + 1 = t.val + 1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            rwa [hidx] at hstep
          · have hts : (t + 1 : Fin (L + 1)).val = 0 := by rw [hmod, if_neg htl]
            dsimp only [g]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hts]
            have hstep := hf'adj ⟨L - 1, by omega⟩
            have h1e : (⟨t.val - 1, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have h2e : (⟨L - 1, by omega⟩ + 1 : Fin L) = ⟨0, by omega⟩ := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), show L - 1 + 1 = L by omega]
            rw [h1e, ← h2e]; exact hstep

/-- (P4) Crossing-Attachment Killer: for distinct `x, y ∉ Im(f)`, there cannot exist distinct
`i, j : Fin L` with `x ~ f i, y ~ f (i + 1)` and `x ~ f j, y ~ f (j + 1)`. -/
private lemma crossing_killer {V : Type*} {R : SimpleGraph V} {L : ℕ} (hL3 : 3 ≤ L) [NeZero L]
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, R.Adj (f i) (f (i + 1)))
    (hnoR : ∀ c, L + 1 ≤ c → ¬ (cycleGraph c ⊑ R))
    {x y : V} (hxy : x ≠ y) (hx_out : ∀ i : Fin L, f i ≠ x) (hy_out : ∀ i : Fin L, f i ≠ y)
    {i j : Fin L} (hij : i ≠ j)
    (hxi : R.Adj x (f i)) (hyi1 : R.Adj y (f (i + 1)))
    (hxj : R.Adj x (f j)) (hyj1 : R.Adj y (f (j + 1))) : False := by
  let f' : Fin L → V := fun t => f (i + t)
  have hf'inj : Function.Injective f' := (cycle_shift hL3 f hfinj hfadj i).1
  have hf'adj : ∀ t : Fin L, R.Adj (f' t) (f' (t + 1)) := (cycle_shift hL3 f hfinj hfadj i).2
  have hx_out' : ∀ t : Fin L, f' t ≠ x := fun t => hx_out (i + t)
  have hy_out' : ∀ t : Fin L, f' t ≠ y := fun t => hy_out (i + t)
  set k : Fin L := j - i
  have hk_eq : i + k = j := add_sub_cancel i j
  have hx0 : R.Adj x (f' ⟨0, by omega⟩) := by simpa [f'] using hxi
  have hxk : R.Adj x (f' k) := by simpa [f', hk_eq] using hxj
  have hy1 : R.Adj y (f' ⟨1, by omega⟩) := by
    have : (⟨1, by omega⟩ : Fin L) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < L)])
    simpa [f', this] using hyi1
  have hyk1 : R.Adj y (f' (k + 1)) := by
    have : i + (k + 1) = j + 1 := by rw [← add_assoc, hk_eq]
    simpa [f', this] using hyj1
  have hk_ne0 : k.val ≠ 0 := fun h => hij (by have : k = 0 := Fin.ext h; rw [← hk_eq, this, add_zero])
  have hk_ne1 : k.val ≠ 1 := by
    intro h
    have h1 : k = (⟨0, by omega⟩ : Fin L) + 1 := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), h]
    exact no_consec_red hL3 f' hf'inj hf'adj hnoR hx_out' ⟨0, by omega⟩ hx0 (h1 ▸ hxk)
  have hk_ne_last : k.val ≠ L - 1 := by
    intro h
    have h1 : k + 1 = ⟨0, by omega⟩ := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), show k.val + 1 = L by omega]
    exact no_consec_red hL3 f' hf'inj hf'adj hnoR hx_out' k hxk (h1.symm ▸ hx0)
  have hk_lt := k.isLt
  -- Cycle of length `L + 2`:
  -- `0: x`, `1: f' 0`, `2..L-k: f' (L-1)..f' (k+1)`, `L-k+1: y`, `L-k+2..L+1: f' 1..f' k`!
  let s := L - k.val
  have hs_ge : 2 ≤ s := by omega
  have hs_le : s ≤ L - 2 := by omega
  let g : Fin (L + 2) → V := fun t =>
    if ht0 : t.val = 0 then x
    else if ht1 : t.val = 1 then f' ⟨0, by omega⟩
    else if hts : t.val ≤ s then f' ⟨L + 1 - t.val, by have := t.isLt; omega⟩
    else if hts1 : t.val = s + 1 then y
    else f' ⟨t.val - (s + 1), by have := t.isLt; omega⟩
  apply hnoR (L + 2) (by omega)
  refine cycle_of_fin_adj (by omega) g ?_ ?_
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt; dsimp only [g] at hab
    split_ifs at hab with ha0 hb0 hb1 hbs hbs1 ha1 hb1' hbs' hbs1' has hbs'' hbs1'' has1 hbs1'''
    all_goals try exact Fin.ext (by omega)
    all_goals try exact absurd hab hxy
    all_goals try exact absurd hab.symm hxy
    all_goals try exact absurd hab.symm (hx_out' _)
    all_goals try exact absurd hab (hx_out' _)
    all_goals try exact absurd hab.symm (hy_out' _)
    all_goals try exact absurd hab (hy_out' _)
    all_goals (have := congrArg Fin.val (hf'inj hab); dsimp at this; exact Fin.ext (by omega))
  · intro t
    have ht := t.isLt
    have hmod : (t + 1 : Fin (L + 2)).val = if t.val + 1 < L + 2 then t.val + 1 else 0 := by
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L + 2)]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have : t.val + 1 = L + 2 := by omega
        rw [this, Nat.mod_self]
    by_cases ht0 : t.val = 0
    · have hts : (t + 1 : Fin (L + 2)).val = 1 := by rw [hmod, if_pos (by omega), ht0]
      dsimp only [g]; rw [dif_pos ht0, dif_neg (by omega), dif_pos hts]; exact hx0
    · by_cases ht1 : t.val = 1
      · have hts : (t + 1 : Fin (L + 2)).val = 2 := by rw [hmod, if_pos (by omega), ht1]
        dsimp only [g]; rw [dif_neg (by omega), dif_pos ht1, dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        have hstep := (hf'adj ⟨L - 1, by omega⟩).symm
        have h1e : (⟨L - 1, by omega⟩ + 1 : Fin L) = ⟨0, by omega⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), show L - 1 + 1 = L by omega]
        have h2e : (⟨L + 1 - (t + 1).val, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1e] at hstep; rw [h2e]; exact hstep
      · by_cases hts_lt : t.val < s
        · have hts : (t + 1 : Fin (L + 2)).val = t.val + 1 := by rw [hmod, if_pos (by omega)]
          dsimp only [g]
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega),
              dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          have hstep := (hf'adj ⟨L + 1 - (t + 1).val, by omega⟩).symm
          have h1e : (⟨L + 1 - (t + 1).val, by omega⟩ + 1 : Fin L) = ⟨L + 1 - t.val, by omega⟩ := by
            ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L), hts]
            rw [show L + 1 - (t.val + 1) + 1 = L + 1 - t.val by omega, Nat.mod_eq_of_lt (by omega)]
          rwa [h1e] at hstep
        · by_cases hts_eq : t.val = s
          · have hts : (t + 1 : Fin (L + 2)).val = s + 1 := by rw [hmod, if_pos (by omega)]; omega
            dsimp only [g]
            rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega),
                dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hts]
            have h1e : (⟨L + 1 - t.val, by omega⟩ : Fin L) = k + 1 := by
              ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
              rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < L)]; omega
            rw [h1e]; exact hyk1.symm
          · by_cases hts1 : t.val = s + 1
            · have hts : (t + 1 : Fin (L + 2)).val = s + 2 := by rw [hmod, if_pos (by omega)]; omega
              dsimp only [g]
              rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hts1,
                  dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
              have h2e : (⟨(t + 1).val - (s + 1), by omega⟩ : Fin L) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h2e]; exact hy1
            · by_cases htl : t.val + 1 < L + 2
              · have hts : (t + 1 : Fin (L + 2)).val = t.val + 1 := by rw [hmod, if_pos htl]
                dsimp only [g]
                rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
                    dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                have hstep := hf'adj ⟨t.val - (s + 1), by omega⟩
                have h1e : (⟨t.val - (s + 1), by omega⟩ + 1 : Fin L) = ⟨(t + 1).val - (s + 1), by omega⟩ := by
                  ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L), hts]
                  rw [show t.val - (s + 1) + 1 = t.val + 1 - (s + 1) by omega, Nat.mod_eq_of_lt (by omega)]
                rwa [h1e] at hstep
              · have hts : (t + 1 : Fin (L + 2)).val = 0 := by rw [hmod, if_neg htl]
                dsimp only [g]
                rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hts]
                have h1e : (⟨t.val - (s + 1), by omega⟩ : Fin L) = k := Fin.ext (by dsimp; omega)
                rw [h1e]; exact hxk.symm

/-- Reversed Crossing-Attachment Killer (`i - 1` instead of `i + 1`). -/
private lemma crossing_killer_prev {V : Type*} {R : SimpleGraph V} {L : ℕ} (hL3 : 3 ≤ L) [NeZero L]
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, R.Adj (f i) (f (i + 1)))
    (hnoR : ∀ c, L + 1 ≤ c → ¬ (cycleGraph c ⊑ R))
    {x y : V} (hxy : x ≠ y) (hx_out : ∀ i : Fin L, f i ≠ x) (hy_out : ∀ i : Fin L, f i ≠ y)
    {i j : Fin L} (hij : i ≠ j)
    (hxi : R.Adj x (f i)) (hyi1 : R.Adj y (f (i - 1)))
    (hxj : R.Adj x (f j)) (hyj1 : R.Adj y (f (j - 1))) : False := by
  let f' : Fin L → V := fun t => f (-t)
  have hf'inj := (cycle_rev hL3 f hfinj hfadj).1
  have hf'adj := (cycle_rev hL3 f hfinj hfadj).2
  have h1 : (-i : Fin L) ≠ -j := fun h => hij (neg_injective h)
  have hi_eq : -( -i + 1 : Fin L) = i - 1 := by abel
  have hj_eq : -( -j + 1 : Fin L) = j - 1 := by abel
  exact crossing_killer hL3 f' hf'inj hf'adj hnoR hxy (fun t => hx_out (-t)) (fun t => hy_out (-t))
    h1 (by simpa [f'] using hxi) (by simpa [f', hi_eq] using hyi1)
    (by simpa [f'] using hxj) (by simpa [f', hj_eq] using hyj1)

/-- Reversed Predecessor Independence (`i - 1, j - 1`). -/
private lemma pred_indep_cycle_prev {V : Type*} {R : SimpleGraph V} {L : ℕ} (hL3 : 3 ≤ L) [NeZero L]
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, R.Adj (f i) (f (i + 1)))
    (hnoR : ∀ c, L + 1 ≤ c → ¬ (cycleGraph c ⊑ R))
    {x : V} (hx_out : ∀ i : Fin L, f i ≠ x)
    {i j : Fin L} (hij : i ≠ j)
    (hi : R.Adj x (f i)) (hj : R.Adj x (f j)) :
    ¬ R.Adj (f (i - 1)) (f (j - 1)) := by
  let f' : Fin L → V := fun t => f (-t)
  have hf'inj := (cycle_rev hL3 f hfinj hfadj).1
  have hf'adj := (cycle_rev hL3 f hfinj hfadj).2
  have h1 : (-i : Fin L) ≠ -j := fun h => hij (neg_injective h)
  have hi_eq : -( -i + 1 : Fin L) = i - 1 := by abel
  have hj_eq : -( -j + 1 : Fin L) = j - 1 := by abel
  simpa [f', hi_eq, hj_eq] using pred_indep_cycle hL3 f' hf'inj hf'adj hnoR (fun t => hx_out (-t))
    h1 (by simpa [f'] using hi) (by simpa [f'] using hj)

end LongestCycleObs


/- ### Part 5: Core Extension Lemmas -/

section CoreExtension

/-- Helper: build `cycleGraph (2 * m) ⊑ B` from an alternating spanning cycle `(a, b)` of disjoint `(A, B')`. -/
private lemma cycle_of_bip_ham {V : Type*} {B : SimpleGraph V} {A Q : Finset V}
    (hdisj : Disjoint A Q) {m : ℕ} (hm2 : 2 ≤ m) [NeZero m]
    (hham : HasBipHamCycle B A Q m) :
    cycleGraph (2 * m) ⊑ B := by
  obtain ⟨a, b, hainj, hbinj, haA, hbQ, hab1, hab2⟩ := hham
  let g : Fin (2 * m) → V := fun j =>
    if j.val % 2 = 0 then a ⟨j.val / 2, by have := j.isLt; omega⟩
    else b ⟨j.val / 2, by have := j.isLt; omega⟩
  refine cycle_of_fin_adj (by omega) g ?_ ?_
  · intro x y hxy
    have hx := x.isLt; have hy := y.isLt; dsimp only [g] at hxy
    split_ifs at hxy with hxp hyp hyp'
    · have := congrArg Fin.val (hainj hxy); dsimp at this; exact Fin.ext (by omega)
    · exact False.elim (Finset.disjoint_left.mp hdisj (haA _) (hxy ▸ hbQ _))
    · exact False.elim (Finset.disjoint_left.mp hdisj (haA _) (hxy.symm ▸ hbQ _))
    · have := congrArg Fin.val (hbinj hxy); dsimp at this; exact Fin.ext (by omega)
  · intro j
    have hj := j.isLt
    have hmod : (j + 1 : Fin (2 * m)).val = if j.val + 1 < 2 * m then j.val + 1 else 0 := by
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have : j.val + 1 = 2 * m := by omega
        rw [this, Nat.mod_self]
    by_cases hp : j.val % 2 = 0
    · have hjs : (j + 1 : Fin (2 * m)).val = j.val + 1 := by rw [hmod, if_pos (by omega)]
      dsimp only [g]; rw [if_pos hp, if_neg (by omega)]
      have heq : (⟨(j + 1).val / 2, by omega⟩ : Fin m) = ⟨j.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hab1 _
    · by_cases hjl : j.val + 1 < 2 * m
      · have hjs : (j + 1 : Fin (2 * m)).val = j.val + 1 := by rw [hmod, if_pos hjl]
        dsimp only [g]; rw [if_neg hp, if_pos (by omega)]
        have hstep := hab2 ⟨j.val / 2, by omega⟩
        have hidx : (⟨j.val / 2, by omega⟩ + 1 : Fin m) = ⟨(j + 1).val / 2, by omega⟩ := by
          ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), hjs]
          rw [show j.val / 2 + 1 = (j.val + 1) / 2 by omega, Nat.mod_eq_of_lt (by omega)]
        rwa [hidx] at hstep
      · have hjs : (j + 1 : Fin (2 * m)).val = 0 := by rw [hmod, if_neg hjl]
        dsimp only [g]; rw [if_neg hp, if_pos (by omega)]
        have hstep := hab2 ⟨m - 1, by omega⟩
        have h1 : (⟨j.val / 2, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : (⟨m - 1, by omega⟩ + 1 : Fin m) = ⟨(j + 1).val / 2, by omega⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m), hjs, show m - 1 + 1 = m by omega]
        rw [h1, ← h2]; exact hstep

/-- Shared helper for Sub-situations 1 & 2:
Given disjoint `(W, Q)` with `3 <= W.card <= Q.card`, `x0 ∈ W` Blue-complete to `Q`,
every `y ∈ W \ {x0}` missing at most one vertex of `Q` in `B`, and whenever some `q* ∈ Q`
is missed by every `y ∈ W \ {x0}` we have `q1 ∈ Q \ {q*}` with `B.Adj q* q1` and `B.Adj x0 y`
for every `y ∈ W \ {x0}`, then `cycleGraph (2 * W.card) ⊑ B`. -/
private lemma bip_almost_complete_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (W Q : Finset V) (hdisj : Disjoint W Q)
    (hW3 : 3 ≤ W.card) (hWQ : W.card ≤ Q.card)
    (x0 : V) (hx0W : x0 ∈ W)
    (hx0Q : ∀ q ∈ Q, B.Adj x0 q)
    (hmiss1 : ∀ y ∈ W.erase x0, ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 → ¬ B.Adj y q1 → ¬ B.Adj y q2 → False)
    (hstar : ∀ qstar ∈ Q, (∀ y ∈ W.erase x0, ¬ B.Adj y qstar) →
      (∃ q1 ∈ Q.erase qstar, B.Adj qstar q1) ∧ (∀ y ∈ W.erase x0, B.Adj x0 y)) :
    cycleGraph (2 * W.card) ⊑ B := by
  classical
  set w := W.card
  set W' := W.erase x0
  have hW'card : W'.card = w - 1 := Finset.card_erase_of_mem hx0W
  by_cases hbad : ∃ qstar ∈ Q, ∀ y ∈ W', ¬ B.Adj y qstar
  · -- Case 1: every `y ∈ W'` misses the same `qstar ∈ Q`!
    obtain ⟨qstar, hqstarQ, hall_miss⟩ := hbad
    obtain ⟨⟨q1, hq1_mem, hqstar_q1⟩, hx0_W'⟩ := hstar qstar hqstarQ hall_miss
    have hq1Q : q1 ∈ Q := Finset.mem_of_mem_erase hq1_mem
    have hq1_ne : q1 ≠ qstar := Finset.ne_of_mem_erase hq1_mem
    -- Every `y ∈ W'` is Blue-complete to `Q.erase qstar`!
    have hW'_complete : ∀ y ∈ W', ∀ q ∈ Q.erase qstar, B.Adj y q := by
      intro y hy q hq
      by_contra hno
      exact hmiss1 y hy q (Finset.mem_of_mem_erase hq) qstar hqstarQ (Finset.ne_of_mem_erase hq) hno (hall_miss y hy)
    -- Pick `w - 2` distinct vertices from `(Q.erase qstar).erase q1`, plus `q1`, plus `qstar`!
    have hQrem_card : w - 2 ≤ ((Q.erase qstar).erase q1).card := by
      rw [Finset.card_erase_of_mem hq1_mem, Finset.card_erase_of_mem hqstarQ]; omega
    obtain ⟨Qrem, hQrem_sub, hQrem_card_eq⟩ := Finset.exists_subset_card_eq hQrem_card
    have eW' := W'.equivFinOfCardEq hW'card
    have eQrem := Qrem.equivFinOfCardEq hQrem_card_eq
    -- Cycle of length `2 * w`:
    -- `0 -> x0`, `1 -> qstar`, `2 -> q1`, `3 -> y_0`, `4 -> q_0`, `5 -> y_1`, ..., `2*w - 2 -> q_{w-3}`, `2*w - 1 -> y_{w-2}`!
    let g : Fin (2 * w) → V := fun j =>
      if j.val = 0 then x0
      else if j.val = 1 then qstar
      else if j.val = 2 then q1
      else if j.val % 2 = 1 then (eW'.symm ⟨(j.val - 3) / 2, by have := j.isLt; omega⟩).1
      else (eQrem.symm ⟨(j.val - 4) / 2, by have := j.isLt; omega⟩).1
    have hmem_W' : ∀ k : Fin (w - 1), (eW'.symm k).1 ∈ W' := fun k => (eW'.symm k).2
    have hmem_Qrem : ∀ k : Fin (w - 2), (eQrem.symm k).1 ∈ Qrem := fun k => (eQrem.symm k).2
    have hQrem_in_Q : ∀ u ∈ Qrem, u ∈ Q := fun u hu =>
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hQrem_sub hu))
    have hQrem_ne_qstar : ∀ u ∈ Qrem, u ≠ qstar := fun u hu =>
      Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hQrem_sub hu))
    have hQrem_ne_q1 : ∀ u ∈ Qrem, u ≠ q1 := fun u hu =>
      Finset.ne_of_mem_erase (hQrem_sub hu)
    have hW'_in_W : ∀ u ∈ W', u ∈ W := fun u hu => Finset.mem_of_mem_erase hu
    have hW'_ne_x0 : ∀ u ∈ W', u ≠ x0 := fun u hu => Finset.ne_of_mem_erase hu
    have : NeZero (2 * w) := ⟨by omega⟩
    refine cycle_of_fin_adj (by omega) g ?_ ?_
    · intro a b hab
      have ha := a.isLt; have hb := b.isLt; dsimp only [g] at hab
      split_ifs at hab with ha0 hb0 hb1 hb2 hbp ha1 hb1' hb2' hbp' ha2 hb2'' hbp'' hap hbp'''
      all_goals try exact Fin.ext (by omega)
      all_goals try exact absurd hab hq1_ne.symm
      all_goals try exact absurd hab hq1_ne
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj hx0W (hab ▸ hqstarQ))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj hx0W (hab.symm ▸ hqstarQ))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj hx0W (hab ▸ hq1Q))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj hx0W (hab.symm ▸ hq1Q))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj hx0W (hab ▸ hQrem_in_Q _ (hmem_Qrem _)))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj hx0W (hab.symm ▸ hQrem_in_Q _ (hmem_Qrem _)))
      all_goals try exact absurd hab.symm (hW'_ne_x0 _ (hmem_W' _))
      all_goals try exact absurd hab (hW'_ne_x0 _ (hmem_W' _))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj (hW'_in_W _ (hmem_W' _)) (hab ▸ hqstarQ))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj (hW'_in_W _ (hmem_W' _)) (hab.symm ▸ hqstarQ))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj (hW'_in_W _ (hmem_W' _)) (hab ▸ hq1Q))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj (hW'_in_W _ (hmem_W' _)) (hab.symm ▸ hq1Q))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj (hW'_in_W _ (hmem_W' _)) (hab ▸ hQrem_in_Q _ (hmem_Qrem _)))
      all_goals try exact False.elim (Finset.disjoint_left.mp hdisj (hW'_in_W _ (hmem_W' _)) (hab.symm ▸ hQrem_in_Q _ (hmem_Qrem _)))
      all_goals try exact absurd hab.symm (hQrem_ne_qstar _ (hmem_Qrem _))
      all_goals try exact absurd hab (hQrem_ne_qstar _ (hmem_Qrem _))
      all_goals try exact absurd hab.symm (hQrem_ne_q1 _ (hmem_Qrem _))
      all_goals try exact absurd hab (hQrem_ne_q1 _ (hmem_Qrem _))
      all_goals try (have := congrArg Fin.val (eW'.symm.injective (Subtype.ext hab)); dsimp at this; exact Fin.ext (by omega))
      all_goals try (have := congrArg Fin.val (eQrem.symm.injective (Subtype.ext hab)); dsimp at this; exact Fin.ext (by omega))
    · intro j
      have hj := j.isLt
      have hmod : (j + 1 : Fin (2 * w)).val = if j.val + 1 < 2 * w then j.val + 1 else 0 := by
        simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * w)]
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have : j.val + 1 = 2 * w := by omega
          rw [this, Nat.mod_self]
      by_cases hj0 : j.val = 0
      · have hjs : (j + 1 : Fin (2 * w)).val = 1 := by rw [hmod, if_pos (by omega), hj0]
        dsimp only [g]; rw [if_pos hj0, if_neg (by omega), if_pos hjs]; exact hx0Q qstar hqstarQ
      · by_cases hj1 : j.val = 1
        · have hjs : (j + 1 : Fin (2 * w)).val = 2 := by rw [hmod, if_pos (by omega), hj1]
          dsimp only [g]; rw [if_neg (by omega), if_pos hj1, if_neg (by omega), if_neg (by omega), if_pos hjs]
          exact hqstar_q1
        · by_cases hj2 : j.val = 2
          · have hjs : (j + 1 : Fin (2 * w)).val = 3 := by rw [hmod, if_pos (by omega), hj2]
            dsimp only [g]
            rw [if_neg (by omega), if_neg (by omega), if_pos hj2,
                if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            exact (hW'_complete _ (hmem_W' _) q1 hq1_mem).symm
          · by_cases hjl : j.val + 1 < 2 * w
            · have hjs : (j + 1 : Fin (2 * w)).val = j.val + 1 := by rw [hmod, if_pos hjl]
              by_cases hp : j.val % 2 = 1
              · dsimp only [g]
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hp,
                    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                exact hW'_complete _ (hmem_W' _) _ (Finset.mem_of_mem_erase (hQrem_sub (hmem_Qrem _)))
              · dsimp only [g]
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hp,
                    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                exact (hW'_complete _ (hmem_W' _) _ (Finset.mem_of_mem_erase (hQrem_sub (hmem_Qrem _)))).symm
            · have hjs : (j + 1 : Fin (2 * w)).val = 0 := by rw [hmod, if_neg hjl]
              have hp : j.val % 2 = 1 := by omega
              dsimp only [g]
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hp, if_pos hjs]
              exact (hx0_W' _ (hmem_W' _)).symm
  · -- Case 2: every `q ∈ Q` has at least one Blue neighbour in `W'`, hence `>= 2` in `W`!
    push Not at hbad
    -- Pick ANY `Q0 ⊆ Q` of size `w`!
    obtain ⟨Q0, hQ0_sub, hQ0_card⟩ := Finset.exists_subset_card_eq hWQ
    have : NeZero w := ⟨by omega⟩
    have hdisj0 : Disjoint W Q0 := Disjoint.mono_right hQ0_sub hdisj
    have hore : ∀ u ∈ W, ∀ q ∈ Q0, ¬ B.Adj u q →
        w + 1 ≤ (Q0.filter (B.Adj u)).card + (W.filter (B.Adj q)).card := by
      intro u hu q hq hno
      have hu_ne : u ≠ x0 := fun h => hno (h ▸ hx0Q q (hQ0_sub hq))
      have huW' : u ∈ W' := Finset.mem_erase.mpr ⟨hu_ne, hu⟩
      -- `u` is Blue-adjacent to ALL of `Q0.erase q`, so `d(u, Q0) >= w - 1`!
      have hdu : w - 1 ≤ (Q0.filter (B.Adj u)).card := by
        have hsub : Q0.erase q ⊆ Q0.filter (B.Adj u) := by
          intro q' hq'
          refine Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hq', ?_⟩
          by_contra hno'
          exact hmiss1 u huW' q (hQ0_sub hq) q' (hQ0_sub (Finset.mem_of_mem_erase hq'))
            (Finset.ne_of_mem_erase hq').symm hno hno'
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hq, hQ0_card] at this
        exact this
      -- `q` is Blue-adjacent to `x0` AND to some `y ∈ W'` (by `hbad`), so `d(q, W) >= 2`!
      obtain ⟨y, hyW', hyq⟩ := hbad q (hQ0_sub hq)
      have hdq : 2 ≤ (W.filter (B.Adj q)).card := by
        have hsub : ({x0, y} : Finset V) ⊆ W.filter (B.Adj q) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨hx0W, (hx0Q q (hQ0_sub hq)).symm⟩
          · rw [Finset.mem_singleton.mp hz']
            exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hyW', hyq.symm⟩
        have h2 : ({x0, y} : Finset V).card = 2 :=
          Finset.card_pair (Finset.ne_of_mem_erase hyW').symm
        calc 2 = ({x0, y} : Finset V).card := h2.symm
          _ ≤ (W.filter (B.Adj q)).card := Finset.card_le_card hsub
      omega
    have hham := bipartite_ore_hamiltonian B W Q0 hdisj0 (by omega) rfl hQ0_card hore
    exact cycle_of_bip_ham hdisj0 (by omega) hham

/-- Base case `w = 2` of Core Extension: given a Red cycle `C` of length `L >= 4` with `c(R) <= L`
and two distinct vertices `x, y ∉ V(C)`, `Rᶜ` contains a `C_4`. -/
private lemma core_ext_w2 {V : Type*} [Fintype V] [DecidableEq V]
    (R : SimpleGraph V) [DecidableRel R.Adj]
    {L : ℕ} (hL4 : 4 ≤ L) [NeZero L]
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, R.Adj (f i) (f (i + 1)))
    (hnoR : ∀ c, L + 1 ≤ c → ¬ (cycleGraph c ⊑ R))
    {x y : V} (hxy : x ≠ y)
    (hx_out : ∀ i : Fin L, f i ≠ x) (hy_out : ∀ i : Fin L, f i ≠ y) :
    cycleGraph 4 ⊑ Rᶜ := by
  classical
  let NRx : Finset (Fin L) := Finset.univ.filter (fun i => R.Adj x (f i))
  let NRy : Finset (Fin L) := Finset.univ.filter (fun i => R.Adj y (f i))
  let NBx : Finset (Fin L) := Finset.univ.filter (fun i => ¬ R.Adj x (f i))
  let NBy : Finset (Fin L) := Finset.univ.filter (fun i => ¬ R.Adj y (f i))
  have hRx_le : 2 * NRx.card ≤ L := no_consec_card_le (by omega) NRx (fun i hi hi1 =>
    no_consec_red (by omega) f hfinj hfadj hnoR hx_out i
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi1).2)
  have hRy_le : 2 * NRy.card ≤ L := no_consec_card_le (by omega) NRy (fun i hi hi1 =>
    no_consec_red (by omega) f hfinj hfadj hnoR hy_out i
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi1).2)
  have hBx_card : NRx.card + NBx.card = L := by
    have := card_filter_add_not (Finset.univ : Finset (Fin L)) (fun i => R.Adj x (f i))
    simpa [NRx, NBx] using this
  have hBy_card : NRy.card + NBy.card = L := by
    have := card_filter_add_not (Finset.univ : Finset (Fin L)) (fun i => R.Adj y (f i))
    simpa [NRy, NBy] using this
  have hBx_ge : L ≤ 2 * NBx.card := by omega
  have hBy_ge : L ≤ 2 * NBy.card := by omega
  have hC4 : ∀ (u1 u2 u3 u4 : V), u1 ≠ u2 → u1 ≠ u3 → u1 ≠ u4 → u2 ≠ u3 → u2 ≠ u4 → u3 ≠ u4 →
      Rᶜ.Adj u1 u2 → Rᶜ.Adj u2 u3 → Rᶜ.Adj u3 u4 → Rᶜ.Adj u4 u1 → cycleGraph 4 ⊑ Rᶜ := by
    intro u1 u2 u3 u4 h12 h13 h14 h23 h24 h34 e12 e23 e34 e41
    let g : Fin 4 → V := fun i => if i.val = 0 then u1 else if i.val = 1 then u2 else if i.val = 2 then u3 else u4
    refine cycle_of_fin_adj (by omega) g ?_ ?_
    · intro a b hab; fin_cases a <;> fin_cases b <;> dsimp [g] at hab ⊢
      all_goals try rfl
      all_goals try exact absurd hab h12
      all_goals try exact absurd hab.symm h12
      all_goals try exact absurd hab h13
      all_goals try exact absurd hab.symm h13
      all_goals try exact absurd hab h14
      all_goals try exact absurd hab.symm h14
      all_goals try exact absurd hab h23
      all_goals try exact absurd hab.symm h23
      all_goals try exact absurd hab h24
      all_goals try exact absurd hab.symm h24
      all_goals try exact absurd hab h34
      all_goals try exact absurd hab.symm h34
    · intro i; fin_cases i
      · exact e12
      · exact e23
      · exact e34
      · exact e41
  by_cases hcomm2 : 2 ≤ (NBx ∩ NBy).card
  · -- Two common Blue neighbours on `C` -> immediate Blue `C_4`!
    obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (by omega : 0 < (NBx ∩ NBy).card)
    obtain ⟨i2, hi2'⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hi1]; omega : 0 < ((NBx ∩ NBy).erase i1).card)
    have hi2 : i2 ∈ NBx ∩ NBy := Finset.mem_of_mem_erase hi2'
    have hi12 : i1 ≠ i2 := (Finset.ne_of_mem_erase hi2').symm
    have h1x : ¬ R.Adj x (f i1) := (Finset.mem_filter.mp (Finset.mem_inter.mp hi1).1).2
    have h1y : ¬ R.Adj y (f i1) := (Finset.mem_filter.mp (Finset.mem_inter.mp hi1).2).2
    have h2x : ¬ R.Adj x (f i2) := (Finset.mem_filter.mp (Finset.mem_inter.mp hi2).1).2
    have h2y : ¬ R.Adj y (f i2) := (Finset.mem_filter.mp (Finset.mem_inter.mp hi2).2).2
    exact hC4 x (f i1) y (f i2)
      (hx_out i1).symm hxy (hx_out i2).symm (hy_out i1) (fun h => hi12 (hfinj h)) (hy_out i2).symm
      ⟨(hx_out i1).symm, h1x⟩ ⟨hy_out i1, fun h => h1y h.symm⟩
      ⟨(hy_out i2).symm, h2y⟩ ⟨hx_out i2, fun h => h2x h.symm⟩
  · -- Otherwise `|NBx ∩ NBy| <= 1`!
    have hunion_le : (NBx ∪ NBy).card ≤ L := by
      calc (NBx ∪ NBy).card ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = L := by rw [Finset.card_univ, Fintype.card_fin]
    have hinc := Finset.card_union_add_card_inter NBx NBy
    by_cases hinter0 : (NBx ∩ NBy).card = 0
    · -- Disjoint Blue neighbourhoods -> `L = 2*m` even, `NRx` and `NRy` are opposite parity halves -> `crossing_killer`!
      exfalso
      have hLeven : L % 2 = 0 := by omega
      obtain ⟨m, rfl⟩ : ∃ m, L = 2 * m := ⟨L / 2, by omega⟩
      have hm2 : 2 ≤ m := by omega
      have hRx_eq : NRx.card = m := by omega
      have hRy_eq : NRy.card = m := by omega
      have hpartx := even_max_indep hm2 NRx (fun i hi hi1 =>
        no_consec_red (by omega) f hfinj hfadj hnoR hx_out i
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi1).2) hRx_eq
      have hparty := even_max_indep hm2 NRy (fun i hi hi1 =>
        no_consec_red (by omega) f hfinj hfadj hnoR hy_out i
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi1).2) hRy_eq
      have hne_same : ¬ (∀ i : Fin (2 * m), i ∈ NRx ↔ i ∈ NRy) := by
        intro hsame
        have hmem : (⟨0, by omega⟩ : Fin (2 * m)) ∈ NBx ∩ NBy ∨ (⟨1, by omega⟩ : Fin (2 * m)) ∈ NBx ∩ NBy := by
          rcases hpartx with hx | hx
          · right
            have h0 : (⟨1, by omega⟩ : Fin (2 * m)) ∉ NRx := by rw [hx]; simp
            have h1 : (⟨1, by omega⟩ : Fin (2 * m)) ∉ NRy := by rw [← hsame]; exact h0
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ha => h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ha => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)⟩⟩
          · left
            have h0 : (⟨0, by omega⟩ : Fin (2 * m)) ∉ NRx := by rw [hx]; simp
            have h1 : (⟨0, by omega⟩ : Fin (2 * m)) ∉ NRy := by rw [← hsame]; exact h0
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ha => h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ha => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)⟩⟩
        have hpos : 0 < (NBx ∩ NBy).card := by rcases hmem with h | h <;> exact Finset.card_pos.mpr ⟨_, h⟩
        omega
      rcases hpartx with hx | hx <;> rcases hparty with hy | hy
      · exact hne_same (fun i => (hx i).trans (hy i).symm)
      · -- `NRx = even`, `NRy = odd`: `i = 0, j = 2` contradict `crossing_killer`!
        have h0x : R.Adj x (f ⟨0, by omega⟩) := (Finset.mem_filter.mp ((hx ⟨0, by omega⟩).mpr (by simp))).2
        have h2x : R.Adj x (f ⟨2, by omega⟩) := (Finset.mem_filter.mp ((hx ⟨2, by omega⟩).mpr (by simp))).2
        have h1y : R.Adj y (f ((⟨0, by omega⟩ : Fin (2 * m)) + 1)) := by
          have : ((⟨0, by omega⟩ : Fin (2 * m)) + 1).val % 2 = 1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
          exact (Finset.mem_filter.mp ((hy _).mpr this)).2
        have h3y : R.Adj y (f ((⟨2, by omega⟩ : Fin (2 * m)) + 1)) := by
          have : ((⟨2, by omega⟩ : Fin (2 * m)) + 1).val % 2 = 1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), Nat.mod_eq_of_lt (by omega : 3 < 2 * m)]
          exact (Finset.mem_filter.mp ((hy _).mpr this)).2
        exact crossing_killer (by omega) f hfinj hfadj hnoR hxy hx_out hy_out
          (show (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨2, by omega⟩ from by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          h0x h1y h2x h3y
      · -- `NRx = odd`, `NRy = even`: `i = 1, j = 3` contradict `crossing_killer`!
        have h1x : R.Adj x (f ⟨1, by omega⟩) := (Finset.mem_filter.mp ((hx ⟨1, by omega⟩).mpr (by simp))).2
        have h3x : R.Adj x (f ⟨3, by omega⟩) := (Finset.mem_filter.mp ((hx ⟨3, by omega⟩).mpr (by simp))).2
        have h2y : R.Adj y (f ((⟨1, by omega⟩ : Fin (2 * m)) + 1)) := by
          have : ((⟨1, by omega⟩ : Fin (2 * m)) + 1).val % 2 = 0 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), Nat.mod_eq_of_lt (by omega : 2 < 2 * m)]
          exact (Finset.mem_filter.mp ((hy _).mpr this)).2
        have h4y : R.Adj y (f ((⟨3, by omega⟩ : Fin (2 * m)) + 1)) := by
          have : ((⟨3, by omega⟩ : Fin (2 * m)) + 1).val % 2 = 0 := by
            simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
            by_cases hm2' : m = 2
            · subst hm2'; decide
            · rw [Nat.mod_eq_of_lt (by omega : 3 + 1 < 2 * m)]
          exact (Finset.mem_filter.mp ((hy _).mpr this)).2
        exact crossing_killer (by omega) f hfinj hfadj hnoR hxy hx_out hy_out
          (show (⟨1, by omega⟩ : Fin (2 * m)) ≠ ⟨3, by omega⟩ from by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          h1x h2y h3x h4y
      · exact hne_same (fun i => (hx i).trans (hy i).symm)
    · -- `|NBx ∩ NBy| = 1`: let `i0` be the unique common Blue index, shift `f` so `i0 = 0`!
      have hinter1 : (NBx ∩ NBy).card = 1 := by omega
      obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < (NBx ∩ NBy).card)
      -- Shift `f` by `i0`
      let f' : Fin L → V := fun t => f (i0 + t)
      have hf'inj := (cycle_shift (by omega) f hfinj hfadj i0).1
      have hf'adj := (cycle_shift (by omega) f hfinj hfadj i0).2
      have hx_out' : ∀ t : Fin L, f' t ≠ x := fun t => hx_out (i0 + t)
      have hy_out' : ∀ t : Fin L, f' t ≠ y := fun t => hy_out (i0 + t)
      have h0x_B : ¬ R.Adj x (f' ⟨0, by omega⟩) := by
        simpa [f'] using (Finset.mem_filter.mp (Finset.mem_inter.mp hi0).1).2
      have h0y_B : ¬ R.Adj y (f' ⟨0, by omega⟩) := by
        simpa [f'] using (Finset.mem_filter.mp (Finset.mem_inter.mp hi0).2).2
      have huniq0 : ∀ t : Fin L, ¬ R.Adj x (f' t) → ¬ R.Adj y (f' t) → t = ⟨0, by omega⟩ := by
        intro t htx hty
        have htmem : i0 + t ∈ NBx ∩ NBy := Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hty⟩⟩
        have hsing := Finset.card_eq_one.mp hinter1
        obtain ⟨a, ha⟩ := hsing
        have h1 : i0 + t = a := Finset.mem_singleton.mp (ha ▸ htmem)
        have h2 : i0 = a := Finset.mem_singleton.mp (ha ▸ hi0)
        have h3 : i0 + t = i0 + 0 := by rw [add_zero, h1, ← h2]
        exact add_left_cancel h3
      by_cases hparL : L % 2 = 0
      · -- Even `L = 2*m` (`m >= 2`): one of `x, y` has `NB = m`, WLOG `x` (by symmetry)!
        obtain ⟨m, rfl⟩ : ∃ m, L = 2 * m := ⟨L / 2, by omega⟩
        have hm2 : 2 ≤ m := by omega
        have heven_aux : ∀ (u v : V), u ≠ v →
            (∀ t : Fin (2 * m), f' t ≠ u) → (∀ t : Fin (2 * m), f' t ≠ v) →
            ¬ R.Adj u (f' ⟨0, by omega⟩) → ¬ R.Adj v (f' ⟨0, by omega⟩) →
            (∀ t : Fin (2 * m), ¬ R.Adj u (f' t) → ¬ R.Adj v (f' t) → t = ⟨0, by omega⟩) →
            (Finset.univ.filter (fun t : Fin (2 * m) => R.Adj u (f' t))).card = m →
            cycleGraph 4 ⊑ Rᶜ := by
          intro u v huv hu_out hv_out h0u h0v huniq hu_card
          set NRu := Finset.univ.filter (fun t : Fin (2 * m) => R.Adj u (f' t))
          have hpart := even_max_indep hm2 NRu (fun t ht ht1 =>
            no_consec_red (by omega) f' hf'inj hf'adj hnoR hu_out t
              (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp ht1).2) hu_card
          have hu_odd : ∀ t : Fin (2 * m), t ∈ NRu ↔ t.val % 2 = 1 := by
            rcases hpart with h | h
            · exfalso; exact h0u (Finset.mem_filter.mp ((h ⟨0, by omega⟩).mpr (by simp))).2
            · exact h
          have h1u : R.Adj u (f' ⟨1, by omega⟩) := (Finset.mem_filter.mp ((hu_odd ⟨1, by omega⟩).mpr (by simp))).2
          have hlast_u : R.Adj u (f' ⟨2 * m - 1, by omega⟩) :=
            (Finset.mem_filter.mp ((hu_odd ⟨2 * m - 1, by omega⟩).mpr (by dsimp; omega))).2
          have h2u_B : ¬ R.Adj u (f' ⟨2, by omega⟩) := fun ha => by
            have := (hu_odd ⟨2, by omega⟩).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩); simp at this
          have h2v_R : R.Adj v (f' ⟨2, by omega⟩) := by
            by_contra hno
            have := huniq ⟨2, by omega⟩ h2u_B hno
            have hv := congrArg Fin.val this; dsimp at hv; omega
          have huv_B : ¬ R.Adj u v := by
            have h12 : (⟨1, by omega⟩ : Fin (2 * m)) + 1 = ⟨2, by omega⟩ := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), Nat.mod_eq_of_lt (by omega : 2 < 2 * m)]
            exact red_edge_gap1 (by omega) f' hf'inj hf'adj hnoR huv hu_out hv_out ⟨1, by omega⟩ h1u (h12.symm ▸ h2v_R)
          have h20_B : ¬ R.Adj (f' ⟨2, by omega⟩) (f' ⟨0, by omega⟩) := by
            have h12 : (⟨1, by omega⟩ : Fin (2 * m)) + 1 = ⟨2, by omega⟩ := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), Nat.mod_eq_of_lt (by omega : 2 < 2 * m)]
            have hl0 : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) + 1 = ⟨0, by omega⟩ := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), show 2 * m - 1 + 1 = 2 * m by omega]
            have hne : (⟨1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * m - 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [← h12, ← hl0]
            exact pred_indep_cycle (by omega) f' hf'inj hf'adj hnoR hu_out hne h1u hlast_u
          have hf20_ne : f' ⟨2, by omega⟩ ≠ f' ⟨0, by omega⟩ := fun h => by
            have := congrArg Fin.val (hf'inj h); dsimp at this; omega
          exact hC4 u (f' ⟨2, by omega⟩) (f' ⟨0, by omega⟩) v
            (hu_out _).symm (hu_out _).symm huv hf20_ne (hv_out _) (hv_out _)
            ⟨(hu_out _).symm, h2u_B⟩ ⟨hf20_ne, h20_B⟩ ⟨hv_out _, fun h => h0v h.symm⟩ ⟨huv.symm, fun h => huv_B h.symm⟩
        have hRx_or_Ry : (Finset.univ.filter (fun t : Fin (2 * m) => R.Adj x (f' t))).card = m ∨
            (Finset.univ.filter (fun t : Fin (2 * m) => R.Adj y (f' t))).card = m := by
          have h1 : (Finset.univ.filter (fun t : Fin (2 * m) => R.Adj x (f' t))).card = NRx.card := by
            have himg : (Finset.univ.filter (fun t : Fin (2 * m) => R.Adj x (f' t))).image (fun t => i0 + t) = NRx := by
              ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, NRx, f']
              constructor
              · rintro ⟨t, ht, rfl⟩; exact ht
              · intro ha; exact ⟨a - i0, by simpa using ha, by abel⟩
            rw [← himg, Finset.card_image_of_injective _ (fun a b h => add_left_cancel h)]
          have h2 : (Finset.univ.filter (fun t : Fin (2 * m) => R.Adj y (f' t))).card = NRy.card := by
            have himg : (Finset.univ.filter (fun t : Fin (2 * m) => R.Adj y (f' t))).image (fun t => i0 + t) = NRy := by
              ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, NRy, f']
              constructor
              · rintro ⟨t, ht, rfl⟩; exact ht
              · intro ha; exact ⟨a - i0, by simpa using ha, by abel⟩
            rw [← himg, Finset.card_image_of_injective _ (fun a b h => add_left_cancel h)]
          omega
        rcases hRx_or_Ry with hx_eq | hy_eq
        · exact heven_aux x y hxy hx_out' hy_out' h0x_B h0y_B huniq0 hx_eq
        · exact heven_aux y x hxy.symm hy_out' hx_out' h0y_B h0x_B (fun t h1 h2 => huniq0 t h2 h1) hy_eq
      · -- Odd `L = 2*m + 1` (`m >= 2`): `|NRx'| = |NRy'| = m`, and `NRx', NRy'` partition `{1..2*m}`!
        obtain ⟨m, rfl⟩ : ∃ m, L = 2 * m + 1 := ⟨L / 2, by omega⟩
        have hm2 : 2 ≤ m := by omega
        have hNBx'_eq : (Finset.univ.filter (fun t : Fin (2 * m + 1) => R.Adj x (f' t))).card = m := by
          have himg : (Finset.univ.filter (fun t : Fin (2 * m + 1) => R.Adj x (f' t))).image (fun t => i0 + t) = NRx := by
            ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, NRx, f']
            constructor
            · rintro ⟨t, ht, rfl⟩; exact ht
            · intro ha; exact ⟨a - i0, by simpa using ha, by abel⟩
          have hcard : (Finset.univ.filter (fun t : Fin (2 * m + 1) => R.Adj x (f' t))).card = NRx.card := by
            rw [← himg, Finset.card_image_of_injective _ (fun a b h => add_left_cancel h)]
          omega
        have hNBy'_eq : (Finset.univ.filter (fun t : Fin (2 * m + 1) => R.Adj y (f' t))).card = m := by
          have himg : (Finset.univ.filter (fun t : Fin (2 * m + 1) => R.Adj y (f' t))).image (fun t => i0 + t) = NRy := by
            ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, NRy, f']
            constructor
            · rintro ⟨t, ht, rfl⟩; exact ht
            · intro ha; exact ⟨a - i0, by simpa using ha, by abel⟩
          have hcard : (Finset.univ.filter (fun t : Fin (2 * m + 1) => R.Adj y (f' t))).card = NRy.card := by
            rw [← himg, Finset.card_image_of_injective _ (fun a b h => add_left_cancel h)]
          omega
        -- Every `t ≠ 0` belongs to `NRx' ∪ NRy'` (by `huniq0`)!
        -- Look at `t = 1`: either `R.Adj x (f' 1)` or `R.Adj y (f' 1)`!
        have h1_or : R.Adj x (f' ⟨1, by omega⟩) ∨ R.Adj y (f' ⟨1, by omega⟩) := by
          by_contra hno; push Not at hno
          have := huniq0 ⟨1, by omega⟩ hno.1 hno.2
          have hv := congrArg Fin.val this; dsimp at hv; omega
        have hodd_aux : ∀ (u v : V), u ≠ v →
            (∀ t : Fin (2 * m + 1), f' t ≠ u) → (∀ t : Fin (2 * m + 1), f' t ≠ v) →
            ¬ R.Adj u (f' ⟨0, by omega⟩) → ¬ R.Adj v (f' ⟨0, by omega⟩) →
            (∀ t : Fin (2 * m + 1), ¬ R.Adj u (f' t) → ¬ R.Adj v (f' t) → t = ⟨0, by omega⟩) →
            R.Adj u (f' ⟨1, by omega⟩) →
            cycleGraph 4 ⊑ Rᶜ := by
          intro u v huv hu_out hv_out h0u h0v huniq h1u
          -- Alternating induction on `t = 1, ..., 2*m`: odd -> `u`, even -> `v`!
          have halt : ∀ k : ℕ, (hk : 1 ≤ k) → (hkl : k ≤ 2 * m) →
              (k % 2 = 1 → R.Adj u (f' ⟨k, by omega⟩) ∧ ¬ R.Adj v (f' ⟨k, by omega⟩)) ∧
              (k % 2 = 0 → R.Adj v (f' ⟨k, by omega⟩) ∧ ¬ R.Adj u (f' ⟨k, by omega⟩)) := by
            intro k
            induction k with
            | zero => intro h; omega
            | succ k ih =>
              intro _ hkl
              by_cases hk0 : k = 0
              · subst hk0
                refine ⟨fun _ => ⟨h1u, ?_⟩, fun h => by omega⟩
                -- Wait: could `v` ALSO be Red-adjacent to `f' 1`?
                -- We don't even need `¬ R.Adj v (f' 1)`! Wait: `u` has `1, 3, ..., 2*m-1` (`m` vertices),
                -- `v` has `2, 4, ..., 2*m` (`m` vertices), and `|NRu'| = |NRv'| = m`!
                -- Since `v` can't be adjacent to both `1` and `2`: wait, `2` is forced in `NRv'` because `¬ R.Adj u (f' 2)`!
                have h2u : ¬ R.Adj u (f' ⟨2, by omega⟩) := by
                  have h12 : (⟨1, by omega⟩ : Fin (2 * m + 1)) + 1 = ⟨2, by omega⟩ := by
                    ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1), Nat.mod_eq_of_lt (by omega : 2 < 2 * m + 1)]
                  rw [← h12]; exact fun h => no_consec_red (by omega) f' hf'inj hf'adj hnoR hu_out ⟨1, by omega⟩ h1u h
                have h2v : R.Adj v (f' ⟨2, by omega⟩) := by
                  by_contra hno
                  have := huniq ⟨2, by omega⟩ h2u hno
                  have hv := congrArg Fin.val this; dsimp at hv; omega
                have h12 : (⟨1, by omega⟩ : Fin (2 * m + 1)) + 1 = ⟨2, by omega⟩ := by
                  ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1), Nat.mod_eq_of_lt (by omega : 2 < 2 * m + 1)]
                exact fun h1v => no_consec_red (by omega) f' hf'inj hf'adj hnoR hv_out ⟨1, by omega⟩ h1v (h12.symm ▸ h2v)
              · have ⟨hprev_o, hprev_e⟩ := ih (by omega) (by omega)
                have hsucc : (⟨k, by omega⟩ : Fin (2 * m + 1)) + 1 = ⟨k + 1, by omega⟩ := by
                  ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1), Nat.mod_eq_of_lt (by omega : k + 1 < 2 * m + 1)]
                by_cases hpk : k % 2 = 1
                · have ⟨hku, _⟩ := hprev_o hpk
                  have hku1 : ¬ R.Adj u (f' ⟨k + 1, by omega⟩) := fun h =>
                    no_consec_red (by omega) f' hf'inj hf'adj hnoR hu_out ⟨k, by omega⟩ hku (hsucc.symm ▸ h)
                  have hkv1 : R.Adj v (f' ⟨k + 1, by omega⟩) := by
                    by_contra hno
                    have := huniq ⟨k + 1, by omega⟩ hku1 hno
                    have hv := congrArg Fin.val this; dsimp at hv; omega
                  exact ⟨fun h => by omega, fun _ => ⟨hkv1, hku1⟩⟩
                · have ⟨hkv, _⟩ := hprev_e (by omega)
                  have hkv1 : ¬ R.Adj v (f' ⟨k + 1, by omega⟩) := fun h =>
                    no_consec_red (by omega) f' hf'inj hf'adj hnoR hv_out ⟨k, by omega⟩ hkv (hsucc.symm ▸ h)
                  have hku1 : R.Adj u (f' ⟨k + 1, by omega⟩) := by
                    by_contra hno
                    have := huniq ⟨k + 1, by omega⟩ hno hkv1
                    have hv := congrArg Fin.val this; dsimp at hv; omega
                  exact ⟨fun _ => ⟨hku1, hkv1⟩, fun h => by omega⟩
          have h2v : R.Adj v (f' ⟨2, by omega⟩) := ((halt 2 (by omega) (by omega)).2 rfl).1
          have h3v_B : ¬ R.Adj v (f' ⟨3, by omega⟩) := ((halt 3 (by omega) (by omega)).1 rfl).2
          have h2mv : R.Adj v (f' ⟨2 * m, by omega⟩) := ((halt (2 * m) (by omega) le_rfl).2 (by omega)).1
          have huv_B : ¬ R.Adj u v := by
            have h12 : (⟨1, by omega⟩ : Fin (2 * m + 1)) + 1 = ⟨2, by omega⟩ := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1), Nat.mod_eq_of_lt (by omega : 2 < 2 * m + 1)]
            exact red_edge_gap1 (by omega) f' hf'inj hf'adj hnoR huv hu_out hv_out ⟨1, by omega⟩ h1u (h12.symm ▸ h2v)
          have h30_B : ¬ R.Adj (f' ⟨3, by omega⟩) (f' ⟨0, by omega⟩) := by
            have h23 : (⟨2, by omega⟩ : Fin (2 * m + 1)) + 1 = ⟨3, by omega⟩ := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1), Nat.mod_eq_of_lt (by omega : 3 < 2 * m + 1)]
            have hl0 : (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) + 1 = ⟨0, by omega⟩ := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1), show 2 * m + 1 = 2 * m + 1 by rfl]
            have hne : (⟨2, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * m, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [← h23, ← hl0]
            exact pred_indep_cycle (by omega) f' hf'inj hf'adj hnoR hv_out hne h2v h2mv
          have hf30_ne : f' ⟨3, by omega⟩ ≠ f' ⟨0, by omega⟩ := fun h => by
            have := congrArg Fin.val (hf'inj h); dsimp at this; omega
          exact hC4 u v (f' ⟨3, by omega⟩) (f' ⟨0, by omega⟩)
            huv (hu_out _).symm (hu_out _).symm (hv_out _).symm (hv_out _).symm hf30_ne
            ⟨huv, huv_B⟩ ⟨(hv_out _).symm, h3v_B⟩ ⟨hf30_ne, h30_B⟩ ⟨hu_out _, fun h => h0u h.symm⟩
        rcases h1_or with h1x | h1y
        · exact hodd_aux x y hxy hx_out' hy_out' h0x_B h0y_B huniq0 h1x
        · exact hodd_aux y x hxy.symm hy_out' hx_out' h0y_B h0x_B (fun t h1 h2 => huniq0 t h2 h1) h1y

set_option maxHeartbeats 1200000 in
/-- Core Extension (Even target): given a Red cycle `C` of length `L` with `c(R) <= L`,
an external set `W` of size `w >= 2` disjoint from `V(C)` with `L >= max 4 (2 * w - 1)`,
`Rᶜ` contains a cycle of length `2 * w` (hence `>= 2 * w`). -/
private theorem core_ext_even {V : Type*} [Fintype V] [DecidableEq V]
    (R : SimpleGraph V) [DecidableRel R.Adj]
    {L : ℕ} (hL4 : 4 ≤ L) [NeZero L]
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, R.Adj (f i) (f (i + 1)))
    (hnoR : ∀ c, L + 1 ≤ c → ¬ (cycleGraph c ⊑ R))
    (W : Finset V) (hW_disj : ∀ x ∈ W, ∀ i : Fin L, f i ≠ x)
    (hW2 : 2 ≤ W.card) (hLge : 2 * W.card - 1 ≤ L) :
    ∃ c : ℕ, 2 * W.card ≤ c ∧ cycleGraph c ⊑ Rᶜ := by
  classical
  set w := W.card
  by_cases hw2 : w = 2
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    obtain ⟨y, hy'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega : 0 < (W.erase x).card)
    have hy : y ∈ W := Finset.mem_of_mem_erase hy'
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy').symm
    exact ⟨4, by omega, core_ext_w2 R hL4 f hfinj hfadj hnoR hxy (hW_disj x hx) (hW_disj y hy)⟩
  · have hw3 : 3 ≤ w := by omega
    let Cset : Finset V := Finset.univ.image f
    have hCcard : Cset.card = L := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hWC_disj : Disjoint W Cset := by
      refine Finset.disjoint_left.mpr (fun x hx hxC => ?_)
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxC
      exact hW_disj x hx i hi
    -- Check whether some `x0 ∈ W` achieves `d_R(x0, C) = L / 2`!
    by_cases hmax : ∃ x0 ∈ W, (Finset.univ.filter (fun i : Fin L => R.Adj x0 (f i))).card = L / 2
    · obtain ⟨x0, hx0W, hx0deg⟩ := hmax
      set W' := W.erase x0
      by_cases hparL : L % 2 = 0
      · -- Sub-situation 1: `L = 2 * m` even (`m >= w >= 3`), `d_R(x0, C) = m`!
        obtain ⟨m, rfl⟩ : ∃ m, L = 2 * m := ⟨L / 2, by omega⟩
        have hm_ge : w ≤ m := by omega
        have hm3 : 3 ≤ m := by omega
        let NR0 := Finset.univ.filter (fun i : Fin (2 * m) => R.Adj x0 (f i))
        have hpart := even_max_indep (by omega) NR0 (fun i hi hi1 =>
          no_consec_red (by omega) f hfinj hfadj hnoR (hW_disj x0 hx0W) i
            (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi1).2) (by dsimp [NR0]; omega)
        -- Shift `f` by `0` or `1` so `N_R(x0, f') = even indices`!
        have hex_shift : ∃ s : Fin (2 * m), ∀ i : Fin (2 * m), R.Adj x0 (f (s + i)) ↔ i.val % 2 = 0 := by
          rcases hpart with h | h
          · refine ⟨0, fun i => ?_⟩
            rw [zero_add]; exact ⟨fun ha => (h i).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩),
              fun hp => (Finset.mem_filter.mp ((h i).mpr hp)).2⟩
          · refine ⟨1, fun i => ?_⟩
            have h1val : (1 + i : Fin (2 * m)).val % 2 = (1 + i.val) % 2 := by
              simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
              have hi := i.isLt
              by_cases hlt : 1 + i.val < 2 * m
              · rw [Nat.mod_eq_of_lt hlt]
              · have : 1 + i.val = 2 * m := by omega
                rw [this, Nat.mod_self]; omega
            exact ⟨fun ha => by
                have := (h (1 + i)).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
                omega,
              fun hp => (Finset.mem_filter.mp ((h (1 + i)).mpr (by omega))).2⟩
        obtain ⟨s, hs⟩ := hex_shift
        let f' : Fin (2 * m) → V := fun i => f (s + i)
        have hf'inj := (cycle_shift (by omega) f hfinj hfadj s).1
        have hf'adj := (cycle_shift (by omega) f hfinj hfadj s).2
        have hW_disj' : ∀ x ∈ W, ∀ i : Fin (2 * m), f' i ≠ x := fun x hx i => hW_disj x hx (s + i)
        -- Define `Q := {f' (2*t + 1) | t < m}` (size `m >= w`), a Blue clique!
        let oddIdx : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => i.val % 2 = 1)
        let Q : Finset V := oddIdx.image f'
        have hQcard : Q.card = m := by
          rw [Finset.card_image_of_injective _ hf'inj]
          have heq : oddIdx = Finset.univ.image (fun t : Fin m => (⟨2 * t.val + 1, by omega⟩ : Fin (2 * m))) := by
            ext i; simp only [oddIdx, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · intro hp; exact ⟨⟨i.val / 2, by have := i.isLt; omega⟩, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨t, rfl⟩; simp
          rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
              Finset.card_univ, Fintype.card_fin]
        have hWQ_disj : Disjoint W Q := by
          refine Finset.disjoint_left.mpr (fun x hx hxQ => ?_)
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxQ
          exact hW_disj' x hx i hi
        have hx0Q : ∀ q ∈ Q, Rᶜ.Adj x0 q := by
          intro q hq
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
          have hp := (Finset.mem_filter.mp hi).2
          exact ⟨(hW_disj' x0 hx0W i).symm, fun ha => by have := (hs i).mp ha; omega⟩
        have hQ_clique : ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 → Rᶜ.Adj q1 q2 := by
          intro q1 hq1 q2 hq2 h12
          obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hq1
          obtain ⟨i2, hi2, rfl⟩ := Finset.mem_image.mp hq2
          have hp1 := (Finset.mem_filter.mp hi1).2
          have hp2 := (Finset.mem_filter.mp hi2).2
          have hi12 : i1 ≠ i2 := fun h => h12 (congrArg f' h)
          have hprev1 : (i1 - 1 : Fin (2 * m)).val % 2 = 0 := by
            have hlt := i1.isLt
            have h1 : (⟨i1.val - 1, by omega⟩ : Fin (2 * m)) + 1 = i1 := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), show i1.val - 1 + 1 = i1.val by omega, Nat.mod_eq_of_lt hlt]
            have hsub : i1 - 1 = ⟨i1.val - 1, by omega⟩ := (eq_sub_of_add_eq h1).symm
            rw [hsub]; dsimp; omega
          have hprev2 : (i2 - 1 : Fin (2 * m)).val % 2 = 0 := by
            have hlt := i2.isLt
            have h1 : (⟨i2.val - 1, by omega⟩ : Fin (2 * m)) + 1 = i2 := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), show i2.val - 1 + 1 = i2.val by omega, Nat.mod_eq_of_lt hlt]
            have hsub : i2 - 1 = ⟨i2.val - 1, by omega⟩ := (eq_sub_of_add_eq h1).symm
            rw [hsub]; dsimp; omega
          have hne_prev : i1 - 1 ≠ i2 - 1 := fun h => hi12 (by have := congrArg (fun x => x + 1) h; rwa [sub_add_cancel, sub_add_cancel] at this)
          refine ⟨h12, ?_⟩
          have h := pred_indep_cycle (by omega) f' hf'inj hf'adj hnoR (hW_disj' x0 hx0W) hne_prev
            ((hs (i1 - 1)).mpr hprev1) ((hs (i2 - 1)).mpr hprev2)
          simpa using h
        have hmiss1 : ∀ y ∈ W', ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 → ¬ Rᶜ.Adj y q1 → ¬ Rᶜ.Adj y q2 → False := by
          intro y hy q1 hq1 q2 hq2 h12 hno1 hno2
          have hyW : y ∈ W := Finset.mem_of_mem_erase hy
          have hy_ne : y ≠ x0 := Finset.ne_of_mem_erase hy
          obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hq1
          obtain ⟨i2, hi2, rfl⟩ := Finset.mem_image.mp hq2
          have hp1 := (Finset.mem_filter.mp hi1).2
          have hp2 := (Finset.mem_filter.mp hi2).2
          have hi12 : i1 ≠ i2 := fun h => h12 (congrArg f' h)
          have hR1 : R.Adj y (f' i1) := by by_contra h; exact hno1 ⟨(hW_disj' y hyW i1).symm, h⟩
          have hR2 : R.Adj y (f' i2) := by by_contra h; exact hno2 ⟨(hW_disj' y hyW i2).symm, h⟩
          have hprev1 : (i1 - 1 : Fin (2 * m)).val % 2 = 0 := by
            have hlt := i1.isLt
            have h1 : (⟨i1.val - 1, by omega⟩ : Fin (2 * m)) + 1 = i1 := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), show i1.val - 1 + 1 = i1.val by omega, Nat.mod_eq_of_lt hlt]
            rw [← eq_sub_of_add_eq h1]; dsimp; omega
          have hprev2 : (i2 - 1 : Fin (2 * m)).val % 2 = 0 := by
            have hlt := i2.isLt
            have h1 : (⟨i2.val - 1, by omega⟩ : Fin (2 * m)) + 1 = i2 := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), show i2.val - 1 + 1 = i2.val by omega, Nat.mod_eq_of_lt hlt]
            rw [← eq_sub_of_add_eq h1]; dsimp; omega
          exact crossing_killer (by omega) f' hf'inj hf'adj hnoR hy_ne.symm (hW_disj' x0 hx0W) (hW_disj' y hyW)
            (fun h => hi12 (by have := congrArg (fun x => x + 1) h; rwa [sub_add_cancel, sub_add_cancel] at this))
            ((hs (i1 - 1)).mpr hprev1) (by simpa using hR1)
            ((hs (i2 - 1)).mpr hprev2) (by simpa using hR2)
        have hstar : ∀ qstar ∈ Q, (∀ y ∈ W', ¬ Rᶜ.Adj y qstar) →
            (∃ q1 ∈ Q.erase qstar, Rᶜ.Adj qstar q1) ∧ (∀ y ∈ W', Rᶜ.Adj x0 y) := by
          intro qstar hqstar hall
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hqstar
          have hp := (Finset.mem_filter.mp hi).2
          constructor
          · obtain ⟨q1, hq1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hqstar, hQcard]; omega : 0 < (Q.erase (f' i)).card)
            exact ⟨q1, hq1, hQ_clique _ hqstar q1 (Finset.mem_of_mem_erase hq1) (Finset.ne_of_mem_erase hq1).symm⟩
          · intro y hy
            have hyW : y ∈ W := Finset.mem_of_mem_erase hy
            have hy_ne : y ≠ x0 := Finset.ne_of_mem_erase hy
            have hRy : R.Adj y (f' i) := by by_contra h; exact hall y hy ⟨(hW_disj' y hyW i).symm, h⟩
            have hprev : (i - 1 : Fin (2 * m)).val % 2 = 0 := by
              have hlt := i.isLt
              have h1 : (⟨i.val - 1, by omega⟩ : Fin (2 * m)) + 1 = i := by
                ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hlt]
              rw [← eq_sub_of_add_eq h1]; dsimp; omega
            refine ⟨hy_ne.symm, ?_⟩
            exact red_edge_gap1 (by omega) f' hf'inj hf'adj hnoR hy_ne.symm (hW_disj' x0 hx0W) (hW_disj' y hyW)
              (i - 1) ((hs (i - 1)).mpr hprev) (by simpa using hRy)
        exact ⟨2 * w, le_rfl, bip_almost_complete_cycle Rᶜ W Q hWQ_disj hw3 (by omega) x0 hx0W hx0Q hmiss1 hstar⟩
      · -- Sub-situation 2: `L = 2 * m + 1` odd (`m >= w - 1 >= 2`), `d_R(x0, C) = m`!
        obtain ⟨m, rfl⟩ : ∃ m, L = 2 * m + 1 := ⟨L / 2, by omega⟩
        have hm_ge : w - 1 ≤ m := by omega
        have hm2 : 2 ≤ m := by omega
        let NR0 := Finset.univ.filter (fun i : Fin (2 * m + 1) => R.Adj x0 (f i))
        obtain ⟨s, hs⟩ := odd_max_indep hm2 NR0 (fun i hi hi1 =>
          no_consec_red (by omega) f hfinj hfadj hnoR (hW_disj x0 hx0W) i
            (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi1).2) (by dsimp [NR0]; omega)
        let f' : Fin (2 * m + 1) → V := fun i => f (s + i)
        have hf'inj := (cycle_shift (by omega) f hfinj hfadj s).1
        have hf'adj := (cycle_shift (by omega) f hfinj hfadj s).2
        have hW_disj' : ∀ x ∈ W, ∀ i : Fin (2 * m + 1), f' i ≠ x := fun x hx i => hW_disj x hx (s + i)
        have hs_iff : ∀ i : Fin (2 * m + 1), R.Adj x0 (f' i) ↔ i.val % 2 = 1 := fun i =>
          ⟨fun h => (hs i).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
           fun h => (Finset.mem_filter.mp ((hs i).mpr h)).2⟩
        -- Define `Q := {f' (2*t) | t <= m}` (size `m + 1 >= w`)!
        let evenIdx : Finset (Fin (2 * m + 1)) := Finset.univ.filter (fun i => i.val % 2 = 0)
        let Q : Finset V := evenIdx.image f'
        have hQcard : Q.card = m + 1 := by
          rw [Finset.card_image_of_injective _ hf'inj]
          have heq : evenIdx = Finset.univ.image (fun t : Fin (m + 1) => (⟨2 * t.val, by omega⟩ : Fin (2 * m + 1))) := by
            ext i; simp only [evenIdx, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · intro hp; exact ⟨⟨i.val / 2, by have := i.isLt; omega⟩, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨t, rfl⟩; simp
          rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
              Finset.card_univ, Fintype.card_fin]
        have hWQ_disj : Disjoint W Q := by
          refine Finset.disjoint_left.mpr (fun x hx hxQ => ?_)
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxQ
          exact hW_disj' x hx i hi
        have hx0Q : ∀ q ∈ Q, Rᶜ.Adj x0 q := by
          intro q hq
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
          have hp := (Finset.mem_filter.mp hi).2
          exact ⟨(hW_disj' x0 hx0W i).symm, fun ha => by have := (hs_iff i).mp ha; omega⟩
        -- Every `y ∈ W'` misses AT MOST ONE vertex of `Q` in Blue!
        have hmiss1 : ∀ y ∈ W', ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 → ¬ Rᶜ.Adj y q1 → ¬ Rᶜ.Adj y q2 → False := by
          intro y hy q1 hq1 q2 hq2 h12 hno1 hno2
          have hyW : y ∈ W := Finset.mem_of_mem_erase hy
          have hy_ne : y ≠ x0 := Finset.ne_of_mem_erase hy
          obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hq1
          obtain ⟨i2, hi2, rfl⟩ := Finset.mem_image.mp hq2
          have hp1 := (Finset.mem_filter.mp hi1).2
          have hp2 := (Finset.mem_filter.mp hi2).2
          have hi12 : i1 ≠ i2 := fun h => h12 (congrArg f' h)
          have hR1 : R.Adj y (f' i1) := by by_contra h; exact hno1 ⟨(hW_disj' y hyW i1).symm, h⟩
          have hR2 : R.Adj y (f' i2) := by by_contra h; exact hno2 ⟨(hW_disj' y hyW i2).symm, h⟩
          have hlt1 := i1.isLt; have hlt2 := i2.isLt
          by_cases hboth_pos : 0 < i1.val ∧ 0 < i2.val
          · -- Both in `Q^+`: `(i1 - 1)` and `(i2 - 1)` are odd -> `crossing_killer`!
            have hprev : ∀ i : Fin (2 * m + 1), i.val % 2 = 0 → 0 < i.val → (i - 1 : Fin (2 * m + 1)).val % 2 = 1 := by
              intro i hpi hpos
              have h1 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (2 * m + 1)) + 1 = i := by
                ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1),
                  show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
              rw [← eq_sub_of_add_eq h1]; dsimp; omega
            exact crossing_killer (by omega) f' hf'inj hf'adj hnoR hy_ne.symm (hW_disj' x0 hx0W) (hW_disj' y hyW)
              (fun h => hi12 (by have := congrArg (fun x => x + 1) h; rwa [sub_add_cancel, sub_add_cancel] at this))
              ((hs_iff (i1 - 1)).mpr (hprev i1 hp1 hboth_pos.1)) (by simpa using hR1)
              ((hs_iff (i2 - 1)).mpr (hprev i2 hp2 hboth_pos.2)) (by simpa using hR2)
          · by_cases hboth_lt : i1.val < 2 * m ∧ i2.val < 2 * m
            · -- Both in `Q^-`: `(i1 + 1)` and `(i2 + 1)` are odd -> `crossing_killer_prev`!
              have hnext : ∀ i : Fin (2 * m + 1), i.val % 2 = 0 → i.val < 2 * m → (i + 1 : Fin (2 * m + 1)).val % 2 = 1 := by
                intro i hpi hlt
                simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1), Nat.mod_eq_of_lt (by omega : i.val + 1 < 2 * m + 1)]; omega
              exact crossing_killer_prev (by omega) f' hf'inj hf'adj hnoR hy_ne.symm (hW_disj' x0 hx0W) (hW_disj' y hyW)
                (fun h => hi12 (add_right_cancel h))
                ((hs_iff (i1 + 1)).mpr (hnext i1 hp1 hboth_lt.1)) (by simpa using hR1)
                ((hs_iff (i2 + 1)).mpr (hnext i2 hp2 hboth_lt.2)) (by simpa using hR2)
            · -- One is `0` and the other is `2 * m` -> CONSECUTIVE on `C_{2m+1}`!
              have hconsec : i1 + 1 = i2 ∨ i2 + 1 = i1 := by
                have h2m0 : (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) + 1 = ⟨0, by omega⟩ := by
                  ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]
                by_cases h10 : i1.val = 0
                · have h2m : i2.val = 2 * m := by omega
                  right; rw [show i2 = ⟨2 * m, by omega⟩ from Fin.ext h2m, show i1 = ⟨0, by omega⟩ from Fin.ext h10]; exact h2m0
                · have h20 : i2.val = 0 := by omega
                  have h1m : i1.val = 2 * m := by omega
                  left; rw [show i1 = ⟨2 * m, by omega⟩ from Fin.ext h1m, show i2 = ⟨0, by omega⟩ from Fin.ext h20]; exact h2m0
              rcases hconsec with h | h
              · exact no_consec_red (by omega) f' hf'inj hf'adj hnoR (hW_disj' y hyW) i1 hR1 (h.symm ▸ hR2)
              · exact no_consec_red (by omega) f' hf'inj hf'adj hnoR (hW_disj' y hyW) i2 hR2 (h.symm ▸ hR1)
        have hstar : ∀ qstar ∈ Q, (∀ y ∈ W', ¬ Rᶜ.Adj y qstar) →
            (∃ q1 ∈ Q.erase qstar, Rᶜ.Adj qstar q1) ∧ (∀ y ∈ W', Rᶜ.Adj x0 y) := by
          intro qstar hqstar hall
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hqstar
          have hp := (Finset.mem_filter.mp hi).2
          have hlt := i.isLt
          constructor
          · -- Pick `f' 2` if `i ≠ 2`, else `f' 4` (or `f' 0`)!
            -- Even cleaner: `f' 2` is in `Q^+ ∩ Q^-` (since `0 < 2 < 2*m` when `m >= 2` -> wait for `m = 2`, `2 < 4` so `2` is in BOTH `Q^+` and `Q^-`!!)!
            -- If `i ≠ 2`, `q1 = f' 2` shares `Q^+` (if `i > 0`) or `Q^-` (if `i = 0`) with `f' i`!
            -- If `i = 2`, `q1 = f' 0` shares `Q^-` with `f' 2`!
            by_cases hi2 : i.val = 2
            · refine ⟨f' ⟨0, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (hf'inj h); dsimp at this; omega,
                Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩⟩, ?_⟩
              refine ⟨fun h => by have := congrArg Fin.val (hf'inj h); dsimp at this; omega, ?_⟩
              have h1 : (⟨3, by omega⟩ : Fin (2 * m + 1)) - 1 = i := by
                have hsum : i + 1 = ⟨3, by omega⟩ := by
                  ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1), hi2, Nat.mod_eq_of_lt (by omega : 3 < 2 * m + 1)]
                exact (eq_sub_of_add_eq hsum).symm
              have h0 : (⟨1, by omega⟩ : Fin (2 * m + 1)) - 1 = ⟨0, by omega⟩ := by
                have hsum : (⟨0, by omega⟩ : Fin (2 * m + 1)) + 1 = ⟨1, by omega⟩ := by
                  ext; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]
                exact (eq_sub_of_add_eq hsum).symm
              have hne : (⟨3, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              rw [← h1, ← h0]
              exact pred_indep_cycle_prev (by omega) f' hf'inj hf'adj hnoR (hW_disj' x0 hx0W) hne
                ((hs_iff ⟨3, by omega⟩).mpr (by simp)) ((hs_iff ⟨1, by omega⟩).mpr (by simp))
            · refine ⟨f' ⟨2, by omega⟩, Finset.mem_erase.mpr ⟨fun h => hi2 (by have := congrArg Fin.val (hf'inj h); dsimp at this; omega),
                Finset.mem_image.mpr ⟨⟨2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩⟩, ?_⟩
              refine ⟨fun h => hi2 (by have := congrArg Fin.val (hf'inj h); dsimp at this; omega), ?_⟩
              by_cases hi0 : i.val = 0
              · have h0 : (⟨1, by omega⟩ : Fin (2 * m + 1)) - 1 = i := by
                  have hsum : i + 1 = ⟨1, by omega⟩ := by
                    ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1), hi0]
                  exact (eq_sub_of_add_eq hsum).symm
                have h2 : (⟨3, by omega⟩ : Fin (2 * m + 1)) - 1 = ⟨2, by omega⟩ := by
                  have hsum : (⟨2, by omega⟩ : Fin (2 * m + 1)) + 1 = ⟨3, by omega⟩ := by
                    ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1), Nat.mod_eq_of_lt (by omega : 3 < 2 * m + 1)]
                  exact (eq_sub_of_add_eq hsum).symm
                have hne : (⟨1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨3, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                rw [← h0, ← h2]
                exact pred_indep_cycle_prev (by omega) f' hf'inj hf'adj hnoR (hW_disj' x0 hx0W) hne
                  ((hs_iff ⟨1, by omega⟩).mpr (by simp)) ((hs_iff ⟨3, by omega⟩).mpr (by simp))
              · have hi_prev : (i - 1 : Fin (2 * m + 1)).val % 2 = 1 := by
                  have h1 : (⟨i.val - 1, by omega⟩ : Fin (2 * m + 1)) + 1 = i := by
                    ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1),
                      show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hlt]
                  rw [← eq_sub_of_add_eq h1]; dsimp; omega
                have h2 : (⟨1, by omega⟩ : Fin (2 * m + 1)) + 1 = ⟨2, by omega⟩ := by
                  ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1), Nat.mod_eq_of_lt (by omega : 2 < 2 * m + 1)]
                have hne : i - 1 ≠ ⟨1, by omega⟩ := by
                  intro h
                  have : i = (⟨1, by omega⟩ : Fin (2 * m + 1)) + 1 := eq_add_of_sub_eq h
                  rw [h2] at this; exact hi2 (congrArg Fin.val this)
                have h := pred_indep_cycle (by omega) f' hf'inj hf'adj hnoR (hW_disj' x0 hx0W) hne
                  ((hs_iff (i - 1)).mpr hi_prev) ((hs_iff ⟨1, by omega⟩).mpr (by simp))
                simpa [h2] using h
          · intro y hy
            have hyW : y ∈ W := Finset.mem_of_mem_erase hy
            have hy_ne : y ≠ x0 := Finset.ne_of_mem_erase hy
            have hRy : R.Adj y (f' i) := by by_contra h; exact hall y hy ⟨(hW_disj' y hyW i).symm, h⟩
            refine ⟨hy_ne.symm, ?_⟩
            by_cases hi0 : i.val = 0
            · -- `i = 0`: `x0 ~ f' 1` and `y ~ f' 0` (`0 + 1 = 1`) -> `red_edge_gap1`!
              have h01 : i + 1 = ⟨1, by omega⟩ := by
                ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1), hi0]
              have h1x : R.Adj x0 (f' (i + 1)) := by rw [h01]; exact (hs_iff ⟨1, by omega⟩).mpr (by simp)
              exact fun hxy => red_edge_gap1 (by omega) f' hf'inj hf'adj hnoR hy_ne (hW_disj' y hyW) (hW_disj' x0 hx0W)
                i hRy h1x hxy.symm
            · -- `i > 0`: `i - 1` is odd, `x0 ~ f' (i - 1)` and `y ~ f' i` -> `red_edge_gap1`!
              have hi_prev : (i - 1 : Fin (2 * m + 1)).val % 2 = 1 := by
                have h1 : (⟨i.val - 1, by omega⟩ : Fin (2 * m + 1)) + 1 = i := by
                  ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1),
                    show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hlt]
                rw [← eq_sub_of_add_eq h1]; dsimp; omega
              exact red_edge_gap1 (by omega) f' hf'inj hf'adj hnoR hy_ne.symm (hW_disj' x0 hx0W) (hW_disj' y hyW)
                (i - 1) ((hs_iff (i - 1)).mpr hi_prev) (by simpa using hRy)
        exact ⟨2 * w, le_rfl, bip_almost_complete_cycle Rᶜ W Q hWQ_disj hw3 (by omega) x0 hx0W hx0Q hmiss1 hstar⟩
    · -- No vertex of `W` has `d_R(x, C) = L / 2`, so every `x ∈ W` has `d_R(x, C) <= L / 2 - 1`,
      -- i.e. `d_B(x, C) >= L - (L / 2 - 1) = (L + 1) / 2 + 1` -> `2 * d >= L + 2` -> `bip_spanning_cycle`!
      push Not at hmax
      set d := L - (L / 2 - 1)
      have h2d : Cset.card + 2 ≤ 2 * d := by rw [hCcard]; omega
      let F : SimpleGraph V :=
        { Adj := fun u v => ((u ∈ W ∧ v ∈ Cset) ∨ (u ∈ Cset ∧ v ∈ W)) ∧ Rᶜ.Adj u v
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩), h2.symm⟩⟩
          loopless := ⟨fun u ⟨_, h2⟩ => Rᶜ.loopless.irrefl u h2⟩ }
      have hdeg : ∀ x ∈ W, d ≤ (Cset.filter (F.Adj x)).card := by
        intro x hx
        have hRx_le : 2 * (Finset.univ.filter (fun i : Fin L => R.Adj x (f i))).card ≤ L :=
          no_consec_card_le (by omega) _ (fun i hi hi1 =>
            no_consec_red (by omega) f hfinj hfadj hnoR (hW_disj x hx) i
              (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi1).2)
        have hRx_ne := hmax x hx
        have hRx_lt : (Finset.univ.filter (fun i : Fin L => R.Adj x (f i))).card ≤ L / 2 - 1 := by omega
        have hBx_card : (Finset.univ.filter (fun i : Fin L => R.Adj x (f i))).card +
            (Finset.univ.filter (fun i : Fin L => ¬ R.Adj x (f i))).card = L := by
          simpa using card_filter_add_not (Finset.univ : Finset (Fin L)) (fun i => R.Adj x (f i))
        have himg : (Finset.univ.filter (fun i : Fin L => ¬ R.Adj x (f i))).image f = Cset.filter (F.Adj x) := by
          ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Cset, F]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨⟨i, rfl⟩, Or.inl ⟨hx, ⟨i, rfl⟩⟩, (hW_disj x hx i).symm, hi⟩
          · rintro ⟨⟨i, rfl⟩, _, _, hno⟩
            exact ⟨i, hno, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ hfinj]; omega
      have hcycF := bip_spanning_cycle F W Cset hWC_disj (fun _ _ h => h.1) hw3 (by rw [hCcard]; omega) d hdeg h2d
      exact ⟨2 * w, le_rfl, cycle_mono (by omega) (fun _ _ (h : F.Adj _ _) => h.2) hcycF⟩

set_option maxHeartbeats 1200000 in
/-- Core Extension (Odd tight case, Sub-situation 3):
given a Red cycle `C` of even length `L = 2 * m` (`m >= 2`) with `c(R) <= 2 * m`,
and an external set `W` of size `m + 1` disjoint from `V(C)`, `Rᶜ` contains a cycle of length `>= 2 * m + 1`. -/
private theorem core_ext_odd_tight {V : Type*} [Fintype V] [DecidableEq V]
    (R : SimpleGraph V) [DecidableRel R.Adj]
    {m : ℕ} (hm2 : 2 ≤ m) [NeZero (2 * m)]
    (f : Fin (2 * m) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin (2 * m), R.Adj (f i) (f (i + 1)))
    (hnoR : ∀ c, 2 * m + 1 ≤ c → ¬ (cycleGraph c ⊑ R))
    (W : Finset V) (hW_disj : ∀ x ∈ W, ∀ i : Fin (2 * m), f i ≠ x)
    (hWcard : W.card = m + 1) :
    ∃ c : ℕ, 2 * m + 1 ≤ c ∧ cycleGraph c ⊑ Rᶜ := by
  classical
  have : NeZero m := ⟨by omega⟩
  let Cset : Finset V := Finset.univ.image f
  have hCcard : Cset.card = 2 * m := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hWC_disj : Disjoint W Cset := by
    refine Finset.disjoint_left.mpr (fun x hx hxC => ?_)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxC
    exact hW_disj x hx i hi
  by_cases hmax : ∃ x0 ∈ W, (Finset.univ.filter (fun i : Fin (2 * m) => R.Adj x0 (f i))).card = m
  · obtain ⟨x0, hx0W, hx0deg⟩ := hmax
    set W' := W.erase x0
    have hW'card : W'.card = m := by rw [Finset.card_erase_of_mem hx0W, hWcard]; omega
    let NR0 := Finset.univ.filter (fun i : Fin (2 * m) => R.Adj x0 (f i))
    have hpart := even_max_indep hm2 NR0 (fun i hi hi1 =>
      no_consec_red (by omega) f hfinj hfadj hnoR (hW_disj x0 hx0W) i
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi1).2) hx0deg
    have hex_shift : ∃ s : Fin (2 * m), ∀ i : Fin (2 * m), R.Adj x0 (f (s + i)) ↔ i.val % 2 = 0 := by
      rcases hpart with h | h
      · refine ⟨0, fun i => ?_⟩
        rw [zero_add]; exact ⟨fun ha => (h i).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩),
          fun hp => (Finset.mem_filter.mp ((h i).mpr hp)).2⟩
      · refine ⟨1, fun i => ?_⟩
        have h1val : (1 + i : Fin (2 * m)).val % 2 = (1 + i.val) % 2 := by
          simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
          have hi := i.isLt
          by_cases hlt : 1 + i.val < 2 * m
          · rw [Nat.mod_eq_of_lt hlt]
          · have : 1 + i.val = 2 * m := by omega
            rw [this, Nat.mod_self]; omega
        exact ⟨fun ha => by have := (h (1 + i)).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩); omega,
          fun hp => (Finset.mem_filter.mp ((h (1 + i)).mpr (by omega))).2⟩
    obtain ⟨s, hs⟩ := hex_shift
    let f' : Fin (2 * m) → V := fun i => f (s + i)
    have hf'inj := (cycle_shift (by omega) f hfinj hfadj s).1
    have hf'adj := (cycle_shift (by omega) f hfinj hfadj s).2
    have hW_disj' : ∀ x ∈ W, ∀ i : Fin (2 * m), f' i ≠ x := fun x hx i => hW_disj x hx (s + i)
    let oddIdx : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => i.val % 2 = 1)
    let Q : Finset V := oddIdx.image f'
    have hQcard : Q.card = m := by
      rw [Finset.card_image_of_injective _ hf'inj]
      have heq : oddIdx = Finset.univ.image (fun t : Fin m => (⟨2 * t.val + 1, by omega⟩ : Fin (2 * m))) := by
        ext i; simp only [oddIdx, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro hp; exact ⟨⟨i.val / 2, by have := i.isLt; omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨t, rfl⟩; simp
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
          Finset.card_univ, Fintype.card_fin]
    have hWQ_disj : Disjoint W Q := by
      refine Finset.disjoint_left.mpr (fun x hx hxQ => ?_)
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxQ
      exact hW_disj' x hx i hi
    have hW'Q_disj : Disjoint W' Q := Disjoint.mono_left (Finset.erase_subset _ _) hWQ_disj
    have hx0Q : ∀ q ∈ Q, Rᶜ.Adj x0 q := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      have hp := (Finset.mem_filter.mp hi).2
      exact ⟨(hW_disj' x0 hx0W i).symm, fun ha => by have := (hs i).mp ha; omega⟩
    have hprev_even : ∀ i : Fin (2 * m), i.val % 2 = 1 → (i - 1 : Fin (2 * m)).val % 2 = 0 := by
      intro i hp
      have hlt := i.isLt
      have h1 : (⟨i.val - 1, by omega⟩ : Fin (2 * m)) + 1 = i := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hlt]
      rw [← eq_sub_of_add_eq h1]; dsimp; omega
    have hQ_clique : ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 → Rᶜ.Adj q1 q2 := by
      intro q1 hq1 q2 hq2 h12
      obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hq1
      obtain ⟨i2, hi2, rfl⟩ := Finset.mem_image.mp hq2
      have hi12 : i1 ≠ i2 := fun h => h12 (congrArg f' h)
      refine ⟨h12, ?_⟩
      have h := pred_indep_cycle (by omega) f' hf'inj hf'adj hnoR (hW_disj' x0 hx0W)
        (fun h => hi12 (by have := congrArg (fun x => x + 1) h; rwa [sub_add_cancel, sub_add_cancel] at this))
        ((hs (i1 - 1)).mpr (hprev_even i1 (Finset.mem_filter.mp hi1).2))
        ((hs (i2 - 1)).mpr (hprev_even i2 (Finset.mem_filter.mp hi2).2))
      simpa using h
    have hmiss1 : ∀ y ∈ W', ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 → ¬ Rᶜ.Adj y q1 → ¬ Rᶜ.Adj y q2 → False := by
      intro y hy q1 hq1 q2 hq2 h12 hno1 hno2
      have hyW : y ∈ W := Finset.mem_of_mem_erase hy
      have hy_ne : y ≠ x0 := Finset.ne_of_mem_erase hy
      obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hq1
      obtain ⟨i2, hi2, rfl⟩ := Finset.mem_image.mp hq2
      have hi12 : i1 ≠ i2 := fun h => h12 (congrArg f' h)
      have hR1 : R.Adj y (f' i1) := by by_contra h; exact hno1 ⟨(hW_disj' y hyW i1).symm, h⟩
      have hR2 : R.Adj y (f' i2) := by by_contra h; exact hno2 ⟨(hW_disj' y hyW i2).symm, h⟩
      exact crossing_killer (by omega) f' hf'inj hf'adj hnoR hy_ne.symm (hW_disj' x0 hx0W) (hW_disj' y hyW)
        (fun h => hi12 (by have := congrArg (fun x => x + 1) h; rwa [sub_add_cancel, sub_add_cancel] at this))
        ((hs (i1 - 1)).mpr (hprev_even i1 (Finset.mem_filter.mp hi1).2)) (by simpa using hR1)
        ((hs (i2 - 1)).mpr (hprev_even i2 (Finset.mem_filter.mp hi2).2)) (by simpa using hR2)
    -- Helper: if `y ∈ W'` misses `f' i ∈ Q`, then `Rᶜ.Adj x0 y` and `Rᶜ.Adj y (f' (i - 1))`!
    have hmiss_props : ∀ y ∈ W', ∀ i ∈ oddIdx, ¬ Rᶜ.Adj y (f' i) →
        Rᶜ.Adj x0 y ∧ Rᶜ.Adj y (f' (i - 1)) := by
      intro y hy i hi hno
      have hyW : y ∈ W := Finset.mem_of_mem_erase hy
      have hy_ne : y ≠ x0 := Finset.ne_of_mem_erase hy
      have hRy : R.Adj y (f' i) := by by_contra h; exact hno ⟨(hW_disj' y hyW i).symm, h⟩
      have hp := (Finset.mem_filter.mp hi).2
      refine ⟨⟨hy_ne.symm, ?_⟩, ⟨(hW_disj' y hyW (i - 1)).symm, ?_⟩⟩
      · exact red_edge_gap1 (by omega) f' hf'inj hf'adj hnoR hy_ne.symm (hW_disj' x0 hx0W) (hW_disj' y hyW)
          (i - 1) ((hs (i - 1)).mpr (hprev_even i hp)) (by simpa using hRy)
      · exact fun ha => no_consec_red (by omega) f' hf'inj hf'adj hnoR (hW_disj' y hyW) (i - 1) ha (by simpa using hRy)
    -- Split into Subcase A (`∃ qstar ∈ Q, (W'.filter (Rᶜ.Adj qstar)).card <= 1`) vs Subcase B (`>= 2` for all `q ∈ Q`)!
    by_cases hsubA : ∃ qstar ∈ Q, (W'.filter (Rᶜ.Adj qstar)).card ≤ 1
    · obtain ⟨qstar, hqstarQ, hqstar_deg⟩ := hsubA
      obtain ⟨istar, histar, rfl⟩ := Finset.mem_image.mp hqstarQ
      set S := W'.filter (fun y => ¬ Rᶜ.Adj y (f' istar))
      have hScard_ge : m - 1 ≤ S.card := by
        have h1 := card_filter_add_not W' (fun y => Rᶜ.Adj y (f' istar))
        have h2 : (W'.filter (Rᶜ.Adj (f' istar))).card = (W'.filter (fun y => Rᶜ.Adj y (f' istar))).card := by
          congr 1; ext y; simp [SimpleGraph.adj_comm]
        dsimp only [S] at *; omega
      have hS_complete : ∀ y ∈ S, ∀ q ∈ Q.erase (f' istar), Rᶜ.Adj y q := by
        intro y hy q hq
        have ⟨hyW', hyno⟩ := Finset.mem_filter.mp hy
        by_contra hno
        exact hmiss1 y hyW' q (Finset.mem_of_mem_erase hq) (f' istar) hqstarQ (Finset.ne_of_mem_erase hq) hno hyno
      have hS_x0 : ∀ y ∈ S, Rᶜ.Adj x0 y := fun y hy =>
        (hmiss_props y (Finset.mem_filter.mp hy).1 istar histar (Finset.mem_filter.mp hy).2).1
      have hS_e1 : ∀ y ∈ S, Rᶜ.Adj y (f' (istar - 1)) := fun y hy =>
        (hmiss_props y (Finset.mem_filter.mp hy).1 istar histar (Finset.mem_filter.mp hy).2).2
      have he1_notQ : f' (istar - 1) ∉ Q := by
        intro hmem
        obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hmem
        have h1 := hf'inj hj_eq
        have h2 := hprev_even istar (Finset.mem_filter.mp histar).2
        have h3 := (Finset.mem_filter.mp hj).2
        rw [← h1] at h2; omega
      by_cases hSall : S.card = m
      · -- Subcase A1: `S = W'`! Build Blue `C_{2*m + 2}`:
        -- `0: x0`, `1: f' istar`, `2: q_0`, `3: y_0`, ..., `2*m - 2: q_{m-2}`, `2*m - 1: y_{m-2}`, `2*m: e1`, `2*m + 1: y_{m-1}`!
        have hQ'card : (Q.erase (f' istar)).card = m - 1 := by rw [Finset.card_erase_of_mem hqstarQ, hQcard]
        have eQ' := (Q.erase (f' istar)).equivFinOfCardEq hQ'card
        have eS := S.equivFinOfCardEq hSall
        set e1 := f' (istar - 1)
        let g : Fin (2 * m + 2) → V := fun j =>
          if hj0 : j.val = 0 then x0
          else if hj1 : j.val = 1 then f' istar
          else if hj2m : j.val = 2 * m then e1
          else if hj2m1 : j.val = 2 * m + 1 then (eS.symm ⟨m - 1, by omega⟩).1
          else if hjp : j.val % 2 = 0 then (eQ'.symm ⟨(j.val - 2) / 2, by have := j.isLt; omega⟩).1
          else (eS.symm ⟨(j.val - 3) / 2, by have := j.isLt; omega⟩).1
        have hS_in_W : ∀ u ∈ S, u ∈ W := fun u hu => Finset.mem_of_mem_erase (Finset.mem_filter.mp hu).1
        have hS_ne_x0 : ∀ u ∈ S, u ≠ x0 := fun u hu => Finset.ne_of_mem_erase (Finset.mem_filter.mp hu).1
        have hQ'_in_Q : ∀ u ∈ Q.erase (f' istar), u ∈ Q := fun u hu => Finset.mem_of_mem_erase hu
        have hQ'_ne_star : ∀ u ∈ Q.erase (f' istar), u ≠ f' istar := fun u hu => Finset.ne_of_mem_erase hu
        have he1_ne_star : e1 ≠ f' istar := fun h => he1_notQ (h ▸ hqstarQ)
        have he1_ne_x0 : e1 ≠ x0 := hW_disj' x0 hx0W (istar - 1)
        refine ⟨2 * m + 2, by omega, cycle_of_fin_adj (by omega) g ?_ ?_⟩
        · intro a b hab
          have ha := a.isLt; have hb := b.isLt; dsimp only [g] at hab
          split_ifs at hab with ha0 hb0 hb1 hb2m hb2m1 hbp ha1 hb1' hb2m' hb2m1' hbp' ha2m hb2m'' hb2m1'' hbp'' ha2m1 hb2m1''' hbp''' hap hbp''''
          all_goals try exact Fin.ext (by omega)
          all_goals try exact absurd hab he1_ne_x0.symm
          all_goals try exact absurd hab he1_ne_x0
          all_goals try exact absurd hab he1_ne_star.symm
          all_goals try exact absurd hab he1_ne_star
          all_goals try exact absurd hab.symm (hS_ne_x0 _ (eS.symm _).2)
          all_goals try exact absurd hab (hS_ne_x0 _ (eS.symm _).2)
          all_goals try exact absurd hab.symm (hQ'_ne_star _ (eQ'.symm _).2)
          all_goals try exact absurd hab (hQ'_ne_star _ (eQ'.symm _).2)
          all_goals try exact False.elim (he1_notQ (hab ▸ hQ'_in_Q _ (eQ'.symm _).2))
          all_goals try exact False.elim (he1_notQ (hab.symm ▸ hQ'_in_Q _ (eQ'.symm _).2))
          all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hx0W (hab ▸ hqstarQ))
          all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hx0W (hab.symm ▸ hqstarQ))
          all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hx0W (hab ▸ hQ'_in_Q _ (eQ'.symm _).2))
          all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hx0W (hab.symm ▸ hQ'_in_Q _ (eQ'.symm _).2))
          all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj (hS_in_W _ (eS.symm _).2) (hab ▸ hqstarQ))
          all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj (hS_in_W _ (eS.symm _).2) (hab.symm ▸ hqstarQ))
          all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj (hS_in_W _ (eS.symm _).2) (hab ▸ hQ'_in_Q _ (eQ'.symm _).2))
          all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj (hS_in_W _ (eS.symm _).2) (hab.symm ▸ hQ'_in_Q _ (eQ'.symm _).2))
          all_goals try exact absurd hab (hW_disj' _ (hS_in_W _ (eS.symm _).2) (istar - 1))
          all_goals try exact absurd hab.symm (hW_disj' _ (hS_in_W _ (eS.symm _).2) (istar - 1))
          all_goals try (have := congrArg Fin.val (eS.symm.injective (Subtype.ext hab)); dsimp at this; exact Fin.ext (by omega))
          all_goals try (have := congrArg Fin.val (eQ'.symm.injective (Subtype.ext hab)); dsimp at this; exact Fin.ext (by omega))
        · intro j
          have hj := j.isLt
          have hmod : (j + 1 : Fin (2 * m + 2)).val = if j.val + 1 < 2 * m + 2 then j.val + 1 else 0 := by
            simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 2)]
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : j.val + 1 = 2 * m + 2 := by omega
              rw [this, Nat.mod_self]
          by_cases hj0 : j.val = 0
          · have hjs : (j + 1 : Fin (2 * m + 2)).val = 1 := by rw [hmod, if_pos (by omega), hj0]
            dsimp only [g]; rw [dif_pos hj0, dif_neg (by omega), dif_pos hjs]; exact hx0Q _ hqstarQ
          · by_cases hj1 : j.val = 1
            · have hjs : (j + 1 : Fin (2 * m + 2)).val = 2 := by rw [hmod, if_pos (by omega), hj1]
              dsimp only [g]; rw [dif_neg (by omega), dif_pos hj1, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
              exact hQ_clique _ hqstarQ _ (hQ'_in_Q _ (eQ'.symm _).2) (hQ'_ne_star _ (eQ'.symm _).2).symm
            · by_cases hj2m : j.val = 2 * m
              · have hjs : (j + 1 : Fin (2 * m + 2)).val = 2 * m + 1 := by rw [hmod, if_pos (by omega), hj2m]
                dsimp only [g]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos hj2m, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hjs]
                exact (hS_e1 _ (eS.symm _).2).symm
              · by_cases hj2m1 : j.val = 2 * m + 1
                · have hjs : (j + 1 : Fin (2 * m + 2)).val = 0 := by rw [hmod, if_neg (by omega)]
                  dsimp only [g]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hj2m1, dif_pos hjs]
                  exact (hS_x0 _ (eS.symm _).2).symm
                · by_cases hjlastS : j.val = 2 * m - 1
                  · have hjs : (j + 1 : Fin (2 * m + 2)).val = 2 * m := by rw [hmod, if_pos (by omega)]; omega
                    dsimp only [g]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hjs]
                    exact hS_e1 _ (eS.symm _).2
                  · have hjs : (j + 1 : Fin (2 * m + 2)).val = j.val + 1 := by rw [hmod, if_pos (by omega)]
                    by_cases hp : j.val % 2 = 0
                    · dsimp only [g]
                      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hp,
                          dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                      exact (hS_complete _ (eS.symm _).2 _ (eQ'.symm _).2).symm
                    · dsimp only [g]
                      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg hp,
                          dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                      exact hS_complete _ (eS.symm _).2 _ (eQ'.symm _).2
      · -- Subcase A2: `S.card = m - 1`, so `W' = S ⊔ {z}` with `Rᶜ.Adj z (f' istar)`!
        have hScard_eq : S.card = m - 1 := by
          have : S.card ≤ W'.card := Finset.card_le_card (Finset.filter_subset _ _)
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hW'card, hScard_eq]; omega : 0 < (W' \ S).card)
        have hzW' : z ∈ W' := (Finset.mem_sdiff.mp hz).1
        have hz_notS : z ∉ S := (Finset.mem_sdiff.mp hz).2
        have hz_star : Rᶜ.Adj z (f' istar) := by
          by_contra hno; exact hz_notS (Finset.mem_filter.mpr ⟨hzW', hno⟩)
        have hzW : z ∈ W := Finset.mem_of_mem_erase hzW'
        have hz_ne_x0 : z ≠ x0 := Finset.ne_of_mem_erase hzW'
        have hz_notQ : z ∉ Q := fun h => Finset.disjoint_left.mp hWQ_disj hzW h
        have hS_in_W : ∀ u ∈ S, u ∈ W := fun u hu => Finset.mem_of_mem_erase (Finset.mem_filter.mp hu).1
        have hS_ne_x0 : ∀ u ∈ S, u ≠ x0 := fun u hu => Finset.ne_of_mem_erase (Finset.mem_filter.mp hu).1
        have hS_ne_z : ∀ u ∈ S, u ≠ z := fun u hu h => hz_notS (h ▸ hu)
        have hQ'_card : (Q.erase (f' istar)).card = m - 1 := by rw [Finset.card_erase_of_mem hqstarQ, hQcard]
        -- Does `z` have a Blue neighbour `q1 ∈ Q.erase (f' istar)`?
        by_cases hzQ1 : ∃ q1 ∈ Q.erase (f' istar), Rᶜ.Adj z q1
        · obtain ⟨q1, hq1_mem, hzq1⟩ := hzQ1
          -- Build Blue `C_{2*m + 1}`:
          -- `0: x0`, `1: f' istar`, `2: z`, `3: q1`, `4: s_0`, `5: q'_0`, ..., `2*m - 1: q'_{m-3}`, `2*m: s_{m-2}`!
          have hQrem_card : ((Q.erase (f' istar)).erase q1).card = m - 2 := by
            rw [Finset.card_erase_of_mem hq1_mem, hQ'_card]; omega
          have eQrem := ((Q.erase (f' istar)).erase q1).equivFinOfCardEq hQrem_card
          have eS := S.equivFinOfCardEq hScard_eq
          let g : Fin (2 * m + 1) → V := fun j =>
            if hj0 : j.val = 0 then x0
            else if hj1 : j.val = 1 then f' istar
            else if hj2 : j.val = 2 then z
            else if hj3 : j.val = 3 then q1
            else if hjp : j.val % 2 = 0 then (eS.symm ⟨(j.val - 4) / 2, by have := j.isLt; omega⟩).1
            else (eQrem.symm ⟨(j.val - 5) / 2, by have := j.isLt; omega⟩).1
          have hq1Q : q1 ∈ Q := Finset.mem_of_mem_erase hq1_mem
          have hq1_ne_star : q1 ≠ f' istar := Finset.ne_of_mem_erase hq1_mem
          have hQrem_in_Q' : ∀ u ∈ (Q.erase (f' istar)).erase q1, u ∈ Q.erase (f' istar) := fun u hu => Finset.mem_of_mem_erase hu
          have hQrem_in_Q : ∀ u ∈ (Q.erase (f' istar)).erase q1, u ∈ Q := fun u hu => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
          have hQrem_ne_q1 : ∀ u ∈ (Q.erase (f' istar)).erase q1, u ≠ q1 := fun u hu => Finset.ne_of_mem_erase hu
          have hQrem_ne_star : ∀ u ∈ (Q.erase (f' istar)).erase q1, u ≠ f' istar := fun u hu => Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
          refine ⟨2 * m + 1, le_rfl, cycle_of_fin_adj (by omega) g ?_ ?_⟩
          · intro a b hab
            have ha := a.isLt; have hb := b.isLt; dsimp only [g] at hab
            split_ifs at hab with ha0 hb0 hb1 hb2 hb3 hbp ha1 hb1' hb2' hb3' hbp' ha2 hb2'' hb3'' hbp'' ha3 hb3''' hbp''' hap hbp''''
            all_goals try exact Fin.ext (by omega)
            all_goals try exact absurd hab hz_ne_x0.symm
            all_goals try exact absurd hab hz_ne_x0
            all_goals try exact absurd hab hq1_ne_star.symm
            all_goals try exact absurd hab hq1_ne_star
            all_goals try exact absurd hab.symm (hS_ne_x0 _ (eS.symm _).2)
            all_goals try exact absurd hab (hS_ne_x0 _ (eS.symm _).2)
            all_goals try exact absurd hab.symm (hS_ne_z _ (eS.symm _).2)
            all_goals try exact absurd hab (hS_ne_z _ (eS.symm _).2)
            all_goals try exact absurd hab.symm (hQrem_ne_star _ (eQrem.symm _).2)
            all_goals try exact absurd hab (hQrem_ne_star _ (eQrem.symm _).2)
            all_goals try exact absurd hab.symm (hQrem_ne_q1 _ (eQrem.symm _).2)
            all_goals try exact absurd hab (hQrem_ne_q1 _ (eQrem.symm _).2)
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hx0W (hab ▸ hqstarQ))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hx0W (hab.symm ▸ hqstarQ))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hx0W (hab ▸ hq1Q))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hx0W (hab.symm ▸ hq1Q))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hx0W (hab ▸ hQrem_in_Q _ (eQrem.symm _).2))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hx0W (hab.symm ▸ hQrem_in_Q _ (eQrem.symm _).2))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hzW (hab ▸ hqstarQ))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hzW (hab.symm ▸ hqstarQ))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hzW (hab ▸ hq1Q))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hzW (hab.symm ▸ hq1Q))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hzW (hab ▸ hQrem_in_Q _ (eQrem.symm _).2))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hzW (hab.symm ▸ hQrem_in_Q _ (eQrem.symm _).2))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj (hS_in_W _ (eS.symm _).2) (hab ▸ hqstarQ))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj (hS_in_W _ (eS.symm _).2) (hab.symm ▸ hqstarQ))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj (hS_in_W _ (eS.symm _).2) (hab ▸ hq1Q))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj (hS_in_W _ (eS.symm _).2) (hab.symm ▸ hq1Q))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj (hS_in_W _ (eS.symm _).2) (hab ▸ hQrem_in_Q _ (eQrem.symm _).2))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj (hS_in_W _ (eS.symm _).2) (hab.symm ▸ hQrem_in_Q _ (eQrem.symm _).2))
            all_goals try (have := congrArg Fin.val (eS.symm.injective (Subtype.ext hab)); dsimp at this; exact Fin.ext (by omega))
            all_goals try (have := congrArg Fin.val (eQrem.symm.injective (Subtype.ext hab)); dsimp at this; exact Fin.ext (by omega))
          · intro j
            have hj := j.isLt
            have hmod : (j + 1 : Fin (2 * m + 1)).val = if j.val + 1 < 2 * m + 1 then j.val + 1 else 0 := by
              simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]
              split_ifs with h
              · exact Nat.mod_eq_of_lt h
              · have : j.val + 1 = 2 * m + 1 := by omega
                rw [this, Nat.mod_self]
            by_cases hj0 : j.val = 0
            · have hjs : (j + 1 : Fin (2 * m + 1)).val = 1 := by rw [hmod, if_pos (by omega), hj0]
              dsimp only [g]; rw [dif_pos hj0, dif_neg (by omega), dif_pos hjs]; exact hx0Q _ hqstarQ
            · by_cases hj1 : j.val = 1
              · have hjs : (j + 1 : Fin (2 * m + 1)).val = 2 := by rw [hmod, if_pos (by omega), hj1]
                dsimp only [g]; rw [dif_neg (by omega), dif_pos hj1, dif_neg (by omega), dif_neg (by omega), dif_pos hjs]
                exact hz_star.symm
              · by_cases hj2 : j.val = 2
                · have hjs : (j + 1 : Fin (2 * m + 1)).val = 3 := by rw [hmod, if_pos (by omega), hj2]
                  dsimp only [g]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos hj2, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hjs]
                  exact hzq1
                · by_cases hj3 : j.val = 3
                  · have hjs : (j + 1 : Fin (2 * m + 1)).val = 4 := by rw [hmod, if_pos (by omega), hj3]
                    dsimp only [g]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hj3,
                      dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                    exact (hS_complete _ (eS.symm _).2 q1 hq1_mem).symm
                  · by_cases hjl : j.val + 1 < 2 * m + 1
                    · have hjs : (j + 1 : Fin (2 * m + 1)).val = j.val + 1 := by rw [hmod, if_pos hjl]
                      by_cases hp : j.val % 2 = 0
                      · dsimp only [g]
                        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hp,
                            dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                        exact hS_complete _ (eS.symm _).2 _ (hQrem_in_Q' _ (eQrem.symm _).2)
                      · dsimp only [g]
                        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg hp,
                            dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                        exact (hS_complete _ (eS.symm _).2 _ (hQrem_in_Q' _ (eQrem.symm _).2)).symm
                    · have hjs : (j + 1 : Fin (2 * m + 1)).val = 0 := by rw [hmod, if_neg hjl]
                      have hp : j.val % 2 = 0 := by omega
                      dsimp only [g]
                      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hp, dif_pos hjs]
                      exact (hS_x0 _ (eS.symm _).2).symm
        · -- `z` has NO Blue neighbour in `Q.erase (f' istar)` -> since `z` misses `<= 1` vertex of `Q`, we MUST have `m = 2`!
          push Not at hzQ1
          have hm2_eq : m = 2 := by
            by_contra hne
            have hge2 : 2 ≤ (Q.erase (f' istar)).card := by omega
            obtain ⟨q1, hq1⟩ := Finset.card_pos.mp (by omega : 0 < (Q.erase (f' istar)).card)
            obtain ⟨q2, hq2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hq1]; omega : 0 < ((Q.erase (f' istar)).erase q1).card)
            have hq2 : q2 ∈ Q.erase (f' istar) := Finset.mem_of_mem_erase hq2'
            exact hmiss1 z hzW' q1 (Finset.mem_of_mem_erase hq1) q2 (Finset.mem_of_mem_erase hq2)
              (Finset.ne_of_mem_erase hq2').symm (hzQ1 q1 hq1) (hzQ1 q2 hq2)
          -- At `m = 2`, `Q = {f' istar, q1}`, `S = {y1}`, `z` misses `q1`, so `Rᶜ.Adj x0 z`, `Rᶜ.Adj q1 y1`, `Rᶜ.Adj x0 y1`!
          -- Blue `C_5`: `x0 - z - f' istar - q1 - y1 - x0`!
          obtain ⟨q1, hq1_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Q.erase (f' istar)).card)
          obtain ⟨y1, hy1S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          have hq1Q : q1 ∈ Q := Finset.mem_of_mem_erase hq1_mem
          have hq1_ne_star : q1 ≠ f' istar := Finset.ne_of_mem_erase hq1_mem
          obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hq1Q
          have hx0z : Rᶜ.Adj x0 z := (hmiss_props z hzW' i1 hi1 (hzQ1 (f' i1) hq1_mem)).1
          have hstar_q1 : Rᶜ.Adj (f' istar) (f' i1) := hQ_clique _ hqstarQ _ hq1Q hq1_ne_star.symm
          have hq1_y1 : Rᶜ.Adj (f' i1) y1 := (hS_complete y1 hy1S _ hq1_mem).symm
          have hy1_x0 : Rᶜ.Adj y1 x0 := (hS_x0 y1 hy1S).symm
          let g : Fin 5 → V := fun j =>
            if j.val = 0 then x0 else if j.val = 1 then z else if j.val = 2 then f' istar
            else if j.val = 3 then f' i1 else y1
          refine ⟨5, by omega, cycle_of_fin_adj (by omega) g ?_ ?_⟩
          · intro a b hab; fin_cases a <;> fin_cases b <;> dsimp [g] at hab ⊢
            all_goals try rfl
            all_goals try exact absurd hab hz_ne_x0.symm
            all_goals try exact absurd hab hz_ne_x0
            all_goals try exact absurd hab (hS_ne_x0 y1 hy1S).symm
            all_goals try exact absurd hab (hS_ne_x0 y1 hy1S)
            all_goals try exact absurd hab (hS_ne_z y1 hy1S).symm
            all_goals try exact absurd hab (hS_ne_z y1 hy1S)
            all_goals try exact absurd hab hq1_ne_star.symm
            all_goals try exact absurd hab hq1_ne_star
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hx0W (hab ▸ hqstarQ))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hx0W (hab.symm ▸ hqstarQ))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hx0W (hab ▸ hq1Q))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hx0W (hab.symm ▸ hq1Q))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hzW (hab ▸ hqstarQ))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hzW (hab.symm ▸ hqstarQ))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hzW (hab ▸ hq1Q))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj hzW (hab.symm ▸ hq1Q))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj (hS_in_W y1 hy1S) (hab ▸ hqstarQ))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj (hS_in_W y1 hy1S) (hab.symm ▸ hqstarQ))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj (hS_in_W y1 hy1S) (hab ▸ hq1Q))
            all_goals try exact False.elim (Finset.disjoint_left.mp hWQ_disj (hS_in_W y1 hy1S) (hab.symm ▸ hq1Q))
          · intro j; fin_cases j
            · exact hx0z
            · exact hz_star
            · exact hstar_q1
            · exact hq1_y1
            · exact hy1_x0
    · -- Subcase B: every `q ∈ Q` has `>= 2` Blue neighbours in `W'`!
      push Not at hsubA
      have hore : ∀ u ∈ W', ∀ q ∈ Q, ¬ Rᶜ.Adj u q →
          m + 1 ≤ (Q.filter (Rᶜ.Adj u)).card + (W'.filter (Rᶜ.Adj q)).card := by
        intro u hu q hq hno
        have hdu : m - 1 ≤ (Q.filter (Rᶜ.Adj u)).card := by
          have hsub : Q.erase q ⊆ Q.filter (Rᶜ.Adj u) := by
            intro q' hq'
            refine Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hq', ?_⟩
            by_contra hno'
            exact hmiss1 u hu q hq q' (Finset.mem_of_mem_erase hq') (Finset.ne_of_mem_erase hq').symm hno hno'
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hq, hQcard] at this
          exact this
        have hdq := hsubA q hq
        omega
      obtain ⟨a, b, hainj, hbinj, haW', hbQ, hab1, hab2⟩ :=
        bipartite_ore_hamiltonian Rᶜ W' Q hW'Q_disj hm2 hW'card hQcard hore
      by_cases hx0_W' : ∃ i0 : Fin m, Rᶜ.Adj x0 (a i0)
      · -- Insert `x0` between `a i0` and `b i0` -> Blue `C_{2*m + 1}`!
        obtain ⟨i0, hx0a⟩ := hx0_W'
        let a' : Fin m → V := fun k => a (i0 + k)
        let b' : Fin m → V := fun k => b (i0 + k)
        have ha'inj : Function.Injective a' := fun x y h => add_left_cancel (hainj h)
        have hb'inj : Function.Injective b' := fun x y h => add_left_cancel (hbinj h)
        -- `0: a' 0`, `1: x0`, `2: b' 0`, `3: a' 1`, `4: b' 1`, ..., `2*m - 1: a' (m - 1)`, `2*m: b' (m - 1)`!
        let g' : Fin (2 * m + 1) → V := fun j =>
          if j.val = 0 then a' ⟨0, by omega⟩
          else if j.val = 1 then x0
          else if j.val % 2 = 0 then b' ⟨(j.val - 2) / 2, by have := j.isLt; omega⟩
          else a' ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩
        have ha'_W' : ∀ k : Fin m, a' k ∈ W' := fun k => haW' (i0 + k)
        have hb'_Q : ∀ k : Fin m, b' k ∈ Q := fun k => hbQ (i0 + k)
        have ha'_ne_x0 : ∀ k : Fin m, a' k ≠ x0 := fun k => Finset.ne_of_mem_erase (ha'_W' k)
        have hb'_ne_x0 : ∀ k : Fin m, b' k ≠ x0 := fun k h =>
          Finset.disjoint_left.mp hWQ_disj hx0W (h ▸ hb'_Q k)
        refine ⟨2 * m + 1, le_rfl, cycle_of_fin_adj (by omega) g' ?_ ?_⟩
        · intro x y hxy
          have hx := x.isLt; have hy := y.isLt; dsimp only [g'] at hxy
          split_ifs at hxy with hx0 hy0 hy1 hyp hx1 hy1' hyp' hxp hyp''
          all_goals try exact Fin.ext (by omega)
          all_goals try exact absurd hxy (ha'_ne_x0 _)
          all_goals try exact absurd hxy.symm (ha'_ne_x0 _)
          all_goals try exact absurd hxy (hb'_ne_x0 _)
          all_goals try exact absurd hxy.symm (hb'_ne_x0 _)
          all_goals try exact False.elim (Finset.disjoint_left.mp hW'Q_disj (ha'_W' _) (hxy ▸ hb'_Q _))
          all_goals try exact False.elim (Finset.disjoint_left.mp hW'Q_disj (ha'_W' _) (hxy.symm ▸ hb'_Q _))
          all_goals try (have := congrArg Fin.val (ha'inj hxy); dsimp at this; exact Fin.ext (by omega))
          all_goals try (have := congrArg Fin.val (hb'inj hxy); dsimp at this; exact Fin.ext (by omega))
        · intro j
          have hj := j.isLt
          have hmod : (j + 1 : Fin (2 * m + 1)).val = if j.val + 1 < 2 * m + 1 then j.val + 1 else 0 := by
            simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : j.val + 1 = 2 * m + 1 := by omega
              rw [this, Nat.mod_self]
          by_cases hj0 : j.val = 0
          · have hjs : (j + 1 : Fin (2 * m + 1)).val = 1 := by rw [hmod, if_pos (by omega), hj0]
            dsimp only [g']; rw [if_pos hj0, if_neg (by omega), if_pos hjs]
            simpa [a'] using hx0a.symm
          · by_cases hj1 : j.val = 1
            · have hjs : (j + 1 : Fin (2 * m + 1)).val = 2 := by rw [hmod, if_pos (by omega), hj1]
              dsimp only [g']; rw [if_neg (by omega), if_pos hj1, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              exact hx0Q _ (hbQ _)
            · by_cases hjl : j.val + 1 < 2 * m + 1
              · have hjs : (j + 1 : Fin (2 * m + 1)).val = j.val + 1 := by rw [hmod, if_pos hjl]
                by_cases hp : j.val % 2 = 0
                · dsimp only [g']
                  rw [if_neg (by omega), if_neg (by omega), if_pos hp,
                      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                  have hstep := hab2 (i0 + ⟨(j.val - 2) / 2, by omega⟩)
                  have hidx : i0 + (⟨(j.val - 2) / 2, by omega⟩ : Fin m) + 1 = i0 + ⟨((j + 1).val - 1) / 2, by omega⟩ := by
                    rw [add_assoc]; congr 1; ext
                    simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), hjs]
                    rw [show (j.val - 2) / 2 + 1 = (j.val + 1 - 1) / 2 by omega, Nat.mod_eq_of_lt (by omega)]
                  simpa [a', b', hidx] using hstep
                · dsimp only [g']
                  rw [if_neg (by omega), if_neg (by omega), if_neg hp,
                      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                  have hidx : (⟨((j + 1).val - 2) / 2, by omega⟩ : Fin m) = ⟨(j.val - 1) / 2, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hidx]; exact hab1 _
              · have hjs : (j + 1 : Fin (2 * m + 1)).val = 0 := by rw [hmod, if_neg hjl]
                have hp : j.val % 2 = 0 := by omega
                dsimp only [g']; rw [if_neg (by omega), if_neg (by omega), if_pos hp, if_pos hjs]
                have hstep := hab2 (i0 + ⟨m - 1, by omega⟩)
                have h1 : (⟨(j.val - 2) / 2, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have h2 : i0 + (⟨m - 1, by omega⟩ : Fin m) + 1 = i0 + ⟨0, by omega⟩ := by
                  rw [add_assoc]; congr 1; ext
                  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m), show m - 1 + 1 = m by omega]
                simpa [a', b', h1, h2] using hstep
      · -- `x0` is Red-complete to `W'`! Then by `P3a` + `P3b`, EVERY `y ∈ W'` is Blue-complete to ALL of `C`!
        push Not at hx0_W'
        have hW'_blue_C : ∀ y ∈ W', ∀ i : Fin (2 * m), Rᶜ.Adj y (f' i) := by
          intro y hy i
          have hyW : y ∈ W := Finset.mem_of_mem_erase hy
          have hy_ne : y ≠ x0 := Finset.ne_of_mem_erase hy
          -- Find `k` such that `a k = y` (since `a` maps `Fin m` injectively into `W'` of size `m`!)
          have hR_x0y : R.Adj x0 y := by
            have hAimg : Finset.univ.image a = W' :=
              Finset.eq_of_subset_of_card_le (fun u hu => by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu; exact haW' k)
                (by rw [Finset.card_image_of_injective _ hainj, Finset.card_univ, Fintype.card_fin, hW'card])
            rw [← hAimg] at hy
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
            by_contra hno; exact hx0_W' k ⟨hy_ne.symm, hno⟩
          refine ⟨(hW_disj' y hyW i).symm, fun hRy => ?_⟩
          by_cases hp : i.val % 2 = 1
          · exact red_edge_gap1 (by omega) f' hf'inj hf'adj hnoR hy_ne.symm (hW_disj' x0 hx0W) (hW_disj' y hyW)
              (i - 1) ((hs (i - 1)).mpr (hprev_even i hp)) (by simpa using hRy) hR_x0y
          · -- `i` is even -> `i - 2` is even!
            have hprev2 : (i - 2 : Fin (2 * m)).val % 2 = 0 := by
              have hlt := i.isLt
              by_cases hi2 : 2 ≤ i.val
              · have h1 : (⟨i.val - 2, by omega⟩ : Fin (2 * m)) + 2 = i := by
                  ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < 2 * m),
                    show i.val - 2 + 2 = i.val by omega, Nat.mod_eq_of_lt hlt]
                rw [← eq_sub_of_add_eq h1]; dsimp; omega
              · have hi0 : i.val = 0 := by omega
                have h1 : (⟨2 * m - 2, by omega⟩ : Fin (2 * m)) + 2 = i := by
                  ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < 2 * m),
                    show 2 * m - 2 + 2 = 2 * m by omega, hi0]
                rw [← eq_sub_of_add_eq h1]; dsimp; omega
            exact red_edge_gap2 (by omega) f' hf'inj hf'adj hnoR hy_ne.symm (hW_disj' x0 hx0W) (hW_disj' y hyW)
              (i - 2) ((hs (i - 2)).mpr hprev2) (by simpa using hRy) hR_x0y
        -- Build explicit Blue `C_{2*m + 2}`:
        -- `0: x0`, `1: f' 1`, `2: a 0`, `3: f' 0`, `4: a 1`, `5: f' 2`, ..., `2*m - 1: f' (2*(m-2))`, `2*m: a (m-1)`, `2*m + 1: f' 3`!
        let g : Fin (2 * m + 2) → V := fun j =>
          if j.val = 0 then x0
          else if j.val = 1 then f' ⟨1, by omega⟩
          else if j.val = 2 * m + 1 then f' ⟨3, by omega⟩
          else if j.val % 2 = 0 then a ⟨(j.val - 2) / 2, by have := j.isLt; omega⟩
          else f' ⟨j.val - 3, by have := j.isLt; omega⟩
        have ha_in_W : ∀ k : Fin m, a k ∈ W := fun k => Finset.mem_of_mem_erase (haW' k)
        have ha_ne_x0 : ∀ k : Fin m, a k ≠ x0 := fun k => Finset.ne_of_mem_erase (haW' k)
        refine ⟨2 * m + 2, by omega, cycle_of_fin_adj (by omega) g ?_ ?_⟩
        · intro x y hxy
          have hx := x.isLt; have hy := y.isLt; dsimp only [g] at hxy
          split_ifs at hxy with hx0 hy0 hy1 hy2m1 hyp hx1 hy1' hy2m1' hyp' hx2m1 hy2m1'' hyp'' hxp hyp'''
          all_goals try exact Fin.ext (by omega)
          all_goals try exact absurd hxy (ha_ne_x0 _)
          all_goals try exact absurd hxy.symm (ha_ne_x0 _)
          all_goals try exact absurd hxy (hW_disj' x0 hx0W _)
          all_goals try exact absurd hxy.symm (hW_disj' x0 hx0W _)
          all_goals try exact absurd hxy (hW_disj' _ (ha_in_W _) _)
          all_goals try exact absurd hxy.symm (hW_disj' _ (ha_in_W _) _)
          all_goals try (have := congrArg Fin.val (hf'inj hxy); dsimp at this; exact Fin.ext (by omega))
          all_goals try (have := congrArg Fin.val (hainj hxy); dsimp at this; exact Fin.ext (by omega))
        · intro j
          have hj := j.isLt
          have hmod : (j + 1 : Fin (2 * m + 2)).val = if j.val + 1 < 2 * m + 2 then j.val + 1 else 0 := by
            simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 2)]
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : j.val + 1 = 2 * m + 2 := by omega
              rw [this, Nat.mod_self]
          by_cases hj0 : j.val = 0
          · have hjs : (j + 1 : Fin (2 * m + 2)).val = 1 := by rw [hmod, if_pos (by omega), hj0]
            dsimp only [g]; rw [if_pos hj0, if_neg (by omega), if_pos hjs]
            exact hx0Q _ (Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩)
          · by_cases hj1 : j.val = 1
            · have hjs : (j + 1 : Fin (2 * m + 2)).val = 2 := by rw [hmod, if_pos (by omega), hj1]
              dsimp only [g]; rw [if_neg (by omega), if_pos hj1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              exact (hW'_blue_C _ (haW' _) _).symm
            · by_cases hj2m1 : j.val = 2 * m + 1
              · have hjs : (j + 1 : Fin (2 * m + 2)).val = 0 := by rw [hmod, if_neg (by omega)]
                dsimp only [g]; rw [if_neg (by omega), if_neg (by omega), if_pos hj2m1, if_pos hjs]
                exact (hx0Q _ (Finset.mem_image.mpr ⟨⟨3, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩)).symm
              · by_cases hj2m : j.val = 2 * m
                · have hjs : (j + 1 : Fin (2 * m + 2)).val = 2 * m + 1 := by rw [hmod, if_pos (by omega), hj2m]
                  dsimp only [g]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
                    if_neg (by omega), if_neg (by omega), if_pos hjs]
                  exact hW'_blue_C _ (haW' _) _
                · have hjs : (j + 1 : Fin (2 * m + 2)).val = j.val + 1 := by rw [hmod, if_pos (by omega)]
                  by_cases hp : j.val % 2 = 0
                  · dsimp only [g]
                    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hp,
                        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                    exact hW'_blue_C _ (haW' _) _
                  · dsimp only [g]
                    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hp,
                        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                    exact (hW'_blue_C _ (haW' _) _).symm
  · -- No vertex of `W` has `d_R(x, C) = m` -> every `x ∈ W` has `d_B(x, C) >= m + 1` -> `bip_spanning_cycle`!
    push Not at hmax
    have h2d : Cset.card + 2 ≤ 2 * (m + 1) := by rw [hCcard]; omega
    let F : SimpleGraph V :=
      { Adj := fun u v => ((u ∈ W ∧ v ∈ Cset) ∨ (u ∈ Cset ∧ v ∈ W)) ∧ Rᶜ.Adj u v
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩), h2.symm⟩⟩
        loopless := ⟨fun u ⟨_, h2⟩ => Rᶜ.loopless.irrefl u h2⟩ }
    have hdeg : ∀ x ∈ W, m + 1 ≤ (Cset.filter (F.Adj x)).card := by
      intro x hx
      have hRx_le : 2 * (Finset.univ.filter (fun i : Fin (2 * m) => R.Adj x (f i))).card ≤ 2 * m :=
        no_consec_card_le (by omega) _ (fun i hi hi1 =>
          no_consec_red (by omega) f hfinj hfadj hnoR (hW_disj x hx) i
            (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi1).2)
      have hRx_ne := hmax x hx
      have hBx_card : (Finset.univ.filter (fun i : Fin (2 * m) => R.Adj x (f i))).card +
          (Finset.univ.filter (fun i : Fin (2 * m) => ¬ R.Adj x (f i))).card = 2 * m := by
        simpa using card_filter_add_not (Finset.univ : Finset (Fin (2 * m))) (fun i => R.Adj x (f i))
      have himg : (Finset.univ.filter (fun i : Fin (2 * m) => ¬ R.Adj x (f i))).image f = Cset.filter (F.Adj x) := by
        ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Cset, F]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i, rfl⟩, Or.inl ⟨hx, ⟨i, rfl⟩⟩, (hW_disj x hx i).symm, hi⟩
        · rintro ⟨⟨i, rfl⟩, _, _, hno⟩
          exact ⟨i, hno, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hfinj]; omega
    have hcycF := bip_spanning_cycle F W Cset hWC_disj (fun _ _ h => h.1) (by omega) (by rw [hCcard]; omega) (m + 1) hdeg h2d
    rw [hWcard] at hcycF
    exact ⟨2 * (m + 1), by omega, cycle_mono (by omega) (fun _ _ (h : F.Adj _ _) => h.2) hcycF⟩

end CoreExtension

/- ### Part 6: Base Cases and Strong Induction (`circumference_ramsey`) -/

section BaseCases

/-- Every nonempty finite acyclic graph has a vertex of degree at most `1`. -/
private lemma acyclic_exists_deg_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hne : 0 < Fintype.card V)
    (hacyc : ∀ c, 3 ≤ c → ¬ (cycleGraph c ⊑ F)) :
    ∃ v : V, F.degree v ≤ 1 := by
  classical
  let HasPath : ℕ → Prop := fun L =>
    ∃ g : Fin (L + 1) → V, Function.Injective g ∧ ∀ i : Fin L, F.Adj (g i.castSucc) (g i.succ)
  have hle : ∀ L, HasPath L → L < Fintype.card V := by
    intro L ⟨g, hginj, _⟩
    have := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_fin] at this; omega
  have hhas0 : HasPath 0 := by
    obtain ⟨v0⟩ := Fintype.card_pos_iff.mp hne
    exact ⟨fun _ => v0, fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega), fun i => Fin.elim0 i⟩
  let SP := (Finset.range (Fintype.card V)).filter HasPath
  have hSPne : SP.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hne, hhas0⟩⟩
  set L := SP.max' hSPne
  have hLmem : HasPath L := (Finset.mem_filter.mp (Finset.max'_mem SP hSPne)).2
  have hLmax : ∀ L', HasPath L' → L' ≤ L := fun L' hL' =>
    Finset.le_max' SP L' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle L' hL'), hL'⟩)
  obtain ⟨g, hginj, hgadj⟩ := hLmem
  refine ⟨g ⟨0, Nat.zero_lt_succ L⟩, ?_⟩
  by_cases hL0 : L = 0
  · -- No edges incident to `g 0` at all!
    have hnone : ∀ w : V, ¬ F.Adj (g ⟨0, Nat.zero_lt_succ L⟩) w := by
      intro w hw
      have hne_w : g ⟨0, Nat.zero_lt_succ L⟩ ≠ w := F.ne_of_adj hw
      let g' : Fin 2 → V := fun i => if i.val = 0 then g ⟨0, Nat.zero_lt_succ L⟩ else w
      have h1 : HasPath 1 := ⟨g', by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp only [g', Fin.val_zero, Fin.val_one, if_true, if_false, Nat.one_ne_zero] at hab
        · rfl
        · exact absurd hab hne_w
        · exact absurd hab.symm hne_w
        · rfl, fun i => by fin_cases i; exact hw⟩
      have := hLmax 1 h1; omega
    have hemp : F.neighborFinset (g ⟨0, Nat.zero_lt_succ L⟩) = ∅ := by
      ext w; simp only [Finset.notMem_empty, iff_false, SimpleGraph.mem_neighborFinset]; exact hnone w
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hemp]; simp
  · -- Every neighbour of `g 0` lies on `g`, and cannot be `g j` for `j >= 2` (else cycle of length `j + 1 >= 3`)!
    have hsub : F.neighborFinset (g ⟨0, Nat.zero_lt_succ L⟩) ⊆ {g ⟨1, by omega⟩} := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rw [Finset.mem_singleton]
      -- First, `w` must lie in `Im(g)` (otherwise prepend `w` to get a path of length `L + 1`)!
      have hon : ∃ j : Fin (L + 1), g j = w := by
        by_contra hnot; push Not at hnot
        let g' : Fin (L + 1 + 1) → V := fun k =>
          if hk : k.val = 0 then w else g ⟨k.val - 1, by have := k.isLt; omega⟩
        have h1 : HasPath (L + 1) := ⟨g', by
          intro a b hab; have ha := a.isLt; have hb := b.isLt; dsimp only [g'] at hab
          split_ifs at hab with ha0 hb0 hb0'
          · exact Fin.ext (by omega)
          · exact absurd hab.symm (hnot _)
          · exact absurd hab (hnot _)
          · have := congrArg Fin.val (hginj hab); dsimp at this; exact Fin.ext (by omega),
          by
            intro i; have hi := i.isLt; dsimp only [g']
            by_cases hi0 : i.val = 0
            · rw [dif_pos (by simp [hi0]), dif_neg (by simp [Fin.succ])]
              have : (⟨i.succ.val - 1, by omega⟩ : Fin (L + 1)) = ⟨0, Nat.zero_lt_succ L⟩ :=
                Fin.ext (by simp [Fin.succ, hi0])
              rw [this]; exact hw.symm
            · rw [dif_neg (by simp [hi0]), dif_neg (by simp [Fin.succ])]
              have h1e : (⟨i.castSucc.val - 1, by omega⟩ : Fin (L + 1)) = (⟨i.val - 1, by omega⟩ : Fin L).castSucc :=
                Fin.ext (by simp)
              have h2e : (⟨i.succ.val - 1, by omega⟩ : Fin (L + 1)) = (⟨i.val - 1, by omega⟩ : Fin L).succ :=
                Fin.ext (by simp [Fin.succ]; omega)
              rw [h1e, h2e]; exact hgadj ⟨i.val - 1, by omega⟩⟩
        have := hLmax (L + 1) h1; omega
      obtain ⟨j, rfl⟩ := hon
      have hj0 : j.val ≠ 0 := by
        intro h0; exact F.ne_of_adj hw (congrArg g (Fin.ext h0.symm))
      have hj1 : j.val = 1 := by
        by_contra hne1
        have hj2 : 2 ≤ j.val := by omega
        -- Cycle `(g 0, g 1, ..., g j)` of length `j.val + 1 >= 3`!
        let q : Fin (j.val + 1) → V := fun t => g ⟨t.val, by have := t.isLt; have := j.isLt; omega⟩
        apply hacyc (j.val + 1) (by omega)
        refine cycle_of_fin_adj (by omega) q ?_ ?_
        · intro a b hab; have := congrArg Fin.val (hginj hab); dsimp at this; exact Fin.ext this
        · intro t
          have ht := t.isLt
          have hmod : (t + 1 : Fin (j.val + 1)).val = if t.val + 1 < j.val + 1 then t.val + 1 else 0 := by
            simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < j.val + 1)]
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : t.val + 1 = j.val + 1 := by omega
              rw [this, Nat.mod_self]
          by_cases htl : t.val + 1 < j.val + 1
          · have hts : (t + 1 : Fin (j.val + 1)).val = t.val + 1 := by rw [hmod, if_pos htl]
            dsimp only [q]
            have h1e : (⟨t.val, by have := j.isLt; omega⟩ : Fin (L + 1)) = (⟨t.val, by have := j.isLt; omega⟩ : Fin L).castSucc := rfl
            have h2e : (⟨(t + 1).val, by have := j.isLt; omega⟩ : Fin (L + 1)) = (⟨t.val, by have := j.isLt; omega⟩ : Fin L).succ :=
              Fin.ext (by simp [Fin.succ, hts])
            rw [h1e, h2e]; exact hgadj ⟨t.val, by have := j.isLt; omega⟩
          · have hts : (t + 1 : Fin (j.val + 1)).val = 0 := by rw [hmod, if_neg htl]
            dsimp only [q]
            have h1e : (⟨t.val, by have := j.isLt; omega⟩ : Fin (L + 1)) = j := Fin.ext (by dsimp; omega)
            have h2e : (⟨(t + 1).val, by have := j.isLt; omega⟩ : Fin (L + 1)) = ⟨0, Nat.zero_lt_succ L⟩ :=
              Fin.ext (by dsimp; omega)
            rw [h1e, h2e]; exact hw.symm
      exact congrArg g (Fin.ext hj1)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Helper for `N = 5`: any acyclic graph `F` on `Fin 5` has a cycle of length `>= 4` in `Fᶜ`. -/
private lemma forest5_compl_cycle (F : SimpleGraph (Fin 5)) [DecidableRel F.Adj]
    (hacyc : ∀ c, 3 ≤ c → ¬ (cycleGraph c ⊑ F)) :
    ∃ c : ℕ, 4 ≤ c ∧ cycleGraph c ⊑ Fᶜ := by
  classical
  have hC4 : ∀ (u1 u2 u3 u4 : Fin 5), u1 ≠ u2 → u1 ≠ u3 → u1 ≠ u4 → u2 ≠ u3 → u2 ≠ u4 → u3 ≠ u4 →
      ¬ F.Adj u1 u2 → ¬ F.Adj u2 u3 → ¬ F.Adj u3 u4 → ¬ F.Adj u4 u1 → ∃ c, 4 ≤ c ∧ cycleGraph c ⊑ Fᶜ := by
    intro u1 u2 u3 u4 h12 h13 h14 h23 h24 h34 e12 e23 e34 e41
    let g : Fin 4 → Fin 5 := fun i => if i.val = 0 then u1 else if i.val = 1 then u2 else if i.val = 2 then u3 else u4
    refine ⟨4, le_rfl, cycle_of_fin_adj (by omega) g ?_ ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> dsimp [g] at hab ⊢
      all_goals try rfl
      all_goals try exact absurd hab h12
      all_goals try exact absurd hab.symm h12
      all_goals try exact absurd hab h13
      all_goals try exact absurd hab.symm h13
      all_goals try exact absurd hab h14
      all_goals try exact absurd hab.symm h14
      all_goals try exact absurd hab h23
      all_goals try exact absurd hab.symm h23
      all_goals try exact absurd hab h24
      all_goals try exact absurd hab.symm h24
      all_goals try exact absurd hab h34
      all_goals try exact absurd hab.symm h34
    · intro i; fin_cases i
      · exact ⟨h12, e12⟩
      · exact ⟨h23, e23⟩
      · exact ⟨h34, e34⟩
      · exact ⟨h14.symm, e41⟩
  have hC3_F : ∀ (a b c : Fin 5), F.Adj a b → F.Adj b c → F.Adj c a → False := by
    intro a b c hab hbc hca
    have h12 : a ≠ b := F.ne_of_adj hab
    have h23 : b ≠ c := F.ne_of_adj hbc
    have h31 : c ≠ a := F.ne_of_adj hca
    let g : Fin 3 → Fin 5 := fun i => if i.val = 0 then a else if i.val = 1 then b else c
    apply hacyc 3 le_rfl
    refine cycle_of_fin_adj le_rfl g ?_ ?_
    · intro x y hxy; fin_cases x <;> fin_cases y <;> dsimp [g] at hxy ⊢
      all_goals try rfl
      all_goals try exact absurd hxy h12
      all_goals try exact absurd hxy.symm h12
      all_goals try exact absurd hxy h23
      all_goals try exact absurd hxy.symm h23
      all_goals try exact absurd hxy h31
      all_goals try exact absurd hxy.symm h31
    · intro i; fin_cases i
      · exact hab
      · exact hbc
      · exact hca
  have hC4_F : ∀ (u1 u2 u3 u4 : Fin 5), u1 ≠ u2 → u1 ≠ u3 → u1 ≠ u4 → u2 ≠ u3 → u2 ≠ u4 → u3 ≠ u4 →
      F.Adj u1 u2 → F.Adj u2 u3 → F.Adj u3 u4 → F.Adj u4 u1 → False := by
    intro u1 u2 u3 u4 h12 h13 h14 h23 h24 h34 e12 e23 e34 e41
    let g : Fin 4 → Fin 5 := fun i => if i.val = 0 then u1 else if i.val = 1 then u2 else if i.val = 2 then u3 else u4
    apply hacyc 4 (by omega)
    refine cycle_of_fin_adj (by omega) g ?_ ?_
    · intro a b hab; fin_cases a <;> fin_cases b <;> dsimp [g] at hab ⊢
      all_goals try rfl
      all_goals try exact absurd hab h12
      all_goals try exact absurd hab.symm h12
      all_goals try exact absurd hab h13
      all_goals try exact absurd hab.symm h13
      all_goals try exact absurd hab h14
      all_goals try exact absurd hab.symm h14
      all_goals try exact absurd hab h23
      all_goals try exact absurd hab.symm h23
      all_goals try exact absurd hab h24
      all_goals try exact absurd hab.symm h24
      all_goals try exact absurd hab h34
      all_goals try exact absurd hab.symm h34
    · intro i; fin_cases i
      · exact e12
      · exact e23
      · exact e34
      · exact e41
  by_cases hdeg4 : ∃ u : Fin 5, F.degree u = 4
  · obtain ⟨u, hu⟩ := hdeg4
    have hall : ∀ x : Fin 5, x ≠ u → F.Adj u x := by
      intro x hxu
      have hsub : F.neighborFinset u ⊆ Finset.univ.erase u := fun w hw =>
        Finset.mem_erase.mpr ⟨(F.ne_of_adj ((SimpleGraph.mem_neighborFinset F u w).mp hw)).symm, Finset.mem_univ w⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hu, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, Fintype.card_fin])
      exact (SimpleGraph.mem_neighborFinset F u x).mp (heq.symm ▸ Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩)
    have e4 := (Finset.univ.erase u).equivFinOfCardEq (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin])
    refine ⟨4, le_rfl, cycle_of_fin_adj (by omega) (fun i => (e4.symm i).1)
      (Subtype.val_injective.comp e4.symm.injective) (fun i => ?_)⟩
    have hne : (e4.symm i).1 ≠ (e4.symm (i + 1)).1 := fun h => by
      have := e4.symm.injective (Subtype.ext h); fin_cases i <;> simp at this
    refine ⟨hne, fun hadj => hC3_F u (e4.symm i).1 (e4.symm (i + 1)).1
      (hall _ (Finset.ne_of_mem_erase (e4.symm i).2)) hadj (hall _ (Finset.ne_of_mem_erase (e4.symm (i + 1)).2)).symm⟩
  · by_cases hdeg3 : ∃ u : Fin 5, F.degree u = 3
    · obtain ⟨u, hu⟩ := hdeg3
      have hNcard : (F.neighborFinset u).card = 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hu]
      have e3 := (F.neighborFinset u).equivFinOfCardEq hNcard
      set a := (e3.symm 0).1
      set b := (e3.symm 1).1
      set c := (e3.symm 2).1
      have hua : F.Adj u a := (SimpleGraph.mem_neighborFinset F u a).mp (e3.symm 0).2
      have hub : F.Adj u b := (SimpleGraph.mem_neighborFinset F u b).mp (e3.symm 1).2
      have huc : F.Adj u c := (SimpleGraph.mem_neighborFinset F u c).mp (e3.symm 2).2
      have hab : a ≠ b := fun h => by have := e3.symm.injective (Subtype.ext h); simp at this
      have hac : a ≠ c := fun h => by have := e3.symm.injective (Subtype.ext h); simp at this
      have hbc : b ≠ c := fun h => by have := e3.symm.injective (Subtype.ext h); simp at this
      have hnab : ¬ F.Adj a b := fun h => hC3_F u a b hua h hub.symm
      have hnac : ¬ F.Adj a c := fun h => hC3_F u a c hua h huc.symm
      have hnbc : ¬ F.Adj b c := fun h => hC3_F u b c hub h huc.symm
      -- Pick the unique vertex `d ∉ insert u (F.neighborFinset u)`!
      have hex_d : (Finset.univ \ insert u (F.neighborFinset u)).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have hnotu : u ∉ F.neighborFinset u := fun h => F.loopless.irrefl u ((SimpleGraph.mem_neighborFinset F u u).mp h)
        rw [Finset.card_insert_of_notMem hnotu, hNcard]; omega
      obtain ⟨d, hd⟩ := hex_d
      have hd_not : d ∉ insert u (F.neighborFinset u) := (Finset.mem_sdiff.mp hd).2
      have hdu : d ≠ u := fun h => hd_not (by rw [h]; exact Finset.mem_insert_self u _)
      have hda : d ≠ a := fun h => hd_not (Finset.mem_insert_of_mem (h ▸ (e3.symm 0).2))
      have hdb : d ≠ b := fun h => hd_not (Finset.mem_insert_of_mem (h ▸ (e3.symm 1).2))
      have hdc : d ≠ c := fun h => hd_not (Finset.mem_insert_of_mem (h ▸ (e3.symm 2).2))
      have hau : a ≠ u := (F.ne_of_adj hua).symm
      have hbu : b ≠ u := (F.ne_of_adj hub).symm
      have hcu : c ≠ u := (F.ne_of_adj huc).symm
      -- `d` can be `F`-adjacent to AT MOST ONE of `{a, b, c}` (else `C_4` with `u`)!
      by_cases hdadja : F.Adj d a
      · have hndb : ¬ F.Adj d b := fun h =>
          hC4_F u a d b hau.symm hdu.symm hbu.symm hda.symm hab hdb hua hdadja.symm h hub.symm
        have hndc : ¬ F.Adj d c := fun h => hC4_F u a d c hau.symm hdu.symm hcu.symm hda.symm hac hdc hua hdadja.symm h huc.symm
        exact hC4 d b a c hdb hda hdc hab.symm hbc hac hndb (fun h => hnab h.symm) hnac (fun h => hndc h.symm)
      · by_cases hdadjb : F.Adj d b
        · have hndc : ¬ F.Adj d c := fun h => hC4_F u b d c hbu.symm hdu.symm hcu.symm hdb.symm hbc hdc hub hdadjb.symm h huc.symm
          exact hC4 d a b c hda hdb hdc hab hac hbc hdadja hnab hnbc (fun h => hndc h.symm)
        · exact hC4 d a c b hda hdc hdb hac hab hbc.symm hdadja hnac (fun h => hnbc h.symm) (fun h => hdadjb h.symm)
    · -- Every vertex has `F.degree u <= 2`!
      have hdeg_le2 : ∀ u : Fin 5, F.degree u ≤ 2 := by
        intro u
        have hle4 : F.degree u ≤ 4 := by
          have := F.degree_lt_card_verts u; simp at this; omega
        have hne4 : F.degree u ≠ 4 := fun h => hdeg4 ⟨u, h⟩
        have hne3 : F.degree u ≠ 3 := fun h => hdeg3 ⟨u, h⟩
        omega
      obtain ⟨v, hv_deg⟩ := acyclic_exists_deg_le_one F (by simp) hacyc
      -- On the remaining 4 vertices `V' = univ.erase v`, find a `P_4` in `Fᶜ`!
      have hV'card : (Finset.univ.erase v).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      -- Pick a vertex `a ∈ V'` with `F`-degree `<= 1` inside `V'`!
      let F' : SimpleGraph {x : Fin 5 // x ∈ Finset.univ.erase v} := F.induce (Finset.univ.erase v : Set (Fin 5))
      have hF'acyc : ∀ c, 3 ≤ c → ¬ (cycleGraph c ⊑ F') := fun c hc hcyc =>
        hacyc c hc (hcyc.elim (fun emb => ⟨(SimpleGraph.Embedding.induce _).toCopy.comp emb⟩))
      obtain ⟨⟨a, haV'⟩, ha_deg'⟩ := acyclic_exists_deg_le_one F' (by simp) hF'acyc
      have h3card : ((Finset.univ.erase v).erase a).card = 3 := by
        rw [Finset.card_erase_of_mem haV', hV'card]
      have e3 := ((Finset.univ.erase v).erase a).equivFinOfCardEq h3card
      set x := (e3.symm 0).1
      set y := (e3.symm 1).1
      set z := (e3.symm 2).1
      have hax : a ≠ x := (Finset.ne_of_mem_erase (e3.symm 0).2).symm
      have hay : a ≠ y := (Finset.ne_of_mem_erase (e3.symm 1).2).symm
      have haz : a ≠ z := (Finset.ne_of_mem_erase (e3.symm 2).2).symm
      have hxy : x ≠ y := fun h => by have := e3.symm.injective (Subtype.ext h); simp at this
      have hxz : x ≠ z := fun h => by have := e3.symm.injective (Subtype.ext h); simp at this
      have hyz : y ≠ z := fun h => by have := e3.symm.injective (Subtype.ext h); simp at this
      have hav : a ≠ v := Finset.ne_of_mem_erase haV'
      have hxv : x ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (e3.symm 0).2)
      have hyv : y ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (e3.symm 1).2)
      have hzv : z ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (e3.symm 2).2)
      -- Helper: given a `P_4` `(p0, p1, p2, p3)` in `Fᶜ` on `Finset.univ.erase v`, close with `v` to `C_4` or `C_5`!
      have hclose_P4 : ∀ (p0 p1 p2 p3 : Fin 5),
          p0 ≠ v → p1 ≠ v → p2 ≠ v → p3 ≠ v →
          p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
          ¬ F.Adj p0 p1 → ¬ F.Adj p1 p2 → ¬ F.Adj p2 p3 →
          ∃ c, 4 ≤ c ∧ cycleGraph c ⊑ Fᶜ := by
        intro p0 p1 p2 p3 hv0 hv1 hv2 hv3 h01 h02 h03 h12 h13 h23 e01 e12 e23
        -- `v` has `F.degree v <= 1`, so `v` is `F`-adjacent to AT MOST ONE of `{p0, p1, p2, p3}`!
        have hatmost1 : ∀ u1 u2 : Fin 5, u1 ≠ u2 → F.Adj v u1 → F.Adj v u2 → False := by
          intro u1 u2 h12' h1 h2
          have hsub : ({u1, u2} : Finset (Fin 5)) ⊆ F.neighborFinset v := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact (SimpleGraph.mem_neighborFinset F v w).mpr h1
            · rw [Finset.mem_singleton.mp hw']; exact (SimpleGraph.mem_neighborFinset F v u2).mpr h2
          have := Finset.card_le_card hsub
          rw [Finset.card_pair h12', SimpleGraph.card_neighborFinset_eq_degree] at this; omega
        by_cases hvp0 : F.Adj v p0
        · exact hC4 v p1 p2 p3 hv1.symm hv2.symm hv3.symm h12 h13 h23
            (fun h => hatmost1 p0 p1 h01 hvp0 h) e12 e23 (fun h => hatmost1 p0 p3 h03 hvp0 h.symm)
        · by_cases hvp3 : F.Adj v p3
          · exact hC4 v p0 p1 p2 hv0.symm hv1.symm hv2.symm h01 h02 h12
              hvp0 e01 e12 (fun h => hatmost1 p3 p2 h23.symm hvp3 h.symm)
          · -- `v` is `Fᶜ`-adjacent to both `p0` and `p3` -> Blue `C_5`!
            let g : Fin 5 → Fin 5 := fun i =>
              if i.val = 0 then v else if i.val = 1 then p0 else if i.val = 2 then p1 else if i.val = 3 then p2 else p3
            refine ⟨5, by omega, cycle_of_fin_adj (by omega) g ?_ ?_⟩
            · intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [g] at hij ⊢
              all_goals try rfl
              all_goals try exact absurd hij hv0.symm
              all_goals try exact absurd hij hv0
              all_goals try exact absurd hij hv1.symm
              all_goals try exact absurd hij hv1
              all_goals try exact absurd hij hv2.symm
              all_goals try exact absurd hij hv2
              all_goals try exact absurd hij hv3.symm
              all_goals try exact absurd hij hv3
              all_goals try exact absurd hij h01
              all_goals try exact absurd hij h01.symm
              all_goals try exact absurd hij h02
              all_goals try exact absurd hij h02.symm
              all_goals try exact absurd hij h03
              all_goals try exact absurd hij h03.symm
              all_goals try exact absurd hij h12
              all_goals try exact absurd hij h12.symm
              all_goals try exact absurd hij h13
              all_goals try exact absurd hij h13.symm
              all_goals try exact absurd hij h23
              all_goals try exact absurd hij h23.symm
            · intro i; fin_cases i
              · exact ⟨hv0.symm, hvp0⟩
              · exact ⟨h01, e01⟩
              · exact ⟨h12, e12⟩
              · exact ⟨h23, e23⟩
              · exact ⟨hv3, fun h => hvp3 h.symm⟩
      -- Helper: if `F`-degree of `a` inside `{x, y, z}` is `<= 1`, find a `P_4` in `Fᶜ` on `{a, x, y, z}`!
      have ha_atmost1 : ∀ u1 u2 : Fin 5, u1 ≠ u2 →
          u1 ∈ Finset.univ.erase v → u2 ∈ Finset.univ.erase v → F.Adj a u1 → F.Adj a u2 → False := by
        intro u1 u2 h12 hu1 hu2 h1 h2
        have hsub : ({⟨u1, hu1⟩, ⟨u2, hu2⟩} : Finset {w : Fin 5 // w ∈ Finset.univ.erase v}) ⊆ F'.neighborFinset ⟨a, haV'⟩ := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact (SimpleGraph.mem_neighborFinset F' ⟨a, haV'⟩ ⟨u1, hu1⟩).mpr h1
          · rw [Finset.mem_singleton.mp hw']; exact (SimpleGraph.mem_neighborFinset F' ⟨a, haV'⟩ ⟨u2, hu2⟩).mpr h2
        have := Finset.card_le_card hsub
        rw [Finset.card_pair (fun h => h12 (congrArg Subtype.val h)), SimpleGraph.card_neighborFinset_eq_degree] at this; omega
      have hP4_from_a : ∀ (p q r : Fin 5),
          p ≠ v → q ≠ v → r ≠ v →
          a ≠ p → a ≠ q → a ≠ r → p ≠ q → p ≠ r → q ≠ r →
          ¬ F.Adj a p → ¬ F.Adj a q →
          ∃ c, 4 ≤ c ∧ cycleGraph c ⊑ Fᶜ := by
        intro p q r hpv hqv hrv hap haq har hpq hpr hqr hnap hnaq
        by_cases hnar : F.Adj a r
        · -- `F.Adj a r`, and `F.degree r <= 2`, so `r` has at most 1 `F`-neighbour in `{p, q}`!
          have hr_atmost1 : ¬ (F.Adj r p ∧ F.Adj r q) := by
            rintro ⟨hrp, hrq⟩
            have hsub : ({a, p, q} : Finset (Fin 5)) ⊆ F.neighborFinset r := by
              intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw1
              · exact (SimpleGraph.mem_neighborFinset F r w).mpr hnar.symm
              · rcases Finset.mem_insert.mp hw1 with rfl | hw2
                · exact (SimpleGraph.mem_neighborFinset F r w).mpr hrp
                · rw [Finset.mem_singleton.mp hw2]; exact (SimpleGraph.mem_neighborFinset F r q).mpr hrq
            have h3 : ({a, p, q} : Finset (Fin 5)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hap, haq]), Finset.card_pair hpq]
            have := Finset.card_le_card hsub
            rw [h3, SimpleGraph.card_neighborFinset_eq_degree] at this
            have := hdeg_le2 r; omega
          by_cases hpqF : F.Adj p q
          · -- `F.Adj p q`: if `F.Adj r p` then `¬ F.Adj r q`, and `q - a - p - r`? No, `p - a - q - r`!
            by_cases hrp : F.Adj r p
            · have hnrq : ¬ F.Adj r q := fun h => hr_atmost1 ⟨hrp, h⟩
              exact hclose_P4 p a q r hpv hav hqv hrv hap.symm hpq hpr haq har hqr (fun h => hnap h.symm) hnaq (fun h => hnrq h.symm)
            · exact hclose_P4 q a p r hqv hav hpv hrv haq.symm hpq.symm hqr hap har hpr (fun h => hnaq h.symm) hnap (fun h => hrp h.symm)
          · -- `¬ F.Adj p q`: either `¬ F.Adj r p` (`r - p - q - a`) or `¬ F.Adj r q` (`r - q - p - a`)!
            by_cases hrp : F.Adj r p
            · have hnrq : ¬ F.Adj r q := fun h => hr_atmost1 ⟨hrp, h⟩
              exact hclose_P4 r q p a hrv hqv hpv hav hqr.symm hpr.symm har.symm hpq.symm haq.symm hap.symm hnrq (fun h => hpqF h.symm) (fun h => hnap h.symm)
            · exact hclose_P4 r p q a hrv hpv hqv hav hpr.symm hqr.symm har.symm hpq hap.symm haq.symm hrp hpqF (fun h => hnaq h.symm)
        · -- `a` is `Fᶜ`-complete to `{p, q, r}`! Since `{p, q, r}` has no `F`-triangle, some pair is `Fᶜ`-adjacent!
          by_cases hpqF : F.Adj p q
          · by_cases hprF : F.Adj p r
            · have hqrF : ¬ F.Adj q r := fun h => hC3_F p q r hpqF h hprF.symm
              exact hclose_P4 p a q r hpv hav hqv hrv hap.symm hpq hpr haq har hqr (fun h => hnap h.symm) hnaq hqrF
            · exact hclose_P4 q a p r hqv hav hpv hrv haq.symm hpq.symm hqr hap har hpr (fun h => hnaq h.symm) hnap hprF
          · exact hclose_P4 r a p q hrv hav hpv hqv har.symm hpr.symm hqr.symm hap haq hpq (fun h => hnar h.symm) hnap hpqF
      -- Apply `hP4_from_a` to `{x, y, z}` using `ha_atmost1`!
      by_cases haxF : F.Adj a x
      · exact hP4_from_a y z x hyv hzv hxv hay haz hax hyz hxy.symm hxz.symm
          (fun h => ha_atmost1 x y hxy (Finset.mem_of_mem_erase (e3.symm 0).2) (Finset.mem_of_mem_erase (e3.symm 1).2) haxF h)
          (fun h => ha_atmost1 x z hxz (Finset.mem_of_mem_erase (e3.symm 0).2) (Finset.mem_of_mem_erase (e3.symm 2).2) haxF h)
      · by_cases hayF : F.Adj a y
        · exact hP4_from_a x z y hxv hzv hyv hax haz hay hxz hxy hyz.symm haxF
            (fun h => ha_atmost1 y z hyz (Finset.mem_of_mem_erase (e3.symm 1).2) (Finset.mem_of_mem_erase (e3.symm 2).2) hayF h)
        · exact hP4_from_a x y z hxv hyv hzv hax hay haz hxy hxz hyz haxF hayF

/-- Base Case 1 (`s = 3`): for every `N >= 5` and every acyclic graph `F` on `Fin N`,
`Fᶜ` contains a cycle of length at least `N - 1`. -/
private theorem forest_compl_long_cycle :
    ∀ N : ℕ, 5 ≤ N → ∀ (F : SimpleGraph (Fin N)) [DecidableRel F.Adj],
      (∀ c, 3 ≤ c → ¬ (cycleGraph c ⊑ F)) →
      ∃ c : ℕ, N - 1 ≤ c ∧ cycleGraph c ⊑ Fᶜ := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro hN5 F _ hacyc
    by_cases h5 : N + 1 = 5
    · have hN4 : N = 4 := by omega
      subst hN4
      exact forest5_compl_cycle F hacyc
    · have hN_ge5 : 5 ≤ N := by omega
      obtain ⟨v, hv_deg⟩ := acyclic_exists_deg_le_one F (by simp) hacyc
      -- Equiv `Fin N ≃ {u : Fin (N + 1) // u ≠ v}`
      have hcard_er : (Finset.univ.erase v).card = N := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]; omega
      have eN := (Finset.univ.erase v).equivFinOfCardEq hcard_er
      let emb : Fin N → Fin (N + 1) := fun i => (eN.symm i).1
      have hemb_inj : Function.Injective emb := Subtype.val_injective.comp eN.symm.injective
      have hemb_ne : ∀ i : Fin N, emb i ≠ v := fun i => Finset.ne_of_mem_erase (eN.symm i).2
      let F' : SimpleGraph (Fin N) := F.comap emb
      have hF'acyc : ∀ c, 3 ≤ c → ¬ (cycleGraph c ⊑ F') := by
        intro c hc hcyc
        have : NeZero c := ⟨by omega⟩
        obtain ⟨f, hfinj, hfadj⟩ := fin_of_cycle hc hcyc
        exact hacyc c hc (cycle_of_fin_adj hc (emb ∘ f) (hemb_inj.comp hfinj) hfadj)
      obtain ⟨L, hLge, hcyc'⟩ := ih hN_ge5 F' hF'acyc
      have hL4 : 4 ≤ L := by omega
      have : NeZero L := ⟨by omega⟩
      obtain ⟨f0, hf0inj, hf0adj⟩ := fin_of_cycle (by omega) hcyc'
      let f : Fin L → Fin (N + 1) := emb ∘ f0
      have hfinj : Function.Injective f := hemb_inj.comp hf0inj
      have hf_ne_v : ∀ i : Fin L, f i ≠ v := fun i => hemb_ne (f0 i)
      have hfadj : ∀ i : Fin L, Fᶜ.Adj (f i) (f (i + 1)) := by
        intro i
        have h := hf0adj i
        exact ⟨fun heq => h.1 (hemb_inj heq), h.2⟩
      -- Since `F.degree v <= 1`, there is an index `j : Fin L` with `¬ F.Adj v (f j)` and `¬ F.Adj v (f (j + 1))`!
      have hex_j : ∃ j : Fin L, ¬ F.Adj v (f j) ∧ ¬ F.Adj v (f (j + 1)) := by
        by_cases hbad : ∃ i0 : Fin L, F.Adj v (f i0)
        · obtain ⟨i0, hi0⟩ := hbad
          refine ⟨i0 + 1, ?_, ?_⟩
          · intro h1
            have hne : f i0 ≠ f (i0 + 1) := fun h => by
              have := hfinj h
              have h01 : (1 : Fin L) = 0 := by have := congrArg (fun x => x - i0) this; simpa using this.symm
              have hv := congrArg Fin.val h01; simp [Nat.mod_eq_of_lt (by omega : 1 < L)] at hv
            have hsub : ({f i0, f (i0 + 1)} : Finset (Fin (N + 1))) ⊆ F.neighborFinset v := by
              intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact (SimpleGraph.mem_neighborFinset F v (f i0)).mpr hi0
              · rw [Finset.mem_singleton.mp hw']; exact (SimpleGraph.mem_neighborFinset F v (f (i0 + 1))).mpr h1
            have := Finset.card_le_card hsub
            rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at this; omega
          · intro h2
            have hne : f i0 ≠ f (i0 + 1 + 1) := fun h => by
              have := hfinj h
              have h02 : (1 : Fin L) + 1 = 0 := by
                have := congrArg (fun x => x - i0) this; simpa [add_assoc] using this.symm
              have hv := congrArg Fin.val h02
              simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < L)] at hv
              rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < L)] at hv; omega
            have hsub : ({f i0, f (i0 + 1 + 1)} : Finset (Fin (N + 1))) ⊆ F.neighborFinset v := by
              intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact (SimpleGraph.mem_neighborFinset F v (f i0)).mpr hi0
              · rw [Finset.mem_singleton.mp hw']; exact (SimpleGraph.mem_neighborFinset F v (f (i0 + 1 + 1))).mpr h2
            have := Finset.card_le_card hsub
            rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at this; omega
        · push Not at hbad
          exact ⟨0, hbad 0, by simpa using hbad 1⟩
      obtain ⟨j, hj0, hj1⟩ := hex_j
      -- Insert `v` between `f j` and `f (j + 1)` -> cycle of length `L + 1 >= N` in `Fᶜ`!
      let f' : Fin L → Fin (N + 1) := fun t => f (j + t)
      have hf'inj := (cycle_shift (by omega) f hfinj hfadj j).1
      have hf'adj := (cycle_shift (by omega) f hfinj hfadj j).2
      have hf'_ne_v : ∀ t : Fin L, f' t ≠ v := fun t => hf_ne_v (j + t)
      have hv0 : Fᶜ.Adj v (f' ⟨0, by omega⟩) := ⟨(hf'_ne_v _).symm, by simpa [f'] using hj0⟩
      have hv1 : Fᶜ.Adj v (f' ⟨1, by omega⟩) := by
        have h1 : (⟨1, by omega⟩ : Fin L) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < L)])
        exact ⟨(hf'_ne_v _).symm, by simpa [f', h1] using hj1⟩
      let g : Fin (L + 1) → Fin (N + 1) := fun t =>
        if t.val = 0 then f' ⟨0, by omega⟩
        else if t.val = 1 then v
        else f' ⟨t.val - 1, by have := t.isLt; omega⟩
      refine ⟨L + 1, by omega, cycle_of_fin_adj (by omega) g ?_ ?_⟩
      · intro a b hab
        have ha := a.isLt; have hb := b.isLt; dsimp only [g] at hab
        split_ifs at hab with ha0 hb0 hb1 ha1 hb1'
        all_goals try exact Fin.ext (by omega)
        all_goals try exact absurd hab (hf'_ne_v _)
        all_goals try exact absurd hab.symm (hf'_ne_v _)
        all_goals (have := congrArg Fin.val (hf'inj hab); dsimp at this; exact Fin.ext (by omega))
      · intro t
        have ht := t.isLt
        have hmod : (t + 1 : Fin (L + 1)).val = if t.val + 1 < L + 1 then t.val + 1 else 0 := by
          simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L + 1)]
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · have : t.val + 1 = L + 1 := by omega
            rw [this, Nat.mod_self]
        by_cases ht0 : t.val = 0
        · have hts : (t + 1 : Fin (L + 1)).val = 1 := by rw [hmod, if_pos (by omega), ht0]
          dsimp only [g]; rw [if_pos ht0, if_neg (by omega), if_pos hts]; exact hv0.symm
        · by_cases ht1 : t.val = 1
          · have hts : (t + 1 : Fin (L + 1)).val = 2 := by rw [hmod, if_pos (by omega), ht1]
            dsimp only [g]; rw [if_neg (by omega), if_pos ht1, if_neg (by omega), if_neg (by omega)]
            have : (⟨(t + 1).val - 1, by omega⟩ : Fin L) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this]; exact hv1
          · by_cases htl : t.val + 1 < L + 1
            · have hts : (t + 1 : Fin (L + 1)).val = t.val + 1 := by rw [hmod, if_pos htl]
              dsimp only [g]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              have hstep := hf'adj ⟨t.val - 1, by omega⟩
              have hidx : (⟨t.val - 1, by omega⟩ + 1 : Fin L) = ⟨(t + 1).val - 1, by omega⟩ := by
                ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L), hts]
                rw [show t.val - 1 + 1 = t.val + 1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
              rwa [hidx] at hstep
            · have hts : (t + 1 : Fin (L + 1)).val = 0 := by rw [hmod, if_neg htl]
              dsimp only [g]; rw [if_neg (by omega), if_neg (by omega), if_pos hts]
              have hstep := hf'adj ⟨L - 1, by omega⟩
              have h1e : (⟨t.val - 1, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have h2e : (⟨L - 1, by omega⟩ + 1 : Fin L) = ⟨0, by omega⟩ := by
                ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), show L - 1 + 1 = L by omega]
              rw [h1e, ← h2e]; exact hstep

/-- `R(C_{>= 4}, C_{>= 4}) <= 6`: every 2-colouring of `K_6` has a monochromatic cycle of length `>= 4`. -/
private theorem ramsey_4_4_six (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] :
    (∃ c, 4 ≤ c ∧ cycleGraph c ⊑ G) ∨ (∃ c, 4 ≤ c ∧ cycleGraph c ⊑ Gᶜ) := by
  classical
  -- First, by `forest_compl_long_cycle` on `Fin 6`, if `G` or `Gᶜ` is acyclic we immediately get `C_{>= 5}`!
  by_cases hG3 : ∃ c, 3 ≤ c ∧ cycleGraph c ⊑ G
  · obtain ⟨c, hc3, hcyc⟩ := hG3
    by_cases hc4 : 4 ≤ c
    · exact Or.inl ⟨c, hc4, hcyc⟩
    · have hc_eq : c = 3 := by omega
      subst hc_eq
      obtain ⟨f, hfinj, hfadj⟩ := fin_of_cycle le_rfl hcyc
      set a := f 0
      set b := f 1
      set c0 := f 2
      have hab : G.Adj a b := hfadj 0
      have hbc : G.Adj b c0 := hfadj 1
      have hca : G.Adj c0 a := hfadj 2
      have hne_ab : a ≠ b := G.ne_of_adj hab
      have hne_bc : b ≠ c0 := G.ne_of_adj hbc
      have hne_ca : c0 ≠ a := G.ne_of_adj hca
      let T : Finset (Fin 6) := {a, b, c0}
      have hTcard : T.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ca.symm]), Finset.card_pair hne_bc]
      let W : Finset (Fin 6) := Finset.univ \ T
      have hWcard : W.card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hTcard]
      have eW := W.equivFinOfCardEq hWcard
      set d := (eW.symm 0).1
      set e := (eW.symm 1).1
      set f1 := (eW.symm 2).1
      have hde : d ≠ e := fun h => by have := eW.symm.injective (Subtype.ext h); simp at this
      have hdf : d ≠ f1 := fun h => by have := eW.symm.injective (Subtype.ext h); simp at this
      have hef : e ≠ f1 := fun h => by have := eW.symm.injective (Subtype.ext h); simp at this
      have hWnotT : ∀ w ∈ W, w ≠ a ∧ w ≠ b ∧ w ≠ c0 := by
        intro w hw
        have hnot := (Finset.mem_sdiff.mp hw).2
        simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact ⟨hnot.1, hnot.2.1, hnot.2.2⟩
      have hdT := hWnotT d (eW.symm 0).2
      have heT := hWnotT e (eW.symm 1).2
      have hfT := hWnotT f1 (eW.symm 2).2
      have mkC4 : ∀ (H : SimpleGraph (Fin 6)) (u1 u2 u3 u4 : Fin 6),
          u1 ≠ u2 → u1 ≠ u3 → u1 ≠ u4 → u2 ≠ u3 → u2 ≠ u4 → u3 ≠ u4 →
          H.Adj u1 u2 → H.Adj u2 u3 → H.Adj u3 u4 → H.Adj u4 u1 → cycleGraph 4 ⊑ H := by
        intro H u1 u2 u3 u4 h12 h13 h14 h23 h24 h34 e12 e23 e34 e41
        let g : Fin 4 → Fin 6 := fun i => if i.val = 0 then u1 else if i.val = 1 then u2 else if i.val = 2 then u3 else u4
        refine cycle_of_fin_adj (by omega) g ?_ ?_
        · intro x y hxy; fin_cases x <;> fin_cases y <;> dsimp [g] at hxy ⊢
          all_goals try rfl
          all_goals try exact absurd hxy h12
          all_goals try exact absurd hxy.symm h12
          all_goals try exact absurd hxy h13
          all_goals try exact absurd hxy.symm h13
          all_goals try exact absurd hxy h14
          all_goals try exact absurd hxy.symm h14
          all_goals try exact absurd hxy h23
          all_goals try exact absurd hxy.symm h23
          all_goals try exact absurd hxy h24
          all_goals try exact absurd hxy.symm h24
          all_goals try exact absurd hxy h34
          all_goals try exact absurd hxy.symm h34
        · intro i; fin_cases i
          · exact e12
          · exact e23
          · exact e34
          · exact e41
      by_contra hno
      have hnoR4 : ¬ (cycleGraph 4 ⊑ G) := fun h => hno (Or.inl ⟨4, le_rfl, h⟩)
      have hnoB4 : ¬ (cycleGraph 4 ⊑ Gᶜ) := fun h => hno (Or.inr ⟨4, le_rfl, h⟩)
      -- No vertex of `W` can have 2 Red neighbours in `T` (else Red `C_4`)!
      have hW_atmost1 : ∀ w ∈ W, ∀ u1 ∈ T, ∀ u2 ∈ T, u1 ≠ u2 → G.Adj w u1 → G.Adj w u2 → False := by
        intro w hw u1 hu1 u2 hu2 h12 hw1 hw2
        have hwT := hWnotT w hw
        -- The third vertex `u3 ∈ T \ {u1, u2}` is Red-adjacent to both `u1` and `u2`!
        obtain ⟨u3, hu3⟩ := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset (by intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'; exact hu1; rw [Finset.mem_singleton.mp hz']; exact hu2),
              hTcard, Finset.card_pair h12]; omega : 0 < (T \ {u1, u2}).card)
        have hu3T : u3 ∈ T := (Finset.mem_sdiff.mp hu3).1
        have hu3ne : u3 ≠ u1 ∧ u3 ≠ u2 := by
          have := (Finset.mem_sdiff.mp hu3).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
        have hTadj : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → G.Adj p q := by
          intro p hp q hq hpq
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          all_goals try exact absurd rfl hpq
          · exact hab
          · exact hca.symm
          · exact hab.symm
          · exact hbc
          · exact hca
          · exact hbc.symm
        have hwu1 : w ≠ u1 := G.ne_of_adj hw1
        have hwu2 : w ≠ u2 := G.ne_of_adj hw2
        have hwu3 : w ≠ u3 := by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu3T
          rcases hu3T with rfl | rfl | rfl
          · exact hwT.1
          · exact hwT.2.1
          · exact hwT.2.2
        exact hnoR4 (mkC4 G w u1 u3 u2 hwu1 hwu3 hwu2 hu3ne.1.symm h12 hu3ne.2
          hw1 (hTadj u1 hu1 u3 hu3T hu3ne.1.symm) (hTadj u3 hu3T u2 hu2 hu3ne.2) hw2.symm)
      -- No two distinct `w1, w2 ∈ W` can share 2 Blue neighbours in `T` (else Blue `C_4`)!
      have hW_no2B : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ u1 ∈ T, ∀ u2 ∈ T, u1 ≠ u2 →
          ¬ G.Adj w1 u1 → ¬ G.Adj w1 u2 → ¬ G.Adj w2 u1 → ¬ G.Adj w2 u2 → False := by
        intro w1 hw1 w2 hw2 h12 u1 hu1 u2 hu2 hu12 h11 h12' h21 h22
        have hne_wu : ∀ w ∈ W, ∀ u ∈ T, w ≠ u := fun w hw u hu => by
          have := hWnotT w hw
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact this.1
          · exact this.2.1
          · exact this.2.2
        exact hnoB4 (mkC4 Gᶜ w1 u1 w2 u2 (hne_wu w1 hw1 u1 hu1) h12 (hne_wu w1 hw1 u2 hu2)
          (hne_wu w2 hw2 u1 hu1).symm hu12 (hne_wu w2 hw2 u2 hu2)
          ⟨hne_wu w1 hw1 u1 hu1, h11⟩ ⟨(hne_wu w2 hw2 u1 hu1).symm, fun h => h21 h.symm⟩
          ⟨hne_wu w2 hw2 u2 hu2, h22⟩ ⟨(hne_wu w1 hw1 u2 hu2).symm, fun h => h12' h.symm⟩)
      -- Each of `d, e, f1` has AT MOST 1 Red neighbour in `T`, so AT LEAST 2 Blue neighbours in `T`.
      -- Since no two share 2 Blue neighbours in `T`, each has EXACTLY 1 Red neighbour in `T`, and all 3 are DISTINCT!
      have hex_red : ∀ w ∈ W, ∃ u ∈ T, G.Adj w u := by
        intro w hw
        by_contra hnone; push Not at hnone
        obtain ⟨w', hw'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw, hWcard]; omega : 0 < (W.erase w).card)
        have hw'W : w' ∈ W := Finset.mem_of_mem_erase hw'
        have hww' : w ≠ w' := (Finset.ne_of_mem_erase hw').symm
        -- `w'` has `>= 2` Blue neighbours in `T`, and `w` is Blue to ALL of `T` -> contradict `hW_no2B`!
        have hNBcard : 2 ≤ (T.filter (fun u => ¬ G.Adj w' u)).card := by
          have hNRcard : (T.filter (fun u => G.Adj w' u)).card ≤ 1 := by
            by_contra hgt
            obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (T.filter (fun u => G.Adj w' u)).card)
            obtain ⟨u2, hu2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu1]; omega : 0 < ((T.filter (fun u => G.Adj w' u)).erase u1).card)
            have hu2 := Finset.mem_of_mem_erase hu2'
            exact hW_atmost1 w' hw'W u1 (Finset.mem_filter.mp hu1).1 u2 (Finset.mem_filter.mp hu2).1
              (Finset.ne_of_mem_erase hu2').symm (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
          have := card_filter_add_not T (fun u => G.Adj w' u)
          omega
        obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (T.filter (fun u => ¬ G.Adj w' u)).card)
        obtain ⟨u2, hu2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu1]; omega : 0 < ((T.filter (fun u => ¬ G.Adj w' u)).erase u1).card)
        have hu2 := Finset.mem_of_mem_erase hu2'
        exact hW_no2B w hw w' hw'W hww' u1 (Finset.mem_filter.mp hu1).1 u2 (Finset.mem_filter.mp hu2).1
          (Finset.ne_of_mem_erase hu2').symm (hnone u1 (Finset.mem_filter.mp hu1).1) (hnone u2 (Finset.mem_filter.mp hu2).1)
          (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
      obtain ⟨ud, hudT, hdu_adj⟩ := hex_red d (eW.symm 0).2
      obtain ⟨ue, hueT, heu_adj⟩ := hex_red e (eW.symm 1).2
      obtain ⟨uf, hufT, hfu_adj⟩ := hex_red f1 (eW.symm 2).2
      -- Distinctness of `ud, ue, uf`: if two were equal (say `ud = ue`), then `d` and `e` are BOTH Blue to `T \ {ud}` (size 2)!
      have huniq_T : ∀ (w1 w2 : Fin 6), w1 ∈ W → w2 ∈ W → w1 ≠ w2 →
          ∀ u ∈ T, G.Adj w1 u → G.Adj w2 u → False := by
        intro w1 w2 hw1 hw2 h12 u hu h1 h2
        have hcard2 : (T.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, hTcard]
        obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase u).card)
        obtain ⟨u2, hu2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu1, hcard2]; omega : 0 < ((T.erase u).erase u1).card)
        have hu2 := Finset.mem_of_mem_erase hu2'
        exact hW_no2B w1 hw1 w2 hw2 h12 u1 (Finset.mem_of_mem_erase hu1) u2 (Finset.mem_of_mem_erase hu2)
          (Finset.ne_of_mem_erase hu2').symm
          (fun ha => hW_atmost1 w1 hw1 u hu u1 (Finset.mem_of_mem_erase hu1) (Finset.ne_of_mem_erase hu1).symm h1 ha)
          (fun ha => hW_atmost1 w1 hw1 u hu u2 (Finset.mem_of_mem_erase hu2) (Finset.ne_of_mem_erase hu2).symm h1 ha)
          (fun ha => hW_atmost1 w2 hw2 u hu u1 (Finset.mem_of_mem_erase hu1) (Finset.ne_of_mem_erase hu1).symm h2 ha)
          (fun ha => hW_atmost1 w2 hw2 u hu u2 (Finset.mem_of_mem_erase hu2) (Finset.ne_of_mem_erase hu2).symm h2 ha)
      have hne_de_u : ud ≠ ue := fun h => huniq_T d e (eW.symm 0).2 (eW.symm 1).2 hde ud hudT hdu_adj (h ▸ heu_adj)
      have hne_df_u : ud ≠ uf := fun h => huniq_T d f1 (eW.symm 0).2 (eW.symm 2).2 hdf ud hudT hdu_adj (h ▸ hfu_adj)
      have hne_ef_u : ue ≠ uf := fun h => huniq_T e f1 (eW.symm 1).2 (eW.symm 2).2 hef ue hueT heu_adj (h ▸ hfu_adj)
      have hTadj : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → G.Adj p q := by
        intro p hp q hq hpq
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        all_goals try exact absurd rfl hpq
        · exact hab
        · exact hca.symm
        · exact hab.symm
        · exact hbc
        · exact hca
        · exact hbc.symm
      have hne_wu : ∀ w ∈ W, ∀ u ∈ T, w ≠ u := fun w hw u hu => by
        have := hWnotT w hw
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact this.1
        · exact this.2.1
        · exact this.2.2
      -- Look at the edges inside `W = {d, e, f1}`: if ANY edge is Red (say `d ~ e`), `(d, e, ue, ud)` is Red `C_4`!
      have hde_B : ¬ G.Adj d e := fun h => hnoR4 (mkC4 G d e ue ud hde (hne_wu d (eW.symm 0).2 ue hueT)
        (hne_wu d (eW.symm 0).2 ud hudT) (hne_wu e (eW.symm 1).2 ue hueT) (hne_wu e (eW.symm 1).2 ud hudT) hne_de_u.symm
        h heu_adj (hTadj ue hueT ud hudT hne_de_u.symm) hdu_adj.symm)
      have hef_B : ¬ G.Adj e f1 := fun h => hnoR4 (mkC4 G e f1 uf ue hef (hne_wu e (eW.symm 1).2 uf hufT)
        (hne_wu e (eW.symm 1).2 ue hueT) (hne_wu f1 (eW.symm 2).2 uf hufT) (hne_wu f1 (eW.symm 2).2 ue hueT) hne_ef_u.symm
        h hfu_adj (hTadj uf hufT ue hueT hne_ef_u.symm) heu_adj.symm)
      -- Then `d ~_B e ~_B f1`, AND `d ~_B ue`, `f1 ~_B ue` -> `(d, e, f1, ue)` is Blue `C_4`!!
      have hdue_B : ¬ G.Adj d ue := fun h => hW_atmost1 d (eW.symm 0).2 ud hudT ue hueT hne_de_u hdu_adj h
      have hfue_B : ¬ G.Adj f1 ue := fun h => hW_atmost1 f1 (eW.symm 2).2 uf hufT ue hueT hne_ef_u.symm hfu_adj h
      exact hnoB4 (mkC4 Gᶜ d e f1 ue hde hdf (hne_wu d (eW.symm 0).2 ue hueT) hef
        (hne_wu e (eW.symm 1).2 ue hueT) (hne_wu f1 (eW.symm 2).2 ue hueT)
        ⟨hde, hde_B⟩ ⟨hef, hef_B⟩ ⟨hne_wu f1 (eW.symm 2).2 ue hueT, hfue_B⟩
        ⟨(hne_wu d (eW.symm 0).2 ue hueT).symm, fun h => hdue_B h.symm⟩)
  · have hG3' : ∀ c, 3 ≤ c → ¬ (cycleGraph c ⊑ G) := fun c hc h => hG3 ⟨c, hc, h⟩
    obtain ⟨c, hc, hcyc⟩ := forest_compl_long_cycle 6 (by omega) G hG3'
    exact Or.inr ⟨c, by omega, hcyc⟩

end BaseCases

section MainTheorem

/-- Helper: restrict a graph on `Fin N` to `Fin M` (`M <= N`) and lift a cycle back. -/
private lemma lift_cycle_castLE {M N : ℕ} (hMN : M ≤ N) (G : SimpleGraph (Fin N))
    {L : ℕ} (hL3 : 3 ≤ L) (hc : cycleGraph L ⊑ G.comap (Fin.castLE hMN)) :
    cycleGraph L ⊑ G := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨f, hfinj, hfadj⟩ := fin_of_cycle hL3 hc
  exact cycle_of_fin_adj hL3 (Fin.castLE hMN ∘ f) ((Fin.castLE_injective hMN).comp hfinj) hfadj

/-- Helper: complement commutes with `comap` for injective maps. -/
private lemma comap_compl_le {V W : Type*} (G : SimpleGraph W) (f : V → W) (hf : Function.Injective f) :
    (G.comap f)ᶜ ≤ Gᶜ.comap f := by
  intro a b ⟨hne, hno⟩
  exact ⟨fun h => hne (hf h), hno⟩

set_option maxHeartbeats 1200000 in
/-- General Circumference Ramsey Theorem:
for all `r >= s >= 3` with `(s = 3 ∧ 4 <= r) ∨ (4 <= s ∧ 5 <= r)`, every 2-colouring of
`K_{r + (s - 1) / 2}` contains a Red cycle of length `>= r` or a Blue cycle of length `>= s`. -/
private theorem circumference_ramsey :
    ∀ tot : ℕ, ∀ r s : ℕ, r + s = tot →
      s ≤ r → ((s = 3 ∧ 4 ≤ r) ∨ (4 ≤ s ∧ 5 ≤ r)) →
      ∀ G : SimpleGraph (Fin (r + (s - 1) / 2)),
        (∃ c, r ≤ c ∧ cycleGraph c ⊑ G) ∨ (∃ c, s ≤ c ∧ cycleGraph c ⊑ Gᶜ) := by
  intro tot
  induction tot using Nat.strongRecOn with
  | ind tot ih =>
    intro r s htot hsr hvalid G
    classical
    by_cases hs3 : s = 3
    · -- Base Case 1: `s = 3, r >= 4`, `N = r + 1 >= 5`!
      subst hs3
      have hr4 : 4 ≤ r := by rcases hvalid with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      by_cases hB3 : ∃ c, 3 ≤ c ∧ cycleGraph c ⊑ Gᶜ
      · exact Or.inr hB3
      · have hB3' : ∀ c, 3 ≤ c → ¬ (cycleGraph c ⊑ Gᶜ) := fun c hc h => hB3 ⟨c, hc, h⟩
        have hN5 : 5 ≤ r + (3 - 1) / 2 := by omega
        obtain ⟨c, hc, hcyc⟩ := forest_compl_long_cycle (r + (3 - 1) / 2) hN5 Gᶜ hB3'
        have hcc : Gᶜᶜ = G := compl_compl G
        rw [hcc] at hcyc
        exact Or.inl ⟨c, by omega, hcyc⟩
    · have hs4 : 4 ≤ s := by rcases hvalid with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hr5 : 5 ≤ r := by rcases hvalid with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
      by_contra hno
      have hnoR : ∀ c, r ≤ c → ¬ (cycleGraph c ⊑ G) := fun c hc h => hno (Or.inl ⟨c, hc, h⟩)
      have hnoB : ∀ c, s ≤ c → ¬ (cycleGraph c ⊑ Gᶜ) := fun c hc h => hno (Or.inr ⟨c, hc, h⟩)
      let N := r + (s - 1) / 2
      -- Step 1: Obtain a monochromatic cycle of length `r - 1` (in `G`, or in `Gᶜ` when `r = s`)!
      -- Actually, handle all 4 cases cleanly to get a graph `R` (either `G` or `Gᶜ` when `r = s`)
      -- with `c(R) <= r - 1`, `c(Rᶜ) <= s - 1`, and a cycle `f : Fin (r - 1) → Fin N` in `R`!
      have hex_cyc : ∃ (R : SimpleGraph (Fin N)),
          (∀ c, r ≤ c → ¬ (cycleGraph c ⊑ R)) ∧
          (∀ c, s ≤ c → ¬ (cycleGraph c ⊑ Rᶜ)) ∧
          cycleGraph (r - 1) ⊑ R := by
        by_cases hrs : s < r
        · by_cases h54 : r = 5 ∧ s = 4
          · -- Case II: `(r, s) = (5, 4)`, `N = 6`: use `ramsey_4_4_six`!
            obtain ⟨rfl, rfl⟩ := h54
            rcases ramsey_4_4_six G with ⟨c, hc4, hcyc⟩ | ⟨c, hc4, hcyc⟩
            · have hc_eq : c = 4 := by
                by_contra hne; exact hnoR c (by omega) hcyc
              subst hc_eq
              exact ⟨G, hnoR, hnoB, hcyc⟩
            · exact False.elim (hnoB c hc4 hcyc)
          · -- Case I: `r > s` and `(r - 1, s) ≠ (4, 4)`: apply IH to `(r - 1, s)` on `Fin (N - 1)`!
            have hleN : (r - 1) + (s - 1) / 2 ≤ N := by omega
            have hIH := ih ((r - 1) + s) (by omega) (r - 1) s rfl (by omega) (Or.inr ⟨hs4, by omega⟩)
              (G.comap (Fin.castLE hleN))
            rcases hIH with ⟨c, hc, hcyc⟩ | ⟨c, hc, hcyc⟩
            · have hcycG := lift_cycle_castLE hleN G (by omega) hcyc
              have hc_eq : c = r - 1 := by
                by_contra hne; exact hnoR c (by omega) hcycG
              subst hc_eq
              exact ⟨G, hnoR, hnoB, hcycG⟩
            · have hcycB := lift_cycle_castLE hleN Gᶜ (by omega)
                (cycle_mono (by omega) (comap_compl_le G (Fin.castLE hleN) (Fin.castLE_injective hleN)) hcyc)
              exact False.elim (hnoB c hc hcycB)
        · -- `r = s >= 5`!
          have heq : r = s := by omega
          by_cases hpar : s % 2 = 1
          · -- Case III: `r = s = 2*m + 1 >= 5`: apply IH to `(Gᶜ, G)` at `(r, s - 1)` on `Fin (N - 1)`!
            have hleN : r + ((s - 1) - 1) / 2 ≤ N := by omega
            have hIH := ih (r + (s - 1)) (by omega) r (s - 1) rfl (by omega) (Or.inr ⟨by omega, hr5⟩)
              (Gᶜ.comap (Fin.castLE hleN))
            rcases hIH with ⟨c, hc, hcyc⟩ | ⟨c, hc, hcyc⟩
            · have hcycB := lift_cycle_castLE hleN Gᶜ (by omega) hcyc
              exact False.elim (hnoB c (by omega) hcycB)
            · have hcycG' := lift_cycle_castLE hleN Gᶜᶜ (by omega)
                (cycle_mono (by omega) (comap_compl_le Gᶜ (Fin.castLE hleN) (Fin.castLE_injective hleN)) hcyc)
              rw [compl_compl] at hcycG'
              have hc_eq : c = r - 1 := by
                by_contra hne; exact hnoR c (by omega) hcycG'
              subst hc_eq
              exact ⟨G, hnoR, hnoB, hcycG'⟩
          · -- Case IV: `r = s = 2*m >= 6`: apply IH to `G` at `(r - 1, s - 1)` on `Fin (N - 1)`!
            have hs6 : 6 ≤ s := by omega
            have hleN : (r - 1) + ((s - 1) - 1) / 2 ≤ N := by omega
            have hIH := ih ((r - 1) + (s - 1)) (by omega) (r - 1) (s - 1) rfl (by omega) (Or.inr ⟨by omega, by omega⟩)
              (G.comap (Fin.castLE hleN))
            rcases hIH with ⟨c, hc, hcyc⟩ | ⟨c, hc, hcyc⟩
            · have hcycG := lift_cycle_castLE hleN G (by omega) hcyc
              have hc_eq : c = r - 1 := by
                by_contra hne; exact hnoR c (by omega) hcycG
              subst hc_eq
              exact ⟨G, hnoR, hnoB, hcycG⟩
            · have hcycB := lift_cycle_castLE hleN Gᶜ (by omega)
                (cycle_mono (by omega) (comap_compl_le G (Fin.castLE hleN) (Fin.castLE_injective hleN)) hcyc)
              have hc_eq : c = r - 1 := by
                by_contra hne; exact hnoB c (by omega) hcycB
              subst hc_eq
              exact ⟨Gᶜ, fun c hc => hnoB c (by omega), fun c hc => by rw [compl_compl]; exact hnoR c (by omega), hcycB⟩
      -- Step 2: Apply Core Extension (`core_ext_even` or `core_ext_odd_tight`)!
      obtain ⟨R, hnoR', hnoB', hcycR⟩ := hex_cyc
      set L := r - 1
      have hL4 : 4 ≤ L := by omega
      have : NeZero L := ⟨by omega⟩
      obtain ⟨f, hfinj, hfadj⟩ := fin_of_cycle (by omega) hcycR
      let Cset : Finset (Fin N) := Finset.univ.image f
      have hCcard : Cset.card = L := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      let W : Finset (Fin N) := Finset.univ \ Cset
      have hWcard : W.card = (s - 1) / 2 + 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hCcard]
        omega
      have hW_disj : ∀ x ∈ W, ∀ i : Fin L, f i ≠ x := fun x hx i hi =>
        (Finset.mem_sdiff.mp hx).2 (hi ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
      have hnoR_L : ∀ c, L + 1 ≤ c → ¬ (cycleGraph c ⊑ R) := fun c hc => hnoR' c (by omega)
      by_cases hLge : 2 * W.card - 1 ≤ L
      · -- Even target (covers ALL even `s`, AND all odd `s` with `r > s`): gives `c >= 2 * W.card >= s`!
        obtain ⟨c, hc, hcycB⟩ := core_ext_even R hL4 f hfinj hfadj hnoR_L W hW_disj (by omega) hLge
        exact hnoB' c (by omega) hcycB
      · -- Only remaining case: `s = 2*m + 1` odd and `r = s`, so `L = 2*m` and `W.card = m + 1`!
        let m := (s - 1) / 2
        have hm2 : 2 ≤ m := by omega
        have hL_eq : L = 2 * m := by omega
        have hW_eq : W.card = m + 1 := by omega
        have : NeZero (2 * m) := ⟨by omega⟩
        let f2 : Fin (2 * m) → Fin N := fun i => f (Fin.cast hL_eq.symm i)
        have hf2inj : Function.Injective f2 := hfinj.comp (Fin.cast_injective _)
        have hf2adj : ∀ i : Fin (2 * m), R.Adj (f2 i) (f2 (i + 1)) := by
          intro i
          have hcast : Fin.cast hL_eq.symm (i + 1) = Fin.cast hL_eq.symm i + 1 := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), Nat.mod_eq_of_lt (by omega : 1 < L), hL_eq]
          dsimp only [f2]; rw [hcast]; exact hfadj _
        have hW_disj2 : ∀ x ∈ W, ∀ i : Fin (2 * m), f2 i ≠ x := fun x hx i => hW_disj x hx _
        have hnoR_2m : ∀ c, 2 * m + 1 ≤ c → ¬ (cycleGraph c ⊑ R) := fun c hc => hnoR_L c (by omega)
        obtain ⟨c, hc, hcycB⟩ := core_ext_odd_tight R hm2 f2 hf2inj hf2adj hnoR_2m W hW_disj2 hW_eq
        exact hnoB' c (by omega) hcycB

/-- Main theorem (`H1`): 2-colour circumference Ramsey bound on `K_{3k+1}` for all `k >= 5`. -/
theorem k3k1_circumference : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro k hk5 G
  have heq : 3 * k + 1 = (2 * k + 1) + ((2 * k + 1) - 1) / 2 := by omega
  let G' : SimpleGraph (Fin ((2 * k + 1) + ((2 * k + 1) - 1) / 2)) := G.comap (Fin.cast heq.symm)
  have hres := circumference_ramsey ((2 * k + 1) + (2 * k + 1)) (2 * k + 1) (2 * k + 1) rfl le_rfl
    (Or.inr ⟨by omega, by omega⟩) G'
  rcases hres with ⟨L, hL, hcyc⟩ | ⟨L, hL, hcyc⟩
  · have : NeZero L := ⟨by omega⟩
    obtain ⟨f, hfinj, hfadj⟩ := fin_of_cycle (by omega) hcyc
    exact ⟨L, hL, Or.inl (cycle_of_fin_adj (by omega) (Fin.cast heq.symm ∘ f)
      ((Fin.cast_injective heq.symm).comp hfinj) hfadj)⟩
  · have : NeZero L := ⟨by omega⟩
    obtain ⟨f, hfinj, hfadj⟩ := fin_of_cycle (by omega) hcyc
    refine ⟨L, hL, Or.inr (cycle_of_fin_adj (by omega) (Fin.cast heq.symm ∘ f)
      ((Fin.cast_injective heq.symm).comp hfinj) (fun i => ?_))⟩
    have h := hfadj i
    exact ⟨fun heq' => h.1 ((Fin.cast_injective heq.symm) heq'), h.2⟩

end MainTheorem

end CircumferenceRamsey

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H2_R1.H1 :=
  CircumferenceRamsey.k3k1_circumference
