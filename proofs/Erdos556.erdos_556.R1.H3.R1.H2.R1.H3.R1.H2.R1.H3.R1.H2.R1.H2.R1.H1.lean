import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

/- === Bundled from Thm2_Hop.lean === -/

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H2.R1.H2.R1.H2`

Self-contained proof of Woodall's Hopping Lemma (Lemma 2.4) and the Bipartite Path Hopping
/ Spanning `X`-Path Criterion (Lemma 2.5, `hop_spanning_ok`).
-/

namespace HopSpanning

open SimpleGraph Finset

/-! ### Part 1: Woodall's Hopping Lemma on `Option (Fin M)` -/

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

/- ### Part 2: Walk-Sequence Conversions and Bipartite Path Hopping (Lemma 2.5) -/

/-- Build a simple `F.Walk` of length `L` from an injective sequence `g : Fin (L + 1) → V`. -/
private lemma walk_of_fin_seq {V : Type*} {F : SimpleGraph V} {L : ℕ}
    (g : Fin (L + 1) → V) (hginj : Function.Injective g)
    (hgadj : ∀ i : Fin L, F.Adj (g i.castSucc) (g i.succ)) :
    ∃ p : F.Walk (g ⟨0, Nat.zero_lt_succ L⟩) (g ⟨L, Nat.lt_succ_self L⟩),
      p.IsPath ∧ p.length = L ∧ p.support = List.ofFn g := by
  induction L with
  | zero =>
    refine ⟨Walk.nil, Walk.IsPath.nil, rfl, ?_⟩
    simp [List.ofFn_succ]
  | succ L ih =>
    let g' : Fin (L + 1) → V := fun i => g i.succ
    have hg'inj : Function.Injective g' := hginj.comp (Fin.succ_injective _)
    have hg'adj : ∀ i : Fin L, F.Adj (g' i.castSucc) (g' i.succ) := fun i => hgadj i.succ
    obtain ⟨p', hp'path, hp'len, hp'supp⟩ := ih g' hg'inj hg'adj
    have h0_not : g ⟨0, Nat.zero_lt_succ (L + 1)⟩ ∉ p'.support := by
      rw [hp'supp, List.mem_ofFn]
      rintro ⟨i, hi⟩
      have := congrArg Fin.val (hginj hi)
      simp at this
    refine ⟨Walk.cons (hgadj ⟨0, Nat.zero_lt_succ L⟩) p',
      Walk.IsPath.cons hp'path h0_not, ?_, ?_⟩
    · simp only [Walk.length_cons, hp'len]
    · simp only [Walk.support_cons, hp'supp, List.ofFn_succ, g']; rfl

/-- Extract an injective vertex sequence `g : Fin (p.length + 1) → V` from a simple path `p`. -/
private lemma fin_seq_of_walk {V : Type*} {F : SimpleGraph V} {u v : V}
    (p : F.Walk u v) (hp : p.IsPath) :
    let g : Fin (p.length + 1) → V := fun i => p.getVert i.val
    Function.Injective g ∧
    g ⟨0, Nat.zero_lt_succ _⟩ = u ∧
    g ⟨p.length, Nat.lt_succ_self _⟩ = v ∧
    ∀ i : Fin p.length, F.Adj (g i.castSucc) (g i.succ) := by
  intro g
  refine ⟨?_, p.getVert_zero, p.getVert_length, fun i => p.adj_getVert_succ i.isLt⟩
  intro a b hab
  have ha : a.val < p.support.length := by rw [Walk.length_support]; exact a.isLt
  have hb : b.val < p.support.length := by rw [Walk.length_support]; exact b.isLt
  have h1 : p.support[a.val]'ha = p.support[b.val]'hb := by
    rw [← Walk.getVert_eq_support_getElem p (Nat.lt_succ_iff.mp a.isLt),
        ← Walk.getVert_eq_support_getElem p (Nat.lt_succ_iff.mp b.isLt)]
    exact hab
  exact Fin.ext ((List.Nodup.getElem_inj_iff hp.support_nodup).mp h1)

/-- In a bipartite graph on `(X, W)` (`Disjoint X W`), the vertices along a walk starting in `X`
alternate between `X` (even indices) and `W` (odd indices). -/
private lemma bip_seq_parity {V : Type*} {F : SimpleGraph V} {X W : Finset V}
    (hdisj : Disjoint X W)
    (hbip : ∀ u v : V, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X))
    {L : ℕ} (g : Fin (L + 1) → V) (hg0 : g ⟨0, Nat.zero_lt_succ L⟩ ∈ X)
    (hgadj : ∀ i : Fin L, F.Adj (g i.castSucc) (g i.succ)) :
    ∀ i : Fin (L + 1), (i.val % 2 = 0 → g i ∈ X) ∧ (i.val % 2 = 1 → g i ∈ W) := by
  intro i
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact ⟨fun _ => hg0, fun h => by dsimp at h; omega⟩
  | succ k ih =>
    have ⟨he, ho⟩ := ih (by omega)
    have hadj := hgadj ⟨k, by omega⟩
    rcases hbip _ _ hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · intro h0; dsimp only at h0
        exact False.elim (Finset.disjoint_left.mp hdisj h1 (ho (by dsimp; omega)))
      · intro _; exact h2
    · constructor
      · intro _; exact h2
      · intro h1'; dsimp only at h1'
        exact False.elim (Finset.disjoint_left.mp hdisj (he (by dsimp; omega)) h1)

set_option maxHeartbeats 1200000 in

set_option maxHeartbeats 1200000 in
/-- Lemma 2.5 Part 1 (Disjoint External Neighbourhoods):
given a maximum-length simple `(x1, x2)`-path `p` of length `2 * r - 2` in bipartite `F` on `(X, W)`
and `z ∈ X` not on `p`, there exists `Yidx : Finset (Fin (r - 1))` covering all `F`-neighbours of `z`
on `p` such that `{z} ∪ {xv i | i ∈ Yidx}` have pairwise disjoint neighbourhoods in `W \ Win`. -/
theorem bip_disjoint_ext {m : ℕ} (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    {X W : Finset (Fin m)} (hdisj : Disjoint X W)
    (hbip : ∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X))
    {x1 x2 : Fin m} (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (_hx12 : x1 ≠ x2)
    {r : ℕ} (hr2 : 2 ≤ r) (p : F.Walk x1 x2) (hp_path : p.IsPath) (hp_len : p.length = 2 * r - 2)
    (hmax : ∀ p' : F.Walk x1 x2, p'.IsPath → p'.length ≤ 2 * r - 2)
    {z : Fin m} (hzX : z ∈ X)
    (hz_notin : z ∉ Finset.univ.image (fun i : Fin r => p.getVert (2 * i.val))) :
    ∃ Yidx : Finset (Fin (r - 1)),
      (∀ i : Fin (r - 1), F.Adj z (p.getVert (2 * i.val + 1)) → i ∈ Yidx) ∧
      ∀ u ∈ insert z (Yidx.image (fun i : Fin (r - 1) => p.getVert (2 * i.val))),
      ∀ v ∈ insert z (Yidx.image (fun i : Fin (r - 1) => p.getVert (2 * i.val))),
        u ≠ v →
        Disjoint ((W \ Finset.univ.image (fun i : Fin (r - 1) => p.getVert (2 * i.val + 1))).filter (F.Adj u))
                 ((W \ Finset.univ.image (fun i : Fin (r - 1) => p.getVert (2 * i.val + 1))).filter (F.Adj v)) := by
  classical
  set Lmax := 2 * r - 2
  have hLmax_eq : Lmax = 2 * r - 2 := rfl
  have ⟨hginj, hg0, hgl, hgadj⟩ := fin_seq_of_walk p hp_path
  let g : Fin (Lmax + 1) → Fin m := fun i => p.getVert i.val
  have hg_inj : Function.Injective g := fun a b hab => by
    have h := congrArg Fin.val (hginj (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab)
    exact Fin.ext h
  have hg_0 : g ⟨0, by omega⟩ = x1 := hg0
  have hg_L : g ⟨Lmax, by omega⟩ = x2 := by
    have hlen : p.length = Lmax := hp_len
    show p.getVert Lmax = x2; rw [← hlen]; exact p.getVert_length
  have hg_adj : ∀ i : Fin Lmax, F.Adj (g i.castSucc) (g i.succ) := fun i =>
    hgadj ⟨i.val, by omega⟩
  have hpar := bip_seq_parity hdisj hbip g (hg_0.symm ▸ hx1) hg_adj
  have hLeven : Lmax % 2 = 0 := by
    by_contra hodd
    exact Finset.disjoint_left.mp hdisj (hg_L.symm ▸ hx2) ((hpar ⟨Lmax, by omega⟩).2 (by dsimp; omega))
  let xv : Fin r → Fin m := fun i => g ⟨2 * i.val, by omega⟩
  let wv : Fin (r - 1) → Fin m := fun i => g ⟨2 * i.val + 1, by omega⟩
  have hxv_X : ∀ i : Fin r, xv i ∈ X := fun i => (hpar ⟨2 * i.val, by omega⟩).1 (by dsimp; omega)
  have hwv_W : ∀ i : Fin (r - 1), wv i ∈ W := fun i => (hpar ⟨2 * i.val + 1, by omega⟩).2 (by dsimp; omega)
  have hxv_inj : Function.Injective xv := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val (hg_inj hab); dsimp at this; omega)
  have hwv_inj : Function.Injective wv := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val (hg_inj hab); dsimp at this; omega)
  have hxv_adj_r : ∀ i : Fin (r - 1), F.Adj (xv ⟨i.val, by omega⟩) (wv i) := fun i =>
    hg_adj ⟨2 * i.val, by omega⟩
  have hwv_adj_r : ∀ i : Fin (r - 1), F.Adj (wv i) (xv ⟨i.val + 1, by omega⟩) := fun i =>
    hg_adj ⟨2 * i.val + 1, by omega⟩
  let Xin : Finset (Fin m) := Finset.univ.image xv
  let Win : Finset (Fin m) := Finset.univ.image wv
  let Wout : Finset (Fin m) := W \ Win
  have hXin_card : Xin.card = r := by rw [Finset.card_image_of_injective _ hxv_inj, Finset.card_univ, Fintype.card_fin]
  have hWin_card : Win.card = r - 1 := by rw [Finset.card_image_of_injective _ hwv_inj, Finset.card_univ, Fintype.card_fin]
  have hWin_sub : Win ⊆ W := fun u hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hwv_W i
  have hXin_sub : Xin ⊆ X := fun u hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hxv_X i
  -- Define Bipartite Hopping sets `Xb j` and `Yb j`
  let stepXY : Finset (Fin m) × Finset (Fin m) → Finset (Fin m) × Finset (Fin m) := fun ⟨Xprev, _⟩ =>
    let Ynext := Win.filter (fun w => ∃ x ∈ Xprev, F.Adj x w)
    let Xnext := Xprev ∪ (Finset.univ.filter (fun i : Fin r =>
      ∃ (h0 : 0 < i.val) (h1 : i.val < r - 1),
        wv ⟨i.val - 1, by omega⟩ ∈ Ynext ∧ wv ⟨i.val, h1⟩ ∈ Ynext)).image xv
    (Xnext, Ynext)
  let XYbip : ℕ → Finset (Fin m) × Finset (Fin m) := fun j => stepXY^[j] ({z}, ∅)
  let Xb : ℕ → Finset (Fin m) := fun j => (XYbip j).1
  let Yb : ℕ → Finset (Fin m) := fun j => (XYbip j).2
  have hYb_sub_Win : ∀ j : ℕ, Yb j ⊆ Win := by
    intro j; cases j with
    | zero => exact Finset.empty_subset _
    | succ j =>
      have hstep : XYbip (j + 1) = stepXY (XYbip j) := Function.iterate_succ_apply' stepXY j ({z}, ∅)
      dsimp only [Yb]; rw [hstep]; exact Finset.filter_subset _ _
  have hXb_succ : ∀ j : ℕ,
      Yb (j + 1) = Win.filter (fun w => ∃ x ∈ Xb j, F.Adj x w) ∧
      Xb (j + 1) = Xb j ∪ (Finset.univ.filter (fun i : Fin r =>
        ∃ (h0 : 0 < i.val) (h1 : i.val < r - 1),
          wv ⟨i.val - 1, by omega⟩ ∈ Yb (j + 1) ∧ wv ⟨i.val, h1⟩ ∈ Yb (j + 1))).image xv := by
    intro j
    have hstep : XYbip (j + 1) = stepXY (XYbip j) := Function.iterate_succ_apply' stepXY j ({z}, ∅)
    have hY : Yb (j + 1) = Win.filter (fun w => ∃ x ∈ Xb j, F.Adj x w) := congrArg Prod.snd hstep
    refine ⟨hY, ?_⟩
    dsimp only [Xb]; rw [hstep]; dsimp only [stepXY]; rw [← hY]
  have hXb_mono : ∀ j : ℕ, Xb j ⊆ Xb (j + 1) := by
    intro j; rw [(hXb_succ j).2]; exact Finset.subset_union_left
  have hYb_mono : ∀ j : ℕ, Yb j ⊆ Yb (j + 1) := by
    intro j; cases j with
    | zero => exact Finset.empty_subset _
    | succ j =>
      intro w hw
      rw [(hXb_succ (j + 1)).1]; rw [(hXb_succ j).1] at hw
      obtain ⟨hwW, x, hx, hadj⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hwW, x, hXb_mono j hx, hadj⟩
  have hYb_mono_le : ∀ {a b : ℕ}, a ≤ b → Yb a ⊆ Yb b := by
    intro a b hab; induction hab with
    | refl => exact Finset.Subset.refl _
    | @step k _ ih => exact ih.trans (hYb_mono k)
  let Y := Yb r
  let Yidx : Finset (Fin (r - 1)) := Finset.univ.filter (fun i : Fin (r - 1) => wv i ∈ Y)
  let Yminus : Finset (Fin m) := Yidx.image (fun i => xv ⟨i.val, by omega⟩)
  have hYidx_card : Yidx.card = Y.card := by
    have heq : Y = Yidx.image wv := by
      ext w; simp only [Yidx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hYb_sub_Win r hw); exact ⟨i, hw, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact hi
    rw [heq, Finset.card_image_of_injective _ hwv_inj]
  have hYminus_card : Yminus.card = Y.card := by
    rw [← hYidx_card]
    exact Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
      have := congrArg Fin.val (hxv_inj hab); dsimp at this; exact this))
  have hz_not_Yminus : z ∉ Yminus := by
    intro hz'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz'
    exact hz_notin (hi ▸ Finset.mem_image_of_mem xv (Finset.mem_univ _))
  -- Key Claim (Lemma 2.5 Part 1): external neighbourhoods in `Wout` of `{z} ∪ Yminus` are pairwise disjoint!
  have hdisj_ext : ∀ u ∈ insert z Yminus, ∀ v ∈ insert z Yminus, u ≠ v →
      Disjoint (Wout.filter (F.Adj u)) (Wout.filter (F.Adj v)) := by
    intro u hu v hv huv
    refine Finset.disjoint_left.mpr (fun w0 hw0u hw0v => ?_)
    have hw0_Wout : w0 ∈ Wout := (Finset.mem_filter.mp hw0u).1
    have hw0_W : w0 ∈ W := (Finset.mem_sdiff.mp hw0_Wout).1
    have hw0_notWin : w0 ∉ Win := (Finset.mem_sdiff.mp hw0_Wout).2
    have huw0 : F.Adj u w0 := (Finset.mem_filter.mp hw0u).2
    have hvw0 : F.Adj v w0 := (Finset.mem_filter.mp hw0v).2
    -- Build auxiliary graph `G*` on `Option (Fin (2 * r))` (`none = z`, `2*i = xv i`, `2*i+1 = wv i`, `2*r-1 = w*`)
    set M := 2 * r
    have hM3 : 3 ≤ M := by omega
    have : NeZero M := ⟨by omega⟩
    let wstar : Fin M := ⟨M - 1, by omega⟩
    -- Map `Option (Fin M) \ {some wstar}` to `Fin m`
    let toV : Option (Fin M) → Option (Fin m) := fun o =>
      match o with
      | none => some z
      | some k => if hk : k.val < M - 1 then some (g ⟨k.val, by omega⟩) else none
    have htoV_inj : ∀ a b : Option (Fin M), a ≠ some wstar → b ≠ some wstar → toV a = toV b → a = b := by
      intro a b ha hb heq
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some kb =>
          have hkb : kb.val < M - 1 := by
            by_contra h; apply hb; congr 1; ext; dsimp [wstar]; omega
          simp only [toV, dif_pos hkb] at heq
          have hzg : z = g ⟨kb.val, by omega⟩ := Option.some.inj heq
          by_cases hpar_k : kb.val % 2 = 0
          · exact False.elim (hz_notin (by
              rw [hzg]; exact Finset.mem_image.mpr ⟨⟨kb.val / 2, by omega⟩, Finset.mem_univ _, by
                show p.getVert (2 * (kb.val / 2)) = p.getVert kb.val; congr 1; omega⟩))
          · exact False.elim (Finset.disjoint_left.mp hdisj hzX (hzg ▸ (hpar ⟨kb.val, by omega⟩).2 (by dsimp; omega)))
      | some ka =>
        have hka : ka.val < M - 1 := by
          by_contra h; apply ha; congr 1; ext; dsimp [wstar]; omega
        cases b with
        | none =>
          simp only [toV, dif_pos hka] at heq
          have hzg : g ⟨ka.val, by omega⟩ = z := Option.some.inj heq
          by_cases hpar_k : ka.val % 2 = 0
          · exact False.elim (hz_notin (by
              rw [← hzg]; exact Finset.mem_image.mpr ⟨⟨ka.val / 2, by omega⟩, Finset.mem_univ _, by
                show p.getVert (2 * (ka.val / 2)) = p.getVert ka.val; congr 1; omega⟩))
          · exact False.elim (Finset.disjoint_left.mp hdisj hzX (hzg ▸ (hpar ⟨ka.val, by omega⟩).2 (by dsimp; omega)))
        | some kb =>
          have hkb : kb.val < M - 1 := by
            by_contra h; apply hb; congr 1; ext; dsimp [wstar]; omega
          simp only [toV, dif_pos hka, dif_pos hkb] at heq
          have := congrArg Fin.val (hg_inj (Option.some.inj heq))
          congr 1; exact Fin.ext this
    -- Locate the unique indices `ou, ov : Option (Fin M)` corresponding to `u, v`
    have hlocate : ∀ x ∈ insert z Yminus, ∃ o : Option (Fin M), o ≠ some wstar ∧ toV o = some x ∧
        (o = none ∨ ∃ a : Fin (r - 1), o = some ⟨2 * a.val, by omega⟩ ∧ wv a ∈ Y) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxY
      · exact ⟨none, (Option.some_ne_none _).symm, rfl, Or.inl rfl⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxY
        refine ⟨some ⟨2 * a.val, by omega⟩, ?_, ?_, Or.inr ⟨a, rfl, (Finset.mem_filter.mp ha).2⟩⟩
        · intro h; have := congrArg Fin.val (Option.some.inj h); dsimp [wstar] at this; omega
        · dsimp only [toV]; rw [dif_pos (by omega)]
    obtain ⟨ou, hou_ne, hou_eq, hou_pos⟩ := hlocate u hu
    obtain ⟨ov, hov_ne, hov_eq, hov_pos⟩ := hlocate v hv
    have houv : ou ≠ ov := fun h => huv (Option.some.inj (hou_eq.symm.trans (h ▸ hov_eq)))
    -- Define `G*` on `Option (Fin M)`
    let Gstar : SimpleGraph (Option (Fin M)) :=
      { Adj := fun a b =>
          a ≠ b ∧
          ((a = some wstar ∧ (b = some ⟨0, by omega⟩ ∨ b = some ⟨M - 2, by omega⟩)) ∨
           (b = some wstar ∧ (a = some ⟨0, by omega⟩ ∨ a = some ⟨M - 2, by omega⟩)) ∨
           (∃ x y : Fin m, toV a = some x ∧ toV b = some y ∧ F.Adj x y) ∨
           (a = ou ∧ b = ov) ∨ (a = ov ∧ b = ou))
        symm := ⟨by
          intro a b ⟨hne, h⟩
          refine ⟨hne.symm, ?_⟩
          rcases h with h1 | h2 | ⟨x, y, hx, hy, hadj⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h2
          · exact Or.inr (Or.inr (Or.inl ⟨y, x, hy, hx, hadj.symm⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        loopless := ⟨fun a h => h.1 rfl⟩ }
    -- Verify `Gstar` contains the cycle on `Fin M`
    have hG_cyc : ∀ i : Fin M, Gstar.Adj (some i) (some (i + 1)) := by
      intro i
      have hne : (some i : Option (Fin M)) ≠ some (i + 1) := by
        intro h; have h1 := Option.some.inj h
        have : (1 : Fin M) = 0 := by
          have := add_left_cancel (a := i) (b := 0) (c := 1) (by rw [add_zero]; exact h1)
          exact this.symm
        have := congrArg Fin.val this; simp [Nat.mod_eq_of_lt (by omega : 1 < M)] at this
      refine ⟨hne, ?_⟩
      by_cases hi1 : i.val = M - 1
      · left
        have heq1 : i = wstar := Fin.ext hi1
        have heq2 : i + 1 = ⟨0, by omega⟩ := by
          ext; simp [Fin.val_add, hi1, Nat.mod_eq_of_lt (by omega : 1 < M), show M - 1 + 1 = M by omega]
        exact ⟨congrArg some heq1, Or.inl (congrArg some heq2)⟩
      · by_cases hi2 : i.val = M - 2
        · right; left
          have heq1 : i = ⟨M - 2, by omega⟩ := Fin.ext hi2
          have heq2 : i + 1 = wstar := by
            ext; simp [Fin.val_add, hi2, wstar, Nat.mod_eq_of_lt (by omega : 1 < M),
              show M - 2 + 1 = M - 1 by omega, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
          exact ⟨congrArg some heq2, Or.inr (congrArg some heq1)⟩
        · right; right; left
          have hi_lt : i.val < M - 2 := by omega
          have hi1_val : (i + 1 : Fin M).val = i.val + 1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : i.val + 1 < M)]
          refine ⟨g ⟨i.val, by omega⟩, g ⟨i.val + 1, by omega⟩, ?_, ?_, hg_adj ⟨i.val, by omega⟩⟩
          · dsimp only [toV]; rw [dif_pos (by omega)]
          · dsimp only [toV]; rw [dif_pos (by omega)]; congr 2; exact Fin.ext hi1_val
    -- Verify `Gstar` has NO Hamiltonian cycle on `Fin (M + 1)` (else replacing `ou-ov` by `u-w0-v` lengthens `p`!)
    have hG_noham : ¬ ∃ f : Fin (M + 1) → Option (Fin M),
        Function.Bijective f ∧ ∀ k : Fin (M + 1), Gstar.Adj (f k) (f (k + 1)) := by
      rintro ⟨f, hfbij, hfadj⟩
      have : NeZero (M + 1) := ⟨by omega⟩
      -- Shift `f` so `f' 0 = some wstar`
      obtain ⟨k0, hk0⟩ := hfbij.2 (some wstar)
      let f' : Fin (M + 1) → Option (Fin M) := fun j => f (k0 + j)
      have hf'bij : Function.Bijective f' := hfbij.comp (Function.bijective_iff_has_inverse.mpr
        ⟨fun j => j - k0, fun j => add_sub_cancel_left k0 j, fun j => add_sub_cancel k0 j⟩)
      have hf'adj : ∀ j : Fin (M + 1), Gstar.Adj (f' j) (f' (j + 1)) := fun j => by
        show Gstar.Adj (f (k0 + j)) (f (k0 + (j + 1))); rw [← add_assoc]; exact hfadj (k0 + j)
      have hf'0 : f' ⟨0, by omega⟩ = some wstar := by show f (k0 + 0) = _; rw [add_zero]; exact hk0
      -- The two neighbours of `wstar` in `Gstar` are `{some 0, some (M - 2)}`!
      have hwstar_nbhd : ∀ o : Option (Fin M), Gstar.Adj (some wstar) o →
          o = some ⟨0, by omega⟩ ∨ o = some ⟨M - 2, by omega⟩ := by
        intro o ⟨hne, h⟩
        rcases h with ⟨_, h0⟩ | ⟨heq, _⟩ | ⟨_, _, h1, _, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h0
        · exact False.elim (hne heq.symm)
        · simp [toV, wstar] at h1
        · exact False.elim (hou_ne h1.symm)
        · exact False.elim (hov_ne h1.symm)
      have h1_nb : f' ⟨1, by omega⟩ = some ⟨0, by omega⟩ ∨ f' ⟨1, by omega⟩ = some ⟨M - 2, by omega⟩ := by
        have h := hf'adj ⟨0, by omega⟩
        rw [hf'0] at h
        have h01 : (⟨0, by omega⟩ : Fin (M + 1)) + 1 = ⟨1, by omega⟩ := by
          ext; simp [Nat.mod_eq_of_lt (by omega : 1 < M + 1)]
        rw [h01] at h; exact hwstar_nbhd _ h
      have hlast_nb : f' ⟨M, by omega⟩ = some ⟨0, by omega⟩ ∨ f' ⟨M, by omega⟩ = some ⟨M - 2, by omega⟩ := by
        have h := (hf'adj ⟨M, by omega⟩).symm
        have hM1 : (⟨M, by omega⟩ : Fin (M + 1)) + 1 = ⟨0, by omega⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M + 1)]
        rw [hM1, hf'0] at h; exact hwstar_nbhd _ h
      have h1_ne_last : f' ⟨1, by omega⟩ ≠ f' ⟨M, by omega⟩ := fun h => by
        have hval : (1 : ℕ) = M := congrArg Fin.val (hf'bij.1 h); omega
      -- Orient the Hamiltonian path `q : Fin M → Option (Fin M)` of `Gstar - wstar` from `some 0` to `some (M - 2)`!
      let q : Fin M → Option (Fin M) :=
        if f' ⟨1, by omega⟩ = some ⟨0, by omega⟩ then fun j => f' ⟨j.val + 1, by omega⟩
        else fun j => f' ⟨M - j.val, by omega⟩
      have hq_inj : Function.Injective q := by
        intro a b hab; dsimp only [q] at hab; split_ifs at hab
        · have := congrArg Fin.val (hf'bij.1 hab); dsimp at this; exact Fin.ext (by omega)
        · have := congrArg Fin.val (hf'bij.1 hab); dsimp at this; exact Fin.ext (by omega)
      have hq_ne_wstar : ∀ j : Fin M, q j ≠ some wstar := by
        intro j h; dsimp only [q] at h; split_ifs at h
        · rw [← hf'0] at h; have := congrArg Fin.val (hf'bij.1 h); dsimp at this; omega
        · rw [← hf'0] at h; have := congrArg Fin.val (hf'bij.1 h); dsimp at this; omega
      have hq0 : q ⟨0, by omega⟩ = some ⟨0, by omega⟩ := by
        dsimp only [q]; split_ifs with h
        · exact h
        · rcases h1_nb with h1 | h1
          · exact False.elim (h h1)
          · rcases hlast_nb with h2 | h2
            · exact h2
            · exact False.elim (h1_ne_last (h1.trans h2.symm))
      have hqL : q ⟨M - 1, by omega⟩ = some ⟨M - 2, by omega⟩ := by
        dsimp only [q]; split_ifs with h <;> dsimp only
        · have heq : (⟨M - 1 + 1, by omega⟩ : Fin (M + 1)) = ⟨M, by omega⟩ := by ext; show M - 1 + 1 = M; omega
          rw [heq]
          rcases hlast_nb with h2 | h2
          · exact False.elim (h1_ne_last (h.trans h2.symm))
          · exact h2
        · have heq : (⟨M - (M - 1), by omega⟩ : Fin (M + 1)) = ⟨1, by omega⟩ := by ext; show M - (M - 1) = 1; omega
          rw [heq]
          rcases h1_nb with h1 | h1
          · exact False.elim (h h1)
          · exact h1
      have hq_adj : ∀ j : Fin (M - 1), Gstar.Adj (q ⟨j.val, by omega⟩) (q ⟨j.val + 1, by omega⟩) := by
        intro j; dsimp only [q]; split_ifs
        · have h := hf'adj ⟨j.val + 1, by omega⟩
          have heq : (⟨j.val + 1, by omega⟩ : Fin (M + 1)) + 1 = ⟨j.val + 1 + 1, by omega⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M + 1), Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < M + 1)]
          rwa [heq] at h
        · have h := (hf'adj ⟨M - (j.val + 1), by omega⟩).symm
          have heq : (⟨M - (j.val + 1), by omega⟩ : Fin (M + 1)) + 1 = ⟨M - j.val, by omega⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M + 1),
              show M - (j.val + 1) + 1 = M - j.val by omega, Nat.mod_eq_of_lt (by omega : M - j.val < M + 1)]
          rwa [heq] at h
      -- Map `q` back to `Fin m` via `toV`!
      have htoV_some : ∀ j : Fin M, ∃ x : Fin m, toV (q j) = some x := by
        intro j
        cases hq : q j with
        | none => exact ⟨z, rfl⟩
        | some k =>
          have hk : k.val < M - 1 := by
            by_contra hge; apply hq_ne_wstar j; rw [hq]; congr 1; ext; dsimp [wstar]; omega
          exact ⟨g ⟨k.val, by omega⟩, by dsimp [toV]; rw [dif_pos hk]⟩
      let qV : Fin M → Fin m := fun j => Classical.choose (htoV_some j)
      have hqV_eq : ∀ j : Fin M, toV (q j) = some (qV j) := fun j => Classical.choose_spec (htoV_some j)
      have hqV_inj : Function.Injective qV := fun a b hab =>
        hq_inj (htoV_inj (q a) (q b) (hq_ne_wstar a) (hq_ne_wstar b) (by rw [hqV_eq, hqV_eq, hab]))
      have hqV_ne_w0 : ∀ j : Fin M, qV j ≠ w0 := by
        intro j h
        have h1 := hqV_eq j; rw [h] at h1
        cases hqj : q j with
        | none =>
          rw [hqj] at h1; dsimp [toV] at h1
          exact Finset.disjoint_left.mp hdisj hzX ((Option.some.inj h1) ▸ hw0_W)
        | some k =>
          rw [hqj] at h1; dsimp [toV] at h1
          have hk : k.val < M - 1 := by
            by_contra hge; apply hq_ne_wstar j; rw [hqj]; congr 1; ext; dsimp [wstar]; omega
          rw [dif_pos hk] at h1
          have hg_eq := Option.some.inj h1
          by_cases hk2 : k.val % 2 = 0
          · exact Finset.disjoint_left.mp hdisj ((hpar ⟨k.val, by omega⟩).1 hk2) (hg_eq ▸ hw0_W)
          · apply hw0_notWin; rw [← hg_eq]
            exact Finset.mem_image.mpr ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, by
              dsimp [wv]; congr 1; ext; dsimp; omega⟩
      -- Check each edge `q j — q (j + 1)`: either `F.Adj (qV j) (qV (j + 1))` or `{q j, q (j + 1)} = {ou, ov}`!
      have hqV_step : ∀ j : Fin (M - 1),
          F.Adj (qV ⟨j.val, by omega⟩) (qV ⟨j.val + 1, by omega⟩) ∨
          (q ⟨j.val, by omega⟩ = ou ∧ q ⟨j.val + 1, by omega⟩ = ov) ∨
          (q ⟨j.val, by omega⟩ = ov ∧ q ⟨j.val + 1, by omega⟩ = ou) := by
        intro j
        have ⟨_, h⟩ := hq_adj j
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨x, y, hx, hy, hadj⟩ | h | h
        · exact False.elim (hq_ne_wstar _ h1)
        · exact False.elim (hq_ne_wstar _ h1)
        · left
          rw [hqV_eq] at hx hy
          rw [Option.some.inj hx, Option.some.inj hy]; exact hadj
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      -- Since `F` is bipartite on `(X, W)` and `qV 0 = x1 ∈ X`, `qV (M - 1) = x2 ∈ X`, and `M - 1 = 2*r - 1` is ODD,
      -- the path `qV` MUST use `{ou, ov}` at least once (and at most once since `q` is injective!)!
      have hqV0 : qV ⟨0, by omega⟩ = x1 := by
        have h1 := hqV_eq ⟨0, by omega⟩; rw [hq0] at h1; dsimp only [toV] at h1
        rw [dif_pos (by omega)] at h1
        exact (Option.some.inj h1).symm.trans hg_0
      have hqVL : qV ⟨M - 1, by omega⟩ = x2 := by
        have h1 := hqV_eq ⟨M - 1, by omega⟩; rw [hqL] at h1; dsimp only [toV] at h1
        rw [dif_pos (by omega)] at h1
        have heq : (⟨M - 2, by omega⟩ : Fin (Lmax + 1)) = ⟨Lmax, by omega⟩ := by ext; show M - 2 = Lmax; omega
        rw [heq] at h1; exact (Option.some.inj h1).symm.trans hg_L
      have hex_uv : ∃ j0 : Fin (M - 1),
          (q ⟨j0.val, by omega⟩ = ou ∧ q ⟨j0.val + 1, by omega⟩ = ov) ∨
          (q ⟨j0.val, by omega⟩ = ov ∧ q ⟨j0.val + 1, by omega⟩ = ou) := by
        by_contra hno; push Not at hno
        let qV' : Fin ((M - 1) + 1) → Fin m := fun i => qV ⟨i.val, by omega⟩
        have hallF : ∀ j : Fin (M - 1), F.Adj (qV' j.castSucc) (qV' j.succ) := by
          intro j
          rcases hqV_step j with hF | h1 | h2
          · exact hF
          · exact False.elim ((hno j).1 h1.1 h1.2)
          · exact False.elim ((hno j).2 h2.1 h2.2)
        have hpar_q := bip_seq_parity hdisj hbip qV' (by show qV ⟨0, by omega⟩ ∈ X; rw [hqV0]; exact hx1) hallF
        have hW : qV ⟨M - 1, by omega⟩ ∈ W := (hpar_q ⟨M - 1, by omega⟩).2 (by dsimp; omega)
        exact Finset.disjoint_left.mp hdisj (by rw [hqVL]; exact hx2) hW
      obtain ⟨j0, hj0⟩ := hex_uv
      -- Because `q` is injective, `j0` is the UNIQUE step using `{ou, ov}`; insert `w0` at `j0` to get a path of length `M = 2*r > Lmax`!
      have huniq : ∀ j : Fin (M - 1), j ≠ j0 → F.Adj (qV ⟨j.val, by omega⟩) (qV ⟨j.val + 1, by omega⟩) := by
        intro j hjj0
        rcases hqV_step j with hF | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hF
        · rcases hj0 with ⟨k1, k2⟩ | ⟨k1, k2⟩
          · exact False.elim (hjj0 (Fin.ext (by have := congrArg Fin.val (hq_inj (h1.trans k1.symm)); dsimp at this; exact this)))
          · have e1 := congrArg Fin.val (hq_inj (h1.trans k2.symm))
            have e2 := congrArg Fin.val (hq_inj (h2.trans k1.symm))
            dsimp at e1 e2; omega
        · rcases hj0 with ⟨k1, k2⟩ | ⟨k1, k2⟩
          · have e1 := congrArg Fin.val (hq_inj (h1.trans k2.symm))
            have e2 := congrArg Fin.val (hq_inj (h2.trans k1.symm))
            dsimp at e1 e2; omega
          · exact False.elim (hjj0 (Fin.ext (by have := congrArg Fin.val (hq_inj (h1.trans k1.symm)); dsimp at this; exact this)))
      let gnew : Fin (M + 1) → Fin m := fun i =>
        if hle : i.val ≤ j0.val then qV ⟨i.val, by omega⟩
        else if heq : i.val = j0.val + 1 then w0
        else qV ⟨i.val - 1, by omega⟩
      have hgnew_inj : Function.Injective gnew := by
        intro a b hab; ext; dsimp only [gnew] at hab
        split_ifs at hab
        · have := congrArg Fin.val (hqV_inj hab); dsimp at this; omega
        · exact False.elim (hqV_ne_w0 _ hab)
        · have := congrArg Fin.val (hqV_inj hab); dsimp at this; omega
        · exact False.elim (hqV_ne_w0 _ hab.symm)
        · omega
        · exact False.elim (hqV_ne_w0 _ hab.symm)
        · have := congrArg Fin.val (hqV_inj hab); dsimp at this; omega
        · exact False.elim (hqV_ne_w0 _ hab)
        · have := congrArg Fin.val (hqV_inj hab); dsimp at this; omega
      have hgnew_adj : ∀ i : Fin M, F.Adj (gnew i.castSucc) (gnew i.succ) := by
        intro i; simp only [gnew, Fin.val_castSucc, Fin.val_succ]
        by_cases h1 : i.val < j0.val
        · rw [dif_pos (by omega), dif_pos (by omega)]
          exact huniq ⟨i.val, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        · by_cases h2 : i.val = j0.val
          · rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            have heq : (⟨i.val, by omega⟩ : Fin M) = ⟨j0.val, by omega⟩ := Fin.ext h2
            rw [heq]
            rcases hj0 with ⟨k1, _⟩ | ⟨k1, _⟩
            · have hqVu : qV ⟨j0.val, by omega⟩ = u := Option.some.inj ((hqV_eq _).symm.trans (k1 ▸ hou_eq))
              rw [hqVu]; exact huw0
            · have hqVv : qV ⟨j0.val, by omega⟩ = v := Option.some.inj ((hqV_eq _).symm.trans (k1 ▸ hov_eq))
              rw [hqVv]; exact hvw0
          · by_cases h3 : i.val = j0.val + 1
            · rw [dif_neg (by omega), dif_pos h3, dif_neg (by omega), dif_neg (by omega)]
              have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin M) = ⟨j0.val + 1, by omega⟩ := by ext; dsimp; omega
              rw [heq]
              rcases hj0 with ⟨_, k2⟩ | ⟨_, k2⟩
              · have hqVv : qV ⟨j0.val + 1, by omega⟩ = v := Option.some.inj ((hqV_eq _).symm.trans (k2 ▸ hov_eq))
                rw [hqVv]; exact hvw0.symm
              · have hqVu : qV ⟨j0.val + 1, by omega⟩ = u := Option.some.inj ((hqV_eq _).symm.trans (k2 ▸ hou_eq))
                rw [hqVu]; exact huw0.symm
            · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
              have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin M) = ⟨(i.val - 1) + 1, by omega⟩ := by ext; dsimp; omega
              rw [heq]
              exact huniq ⟨i.val - 1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      obtain ⟨pnew, hpnew_path, hpnew_len, _⟩ := walk_of_fin_seq gnew hgnew_inj hgnew_adj
      have h0new : gnew ⟨0, Nat.zero_lt_succ M⟩ = x1 := by dsimp only [gnew]; rw [dif_pos (by omega)]; exact hqV0
      have hLnew : gnew ⟨M, Nat.lt_succ_self M⟩ = x2 := by
        dsimp only [gnew]; rw [dif_neg (by omega), dif_neg (by omega)]; exact hqVL
      have hle := hmax (pnew.copy h0new hLnew) (by rw [Walk.isPath_def, Walk.support_copy]; exact hpnew_path.support_nodup)
      simp only [Walk.length_copy] at hle
      omega
    -- Apply Woodall's Hopping Lemma to `Gstar`!
    have hW := woodall_hopping Gstar hM3 hG_cyc hG_noham
    -- By induction on `j`: `w_i ∈ Yb j → 2*i + 1 ∈ wX Gstar j` and `x_i ∈ Xb j \ {z} → 2*i ∈ wY Gstar j`!
    have hinc : ∀ j : ℕ,
        (∀ i : Fin (r - 1), wv i ∈ Yb j → (⟨2 * i.val + 1, by omega⟩ : Fin M) ∈ wX Gstar j) ∧
        (∀ i : Fin r, xv i ∈ Xb j → (⟨2 * i.val, by omega⟩ : Fin M) ∈ wY Gstar j) := by
      intro j
      induction j with
      | zero =>
        refine ⟨fun i hi => False.elim (Finset.notMem_empty _ hi), fun i hi => ?_⟩
        have hzeq : xv i = z := Finset.mem_singleton.mp hi
        exact False.elim (hz_notin (hzeq ▸ Finset.mem_image_of_mem xv (Finset.mem_univ i)))
      | succ j ih =>
        have hYstep : ∀ i : Fin (r - 1), wv i ∈ Yb (j + 1) →
            (⟨2 * i.val + 1, by omega⟩ : Fin M) ∈ wX Gstar (j + 1) := by
          intro i hi
          rw [(hXb_succ j).1] at hi
          obtain ⟨_, x, hx, hadj⟩ := Finset.mem_filter.mp hi
          rw [mem_wX_succ]
          by_cases hxz : x = z
          · left
            subst x
            refine ⟨(Option.some_ne_none _).symm, Or.inr (Or.inr (Or.inl ⟨z, wv i, rfl, ?_, hadj⟩))⟩
            dsimp only [toV]; rw [dif_pos (by omega)]
          · right
            -- `x ∈ Xb j \ {z}` must be `xv i'` for some `i'`!
            have hxXin : x ∈ Xin := by
              have hsub : ∀ k : ℕ, Xb k ⊆ insert z Xin := by
                intro k; induction k with
                | zero => exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
                | succ k ihk =>
                  rw [(hXb_succ k).2]
                  exact Finset.union_subset ihk (fun y hy => by
                    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
                    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem xv (Finset.mem_univ t)))
              rcases Finset.mem_insert.mp (hsub j hx) with h1 | h2
              · exact False.elim (hxz h1)
              · exact h2
            obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hxXin
            refine ⟨⟨2 * i'.val, by omega⟩, ih.2 i' hx, ?_⟩
            refine ⟨fun h => by have := congrArg Fin.val (Option.some.inj h); dsimp at this; omega,
              Or.inr (Or.inr (Or.inl ⟨xv i', wv i, ?_, ?_, hadj⟩))⟩
            · dsimp only [toV]; rw [dif_pos (by omega)]
            · dsimp only [toV]; rw [dif_pos (by omega)]
        have hXstep : ∀ i : Fin r, xv i ∈ Xb (j + 1) →
            (⟨2 * i.val, by omega⟩ : Fin M) ∈ wY Gstar (j + 1) := by
          intro i hi
          rw [(hXb_succ j).2] at hi
          rcases Finset.mem_union.mp hi with hold | hnew
          · exact (wX_mono Gstar j).2 (ih.2 i hold)
          · obtain ⟨i', hi', heq⟩ := Finset.mem_image.mp hnew
            have hEq : i' = i := hxv_inj heq
            subst hEq
            obtain ⟨_, h0, h1, hw1, hw2⟩ := Finset.mem_filter.mp hi'
            rw [mem_wY_succ]
            have hpred : (⟨2 * i'.val, by omega⟩ : Fin M) - 1 = ⟨2 * (i'.val - 1) + 1, by omega⟩ := by
              symm; apply eq_sub_of_add_eq
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M),
                show 2 * (i'.val - 1) + 1 + 1 = 2 * i'.val by omega, Nat.mod_eq_of_lt (by omega : 2 * i'.val < M)]
            have hsucc : (⟨2 * i'.val, by omega⟩ : Fin M) + 1 = ⟨2 * i'.val + 1, by omega⟩ := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : 2 * i'.val + 1 < M)]
            rw [hpred, hsucc]
            exact ⟨hYstep ⟨i'.val - 1, by omega⟩ hw1, hYstep ⟨i'.val, h1⟩ hw2⟩
        exact ⟨hYstep, hXstep⟩
    have ⟨_, hPb, _, _, hPred⟩ := hW r (by omega)
    have hX1_sub_Xr : wX Gstar 1 ⊆ wX Gstar r := (wX_mono_le Gstar (by omega)).1
    -- Split on whether one of `ou, ov` is `none` (`z`) or both are in `Yminus`!
    rcases hou_pos with rfl | ⟨a, rfl, haY⟩
    · rcases hov_pos with rfl | ⟨b, rfl, hbY⟩
      · exact houv rfl
      · have hb_in_X1 : (⟨2 * b.val, by omega⟩ : Fin M) ∈ wX Gstar 1 := by
          rw [mem_wX_succ]
          exact Or.inl ⟨(Option.some_ne_none _).symm, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        have hb1_in_Xr : (⟨2 * b.val, by omega⟩ : Fin M) + 1 ∈ wX Gstar r := by
          have heq : (⟨2 * b.val, by omega⟩ : Fin M) + 1 = ⟨2 * b.val + 1, by omega⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : 2 * b.val + 1 < M)]
          rw [heq]; exact (hinc r).1 b hbY
        exact hPb ⟨2 * b.val, by omega⟩ (hX1_sub_Xr hb_in_X1) hb1_in_Xr
    · rcases hov_pos with rfl | ⟨b, rfl, hbY⟩
      · have ha_in_X1 : (⟨2 * a.val, by omega⟩ : Fin M) ∈ wX Gstar 1 := by
          rw [mem_wX_succ]
          exact Or.inl ⟨(Option.some_ne_none _).symm, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
        have ha1_in_Xr : (⟨2 * a.val, by omega⟩ : Fin M) + 1 ∈ wX Gstar r := by
          have heq : (⟨2 * a.val, by omega⟩ : Fin M) + 1 = ⟨2 * a.val + 1, by omega⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : 2 * a.val + 1 < M)]
          rw [heq]; exact (hinc r).1 a haY
        exact hPb ⟨2 * a.val, by omega⟩ (hX1_sub_Xr ha_in_X1) ha1_in_Xr
      · have hab : (⟨2 * a.val, by omega⟩ : Fin M) ≠ ⟨2 * b.val, by omega⟩ :=
          fun h => houv (congrArg some h)
        have ha1_in_Xr : (⟨2 * a.val, by omega⟩ : Fin M) + 1 ∈ wX Gstar r := by
          have heq : (⟨2 * a.val, by omega⟩ : Fin M) + 1 = ⟨2 * a.val + 1, by omega⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : 2 * a.val + 1 < M)]
          rw [heq]; exact (hinc r).1 a haY
        have hb1_in_Xr : (⟨2 * b.val, by omega⟩ : Fin M) + 1 ∈ wX Gstar r := by
          have heq : (⟨2 * b.val, by omega⟩ : Fin M) + 1 = ⟨2 * b.val + 1, by omega⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega : 2 * b.val + 1 < M)]
          rw [heq]; exact (hinc r).1 b hbY
        have hadj_ab : Gstar.Adj (some ⟨2 * a.val, by omega⟩) (some ⟨2 * b.val, by omega⟩) :=
          ⟨houv, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        exact hPred ⟨2 * a.val, by omega⟩ ⟨2 * b.val, by omega⟩ hab ha1_in_Xr hb1_in_Xr hadj_ab
  refine ⟨Yidx, fun i hadj => ?_, hdisj_ext⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
  exact hYb_mono_le (by omega : 1 ≤ r) (by
    rw [(hXb_succ 0).1]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem wv (Finset.mem_univ i), z, Finset.mem_singleton_self z, hadj⟩)

set_option maxHeartbeats 1200000 in
/-- Lemma 2.5 Part 2 (`hop_spanning_ok`): Bipartite Path Hopping / Spanning `X`-Path Criterion. -/
theorem hop_spanning_ok :
    ∀ (m : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
      (X W : Finset (Fin m)),
      Disjoint X W →
      (∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) →
      ∀ d : ℕ,
        (∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card) →
        ((X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
         (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
          W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card)) →
        ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
          ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 * (X.card - 1) := by
  classical
  intro m F hdec X W hdisj hbip d hdeg hcond x1 hx1 x2 hx2 hx12
  -- Common-neighbour helper: any two vertices in `X` share at least `2*d - W.card` neighbours in `W`
  have hcommon : ∀ u ∈ X, ∀ v ∈ X,
      2 * d - W.card ≤ ((W.filter (F.Adj u)) ∩ (W.filter (F.Adj v))).card := by
    intro u hu v hv
    have h1 := hdeg u hu
    have h2 := hdeg v hv
    have hu_card := Finset.card_union_add_card_inter (W.filter (F.Adj u)) (W.filter (F.Adj v))
    have hsub : (W.filter (F.Adj u)) ∪ (W.filter (F.Adj v)) ⊆ W :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    omega
  -- Existence of at least one `(x1, x2)`-path of length 2
  have hex_len2 : ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 := by
    have hpos : 0 < ((W.filter (F.Adj x1)) ∩ (W.filter (F.Adj x2))).card := by
      have := hcommon x1 hx1 x2 hx2
      rcases hcond with ⟨_, h2d⟩ | ⟨_, h2d, _⟩ <;> omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hwW : w ∈ W := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).1
    have h1w : F.Adj x1 w := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
    have h2w : F.Adj x2 w := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
    refine ⟨Walk.cons h1w (Walk.cons h2w.symm Walk.nil), ?_, rfl⟩
    rw [Walk.isPath_def]; change [x1, w, x2].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨fun h => Finset.disjoint_left.mp hdisj hx1 (h ▸ hwW), hx12⟩,
      fun h => Finset.disjoint_left.mp hdisj hx2 (h.symm ▸ hwW)⟩
  -- Handle `X.card = 2` directly!
  rcases hcond with ⟨hX2, _⟩ | ⟨hX3, h2d, hhop⟩
  · rw [hX2]; exact hex_len2
  -- Now `3 ≤ X.card`! Take a MAXIMUM-LENGTH simple `(x1, x2)`-path in `F`!
  have hlen_le : ∀ p : F.Walk x1 x2, p.IsPath → p.length ≤ 2 * (X.card - 1) := by
    intro p hp
    have ⟨hginj, hg0, hgl, hgadj⟩ := fin_seq_of_walk p hp
    have hpar := bip_seq_parity hdisj hbip (fun i : Fin (p.length + 1) => p.getVert i.val)
      (by show p.getVert 0 ∈ X; rw [p.getVert_zero]; exact hx1) hgadj
    have hpeven : p.length % 2 = 0 := by
      by_contra hodd
      have hw : p.getVert p.length ∈ W := (hpar ⟨p.length, Nat.lt_succ_self _⟩).2 (by dsimp; omega)
      exact Finset.disjoint_left.mp hdisj (by rw [p.getVert_length]; exact hx2) hw
    set r := p.length / 2 + 1
    let Xhit : Finset (Fin m) := (Finset.range r).attach.image
      (fun i => p.getVert (2 * i.1))
    have hXhit_sub : Xhit ⊆ X := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      have hi : i.1 < r := Finset.mem_range.mp i.2
      exact (hpar ⟨2 * i.1, by omega⟩).1 (by dsimp; omega)
    have hXhit_card : Xhit.card = r := by
      rw [Finset.card_image_of_injective _ (fun a b hab => by
        have ha : a.1 < r := Finset.mem_range.mp a.2
        have hb : b.1 < r := Finset.mem_range.mp b.2
        have hval := congrArg Fin.val (hginj (a₁ := ⟨2 * a.1, by omega⟩) (a₂ := ⟨2 * b.1, by omega⟩) hab)
        dsimp at hval; exact Subtype.ext (by omega))]
      simp
    have hle := Finset.card_le_card hXhit_sub
    omega
  let PathLens := (Finset.Icc 2 (2 * (X.card - 1))).filter
    (fun L => ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = L)
  have hPL_ne : PathLens.Nonempty :=
    ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩, hex_len2⟩⟩
  set Lmax := PathLens.max' hPL_ne
  have hLmax_mem := Finset.max'_mem PathLens hPL_ne
  obtain ⟨p, hp_path, hp_len⟩ := (Finset.mem_filter.mp hLmax_mem).2
  have hmax : ∀ p' : F.Walk x1 x2, p'.IsPath → p'.length ≤ Lmax := by
    intro p' hp'
    by_cases h2 : 2 ≤ p'.length
    · exact Finset.le_max' PathLens p'.length
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2, hlen_le p' hp'⟩, ⟨p', hp', rfl⟩⟩)
    · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hLmax_mem).1).1; omega
  -- If `Lmax = 2 * (X.card - 1)`, we are DONE!
  by_cases hdone : Lmax = 2 * (X.card - 1)
  · exact ⟨p, hp_path, hp_len.trans hdone⟩
  -- Otherwise `Lmax < 2 * (X.card - 1)`, derive a contradiction!
  exfalso
  have ⟨hginj, hg0, hgl, hgadj⟩ := fin_seq_of_walk p hp_path
  let g : Fin (Lmax + 1) → Fin m := fun i => p.getVert i.val
  have hg_inj : Function.Injective g := fun a b hab => by
    have h := congrArg Fin.val (hginj (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab)
    exact Fin.ext h
  have hg_0 : g ⟨0, by omega⟩ = x1 := hg0
  have hg_L : g ⟨Lmax, by omega⟩ = x2 := by
    have hlen : p.length = Lmax := hp_len
    show p.getVert Lmax = x2; rw [← hlen]; exact p.getVert_length
  have hg_adj : ∀ i : Fin Lmax, F.Adj (g i.castSucc) (g i.succ) := fun i =>
    hgadj ⟨i.val, by omega⟩
  have hpar := bip_seq_parity hdisj hbip g (hg_0.symm ▸ hx1) hg_adj
  have hLeven : Lmax % 2 = 0 := by
    by_contra hodd
    exact Finset.disjoint_left.mp hdisj (hg_L.symm ▸ hx2) ((hpar ⟨Lmax, by omega⟩).2 (by dsimp; omega))
  set r := Lmax / 2 + 1
  have hr2 : 2 ≤ r := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hLmax_mem).1).1; omega
  have hr_lt : r < X.card := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hLmax_mem).1).2; omega
  have hLmax_eq : Lmax = 2 * r - 2 := by omega
  let xv : Fin r → Fin m := fun i => g ⟨2 * i.val, by omega⟩
  let wv : Fin (r - 1) → Fin m := fun i => g ⟨2 * i.val + 1, by omega⟩
  have hxv_X : ∀ i : Fin r, xv i ∈ X := fun i => (hpar ⟨2 * i.val, by omega⟩).1 (by dsimp; omega)
  have hwv_W : ∀ i : Fin (r - 1), wv i ∈ W := fun i => (hpar ⟨2 * i.val + 1, by omega⟩).2 (by dsimp; omega)
  have hxv_inj : Function.Injective xv := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val (hg_inj hab); dsimp at this; omega)
  have hwv_inj : Function.Injective wv := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val (hg_inj hab); dsimp at this; omega)
  have hxv_adj_r : ∀ i : Fin (r - 1), F.Adj (xv ⟨i.val, by omega⟩) (wv i) := fun i =>
    hg_adj ⟨2 * i.val, by omega⟩
  have hwv_adj_r : ∀ i : Fin (r - 1), F.Adj (wv i) (xv ⟨i.val + 1, by omega⟩) := fun i =>
    hg_adj ⟨2 * i.val + 1, by omega⟩
  let Xin : Finset (Fin m) := Finset.univ.image xv
  let Win : Finset (Fin m) := Finset.univ.image wv
  let Wout : Finset (Fin m) := W \ Win
  have hXin_card : Xin.card = r := by rw [Finset.card_image_of_injective _ hxv_inj, Finset.card_univ, Fintype.card_fin]
  have hWin_card : Win.card = r - 1 := by rw [Finset.card_image_of_injective _ hwv_inj, Finset.card_univ, Fintype.card_fin]
  have hWin_sub : Win ⊆ W := fun u hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hwv_W i
  have hXin_sub : Xin ⊆ X := fun u hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hxv_X i
  -- Pick `z ∈ X \ Xin`
  have hXz_ne : (X \ Xin).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hXin_sub, hXin_card]; omega
  obtain ⟨z, hz_sdiff⟩ := hXz_ne
  have hzX : z ∈ X := (Finset.mem_sdiff.mp hz_sdiff).1
  have hz_notin : z ∉ Xin := (Finset.mem_sdiff.mp hz_sdiff).2
  -- Define Bipartite Hopping sets `Xb j` and `Yb j`
  obtain ⟨Yidx, hYidx_cov, hdisj_ext⟩ :=
    bip_disjoint_ext F hdisj hbip hx1 hx2 hx12 hr2 p hp_path (hp_len.trans hLmax_eq)
      (fun p' hp' => (hmax p' hp').trans (le_of_eq hLmax_eq)) hzX hz_notin
  let Y : Finset (Fin m) := Yidx.image wv
  let Yminus : Finset (Fin m) := Yidx.image (fun i => xv ⟨i.val, by omega⟩)
  have hY_sub_Win : Y ⊆ Win := fun w hw => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact Finset.mem_image_of_mem wv (Finset.mem_univ i)
  have hY_card : Y.card = Yidx.card := Finset.card_image_of_injective _ hwv_inj
  have hYminus_card : Yminus.card = Y.card := by
    rw [hY_card]
    exact Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
      have := congrArg Fin.val (hxv_inj hab); dsimp at this; exact this))
  have hz_not_Yminus : z ∉ Yminus := by
    intro hz'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz'
    exact hz_notin (hi ▸ Finset.mem_image_of_mem xv (Finset.mem_univ _))
  set s := Y.card
  by_cases hs0 : s = 0
  · have hY_empty : Y = ∅ := Finset.card_eq_zero.mp hs0
    have hz_Wout : W.filter (F.Adj z) ⊆ Wout := by
      intro w hw
      have ⟨hwW, hzw⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_sdiff.mpr ⟨hwW, fun hwWin => ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwWin
      have hmem : wv i ∈ Y := Finset.mem_image_of_mem wv (hYidx_cov i hzw)
      rw [hY_empty] at hmem; exact Finset.notMem_empty _ hmem
    have h0_ge2 : 2 ≤ ((W.filter (F.Adj z)) ∩ (W.filter (F.Adj (xv ⟨0, by omega⟩)))).card := by
      have := hcommon z hzX (xv ⟨0, by omega⟩) (hxv_X ⟨0, by omega⟩); omega
    have h1_ge2 : 2 ≤ ((W.filter (F.Adj z)) ∩ (W.filter (F.Adj (xv ⟨1, by omega⟩)))).card := by
      have := hcommon z hzX (xv ⟨1, by omega⟩) (hxv_X ⟨1, by omega⟩); omega
    obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) h0_ge2)
    have h1_er : 0 < (((W.filter (F.Adj z)) ∩ (W.filter (F.Adj (xv ⟨1, by omega⟩)))).erase u1).card := by
      have := Finset.card_erase_le (a := u1) (s := (W.filter (F.Adj z)) ∩ (W.filter (F.Adj (xv ⟨1, by omega⟩))))
      have h2 := Finset.pred_card_le_card_erase (a := u1) (s := (W.filter (F.Adj z)) ∩ (W.filter (F.Adj (xv ⟨1, by omega⟩))))
      omega
    obtain ⟨u2, hu2_er⟩ := Finset.card_pos.mp h1_er
    have hu21 : u2 ≠ u1 := (Finset.mem_erase.mp hu2_er).1
    have hu2 := Finset.mem_of_mem_erase hu2_er
    have hu1_z : F.Adj z u1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu1).1).2
    have hu1_x0 : F.Adj (xv ⟨0, by omega⟩) u1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu1).2).2
    have hu2_z : F.Adj z u2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu2).1).2
    have hu2_x1 : F.Adj (xv ⟨1, by omega⟩) u2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu2).2).2
    have hu1_Wout : u1 ∈ Wout := hz_Wout (Finset.mem_inter.mp hu1).1
    have hu2_Wout : u2 ∈ Wout := hz_Wout (Finset.mem_inter.mp hu2).1
    -- Replace `g 0 — g 1 — g 2` by `g 0 — u1 — z — u2 — g 2`, giving a path of length `Lmax + 2`!
    let gnew : Fin (Lmax + 3) → Fin m := fun i =>
      if i.val = 0 then g ⟨0, by omega⟩
      else if i.val = 1 then u1
      else if i.val = 2 then z
      else if i.val = 3 then u2
      else g ⟨i.val - 2, by omega⟩
    have hu_not_g : ∀ u ∈ Wout, ∀ k : Fin (Lmax + 1), g k ≠ u := by
      intro u hu k heq
      have huW : u ∈ W := (Finset.mem_sdiff.mp hu).1
      have huN : u ∉ Win := (Finset.mem_sdiff.mp hu).2
      by_cases hk2 : k.val % 2 = 0
      · exact Finset.disjoint_left.mp hdisj ((hpar k).1 hk2) (heq ▸ huW)
      · apply huN; rw [← heq]
        exact Finset.mem_image.mpr ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, by
          dsimp [wv]; congr 1; ext; dsimp; omega⟩
    have hz_not_g : ∀ k : Fin (Lmax + 1), g k ≠ z := by
      intro k heq
      by_cases hk2 : k.val % 2 = 0
      · apply hz_notin; rw [← heq]
        exact Finset.mem_image.mpr ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, by
          dsimp [xv]; congr 1; ext; dsimp; omega⟩
      · exact Finset.disjoint_left.mp hdisj hzX (heq ▸ (hpar k).2 (by omega))
    have hgnew_inj : Function.Injective gnew := by
      intro a b hab; ext; dsimp only [gnew] at hab
      split_ifs at hab
      · omega
      · exact False.elim (hu_not_g u1 hu1_Wout _ hab)
      · exact False.elim (hz_not_g _ hab)
      · exact False.elim (hu_not_g u2 hu2_Wout _ hab)
      · have := congrArg Fin.val (hg_inj hab); dsimp at this; omega
      · exact False.elim (hu_not_g u1 hu1_Wout _ hab.symm)
      · omega
      · exact False.elim (Finset.disjoint_left.mp hdisj hzX (hab ▸ (Finset.mem_sdiff.mp hu1_Wout).1))
      · exact False.elim (hu21 hab.symm)
      · exact False.elim (hu_not_g u1 hu1_Wout _ hab.symm)
      · exact False.elim (hz_not_g _ hab.symm)
      · exact False.elim (Finset.disjoint_left.mp hdisj hzX (hab.symm ▸ (Finset.mem_sdiff.mp hu1_Wout).1))
      · omega
      · exact False.elim (Finset.disjoint_left.mp hdisj hzX (hab.symm ▸ (Finset.mem_sdiff.mp hu2_Wout).1))
      · exact False.elim (hz_not_g _ hab.symm)
      · exact False.elim (hu_not_g u2 hu2_Wout _ hab.symm)
      · exact False.elim (hu21 hab)
      · exact False.elim (Finset.disjoint_left.mp hdisj hzX (hab ▸ (Finset.mem_sdiff.mp hu2_Wout).1))
      · omega
      · exact False.elim (hu_not_g u2 hu2_Wout _ hab.symm)
      · have := congrArg Fin.val (hg_inj hab); dsimp at this; omega
      · exact False.elim (hu_not_g u1 hu1_Wout _ hab)
      · exact False.elim (hz_not_g _ hab)
      · exact False.elim (hu_not_g u2 hu2_Wout _ hab)
      · have := congrArg Fin.val (hg_inj hab); dsimp at this; omega
    have hgnew_adj : ∀ i : Fin (Lmax + 2), F.Adj (gnew i.castSucc) (gnew i.succ) := by
      intro i; simp only [gnew, Fin.val_castSucc, Fin.val_succ]
      by_cases h0 : i.val = 0
      · rw [if_pos h0, if_neg (by omega), if_pos (by omega)]; exact hu1_x0
      · by_cases h1 : i.val = 1
        · rw [if_neg h0, if_pos h1, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; exact hu1_z.symm
        · by_cases h2 : i.val = 2
          · rw [if_neg h0, if_neg h1, if_pos h2, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            exact hu2_z
          · by_cases h3 : i.val = 3
            · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3,
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              have heq : (⟨i.val + 1 - 2, by omega⟩ : Fin (Lmax + 1)) = ⟨2, by omega⟩ := by ext; dsimp; omega
              rw [heq]; exact hu2_x1.symm
            · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3,
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              have heq : (⟨i.val + 1 - 2, by omega⟩ : Fin (Lmax + 1)) = ⟨(i.val - 2) + 1, by omega⟩ := by ext; dsimp; omega
              rw [heq]; exact hg_adj ⟨i.val - 2, by omega⟩
    obtain ⟨pnew, hpnew_path, hpnew_len, _⟩ := walk_of_fin_seq gnew hgnew_inj hgnew_adj
    have h0new : gnew ⟨0, by omega⟩ = x1 := by dsimp only [gnew]; rw [if_pos rfl]; exact hg_0
    have hLnew : gnew ⟨Lmax + 2, by omega⟩ = x2 := by
      dsimp only [gnew]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have heq : (⟨Lmax + 2 - 2, by omega⟩ : Fin (Lmax + 1)) = ⟨Lmax, by omega⟩ := by ext; dsimp; omega
      rw [heq]; exact hg_L
    have hle := hmax (pnew.copy h0new hLnew) (by rw [Walk.isPath_def, Walk.support_copy]; exact hpnew_path.support_nodup)
    simp only [Walk.length_copy] at hle
    omega
  · -- `1 ≤ s ≤ r - 1`: sum pairwise disjoint external neighbourhoods in `Wout`!
    have hs1 : 1 ≤ s := by omega
    have hs_le : s ≤ r - 1 := by
      calc s = Y.card := rfl
        _ ≤ Win.card := Finset.card_le_card hY_sub_Win
        _ = r - 1 := hWin_card
    have hW_ge_d : d ≤ W.card := by
      calc d ≤ (W.filter (F.Adj x1)).card := hdeg x1 hx1
        _ ≤ W.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hWout_card : Wout.card = W.card - (r - 1) := by
      rw [Finset.card_sdiff_of_subset hWin_sub, hWin_card]
    have hdisj_sum : (∑ u ∈ insert z Yminus, (Wout.filter (F.Adj u)).card) ≤ Wout.card := by
      rw [← Finset.card_biUnion (fun u hu v hv huv => hdisj_ext u hu v hv huv)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
    rw [Finset.sum_insert hz_not_Yminus] at hdisj_sum
    have hz_Wout_ge : d - s ≤ (Wout.filter (F.Adj z)).card := by
      have hsub : W.filter (F.Adj z) ⊆ (Wout.filter (F.Adj z)) ∪ Y := by
        intro w hw
        have ⟨hwW, hzw⟩ := Finset.mem_filter.mp hw
        by_cases hwWin : w ∈ Win
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwWin
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem wv (hYidx_cov i hzw))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwW, hwWin⟩, hzw⟩)
      have h1 := hdeg z hzX
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hY_Wout_ge : s * (d - (r - 1)) ≤ ∑ u ∈ Yminus, (Wout.filter (F.Adj u)).card := by
      calc s * (d - (r - 1)) = ∑ _u ∈ Yminus, (d - (r - 1)) := by simp [hYminus_card, s]
        _ ≤ ∑ u ∈ Yminus, (Wout.filter (F.Adj u)).card := by
          apply Finset.sum_le_sum
          intro u hu
          have huX : u ∈ X := by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hxv_X ⟨i.val, by omega⟩
          have hsub : W.filter (F.Adj u) ⊆ (Wout.filter (F.Adj u)) ∪ Win := by
            intro w hw
            have ⟨hwW, huw⟩ := Finset.mem_filter.mp hw
            by_cases hwWin : w ∈ Win
            · exact Finset.mem_union_right _ hwWin
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwW, hwWin⟩, huw⟩)
          have h1 := hdeg u huX
          have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          omega
    -- Pure integer arithmetic contradiction from `(d - s) + s*(d - t) ≤ W.card - t`!
    set t := r - 1
    set nu := X.card
    have ht_le : t ≤ nu - 2 := by omega
    have hd_ge : nu - 1 ≤ d := by
      by_contra hlt; push Not at hlt
      have h1 : (nu - 1) * (d + 2) ≤ (nu - 1) * nu := Nat.mul_le_mul_left _ (by omega)
      have h2 : W.card + 2 < nu := by omega
      have h3 : d + 3 ≤ nu := by omega
      have h4 : (nu - 1) * (d + 2) + (nu - 1) ≤ (nu - 1) * nu := by
        calc (nu - 1) * (d + 2) + (nu - 1) = (nu - 1) * (d + 3) := by ring
          _ ≤ (nu - 1) * nu := Nat.mul_le_mul_left _ h3
      omega
    have htotal : (d - s) + s * (d - t) ≤ W.card - t := by omega
    have hs_le_d : s ≤ d := by omega
    have ht_le_d : t ≤ d := by omega
    have ht_le_W : t ≤ W.card := by omega
    have hstep1 : (s + 1) * d + t ≤ s + s * t + W.card := by
      have hmul : s * (d - t) + s * t = s * d := by rw [← Nat.mul_add, Nat.sub_add_cancel ht_le_d]
      have hsd : (s + 1) * d = s * d + d := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hmono_t : (s - 1) * t ≤ (s - 1) * (nu - 2) := Nat.mul_le_mul_left _ ht_le
    have hlin : (s + 1) * d + (nu - 2) ≤ s + s * (nu - 2) + W.card := by
      have heq1 : (s - 1) * t + t = s * t := by
        have : s - 1 + 1 = s := by omega
        calc (s - 1) * t + t = (s - 1 + 1) * t := by rw [Nat.add_mul, Nat.one_mul]
          _ = s * t := by rw [this]
      have heq2 : (s - 1) * (nu - 2) + (nu - 2) = s * (nu - 2) := by
        have : s - 1 + 1 = s := by omega
        calc (s - 1) * (nu - 2) + (nu - 2) = (s - 1 + 1) * (nu - 2) := by rw [Nat.add_mul, Nat.one_mul]
          _ = s * (nu - 2) := by rw [this]
      omega
    -- Rewrite in `ℤ` so `nlinarith` closes the affine combination of `s = 1` and `s = nu - 2` in 1 line!
    have hlinZ : ((s : ℤ) + 1) * (d : ℤ) + ((nu : ℤ) - 2) ≤ (s : ℤ) + (s : ℤ) * ((nu : ℤ) - 2) + (W.card : ℤ) := by
      have := Int.ofNat_le.mpr hlin
      push_cast [Nat.cast_sub (by omega : 2 ≤ nu)] at this
      linarith
    have h2dZ : (W.card : ℤ) + 2 ≤ 2 * (d : ℤ) := by exact_mod_cast h2d
    have hhopZ : (W.card : ℤ) + 2 + ((nu : ℤ) - 1) * (nu : ℤ) < ((nu : ℤ) - 1) * ((d : ℤ) + 2) + (nu : ℤ) := by
      have := Int.ofNat_lt.mpr hhop
      push_cast [Nat.cast_sub (by omega : 1 ≤ nu)] at this
      linarith
    have hs1Z : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs1
    have hs2Z : (s : ℤ) ≤ (nu : ℤ) - 2 := by
      have : s ≤ nu - 2 := by omega
      have := Int.ofNat_le.mpr this
      push_cast [Nat.cast_sub (by omega : 2 ≤ nu)] at this
      linarith
    nlinarith


/-- Monotonicity of the `H2` hop-spanning condition in `nu` (`2 ≤ nu ≤ nu_max`). -/
lemma hop_mono {nu_max nu w d : ℕ}
    (h3 : 3 ≤ nu_max) (h2d : w + 2 ≤ 2 * d)
    (hhop : w + 2 + (nu_max - 1) * nu_max < (nu_max - 1) * (d + 2) + nu_max)
    (hnu2 : 2 ≤ nu) (hnule : nu ≤ nu_max) :
    (nu = 2 ∧ w + 1 ≤ 2 * d) ∨
    (3 ≤ nu ∧ w + 2 ≤ 2 * d ∧ w + 2 + (nu - 1) * nu < (nu - 1) * (d + 2) + nu) := by
  by_cases h2 : nu = 2
  · left; exact ⟨h2, by omega⟩
  · right
    refine ⟨by omega, h2d, ?_⟩
    by_cases hmax : nu_max = 3
    · have : nu = 3 := by omega
      subst this; subst hmax; exact hhop
    · -- Concave quadratic on `[3, nu_max]` in `ℤ`!
      have h2dZ : (w : ℤ) + 2 ≤ 2 * (d : ℤ) := by exact_mod_cast h2d
      have hhopZ : (w : ℤ) + 2 + ((nu_max : ℤ) - 1) * (nu_max : ℤ) <
          ((nu_max : ℤ) - 1) * ((d : ℤ) + 2) + (nu_max : ℤ) := by
        have := Int.ofNat_lt.mpr hhop
        push_cast [Nat.cast_sub (by omega : 1 ≤ nu_max)] at this; linarith
      have hnu3Z : (3 : ℤ) ≤ (nu : ℤ) := by exact_mod_cast (by omega : 3 ≤ nu)
      have hleZ : (nu : ℤ) ≤ (nu_max : ℤ) := by exact_mod_cast hnule
      have hgt3Z : (0 : ℤ) < (nu_max : ℤ) - 3 := by
        have : 3 < nu_max := by omega
        have := Int.ofNat_lt.mpr this; linarith
      have hQ3 : (0 : ℤ) < (3 - 1) * ((d : ℤ) + 2) + 3 - ((w : ℤ) + 2 + (3 - 1) * 3) := by linarith
      have hQm : (0 : ℤ) < ((nu_max : ℤ) - 1) * ((d : ℤ) + 2) + (nu_max : ℤ) -
          ((w : ℤ) + 2 + ((nu_max : ℤ) - 1) * (nu_max : ℤ)) := by linarith
      have hident : ((nu_max : ℤ) - 3) * (((nu : ℤ) - 1) * ((d : ℤ) + 2) + (nu : ℤ) -
            ((w : ℤ) + 2 + ((nu : ℤ) - 1) * (nu : ℤ))) =
          ((nu_max : ℤ) - (nu : ℤ)) * ((3 - 1) * ((d : ℤ) + 2) + 3 - ((w : ℤ) + 2 + (3 - 1) * 3)) +
          ((nu : ℤ) - 3) * (((nu_max : ℤ) - 1) * ((d : ℤ) + 2) + (nu_max : ℤ) -
            ((w : ℤ) + 2 + ((nu_max : ℤ) - 1) * (nu_max : ℤ))) +
          ((nu_max : ℤ) - 3) * ((nu : ℤ) - 3) * ((nu_max : ℤ) - (nu : ℤ)) := by ring
      have hpos : (0 : ℤ) < ((nu : ℤ) - 1) * ((d : ℤ) + 2) + (nu : ℤ) -
          ((w : ℤ) + 2 + ((nu : ℤ) - 1) * (nu : ℤ)) := by
        have hp1 : 0 ≤ ((nu_max : ℤ) - (nu : ℤ)) * ((3 - 1) * ((d : ℤ) + 2) + 3 - ((w : ℤ) + 2 + (3 - 1) * 3)) :=
          mul_nonneg (by linarith) (le_of_lt hQ3)
        have hp2 : 0 ≤ ((nu : ℤ) - 3) * (((nu_max : ℤ) - 1) * ((d : ℤ) + 2) + (nu_max : ℤ) -
            ((w : ℤ) + 2 + ((nu_max : ℤ) - 1) * (nu_max : ℤ))) :=
          mul_nonneg (by linarith) (le_of_lt hQm)
        have hp3 : 0 ≤ ((nu_max : ℤ) - 3) * ((nu : ℤ) - 3) * ((nu_max : ℤ) - (nu : ℤ)) :=
          mul_nonneg (mul_nonneg (le_of_lt hgt3Z) (by linarith)) (by linarith)
        have hpos_mul : 0 < ((nu_max : ℤ) - 3) * (((nu : ℤ) - 1) * ((d : ℤ) + 2) + (nu : ℤ) -
            ((w : ℤ) + 2 + ((nu : ℤ) - 1) * (nu : ℤ))) := by
          by_cases h3eq : (nu : ℤ) = 3
          · rw [h3eq]; nlinarith
          · have hgt : 0 < (nu : ℤ) - 3 := by omega
            have : 0 < ((nu : ℤ) - 3) * (((nu_max : ℤ) - 1) * ((d : ℤ) + 2) + (nu_max : ℤ) -
                ((w : ℤ) + 2 + ((nu_max : ℤ) - 1) * (nu_max : ℤ))) := mul_pos hgt hQm
            linarith
        nlinarith
      have hltZ : ((w + 2 + (nu - 1) * nu : ℕ) : ℤ) < (((nu - 1) * (d + 2) + nu : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ nu)]; linarith
      exact Int.ofNat_lt.mp hltZ

/-- Convenience wrapper for `H2` (`hop_spanning_ok`): returns a `Nodup` `G`-chain `l : List (Fin N)`
of length `2 * X.card - 1` inside `X ∪ W` from `x1` to `x2`! -/
lemma hop_path
    (hH2 : ∀ (m : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
      (X W : Finset (Fin m)), Disjoint X W →
      (∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) →
      ∀ d : ℕ, (∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card) →
        ((X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
         (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
          W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card)) →
        ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
          ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 * (X.card - 1))
    {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {X W : Finset (Fin N)} (hdisj : Disjoint X W)
    {d : ℕ} (hdeg : ∀ x ∈ X, d ≤ (W.filter (G.Adj x)).card)
    (hhop : (X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
      (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
        W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card))
    {x1 x2 : Fin N} (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hx12 : x1 ≠ x2) :
    ∃ l : List (Fin N), l.length = 2 * X.card - 1 ∧ l.Nodup ∧
      (∀ v ∈ l, v ∈ X ∪ W) ∧ l.IsChain G.Adj ∧
      ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2 := by
  classical
  let F : SimpleGraph (Fin N) :=
    { Adj := fun u v => ((u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) ∧ G.Adj u v
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩), h2.symm⟩⟩
      loopless := ⟨fun _ ⟨_, h⟩ => G.loopless.irrefl _ h⟩ }
  have hFdeg : ∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card := by
    intro x hx
    have heq : W.filter (F.Adj x) = W.filter (G.Adj x) := by
      ext w; simp only [Finset.mem_filter, F]
      exact ⟨fun ⟨hw, _, hg⟩ => ⟨hw, hg⟩, fun ⟨hw, hg⟩ => ⟨hw, Or.inl ⟨hx, hw⟩, hg⟩⟩
    rw [heq]; exact hdeg x hx
  obtain ⟨p, hp_path, hp_len⟩ := hH2 N F X W hdisj (fun _ _ h => h.1) d hFdeg hhop x1 hx1 x2 hx2 hx12
  have hX2 : 2 ≤ X.card := by rcases hhop with ⟨h, _⟩ | ⟨h, _, _⟩ <;> omega
  have hlen : p.support.length = 2 * X.card - 1 := by rw [Walk.length_support, hp_len]; omega
  have hne : p.support ≠ [] := Walk.support_ne_nil p
  have hsub : ∀ v ∈ p.support, v ∈ X ∪ W := by
    intro v hv
    by_cases hv1 : v = x1
    · exact hv1 ▸ Finset.mem_union_left _ hx1
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hch := p.isChain_adj_support
      by_cases hi0 : i = 0
      · subst hi0
        have h0 : p.support[0] = x1 := by rw [← List.head_eq_getElem hne]; exact Walk.head_support p
        exact False.elim (hv1 h0)
      · have hadj := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
        have h1 : (F.Adj (p.support[i - 1]'(by omega)) (p.support[i]'hi)) := by
          simpa [show i - 1 + 1 = i by omega] using hadj
        rcases h1.1 with ⟨_, hw⟩ | ⟨_, hx⟩
        · exact Finset.mem_union_right _ hw
        · exact Finset.mem_union_left _ hx
  have hchG : p.support.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    exact (List.isChain_iff_getElem.mp p.isChain_adj_support i hi).2
  exact ⟨p.support, hlen, hp_path.support_nodup, hsub, hchG, hne, Walk.head_support p, Walk.getLast_support p⟩


/-- Direct list-form `hop_path` specialized to `hop_spanning_ok`. -/
lemma hop_path_list {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {X W : Finset (Fin N)} (hdisj : Disjoint X W)
    {d : ℕ} (hdeg : ∀ x ∈ X, d ≤ (W.filter (G.Adj x)).card)
    (hhop : (X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
      (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
        W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card))
    {x1 x2 : Fin N} (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hx12 : x1 ≠ x2) :
    ∃ l : List (Fin N), l.length = 2 * X.card - 1 ∧ l.Nodup ∧
      (∀ v ∈ l, v ∈ X ∪ W) ∧ l.IsChain G.Adj ∧
      ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2 := by
  classical
  exact hop_path (fun m F _ X W hd hb d hdeg hc x1 hx1 x2 hx2 hne =>
    hop_spanning_ok m F X W hd hb d hdeg hc x1 hx1 x2 hx2 hne) hdisj hdeg hhop hx1 hx2 hx12

end HopSpanning

/- === Bundled from Thm2_Common.lean === -/

namespace Thm2Common

open SimpleGraph Finset
open scoped Classical

/-- Construct `cycleGraph L ⊑ G` from an injective cyclic sequence `f : Fin L → V` (`3 ≤ L`). -/
lemma cycle_of_fin_seq {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL3 : 3 ≤ L) (f : Fin L → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hab
  have hab' : (a - b : Fin L) = 1 ∨ (b - a : Fin L) = 1 := by
    cases L with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ m => exact hab
  rcases hab' with h | h
  · have ha : a = b + 1 := by rw [add_comm, ← h, sub_add_cancel]
    rw [ha]; exact (hf_adj b).symm
  · have hb : b = a + 1 := by rw [add_comm, ← h, sub_add_cancel]
    rw [hb]; exact hf_adj a

/-- Extract an injective cyclic sequence `f : Fin L → V` from `cycleGraph L ⊑ G` (`3 ≤ L`). -/
lemma fin_seq_of_cycle {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL3 : 3 ≤ L) (hC : cycleGraph L ⊑ G) :
    ∃ f : Fin L → V, Function.Injective f ∧ ∀ i : Fin L, G.Adj (f i) (f (i + 1)) := by
  obtain ⟨emb⟩ := hC
  refine ⟨emb.toHom, emb.injective', ?_⟩
  intro i
  apply emb.toHom.map_rel
  show (cycleGraph L).Adj i (i + 1)
  have h1 : (i + 1 : Fin L) - i = 1 := add_sub_cancel_left i 1
  cases L with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m => exact Or.inr h1

/-- Construct `cycleGraph L ⊑ G` from a `Nodup` list `l` of length `L ≥ 3` forming a `G`-chain
whose last element is `G`-adjacent to its head. -/
lemma cycle_of_list {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL3 : 3 ≤ L)
    (l : List V) (hlen : l.length = L) (hnodup : l.Nodup)
    (hchain : l.IsChain G.Adj)
    (hwrap : G.Adj (l.getLast (by intro h; simp [h] at hlen; omega))
                   (l.head (by intro h; simp [h] at hlen; omega))) :
    cycleGraph L ⊑ G := by
  have : NeZero L := ⟨by omega⟩
  have hne : l ≠ [] := by intro h; simp [h] at hlen; omega
  let f : Fin L → V := fun i => l[i.val]'(by omega)
  have hfinj : Function.Injective f := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
  refine cycle_of_fin_seq hL3 f hfinj (fun i => ?_)
  have hiL := i.isLt
  by_cases hil : i.val = L - 1
  · have hi1 : (i + 1 : Fin L).val = 0 := by
      simp [Fin.val_add, hil, Nat.mod_eq_of_lt (by omega : 1 < L), show L - 1 + 1 = L by omega]
    have hlast : f i = l.getLast hne := by
      rw [List.getLast_eq_getElem]; show l[i.val]'(by omega) = l[l.length - 1]'(by omega); congr 1; omega
    have hhead : f (i + 1) = l.head hne := by
      rw [List.head_eq_getElem]; show l[(i + 1 : Fin L).val]'(by omega) = l[0]'(by omega); congr 1
    rw [hlast, hhead]; exact hwrap
  · have hi1 : (i + 1 : Fin L).val = i.val + 1 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : i.val + 1 < L)]
    have hstep := List.isChain_iff_getElem.mp hchain i.val (by omega)
    simpa only [f, hi1] using hstep

/-- `IsChain` for appending two nonempty lists: requires both chains and the junction edge. -/
lemma isChain_append_of_ne_nil {α : Type*} {R : α → α → Prop} {l1 l2 : List α}
    (h1 : l1 ≠ []) (h2 : l2 ≠ []) (hc1 : l1.IsChain R) (hc2 : l2.IsChain R)
    (hj : R (l1.getLast h1) (l2.head h2)) : (l1 ++ l2).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hc1, hc2, fun a ha b hb => ?_⟩
  rw [List.getLast?_eq_some_getLast h1] at ha
  rw [List.head?_eq_some_head h2] at hb
  rw [← Option.some.inj ha, ← Option.some.inj hb]; exact hj

/-- Any `Nodup` list inside a `G`-clique forms a `G`-chain. -/
lemma isChain_of_clique {V : Type*} {G : SimpleGraph V} {A : Finset V}
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    {l : List V} (hnodup : l.Nodup) (hmem : ∀ x ∈ l, x ∈ A) : l.IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hne : l[i] ≠ l[i + 1] := fun h => by
    have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
  exact hA _ (hmem _ (List.getElem_mem _)) _ (hmem _ (List.getElem_mem _)) hne

/-- Extract an injective `Fin r → α` into any `S : Finset α` with `r ≤ S.card`. -/
lemma finset_choose_seq {α : Type*} (S : Finset α) {r : ℕ} (hr : r ≤ S.card) :
    ∃ f : Fin r → α, Function.Injective f ∧ ∀ i : Fin r, f i ∈ S := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hr
  let e : Fin r ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  exact ⟨fun i => (e i).val, fun a b hab => e.injective (Subtype.ext hab), fun i => hTS (e i).property⟩

/-- Extract a `Nodup` list of length `r` inside any `S : Finset α` with `r ≤ S.card`. -/
lemma finset_choose_list {α : Type*} (S : Finset α) {r : ℕ} (hr : r ≤ S.card) :
    ∃ l : List α, l.length = r ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ S := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hr
  exact ⟨T.toList, by rw [Finset.length_toList, hTcard], T.nodup_toList, fun x hx => hTS (Finset.mem_toList.mp hx)⟩

/-- Pick two distinct elements from a `Finset` of cardinality at least `2`. -/
lemma exists_two_mem {α : Type*} {S : Finset α} (hS : 2 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h1 : 0 < (S.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h1
  exact ⟨u, hu, v, Finset.mem_of_mem_erase hv, (Finset.mem_erase.mp hv).1.symm⟩

/-- A `G`-clique in a `C_n`-free graph (`3 ≤ n`) has cardinality at most `n - 1`. -/
lemma clique_card_le {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn3 : 3 ≤ n)
    (hfree : ¬ (cycleGraph n ⊑ G)) {A : Finset V}
    (hcl : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v) : A.card ≤ n - 1 := by
  by_contra hgt; push Not at hgt
  obtain ⟨l, hlen, hnodup, hmem⟩ := finset_choose_list A (by omega : n ≤ A.card)
  have hne : l ≠ [] := by intro h; simp [h] at hlen; omega
  have hwrap : G.Adj (l.getLast hne) (l.head hne) := by
    apply hcl _ (hmem _ (List.getLast_mem hne)) _ (hmem _ (List.head_mem hne))
    intro h
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at h
    have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
  exact hfree (cycle_of_list hn3 l hlen hnodup (isChain_of_clique hcl hnodup hmem) hwrap)

/-- Inside a `G`-clique `A`, build a `Nodup` `G`-chain of length `r` (`2 ≤ r ≤ A.card`)
starting at `u ∈ A` and ending at `v ∈ A` (`u ≠ v`). -/
lemma clique_path_list {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (hA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    {r : ℕ} (hr2 : 2 ≤ r) (hrA : r ≤ A.card) :
    ∃ l : List V, l.length = r ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ A) ∧ l.IsChain G.Adj ∧
      ∃ hne : l ≠ [], l.head hne = u ∧ l.getLast hne = v := by
  have hrem : r - 2 ≤ (A \ {u, v}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)),
      Finset.card_pair huv]; omega
  obtain ⟨mid, hmlen, hmnodup, hmmem⟩ := finset_choose_list (A \ {u, v}) hrem
  let l := u :: mid ++ [v]
  have hlen : l.length = r := by simp [l, hmlen]; omega
  have hnodup : l.Nodup := by
    rw [show l = u :: (mid ++ [v]) from rfl, List.nodup_cons, List.nodup_append]
    refine ⟨?_, hmnodup, List.nodup_singleton v, fun a ha b hb => ?_⟩
    · intro h; rcases List.mem_append.mp h with hu' | hv'
      · exact (Finset.mem_sdiff.mp (hmmem u hu')).2 (Finset.mem_insert_self _ _)
      · exact huv (List.mem_singleton.mp hv')
    · rw [List.mem_singleton.mp hb]; intro h
      exact (Finset.mem_sdiff.mp (hmmem a ha)).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hmem : ∀ x ∈ l, x ∈ A := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hu
    · rcases List.mem_append.mp hx' with hx1 | hx2
      · exact (Finset.mem_sdiff.mp (hmmem x hx1)).1
      · rw [List.mem_singleton.mp hx2]; exact hv
  have hne : l ≠ [] := List.cons_ne_nil _ _
  refine ⟨l, hlen, hnodup, hmem, isChain_of_clique hA hnodup hmem, hne, rfl, ?_⟩
  simp [l]

/-- Interleave two lists of equal length: `[a0, a1, ...]` and `[b0, b1, ...]` ↦ `[a0, b0, a1, b1, ...]`. -/
def interleaveList {α : Type*} : List α → List α → List α
  | a :: as, b :: bs => a :: b :: interleaveList as bs
  | _, _ => []

lemma interleaveList_length {α : Type*} : ∀ (l1 l2 : List α),
    l1.length = l2.length → (interleaveList l1 l2).length = 2 * l1.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [interleaveList, List.length_cons] at h ⊢
    have := interleaveList_length as bs (by omega); omega

lemma mem_interleaveList {α : Type*} : ∀ (l1 l2 : List α),
    l1.length = l2.length → ∀ x, x ∈ interleaveList l1 l2 ↔ x ∈ l1 ∨ x ∈ l2
  | [], [], _, x => by simp [interleaveList]
  | a :: as, b :: bs, h, x => by
    simp only [List.length_cons] at h
    simp only [interleaveList, List.mem_cons, mem_interleaveList as bs (by omega)]
    tauto

lemma nodup_interleaveList {α : Type*} : ∀ (l1 l2 : List α),
    l1.length = l2.length → l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∉ l2) →
    (interleaveList l1 l2).Nodup
  | [], [], _, _, _, _ => List.nodup_nil
  | a :: as, b :: bs, h, h1, h2, hdisj => by
    simp only [List.length_cons] at h
    rw [List.nodup_cons] at h1 h2
    simp only [interleaveList, List.nodup_cons, List.mem_cons, mem_interleaveList as bs (by omega), not_or]
    refine ⟨⟨fun hab => hdisj a (List.mem_cons_self) (hab ▸ List.mem_cons_self), h1.1,
        fun h => hdisj a List.mem_cons_self (List.mem_cons_of_mem b h)⟩,
      ⟨fun h => hdisj b (List.mem_cons_of_mem a h) List.mem_cons_self, h2.1⟩,
      nodup_interleaveList as bs (by omega) h1.2 h2.2
        (fun x hx hx' => hdisj x (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem b hx'))⟩

lemma isChain_interleaveList {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : ∀ (l1 l2 : List V),
    l1.length = l2.length → (∀ x ∈ l1, x ∈ A) → (∀ x ∈ l2, x ∈ B) →
    (interleaveList l1 l2).IsChain G.Adj
  | [], [], _, _, _ => List.isChain_nil
  | [a], [b], _, h1, h2 => by
    simp only [interleaveList, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact hAB a (h1 a List.mem_cons_self) b (h2 b List.mem_cons_self)
  | a1 :: a2 :: as, b1 :: b2 :: bs, h, h1, h2 => by
    simp only [List.length_cons] at h
    rw [interleaveList, List.isChain_cons_cons]
    refine ⟨hAB a1 (h1 a1 List.mem_cons_self) b1 (h2 b1 List.mem_cons_self), ?_⟩
    rw [interleaveList, List.isChain_cons_cons]
    refine ⟨(hAB a2 (h1 a2 (List.mem_cons_of_mem _ List.mem_cons_self)) b1 (h2 b1 List.mem_cons_self)).symm, ?_⟩
    exact isChain_interleaveList hAB (a2 :: as) (b2 :: bs) (by simp; omega)
      (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (fun x hx => h2 x (List.mem_cons_of_mem _ hx))

lemma getLast_interleaveList {α : Type*} : ∀ (l1 l2 : List α) (_ : l1.length = l2.length)
    (_ : l1 ≠ []) (hne2 : l2 ≠ []) (hne : interleaveList l1 l2 ≠ []),
    (interleaveList l1 l2).getLast hne = l2.getLast hne2
  | [a], [b], _, _, _, _ => rfl
  | a1 :: a2 :: as, b1 :: b2 :: bs, hl, _, _, _ => by
    simp only [List.length_cons] at hl
    have hne' : interleaveList (a2 :: as) (b2 :: bs) ≠ [] := by simp [interleaveList]
    have hstep := getLast_interleaveList (a2 :: as) (b2 :: bs) (by simp; omega)
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hne'
    simpa only [interleaveList, List.getLast_cons hne', List.getLast_cons (List.cons_ne_nil _ _)] using hstep

/-- Build an alternating `G`-path of order `2 * m` (`m ≥ 1`) inside complete bipartite `(A, B)`
starting at `a0 ∈ A` and ending at `b0 ∈ B` (`m ≤ A.card, m ≤ B.card`). -/
lemma bip_alt_list {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hdisj : Disjoint A B) (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    {a0 b0 : V} (ha0 : a0 ∈ A) (hb0 : b0 ∈ B)
    {m : ℕ} (hm1 : 1 ≤ m) (hAm : m ≤ A.card) (hBm : m ≤ B.card) :
    ∃ l : List V, l.length = 2 * m ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ A ∨ x ∈ B) ∧ l.IsChain G.Adj ∧
      ∃ hne : l ≠ [], l.head hne = a0 ∧ l.getLast hne = b0 := by
  have hAer : m - 1 ≤ (A.erase a0).card := by rw [Finset.card_erase_of_mem ha0]; omega
  have hBer : m - 1 ≤ (B.erase b0).card := by rw [Finset.card_erase_of_mem hb0]; omega
  obtain ⟨la', hla'_len, hla'_nd, hla'_mem⟩ := finset_choose_list (A.erase a0) hAer
  obtain ⟨lb', hlb'_len, hlb'_nd, hlb'_mem⟩ := finset_choose_list (B.erase b0) hBer
  let la := a0 :: la'
  let lb := lb' ++ [b0]
  have hla_len : la.length = m := by simp [la, hla'_len]; omega
  have hlb_len : lb.length = m := by simp [lb, hlb'_len]; omega
  have hla_nd : la.Nodup := List.nodup_cons.mpr ⟨fun h => (Finset.mem_erase.mp (hla'_mem a0 h)).1 rfl, hla'_nd⟩
  have hlb_nd : lb.Nodup := by
    rw [List.nodup_append]
    refine ⟨hlb'_nd, List.nodup_singleton b0, fun x hx y hy => ?_⟩
    rw [List.mem_singleton.mp hy]; exact (Finset.mem_erase.mp (hlb'_mem x hx)).1
  have hla_A : ∀ x ∈ la, x ∈ A := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | h
    · exact ha0
    · exact Finset.mem_of_mem_erase (hla'_mem x h)
  have hlb_B : ∀ x ∈ lb, x ∈ B := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact Finset.mem_of_mem_erase (hlb'_mem x h)
    · rw [List.mem_singleton.mp h]; exact hb0
  let l := interleaveList la lb
  have hlen : l.length = 2 * m := by rw [interleaveList_length la lb (by omega), hla_len]
  have hne : l ≠ [] := by intro h; simp [h] at hlen; omega
  have hnd : l.Nodup := nodup_interleaveList la lb (by omega) hla_nd hlb_nd
    (fun x hx1 hx2 => Finset.disjoint_left.mp hdisj (hla_A x hx1) (hlb_B x hx2))
  have hmem : ∀ x ∈ l, x ∈ A ∨ x ∈ B := fun x hx =>
    ((mem_interleaveList la lb (by omega) x).mp hx).imp (hla_A x) (hlb_B x)
  have hch : l.IsChain G.Adj := isChain_interleaveList hAB la lb (by omega) hla_A hlb_B
  have hne_lb : lb ≠ [] := List.append_ne_nil_of_right_ne_nil lb' (List.cons_ne_nil b0 [])
  have hhead : l.head hne = a0 := by
    cases hlb : lb with
    | nil => exact False.elim (hne_lb hlb)
    | cons b bs => simp [l, la, hlb, interleaveList]
  have hlast : l.getLast hne = b0 := by
    rw [getLast_interleaveList la lb (by omega) (List.cons_ne_nil _ _) hne_lb hne]
    simp [lb]
  exact ⟨l, hlen, hnd, hmem, hch, hne, hhead, hlast⟩

/-- Version A: two vertex-disjoint cross-edges between disjoint `G`-cliques `A, B`
with `A.card + B.card ≥ n` (`5 ≤ n`) produce `cycleGraph n ⊑ G`. -/
lemma two_clique_join_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} (hn5 : 5 ≤ n)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.Adj u v)
    {u1 u2 v1 v2 : V} (hu1 : u1 ∈ A) (hu2 : u2 ∈ A) (hu12 : u1 ≠ u2)
    (hv1 : v1 ∈ B) (hv2 : v2 ∈ B) (hv12 : v1 ≠ v2)
    (he1 : G.Adj u1 v1) (he2 : G.Adj u2 v2)
    (hsum : n ≤ A.card + B.card) : cycleGraph n ⊑ G := by
  have hA2 : 2 ≤ A.card := by
    have := Finset.card_le_card (Finset.insert_subset hu1 (Finset.singleton_subset_iff.mpr hu2))
    rw [Finset.card_pair hu12] at this; exact this
  have hB2 : 2 ≤ B.card := by
    have := Finset.card_le_card (Finset.insert_subset hv1 (Finset.singleton_subset_iff.mpr hv2))
    rw [Finset.card_pair hv12] at this; exact this
  set r1 := min A.card (n - 2)
  set r2 := n - r1
  obtain ⟨la, hla_len, hla_nd, hla_A, hla_ch, hla_ne, hla_h, hla_l⟩ :=
    clique_path_list hA hu1 hu2 hu12 (by omega : 2 ≤ r1) (min_le_left _ _)
  obtain ⟨lb, hlb_len, hlb_nd, hlb_B, hlb_ch, hlb_ne, hlb_h, hlb_l⟩ :=
    clique_path_list hB hv2 hv1 hv12.symm (by omega : 2 ≤ r2) (by omega : r2 ≤ B.card)
  refine cycle_of_list (by omega) (la ++ lb) (by simp [hla_len, hlb_len]; omega) ?_ ?_ ?_
  · rw [List.nodup_append]
    exact ⟨hla_nd, hlb_nd, fun a ha b hb heq => Finset.disjoint_left.mp hdisj (hla_A a ha) (heq ▸ hlb_B b hb)⟩
  · exact isChain_append_of_ne_nil hla_ne hlb_ne hla_ch hlb_ch (by rw [hla_l, hlb_h]; exact he2)
  · rw [List.getLast_append_of_ne_nil _ hlb_ne, List.head_append_of_ne_nil hla_ne, hlb_l, hla_h]
    exact he1.symm

/-- Version B: two distinct external vertices `z1, z2 ∉ A ∪ B`, each having at least `2`
`G`-neighbours in `A` and `2` in `B` (disjoint `G`-cliques with `A.card + B.card + 2 ≥ n`, `6 ≤ n`),
produce `cycleGraph n ⊑ G`. -/
lemma two_clique_join_two_bridges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} (hn6 : 6 ≤ n)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.Adj u v)
    {z1 z2 : V} (hz12 : z1 ≠ z2)
    (hz1A : z1 ∉ A) (hz1B : z1 ∉ B) (hz2A : z2 ∉ A) (hz2B : z2 ∉ B)
    (h1A : 2 ≤ (A.filter (G.Adj z1)).card) (h1B : 2 ≤ (B.filter (G.Adj z1)).card)
    (h2A : 2 ≤ (A.filter (G.Adj z2)).card) (h2B : 2 ≤ (B.filter (G.Adj z2)).card)
    (hsum : n ≤ A.card + B.card + 2) : cycleGraph n ⊑ G := by
  obtain ⟨u1, hu1f⟩ := Finset.card_pos.mp (by omega : 0 < (A.filter (G.Adj z1)).card)
  have hu1A : u1 ∈ A := (Finset.mem_filter.mp hu1f).1
  have hz1u1 : G.Adj z1 u1 := (Finset.mem_filter.mp hu1f).2
  have h2Aer : 0 < ((A.filter (G.Adj z2)).erase u1).card := by
    have := Finset.pred_card_le_card_erase (a := u1) (s := A.filter (G.Adj z2)); omega
  obtain ⟨u2, hu2f⟩ := Finset.card_pos.mp h2Aer
  have hu12 : u1 ≠ u2 := (Finset.mem_erase.mp hu2f).1.symm
  have hu2A : u2 ∈ A := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2f)).1
  have hz2u2 : G.Adj z2 u2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2f)).2
  obtain ⟨v1, hv1f⟩ := Finset.card_pos.mp (by omega : 0 < (B.filter (G.Adj z1)).card)
  have hv1B : v1 ∈ B := (Finset.mem_filter.mp hv1f).1
  have hz1v1 : G.Adj z1 v1 := (Finset.mem_filter.mp hv1f).2
  have h2Ber : 0 < ((B.filter (G.Adj z2)).erase v1).card := by
    have := Finset.pred_card_le_card_erase (a := v1) (s := B.filter (G.Adj z2)); omega
  obtain ⟨v2, hv2f⟩ := Finset.card_pos.mp h2Ber
  have hv12 : v1 ≠ v2 := (Finset.mem_erase.mp hv2f).1.symm
  have hv2B : v2 ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv2f)).1
  have hz2v2 : G.Adj z2 v2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv2f)).2
  have hA2 : 2 ≤ A.card := by
    have := Finset.card_le_card (Finset.insert_subset hu1A (Finset.singleton_subset_iff.mpr hu2A))
    rw [Finset.card_pair hu12] at this; exact this
  have hB2 : 2 ≤ B.card := by
    have := Finset.card_le_card (Finset.insert_subset hv1B (Finset.singleton_subset_iff.mpr hv2B))
    rw [Finset.card_pair hv12] at this; exact this
  set r1 := min A.card (n - 4)
  set r2 := n - 2 - r1
  obtain ⟨la, hla_len, hla_nd, hla_A, hla_ch, hla_ne, hla_h, hla_l⟩ :=
    clique_path_list hA hu1A hu2A hu12 (by omega : 2 ≤ r1) (min_le_left _ _)
  obtain ⟨lb, hlb_len, hlb_nd, hlb_B, hlb_ch, hlb_ne, hlb_h, hlb_l⟩ :=
    clique_path_list hB hv2B hv1B hv12.symm (by omega : 2 ≤ r2) (by omega : r2 ≤ B.card)
  let l := (z1 :: la) ++ (z2 :: lb)
  refine cycle_of_list (by omega) l (by simp [l, hla_len, hlb_len]; omega) ?_ ?_ ?_
  · rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨fun h => hz1A (hla_A z1 h), hla_nd⟩,
      List.nodup_cons.mpr ⟨fun h => hz2B (hlb_B z2 h), hlb_nd⟩, fun a ha b hb heq => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact hz12 heq
    · exact hz1B (heq ▸ hlb_B b hb')
    · exact hz2A (heq ▸ hla_A a ha')
    · exact Finset.disjoint_left.mp hdisj (hla_A a ha') (heq ▸ hlb_B b hb')
  · refine isChain_append_of_ne_nil (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) ?_ ?_ ?_
    · exact isChain_append_of_ne_nil (List.cons_ne_nil _ _) hla_ne (List.isChain_singleton z1) hla_ch
        (by simp [hla_h]; exact hz1u1)
    · exact isChain_append_of_ne_nil (List.cons_ne_nil _ _) hlb_ne (List.isChain_singleton z2) hlb_ch
        (by simp [hlb_h]; exact hz2v2)
    · rw [List.getLast_cons hla_ne, hla_l, List.head_cons]; exact hz2u2.symm
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hlb_ne, hlb_l,
      List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hz1v1.symm

/-- Version C: one external bridge `z ∉ A ∪ B` (`≥ 2` `G`-neighbours in `A` and `2` in `B`)
plus one cross-edge `a0 b0` (`a0 ∈ A, b0 ∈ B`) with `A.card + B.card + 1 ≥ n` (`5 ≤ n`)
produces `cycleGraph n ⊑ G`. -/
lemma two_clique_join_bridge_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} (hn5 : 5 ≤ n)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.Adj u v)
    {z a0 b0 : V} (hzA : z ∉ A) (hzB : z ∉ B)
    (ha0 : a0 ∈ A) (hb0 : b0 ∈ B) (hab : G.Adj a0 b0)
    (hzA2 : 2 ≤ (A.filter (G.Adj z)).card) (hzB2 : 2 ≤ (B.filter (G.Adj z)).card)
    (hsum : n ≤ A.card + B.card + 1) : cycleGraph n ⊑ G := by
  have hAer : 0 < ((A.filter (G.Adj z)).erase a0).card := by
    have := Finset.pred_card_le_card_erase (a := a0) (s := A.filter (G.Adj z)); omega
  obtain ⟨u1, hu1f⟩ := Finset.card_pos.mp hAer
  have hu1_ne : u1 ≠ a0 := (Finset.mem_erase.mp hu1f).1
  have hu1A : u1 ∈ A := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu1f)).1
  have hzu1 : G.Adj z u1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu1f)).2
  have hBer : 0 < ((B.filter (G.Adj z)).erase b0).card := by
    have := Finset.pred_card_le_card_erase (a := b0) (s := B.filter (G.Adj z)); omega
  obtain ⟨v1, hv1f⟩ := Finset.card_pos.mp hBer
  have hv1_ne : v1 ≠ b0 := (Finset.mem_erase.mp hv1f).1
  have hv1B : v1 ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv1f)).1
  have hzv1 : G.Adj z v1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv1f)).2
  have hA2 : 2 ≤ A.card := by
    have := Finset.card_le_card (Finset.insert_subset hu1A (Finset.singleton_subset_iff.mpr ha0))
    rw [Finset.card_pair hu1_ne] at this; exact this
  have hB2 : 2 ≤ B.card := by
    have := Finset.card_le_card (Finset.insert_subset hv1B (Finset.singleton_subset_iff.mpr hb0))
    rw [Finset.card_pair hv1_ne] at this; exact this
  set r1 := min A.card (n - 3)
  set r2 := n - 1 - r1
  obtain ⟨la, hla_len, hla_nd, hla_A, hla_ch, hla_ne, hla_h, hla_l⟩ :=
    clique_path_list hA hu1A ha0 hu1_ne (by omega : 2 ≤ r1) (min_le_left _ _)
  obtain ⟨lb, hlb_len, hlb_nd, hlb_B, hlb_ch, hlb_ne, hlb_h, hlb_l⟩ :=
    clique_path_list hB hb0 hv1B hv1_ne.symm (by omega : 2 ≤ r2) (by omega : r2 ≤ B.card)
  let l := (z :: la) ++ lb
  refine cycle_of_list (by omega) l (by simp [l, hla_len, hlb_len]; omega) ?_ ?_ ?_
  · rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨fun h => hzA (hla_A z h), hla_nd⟩, hlb_nd, fun a ha b hb heq => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact hzB (heq ▸ hlb_B b hb)
    · exact Finset.disjoint_left.mp hdisj (hla_A a ha') (heq ▸ hlb_B b hb)
  · refine isChain_append_of_ne_nil (List.cons_ne_nil _ _) hlb_ne ?_ hlb_ch ?_
    · exact isChain_append_of_ne_nil (List.cons_ne_nil _ _) hla_ne (List.isChain_singleton z) hla_ch
        (by simp [hla_h]; exact hzu1)
    · rw [List.getLast_cons hla_ne, hla_l, hlb_h]; exact hab
  · rw [List.getLast_append_of_ne_nil _ hlb_ne, hlb_l, List.head_append_of_ne_nil (List.cons_ne_nil _ _),
      List.head_cons]; exact hzv1.symm

/-- In a complete bipartite `G`-subgraph `(A, B)`, a single external vertex `z ∉ A ∪ B`
adjacent to `a0 ∈ A` and `b0 ∈ B` with `k ≤ A.card, k ≤ B.card` (`2 ≤ k`) closes a `G`-`C_{2k+1}`. -/
lemma bip_triangle_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} (hk2 : 2 ≤ k)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    {z a0 b0 : V} (hzA : z ∉ A) (hzB : z ∉ B)
    (ha0 : a0 ∈ A) (hb0 : b0 ∈ B) (hza : G.Adj z a0) (hzb : G.Adj z b0)
    (hAk : k ≤ A.card) (hBk : k ≤ B.card) : cycleGraph (2 * k + 1) ⊑ G := by
  obtain ⟨lab, hlen, hnd, hmem, hch, hne, hhead, hlast⟩ :=
    bip_alt_list hdisj hAB ha0 hb0 (by omega : 1 ≤ k) hAk hBk
  refine cycle_of_list (by omega) (z :: lab) (by simp [hlen]) ?_ ?_ ?_
  · exact List.nodup_cons.mpr ⟨fun h => (hmem z h).elim hzA hzB, hnd⟩
  · exact isChain_append_of_ne_nil (List.cons_ne_nil _ _) hne (List.isChain_singleton z) hch
      (by simp [hhead]; exact hza)
  · rw [List.getLast_cons hne, hlast]; simp [hzb.symm]

/-- In a complete bipartite `G`-subgraph `(A, B)`, a 3-vertex path `z1 - z2 - z3` outside `A ∪ B`
with `G.Adj z3 a0` and `G.Adj z1 b0` (`a0 ∈ A, b0 ∈ B`) and `k - 1 ≤ A.card, k - 1 ≤ B.card` (`3 ≤ k`)
closes a `G`-`C_{2k+1}`. -/
lemma bip_path3_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} (hk3 : 3 ≤ k)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    {z1 z2 z3 a0 b0 : V} (hz12 : z1 ≠ z2) (hz13 : z1 ≠ z3) (hz23 : z2 ≠ z3)
    (hz1A : z1 ∉ A) (hz1B : z1 ∉ B) (hz2A : z2 ∉ A) (hz2B : z2 ∉ B)
    (hz3A : z3 ∉ A) (hz3B : z3 ∉ B)
    (ha0 : a0 ∈ A) (hb0 : b0 ∈ B)
    (h12 : G.Adj z1 z2) (h23 : G.Adj z2 z3) (h3a : G.Adj z3 a0) (h1b : G.Adj z1 b0)
    (hAk : k - 1 ≤ A.card) (hBk : k - 1 ≤ B.card) : cycleGraph (2 * k + 1) ⊑ G := by
  obtain ⟨lab, hlen, hnd, hmem, hch, hne, hhead, hlast⟩ :=
    bip_alt_list hdisj hAB ha0 hb0 (by omega : 1 ≤ k - 1) hAk hBk
  refine cycle_of_list (by omega) ([z1, z2, z3] ++ lab) (by simp [hlen]; omega) ?_ ?_ ?_
  · rw [List.nodup_append]
    refine ⟨by simp [hz12, hz13, hz23], hnd, fun a ha b hb heq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact (hmem b hb).elim (fun h => hz1A (heq ▸ h)) (fun h => hz1B (heq ▸ h))
    · exact (hmem b hb).elim (fun h => hz2A (heq ▸ h)) (fun h => hz2B (heq ▸ h))
    · exact (hmem b hb).elim (fun h => hz3A (heq ▸ h)) (fun h => hz3B (heq ▸ h))
  · refine isChain_append_of_ne_nil (List.cons_ne_nil _ _) hne ?_ hch ?_
    · simp [List.isChain_cons_cons, h12, h23]
    · simp [hhead, h3a]
  · rw [List.getLast_append_of_ne_nil _ hne, hlast]; simp [h1b.symm]

/-- In a complete bipartite `G`-subgraph `(A, B)`, an edge `x y` (`x, y ∉ B`) with distinct
`b1, b2 ∈ B` (`G.Adj x b1, G.Adj y b2`) and `k - 1 ≤ (A \ {x, y}).card, k ≤ B.card` (`3 ≤ k`)
closes a `G`-`C_{2k+1}`. -/
lemma bip_edge_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} (hk3 : 3 ≤ k)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    {x y b1 b2 : V} (hxy : x ≠ y) (hxB : x ∉ B) (hyB : y ∉ B)
    (hb1 : b1 ∈ B) (hb2 : b2 ∈ B) (hb12 : b1 ≠ b2)
    (hxy_adj : G.Adj x y) (hxb1 : G.Adj x b1) (hyb2 : G.Adj y b2)
    (hAk : k - 1 ≤ (A \ {x, y}).card) (hBk : k ≤ B.card) : cycleGraph (2 * k + 1) ⊑ G := by
  let A' := A \ {x, y}
  have hA'k : k - 1 ≤ A'.card := hAk
  have hdisj' : Disjoint B A' := Finset.disjoint_of_subset_right (Finset.sdiff_subset) hdisj.symm
  have hAB' : ∀ b ∈ B, ∀ a ∈ A', G.Adj b a := fun b hb a ha =>
    (hAB a (Finset.mem_sdiff.mp ha).1 b hb).symm
  have hB1 : k - 1 ≤ (B.erase b1).card := by rw [Finset.card_erase_of_mem hb1]; omega
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
  have hb2_er : b2 ∈ B.erase b1 := Finset.mem_erase.mpr ⟨hb12.symm, hb2⟩
  -- Build alternating list of order `2*(k - 1)` from `b2 ∈ B.erase b1` to `a0 ∈ A'`, then append `[b1]`!
  obtain ⟨lba, hlen, hnd, hmem, hch, hne, hhead, hlast⟩ :=
    bip_alt_list (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj')
      (fun b hb a ha => hAB' b (Finset.mem_of_mem_erase hb) a ha) hb2_er ha0 (by omega : 1 ≤ k - 1) hB1 hAk
  have hb1_not : b1 ∉ lba := fun h => by
    rcases hmem b1 h with h1 | h2
    · exact (Finset.mem_erase.mp h1).1 rfl
    · exact Finset.disjoint_left.mp hdisj' hb1 h2
  have hx_not : x ∉ lba := fun h => by
    rcases hmem x h with h1 | h2
    · exact hxB (Finset.mem_of_mem_erase h1)
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_self _ _)
  have hy_not : y ∉ lba := fun h => by
    rcases hmem y h with h1 | h2
    · exact hyB (Finset.mem_of_mem_erase h1)
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let l := [x, y] ++ (lba ++ [b1])
  refine cycle_of_list (by omega) l (by simp [l, hlen]; omega) ?_ ?_ ?_
  · rw [List.nodup_append]
    refine ⟨by simp [hxy], ?_, fun a ha b hb heq => ?_⟩
    · rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton b1, fun u hu v hv heq => hb1_not ((List.mem_singleton.mp hv ▸ heq) ▸ hu)⟩
    · subst heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases List.mem_append.mp hb with hb' | hb'
      · rcases ha with rfl | rfl; exact hx_not hb'; exact hy_not hb'
      · rw [List.mem_singleton.mp hb'] at ha
        rcases ha with rfl | rfl; exact hxB hb1; exact hyB hb1
  · refine isChain_append_of_ne_nil (List.cons_ne_nil _ _)
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) ?_ ?_ ?_
    · simp [List.isChain_cons_cons, hxy_adj]
    · exact isChain_append_of_ne_nil hne (List.cons_ne_nil _ _) hch (List.isChain_singleton b1)
        (by rw [hlast]; simp [(hAB' b1 hb1 a0 ha0).symm])
    · rw [List.head_append_of_ne_nil hne, hhead]; simp [hyb2]
  · rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.getLast_append_singleton, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]
    exact hxb1.symm

/-- Lemma 2.1 (Bipartite-to-Clean Upgrade). -/
lemma lemma_2_1 {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {k : ℕ} (hk3 : 3 ≤ k)
    {S A1 A2 : Finset V} (hdisj : Disjoint A1 A2) (hun : A1 ∪ A2 = S)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (_hdisjRB : ∀ u ∈ S, ∀ v ∈ S, ¬ (R.Adj u v ∧ B.Adj u v))
    (_hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R)) (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B))
    (hRbip1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v)
    (hRbip2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v)
    (hS : 2 * k + 2 ≤ S.card) :
    ∃ c ∈ S, ∃ C1 C2 : Finset V, C1 ⊆ A1 ∧ C2 ⊆ A2 ∧ Disjoint C1 C2 ∧ C1 ∪ C2 = S.erase c ∧
      C1.card ≤ 2 * k ∧ C2.card ≤ 2 * k ∧
      (∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → B.Adj u v) ∧
      (∀ u ∈ C2, ∀ v ∈ C2, u ≠ v → B.Adj u v) ∧
      (∀ u ∈ C1, ∀ v ∈ C2, R.Adj u v) := by
  have hA1_sub : A1 ⊆ S := hun ▸ Finset.subset_union_left
  have hA2_sub : A2 ⊆ S := hun ▸ Finset.subset_union_right
  have hA1_B : ∀ u ∈ A1, ∀ v ∈ A1, u ≠ v → B.Adj u v := fun u hu v hv hne =>
    (hcov u (hA1_sub hu) v (hA1_sub hv) hne).resolve_left (hRbip1 u hu v hv)
  have hA2_B : ∀ u ∈ A2, ∀ v ∈ A2, u ≠ v → B.Adj u v := fun u hu v hv hne =>
    (hcov u (hA2_sub hu) v (hA2_sub hv) hne).resolve_left (hRbip2 u hu v hv)
  have hA1_le : A1.card ≤ 2 * k := clique_card_le (by omega) hnoB hA1_B
  have hA2_le : A2.card ≤ 2 * k := clique_card_le (by omega) hnoB hA2_B
  have hsum : 2 * k + 1 ≤ A1.card + A2.card := by
    have := Finset.card_union_of_disjoint hdisj; rw [hun] at this; omega
  have hno_match : ∀ u1 ∈ A1, ∀ u2 ∈ A1, ∀ v1 ∈ A2, ∀ v2 ∈ A2,
      u1 ≠ u2 → v1 ≠ v2 → B.Adj u1 v1 → B.Adj u2 v2 → False := fun u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu12 hv12 he1 he2 =>
    hnoB (two_clique_join_edges (by omega) hdisj hA1_B hA2_B hu1 hu2 hu12 hv1 hv2 hv12 he1 he2 hsum)
  have hex_c : ∃ c ∈ S, ∀ u ∈ A1.erase c, ∀ v ∈ A2.erase c, ¬ B.Adj u v := by
    by_cases hex : ∃ u ∈ A1, ∃ v ∈ A2, B.Adj u v
    · obtain ⟨u0, hu0, v0, hv0, huv0⟩ := hex
      by_cases hex_u : ∃ v1 ∈ A2, v1 ≠ v0 ∧ B.Adj u0 v1
      · obtain ⟨v1, hv1, hv10, huv1⟩ := hex_u
        refine ⟨u0, hA1_sub hu0, fun u hu v hv hB => ?_⟩
        have hu_ne : u ≠ u0 := (Finset.mem_erase.mp hu).1
        have huA : u ∈ A1 := Finset.mem_of_mem_erase hu
        have hvA : v ∈ A2 := Finset.mem_of_mem_erase hv
        by_cases hv_eq : v = v0
        · exact hno_match u0 hu0 u huA v1 hv1 v hvA hu_ne.symm (hv_eq ▸ hv10) huv1 hB
        · exact hno_match u0 hu0 u huA v0 hv0 v hvA hu_ne.symm (Ne.symm hv_eq) huv0 hB
      · push Not at hex_u
        refine ⟨v0, hA2_sub hv0, fun u hu v hv hB => ?_⟩
        have hv_ne : v ≠ v0 := (Finset.mem_erase.mp hv).1
        have huA : u ∈ A1 := Finset.mem_of_mem_erase hu
        have hvA : v ∈ A2 := Finset.mem_of_mem_erase hv
        by_cases hu_eq : u = u0
        · exact hex_u v hvA hv_ne (hu_eq ▸ hB)
        · exact hno_match u0 hu0 u huA v0 hv0 v hvA (Ne.symm hu_eq) hv_ne.symm huv0 hB
    · push Not at hex
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨c, hc, fun u hu v hv => hex u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)⟩
  obtain ⟨c, hcS, hclean⟩ := hex_c
  refine ⟨c, hcS, A1.erase c, A2.erase c, Finset.erase_subset _ _, Finset.erase_subset _ _,
    hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _),
    ?_, (Finset.card_erase_le).trans hA1_le, (Finset.card_erase_le).trans hA2_le,
    fun u hu v hv hne => hA1_B u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne,
    fun u hu v hv hne => hA2_B u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne,
    fun u hu v hv => ?_⟩
  · ext x; simp only [Finset.mem_union, Finset.mem_erase, ← hun]; tauto
  · have huS : u ∈ S := hA1_sub (Finset.mem_of_mem_erase hu)
    have hvS : v ∈ S := hA2_sub (Finset.mem_of_mem_erase hv)
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hu) (h ▸ Finset.mem_of_mem_erase hv)
    exact (hcov u huS v hvS huv).resolve_right (hclean u hu v hv)

/-- Lemma 2.2 (Bipartite Absorption Lemma). -/
lemma lemma_2_2 {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {k : ℕ} (hk3 : 3 ≤ k)
    {S A0 B0 : Finset V} (hA0_sub : A0 ⊆ S) (hB0_sub : B0 ⊆ S) (hdisj0 : Disjoint A0 B0)
    (hA0_k : k + 1 ≤ A0.card) (hB0_k : k ≤ B0.card)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (hdisjRB : ∀ u ∈ S, ∀ v ∈ S, ¬ (R.Adj u v ∧ B.Adj u v))
    (hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R)) (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B))
    (hA0_B : ∀ u ∈ A0, ∀ v ∈ A0, u ≠ v → B.Adj u v)
    (hB0_B : ∀ u ∈ B0, ∀ v ∈ B0, u ≠ v → B.Adj u v)
    (hAB_R : ∀ a ∈ A0, ∀ b ∈ B0, R.Adj a b)
    (hS : 2 * k + 2 ≤ S.card) :
    ∃ c ∈ S, ∃ C1 C2 : Finset V, Disjoint C1 C2 ∧ C1 ∪ C2 = S.erase c ∧
      C1.card ≤ 2 * k ∧ C2.card ≤ 2 * k ∧
      (∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → B.Adj u v) ∧
      (∀ u ∈ C2, ∀ v ∈ C2, u ≠ v → B.Adj u v) ∧
      (∀ u ∈ C1, ∀ v ∈ C2, R.Adj u v) := by
  set Rest := S \ (A0 ∪ B0)
  have hno_bothR : ∀ v ∈ Rest, ¬ ((∃ a ∈ A0, R.Adj v a) ∧ (∃ b ∈ B0, R.Adj v b)) := by
    rintro v hv ⟨⟨a0, ha0, hva⟩, ⟨b0, hb0, hvb⟩⟩
    have hvnot := (Finset.mem_sdiff.mp hv).2
    have hvA : v ∉ A0 := fun h => hvnot (Finset.mem_union_left _ h)
    have hvB : v ∉ B0 := fun h => hvnot (Finset.mem_union_right _ h)
    exact hnoR (bip_triangle_cycle (by omega) hdisj0 hAB_R hvA hvB ha0 hb0 hva hvb (by omega) hB0_k)
  let Bad := Rest.filter (fun v => 2 ≤ (A0.filter (B.Adj v)).card ∧ 2 ≤ (B0.filter (B.Adj v)).card)
  have hBad_le : Bad.card ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨z1, hz1, z2, hz2, hz12⟩ := exists_two_mem (by omega : 2 ≤ Bad.card)
    have hz1R := (Finset.mem_filter.mp hz1).1
    have hz2R := (Finset.mem_filter.mp hz2).1
    have h1 := (Finset.mem_filter.mp hz1).2
    have h2 := (Finset.mem_filter.mp hz2).2
    have hz1A : z1 ∉ A0 := fun h => (Finset.mem_sdiff.mp hz1R).2 (Finset.mem_union_left _ h)
    have hz1B : z1 ∉ B0 := fun h => (Finset.mem_sdiff.mp hz1R).2 (Finset.mem_union_right _ h)
    have hz2A : z2 ∉ A0 := fun h => (Finset.mem_sdiff.mp hz2R).2 (Finset.mem_union_left _ h)
    have hz2B : z2 ∉ B0 := fun h => (Finset.mem_sdiff.mp hz2R).2 (Finset.mem_union_right _ h)
    exact hnoB (two_clique_join_two_bridges (by omega) hdisj0 hA0_B hB0_B hz12
      hz1A hz1B hz2A hz2B h1.1 h1.2 h2.1 h2.2 (by omega))
  let RestGood := Rest \ Bad
  let RestA := RestGood.filter (fun v => ∀ a ∈ A0, ¬ R.Adj v a)
  let RestB := RestGood.filter (fun v => ∀ b ∈ B0, ¬ R.Adj v b)
  have hRA_RB_disj : Disjoint RestA RestB := by
    refine Finset.disjoint_left.mpr (fun v hvA hvB => ?_)
    have hvG := (Finset.mem_filter.mp hvA).1
    have hvR := (Finset.mem_sdiff.mp hvG).1
    have hvS := (Finset.mem_sdiff.mp hvR).1
    have hvnot := (Finset.mem_sdiff.mp hvR).2
    have hnoA := (Finset.mem_filter.mp hvA).2
    have hnoB' := (Finset.mem_filter.mp hvB).2
    have hBA : A0.filter (B.Adj v) = A0 := by
      ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro ha
      exact (hcov v hvS a (hA0_sub ha) (fun h => hvnot (Finset.mem_union_left _ (h ▸ ha)))).resolve_left (hnoA a ha)
    have hBB : B0.filter (B.Adj v) = B0 := by
      ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hb
      exact (hcov v hvS b (hB0_sub hb) (fun h => hvnot (Finset.mem_union_right _ (h ▸ hb)))).resolve_left (hnoB' b hb)
    exact (Finset.mem_sdiff.mp hvG).2 (Finset.mem_filter.mpr ⟨hvR, by rw [hBA]; omega, by rw [hBB]; omega⟩)
  have hRA_RB_un : RestA ∪ RestB = RestGood := by
    ext v; simp only [Finset.mem_union, RestA, RestB, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv
      have hnb := hno_bothR v (Finset.mem_sdiff.mp hv).1
      by_cases hA : ∀ a ∈ A0, ¬ R.Adj v a
      · exact Or.inl ⟨hv, hA⟩
      · push Not at hA
        exact Or.inr ⟨hv, fun b hb hvb => hnb ⟨hA, ⟨b, hb, hvb⟩⟩⟩
  let Atil := A0 ∪ RestA
  let Btil := B0 ∪ RestB
  have hAtil_Btil_disj : Disjoint Atil Btil := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj0, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, hRA_RB_disj⟩⟩
    · refine Finset.disjoint_right.mpr (fun v hv hvA0 => ?_)
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).2 (Finset.mem_union_left _ hvA0)
    · refine Finset.disjoint_left.mpr (fun v hv hvB0 => ?_)
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).2 (Finset.mem_union_right _ hvB0)
  have hAtil_Btil_un : Atil ∪ Btil = S \ Bad := by
    ext v
    have hBad_sub : Bad ⊆ Rest := Finset.filter_subset _ _
    simp only [Atil, Btil, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((hv | hv) | (hv | hv))
      · exact ⟨hA0_sub hv, fun hb => (Finset.mem_sdiff.mp (hBad_sub hb)).2 (Finset.mem_union_left _ hv)⟩
      · have h1 := Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1
        exact ⟨(Finset.mem_sdiff.mp h1.1).1, h1.2⟩
      · exact ⟨hB0_sub hv, fun hb => (Finset.mem_sdiff.mp (hBad_sub hb)).2 (Finset.mem_union_right _ hv)⟩
      · have h1 := Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1
        exact ⟨(Finset.mem_sdiff.mp h1.1).1, h1.2⟩
    · rintro ⟨hvS, hvnotBad⟩
      by_cases hv0 : v ∈ A0 ∪ B0
      · rcases Finset.mem_union.mp hv0 with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · have hvG : v ∈ RestGood := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvS, hv0⟩, hvnotBad⟩
        rw [← hRA_RB_un] at hvG
        rcases Finset.mem_union.mp hvG with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
  have hdegR_Atil : ∀ v ∈ Atil, k - 1 ≤ (B0.filter (R.Adj v)).card := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv0 | hvR
    · have : B0.filter (R.Adj v) = B0 := by
        ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hb; exact hAB_R v hv0 b hb
      rw [this]; omega
    · have hvG := (Finset.mem_filter.mp hvR).1
      have hnoA := (Finset.mem_filter.mp hvR).2
      have hvRest := (Finset.mem_sdiff.mp hvG).1
      have hvS := (Finset.mem_sdiff.mp hvRest).1
      have hvnot := (Finset.mem_sdiff.mp hvRest).2
      have hBA : A0.filter (B.Adj v) = A0 := by
        ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro ha
        exact (hcov v hvS a (hA0_sub ha) (fun h => hvnot (Finset.mem_union_left _ (h ▸ ha)))).resolve_left (hnoA a ha)
      have hBB_le : (B0.filter (B.Adj v)).card ≤ 1 := by
        by_contra hge; push Not at hge
        exact (Finset.mem_sdiff.mp hvG).2 (Finset.mem_filter.mpr ⟨hvRest, by rw [hBA]; omega, by omega⟩)
      have hB0_sub_un : B0 ⊆ B0.filter (R.Adj v) ∪ B0.filter (B.Adj v) := by
        intro b hb
        have hne : v ≠ b := fun h => hvnot (Finset.mem_union_right _ (h ▸ hb))
        rcases hcov v hvS b (hB0_sub hb) hne with hR | hB
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hR⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hB⟩)
      have hle := (Finset.card_le_card hB0_sub_un).trans (Finset.card_union_le _ _)
      omega
  have hdegR_Btil : ∀ v ∈ Btil, k ≤ (A0.filter (R.Adj v)).card := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv0 | hvR
    · have : A0.filter (R.Adj v) = A0 := by
        ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro ha; exact (hAB_R a ha v hv0).symm
      rw [this]; omega
    · have hvG := (Finset.mem_filter.mp hvR).1
      have hnoB' := (Finset.mem_filter.mp hvR).2
      have hvRest := (Finset.mem_sdiff.mp hvG).1
      have hvS := (Finset.mem_sdiff.mp hvRest).1
      have hvnot := (Finset.mem_sdiff.mp hvRest).2
      have hBB : B0.filter (B.Adj v) = B0 := by
        ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hb
        exact (hcov v hvS b (hB0_sub hb) (fun h => hvnot (Finset.mem_union_right _ (h ▸ hb)))).resolve_left (hnoB' b hb)
      have hBA_le : (A0.filter (B.Adj v)).card ≤ 1 := by
        by_contra hge; push Not at hge
        exact (Finset.mem_sdiff.mp hvG).2 (Finset.mem_filter.mpr ⟨hvRest, by omega, by rw [hBB]; omega⟩)
      have hA0_sub_un : A0 ⊆ A0.filter (R.Adj v) ∪ A0.filter (B.Adj v) := by
        intro a ha
        have hne : v ≠ a := fun h => hvnot (Finset.mem_union_left _ (h ▸ ha))
        rcases hcov v hvS a (hA0_sub ha) hne with hR | hB
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hR⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hB⟩)
      have hle := (Finset.card_le_card hA0_sub_un).trans (Finset.card_union_le _ _)
      omega
  have hAtil_noR : ∀ x ∈ Atil, ∀ y ∈ Atil, ¬ R.Adj x y := by
    intro x hx y hy hxy
    have hx_ne_y : x ≠ y := R.ne_of_adj hxy
    have hxB : x ∉ B0 := fun h => Finset.disjoint_left.mp hAtil_Btil_disj hx (Finset.mem_union_left _ h)
    have hyB : y ∉ B0 := fun h => Finset.disjoint_left.mp hAtil_Btil_disj hy (Finset.mem_union_left _ h)
    have hx1 := hdegR_Atil x hx
    have hy1 := hdegR_Atil y hy
    obtain ⟨b1, hb1f⟩ := Finset.card_pos.mp (by omega : 0 < (B0.filter (R.Adj x)).card)
    have hb1B : b1 ∈ B0 := (Finset.mem_filter.mp hb1f).1
    have hxb1 : R.Adj x b1 := (Finset.mem_filter.mp hb1f).2
    have hyer : 0 < ((B0.filter (R.Adj y)).erase b1).card := by
      have := Finset.pred_card_le_card_erase (a := b1) (s := B0.filter (R.Adj y)); omega
    obtain ⟨b2, hb2f⟩ := Finset.card_pos.mp hyer
    have hb12 : b1 ≠ b2 := (Finset.mem_erase.mp hb2f).1.symm
    have hb2B : b2 ∈ B0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb2f)).1
    have hyb2 : R.Adj y b2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb2f)).2
    have hArem : k - 1 ≤ (A0 \ {x, y}).card := by
      have h1 : A0.card ≤ (A0 \ {x, y}).card + ({x, y} : Finset V).card := by
        have hsub : A0 ⊆ (A0 \ {x, y}) ∪ {x, y} := by
          intro a ha; by_cases h : a ∈ ({x, y} : Finset V)
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, h⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ({x, y} : Finset V).card = 2 := Finset.card_pair hx_ne_y
      omega
    exact hnoR (bip_edge_cycle hk3 hdisj0 hAB_R hx_ne_y hxB hyB hb1B hb2B hb12 hxy hxb1 hyb2 hArem hB0_k)
  have hBtil_noR : ∀ x ∈ Btil, ∀ y ∈ Btil, ¬ R.Adj x y := by
    intro x hx y hy hxy
    have hx_ne_y : x ≠ y := R.ne_of_adj hxy
    have hxA : x ∉ A0 := fun h => Finset.disjoint_left.mp hAtil_Btil_disj (Finset.mem_union_left _ h) hx
    have hyA : y ∉ A0 := fun h => Finset.disjoint_left.mp hAtil_Btil_disj (Finset.mem_union_left _ h) hy
    have hx1 := hdegR_Btil x hx
    have hy1 := hdegR_Btil y hy
    obtain ⟨a1, ha1f⟩ := Finset.card_pos.mp (by omega : 0 < (A0.filter (R.Adj x)).card)
    have ha1A : a1 ∈ A0 := (Finset.mem_filter.mp ha1f).1
    have hxa1 : R.Adj x a1 := (Finset.mem_filter.mp ha1f).2
    have hyer : 0 < ((A0.filter (R.Adj y)).erase a1).card := by
      have := Finset.pred_card_le_card_erase (a := a1) (s := A0.filter (R.Adj y)); omega
    obtain ⟨a2, ha2f⟩ := Finset.card_pos.mp hyer
    have ha12 : a1 ≠ a2 := (Finset.mem_erase.mp ha2f).1.symm
    have ha2A : a2 ∈ A0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2f)).1
    have hya2 : R.Adj y a2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2f)).2
    have hnot_both_B0 : ¬ (x ∈ B0 ∧ y ∈ B0) := fun ⟨h1, h2⟩ =>
      hdisjRB x (hB0_sub h1) y (hB0_sub h2) ⟨hxy, hB0_B x h1 y h2 hx_ne_y⟩
    have hBrem : k - 1 ≤ (B0 \ {x, y}).card := by
      by_cases hx0 : x ∈ B0
      · have hy0 : y ∉ B0 := fun h => hnot_both_B0 ⟨hx0, h⟩
        have heq : B0 \ {x, y} = B0.erase x := by
          ext b; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
          constructor
          · rintro ⟨hb, h⟩; exact ⟨fun h' => h (Or.inl h'), hb⟩
          · rintro ⟨hne, hb⟩; exact ⟨hb, fun h => h.elim hne (fun h' => hy0 (h' ▸ hb))⟩
        rw [heq, Finset.card_erase_of_mem hx0]; omega
      · by_cases hy0 : y ∈ B0
        · have heq : B0 \ {x, y} = B0.erase y := by
            ext b; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            constructor
            · rintro ⟨hb, h⟩; exact ⟨fun h' => h (Or.inr h'), hb⟩
            · rintro ⟨hne, hb⟩; exact ⟨hb, fun h => h.elim (fun h' => hx0 (h' ▸ hb)) hne⟩
          rw [heq, Finset.card_erase_of_mem hy0]; omega
        · have heq : B0 \ {x, y} = B0 := by
            ext b; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
            intro hb h; rcases h with rfl | rfl; exact hx0 hb; exact hy0 hb
          rw [heq]; omega
    exact hnoR (bip_edge_cycle hk3 hdisj0.symm (fun b hb a ha => (hAB_R a ha b hb).symm)
      hx_ne_y hxA hyA ha1A ha2A ha12 hxy hxa1 hya2 hBrem (by omega))
  by_cases hBad0 : Bad.card = 0
  · have hBe : Bad = ∅ := Finset.card_eq_zero.mp hBad0
    have hun' : Atil ∪ Btil = S := by rw [hAtil_Btil_un, hBe, Finset.sdiff_empty]
    obtain ⟨c, hc, C1, C2, _, _, hd, hun, h1, h2, hB1, hB2, hR⟩ :=
      lemma_2_1 hk3 hAtil_Btil_disj hun' hcov hdisjRB hnoR hnoB hAtil_noR hBtil_noR hS
    exact ⟨c, hc, C1, C2, hd, hun, h1, h2, hB1, hB2, hR⟩
  · have hBad1 : Bad.card = 1 := by omega
    obtain ⟨v0, hv0eq⟩ := Finset.card_eq_one.mp hBad1
    have hv0Bad : v0 ∈ Bad := hv0eq ▸ Finset.mem_singleton_self v0
    have hv0Rest := (Finset.mem_filter.mp hv0Bad).1
    have hv0S : v0 ∈ S := (Finset.mem_sdiff.mp hv0Rest).1
    have hv0_deg := (Finset.mem_filter.mp hv0Bad).2
    have hun' : Atil ∪ Btil = S.erase v0 := by
      rw [hAtil_Btil_un, hv0eq, Finset.sdiff_singleton_eq_erase]
    have hAtil_sub : Atil ⊆ S := fun x hx => Finset.mem_of_mem_erase (hun' ▸ Finset.mem_union_left _ hx)
    have hBtil_sub : Btil ⊆ S := fun x hx => Finset.mem_of_mem_erase (hun' ▸ Finset.mem_union_right _ hx)
    have hAtil_B : ∀ u ∈ Atil, ∀ v ∈ Atil, u ≠ v → B.Adj u v := fun u hu v hv hne =>
      (hcov u (hAtil_sub hu) v (hAtil_sub hv) hne).resolve_left (hAtil_noR u hu v hv)
    have hBtil_B : ∀ u ∈ Btil, ∀ v ∈ Btil, u ≠ v → B.Adj u v := fun u hu v hv hne =>
      (hcov u (hBtil_sub hu) v (hBtil_sub hv) hne).resolve_left (hBtil_noR u hu v hv)
    have hv0_notA : v0 ∉ Atil := fun h => (Finset.mem_erase.mp (hun' ▸ Finset.mem_union_left _ h)).1 rfl
    have hv0_notB : v0 ∉ Btil := fun h => (Finset.mem_erase.mp (hun' ▸ Finset.mem_union_right _ h)).1 rfl
    have hv0_degA : 2 ≤ (Atil.filter (B.Adj v0)).card :=
      hv0_deg.1.trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
    have hv0_degB : 2 ≤ (Btil.filter (B.Adj v0)).card :=
      hv0_deg.2.trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
    have hsum_ab : 2 * k + 1 ≤ Atil.card + Btil.card + 1 := by
      have := Finset.card_union_of_disjoint hAtil_Btil_disj
      rw [hun', Finset.card_erase_of_mem hv0S] at this; omega
    refine ⟨v0, hv0S, Atil, Btil, hAtil_Btil_disj, hun',
      clique_card_le (by omega) hnoB hAtil_B, clique_card_le (by omega) hnoB hBtil_B,
      hAtil_B, hBtil_B, fun a ha b hb => ?_⟩
    have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hAtil_Btil_disj ha (h ▸ hb)
    exact (hcov a (hAtil_sub ha) b (hBtil_sub hb) hab_ne).resolve_right (fun hB =>
      hnoB (two_clique_join_bridge_edge (by omega) hAtil_Btil_disj hAtil_B hBtil_B
        hv0_notA hv0_notB ha hb hB hv0_degA hv0_degB hsum_ab))


end Thm2Common

/- === Bundled from Thm2_Pad.lean === -/

namespace Thm2Thm41A

open SimpleGraph Finset Thm2Common HopSpanning
open scoped Classical

/- ### Part 0: Utility Helpers (`exists_sorted_finset`, `star_center_of_no_matching`) -/

lemma exists_sorted_finset {V : Type*} [DecidableEq V] (S : Finset V) (w : V → ℕ) :
    ∃ f : Fin S.card → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      (∀ i j : Fin S.card, i ≤ j → w (f i) ≤ w (f j)) := by
  let l := S.toList.mergeSort (fun a b => decide (w a ≤ w b))
  have hperm : l.Perm S.toList := List.mergeSort_perm _ _
  have hlen : l.length = S.card := hperm.length_eq.trans S.length_toList
  have hnd : l.Nodup := (hperm.nodup_iff).mpr S.nodup_toList
  have hpw : l.Pairwise (fun a b => w a ≤ w b) := by
    have h1 := List.pairwise_mergeSort (le := fun a b => decide (w a ≤ w b))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by simp only [decide_eq_true_eq, Bool.or_eq_true]; omega) S.toList
    exact h1.imp (fun h => by simpa using h)
  let f : Fin S.card → V := fun i => l.get (i.cast hlen.symm)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a b hab
    have := List.nodup_iff_injective_get.mp hnd hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · intro i
    exact Finset.mem_toList.mp (hperm.mem_iff.mp (List.get_mem l _))
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · rw [List.pairwise_iff_getElem] at hpw
      exact hpw i.val j.val (by omega) (by omega) hlt

lemma star_center_of_no_matching' {V : Type*} [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    {A B : Finset V} (hdisj : Disjoint A B)
    (hno : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b1 ∈ B, ∀ b2 ∈ B,
      a1 ≠ a2 → b1 ≠ b2 → G.Adj a1 b1 → G.Adj a2 b2 → False) :
    ∃ vstar : V, (∀ a ∈ A.erase vstar, ∀ b ∈ B.erase vstar, ¬ G.Adj a b) ∧
      A.card + B.card ≤ (A.erase vstar).card + (B.erase vstar).card + 1 := by
  by_cases hex : ∃ a0 ∈ A, ∃ b0 ∈ B, G.Adj a0 b0
  · obtain ⟨a0, ha0, b0, hb0, hab0⟩ := hex
    by_cases ha_other : ∃ a1 ∈ A, a1 ≠ a0 ∧ ∃ b1 ∈ B, G.Adj a1 b1
    · obtain ⟨a1, ha1, ha10, b1, hb1, hab1⟩ := ha_other
      have hb10 : b1 = b0 := by
        by_contra hne; exact hno a0 ha0 a1 ha1 b0 hb0 b1 hb1 ha10.symm (Ne.symm hne) hab0 hab1
      subst b1
      refine ⟨b0, fun a ha b hb hab => ?_, ?_⟩
      · have haA : a ∈ A := Finset.mem_of_mem_erase ha
        have hbB : b ∈ B := Finset.mem_of_mem_erase hb
        have hbb0 : b ≠ b0 := (Finset.mem_erase.mp hb).1
        by_cases haa0 : a = a0
        · subst a; exact hno a0 ha0 a1 ha1 b hbB b0 hb0 ha10.symm hbb0 hab hab1
        · exact hno a0 ha0 a haA b0 hb0 b hbB (Ne.symm haa0) hbb0.symm hab0 hab
      · have hb0_notA : b0 ∉ A := fun h => Finset.disjoint_left.mp hdisj h hb0
        rw [Finset.erase_eq_of_notMem hb0_notA, Finset.card_erase_of_mem hb0]
        have : 1 ≤ B.card := Finset.card_pos.mpr ⟨b0, hb0⟩
        omega
    · push Not at ha_other
      refine ⟨a0, fun a ha b hb hab => ?_, ?_⟩
      · exact ha_other a (Finset.mem_of_mem_erase ha) (Finset.mem_erase.mp ha).1 b (Finset.mem_of_mem_erase hb) hab
      · have ha0_notB : a0 ∉ B := fun h => Finset.disjoint_left.mp hdisj ha0 h
        rw [Finset.erase_eq_of_notMem ha0_notB, Finset.card_erase_of_mem ha0]
        have : 1 ≤ A.card := Finset.card_pos.mpr ⟨a0, ha0⟩
        omega
  · push Not at hex
    obtain ⟨v0⟩ := ‹Nonempty V›
    refine ⟨v0, fun a ha b hb hab => hex a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab, ?_⟩
    by_cases hvA : v0 ∈ A
    · have hvB : v0 ∉ B := fun h => Finset.disjoint_left.mp hdisj hvA h
      rw [Finset.erase_eq_of_notMem hvB, Finset.card_erase_of_mem hvA]
      have : 1 ≤ A.card := Finset.card_pos.mpr ⟨v0, hvA⟩
      omega
    · rw [Finset.erase_eq_of_notMem hvA]
      have := Finset.pred_card_le_card_erase (a := v0) (s := B)
      omega

/- ### Part 1: Padded Variant of Lemma 2.2 (`build_pad_chain` + `padded_lemma_2_2`) -/

/-- Build a Blue alternating chain `Q = [b0, x0, b1, x1, ..., x_{t-1}, b_t]` of length `2 * t + 1`
using `t >= 1` vertices `lP` in `P` and `t + 1` vertices in `B0 \ Forb`, with `b0 ∉ Forb0`. -/
private lemma build_pad_chain {V : Type*} [DecidableEq V] {B : SimpleGraph V}
    {B0 P Forb Forb0 : Finset V} (hdisjPB : Disjoint P B0)
    (ht1 : 1 ≤ P.card)
    (hForb : Forb.card ≤ 2) (hForb0 : Forb0.card ≤ 1)
    (hdeg : ∀ x ∈ P, P.card + 3 ≤ (B0.filter (B.Adj x)).card)
    (hcomm : (∀ x ∈ P, ∀ y ∈ P, x ≠ y → P.card + 2 ≤ (B0.filter (fun b => B.Adj x b ∧ B.Adj y b)).card) ∨
             (P.card ≤ 3 ∧ ∃ z0 ∈ P, ∀ x ∈ P, x ≠ z0 → P.card + 2 ≤ (B0.filter (fun b => B.Adj z0 b ∧ B.Adj x b)).card)) :
    ∃ (Q : List V) (QB : Finset V),
      Q.length = 2 * P.card + 1 ∧ Q.Nodup ∧ Q.IsChain B.Adj ∧
      QB ⊆ B0 \ Forb ∧ QB.card = P.card + 1 ∧
      (∀ v ∈ Q, v ∈ P ∨ v ∈ QB) ∧
      ∃ hne : Q ≠ [], Q.head hne ∈ QB ∧ Q.head hne ∉ Forb0 ∧ Q.getLast hne ∈ QB := by
  set t := P.card
  have ht1' : 1 ≤ t := ht1
  have hex_lP : ∃ (lP : List V) (_hlen : lP.length = t), lP.Nodup ∧ (∀ x ∈ lP, x ∈ P) ∧
      ∀ r (h1 : 1 ≤ r) (h2 : r < t),
        t + 2 ≤ (B0.filter (fun b => B.Adj (lP[r - 1]'(by omega)) b ∧ B.Adj (lP[r]'(by omega)) b)).card := by
    rcases hcomm with hall | ⟨ht3, z0, hz0, hstar⟩
    · obtain ⟨lP, hlen, hnd, hsub⟩ := finset_choose_list P (le_refl t)
      refine ⟨lP, hlen, hnd, hsub, fun r h1 h2 => ?_⟩
      have hne : lP[r - 1]'(by omega) ≠ lP[r]'(by omega) := fun heq => by
        have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
      exact hall _ (hsub _ (List.getElem_mem _)) _ (hsub _ (List.getElem_mem _)) hne
    · by_cases ht1_eq : t = 1
      · refine ⟨[z0], by simp [ht1_eq], List.nodup_singleton z0, fun x hx => (List.mem_singleton.mp hx) ▸ hz0,
          fun r h1 h2 => by omega⟩
      · by_cases ht2_eq : t = 2
        · obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hz0]; omega : 0 < (P.erase z0).card)
          have hx1_ne : x1 ≠ z0 := (Finset.mem_erase.mp hx1).1
          have hx1P : x1 ∈ P := Finset.mem_of_mem_erase hx1
          refine ⟨[z0, x1], by simp [ht2_eq],
            List.nodup_cons.mpr ⟨fun h => hx1_ne (List.mem_singleton.mp h).symm, List.nodup_singleton x1⟩,
            fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact hz0; exact hx1P,
            fun r h1 h2 => ?_⟩
          have hr1 : r = 1 := by omega
          subst hr1; exact hstar x1 hx1P hx1_ne
        · have ht3_eq : t = 3 := by omega
          obtain ⟨x1, hx1, x2, hx2, hx12⟩ := exists_two_mem (by rw [Finset.card_erase_of_mem hz0]; omega : 2 ≤ (P.erase z0).card)
          have hx1_ne : x1 ≠ z0 := (Finset.mem_erase.mp hx1).1
          have hx2_ne : x2 ≠ z0 := (Finset.mem_erase.mp hx2).1
          have hx1P : x1 ∈ P := Finset.mem_of_mem_erase hx1
          have hx2P : x2 ∈ P := Finset.mem_of_mem_erase hx2
          refine ⟨[x1, z0, x2], by simp [ht3_eq], ?_, ?_, fun r h1 h2 => ?_⟩
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              not_false_eq_true, List.nodup_nil, and_true]
            exact ⟨⟨hx1_ne, hx12⟩, hx2_ne.symm⟩
          · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl; exact hx1P; exact hz0; exact hx2P
          · by_cases hr1 : r = 1
            · subst hr1
              have hcomm1 := hstar x1 hx1P hx1_ne
              have heq : B0.filter (fun b => B.Adj x1 b ∧ B.Adj z0 b) = B0.filter (fun b => B.Adj z0 b ∧ B.Adj x1 b) := by
                ext b; simp [and_comm]
              simpa [heq] using hcomm1
            · have hr2 : r = 2 := by omega
              subst hr2; exact hstar x2 hx2P hx2_ne
  obtain ⟨lP, hlP_len, hlP_nd, hlP_sub, hlP_comm⟩ := hex_lP
  -- Build `fB : Fin (t + 1) → V` inductively!
  have hex_seq : ∀ r : ℕ, r ≤ t + 1 →
      ∃ f : Fin r → V, Function.Injective f ∧ (∀ i, f i ∈ B0 \ Forb) ∧
        (∀ i (hi : i.val = 0), f i ∉ Forb0 ∧ B.Adj (lP[0]'(by omega)) (f i)) ∧
        (∀ i (h1 : 1 ≤ i.val) (h2 : i.val < t),
          B.Adj (lP[i.val - 1]'(by omega)) (f i) ∧ B.Adj (lP[i.val]'(by omega)) (f i)) ∧
        (∀ i (ht : i.val = t), B.Adj (lP[t - 1]'(by omega)) (f i)) := by
    intro r
    induction r with
    | zero =>
      intro _; exact ⟨fun i => Fin.elim0 i, fun a => Fin.elim0 a, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ r ih =>
      intro hr
      obtain ⟨f, hf_inj, hf_mem, hf0, hfmid, hft⟩ := ih (by omega)
      let used : Finset V := Finset.univ.image f
      have hused : used.card ≤ r := (Finset.card_image_le).trans (by simp)
      -- Choose the `r`-th vertex `y ∈ B0 \ (Forb ∪ used)` with the right adjacency!
      have hex_y : ∃ y ∈ B0 \ Forb, y ∉ used ∧
          (r = 0 → y ∉ Forb0 ∧ B.Adj (lP[0]'(by omega)) y) ∧
          (∀ (_ : 1 ≤ r) (_ : r < t), B.Adj (lP[r - 1]'(by omega)) y ∧ B.Adj (lP[r]'(by omega)) y) ∧
          (r = t → B.Adj (lP[t - 1]'(by omega)) y) := by
        by_cases hr0 : r = 0
        · subst hr0
          let cand := (B0.filter (B.Adj (lP[0]'(by omega)))) \ (Forb ∪ Forb0)
          have hpos : 0 < cand.card := by
            have h1 := hdeg (lP[0]'(by omega)) (hlP_sub _ (List.getElem_mem _))
            have hsub : B0.filter (B.Adj (lP[0]'(by omega))) ⊆ cand ∪ (Forb ∪ Forb0) := by
              intro w hw; by_cases h : w ∈ Forb ∪ Forb0
              · exact Finset.mem_union_right _ h
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, h⟩)
            have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have h3 := Finset.card_union_le Forb Forb0
            omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
          have hyf := Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1
          have hynot := (Finset.mem_sdiff.mp hy).2
          have hyU : y ∉ used := by simp [used]
          exact ⟨y, Finset.mem_sdiff.mpr ⟨hyf.1, fun h => hynot (Finset.mem_union_left _ h)⟩, hyU,
            fun _ => ⟨fun h => hynot (Finset.mem_union_right _ h), hyf.2⟩,
            fun h1 _ => by omega, fun ht => by omega⟩
        · by_cases hrt : r < t
          · let cand := (B0.filter (fun b => B.Adj (lP[r - 1]'(by omega)) b ∧ B.Adj (lP[r]'(by omega)) b)) \ (Forb ∪ used)
            have hpos : 0 < cand.card := by
              have h1 := hlP_comm r (by omega) hrt
              have hsub : B0.filter (fun b => B.Adj (lP[r - 1]'(by omega)) b ∧ B.Adj (lP[r]'(by omega)) b) ⊆
                  cand ∪ (Forb ∪ used) := by
                intro w hw; by_cases h : w ∈ Forb ∪ used
                · exact Finset.mem_union_right _ h
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, h⟩)
              have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              have h3 := Finset.card_union_le Forb used
              omega
            obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
            have hyf := Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1
            have hynot := (Finset.mem_sdiff.mp hy).2
            exact ⟨y, Finset.mem_sdiff.mpr ⟨hyf.1, fun h => hynot (Finset.mem_union_left _ h)⟩,
              fun h => hynot (Finset.mem_union_right _ h),
              fun h0 => by omega, fun _ _ => hyf.2, fun ht => by omega⟩
          · have hreq : r = t := by omega
            let cand := (B0.filter (B.Adj (lP[t - 1]'(by omega)))) \ (Forb ∪ used)
            have hpos : 0 < cand.card := by
              have h1 := hdeg (lP[t - 1]'(by omega)) (hlP_sub _ (List.getElem_mem _))
              have hsub : B0.filter (B.Adj (lP[t - 1]'(by omega))) ⊆ cand ∪ (Forb ∪ used) := by
                intro w hw; by_cases h : w ∈ Forb ∪ used
                · exact Finset.mem_union_right _ h
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, h⟩)
              have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              have h3 := Finset.card_union_le Forb used
              omega
            obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
            have hyf := Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1
            have hynot := (Finset.mem_sdiff.mp hy).2
            exact ⟨y, Finset.mem_sdiff.mpr ⟨hyf.1, fun h => hynot (Finset.mem_union_left _ h)⟩,
              fun h => hynot (Finset.mem_union_right _ h),
              fun h0 => by omega, fun _ hlt => by omega, fun _ => hyf.2⟩
      obtain ⟨y, hyB, hyU, hy0, hymid, hyt⟩ := hex_y
      let f' : Fin (r + 1) → V := fun i => if hi : i.val < r then f ⟨i.val, hi⟩ else y
      refine ⟨f', ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab; dsimp only [f'] at hab
        by_cases ha : a.val < r <;> by_cases hb : b.val < r
        · rw [dif_pos ha, dif_pos hb] at hab
          have hval := congrArg Fin.val (hf_inj hab); dsimp at hval; exact Fin.ext hval
        · rw [dif_pos ha, dif_neg hb] at hab
          exact False.elim (hyU (hab ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)))
        · rw [dif_neg ha, dif_pos hb] at hab
          exact False.elim (hyU (hab.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)))
        · exact Fin.ext (by omega)
      · intro i; dsimp only [f']; split_ifs with hi
        · exact hf_mem ⟨i.val, hi⟩
        · exact hyB
      · intro i hi0; dsimp only [f']; split_ifs with hi
        · exact hf0 ⟨i.val, hi⟩ hi0
        · exact hy0 (by omega)
      · intro i h1 h2; dsimp only [f']; split_ifs with hi
        · exact hfmid ⟨i.val, hi⟩ h1 h2
        · have : r = i.val := by omega
          simpa [this] using hymid (by omega) (by omega)
      · intro i hit; dsimp only [f']; split_ifs with hi
        · exact hft ⟨i.val, hi⟩ hit
        · exact hyt (by omega)
  obtain ⟨f, hf_inj, hf_mem, hf0, hfmid, hft⟩ := hex_seq (t + 1) le_rfl
  let QB : Finset V := Finset.univ.image f
  have hQB_sub : QB ⊆ B0 \ Forb := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hf_mem i
  have hQB_card : QB.card = t + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  -- Build `Q : List V := List.ofFn (fun i : Fin (2 * t + 1) => if i.val % 2 = 0 then f (i/2) else lP[i/2])`!
  let qf : Fin (2 * t + 1) → V := fun i =>
    if h : i.val % 2 = 0 then f ⟨i.val / 2, by omega⟩ else lP[i.val / 2]'(by omega)
  let Q : List V := List.ofFn qf
  have hqf_inj : Function.Injective qf := by
    intro a b hab; dsimp only [qf] at hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · rw [dif_pos ha, dif_pos hb] at hab
      have := congrArg Fin.val (hf_inj hab); dsimp at this; exact Fin.ext (by omega)
    · rw [dif_pos ha, dif_neg hb] at hab
      exact False.elim (Finset.disjoint_left.mp hdisjPB (hlP_sub _ (List.getElem_mem _))
        (hab ▸ (Finset.mem_sdiff.mp (hf_mem _)).1))
    · rw [dif_neg ha, dif_pos hb] at hab
      exact False.elim (Finset.disjoint_left.mp hdisjPB (hlP_sub _ (List.getElem_mem _))
        (hab.symm ▸ (Finset.mem_sdiff.mp (hf_mem _)).1))
    · rw [dif_neg ha, dif_neg hb] at hab
      have hidx := (List.Nodup.getElem_inj_iff hlP_nd).mp hab
      exact Fin.ext (by omega)
  have hQ_len : Q.length = 2 * t + 1 := List.length_ofFn
  have hQ_nd : Q.Nodup := List.nodup_ofFn.mpr hqf_inj
  have hQ_ch : Q.IsChain B.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [Q, List.getElem_ofFn, qf]
    by_cases hpar : i % 2 = 0
    · rw [dif_pos hpar, dif_neg (by omega)]
      have hdiv : (i + 1) / 2 = i / 2 := by omega
      have hidx : i / 2 < t := by rw [hQ_len] at hi; omega
      by_cases hi0 : i / 2 = 0
      · have heq1 : (⟨i / 2, by omega⟩ : Fin (t + 1)) = ⟨0, by omega⟩ := Fin.ext hi0
        rw [heq1]
        have h1 := (hf0 ⟨0, by omega⟩ rfl).2
        have heq2 : lP[(i + 1) / 2]'(by omega) = lP[0]'(by omega) := by congr 1; omega
        rw [heq2]; exact h1.symm
      · have h1 := (hfmid ⟨i / 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)).2
        have heq2 : lP[(i + 1) / 2]'(by omega) = lP[i / 2]'(by omega) := by congr 1
        rw [heq2]; exact h1.symm
    · rw [dif_neg hpar, dif_pos (by omega)]
      have hidx : (i + 1) / 2 = i / 2 + 1 := by omega
      by_cases hilast : (i + 1) / 2 = t
      · have heq1 : (⟨(i + 1) / 2, by omega⟩ : Fin (t + 1)) = ⟨t, by omega⟩ := Fin.ext hilast
        rw [heq1]
        have h1 := hft ⟨t, by omega⟩ rfl
        have heq2 : lP[i / 2]'(by omega) = lP[t - 1]'(by omega) := by congr 1; omega
        rw [heq2]; exact h1
      · have h1 := (hfmid ⟨(i + 1) / 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1
        have heq2 : lP[i / 2]'(by omega) = lP[(i + 1) / 2 - 1]'(by omega) := by congr 1; omega
        rw [heq2]; exact h1
  have hQ_sub : ∀ v ∈ Q, v ∈ P ∨ v ∈ QB := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    dsimp only [qf]; split_ifs
    · exact Or.inr (Finset.mem_image_of_mem f (Finset.mem_univ _))
    · exact Or.inl (hlP_sub _ (List.getElem_mem _))
  have hQ_ne : Q ≠ [] := by intro h; rw [h] at hQ_len; simp at hQ_len
  refine ⟨Q, QB, hQ_len, hQ_nd, hQ_ch, hQB_sub, hQB_card, hQ_sub, hQ_ne, ?_, ?_, ?_⟩
  · rw [List.head_eq_getElem]; simp only [Q, List.getElem_ofFn, qf, dif_pos (by omega : 0 % 2 = 0)]
    exact Finset.mem_image_of_mem f (Finset.mem_univ _)
  · rw [List.head_eq_getElem]; simp only [Q, List.getElem_ofFn, qf, dif_pos (by omega : 0 % 2 = 0)]
    exact (hf0 ⟨0, by omega⟩ rfl).1
  · rw [List.getLast_eq_getElem]; simp only [Q, List.getElem_ofFn, hQ_len, qf, dif_pos (by omega : (2 * t + 1 - 1) % 2 = 0)]
    exact Finset.mem_image_of_mem f (Finset.mem_univ _)

/-- Helper: splice a Blue alternating path of `m` vertices in `Aset` and `m` vertices in `Bset`
with `Q` (`b0 - ... - bt` in `P ∪ QB`)! -/
private lemma bip_alt_chain_of_sizes {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hdisj : Disjoint A B) (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    {r : ℕ} (hrA : r ≤ A.card) (hrB : r ≤ B.card) :
    ∃ l : List V, l.length = 2 * r ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ A ∪ B) ∧ l.IsChain G.Adj ∧
      (∀ (hr1 : 1 ≤ r) (hne : l ≠ []), l.head hne ∈ A ∧ l.getLast hne ∈ B) := by
  obtain ⟨la, hla_len, hla_nd, hla_sub⟩ := finset_choose_list A hrA
  obtain ⟨lb, hlb_len, hlb_nd, hlb_sub⟩ := finset_choose_list B hrB
  let l := interleaveList la lb
  have hlen : l.length = 2 * r := by rw [interleaveList_length la lb (by omega), hla_len]
  have hnd : l.Nodup := nodup_interleaveList la lb (by omega) hla_nd hlb_nd
    (fun x hx1 hx2 => Finset.disjoint_left.mp hdisj (hla_sub x hx1) (hlb_sub x hx2))
  have hsub : ∀ x ∈ l, x ∈ A ∪ B := fun x hx => by
    rcases (mem_interleaveList la lb (by omega) x).mp hx with h1 | h2
    · exact Finset.mem_union_left _ (hla_sub x h1)
    · exact Finset.mem_union_right _ (hlb_sub x h2)
  have hch : l.IsChain G.Adj := isChain_interleaveList hAB la lb (by omega) hla_sub hlb_sub
  refine ⟨l, hlen, hnd, hsub, hch, fun hr1 hne => ?_⟩
  cases la with
  | nil => simp at hla_len; omega
  | cons a ta =>
    cases lb with
    | nil => simp at hlb_len; omega
    | cons b tb =>
      have hne_b : b :: tb ≠ [] := List.cons_ne_nil _ _
      constructor
      · exact hla_sub a List.mem_cons_self
      · have hl := getLast_interleaveList (a :: ta) (b :: tb) (by omega) (List.cons_ne_nil _ _) hne_b
        rw [hl]; exact hlb_sub _ (List.getLast_mem hne_b)

/-- Unified Padded Variant of Lemma 2.2 (works for both Subcase 2b and Subcase 2a Fallback!). -/
lemma padded_lemma_2_2 {N k : ℕ} (hk4 : 4 ≤ k)
    {R B : SimpleGraph (Fin N)}
    (hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R))
    (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B))
    {S Afull Bfull A0 B0 P : Finset (Fin N)}
    (hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (hdisj_RB : ∀ u v, ¬ (R.Adj u v ∧ B.Adj u v))
    (hS_ge : 2 * k + 3 ≤ S.card)
    (hAfullS : Afull ⊆ S) (hBfullS : Bfull ⊆ S) (hdisj_full : Disjoint Afull Bfull)
    (hA0_sub : A0 ⊆ Afull) (hB0_sub : B0 ⊆ Bfull)
    (hdiff_le : (Afull \ A0).card + (Bfull \ B0).card ≤ 1)
    (hsum_full : 2 * k - 1 ≤ Afull.card + Bfull.card ∨
      ∃ Acl Bcl : Finset (Fin N), Disjoint Acl Bcl ∧ A0 ⊆ Acl ∧ B0 ⊆ Bcl ∧
        Disjoint (Acl \ Afull) (S \ (Afull ∪ Bfull)) ∧ Disjoint (Bcl \ Bfull) (S \ (Afull ∪ Bfull)) ∧
        2 * k - 1 ≤ Acl.card + Bcl.card ∧
        (∀ u ∈ Acl, ∀ v ∈ Acl, u ≠ v → R.Adj u v) ∧
        (∀ u ∈ Bcl, ∀ v ∈ Bcl, u ≠ v → R.Adj u v))
    (hA0_ge3 : 3 ≤ A0.card) (hA0_le : A0.card ≤ k)
    (hB0_ge : k ≤ B0.card)
    (hAB_blue : ∀ a ∈ A0, ∀ b ∈ B0, B.Adj a b)
    (hBfull_red : (Bfull = B0 ∧ k + 1 ≤ B0.card) ∨ (∀ u ∈ Bfull, ∀ v ∈ Bfull, u ≠ v → R.Adj u v))
    (hAfull_red : Afull = A0 ∨ (∀ u ∈ Afull, ∀ v ∈ Afull, u ≠ v → R.Adj u v))
    (hP_disj : Disjoint P S)
    (hP_card : P.card = k + 1 - A0.card)
    (hP_deg : ∀ x ∈ P, P.card + 3 ≤ (B0.filter (B.Adj x)).card)
    (hP_comm : (∀ x ∈ P, ∀ y ∈ P, x ≠ y → P.card + 2 ≤ (B0.filter (fun b => B.Adj x b ∧ B.Adj y b)).card) ∨
               (P.card ≤ 3 ∧ ∃ z0 ∈ P, ∀ x ∈ P, x ≠ z0 → P.card + 2 ≤ (B0.filter (fun b => B.Adj z0 b ∧ B.Adj x b)).card)) :
    ∃ V1 V2 : Finset (Fin N),
      V1 ⊆ S ∧ V2 ⊆ S ∧ Disjoint V1 V2 ∧
      S.card ≤ V1.card + V2.card + ((Afull \ A0).card + (Bfull \ B0).card + 1) ∧
      V1.card ≤ 2 * k ∧ V2.card ≤ 2 * k ∧
      (∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → R.Adj u v) ∧
      (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → R.Adj u v) ∧
      (∀ u ∈ V1, ∀ v ∈ V2, B.Adj u v) := by
  have hA0S : A0 ⊆ S := hA0_sub.trans hAfullS
  have hB0S : B0 ⊆ S := hB0_sub.trans hBfullS
  have hdisj0 : Disjoint A0 B0 := hdisj_full.mono hA0_sub hB0_sub
  have hdisjPB0 : Disjoint P B0 := hP_disj.mono_right hB0S
  have hdisjPA0 : Disjoint P A0 := hP_disj.mono_right hA0S
  have ht1 : 1 ≤ P.card := by omega
  -- Helper: close a Blue `C_{2k+1}` from an alternating block `(A', B')` + `Q` + a head/tail segment!
  -- First prove Step 1: `A0` is a Red clique (no Blue edge `a1 a2` in `A0`)!
  have hA0_red : ∀ u ∈ A0, ∀ v ∈ A0, u ≠ v → R.Adj u v := by
    intro a1 ha1 a2 ha2 ha12
    refine (hS_cov a1 (hA0S ha1) a2 (hA0S ha2) ha12).resolve_right (fun hBa12 => hnoB ?_)
    obtain ⟨Q, QB, hQlen, hQnd, hQch, hQBsub, hQBcard, hQsub, hQne, hQhd, _, hQlast⟩ :=
      build_pad_chain (Forb := ∅) (Forb0 := ∅) hdisjPB0 ht1 (by simp) (by simp) hP_deg hP_comm
    let Arem := (A0.erase a1).erase a2
    let Brem := B0 \ QB
    have hArem_card : Arem.card = A0.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha12.symm, ha2⟩), Finset.card_erase_of_mem ha1]; omega
    have hBrem_card : A0.card - 2 ≤ Brem.card := by
      have hQB_B0 : QB ⊆ B0 := hQBsub.trans Finset.sdiff_subset
      rw [Finset.card_sdiff_of_subset hQB_B0, hQBcard]; omega
    obtain ⟨Mlist, hMlen, hMnd, hMsub, hMch, hMends⟩ := bip_alt_chain_of_sizes
      (hdisj0.mono (Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _)) Finset.sdiff_subset)
      (fun a ha b hb => hAB_blue a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)) b (Finset.mem_sdiff.mp hb).1)
      (le_of_eq hArem_card.symm) hBrem_card
    -- Order: `[a1, a2] ++ Mlist.reverse ++ Q`! Wait: `Mlist` starts in `Arem` and ends in `Brem`, so `Mlist.reverse`
    -- starts in `Brem` (adj to `a2`!) and ends in `Arem` (adj to `Q.head ∈ QB`!), and `Q.getLast ∈ QB` is adj to `a1`!
    have hMne : Mlist ≠ [] := by intro h; rw [h] at hMlen; simp at hMlen; omega
    have hMrev_ne : Mlist.reverse ≠ [] := by simp [hMne]
    have hMrev_ch : Mlist.reverse.IsChain B.Adj := by
      have hrev : ∀ (l : List (Fin N)), l.IsChain B.Adj → l.reverse.IsChain B.Adj := by
        intro l hl; induction l with
        | nil => simp
        | cons x t ih =>
          cases t with
          | nil => simp
          | cons y s =>
            have hxy : B.Adj x y := by cases hl with | cons_cons h1 _ => exact h1
            have ht : (y :: s).IsChain B.Adj := by cases hl with | cons_cons _ h2 => exact h2
            rw [List.reverse_cons]
            refine isChain_append_of_ne_nil (by simp) (List.cons_ne_nil _ _) (ih ht) (List.IsChain.singleton x) ?_
            simp [hxy.symm]
      exact hrev Mlist hMch
    let cyc := [a1, a2] ++ (Mlist.reverse ++ Q)
    have hdisj_MQ : ∀ x ∈ Mlist.reverse, ∀ y ∈ Q, x ≠ y := by
      intro x hx y hy hxy; subst hxy
      have hxAB := hMsub x (List.mem_reverse.mp hx)
      rcases hQsub x hy with hxP | hxQB
      · rcases Finset.mem_union.mp hxAB with hA | hB
        · exact Finset.disjoint_left.mp hdisjPA0 hxP (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))
        · exact Finset.disjoint_left.mp hdisjPB0 hxP (Finset.mem_sdiff.mp hB).1
      · rcases Finset.mem_union.mp hxAB with hA | hB
        · exact Finset.disjoint_left.mp hdisj0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))
            ((Finset.mem_sdiff.mp (hQBsub hxQB)).1)
        · exact (Finset.mem_sdiff.mp hB).2 hxQB
    have hdisj_12 : ∀ x ∈ ([a1, a2] : List (Fin N)), ∀ y ∈ Mlist.reverse ++ Q, x ≠ y := by
      intro x hx y hy hxy; subst hxy
      have hx12 : x = a1 ∨ x = a2 := by simpa using hx
      rcases List.mem_append.mp hy with hyM | hyQ
      · rcases Finset.mem_union.mp (hMsub x (List.mem_reverse.mp hyM)) with hA | hB
        · rcases hx12 with rfl | rfl
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hA)).1 rfl
          · exact (Finset.mem_erase.mp hA).1 rfl
        · rcases hx12 with rfl | rfl
          · exact Finset.disjoint_left.mp hdisj0 ha1 (Finset.mem_sdiff.mp hB).1
          · exact Finset.disjoint_left.mp hdisj0 ha2 (Finset.mem_sdiff.mp hB).1
      · rcases hQsub x hyQ with hP | hQB
        · rcases hx12 with rfl | rfl
          · exact Finset.disjoint_left.mp hdisjPA0 hP ha1
          · exact Finset.disjoint_left.mp hdisjPA0 hP ha2
        · rcases hx12 with rfl | rfl
          · exact Finset.disjoint_left.mp hdisj0 ha1 (Finset.mem_sdiff.mp (hQBsub hQB)).1
          · exact Finset.disjoint_left.mp hdisj0 ha2 (Finset.mem_sdiff.mp (hQBsub hQB)).1
    have hMQ_ch : (Mlist.reverse ++ Q).IsChain B.Adj :=
      isChain_append_of_ne_nil hMrev_ne hQne hMrev_ch hQch (by
        rw [List.getLast_reverse]
        exact hAB_blue _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hMends (by omega) hMne).1))
          _ (Finset.mem_sdiff.mp (hQBsub hQhd)).1)
    have hcyc_ch : cyc.IsChain B.Adj :=
      isChain_append_of_ne_nil (List.cons_ne_nil _ _) (List.append_ne_nil_of_right_ne_nil _ hQne)
        (List.IsChain.cons_cons hBa12 (List.IsChain.singleton a2)) hMQ_ch (by
          rw [List.head_append_of_ne_nil hMrev_ne, List.head_reverse]
          simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
          exact hAB_blue a2 ha2 _ (Finset.mem_sdiff.mp (hMends (by omega) hMne).2).1)
    have hcyc_nd : cyc.Nodup :=
      List.nodup_append.mpr ⟨by simp [ha12], List.nodup_append.mpr ⟨List.nodup_reverse.mpr hMnd, hQnd, hdisj_MQ⟩, hdisj_12⟩
    refine cycle_of_list (by omega) cyc (by simp [cyc, hMlen, hQlen]; omega) hcyc_nd hcyc_ch ?_
    rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hQne),
        List.getLast_append_of_ne_nil _ hQne, List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
    exact (hAB_blue a1 ha1 _ (Finset.mem_sdiff.mp (hQBsub hQlast)).1).symm
  -- Step 2: `Afull` and `Bfull` are BOTH Red cliques!
  have hAfull_is_red : ∀ u ∈ Afull, ∀ v ∈ Afull, u ≠ v → R.Adj u v := by
    rcases hAfull_red with rfl | h; exact hA0_red; exact h
  have hBfull_is_red : ∀ u ∈ Bfull, ∀ v ∈ Bfull, u ≠ v → R.Adj u v := by
    rcases hBfull_red with ⟨hBeq, hB0_k1⟩ | h
    · rw [hBeq]
      intro b1 hb1 b2 hb2 hb12
      refine (hS_cov b1 (hB0S hb1) b2 (hB0S hb2) hb12).resolve_right (fun hBb12 => hnoB ?_)
      obtain ⟨Q, QB, hQlen, hQnd, hQch, hQBsub, hQBcard, hQsub, hQne, hQhd, _, hQlast⟩ :=
        build_pad_chain (Forb := {b1, b2}) (Forb0 := ∅) hdisjPB0 ht1
          (by rw [Finset.card_pair hb12]) (by simp) hP_deg hP_comm
      -- Pick 2 distinct vertices `a_first, a_last ∈ A0`, and `r = A0.card - 3` alternating pairs in `A0 \ {a_first, a_last}`
      -- and `B0 \ (QB ∪ {b1, b2})`!
      -- Cycle: `[b1, b2] ++ [a_first] ++ (Mlist : B-A alternating of len 2*(a-3)) ++ Q ++ [a_last]`?
      -- Wait: if `a = 3`, `Mlist = []` and `[b1, b2, a_first] ++ Q ++ [a_last]` has length `3 + (2t+1) + 1 = 2t + 5 = 2(k-2)+5 = 2k+1`!
      -- If `a >= 4`: `Mlist` starts in `Brem`, ends in `Arem`, so `[b1, b2, a_first] ++ Mlist ++ Q ++ [a_last]`!
      -- Wait: `Mlist` ends in `Arem` -> adj to `Q.head ∈ QB`! `a_first` adj to `Mlist.head ∈ Brem`!
      -- Length: `3 + 2*(a - 3) + (2t + 1) + 1 = 2*(a + t) - 1 = 2k + 1`!!
      obtain ⟨af, haf, al, hal, hafl⟩ := exists_two_mem (by omega : 2 ≤ A0.card)
      let Arem := (A0.erase af).erase al
      let Brem := B0 \ (QB ∪ {b1, b2})
      have hArem_card : Arem.card = A0.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hafl.symm, hal⟩), Finset.card_erase_of_mem haf]; omega
      have hBrem_card : A0.card - 3 ≤ Brem.card := by
        have hsub : QB ∪ {b1, b2} ⊆ B0 := Finset.union_subset (hQBsub.trans Finset.sdiff_subset)
          (Finset.insert_subset_iff.mpr ⟨hb1, Finset.singleton_subset_iff.mpr hb2⟩)
        rw [Finset.card_sdiff_of_subset hsub]
        have hle := Finset.card_union_le QB {b1, b2}
        have hp : ({b1, b2} : Finset (Fin N)).card = 2 := Finset.card_pair hb12
        omega
      -- Choose `Mlist` of length `2 * (A0.card - 3)` starting in `Brem` and ending in `Arem`!
      obtain ⟨Mlist, hMlen, hMnd, hMsub, hMch, hMends⟩ := bip_alt_chain_of_sizes
        (hdisj0.symm.mono Finset.sdiff_subset (Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _)))
        (fun b hb a ha => (hAB_blue a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)) b (Finset.mem_sdiff.mp hb).1).symm)
        hBrem_card (by omega : A0.card - 3 ≤ Arem.card)
      let head3 := [b1, b2, af]
      let cyc := head3 ++ Mlist ++ Q ++ [al]
      have hdisj_MQ : ∀ x ∈ Mlist, ∀ y ∈ Q, x ≠ y := by
        intro x hx y hy hxy; subst hxy
        rcases Finset.mem_union.mp (hMsub x hx) with hB | hA
        · rcases hQsub x hy with hP | hQB
          · exact Finset.disjoint_left.mp hdisjPB0 hP (Finset.mem_sdiff.mp hB).1
          · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_union_left _ hQB)
        · rcases hQsub x hy with hP | hQB
          · exact Finset.disjoint_left.mp hdisjPA0 hP (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))
          · exact Finset.disjoint_left.mp hdisj0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))
              (Finset.mem_sdiff.mp (hQBsub hQB)).1
      have hdisj_hM : ∀ x ∈ head3, ∀ y ∈ Mlist, x ≠ y := by
        intro x hx y hy hxy; subst hxy
        simp only [head3, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases Finset.mem_union.mp (hMsub x hy) with hB | hA
        · rcases hx with rfl | rfl | rfl
          · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
          · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          · exact Finset.disjoint_left.mp hdisj0 haf (Finset.mem_sdiff.mp hB).1
        · rcases hx with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp hdisj0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA)) hb1
          · exact Finset.disjoint_left.mp hdisj0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA)) hb2
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hA)).1 rfl
      have hdisj_hQ : ∀ x ∈ head3, ∀ y ∈ Q, x ≠ y := by
        intro x hx y hy hxy; subst hxy
        simp only [head3, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hQsub x hy with hP | hQB
        · rcases hx with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp hdisjPB0 hP hb1
          · exact Finset.disjoint_left.mp hdisjPB0 hP hb2
          · exact Finset.disjoint_left.mp hdisjPA0 hP haf
        · rcases hx with rfl | rfl | rfl
          · exact (Finset.mem_sdiff.mp (hQBsub hQB)).2 (Finset.mem_insert_self _ _)
          · exact (Finset.mem_sdiff.mp (hQBsub hQB)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · exact Finset.disjoint_left.mp hdisj0 haf (Finset.mem_sdiff.mp (hQBsub hQB)).1
      have hdisj_al : ∀ x ∈ head3 ++ Mlist ++ Q, x ≠ al := by
        intro x hx heq; subst heq
        rcases List.mem_append.mp hx with h1 | hQ
        · rcases List.mem_append.mp h1 with hh | hM
          · simp only [head3, List.mem_cons, List.not_mem_nil, or_false] at hh
            rcases hh with h | h | h
            · exact Finset.disjoint_left.mp hdisj0 hal (h ▸ hb1)
            · exact Finset.disjoint_left.mp hdisj0 hal (h ▸ hb2)
            · exact hafl h.symm
          · rcases Finset.mem_union.mp (hMsub x hM) with hB | hA
            · exact Finset.disjoint_left.mp hdisj0 hal (Finset.mem_sdiff.mp hB).1
            · exact (Finset.mem_erase.mp hA).1 rfl
        · rcases hQsub x hQ with hP | hQB
          · exact Finset.disjoint_left.mp hdisjPA0 hP hal
          · exact Finset.disjoint_left.mp hdisj0 hal (Finset.mem_sdiff.mp (hQBsub hQB)).1
      have hhead3_nd : head3.Nodup := by
        simp only [head3, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hb12, fun h => Finset.disjoint_left.mp hdisj0 (h ▸ haf) hb1⟩,
          fun h => Finset.disjoint_left.mp hdisj0 (h ▸ haf) hb2⟩
      have hcyc_nd : cyc.Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hhead3_nd, hMnd, hdisj_hM⟩,
          hQnd, fun x hx y hy => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact hdisj_hQ x h1 y hy
            · exact hdisj_MQ x h2 y hy⟩, List.nodup_singleton al, fun x hx y hy => by
              rw [List.mem_singleton.mp hy]; exact hdisj_al x hx⟩
      have hhead3_ch : head3.IsChain B.Adj :=
        List.IsChain.cons_cons hBb12 (List.IsChain.cons_cons (hAB_blue af haf b2 hb2).symm (List.IsChain.singleton af))
      have hHM_Q_ch : (head3 ++ Mlist ++ Q).IsChain B.Adj := by
        by_cases hM0 : Mlist = []
        · simp only [hM0, List.append_nil]
          exact isChain_append_of_ne_nil (List.cons_ne_nil _ _) hQne hhead3_ch hQch (by
            simp only [head3, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
            exact hAB_blue af haf _ (Finset.mem_sdiff.mp (hQBsub hQhd)).1)
        · have hr1 : 1 ≤ A0.card - 3 := by
            by_contra h0; exact hM0 (List.length_eq_zero_iff.mp (by omega : Mlist.length = 0))
          have hHM_ch : (head3 ++ Mlist).IsChain B.Adj :=
            isChain_append_of_ne_nil (List.cons_ne_nil _ _) hM0 hhead3_ch hMch (by
              simp only [head3, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
              exact hAB_blue af haf _ (Finset.mem_sdiff.mp (hMends hr1 hM0).1).1)
          exact isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hM0) hQne hHM_ch hQch (by
            rw [List.getLast_append_of_ne_nil _ hM0]
            exact hAB_blue _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hMends hr1 hM0).2))
              _ (Finset.mem_sdiff.mp (hQBsub hQhd)).1)
      have hcyc_ch : cyc.IsChain B.Adj :=
        isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hQne) (List.cons_ne_nil _ _)
          hHM_Q_ch (List.IsChain.singleton al) (by
            rw [List.getLast_append_of_ne_nil _ hQne]
            exact (hAB_blue al hal _ (Finset.mem_sdiff.mp (hQBsub hQlast)).1).symm)
      refine cycle_of_list (by omega) cyc (by simp [cyc, head3, hMlen, hQlen]; omega) hcyc_nd hcyc_ch ?_
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hQne),
          List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) Mlist),
          List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
      exact hAB_blue al hal b1 hb1
    · exact h
  -- Step 3: No `w ∈ S \ (A0 ∪ B0)` has a Blue neighbour in `A0` AND a Blue neighbour in `B0`!
  have hno_bothB : ∀ w ∈ S \ (A0 ∪ B0), ¬ ((∃ a ∈ A0, B.Adj w a) ∧ (∃ b ∈ B0, B.Adj w b)) := by
    rintro w hw ⟨⟨a0, ha0, hwa0⟩, ⟨b0, hb0, hwb0⟩⟩
    have hw_notA : w ∉ A0 := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h)
    have hw_notB : w ∉ B0 := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ h)
    have hw_notP : w ∉ P := fun h => Finset.disjoint_left.mp hP_disj h (Finset.mem_sdiff.mp hw).1
    obtain ⟨Q, QB, hQlen, hQnd, hQch, hQBsub, hQBcard, hQsub, hQne, hQhd, _, hQlast⟩ :=
      build_pad_chain (Forb := {b0}) (Forb0 := ∅) hdisjPB0 ht1 (by simp) (by simp) hP_deg hP_comm
    -- Pick `a1 ∈ A0.erase a0`, and `Mlist` of `r = A0.card - 3` pairs in `(A0.erase a0).erase a1` and `B0 \ (QB ∪ {b0})`!
    -- Cycle: `[w, a0] ++ Mlist (B-A alt, len 2*(a-3)) ++ Q ++ [a1, b0]`!
    -- Total length: `2 + 2*(a - 3) + (2t + 1) + 2 = 2*(a + t) - 1 = 2k + 1`!
    obtain ⟨a1, ha1e⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha0]; omega : 0 < (A0.erase a0).card)
    have ha10 : a1 ≠ a0 := (Finset.mem_erase.mp ha1e).1
    have ha1 : a1 ∈ A0 := Finset.mem_of_mem_erase ha1e
    let Arem := (A0.erase a0).erase a1
    let Brem := B0 \ (QB ∪ {b0})
    have hArem_card : Arem.card = A0.card - 2 := by
      rw [Finset.card_erase_of_mem ha1e, Finset.card_erase_of_mem ha0]; omega
    have hBrem_card : A0.card - 3 ≤ Brem.card := by
      have hsub : QB ∪ {b0} ⊆ B0 := Finset.union_subset (hQBsub.trans Finset.sdiff_subset)
        (Finset.singleton_subset_iff.mpr hb0)
      rw [Finset.card_sdiff_of_subset hsub]
      have hle := Finset.card_union_le QB {b0}
      have hs1 : ({b0} : Finset (Fin N)).card = 1 := Finset.card_singleton b0
      omega
    obtain ⟨Mlist, hMlen, hMnd, hMsub, hMch, hMends⟩ := bip_alt_chain_of_sizes
      (hdisj0.symm.mono Finset.sdiff_subset (Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _)))
      (fun b hb a ha => (hAB_blue a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)) b (Finset.mem_sdiff.mp hb).1).symm)
      hBrem_card (by omega : A0.card - 3 ≤ Arem.card)
    let head2 := [w, a0]
    let tail2 := [a1, b0]
    let cyc := head2 ++ Mlist ++ Q ++ tail2
    have hdisj_MQ : ∀ x ∈ Mlist, ∀ y ∈ Q, x ≠ y := by
      intro x hx y hy hxy; subst hxy
      rcases Finset.mem_union.mp (hMsub x hx) with hB | hA
      · rcases hQsub x hy with hP | hQB
        · exact Finset.disjoint_left.mp hdisjPB0 hP (Finset.mem_sdiff.mp hB).1
        · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_union_left _ hQB)
      · rcases hQsub x hy with hP | hQB
        · exact Finset.disjoint_left.mp hdisjPA0 hP (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))
        · exact Finset.disjoint_left.mp hdisj0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))
            (Finset.mem_sdiff.mp (hQBsub hQB)).1
    have hdisj_hM : ∀ x ∈ head2, ∀ y ∈ Mlist, x ≠ y := by
      intro x hx y hy hxy; subst hxy
      simp only [head2, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases Finset.mem_union.mp (hMsub x hy) with hB | hA
      · rcases hx with rfl | rfl
        · exact hw_notB (Finset.mem_sdiff.mp hB).1
        · exact Finset.disjoint_left.mp hdisj0 ha0 (Finset.mem_sdiff.mp hB).1
      · rcases hx with rfl | rfl
        · exact hw_notA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hA)).1 rfl
    have hdisj_hQ : ∀ x ∈ head2, ∀ y ∈ Q, x ≠ y := by
      intro x hx y hy hxy; subst hxy
      simp only [head2, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hQsub x hy with hP | hQB
      · rcases hx with rfl | rfl; exact hw_notP hP; exact Finset.disjoint_left.mp hdisjPA0 hP ha0
      · rcases hx with rfl | rfl
        · exact hw_notB (Finset.mem_sdiff.mp (hQBsub hQB)).1
        · exact Finset.disjoint_left.mp hdisj0 ha0 (Finset.mem_sdiff.mp (hQBsub hQB)).1
    have hdisj_tail : ∀ x ∈ head2 ++ Mlist ++ Q, ∀ y ∈ tail2, x ≠ y := by
      intro x hx y hy hxy; subst hxy
      simp only [tail2, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases List.mem_append.mp hx with h1 | hQ
      · rcases List.mem_append.mp h1 with hh | hM
        · simp only [head2, List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl <;> rcases hy with h | h
          · exact hw_notA (h ▸ ha1)
          · exact hw_notB (h ▸ hb0)
          · exact ha10 h.symm
          · exact Finset.disjoint_left.mp hdisj0 ha0 (h ▸ hb0)
        · rcases Finset.mem_union.mp (hMsub x hM) with hB | hA
          · rcases hy with rfl | rfl
            · exact Finset.disjoint_left.mp hdisj0 ha1 (Finset.mem_sdiff.mp hB).1
            · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_union_right _ (Finset.mem_singleton_self _))
          · rcases hy with rfl | rfl
            · exact (Finset.mem_erase.mp hA).1 rfl
            · exact Finset.disjoint_left.mp hdisj0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA)) hb0
      · rcases hQsub x hQ with hP | hQB
        · rcases hy with rfl | rfl
          · exact Finset.disjoint_left.mp hdisjPA0 hP ha1
          · exact Finset.disjoint_left.mp hdisjPB0 hP hb0
        · rcases hy with rfl | rfl
          · exact Finset.disjoint_left.mp hdisj0 ha1 (Finset.mem_sdiff.mp (hQBsub hQB)).1
          · exact (Finset.mem_sdiff.mp (hQBsub hQB)).2 (Finset.mem_singleton_self _)
    have hcyc_nd : cyc.Nodup := by
      have hhd2_nd : head2.Nodup := List.nodup_cons.mpr ⟨fun h => hw_notA (List.mem_singleton.mp h ▸ ha0), List.nodup_singleton a0⟩
      have htl2_nd : tail2.Nodup := List.nodup_cons.mpr ⟨fun h => Finset.disjoint_left.mp hdisj0 ha1 (List.mem_singleton.mp h ▸ hb0), List.nodup_singleton b0⟩
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨
        hhd2_nd, hMnd, hdisj_hM⟩,
        hQnd, fun x hx y hy => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact hdisj_hQ x h1 y hy
          · exact hdisj_MQ x h2 y hy⟩,
        htl2_nd, hdisj_tail⟩
    have hhead2_ch : head2.IsChain B.Adj := List.IsChain.cons_cons hwa0 (List.IsChain.singleton a0)
    have htail2_ch : tail2.IsChain B.Adj := List.IsChain.cons_cons (hAB_blue a1 ha1 b0 hb0) (List.IsChain.singleton b0)
    have hHMQ_ch : (head2 ++ Mlist ++ Q).IsChain B.Adj := by
      by_cases hM0 : Mlist = []
      · simp only [hM0, List.append_nil]
        exact isChain_append_of_ne_nil (List.cons_ne_nil _ _) hQne hhead2_ch hQch (by
          simp only [head2, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
          exact hAB_blue a0 ha0 _ (Finset.mem_sdiff.mp (hQBsub hQhd)).1)
      · have hr1 : 1 ≤ A0.card - 3 := by
          by_contra h0; exact hM0 (List.length_eq_zero_iff.mp (by omega : Mlist.length = 0))
        have hHM_ch : (head2 ++ Mlist).IsChain B.Adj :=
          isChain_append_of_ne_nil (List.cons_ne_nil _ _) hM0 hhead2_ch hMch (by
            simp only [head2, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
            exact hAB_blue a0 ha0 _ (Finset.mem_sdiff.mp (hMends hr1 hM0).1).1)
        exact isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hM0) hQne hHM_ch hQch (by
          rw [List.getLast_append_of_ne_nil _ hM0]
          exact hAB_blue _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hMends hr1 hM0).2))
            _ (Finset.mem_sdiff.mp (hQBsub hQhd)).1)
    have hcyc_ch : cyc.IsChain B.Adj :=
      isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hQne) (List.cons_ne_nil _ _)
        hHMQ_ch htail2_ch (by
          rw [List.getLast_append_of_ne_nil _ hQne]
          exact (hAB_blue a1 ha1 _ (Finset.mem_sdiff.mp (hQBsub hQlast)).1).symm)
    apply hnoB
    refine cycle_of_list (by omega) cyc (by simp [cyc, head2, tail2, hMlen, hQlen]; omega) hcyc_nd hcyc_ch ?_
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hQne),
        List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) Mlist),
        List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
    simp only [tail2, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
    exact hwb0.symm
  -- Step 4: Partition `Rrem := S \ (Afull ∪ Bfull)` into `BadR` (`|BadR| <= 1`), `SA`, `SB`!
  let Rrem := S \ (Afull ∪ Bfull)
  let BadR := Rrem.filter (fun w => 2 ≤ (A0.filter (R.Adj w)).card ∧ 2 ≤ (B0.filter (R.Adj w)).card)
  have hBadR_le : BadR.card ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨z1, hz1, z2, hz2, hz12⟩ := exists_two_mem (by omega : 2 ≤ BadR.card)
    have hz1R := (Finset.mem_filter.mp hz1).1
    have hz2R := (Finset.mem_filter.mp hz2).1
    rcases hsum_full with hsum | ⟨Acl, Bcl, hdisj_cl, hA0cl, hB0cl, hAd, hBd, hsum_cl, hAcl, hBcl⟩
    · have h1A : 2 ≤ (Afull.filter (R.Adj z1)).card :=
        (Finset.mem_filter.mp hz1).2.1.trans (Finset.card_le_card (Finset.filter_subset_filter _ hA0_sub))
      have h1B : 2 ≤ (Bfull.filter (R.Adj z1)).card :=
        (Finset.mem_filter.mp hz1).2.2.trans (Finset.card_le_card (Finset.filter_subset_filter _ hB0_sub))
      have h2A : 2 ≤ (Afull.filter (R.Adj z2)).card :=
        (Finset.mem_filter.mp hz2).2.1.trans (Finset.card_le_card (Finset.filter_subset_filter _ hA0_sub))
      have h2B : 2 ≤ (Bfull.filter (R.Adj z2)).card :=
        (Finset.mem_filter.mp hz2).2.2.trans (Finset.card_le_card (Finset.filter_subset_filter _ hB0_sub))
      exact hnoR (two_clique_join_two_bridges (by omega) hdisj_full hAfull_is_red hBfull_is_red hz12
        (fun h => (Finset.mem_sdiff.mp hz1R).2 (Finset.mem_union_left _ h))
        (fun h => (Finset.mem_sdiff.mp hz1R).2 (Finset.mem_union_right _ h))
        (fun h => (Finset.mem_sdiff.mp hz2R).2 (Finset.mem_union_left _ h))
        (fun h => (Finset.mem_sdiff.mp hz2R).2 (Finset.mem_union_right _ h))
        h1A h1B h2A h2B (by omega))
    · have h1A : 2 ≤ (Acl.filter (R.Adj z1)).card :=
        (Finset.mem_filter.mp hz1).2.1.trans (Finset.card_le_card (Finset.filter_subset_filter _ hA0cl))
      have h1B : 2 ≤ (Bcl.filter (R.Adj z1)).card :=
        (Finset.mem_filter.mp hz1).2.2.trans (Finset.card_le_card (Finset.filter_subset_filter _ hB0cl))
      have h2A : 2 ≤ (Acl.filter (R.Adj z2)).card :=
        (Finset.mem_filter.mp hz2).2.1.trans (Finset.card_le_card (Finset.filter_subset_filter _ hA0cl))
      have h2B : 2 ≤ (Bcl.filter (R.Adj z2)).card :=
        (Finset.mem_filter.mp hz2).2.2.trans (Finset.card_le_card (Finset.filter_subset_filter _ hB0cl))
      have hnotA : ∀ z ∈ Rrem, z ∉ Acl := fun z hz h =>
        Finset.disjoint_left.mp hAd (Finset.mem_sdiff.mpr ⟨h, fun h0 => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ h0)⟩) hz
      have hnotB : ∀ z ∈ Rrem, z ∉ Bcl := fun z hz h =>
        Finset.disjoint_left.mp hBd (Finset.mem_sdiff.mpr ⟨h, fun h0 => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ h0)⟩) hz
      exact hnoR (two_clique_join_two_bridges (by omega) hdisj_cl hAcl hBcl hz12
        (hnotA z1 hz1R) (hnotB z1 hz1R) (hnotA z2 hz2R) (hnotB z2 hz2R) h1A h1B h2A h2B (by omega))
  let Good := Rrem \ BadR
  let SA := Good.filter (fun w => ∀ a ∈ A0, R.Adj w a)
  let SB := Good \ SA
  have hSA_prop : ∀ w ∈ SA, (∀ a ∈ A0, R.Adj w a) ∧ (B0.filter (R.Adj w)).card ≤ 1 := by
    intro w hw
    have hwG := (Finset.mem_filter.mp hw).1
    have hwA := (Finset.mem_filter.mp hw).2
    refine ⟨hwA, ?_⟩
    by_contra hgt; push Not at hgt
    have hA_ge2 : 2 ≤ (A0.filter (R.Adj w)).card := by
      have : A0.filter (R.Adj w) = A0 := Finset.filter_true_of_mem hwA
      rw [this]; omega
    exact (Finset.mem_sdiff.mp hwG).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hwG).1, hA_ge2, hgt⟩)
  have hSB_prop : ∀ w ∈ SB, (∀ b ∈ B0, R.Adj w b) ∧ (A0.filter (R.Adj w)).card ≤ 1 := by
    intro w hw
    have hwG := (Finset.mem_sdiff.mp hw).1
    have hwnotSA := (Finset.mem_sdiff.mp hw).2
    have hwR := (Finset.mem_sdiff.mp hwG).1
    have hwS := (Finset.mem_sdiff.mp hwR).1
    have hw_not0 : w ∈ S \ (A0 ∪ B0) := Finset.mem_sdiff.mpr ⟨hwS, fun h =>
      (Finset.mem_sdiff.mp hwR).2 ((Finset.union_subset_union hA0_sub hB0_sub) h)⟩
    have hexBA : ∃ a ∈ A0, B.Adj w a := by
      by_contra hno; push Not at hno
      exact hwnotSA (Finset.mem_filter.mpr ⟨hwG, fun a ha =>
        (hS_cov w hwS a (hA0S ha) (fun h => (Finset.mem_sdiff.mp hw_not0).2 (Finset.mem_union_left _ (h ▸ ha)))).resolve_right (hno a ha)⟩)
    have hallB : ∀ b ∈ B0, R.Adj w b := fun b hb =>
      (hS_cov w hwS b (hB0S hb) (fun h => (Finset.mem_sdiff.mp hw_not0).2 (Finset.mem_union_right _ (h ▸ hb)))).resolve_right
        (fun hB => hno_bothB w hw_not0 ⟨hexBA, ⟨b, hb, hB⟩⟩)
    refine ⟨hallB, ?_⟩
    by_contra hgt; push Not at hgt
    have hB_ge2 : 2 ≤ (B0.filter (R.Adj w)).card := by
      have : B0.filter (R.Adj w) = B0 := Finset.filter_true_of_mem hallB
      rw [this]; omega
    exact (Finset.mem_sdiff.mp hwG).2 (Finset.mem_filter.mpr ⟨hwR, hgt, hB_ge2⟩)
  -- Step 5: `VA := A0 ∪ SA` and `VB := B0 ∪ SB` are BOTH Red cliques!
  let VA := A0 ∪ SA
  let VB := B0 ∪ SB
  have hSA_disj0 : Disjoint SA (A0 ∪ B0) := Finset.disjoint_left.mpr (fun w hw h0 =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1).2
      ((Finset.union_subset_union hA0_sub hB0_sub) h0))
  have hSB_disj0 : Disjoint SB (A0 ∪ B0) := Finset.disjoint_left.mpr (fun w hw h0 =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1).2
      ((Finset.union_subset_union hA0_sub hB0_sub) h0))
  have hdisj_VAVB : Disjoint VA VB := by
    refine Finset.disjoint_left.mpr (fun w h1 h2 => ?_)
    rcases Finset.mem_union.mp h1 with hA0 | hSA <;> rcases Finset.mem_union.mp h2 with hB0 | hSB
    · exact Finset.disjoint_left.mp hdisj0 hA0 hB0
    · exact Finset.disjoint_left.mp hSB_disj0 hSB (Finset.mem_union_left _ hA0)
    · exact Finset.disjoint_left.mp hSA_disj0 hSA (Finset.mem_union_right _ hB0)
    · exact (Finset.mem_sdiff.mp hSB).2 hSA
  have hVAS : VA ⊆ S := Finset.union_subset hA0S (fun w hw =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1).1)
  have hVBS : VB ⊆ S := Finset.union_subset hB0S (fun w hw =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1).1)
  have hVA_red : ∀ u ∈ VA, ∀ v ∈ VA, u ≠ v → R.Adj u v := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxA | hxS <;> rcases Finset.mem_union.mp hy with hyA | hyS
    · exact hA0_red x hxA y hyA hxy
    · exact ((hSA_prop y hyS).1 x hxA).symm
    · exact (hSA_prop x hxS).1 y hyA
    · -- Both `x, y ∈ SA`: each has `<= 1` Red edge to `B0`!
      refine (hS_cov x (hVAS hx) y (hVAS hy) hxy).resolve_right (fun hBxy => hnoB ?_)
      have hxS_mem : x ∈ S := hVAS hx
      have hyS_mem : y ∈ S := hVAS hy
      have hx_not0 : x ∉ A0 ∪ B0 := Finset.disjoint_left.mp hSA_disj0 hxS
      have hy_not0 : y ∉ A0 ∪ B0 := Finset.disjoint_left.mp hSA_disj0 hyS
      have hx_notP : x ∉ P := fun h => Finset.disjoint_left.mp hP_disj h hxS_mem
      have hy_notP : y ∉ P := fun h => Finset.disjoint_left.mp hP_disj h hyS_mem
      -- Pick `bx ∈ N_B(x) ∩ B0`!
      have hBx_pos : 0 < (B0.filter (B.Adj x)).card := by
        have hsub : B0 ⊆ B0.filter (R.Adj x) ∪ B0.filter (B.Adj x) := by
          intro b hb; rcases hS_cov x hxS_mem b (hB0S hb) (fun h => hx_not0 (Finset.mem_union_right _ (h ▸ hb))) with hR | hB
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hR⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hB⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := (hSA_prop x hxS).2
        omega
      obtain ⟨bx, hbx⟩ := Finset.card_pos.mp hBx_pos
      have hbxB0 : bx ∈ B0 := (Finset.mem_filter.mp hbx).1
      have hBxbx : B.Adj x bx := (Finset.mem_filter.mp hbx).2
      -- Build `Q` avoiding `Forb = {bx}` and with `b0 ∉ B0.filter (R.Adj y)` (card <= 1)!
      obtain ⟨Q, QB, hQlen, hQnd, hQch, hQBsub, hQBcard, hQsub, hQne, hQhd, hQhd_notR, hQlast⟩ :=
        build_pad_chain (Forb := {bx}) (Forb0 := B0.filter (R.Adj y)) hdisjPB0 ht1
          (by simp) (hSA_prop y hyS).2 hP_deg hP_comm
      have hBy_hd : B.Adj y (Q.head hQne) :=
        (hS_cov y hyS_mem _ (hB0S (Finset.mem_sdiff.mp (hQBsub hQhd)).1)
          (fun h => hy_not0 (Finset.mem_union_right _ (h ▸ (Finset.mem_sdiff.mp (hQBsub hQhd)).1)))).resolve_left
          (fun hR => hQhd_notR (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hQBsub hQhd)).1, hR⟩))
      -- Pick `af ∈ A0` and `Mlist` of length `2 * (A0.card - 3)` in `B0 \ (QB ∪ {bx})` and `A0.erase af`!
      -- Cycle: `[x, y] ++ Q ++ [af] ++ Mlist ++ [bx]`? Wait: `Q.getLast ∈ QB`, adj to `af`, `af` adj to `Mlist.head ∈ Brem`,
      -- `Mlist.getLast ∈ Arem`, adj to `bx`, `bx` adj to `x`!
      -- Length: `2 + (2t + 1) + 1 + 2*(a - 3) + 1 = 2*(a + t) - 1 = 2k + 1`!
      -- Works for ALL `a >= 3` (if `a = 3`, `Mlist = []`, `[x, y] ++ Q ++ [af, bx]`, `af` adj to `bx`!)!!
      obtain ⟨af, haf⟩ := Finset.card_pos.mp (by omega : 0 < A0.card)
      let Arem := A0.erase af
      let Brem := B0 \ (QB ∪ {bx})
      have hArem_card : Arem.card = A0.card - 1 := Finset.card_erase_of_mem haf
      have hBrem_card : A0.card - 3 ≤ Brem.card := by
        have hsub : QB ∪ {bx} ⊆ B0 := Finset.union_subset (hQBsub.trans Finset.sdiff_subset)
          (Finset.singleton_subset_iff.mpr hbxB0)
        rw [Finset.card_sdiff_of_subset hsub]
        have := Finset.card_union_le QB {bx}
        have hs1 : ({bx} : Finset (Fin N)).card = 1 := Finset.card_singleton bx
        omega
      obtain ⟨Mlist, hMlen, hMnd, hMsub, hMch, hMends⟩ := bip_alt_chain_of_sizes
        (hdisj0.symm.mono Finset.sdiff_subset (Finset.erase_subset _ _))
        (fun b hb a ha => (hAB_blue a (Finset.mem_of_mem_erase ha) b (Finset.mem_sdiff.mp hb).1).symm)
        hBrem_card (by omega : A0.card - 3 ≤ Arem.card)
      let cyc := [x, y] ++ Q ++ [af] ++ Mlist ++ [bx]
      have hdisj_xy_Q : ∀ u ∈ ([x, y] : List (Fin N)), ∀ v ∈ Q, u ≠ v := by
        intro u hu v hv huv; subst huv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hQsub u hv with hP | hQB
        · rcases hu with rfl | rfl; exact hx_notP hP; exact hy_notP hP
        · rcases hu with rfl | rfl
          · exact hx_not0 (Finset.mem_union_right _ (Finset.mem_sdiff.mp (hQBsub hQB)).1)
          · exact hy_not0 (Finset.mem_union_right _ (Finset.mem_sdiff.mp (hQBsub hQB)).1)
      have hdisj_xyQ_af : ∀ u ∈ [x, y] ++ Q, u ≠ af := by
        intro u hu heq; subst heq
        rcases List.mem_append.mp hu with hxy' | hQ
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy'
          rcases hxy' with h | h
          · exact hx_not0 (Finset.mem_union_left _ (h ▸ haf))
          · exact hy_not0 (Finset.mem_union_left _ (h ▸ haf))
        · rcases hQsub u hQ with hP | hQB
          · exact Finset.disjoint_left.mp hdisjPA0 hP haf
          · exact Finset.disjoint_left.mp hdisj0 haf (Finset.mem_sdiff.mp (hQBsub hQB)).1
      have hdisj_pref_M : ∀ u ∈ [x, y] ++ Q ++ [af], ∀ v ∈ Mlist, u ≠ v := by
        intro u hu v hv huv; subst huv
        rcases Finset.mem_union.mp (hMsub u hv) with hB | hA
        · rcases List.mem_append.mp hu with h1 | h2
          · rcases List.mem_append.mp h1 with hxy' | hQ
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy'
              rcases hxy' with rfl | rfl
              · exact hx_not0 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hB).1)
              · exact hy_not0 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hB).1)
            · rcases hQsub u hQ with hP | hQB
              · exact Finset.disjoint_left.mp hdisjPB0 hP (Finset.mem_sdiff.mp hB).1
              · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_union_left _ hQB)
          · rw [List.mem_singleton.mp h2] at hB
            exact Finset.disjoint_left.mp hdisj0 haf (Finset.mem_sdiff.mp hB).1
        · rcases List.mem_append.mp hu with h1 | h2
          · rcases List.mem_append.mp h1 with hxy' | hQ
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy'
              rcases hxy' with rfl | rfl
              · exact hx_not0 (Finset.mem_union_left _ (Finset.mem_of_mem_erase hA))
              · exact hy_not0 (Finset.mem_union_left _ (Finset.mem_of_mem_erase hA))
            · rcases hQsub u hQ with hP | hQB
              · exact Finset.disjoint_left.mp hdisjPA0 hP (Finset.mem_of_mem_erase hA)
              · exact Finset.disjoint_left.mp hdisj0 (Finset.mem_of_mem_erase hA) (Finset.mem_sdiff.mp (hQBsub hQB)).1
          · rw [List.mem_singleton.mp h2] at hA
            exact (Finset.mem_erase.mp hA).1 rfl
      have hdisj_all_bx : ∀ u ∈ [x, y] ++ Q ++ [af] ++ Mlist, u ≠ bx := by
        intro u hu heq; subst heq
        rcases List.mem_append.mp hu with h1 | hM
        · rcases List.mem_append.mp h1 with h2 | h3
          · rcases List.mem_append.mp h2 with hxy' | hQ
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy'
              rcases hxy' with h | h
              · exact hx_not0 (Finset.mem_union_right _ (h ▸ hbxB0))
              · exact hy_not0 (Finset.mem_union_right _ (h ▸ hbxB0))
            · rcases hQsub u hQ with hP | hQB
              · exact Finset.disjoint_left.mp hdisjPB0 hP hbxB0
              · exact (Finset.mem_sdiff.mp (hQBsub hQB)).2 (Finset.mem_singleton_self _)
          · exact Finset.disjoint_left.mp hdisj0 haf ((List.mem_singleton.mp h3) ▸ hbxB0)
        · rcases Finset.mem_union.mp (hMsub u hM) with hB | hA
          · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_union_right _ (Finset.mem_singleton_self _))
          · exact Finset.disjoint_left.mp hdisj0 (Finset.mem_of_mem_erase hA) hbxB0
      have hcyc_nd : cyc.Nodup :=
        List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨
          List.nodup_append.mpr ⟨by simp [hxy], hQnd, hdisj_xy_Q⟩,
          List.nodup_singleton af, fun u hu v hv => (List.mem_singleton.mp hv) ▸ hdisj_xyQ_af u hu⟩,
          hMnd, hdisj_pref_M⟩, List.nodup_singleton bx, fun u hu v hv => (List.mem_singleton.mp hv) ▸ hdisj_all_bx u hu⟩
      have hxyQ_ch : ([x, y] ++ Q).IsChain B.Adj :=
        isChain_append_of_ne_nil (List.cons_ne_nil _ _) hQne
          (List.IsChain.cons_cons hBxy (List.IsChain.singleton y)) hQch (by
            simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hBy_hd)
      have hxyQaf_ch : ([x, y] ++ Q ++ [af]).IsChain B.Adj :=
        isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hQne) (List.cons_ne_nil _ _)
          hxyQ_ch (List.IsChain.singleton af) (by
            rw [List.getLast_append_of_ne_nil _ hQne]
            exact (hAB_blue af haf _ (Finset.mem_sdiff.mp (hQBsub hQlast)).1).symm)
      have hcyc_ch : cyc.IsChain B.Adj := by
        by_cases hM0 : Mlist = []
        · simp only [cyc, hM0, List.append_nil]
          exact isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
            (List.cons_ne_nil _ _) hxyQaf_ch (List.IsChain.singleton bx) (by
              rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
              exact hAB_blue af haf bx hbxB0)
        · have hr1 : 1 ≤ A0.card - 3 := by
            by_contra h0; exact hM0 (List.length_eq_zero_iff.mp (by omega : Mlist.length = 0))
          have hprefM : ([x, y] ++ Q ++ [af] ++ Mlist).IsChain B.Adj :=
            isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hM0
              hxyQaf_ch hMch (by
                rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
                exact hAB_blue af haf _ (Finset.mem_sdiff.mp (hMends hr1 hM0).1).1)
          exact isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hM0) (List.cons_ne_nil _ _)
            hprefM (List.IsChain.singleton bx) (by
              rw [List.getLast_append_of_ne_nil _ hM0]
              exact hAB_blue _ (Finset.mem_of_mem_erase (hMends hr1 hM0).2) bx hbxB0)
      refine cycle_of_list (by omega) cyc (by simp [cyc, hQlen, hMlen]; omega) hcyc_nd hcyc_ch ?_
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) Mlist),
          List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
          List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hQne),
          List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
      exact hBxbx.symm
  have hVB_red : ∀ u ∈ VB, ∀ v ∈ VB, u ≠ v → R.Adj u v := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxB | hxS <;> rcases Finset.mem_union.mp hy with hyB | hyS
    · exact hBfull_is_red x (hB0_sub hxB) y (hB0_sub hyB) hxy
    · exact ((hSB_prop y hyS).1 x hxB).symm
    · exact (hSB_prop x hxS).1 y hyB
    · -- Both `x, y ∈ SB`: each has `<= 1` Red edge to `A0`, so `>= |A0| - 1 >= 2` Blue neighbours in `A0`!
      refine (hS_cov x (hVBS hx) y (hVBS hy) hxy).resolve_right (fun hBxy => hnoB ?_)
      have hxS_mem : x ∈ S := hVBS hx
      have hyS_mem : y ∈ S := hVBS hy
      have hx_not0 : x ∉ A0 ∪ B0 := Finset.disjoint_left.mp hSB_disj0 hxS
      have hy_not0 : y ∉ A0 ∪ B0 := Finset.disjoint_left.mp hSB_disj0 hyS
      have hx_notP : x ∉ P := fun h => Finset.disjoint_left.mp hP_disj h hxS_mem
      have hy_notP : y ∉ P := fun h => Finset.disjoint_left.mp hP_disj h hyS_mem
      have hAx_ge2 : 2 ≤ (A0.filter (B.Adj x)).card := by
        have hsub : A0 ⊆ A0.filter (R.Adj x) ∪ A0.filter (B.Adj x) := by
          intro a ha; rcases hS_cov x hxS_mem a (hA0S ha) (fun h => hx_not0 (Finset.mem_union_left _ (h ▸ ha))) with hR | hB
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hR⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hB⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := (hSB_prop x hxS).2; omega
      have hAy_ge2 : 2 ≤ (A0.filter (B.Adj y)).card := by
        have hsub : A0 ⊆ A0.filter (R.Adj y) ∪ A0.filter (B.Adj y) := by
          intro a ha; rcases hS_cov y hyS_mem a (hA0S ha) (fun h => hy_not0 (Finset.mem_union_left _ (h ▸ ha))) with hR | hB
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hR⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hB⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := (hSB_prop y hyS).2; omega
      obtain ⟨ay, hay⟩ := Finset.card_pos.mp (by omega : 0 < (A0.filter (B.Adj y)).card)
      have hayA0 : ay ∈ A0 := (Finset.mem_filter.mp hay).1
      have hByay : B.Adj y ay := (Finset.mem_filter.mp hay).2
      have hAx_er : 0 < ((A0.filter (B.Adj x)).erase ay).card := by
        have := Finset.pred_card_le_card_erase (a := ay) (s := A0.filter (B.Adj x)); omega
      obtain ⟨ax, hax⟩ := Finset.card_pos.mp hAx_er
      have haxy : ax ≠ ay := (Finset.mem_erase.mp hax).1
      have haxA0 : ax ∈ A0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hax)).1
      have hBxax : B.Adj x ax := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hax)).2
      obtain ⟨Q, QB, hQlen, hQnd, hQch, hQBsub, hQBcard, hQsub, hQne, hQhd, _, hQlast⟩ :=
        build_pad_chain (Forb := ∅) (Forb0 := ∅) hdisjPB0 ht1 (by simp) (by simp) hP_deg hP_comm
      let Arem := (A0.erase ay).erase ax
      let Brem := B0 \ QB
      have hArem_card : Arem.card = A0.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨haxy, haxA0⟩), Finset.card_erase_of_mem hayA0]; omega
      have hBrem_card : A0.card - 3 ≤ Brem.card := by
        have hsub : QB ⊆ B0 := hQBsub.trans Finset.sdiff_subset
        rw [Finset.card_sdiff_of_subset hsub, hQBcard]; omega
      -- `Mlist` of length `2 * (A0.card - 3)` starting in `Arem` and ending in `Brem`!
      -- Cycle: `[x, y, ay] ++ Q ++ Mlist ++ [ax]`!
      -- Length: `3 + (2t + 1) + 2*(a - 3) + 1 = 2*(a + t) - 1 = 2k + 1`!!
      obtain ⟨Mlist, hMlen, hMnd, hMsub, hMch, hMends⟩ := bip_alt_chain_of_sizes
        (hdisj0.mono (Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _)) Finset.sdiff_subset)
        (fun a ha b hb => hAB_blue a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)) b (Finset.mem_sdiff.mp hb).1)
        (by omega : A0.card - 3 ≤ Arem.card) hBrem_card
      let cyc := [x, y, ay] ++ Q ++ Mlist ++ [ax]
      have hdisj_hQ : ∀ u ∈ ([x, y, ay] : List (Fin N)), ∀ v ∈ Q, u ≠ v := by
        intro u hu v hv huv; subst huv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hQsub u hv with hP | hQB
        · rcases hu with rfl | rfl | rfl
          · exact hx_notP hP
          · exact hy_notP hP
          · exact Finset.disjoint_left.mp hdisjPA0 hP hayA0
        · rcases hu with rfl | rfl | rfl
          · exact hx_not0 (Finset.mem_union_right _ (Finset.mem_sdiff.mp (hQBsub hQB)).1)
          · exact hy_not0 (Finset.mem_union_right _ (Finset.mem_sdiff.mp (hQBsub hQB)).1)
          · exact Finset.disjoint_left.mp hdisj0 hayA0 (Finset.mem_sdiff.mp (hQBsub hQB)).1
      have hdisj_hQ_M : ∀ u ∈ [x, y, ay] ++ Q, ∀ v ∈ Mlist, u ≠ v := by
        intro u hu v hv huv; subst huv
        rcases Finset.mem_union.mp (hMsub u hv) with hA | hB
        · rcases List.mem_append.mp hu with hh | hQ
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
            rcases hh with rfl | rfl | rfl
            · exact hx_not0 (Finset.mem_union_left _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA)))
            · exact hy_not0 (Finset.mem_union_left _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA)))
            · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hA)).1 rfl
          · rcases hQsub u hQ with hP | hQB
            · exact Finset.disjoint_left.mp hdisjPA0 hP (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))
            · exact Finset.disjoint_left.mp hdisj0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))
                (Finset.mem_sdiff.mp (hQBsub hQB)).1
        · rcases List.mem_append.mp hu with hh | hQ
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
            rcases hh with rfl | rfl | rfl
            · exact hx_not0 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hB).1)
            · exact hy_not0 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hB).1)
            · exact Finset.disjoint_left.mp hdisj0 hayA0 (Finset.mem_sdiff.mp hB).1
          · rcases hQsub u hQ with hP | hQB
            · exact Finset.disjoint_left.mp hdisjPB0 hP (Finset.mem_sdiff.mp hB).1
            · exact (Finset.mem_sdiff.mp hB).2 hQB
      have hdisj_all_ax : ∀ u ∈ [x, y, ay] ++ Q ++ Mlist, u ≠ ax := by
        intro u hu heq; subst heq
        rcases List.mem_append.mp hu with h1 | hM
        · rcases List.mem_append.mp h1 with hh | hQ
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
            rcases hh with h | h | h
            · exact hx_not0 (Finset.mem_union_left _ (h ▸ haxA0))
            · exact hy_not0 (Finset.mem_union_left _ (h ▸ haxA0))
            · exact haxy h
          · rcases hQsub u hQ with hP | hQB
            · exact Finset.disjoint_left.mp hdisjPA0 hP haxA0
            · exact Finset.disjoint_left.mp hdisj0 haxA0 (Finset.mem_sdiff.mp (hQBsub hQB)).1
        · rcases Finset.mem_union.mp (hMsub u hM) with hA | hB
          · exact (Finset.mem_erase.mp hA).1 rfl
          · exact Finset.disjoint_left.mp hdisj0 haxA0 (Finset.mem_sdiff.mp hB).1
      have hhd3_nd : ([x, y, ay] : List (Fin N)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hxy, fun h => hx_not0 (Finset.mem_union_left _ (h ▸ hayA0))⟩,
          fun h => hy_not0 (Finset.mem_union_left _ (h ▸ hayA0))⟩
      have hcyc_nd : cyc.Nodup :=
        List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hhd3_nd, hQnd, hdisj_hQ⟩,
          hMnd, hdisj_hQ_M⟩, List.nodup_singleton ax, fun u hu v hv => (List.mem_singleton.mp hv) ▸ hdisj_all_ax u hu⟩
      have hhd3_ch : ([x, y, ay] : List (Fin N)).IsChain B.Adj :=
        List.IsChain.cons_cons hBxy (List.IsChain.cons_cons hByay (List.IsChain.singleton ay))
      have hhQ_ch : ([x, y, ay] ++ Q).IsChain B.Adj :=
        isChain_append_of_ne_nil (List.cons_ne_nil _ _) hQne hhd3_ch hQch (by
          simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
          exact hAB_blue ay hayA0 _ (Finset.mem_sdiff.mp (hQBsub hQhd)).1)
      have hcyc_ch : cyc.IsChain B.Adj := by
        by_cases hM0 : Mlist = []
        · simp only [cyc, hM0, List.append_nil]
          exact isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hQne) (List.cons_ne_nil _ _)
            hhQ_ch (List.IsChain.singleton ax) (by
              rw [List.getLast_append_of_ne_nil _ hQne]
              exact (hAB_blue ax haxA0 _ (Finset.mem_sdiff.mp (hQBsub hQlast)).1).symm)
        · have hr1 : 1 ≤ A0.card - 3 := by
            by_contra h0; exact hM0 (List.length_eq_zero_iff.mp (by omega : Mlist.length = 0))
          have hhQM_ch : ([x, y, ay] ++ Q ++ Mlist).IsChain B.Adj :=
            isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hQne) hM0 hhQ_ch hMch (by
              rw [List.getLast_append_of_ne_nil _ hQne]
              exact (hAB_blue _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hMends hr1 hM0).1))
                _ (Finset.mem_sdiff.mp (hQBsub hQlast)).1).symm)
          exact isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hM0) (List.cons_ne_nil _ _)
            hhQM_ch (List.IsChain.singleton ax) (by
              rw [List.getLast_append_of_ne_nil _ hM0]
              exact (hAB_blue ax haxA0 _ (Finset.mem_sdiff.mp (hMends hr1 hM0).2).1).symm)
      refine cycle_of_list (by omega) cyc (by simp [cyc, hQlen, hMlen]; omega) hcyc_nd hcyc_ch ?_
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ hQne) Mlist),
          List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hQne),
          List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
      exact hBxax.symm
  -- Step 6: Finish using `BadR`!
  -- Notice `S \ (VA ∪ VB) = (Afull \ A0) ∪ (Bfull \ B0) ∪ BadR`!
  have hS_cov_VA : S ⊆ (VA ∪ VB) ∪ ((Afull \ A0) ∪ (Bfull \ B0) ∪ BadR) := by
    intro w hw
    by_cases hA : w ∈ Afull
    · by_cases hA0 : w ∈ A0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hA0))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hA, hA0⟩)))
    · by_cases hB : w ∈ Bfull
      · by_cases hB0 : w ∈ B0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hB0))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hB, hB0⟩)))
      · have hwR : w ∈ Rrem := Finset.mem_sdiff.mpr ⟨hw, fun h => (Finset.mem_union.mp h).elim hA hB⟩
        by_cases hBad : w ∈ BadR
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hBad)
        · have hwG : w ∈ Good := Finset.mem_sdiff.mpr ⟨hwR, hBad⟩
          by_cases hSA : w ∈ SA
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hSA))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwG, hSA⟩)))
  have hVAVB_ge : S.card ≤ VA.card + VB.card + ((Afull \ A0).card + (Bfull \ B0).card + BadR.card) := by
    have h1 := (Finset.card_le_card hS_cov_VA).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le VA VB
    have h3 := Finset.card_union_le ((Afull \ A0) ∪ (Bfull \ B0)) BadR
    have h4 := Finset.card_union_le (Afull \ A0) (Bfull \ B0)
    omega
  by_cases hBad_ne : BadR.Nonempty
  · -- `BadR = {w0}`: `w0` forbids EVERY Red edge between `VA` and `VB` by `two_clique_join_bridge_edge`!
    obtain ⟨w0, hw0⟩ := hBad_ne
    have hw0R := (Finset.mem_filter.mp hw0).1
    have hw0_notVA : w0 ∉ VA := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (Finset.mem_sdiff.mp hw0R).2 (Finset.mem_union_left _ (hA0_sub h1))
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 hw0
    have hw0_notVB : w0 ∉ VB := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (Finset.mem_sdiff.mp hw0R).2 (Finset.mem_union_right _ (hB0_sub h1))
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 hw0
    have hw0_dA : 2 ≤ (VA.filter (R.Adj w0)).card :=
      (Finset.mem_filter.mp hw0).2.1.trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
    have hw0_dB : 2 ≤ (VB.filter (R.Adj w0)).card :=
      (Finset.mem_filter.mp hw0).2.2.trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
    refine ⟨VA, VB, hVAS, hVBS, hdisj_VAVB, by omega,
      clique_card_le (by omega) hnoR hVA_red, clique_card_le (by omega) hnoR hVB_red,
      hVA_red, hVB_red, fun u hu v hv => ?_⟩
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj_VAVB hu (h ▸ hv)
    exact (hS_cov u (hVAS hu) v (hVBS hv) huv).resolve_left (fun hRuv =>
      hnoR (two_clique_join_bridge_edge (by omega) hdisj_VAVB hVA_red hVB_red
        hw0_notVA hw0_notVB hu hv hRuv hw0_dA hw0_dB (by omega)))
  · -- `BadR = ∅`: apply `lemma_2_1` on `VA ∪ VB` (deletes at most 1 star center)!
    have hBad0 : BadR.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hBad_ne)
    obtain ⟨v0, hv0, V1, V2, _, _, hd12, hun12, hV1k, hV2k, hV1R, hV2R, h12B⟩ :=
      lemma_2_1 (R := B) (B := R) (by omega) hdisj_VAVB rfl
        (fun u hu v hv hne => (hS_cov u ((Finset.union_subset hVAS hVBS) hu) v ((Finset.union_subset hVAS hVBS) hv) hne).symm)
        (fun u _ v _ ⟨h1, h2⟩ => hdisj_RB u v ⟨h2, h1⟩) hnoB hnoR
        (fun u hu v hv hB => hdisj_RB u v ⟨hVA_red u hu v hv (B.ne_of_adj hB), hB⟩)
        (fun u hu v hv hB => hdisj_RB u v ⟨hVB_red u hu v hv (B.ne_of_adj hB), hB⟩)
        (by rw [Finset.card_union_of_disjoint hdisj_VAVB]; omega)
    have hV1S : V1 ⊆ S := fun x hx => (Finset.union_subset hVAS hVBS) (Finset.mem_of_mem_erase (hun12 ▸ Finset.mem_union_left _ hx))
    have hV2S : V2 ⊆ S := fun x hx => (Finset.union_subset hVAS hVBS) (Finset.mem_of_mem_erase (hun12 ▸ Finset.mem_union_right _ hx))
    have hsum12 : VA.card + VB.card = V1.card + V2.card + 1 := by
      have h1 := Finset.card_union_of_disjoint hd12
      rw [hun12, Finset.card_erase_of_mem hv0, Finset.card_union_of_disjoint hdisj_VAVB] at h1
      have : 1 ≤ VA.card + VB.card := by omega
      omega
    exact ⟨V1, V2, hV1S, hV2S, hd12, by omega, hV1k, hV2k, hV1R, hV2R, h12B⟩


end Thm2Thm41A

/- === Bundled from Thm2_2a_CoreLite.lean === -/

namespace Thm22aCore

open SimpleGraph Finset Thm2Common HopSpanning Thm2Thm41A
open scoped Classical

private lemma walk_support_getElem {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {i : ℕ} (hi : i < p.support.length) : p.support[i] = p.getVert i := by
  induction p generalizing i with
  | nil => cases i with | zero => rfl | succ j => simp at hi
  | cons _ q ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (by simpa using hi)

private lemma walk_of_isChain {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (hne : L ≠ []) (u v : V), L.IsChain G.Adj → L.head hne = u → L.getLast hne = v →
      ∃ q : G.Walk u v, q.support = L
  | [], hne, _, _, _, _, _ => absurd rfl hne
  | [a], _, u, v, _, hhd, hlast => by
    have hau : a = u := hhd
    have hav : a = v := hlast
    subst hau; subst hav
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | a :: b :: t, _, u, v, hch, hhd, hlast => by
    have hau : a = u := hhd
    subst hau
    obtain ⟨qt, hqt⟩ := walk_of_isChain (b :: t) (List.cons_ne_nil _ _) b v
      (List.isChain_cons_cons.mp hch).2 rfl hlast
    exact ⟨SimpleGraph.Walk.cons (List.isChain_cons_cons.mp hch).1 qt, congrArg (List.cons a) hqt⟩

private lemma walk_getVert_reverse {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (j : ℕ) (hj : j ≤ p.length) : p.reverse.getVert j = p.getVert (p.length - j) := by
  have h1 : p.reverse.support.length = p.length + 1 := by rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]
  have h2 : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  rw [← walk_support_getElem p.reverse (by omega), ← walk_support_getElem p (by omega)]
  have hrev : p.reverse.support = p.support.reverse := SimpleGraph.Walk.support_reverse p
  have hget : p.reverse.support[j]'(by omega) = p.support.reverse[j]'(by rw [List.length_reverse]; omega) := by
    simp only [hrev]
  rw [hget, List.getElem_reverse]
  congr 1; omega

/- ### 1. Shared Definitions & Basic Hopping Helpers -/

def hopBool (r w d : ℕ) : Bool :=
  if r ≤ 1 then true
  else if r = 2 then decide (w + 1 ≤ 2 * d)
  else decide (w + 2 ≤ 2 * d ∧ w + 2 + (r - 1) * r < (r - 1) * (d + 2) + r)

lemma hopBool_sound {r w d : ℕ} (hr2 : 2 ≤ r) (hok : hopBool r w d = true) :
    (r = 2 ∧ w + 1 ≤ 2 * d) ∨
    (3 ≤ r ∧ w + 2 ≤ 2 * d ∧ w + 2 + (r - 1) * r < (r - 1) * (d + 2) + r) := by
  unfold hopBool at hok
  rw [if_neg (by omega : ¬ r ≤ 1)] at hok
  by_cases h2 : r = 2
  · rw [if_pos h2] at hok; exact Or.inl ⟨h2, of_decide_eq_true hok⟩
  · rw [if_neg h2] at hok; obtain ⟨h1, h3⟩ := of_decide_eq_true hok; exact Or.inr ⟨by omega, h1, h3⟩

lemma hopBool_of_large {r w d : ℕ} (h1 : w + 2 ≤ 2 * d)
    (h2 : 3 ≤ r → w + 2 + (r - 1) * r < (r - 1) * (d + 2) + r) : hopBool r w d = true := by
  unfold hopBool
  split_ifs with hr1 hr2
  · rfl
  · exact decide_eq_true (by omega)
  · exact decide_eq_true ⟨h1, h2 (by omega)⟩

abbrev CleanBip2 {N : ℕ} (k : ℕ) (R B : SimpleGraph (Fin N)) (S : Finset (Fin N)) : Prop :=
  ∃ V1 V2 : Finset (Fin N), V1 ⊆ S ∧ V2 ⊆ S ∧ Disjoint V1 V2 ∧ S.card ≤ V1.card + V2.card + 2 ∧
    V1.card ≤ 2 * k ∧ V2.card ≤ 2 * k ∧
    (((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v) ∧ (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v) ∧ (∀ u ∈ V1, ∀ v ∈ V2, R.Adj u v)) ∨
     ((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → R.Adj u v) ∧ (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → R.Adj u v) ∧ (∀ u ∈ V1, ∀ v ∈ V2, B.Adj u v)))

/-- Double-counting lower bound on `W* = {w ∈ W : 2 <= d_C(w, X)}` when `u0 ∈ X` has `<= h0` non-`C`
edges in `W` and every `x ∈ X` has `<= lW` non-`C` edges in `W`. -/
lemma double_count_star {N : ℕ} {C : SimpleGraph (Fin N)} {X W : Finset (Fin N)}
    {u0 : Fin N} (hu0 : u0 ∈ X) (hX2 : 2 ≤ X.card)
    {h0 lW : ℕ}
    (hu0_miss : W.card - h0 ≤ (W.filter (C.Adj u0)).card)
    (hx_miss : ∀ x ∈ X, W.card - lW ≤ (W.filter (C.Adj x)).card) :
    let Wstar := W.filter (fun w => 2 ≤ (X.filter (C.Adj w)).card)
    (X.card - 1) * (W.card - Wstar.card) ≤ (X.card - 1) * lW + h0 ∧
    ∑ x ∈ X, (Wstar.filter (fun w => ¬ C.Adj x w)).card + (X.card - 1) * (W.card - Wstar.card) ≤
      (X.card - 1) * lW + h0 := by
  intro Wstar
  have hWstar_sub : Wstar ⊆ W := Finset.filter_subset _ W
  have hsum_eq : ∑ x ∈ X, (W.filter (fun w => ¬ C.Adj x w)).card =
      ∑ w ∈ W, (X.filter (fun x => ¬ C.Adj x w)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_ub : ∑ x ∈ X, (W.filter (fun w => ¬ C.Adj x w)).card ≤ (X.card - 1) * lW + h0 := by
    have hsplit : ∑ x ∈ X, (W.filter (fun w => ¬ C.Adj x w)).card =
        (W.filter (fun w => ¬ C.Adj u0 w)).card + ∑ x ∈ X.erase u0, (W.filter (fun w => ¬ C.Adj x w)).card := by
      rw [← Finset.add_sum_erase _ _ hu0]
    rw [hsplit]
    have hcard_not : ∀ (s : Finset (Fin N)) (p : Fin N → Prop),
        (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := fun s p => by
      have hd : Disjoint (s.filter p) (s.filter (fun a => ¬ p a)) :=
        Finset.disjoint_left.mpr (fun a h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact ha,
             fun ha => by by_cases hp : p a; exact Or.inl ⟨ha, hp⟩; exact Or.inr ⟨ha, hp⟩⟩
    have h0_le : (W.filter (fun w => ¬ C.Adj u0 w)).card ≤ h0 := by
      have := hcard_not W (C.Adj u0); omega
    have hrest : ∑ x ∈ X.erase u0, (W.filter (fun w => ¬ C.Adj x w)).card ≤ (X.erase u0).card * lW := by
      calc ∑ x ∈ X.erase u0, (W.filter (fun w => ¬ C.Adj x w)).card
          ≤ ∑ _x ∈ X.erase u0, lW := Finset.sum_le_sum (fun x hx => by
            have := hcard_not W (C.Adj x)
            have := hx_miss x (Finset.mem_of_mem_erase hx); omega)
        _ = (X.erase u0).card * lW := by rw [Finset.sum_const, smul_eq_mul]
    rw [Finset.card_erase_of_mem hu0] at hrest
    omega
  have hsplit_W : ∑ w ∈ W, (X.filter (fun x => ¬ C.Adj x w)).card =
      ∑ w ∈ Wstar, (X.filter (fun x => ¬ C.Adj x w)).card +
      ∑ w ∈ W \ Wstar, (X.filter (fun x => ¬ C.Adj x w)).card := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hWstar_sub]
  have hbad_lb : (X.card - 1) * (W.card - Wstar.card) ≤ ∑ w ∈ W \ Wstar, (X.filter (fun x => ¬ C.Adj x w)).card := by
    calc (X.card - 1) * (W.card - Wstar.card)
        = (W \ Wstar).card * (X.card - 1) := by rw [Finset.card_sdiff_of_subset hWstar_sub, mul_comm]
      _ = ∑ _w ∈ W \ Wstar, (X.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ W \ Wstar, (X.filter (fun x => ¬ C.Adj x w)).card := Finset.sum_le_sum (fun w hw => by
          have hwW := (Finset.mem_sdiff.mp hw).1
          have hnot : ¬ 2 ≤ (X.filter (C.Adj w)).card := fun h2 =>
            (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨hwW, h2⟩)
          have hpart : (X.filter (fun x => C.Adj x w)).card + (X.filter (fun x => ¬ C.Adj x w)).card = X.card := by
            have hd : Disjoint (X.filter (fun x => C.Adj x w)) (X.filter (fun x => ¬ C.Adj x w)) :=
              Finset.disjoint_left.mpr (fun a h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
            rw [← Finset.card_union_of_disjoint hd]
            congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => by rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact ha,
                   fun ha => by by_cases hp : C.Adj a w; exact Or.inl ⟨ha, hp⟩; exact Or.inr ⟨ha, hp⟩⟩
          have heq : X.filter (C.Adj w) = X.filter (fun x => C.Adj x w) := by
            ext x; simp only [Finset.mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨a, b.symm⟩, fun ⟨a, b⟩ => ⟨a, b.symm⟩⟩
          rw [heq] at hnot; omega)
  have hstar_comm : ∑ x ∈ X, (Wstar.filter (fun w => ¬ C.Adj x w)).card =
      ∑ w ∈ Wstar, (X.filter (fun x => ¬ C.Adj x w)).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  rw [hsum_eq, hsplit_W, ← hstar_comm] at hsum_ub
  exact ⟨by omega, by omega⟩

/-- If `hopBool k (W.card - 2) d = true`, then `W* = {w ∈ W : 2 <= d_C1(w, X)}` is a `C2`-clique! -/
lemma clique_of_hop_k {N k d : ℕ} (hk4 : 4 ≤ k)
    {C1 C2 : SimpleGraph (Fin N)} (hnoC1 : ¬ (cycleGraph (2 * k + 1) ⊑ C1))
    {S W X : Finset (Fin N)}
    (hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C1.Adj u v ∨ C2.Adj u v)
    (hWS : W ⊆ S) (hdisj : Disjoint X W) (hXcard : X.card = k)
    (hdeg : ∀ x ∈ X, d + 2 ≤ (W.filter (C1.Adj x)).card)
    (hhop : hopBool k (W.card - 2) d = true) :
    let Wstar := W.filter (fun w => 2 ≤ (X.filter (C1.Adj w)).card)
    ∀ u ∈ Wstar, ∀ v ∈ Wstar, u ≠ v → C2.Adj u v := by
  intro Wstar u hu v hv huv
  have huW := (Finset.mem_filter.mp hu).1
  have hvW := (Finset.mem_filter.mp hv).1
  refine (hS_cov u (hWS huW) v (hWS hvW) huv).resolve_left (fun hC1uv => hnoC1 ?_)
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hu).2; omega : 0 < (X.filter (C1.Adj u)).card)
  obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by
    have := (Finset.mem_filter.mp hv).2
    have := Finset.pred_card_le_card_erase (a := x1) (s := X.filter (C1.Adj v))
    omega : 0 < ((X.filter (C1.Adj v)).erase x1).card)
  have hx1X := (Finset.mem_filter.mp hx1).1
  have hux1 := (Finset.mem_filter.mp hx1).2
  have hx21 := (Finset.mem_erase.mp hx2).1
  have hx2X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx2)).1
  have hvx2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx2)).2
  let W' := (W.erase u).erase v
  have hW'_card : W'.card = W.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvW⟩), Finset.card_erase_of_mem huW]; omega
  have hdeg' : ∀ x ∈ X, d ≤ (W'.filter (C1.Adj x)).card := fun x hx => by
    have hsub : W.filter (C1.Adj x) ⊆ W'.filter (C1.Adj x) ∪ ({u, v} : Finset (Fin N)) := fun w hw => by
      by_cases h1 : w = u
      · exact Finset.mem_union_right _ (h1 ▸ Finset.mem_insert_self _ _)
      · by_cases h2 : w = v
        · exact Finset.mem_union_right _ (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, (Finset.mem_filter.mp hw).1⟩⟩, (Finset.mem_filter.mp hw).2⟩)
    have h1 := hdeg x hx
    have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 : ({u, v} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨l, hl_len, hl_nd, hl_sub, hl_ch, hl_ne, hl_hd, hl_last⟩ :=
    hop_path_list (hdisj.mono_right ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))) hdeg'
      (by rw [hXcard, hW'_card]; exact hopBool_sound (by omega) hhop) hx1X hx2X hx21.symm
  have hu_notl : u ∉ l := fun h => by
    rcases Finset.mem_union.mp (hl_sub u h) with hX | hW'
    · exact Finset.disjoint_left.mp hdisj hX huW
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hW')).1 rfl
  have hv_notl : v ∉ l := fun h => by
    rcases Finset.mem_union.mp (hl_sub v h) with hX | hW'
    · exact Finset.disjoint_left.mp hdisj hX hvW
    · exact (Finset.mem_erase.mp hW').1 rfl
  let cyc := [u] ++ l ++ [v]
  have hnd1 : ([u] ++ l).Nodup := List.nodup_append.mpr ⟨List.nodup_singleton u, hl_nd, fun a ha b hb h =>
    hu_notl ((List.mem_singleton.mp ha) ▸ h ▸ hb)⟩
  have hcyc_nd : cyc.Nodup := List.nodup_append.mpr ⟨hnd1, List.nodup_singleton v, fun a ha b hb h => by
    subst h; have hbv := List.mem_singleton.mp hb; subst hbv
    rcases List.mem_append.mp ha with hau | hal
    · exact huv (List.mem_singleton.mp hau).symm
    · exact hv_notl hal⟩
  have hch1 : ([u] ++ l).IsChain C1.Adj :=
    isChain_append_of_ne_nil (List.cons_ne_nil _ _) hl_ne (List.IsChain.singleton u) hl_ch (by rw [List.getLast_singleton, hl_hd]; exact hux1)
  have hcyc_ch : cyc.IsChain C1.Adj :=
    isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hl_ne) (List.cons_ne_nil _ _) hch1 (List.IsChain.singleton v)
      (by rw [List.getLast_append_of_ne_nil _ hl_ne, hl_last]; exact hvx2.symm)
  have hlen : cyc.length = 2 * k + 1 := by simp [cyc, hl_len, hXcard]; omega
  refine cycle_of_list (by omega) cyc hlen hcyc_nd hcyc_ch ?_
  rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
      List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hl_ne),
      List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
  exact hC1uv.symm

/-- Unified No-2-Matching Lemma: if `Bstar` is a `C1`-clique of size `>= 2*(k - r)` (`2 <= r < k`),
`hopBool r (A.card - 2) dA = true`, and every `a ∈ Astar` has `>= 2` `C1`-neighbours in `X` (`|X| = k`),
then `E_{C1}(Astar, Bstar)` has NO 2-matching! Covers BOTH Standard (`r = k - 1`) and Fallback (`r = k - 3`)! -/
lemma no_matching2_to_clique {N k r dA : ℕ} (hk4 : 4 ≤ k) (hr2 : 2 ≤ r) (hrk : r < k)
    {C1 : SimpleGraph (Fin N)} (hnoC1 : ¬ (cycleGraph (2 * k + 1) ⊑ C1))
    {A Bstar X : Finset (Fin N)}
    (hdisjAB : Disjoint A Bstar) (hdisjXA : Disjoint X A) (hdisjXB : Disjoint X Bstar)
    (hXcard : X.card = k) (hBcard : 2 * (k - r) ≤ Bstar.card)
    (hB_cl : ∀ u ∈ Bstar, ∀ v ∈ Bstar, u ≠ v → C1.Adj u v)
    (hdegA : ∀ x ∈ X, dA + 2 ≤ (A.filter (C1.Adj x)).card)
    (hhopA : hopBool r (A.card - 2) dA = true) :
    let Astar := A.filter (fun a => 2 ≤ (X.filter (C1.Adj a)).card)
    ∀ a1 ∈ Astar, ∀ a2 ∈ Astar, ∀ b1 ∈ Bstar, ∀ b2 ∈ Bstar,
      a1 ≠ a2 → b1 ≠ b2 → C1.Adj a1 b1 → C1.Adj a2 b2 → False := by
  intro Astar a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha12 hb12 h1 h2
  have ha1A := (Finset.mem_filter.mp ha1).1
  have ha2A := (Finset.mem_filter.mp ha2).1
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp ha1).2; omega : 0 < (X.filter (C1.Adj a1)).card)
  obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by
    have := (Finset.mem_filter.mp ha2).2
    have := Finset.pred_card_le_card_erase (a := x1) (s := X.filter (C1.Adj a2))
    omega : 0 < ((X.filter (C1.Adj a2)).erase x1).card)
  have hx1X := (Finset.mem_filter.mp hx1).1
  have ha1x1 := (Finset.mem_filter.mp hx1).2
  have hx21 := (Finset.mem_erase.mp hx2).1
  have hx2X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx2)).1
  have ha2x2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx2)).2
  obtain ⟨X0, hX0sub, hX0card⟩ := Finset.exists_subset_card_eq (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx21, hx2X⟩), Finset.card_erase_of_mem hx1X, hXcard]
    omega : r - 2 ≤ ((X.erase x1).erase x2).card)
  let X' := insert x1 (insert x2 X0)
  have hx2_not0 : x2 ∉ X0 := fun h => (Finset.mem_erase.mp (hX0sub h)).1 rfl
  have hx1_not0 : x1 ∉ insert x2 X0 := fun h => by
    rcases Finset.mem_insert.mp h with h' | h'
    · exact hx21 h'.symm
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hX0sub h'))).1 rfl
  have hX'sub : X' ⊆ X := Finset.insert_subset_iff.mpr ⟨hx1X, Finset.insert_subset_iff.mpr ⟨hx2X,
    hX0sub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩⟩
  have hX'card : X'.card = r := by rw [Finset.card_insert_of_notMem hx1_not0, Finset.card_insert_of_notMem hx2_not0, hX0card]; omega
  let A' := (A.erase a1).erase a2
  have hA'_card : A'.card = A.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha12.symm, ha2A⟩), Finset.card_erase_of_mem ha1A]; omega
  have hdegA' : ∀ x ∈ X', dA ≤ (A'.filter (C1.Adj x)).card := fun x hx => by
    have hsub : A.filter (C1.Adj x) ⊆ A'.filter (C1.Adj x) ∪ ({a1, a2} : Finset (Fin N)) := fun w hw => by
      by_cases c1 : w = a1
      · exact Finset.mem_union_right _ (c1 ▸ Finset.mem_insert_self _ _)
      · by_cases c2 : w = a2
        · exact Finset.mem_union_right _ (c2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨c2, Finset.mem_erase.mpr ⟨c1, (Finset.mem_filter.mp hw).1⟩⟩, (Finset.mem_filter.mp hw).2⟩)
    have hd := hdegA x (hX'sub hx)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2' : ({a1, a2} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨lA, hlA_len, hlA_nd, hlA_sub, hlA_ch, hlA_ne, hlA_hd, hlA_last⟩ :=
    hop_path_list (hdisjXA.mono hX'sub ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))) hdegA'
      (by rw [hX'card, hA'_card]; exact hopBool_sound hr2 hhopA)
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hx21.symm
  obtain ⟨lB, hlB_len, hlB_nd, hlB_sub, hlB_ch, hlB_ne, hlB_hd, hlB_last⟩ :=
    clique_path_list hB_cl hb2 hb1 hb12.symm (by omega : 2 ≤ 2 * (k - r)) hBcard
  have hdisj_a_lA : ∀ z ∈ lA, z ≠ a1 ∧ z ≠ a2 := fun z hz => by
    rcases Finset.mem_union.mp (hlA_sub z hz) with hX | hA'
    · exact ⟨fun h => Finset.disjoint_left.mp hdisjXA (hX'sub hX) (h ▸ ha1A),
             fun h => Finset.disjoint_left.mp hdisjXA (hX'sub hX) (h ▸ ha2A)⟩
    · exact ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hA')).1, (Finset.mem_erase.mp hA').1⟩
  let p1 := [a1] ++ lA ++ [a2]
  have hp1_nd : p1.Nodup := by
    have hnd1 : ([a1] ++ lA).Nodup := List.nodup_append.mpr ⟨List.nodup_singleton a1, hlA_nd, fun u hu v hv heq =>
      (hdisj_a_lA v hv).1 ((List.mem_singleton.mp hu) ▸ heq.symm)⟩
    exact List.nodup_append.mpr ⟨hnd1, List.nodup_singleton a2, fun u hu v hv heq => by
      subst heq; have hvv := List.mem_singleton.mp hv; subst hvv
      rcases List.mem_append.mp hu with hu1 | hul
      · exact ha12 (List.mem_singleton.mp hu1).symm
      · exact (hdisj_a_lA _ hul).2 rfl⟩
  have hp1_sub : ∀ z ∈ p1, z ∈ X ∪ A := fun z hz => by
    rcases List.mem_append.mp hz with h' | ha2'
    · rcases List.mem_append.mp h' with ha1' | hl
      · exact Finset.mem_union_right _ (List.mem_singleton.mp ha1' ▸ ha1A)
      · rcases Finset.mem_union.mp (hlA_sub z hl) with hx | ha
        · exact Finset.mem_union_left _ (hX'sub hx)
        · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha))
    · exact Finset.mem_union_right _ (List.mem_singleton.mp ha2' ▸ ha2A)
  let cyc := p1 ++ lB
  have hcyc_nd : cyc.Nodup := List.nodup_append.mpr ⟨hp1_nd, hlB_nd, fun u hu v hv heq => by
    subst heq; have hvB := hlB_sub u hv
    rcases Finset.mem_union.mp (hp1_sub u hu) with hX | hA
    · exact Finset.disjoint_left.mp hdisjXB hX hvB
    · exact Finset.disjoint_left.mp hdisjAB hA hvB⟩
  have hp1_ch : p1.IsChain C1.Adj := by
    have hch1 : ([a1] ++ lA).IsChain C1.Adj :=
      isChain_append_of_ne_nil (List.cons_ne_nil _ _) hlA_ne (List.IsChain.singleton a1) hlA_ch
        (by rw [List.getLast_singleton, hlA_hd]; exact ha1x1)
    exact isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hlA_ne) (List.cons_ne_nil _ _) hch1
      (List.IsChain.singleton a2) (by rw [List.getLast_append_of_ne_nil _ hlA_ne, hlA_last]; exact ha2x2.symm)
  have hp1_ne : p1 ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hcyc_ch : cyc.IsChain C1.Adj :=
    isChain_append_of_ne_nil hp1_ne hlB_ne hp1_ch hlB_ch (by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton, hlB_hd]; exact h2)
  have hlen : cyc.length = 2 * k + 1 := by
    dsimp only [cyc, p1]
    rw [List.length_append, List.length_append, List.length_append, List.length_singleton, List.length_singleton,
        hlA_len, hlB_len, hX'card]
    clear * - hk4 hr2 hrk; omega
  exact hnoC1 (cycle_of_list (by omega) cyc hlen hcyc_nd hcyc_ch (by
    dsimp only [cyc, p1]
    rw [List.getLast_append_of_ne_nil _ hlB_ne, hlB_last,
        List.head_append_of_ne_nil hp1_ne,
        List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hlA_ne),
        List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
    exact h1.symm))

/- ### 2. Hamilton Path in `K_{k, k}` Minus `<= 1` Edge -/

/-- If `|X| = |B| = k >= 5` and at most `1` pair `(x, b) ∈ X × B` is non-adjacent in `C`, then for
ANY `x0 ∈ X` and `b0 ∈ B`, there is a `C`-Hamilton path in `X ∪ B` from `x0` to `b0` (`2k` vertices)! -/
lemma clique_minus1_ham_path {N k : ℕ} (hk5 : 5 ≤ k)
    {C : SimpleGraph (Fin N)} {X B : Finset (Fin N)}
    (hdisj : Disjoint X B) (hXc : X.card = k) (hBc : B.card = k)
    (hmiss1 : ∑ x ∈ X, (B.filter (fun b => ¬ C.Adj x b)).card ≤ 1)
    {x0 b0 : Fin N} (hx0 : x0 ∈ X) (hb0 : b0 ∈ B) :
    ∃ l : List (Fin N), l.length = 2 * k ∧ l.Nodup ∧ (∀ z ∈ l, z ∈ X ∪ B) ∧
      l.IsChain C.Adj ∧ ∃ hne : l ≠ [], l.head hne = x0 ∧ l.getLast hne = b0 := by
  -- Extract the unique (if any) missing edge `(xm, bm)`.
  have hex_miss : ∃ xm ∈ X, ∃ bm ∈ B, ∀ x ∈ X, ∀ b ∈ B, (x ≠ xm ∨ b ≠ bm) → C.Adj x b := by
    by_cases hall : ∀ x ∈ X, ∀ b ∈ B, C.Adj x b
    · exact ⟨x0, hx0, b0, hb0, fun x hx b hb _ => hall x hx b hb⟩
    · push Not at hall
      obtain ⟨xm, hxm, bm, hbm, hnot⟩ := hall
      refine ⟨xm, hxm, bm, hbm, fun x hx b hb hne => ?_⟩
      by_contra hnot2
      have h1 : 1 ≤ (B.filter (fun b => ¬ C.Adj xm b)).card := Finset.card_pos.mpr ⟨bm, Finset.mem_filter.mpr ⟨hbm, hnot⟩⟩
      by_cases hxx : x = xm
      · subst hxx
        have hbb : b ≠ bm := hne.resolve_left (fun h => h rfl)
        have h2 : 2 ≤ (B.filter (fun b => ¬ C.Adj x b)).card := by
          have hsub : ({b, bm} : Finset (Fin N)) ⊆ B.filter (fun w => ¬ C.Adj x w) :=
            Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨hb, hnot2⟩,
              Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hbm, hnot⟩)⟩
          calc 2 = ({b, bm} : Finset (Fin N)).card := (Finset.card_pair hbb).symm
            _ ≤ (B.filter (fun w => ¬ C.Adj x w)).card := Finset.card_le_card hsub
        have hle := Finset.single_le_sum (f := fun x => (B.filter (fun b => ¬ C.Adj x b)).card) (fun _ _ => Nat.zero_le _) hxm
        omega
      · have h2 : 1 ≤ (B.filter (fun b => ¬ C.Adj x b)).card := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hnot2⟩⟩
        have hsum2 : (B.filter (fun b => ¬ C.Adj xm b)).card + (B.filter (fun b => ¬ C.Adj x b)).card ≤
            ∑ y ∈ X, (B.filter (fun b => ¬ C.Adj y b)).card := by
          have hsub : ({xm, x} : Finset (Fin N)) ⊆ X :=
            Finset.insert_subset_iff.mpr ⟨hxm, Finset.singleton_subset_iff.mpr hx⟩
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y => (B.filter (fun b => ¬ C.Adj y b)).card) hsub (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_pair (Ne.symm hxx)] at hle; exact hle
        omega
  obtain ⟨xm, hxm, bm, hbm, hadj_ex⟩ := hex_miss
  -- Place `x0` at index 0 of `lX`, `xm` at index 0 or 1; `b0` at index `k-1` of `lB`, `bm` at index `k-1` or `k-2`!
  -- Since `k >= 5`, `pos(xm) <= 1 < 3 <= k - 2 <= pos(bm)`, so `xm` is NEVER adjacent in `interleaveList lX lB` to `bm`!
  have hex_lX : ∃ lX : List (Fin N), lX.length = k ∧ lX.Nodup ∧ (∀ x ∈ lX, x ∈ X) ∧
      (∀ (i : ℕ) (hi : i < lX.length), i = 0 → lX[i] = x0) ∧
      (∀ (i : ℕ) (hi : i < lX.length), lX[i] = xm → i ≤ 1) := by
    by_cases h0m : xm = x0
    · obtain ⟨t, ht_len, ht_nd, ht_sub⟩ := finset_choose_list (X.erase x0) (by rw [Finset.card_erase_of_mem hx0, hXc] : k - 1 ≤ (X.erase x0).card)
      refine ⟨x0 :: t, by simp [ht_len]; omega, List.nodup_cons.mpr ⟨fun h => (Finset.mem_erase.mp (ht_sub _ h)).1 rfl, ht_nd⟩,
        fun z hz => by rcases List.mem_cons.mp hz with rfl | h'; exact hx0; exact Finset.mem_of_mem_erase (ht_sub _ h'),
        fun i hi h0 => by subst h0; rfl,
        fun i hi hval => by
          by_cases h0 : i = 0; · omega
          · exfalso; have hmem : (x0 :: t)[i] ∈ t := by
              cases i with | zero => omega | succ j => exact List.getElem_mem (by simp at hi; omega)
            rw [hval, h0m] at hmem; exact (Finset.mem_erase.mp (ht_sub _ hmem)).1 rfl⟩
    · obtain ⟨t, ht_len, ht_nd, ht_sub⟩ := finset_choose_list ((X.erase x0).erase xm)
        (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0m, hxm⟩), Finset.card_erase_of_mem hx0, hXc]; omega : k - 2 ≤ ((X.erase x0).erase xm).card)
      refine ⟨x0 :: xm :: t, by simp [ht_len]; omega,
        List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with h1 | h2
          · exact h0m h1.symm
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (ht_sub _ h2))).1 rfl,
          List.nodup_cons.mpr ⟨fun h => (Finset.mem_erase.mp (ht_sub _ h)).1 rfl, ht_nd⟩⟩,
        fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1; · exact hx0
          rcases List.mem_cons.mp hz1 with rfl | hz2; · exact hxm
          exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (ht_sub _ hz2)),
        fun i hi h0 => by subst h0; rfl,
        fun i hi hval => by
          match i with
          | 0 => omega
          | 1 => omega
          | j + 2 =>
            exfalso
            have hmem : (x0 :: xm :: t)[j + 2] ∈ t := List.getElem_mem (by simp at hi; omega)
            rw [hval] at hmem; exact (Finset.mem_erase.mp (ht_sub _ hmem)).1 rfl⟩
  have hex_lB : ∃ lB : List (Fin N), lB.length = k ∧ lB.Nodup ∧ (∀ b ∈ lB, b ∈ B) ∧
      (∀ (i : ℕ) (hi : i < lB.length), i = k - 1 → lB[i] = b0) ∧
      (∀ (i : ℕ) (hi : i < lB.length), lB[i] = bm → k - 2 ≤ i) := by
    by_cases h0m : bm = b0
    · obtain ⟨t, ht_len, ht_nd, ht_sub⟩ := finset_choose_list (B.erase b0) (by rw [Finset.card_erase_of_mem hb0, hBc] : k - 1 ≤ (B.erase b0).card)
      refine ⟨t ++ [b0], by simp [ht_len]; omega,
        List.nodup_append.mpr ⟨ht_nd, List.nodup_singleton b0, fun a ha b hb heq => by
          subst heq; have hbb := List.mem_singleton.mp hb; subst hbb; exact (Finset.mem_erase.mp (ht_sub _ ha)).1 rfl⟩,
        fun z hz => by
          rcases List.mem_append.mp hz with h1 | h2
          · exact Finset.mem_of_mem_erase (ht_sub _ h1)
          · exact List.mem_singleton.mp h2 ▸ hb0,
        fun i hi heq => by
          have hge : t.length ≤ i := by omega
          rw [List.getElem_append_right hge]; simp [show i - t.length = 0 by omega],
        fun i hi hval => by
          by_cases hlt : i < t.length
          · exfalso; rw [List.getElem_append_left hlt] at hval
            have hmem : t[i] ∈ t := List.getElem_mem hlt
            rw [hval, h0m] at hmem; exact (Finset.mem_erase.mp (ht_sub _ hmem)).1 rfl
          · omega⟩
    · obtain ⟨t, ht_len, ht_nd, ht_sub⟩ := finset_choose_list ((B.erase b0).erase bm)
        (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0m, hbm⟩), Finset.card_erase_of_mem hb0, hBc]; omega : k - 2 ≤ ((B.erase b0).erase bm).card)
      refine ⟨t ++ [bm, b0], by simp [ht_len]; omega,
        List.nodup_append.mpr ⟨ht_nd, List.nodup_cons.mpr ⟨fun h => h0m (List.mem_singleton.mp h), List.nodup_singleton b0⟩,
          fun a ha b hb heq => by
            subst heq
            rcases List.mem_cons.mp hb with h1 | h2
            · subst h1; exact (Finset.mem_erase.mp (ht_sub _ ha)).1 rfl
            · have := List.mem_singleton.mp h2; subst this; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (ht_sub _ ha))).1 rfl⟩,
        fun z hz => by
          rcases List.mem_append.mp hz with h1 | h2
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (ht_sub _ h1))
          · rcases List.mem_cons.mp h2 with rfl | h3; exact hbm; exact List.mem_singleton.mp h3 ▸ hb0,
        fun i hi heq => by
          have hge : t.length ≤ i := by omega
          rw [List.getElem_append_right hge]; simp [show i - t.length = 1 by omega],
        fun i hi hval => by
          by_cases hlt : i < t.length
          · exfalso; rw [List.getElem_append_left hlt] at hval
            have hmem : t[i] ∈ t := List.getElem_mem hlt
            rw [hval] at hmem; exact (Finset.mem_erase.mp (ht_sub _ hmem)).1 rfl
          · omega⟩
  obtain ⟨lX, hlX_len, hlX_nd, hlX_sub, hlX_0, hlX_m⟩ := hex_lX
  obtain ⟨lB, hlB_len, hlB_nd, hlB_sub, hlB_last, hlB_m⟩ := hex_lB
  set l := interleaveList lX lB
  have hl_len : l.length = 2 * k := by rw [interleaveList_length lX lB (by omega), hlX_len]
  have hlen_i : (interleaveList lX lB).length = 2 * k := hl_len
  have hl_nd : l.Nodup := nodup_interleaveList lX lB (by omega) hlX_nd hlB_nd (fun x hx hxB =>
    Finset.disjoint_left.mp hdisj (hlX_sub x hx) (hlB_sub x hxB))
  have hl_sub : ∀ z ∈ l, z ∈ X ∪ B := fun z hz => by
    rcases (mem_interleaveList lX lB (by omega) z).mp hz with hX | hB
    · exact Finset.mem_union_left _ (hlX_sub z hX)
    · exact Finset.mem_union_right _ (hlB_sub z hB)
  -- Check `IsChain` by index!
  have hget_inter : ∀ (a b : List (Fin N)) (hab : a.length = b.length),
      (∀ i (hi : 2 * i < (interleaveList a b).length), (interleaveList a b)[2 * i] = a[i]'(by rw [interleaveList_length a b hab] at hi; omega)) ∧
      (∀ i (hi : 2 * i + 1 < (interleaveList a b).length), (interleaveList a b)[2 * i + 1] = b[i]'(by rw [interleaveList_length a b hab] at hi; omega)) := by
    intro a; induction a with
    | nil =>
      intro b hlen; cases b with
      | nil => exact ⟨fun i hi => by simp [interleaveList] at hi, fun i hi => by simp [interleaveList] at hi⟩
      | cons _ _ => simp at hlen
    | cons x tx ih =>
      intro b hlen; cases b with
      | nil => simp at hlen
      | cons y ty =>
        have hlen' : tx.length = ty.length := by simpa using hlen
        have ⟨ih0, ih1⟩ := ih ty hlen'
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · cases i with
          | zero => rfl
          | succ j =>
            simp only [interleaveList]
            exact ih0 j (by simp only [interleaveList, List.length_cons] at hi; omega)
        · cases i with
          | zero => rfl
          | succ j =>
            simp only [interleaveList]
            exact ih1 j (by simp only [interleaveList, List.length_cons] at hi; omega)
  have ⟨hget0, hget1⟩ := hget_inter lX lB (by omega)
  have hl_ch : l.IsChain C.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    by_cases hev : i % 2 = 0
    · let j := i / 2
      have hi0 : i = 2 * j := by omega
      have hi1 : i + 1 = 2 * j + 1 := by omega
      have hlj0 : l[i] = lX[j]'(by omega) := by simpa only [hi0] using hget0 j (by omega)
      have hlj1 : l[i + 1] = lB[j]'(by omega) := by simpa only [hi1] using hget1 j (by omega)
      rw [hlj0, hlj1]
      refine hadj_ex _ (hlX_sub _ (List.getElem_mem _)) _ (hlB_sub _ (List.getElem_mem _)) ?_
      by_cases h1 : lX[j]'(by omega) = xm
      · right; intro h2
        have := hlX_m j (by omega) h1; have := hlB_m j (by omega) h2; omega
      · exact Or.inl h1
    · let j := i / 2
      have hi0 : i = 2 * j + 1 := by omega
      have hi1 : i + 1 = 2 * (j + 1) := by omega
      have hlj0 : l[i] = lB[j]'(by omega) := by simpa only [hi0] using hget1 j (by omega)
      have hlj1 : l[i + 1] = lX[j + 1]'(by omega) := by simpa only [hi1] using hget0 (j + 1) (by omega)
      rw [hlj0, hlj1]
      refine (hadj_ex _ (hlX_sub _ (List.getElem_mem _)) _ (hlB_sub _ (List.getElem_mem _)) ?_).symm
      by_cases h1 : lX[j + 1]'(by omega) = xm
      · right; intro h2
        have := hlX_m (j + 1) (by omega) h1; have := hlB_m j (by omega) h2; omega
      · exact Or.inl h1
  have hl_ne : l ≠ [] := fun h => by rw [h] at hl_len; simp at hl_len; omega
  have hl_hd : l.head hl_ne = x0 := by
    rw [List.head_eq_getElem_zero]; have := hget0 0 (by omega); simp only [Nat.mul_zero] at this
    rw [this]; exact hlX_0 0 (by omega) rfl
  have hl_last : l.getLast hl_ne = b0 := by
    rw [List.getLast_eq_getElem]
    have heq : l.length - 1 = 2 * (k - 1) + 1 := by omega
    have h1 := hget1 (k - 1) (by omega)
    have h2 : l[l.length - 1]'(by omega) = l[2 * (k - 1) + 1]'(by omega) := by congr 1
    rw [h2, h1]; exact hlB_last (k - 1) (by omega) rfl
  exact ⟨l, hl_len, hl_nd, hl_sub, hl_ch, hl_ne, hl_hd, hl_last⟩

end Thm22aCore

/- === Bundled from Thm2_2a_Engines.lean === -/

namespace Thm22aEngines

open SimpleGraph Finset Thm2Common HopSpanning Thm2Thm41A Thm22aCore
open scoped Classical

/- ### 1. Standard + Fallback Closure (`subcase_2a_clique_side`) -/

private lemma card_fin_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < m)).card = m := by
  calc (Finset.univ.filter (fun i : Fin n => i.val < m)).card
      = (Finset.range m).card := Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun a _ b _ hab => Fin.ext hab)
        (fun j hj => ⟨⟨j, Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
    _ = m := Finset.card_range m

set_option maxHeartbeats 1600000 in
/-- When `Vstar` IS a `C1`-clique: closes BOTH the Standard case (`hopBool k (U.card - 2) (dU - 2) = true`,
pure contradiction!) and the Fallback case (`hopBool (k - 3) (U.card - 2) (dU - 2) = true`, `hU_u0 = 0`,
`hV_u0 <= 1`, including the `|Vstar| = k` miracle + sorted-`P` Markov padding into `padded_lemma_2_2`)! -/
lemma subcase_2a_clique_side {N k lU lV hU_u0 hV_u0 h_eff : ℕ} (hk13 : 13 ≤ k)
    {C1 C2 G : SimpleGraph (Fin N)}
    (hnoC1 : ¬ (cycleGraph (2 * k + 1) ⊑ C1)) (hnoC2 : ¬ (cycleGraph (2 * k + 1) ⊑ C2))
    {S U V X : Finset (Fin N)} {u0 : Fin N}
    (hcov : ∀ u v, u ≠ v → C1.Adj u v ∨ C2.Adj u v ∨ G.Adj u v)
    (hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C1.Adj u v ∨ C2.Adj u v)
    (hdisjC : ∀ u v, ¬ (C1.Adj u v ∧ C2.Adj u v))
    (hSge : 2 * k + 3 ≤ S.card)
    (hUS : U ⊆ S) (hVS : V ⊆ S) (hdisjUV : Disjoint U V) (hdisjSX : Disjoint S X)
    (hXcard : X.card = k) (hu0X : u0 ∈ X)
    (hGh : ∀ x ∈ X.erase u0, (S.filter (G.Adj x)).card ≤ h_eff)
    (hu0_U : U.card - hU_u0 ≤ (U.filter (C1.Adj u0)).card)
    (hu0_V : V.card - hV_u0 ≤ (V.filter (C2.Adj u0)).card)
    (hX_U : ∀ x ∈ X, U.card - lU ≤ (U.filter (C1.Adj x)).card)
    (hX_V : ∀ x ∈ X, V.card - lV ≤ (V.filter (C2.Adj x)).card)
    (hVstar_cl : let Vstar := V.filter (fun v => 2 ≤ (X.filter (C2.Adj v)).card)
      ∀ u ∈ Vstar, ∀ v ∈ Vstar, u ≠ v → C1.Adj u v)
    (hBm1 : hopBool (k - 1) (V.card - 2) (V.card - lV - 2) = true)
    (hU_min3 : 3 ≤ U.card - lU) (hV_min3 : 3 ≤ V.card - lV)
    (hcase :
      (hopBool k (U.card - 2) (U.card - lU - 2) = true ∧
       hopBool (k - 1) (U.card - 2) (U.card - lU - 2) = true ∧
       hU_u0 < k - 1 ∧ hV_u0 < k - 1) ∨
      (hopBool (k - 3) (U.card - 2) (U.card - lU - 2) = true ∧
       hU_u0 = 0 ∧ hV_u0 ≤ 1 ∧ h_eff ≤ 1 ∧
       k ≤ V.card - lV ∧ k - 2 ≤ U.card - lU ∧ 5 ≤ U.card - 2 * lU ∧
       (V.card - lV = k → 2 ≤ lV ∧ (h_eff = 0 ∨ 3 ≤ lV)) ∧
       ∀ b, V.card - lV ≤ b → b ≤ V.card →
         let r := V.card - b
         let E := (k - 1) * lV + hV_u0 - (k - 1) * r
         let b0 := if b = k then k else b - 1
         ∀ t, 1 ≤ t → t ≤ k + 1 - (U.card - lU - 1) →
           (t = 1 ∧ 4 ≤ b0 - hV_u0) ∨
           (2 ≤ t ∧
             let m_hi := min lV (E / (k - t + 1))
             let m_2 := min lV (E / (k - t + 2))
             t + 3 ≤ b0 - m_hi ∧ t + 3 ≤ b0 - hV_u0 ∧
             t + 2 ≤ b0 - hV_u0 - m_hi ∧
             (t ≤ 3 ∨ t + 2 ≤ b0 - m_2 - m_hi)))) :
    CleanBip2 k C1 C2 S := by
  let Ustar := U.filter (fun u => 2 ≤ (X.filter (C1.Adj u)).card)
  let Vstar := V.filter (fun v => 2 ≤ (X.filter (C2.Adj v)).card)
  have hUstar_sub : Ustar ⊆ U := Finset.filter_subset _ U
  have hVstar_sub : Vstar ⊆ V := Finset.filter_subset _ V
  have hdisj_star : Disjoint Ustar Vstar := hdisjUV.mono hUstar_sub hVstar_sub
  have hdisjXU : Disjoint X U := (hdisjSX.mono_left hUS).symm
  have hdisjXV : Disjoint X V := (hdisjSX.mono_left hVS).symm
  have hdcU := double_count_star hu0X (by omega : 2 ≤ X.card) hu0_U hX_U
  have hdcV := double_count_star hu0X (by omega : 2 ≤ X.card) hu0_V hX_V
  rcases hcase with ⟨hUk, hUm1, hhU_lt, hhV_lt⟩ | ⟨hUf3, hhU0, hhV1, hheff1, hVk_lb, hUk2_lb, hU2l, hlV_eqk, hfb_ar⟩
  · -- Standard Case: `Ustar` is a `C2`-clique, `Vstar` is a `C1`-clique, no 2 `C1`-edges, no 2 `C2`-edges → False!
    exfalso
    have hUstar_card : U.card - lU ≤ Ustar.card := by
      have h1 : (k - 1) * (U.card - Ustar.card) ≤ (k - 1) * lU + hU_u0 := by rw [← hXcard]; exact hdcU.1
      have h2 : U.card - Ustar.card ≤ lU := by
        by_contra hgt; push Not at hgt
        have hgt' : lU + 1 ≤ U.card - Ustar.card := by omega
        have := Nat.mul_le_mul_left (k - 1) hgt'
        have : (k - 1) * (lU + 1) = (k - 1) * lU + (k - 1) := by ring
        omega
      omega
    have hVstar_card : V.card - lV ≤ Vstar.card := by
      have h1 : (k - 1) * (V.card - Vstar.card) ≤ (k - 1) * lV + hV_u0 := by rw [← hXcard]; exact hdcV.1
      have h2 : V.card - Vstar.card ≤ lV := by
        by_contra hgt; push Not at hgt
        have hgt' : lV + 1 ≤ V.card - Vstar.card := by omega
        have := Nat.mul_le_mul_left (k - 1) hgt'
        have : (k - 1) * (lV + 1) = (k - 1) * lV + (k - 1) := by ring
        omega
      omega
    have hUstar_cl : ∀ u ∈ Ustar, ∀ v ∈ Ustar, u ≠ v → C2.Adj u v :=
      clique_of_hop_k (by omega) hnoC1 hS_cov hUS hdisjXU hXcard
        (fun x hx => by have := hX_U x hx; omega) hUk
    have hno_C1_m2 : ∀ a1 ∈ Ustar, ∀ a2 ∈ Ustar, ∀ b1 ∈ Vstar, ∀ b2 ∈ Vstar,
        a1 ≠ a2 → b1 ≠ b2 → C1.Adj a1 b1 → C1.Adj a2 b2 → False :=
      no_matching2_to_clique (r := k - 1) (dA := U.card - lU - 2) (by omega) (by omega) (by omega)
        hnoC1 (hdisjUV.mono_right hVstar_sub) hdisjXU (hdisjXV.mono_right hVstar_sub) hXcard (by omega)
        hVstar_cl (fun x hx => by have := hX_U x hx; omega) hUm1
    have hno_C2_m2 : ∀ b1 ∈ Vstar, ∀ b2 ∈ Vstar, ∀ a1 ∈ Ustar, ∀ a2 ∈ Ustar,
        b1 ≠ b2 → a1 ≠ a2 → C2.Adj b1 a1 → C2.Adj b2 a2 → False :=
      no_matching2_to_clique (r := k - 1) (dA := V.card - lV - 2) (by omega) (by omega) (by omega)
        hnoC2 (hdisjUV.symm.mono_right hUstar_sub) hdisjXV (hdisjXU.mono_right hUstar_sub) hXcard (by omega)
        hUstar_cl (fun x hx => by have := hX_V x hx; omega) hBm1
    have : Nonempty (Fin N) := ⟨u0⟩
    obtain ⟨vstar, hv_noC1, hv_card⟩ := star_center_of_no_matching' hdisj_star hno_C1_m2
    have hU0_ge2 : 2 ≤ (Ustar.erase vstar).card := by
      have := Finset.pred_card_le_card_erase (a := vstar) (s := Ustar); omega
    have hV0_ge2 : 2 ≤ (Vstar.erase vstar).card := by
      have := Finset.pred_card_le_card_erase (a := vstar) (s := Vstar); omega
    obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_two_mem hU0_ge2
    obtain ⟨b1, hb1, b2, hb2, hb12⟩ := exists_two_mem hV0_ge2
    have hC2_1 : C2.Adj b1 a1 :=
      ((hS_cov a1 (hUS (hUstar_sub (Finset.mem_of_mem_erase ha1))) b1 (hVS (hVstar_sub (Finset.mem_of_mem_erase hb1)))
        (fun h => Finset.disjoint_left.mp hdisj_star (Finset.mem_of_mem_erase ha1) (h ▸ Finset.mem_of_mem_erase hb1))).resolve_left
        (hv_noC1 a1 ha1 b1 hb1)).symm
    have hC2_2 : C2.Adj b2 a2 :=
      ((hS_cov a2 (hUS (hUstar_sub (Finset.mem_of_mem_erase ha2))) b2 (hVS (hVstar_sub (Finset.mem_of_mem_erase hb2)))
        (fun h => Finset.disjoint_left.mp hdisj_star (Finset.mem_of_mem_erase ha2) (h ▸ Finset.mem_of_mem_erase hb2))).resolve_left
        (hv_noC1 a2 ha2 b2 hb2)).symm
    exact hno_C2_m2 b1 (Finset.mem_of_mem_erase hb1) b2 (Finset.mem_of_mem_erase hb2)
      a1 (Finset.mem_of_mem_erase ha1) a2 (Finset.mem_of_mem_erase ha2) hb12 ha12 hC2_1 hC2_2
  · -- Fallback Case!
    have hUstar_card : U.card - lU ≤ Ustar.card := by
      have h1 : (k - 1) * (U.card - Ustar.card) ≤ (k - 1) * lU := by
        have h := hdcU.1; rw [hXcard, hhU0, add_zero] at h; exact h
      have h2 : U.card - Ustar.card ≤ lU := Nat.le_of_mul_le_mul_left h1 (by omega)
      omega
    have hVstar_card : V.card - lV ≤ Vstar.card := by
      have h1 : (k - 1) * (V.card - Vstar.card) ≤ (k - 1) * lV + hV_u0 := by rw [← hXcard]; exact hdcV.1
      have h2 : V.card - Vstar.card ≤ lV := by
        by_contra hgt; push Not at hgt
        have hgt' : lV + 1 ≤ V.card - Vstar.card := by omega
        have := Nat.mul_le_mul_left (k - 1) hgt'
        have : (k - 1) * (lV + 1) = (k - 1) * lV + (k - 1) := by ring
        omega
      omega
    have hu0_U_all : ∀ u ∈ U, C1.Adj u0 u := fun u hu => by
      have hcard_eq : (U.filter (C1.Adj u0)).card = U.card :=
        le_antisymm (Finset.card_le_card (Finset.filter_subset _ U)) (by omega)
      have hfeq : U.filter (C1.Adj u0) = U := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ U) (by rw [hcard_eq])
      exact (Finset.mem_filter.mp (hfeq.symm ▸ hu)).2
    have hno_C1_m2 : ∀ a1 ∈ Ustar, ∀ a2 ∈ Ustar, ∀ b1 ∈ Vstar, ∀ b2 ∈ Vstar,
        a1 ≠ a2 → b1 ≠ b2 → C1.Adj a1 b1 → C1.Adj a2 b2 → False :=
      no_matching2_to_clique (r := k - 3) (dA := U.card - lU - 2) (by omega) (by omega) (by omega)
        hnoC1 (hdisjUV.mono_right hVstar_sub) hdisjXU (hdisjXV.mono_right hVstar_sub) hXcard (by omega)
        hVstar_cl (fun x hx => by have := hX_U x hx; omega) hUf3
    -- Helper: ANY two vertices `a1 ≠ a2 ∈ Ustar` with disjoint `C2`-edges to `Vstar` are `C1`-adjacent!
    have hC1_of_two_C2 : ∀ a1 ∈ Ustar, ∀ a2 ∈ Ustar, a1 ≠ a2 →
        ∀ b1 ∈ Vstar, ∀ b2 ∈ Vstar, b1 ≠ b2 → C2.Adj a1 b1 → C2.Adj a2 b2 → C1.Adj a1 a2 := by
      intro a1 ha1 a2 ha2 ha12 b1 hb1 b2 hb2 hb12 h1 h2
      refine (hS_cov a1 (hUS (hUstar_sub ha1)) a2 (hUS (hUstar_sub ha2)) ha12).resolve_right (fun hC2a => hnoC2 ?_)
      obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hb1).2; omega : 0 < (X.filter (C2.Adj b1)).card)
      obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by
        have := (Finset.mem_filter.mp hb2).2
        have := Finset.pred_card_le_card_erase (a := x1) (s := X.filter (C2.Adj b2))
        omega : 0 < ((X.filter (C2.Adj b2)).erase x1).card)
      have hx1X := (Finset.mem_filter.mp hx1).1; have hb1x1 := (Finset.mem_filter.mp hx1).2
      have hx21 := (Finset.mem_erase.mp hx2).1
      have hx2X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx2)).1
      have hb2x2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx2)).2
      obtain ⟨x_drop, hxd⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx21, hx2X⟩), Finset.card_erase_of_mem hx1X, hXcard]; omega :
        0 < ((X.erase x1).erase x2).card)
      let X' := X.erase x_drop
      have hX'sub : X' ⊆ X := Finset.erase_subset _ _
      have hX'card : X'.card = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxd)), hXcard]
      have hx1X' : x1 ∈ X' := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hxd)).1.symm, hx1X⟩
      have hx2X' : x2 ∈ X' := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxd).1.symm, hx2X⟩
      let V' := (V.erase b1).erase b2
      have hV'card : V'.card = V.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb12.symm, hVstar_sub hb2⟩), Finset.card_erase_of_mem (hVstar_sub hb1)]; omega
      have hdegV' : ∀ x ∈ X', V.card - lV - 2 ≤ (V'.filter (C2.Adj x)).card := fun x hx => by
        have hsub : V.filter (C2.Adj x) ⊆ V'.filter (C2.Adj x) ∪ ({b1, b2} : Finset (Fin N)) := fun w hw => by
          by_cases c1 : w = b1; · exact Finset.mem_union_right _ (c1 ▸ Finset.mem_insert_self _ _)
          · by_cases c2 : w = b2; · exact Finset.mem_union_right _ (c2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨c2, Finset.mem_erase.mpr ⟨c1, (Finset.mem_filter.mp hw).1⟩⟩, (Finset.mem_filter.mp hw).2⟩)
        have h1' := hX_V x (hX'sub hx)
        have h2' := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h3' : ({b1, b2} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two; omega
      obtain ⟨lV, hlV_len, hlV_nd, hlV_sub, hlV_ch, hlV_ne, hlV_hd, hlV_last⟩ :=
        hop_path_list (hdisjXV.mono hX'sub ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))) hdegV'
          (by rw [hX'card, hV'card]; exact hopBool_sound (by omega) hBm1) hx1X' hx2X' hx21.symm
      let cyc := [a2, a1, b1] ++ lV ++ [b2]
      have hdisj_lV : ∀ w ∈ lV, w ≠ a1 ∧ w ≠ a2 ∧ w ≠ b1 ∧ w ≠ b2 := fun w hw => by
        rcases Finset.mem_union.mp (hlV_sub w hw) with hX | hV'
        · exact ⟨fun h => Finset.disjoint_left.mp hdisjXU (hX'sub hX) (h ▸ hUstar_sub ha1),
                 fun h => Finset.disjoint_left.mp hdisjXU (hX'sub hX) (h ▸ hUstar_sub ha2),
                 fun h => Finset.disjoint_left.mp hdisjXV (hX'sub hX) (h ▸ hVstar_sub hb1),
                 fun h => Finset.disjoint_left.mp hdisjXV (hX'sub hX) (h ▸ hVstar_sub hb2)⟩
        · have hwV := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hV')
          exact ⟨fun h => Finset.disjoint_left.mp hdisjUV (h ▸ hUstar_sub ha1) hwV,
                 fun h => Finset.disjoint_left.mp hdisjUV (h ▸ hUstar_sub ha2) hwV,
                 (Finset.mem_erase.mp (Finset.mem_of_mem_erase hV')).1, (Finset.mem_erase.mp hV').1⟩
      have hp3_nd : ([a2, a1, b1] : List (Fin N)).Nodup := by
        refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_singleton _⟩⟩
        · rcases List.mem_cons.mp h with h' | h'
          · exact ha12 h'.symm
          · exact Finset.disjoint_left.mp hdisjUV (hUstar_sub ha2) ((List.mem_singleton.mp h') ▸ hVstar_sub hb1)
        · exact Finset.disjoint_left.mp hdisjUV (hUstar_sub ha1) ((List.mem_singleton.mp h) ▸ hVstar_sub hb1)
      have hcyc_nd : cyc.Nodup :=
        List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hp3_nd, hlV_nd, fun u hu v hv heq => by
          subst heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact (hdisj_lV _ hv).2.1 rfl
          · exact (hdisj_lV _ hv).1 rfl
          · exact (hdisj_lV _ hv).2.2.1 rfl⟩,
          List.nodup_singleton b2, fun u hu v hv heq => by
            subst heq; have hbb := List.mem_singleton.mp hv; subst hbb
            rcases List.mem_append.mp hu with hp | hl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with h' | h' | h'
              · exact Finset.disjoint_left.mp hdisjUV (h' ▸ hUstar_sub ha2) (hVstar_sub hb2)
              · exact Finset.disjoint_left.mp hdisjUV (h' ▸ hUstar_sub ha1) (hVstar_sub hb2)
              · exact hb12 h'.symm
            · exact (hdisj_lV _ hl).2.2.2 rfl⟩
      have hch1 : ([a2, a1, b1] ++ lV).IsChain C2.Adj :=
        isChain_append_of_ne_nil (List.cons_ne_nil _ _) hlV_ne
          (List.IsChain.cons_cons hC2a.symm (List.IsChain.cons_cons h1 (List.IsChain.singleton b1))) hlV_ch
          (by rw [hlV_hd]; exact hb1x1)
      have hcyc_ch : cyc.IsChain C2.Adj :=
        isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hlV_ne) (List.cons_ne_nil _ _) hch1
          (List.IsChain.singleton b2) (by rw [List.getLast_append_of_ne_nil _ hlV_ne, hlV_last]; exact hb2x2.symm)
      have hclen : cyc.length = 2 * k + 1 := by
        dsimp only [cyc]; rw [List.length_append, List.length_append, hlV_len, hX'card]
        simp only [List.length_cons, List.length_nil]; clear * - hk13; omega
      refine cycle_of_list (by omega) cyc hclen hcyc_nd hcyc_ch ?_
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hlV_ne),
          List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
      exact h2.symm
    -- Special `|Vstar| = k` miracle: no `b ∈ Vstar` can have `>= 2` `C1`-neighbours in `Ustar`!
    have hVstar_eqk_no_star : Vstar.card = k → ∀ b ∈ Vstar, (Ustar.filter (C1.Adj b)).card ≤ 1 := by
      intro hVk b hbV
      by_contra hgt; push Not at hgt
      have hVlV : V.card - lV = k := by omega
      have ⟨hlV2, hlV3⟩ := hlV_eqk hVlV
      -- `e_nonC2(X, Vstar) <= hV_u0 <= 1`!
      have hmiss1 : ∑ x ∈ X, (Vstar.filter (fun v => ¬ C2.Adj x v)).card ≤ 1 := by
        have h1 : ∑ x ∈ X, (Vstar.filter (fun v => ¬ C2.Adj x v)).card + (X.card - 1) * (V.card - Vstar.card) ≤
            (X.card - 1) * lV + hV_u0 := hdcV.2
        rw [hXcard, hVk] at h1
        have h2 : V.card - k = lV := by omega
        rw [h2] at h1; omega
      -- Since `b` has `>= 2` `C1`-neighbours in `Ustar` and `E_{C1}(Ustar, Vstar)` has NO 2-matching,
      -- `Ustar × (Vstar.erase b)` is `100%` `C2`!
      have hUV_b_C2 : ∀ a ∈ Ustar, ∀ v ∈ Vstar.erase b, C2.Adj a v := fun a ha v hv => by
        have hvV := Finset.mem_of_mem_erase hv; have hvb := (Finset.mem_erase.mp hv).1
        refine (hS_cov a (hUS (hUstar_sub ha)) v (hVS (hVstar_sub hvV))
          (fun h => Finset.disjoint_left.mp hdisj_star ha (h ▸ hvV))).resolve_left (fun hC1 => ?_)
        obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by
          have := Finset.pred_card_le_card_erase (a := a) (s := Ustar.filter (C1.Adj b)); omega :
          0 < ((Ustar.filter (C1.Adj b)).erase a).card)
        exact hno_C1_m2 a ha a' (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha')).1
          v hvV b hbV (Finset.mem_erase.mp ha').1.symm hvb hC1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha')).2.symm
      -- Hence `Ustar` is a `C1`-clique!
      have hUstar_C1 : ∀ a1 ∈ Ustar, ∀ a2 ∈ Ustar, a1 ≠ a2 → C1.Adj a1 a2 := fun a1 ha1 a2 ha2 ha12 => by
        obtain ⟨b1, hb1, b2, hb2, hb12⟩ := exists_two_mem (by rw [Finset.card_erase_of_mem hbV, hVk]; omega : 2 ≤ (Vstar.erase b).card)
        exact hC1_of_two_C2 a1 ha1 a2 ha2 ha12 b1 (Finset.mem_of_mem_erase hb1) b2 (Finset.mem_of_mem_erase hb2) hb12
          (hUV_b_C2 a1 ha1 b1 hb1) (hUV_b_C2 a2 ha2 b2 hb2)
      -- Pick `Q := (V \ Vstar).filter (C2.Adj u0)`: `|Q| >= lV - hV_u0` (`>= 1` if `h_eff = 0`, `>= 2` if `h_eff = 1`)!
      let Q := (V \ Vstar).filter (C2.Adj u0)
      have hQ_ge : lV - hV_u0 ≤ Q.card := by
        have hsub : V.filter (C2.Adj u0) ⊆ Vstar ∪ Q := fun w hw => by
          by_cases hw' : w ∈ Vstar; · exact Finset.mem_union_left _ hw'
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hw'⟩, (Finset.mem_filter.mp hw).2⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
      -- Every `q ∈ Q` is `100%` `C1` to `Vstar` (via `clique_minus1_ham_path` on `X × Vstar`)!
      have hQ_C1_Vstar : ∀ q ∈ Q, ∀ v ∈ Vstar, C1.Adj q v := fun q hq v hv => by
        have hqV := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
        have hqnotV := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2
        have hu0q := (Finset.mem_filter.mp hq).2
        have hqv : q ≠ v := fun h => hqnotV (h ▸ hv)
        refine (hS_cov q (hVS hqV) v (hVS (hVstar_sub hv)) hqv).resolve_right (fun hC2qv => hnoC2 ?_)
        obtain ⟨l, hl_len, hl_nd, hl_sub, hl_ch, hl_ne, hl_hd, hl_last⟩ :=
          clique_minus1_ham_path (by omega) (hdisjXV.mono_right hVstar_sub) hXcard hVk hmiss1 hu0X hv
        have hq_notl : q ∉ l := fun h => by
          rcases Finset.mem_union.mp (hl_sub q h) with hX | hV'
          · exact Finset.disjoint_left.mp hdisjXV hX hqV
          · exact hqnotV hV'
        let cyc := q :: l
        have hcyc_nd : cyc.Nodup := List.nodup_cons.mpr ⟨hq_notl, hl_nd⟩
        have hcyc_ch : cyc.IsChain C2.Adj :=
          isChain_append_of_ne_nil (List.cons_ne_nil q []) hl_ne (List.IsChain.singleton q) hl_ch
            (by rw [List.getLast_singleton, hl_hd]; exact hu0q.symm)
        refine cycle_of_list (by omega) cyc (by simp [cyc, hl_len]) hcyc_nd hcyc_ch ?_
        rw [List.getLast_cons hl_ne, hl_last]; exact hC2qv.symm
      -- Every `q ∈ Q` has `0` `C2`-edges to `X.erase u0` (since `q ∉ Vstar` and `C2.Adj u0 q`)!
      have hQ_noC2 : ∀ q ∈ Q, ∀ x ∈ X.erase u0, ¬ C2.Adj x q := fun q hq x hx hC2xq => by
        have hqV := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
        have hqnotV := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2
        have hu0q := (Finset.mem_filter.mp hq).2
        have hsub : ({u0, x} : Finset (Fin N)) ⊆ X.filter (C2.Adj q) :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨hu0X, hu0q.symm⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx, hC2xq.symm⟩)⟩
        have h2 : 2 ≤ (X.filter (C2.Adj q)).card := by
          calc 2 = ({u0, x} : Finset (Fin N)).card := (Finset.card_pair (Finset.mem_erase.mp hx).1.symm).symm
            _ ≤ (X.filter (C2.Adj q)).card := Finset.card_le_card hsub
        exact hqnotV (Finset.mem_filter.mpr ⟨hqV, h2⟩)
      -- Pigeonhole: `∃ b1 ∈ Q, x1 ∈ X.erase u0` with `C1.Adj x1 b1`!
      have hex_C1_xb : ∃ b1 ∈ Q, ∃ x1 ∈ X.erase u0, C1.Adj x1 b1 := by
        by_contra hno; push Not at hno
        have hG_all : ∀ x ∈ X.erase u0, Q ⊆ S.filter (G.Adj x) := fun x hx q hq => by
          have hqV := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
          have hne : x ≠ q := fun h => Finset.disjoint_left.mp hdisjXV (Finset.mem_of_mem_erase hx) (h ▸ hqV)
          have hG := ((hcov x q hne).resolve_left (hno q hq x hx)).resolve_left (hQ_noC2 q hq x hx)
          exact Finset.mem_filter.mpr ⟨hVS hqV, hG⟩
        obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu0X, hXcard]; omega : 0 < (X.erase u0).card)
        have hle1 : Q.card ≤ (S.filter (G.Adj x1)).card := Finset.card_le_card (hG_all x1 hx1)
        have hle2 := hGh x1 hx1
        rcases hlV3 with h0 | h3 <;> omega
      obtain ⟨b1, hb1Q, x1, hx1_er, hx1b1⟩ := hex_C1_xb
      have hx1X := Finset.mem_of_mem_erase hx1_er
      have hx10 := (Finset.mem_erase.mp hx1_er).1
      -- Pick `a2 ∈ Ustar` with `C1.Adj a2 b`, and `a3 ∈ (Ustar.filter (C1.Adj x1)).erase a2`!
      obtain ⟨a2, ha2f⟩ := Finset.card_pos.mp (by omega : 0 < (Ustar.filter (C1.Adj b)).card)
      have ha2U := (Finset.mem_filter.mp ha2f).1; have ha2b := (Finset.mem_filter.mp ha2f).2.symm
      have hx1_Ustar : 2 ≤ (Ustar.filter (C1.Adj x1)).card := by
        have hu := Finset.card_union_add_card_inter Ustar (U.filter (C1.Adj x1))
        have hle : (Ustar ∪ U.filter (C1.Adj x1)).card ≤ U.card :=
          Finset.card_le_card (Finset.union_subset hUstar_sub (Finset.filter_subset _ U))
        have heq : Ustar ∩ U.filter (C1.Adj x1) = Ustar.filter (C1.Adj x1) := by
          ext a; simp only [Finset.mem_inter, Finset.mem_filter]
          exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hUstar_sub h1, h2⟩⟩
        have hx1U := hX_U x1 hx1X; rw [heq] at hu; omega
      obtain ⟨a3, ha3f⟩ := Finset.card_pos.mp (by
        have := Finset.pred_card_le_card_erase (a := a2) (s := Ustar.filter (C1.Adj x1)); omega :
        0 < ((Ustar.filter (C1.Adj x1)).erase a2).card)
      have ha32 := (Finset.mem_erase.mp ha3f).1
      have ha3U := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha3f)).1
      have hx1a3 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha3f)).2
      -- Build `C1`-cycle `[b1, x1] ++ lA ++ lB` of length `2 + (k - 1) + k = 2 * k + 1`!
      let Acl := insert u0 Ustar
      have hu0_notUstar : u0 ∉ Ustar := fun h => Finset.disjoint_left.mp hdisjXU hu0X (hUstar_sub h)
      have hAcl_card : k - 1 ≤ Acl.card := by rw [Finset.card_insert_of_notMem hu0_notUstar]; omega
      have hAcl_cl : ∀ u ∈ Acl, ∀ v ∈ Acl, u ≠ v → C1.Adj u v := fun u hu v hv huv => by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rcases Finset.mem_insert.mp hv with rfl | hv'; · exact absurd rfl huv
          · exact hu0_U_all v (hUstar_sub hv')
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact (hu0_U_all u (hUstar_sub hu')).symm
          · exact hUstar_C1 u hu' v hv' huv
      obtain ⟨lA, hlA_len, hlA_nd, hlA_sub, hlA_ch, hlA_ne, hlA_hd, hlA_last⟩ :=
        clique_path_list hAcl_cl (Finset.mem_insert_of_mem ha3U) (Finset.mem_insert_of_mem ha2U) ha32 (by omega : 2 ≤ k - 1) hAcl_card
      obtain ⟨b_end, hb_end⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbV, hVk]; omega : 0 < (Vstar.erase b).card)
      obtain ⟨lB, hlB_len, hlB_nd, hlB_sub, hlB_ch, hlB_ne, hlB_hd, hlB_last⟩ :=
        clique_path_list hVstar_cl hbV (Finset.mem_of_mem_erase hb_end) (Finset.mem_erase.mp hb_end).1.symm (by omega : 2 ≤ k) hVk.ge
      have hb1V := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb1Q).1).1
      have hb1_notVstar := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb1Q).1).2
      let cyc := [b1, x1] ++ lA ++ lB
      have hdisj_Acl_Vstar : Disjoint Acl Vstar := Finset.disjoint_insert_left.mpr
        ⟨fun h => Finset.disjoint_left.mp hdisjXV hu0X (hVstar_sub h), hdisj_star⟩
      have hb1_notAcl : b1 ∉ Acl := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact Finset.disjoint_left.mp hdisjXV hu0X (h1 ▸ hb1V)
        · exact Finset.disjoint_left.mp hdisjUV (hUstar_sub h2) hb1V
      have hx1_notAcl : x1 ∉ Acl := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hx10 h1
        · exact Finset.disjoint_left.mp hdisjXU hx1X (hUstar_sub h2)
      have hnd1 : ([b1, x1] ++ lA).Nodup := List.nodup_append.mpr
        ⟨List.nodup_cons.mpr ⟨fun h => Finset.disjoint_left.mp hdisjXV hx1X ((List.mem_singleton.mp h) ▸ hb1V), List.nodup_singleton x1⟩,
         hlA_nd, fun u hu v hv heq => by
           subst heq; rcases List.mem_cons.mp hu with rfl | hu'
           · exact hb1_notAcl (hlA_sub _ hv)
           · exact hx1_notAcl ((List.mem_singleton.mp hu') ▸ hlA_sub _ hv)⟩
      have hcyc_nd : cyc.Nodup := List.nodup_append.mpr ⟨hnd1, hlB_nd, fun u hu v hv heq => by
        subst heq; have hvV := hlB_sub _ hv
        rcases List.mem_append.mp hu with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact hb1_notVstar hvV
          · exact Finset.disjoint_left.mp hdisjXV hx1X ((List.mem_singleton.mp h1') ▸ hVstar_sub hvV)
        · exact Finset.disjoint_left.mp hdisj_Acl_Vstar (hlA_sub _ h2) hvV⟩
      have hch1 : ([b1, x1] ++ lA).IsChain C1.Adj :=
        isChain_append_of_ne_nil (List.cons_ne_nil _ _) hlA_ne
          (List.IsChain.cons_cons hx1b1.symm (List.IsChain.singleton x1)) hlA_ch (by rw [hlA_hd]; exact hx1a3)
      have hcyc_ch : cyc.IsChain C1.Adj :=
        isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hlA_ne) hlB_ne hch1 hlB_ch
          (by rw [List.getLast_append_of_ne_nil _ hlA_ne, hlA_last, hlB_hd]; exact ha2b)
      have hclen : cyc.length = 2 * k + 1 := by
        dsimp only [cyc]; rw [List.length_append, List.length_append, hlA_len, hlB_len]
        simp only [List.length_cons, List.length_nil]; clear * - hk13; omega
      exact hnoC1 (cycle_of_list (by omega) cyc hclen hcyc_nd hcyc_ch (by
        rw [List.getLast_append_of_ne_nil _ hlB_ne, hlB_last,
            List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hlA_ne)]
        exact (hQ_C1_Vstar b1 hb1Q _ (Finset.mem_of_mem_erase hb_end)).symm))
    -- Extract star center `vstar` (guaranteeing `vstar ∉ Vstar` when `Vstar.card = k`!)
    have hex_vstar : ∃ vstar : Fin N,
        (∀ a ∈ Ustar.erase vstar, ∀ b ∈ Vstar.erase vstar, C2.Adj a b) ∧
        (Vstar.card = k → vstar ∉ Vstar) := by
      by_cases hVk : Vstar.card = k
      · by_cases hex : ∃ a0 ∈ Ustar, ∃ b0 ∈ Vstar, C1.Adj a0 b0
        · obtain ⟨a0, ha0, b0, hb0, hab0⟩ := hex
          refine ⟨a0, fun a ha b hb => ?_, fun _ h => Finset.disjoint_left.mp hdisj_star ha0 h⟩
          have haU := Finset.mem_of_mem_erase ha; have haa0 := (Finset.mem_erase.mp ha).1
          have hbV := Finset.mem_of_mem_erase hb
          refine (hS_cov a (hUS (hUstar_sub haU)) b (hVS (hVstar_sub hbV))
            (fun h => Finset.disjoint_left.mp hdisj_star haU (h ▸ hbV))).resolve_left (fun hC1 => ?_)
          by_cases hbb0 : b = b0
          · subst hbb0
            have hsub : ({a0, a} : Finset (Fin N)) ⊆ Ustar.filter (C1.Adj b) :=
              Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨ha0, hab0.symm⟩,
                Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨haU, hC1.symm⟩)⟩
            have h2 : 2 ≤ (Ustar.filter (C1.Adj b)).card := by
              calc 2 = ({a0, a} : Finset (Fin N)).card := (Finset.card_pair haa0.symm).symm
                _ ≤ (Ustar.filter (C1.Adj b)).card := Finset.card_le_card hsub
            have := hVstar_eqk_no_star hVk b hbV; omega
          · exact hno_C1_m2 a0 ha0 a haU b0 hb0 b hbV haa0.symm (Ne.symm hbb0) hab0 hC1
        · push Not at hex
          refine ⟨u0, fun a ha b hb => (hS_cov a (hUS (hUstar_sub (Finset.mem_of_mem_erase ha)))
            b (hVS (hVstar_sub (Finset.mem_of_mem_erase hb)))
            (fun h => Finset.disjoint_left.mp hdisj_star (Finset.mem_of_mem_erase ha) (h ▸ Finset.mem_of_mem_erase hb))).resolve_left
            (hex a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)),
            fun _ h => Finset.disjoint_left.mp hdisjXV hu0X (hVstar_sub h)⟩
      · have : Nonempty (Fin N) := ⟨u0⟩
        obtain ⟨vstar, hv_no, _⟩ := star_center_of_no_matching' hdisj_star hno_C1_m2
        exact ⟨vstar, fun a ha b hb => (hS_cov a (hUS (hUstar_sub (Finset.mem_of_mem_erase ha)))
          b (hVS (hVstar_sub (Finset.mem_of_mem_erase hb)))
          (fun h => Finset.disjoint_left.mp hdisj_star (Finset.mem_of_mem_erase ha) (h ▸ Finset.mem_of_mem_erase hb))).resolve_left
          (hv_no a ha b hb), fun h => absurd h hVk⟩
    obtain ⟨vstar, hUV_C2, hvstar_notVk⟩ := hex_vstar
    let U0 := Ustar.erase vstar
    let V0 := Vstar.erase vstar
    have hV0_ge_k : k ≤ V0.card := by
      dsimp only [V0]
      by_cases hVk : Vstar.card = k
      · rw [Finset.erase_eq_of_notMem (hvstar_notVk hVk)]; omega
      · have := Finset.pred_card_le_card_erase (a := vstar) (s := Vstar); omega
    have hU0_ge3 : 3 ≤ U0.card := by
      dsimp only [U0]; have := Finset.pred_card_le_card_erase (a := vstar) (s := Ustar); omega
    have hU0_C1 : ∀ a1 ∈ U0, ∀ a2 ∈ U0, a1 ≠ a2 → C1.Adj a1 a2 := fun a1 ha1 a2 ha2 ha12 => by
      obtain ⟨b1, hb1, b2, hb2, hb12⟩ := exists_two_mem (by omega : 2 ≤ V0.card)
      exact hC1_of_two_C2 a1 (Finset.mem_of_mem_erase ha1) a2 (Finset.mem_of_mem_erase ha2) ha12
        b1 (Finset.mem_of_mem_erase hb1) b2 (Finset.mem_of_mem_erase hb2) hb12 (hUV_C2 a1 ha1 b1 hb1) (hUV_C2 a2 ha2 b2 hb2)
    have hV0_C1 : ∀ b1 ∈ V0, ∀ b2 ∈ V0, b1 ≠ b2 → C1.Adj b1 b2 := fun b1 hb1 b2 hb2 hb12 =>
      hVstar_cl b1 (Finset.mem_of_mem_erase hb1) b2 (Finset.mem_of_mem_erase hb2) hb12
    -- Dispatch: `k + 1 <= U0.card` (straight `lemma_2_2`!) vs `U0.card <= k` (`padded_lemma_2_2` with sorted-`P`!)
    by_cases hU0_k1 : k + 1 ≤ U0.card
    · obtain ⟨c, _, C1s, C2s, hd, hun, hc1, hc2, hcl1, hcl2, hcr⟩ :=
        lemma_2_2 (R := C2) (B := C1) (by omega) ((Finset.erase_subset _ _).trans (hUstar_sub.trans hUS))
          ((Finset.erase_subset _ _).trans (hVstar_sub.trans hVS))
          (hdisj_star.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
          hU0_k1 hV0_ge_k (fun u hu v hv hne => (hS_cov u hu v hv hne).symm)
          (fun u _ v _ ⟨h1, h2⟩ => hdisjC u v ⟨h2, h1⟩) hnoC2 hnoC1 hU0_C1 hV0_C1 hUV_C2 (by omega)
      have hC1S : C1s ⊆ S := fun w hw => Finset.mem_of_mem_erase (hun ▸ Finset.mem_union_left _ hw)
      have hC2S : C2s ⊆ S := fun w hw => Finset.mem_of_mem_erase (hun ▸ Finset.mem_union_right _ hw)
      have hsum : S.card ≤ C1s.card + C2s.card + 2 := by
        have h1 : (C1s ∪ C2s).card = C1s.card + C2s.card := Finset.card_union_of_disjoint hd
        have h2 := Finset.pred_card_le_card_erase (a := c) (s := S)
        rw [hun] at h1; omega
      exact ⟨C1s, C2s, hC1S, hC2S, hd, hsum, hc1, hc2, Or.inr ⟨hcl1, hcl2, hcr⟩⟩
    · -- `U0.card <= k`: construct `Ufull, Vfull, Acl, Bcl` and sorted `P` for `padded_lemma_2_2`!
      have hU0_le : U0.card ≤ k := by omega
      have hcl_pkg : ∃ Ufull Vfull : Finset (Fin N),
          Ufull ⊆ S ∧ Vfull ⊆ S ∧ Disjoint Ufull Vfull ∧ U0 ⊆ Ufull ∧ V0 ⊆ Vfull ∧
          (Ufull \ U0).card + (Vfull \ V0).card ≤ 1 ∧
          (∀ u ∈ Vfull, ∀ v ∈ Vfull, u ≠ v → C1.Adj u v) ∧
          (Ufull = U0 ∨ ∀ u ∈ Ufull, ∀ v ∈ Ufull, u ≠ v → C1.Adj u v) ∧
          ∃ Acl Bcl : Finset (Fin N), Disjoint Acl Bcl ∧ U0 ⊆ Acl ∧ V0 ⊆ Bcl ∧
            Disjoint (Acl \ Ufull) (S \ (Ufull ∪ Vfull)) ∧ Disjoint (Bcl \ Vfull) (S \ (Ufull ∪ Vfull)) ∧
            2 * k - 1 ≤ Acl.card + Bcl.card ∧
            (∀ u ∈ Acl, ∀ v ∈ Acl, u ≠ v → C1.Adj u v) ∧ (∀ u ∈ Bcl, ∀ v ∈ Bcl, u ≠ v → C1.Adj u v) := by
        by_cases hvU : vstar ∈ Ustar
        · have hv_notV : vstar ∉ Vstar := fun h => Finset.disjoint_left.mp hdisj_star hvU h
          have hV0_eq : V0 = Vstar := Finset.erase_eq_of_notMem hv_notV
          by_cases hv_C2 : ∃ b1 ∈ Vstar, C2.Adj vstar b1
          · -- `vstar` is `100%` `C1` to `U0` → `Ustar` is a `C1`-clique!
            obtain ⟨b1, hb1, hv_b1⟩ := hv_C2
            have hUstar_C1 : ∀ u ∈ Ustar, ∀ v ∈ Ustar, u ≠ v → C1.Adj u v := fun u hu v hv huv => by
              by_cases hu' : u = vstar
              · subst hu'
                have hv0 : v ∈ U0 := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
                obtain ⟨b2, hb2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb1]; omega : 0 < (Vstar.erase b1).card)
                exact hC1_of_two_C2 u hu v hv huv b1 hb1 b2 (Finset.mem_of_mem_erase hb2) (Finset.mem_erase.mp hb2).1.symm
                  hv_b1 (hUV_C2 v hv0 b2 (Finset.mem_erase.mpr ⟨fun h => hv_notV (h ▸ Finset.mem_of_mem_erase hb2), Finset.mem_of_mem_erase hb2⟩))
              · by_cases hv' : v = vstar
                · subst hv'
                  have hu0' : u ∈ U0 := Finset.mem_erase.mpr ⟨hu', hu⟩
                  obtain ⟨b2, hb2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb1]; omega : 0 < (Vstar.erase b1).card)
                  exact (hC1_of_two_C2 v hv u hu huv.symm b1 hb1 b2 (Finset.mem_of_mem_erase hb2) (Finset.mem_erase.mp hb2).1.symm
                    hv_b1 (hUV_C2 u hu0' b2 (Finset.mem_erase.mpr ⟨fun h => hv_notV (h ▸ Finset.mem_of_mem_erase hb2), Finset.mem_of_mem_erase hb2⟩))).symm
                · exact hU0_C1 u (Finset.mem_erase.mpr ⟨hu', hu⟩) v (Finset.mem_erase.mpr ⟨hv', hv⟩) huv
            have hu0_notU : u0 ∉ Ustar := fun h => Finset.disjoint_left.mp hdisjXU hu0X (hUstar_sub h)
            refine ⟨Ustar, Vstar, hUstar_sub.trans hUS, hVstar_sub.trans hVS, hdisj_star,
              Finset.erase_subset _ _, by rw [hV0_eq], ?_, hVstar_cl, Or.inr hUstar_C1,
              insert u0 Ustar, Vstar, Finset.disjoint_insert_left.mpr ⟨fun h => Finset.disjoint_left.mp hdisjXV hu0X (hVstar_sub h), hdisj_star⟩,
              (Finset.erase_subset _ _).trans (Finset.subset_insert _ _), by rw [hV0_eq], ?_, ?_, ?_, ?_, hVstar_cl⟩
            · rw [hV0_eq, Finset.sdiff_self, Finset.card_empty, add_zero, Finset.card_sdiff_of_subset (Finset.erase_subset _ _),
                  Finset.card_erase_of_mem hvU]; omega
            · refine Finset.disjoint_left.mpr (fun w hw1 hw2 => ?_)
              have hwu0 : w = u0 := (Finset.mem_insert.mp (Finset.mem_sdiff.mp hw1).1).resolve_right (Finset.mem_sdiff.mp hw1).2
              exact Finset.disjoint_left.mp hdisjSX (Finset.mem_sdiff.mp hw2).1 (hwu0 ▸ hu0X)
            · rw [Finset.sdiff_self]; exact Finset.disjoint_empty_left _
            · rw [Finset.card_insert_of_notMem hu0_notU]; omega
            · intro u hu v hv huv
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · rcases Finset.mem_insert.mp hv with rfl | hv'; · exact absurd rfl huv
                · exact hu0_U_all v (hUstar_sub hv')
              · rcases Finset.mem_insert.mp hv with rfl | hv'
                · exact (hu0_U_all u (hUstar_sub hu')).symm
                · exact hUstar_C1 u hu' v hv' huv
          · -- `vstar` is `100%` `C1` to `Vstar` → `Vfull := insert vstar Vstar` is a `C1`-clique!
            push Not at hv_C2
            have hv_C1_V : ∀ b ∈ Vstar, C1.Adj vstar b := fun b hb =>
              (hS_cov vstar (hUS (hUstar_sub hvU)) b (hVS (hVstar_sub hb)) (fun h => hv_notV (h ▸ hb))).resolve_right (hv_C2 b hb)
            have hVf_cl : ∀ u ∈ insert vstar Vstar, ∀ v ∈ insert vstar Vstar, u ≠ v → C1.Adj u v := fun u hu v hv huv => by
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · rcases Finset.mem_insert.mp hv with rfl | hv'; · exact absurd rfl huv
                · exact hv_C1_V v hv'
              · rcases Finset.mem_insert.mp hv with rfl | hv'
                · exact (hv_C1_V u hu').symm
                · exact hVstar_cl u hu' v hv' huv
            have hdisj_U0_Vf : Disjoint U0 (insert vstar Vstar) := Finset.disjoint_insert_right.mpr
              ⟨fun h => (Finset.mem_erase.mp h).1 rfl, hdisj_star.mono_left (Finset.erase_subset _ _)⟩
            have hu0_notU0 : u0 ∉ U0 := fun h => Finset.disjoint_left.mp hdisjXU hu0X (hUstar_sub (Finset.mem_of_mem_erase h))
            refine ⟨U0, insert vstar Vstar, (Finset.erase_subset _ _).trans (hUstar_sub.trans hUS),
              Finset.insert_subset_iff.mpr ⟨hUS (hUstar_sub hvU), hVstar_sub.trans hVS⟩, hdisj_U0_Vf,
              Finset.Subset.refl _, hV0_eq ▸ Finset.subset_insert _ _, ?_, hVf_cl, Or.inl rfl,
              insert u0 U0, insert vstar Vstar, Finset.disjoint_insert_left.mpr ⟨fun h => by
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact Finset.disjoint_left.mp hdisjXU hu0X (h1 ▸ hUstar_sub hvU)
                · exact Finset.disjoint_left.mp hdisjXV hu0X (hVstar_sub h2), hdisj_U0_Vf⟩,
              Finset.subset_insert _ _, hV0_eq ▸ Finset.subset_insert _ _, ?_, ?_, ?_, ?_, hVf_cl⟩
            · rw [Finset.sdiff_self, Finset.card_empty, zero_add, hV0_eq,
                  Finset.card_sdiff_of_subset (Finset.subset_insert _ _), Finset.card_insert_of_notMem hv_notV]; omega
            · refine Finset.disjoint_left.mpr (fun w hw1 hw2 => ?_)
              have hwu0 : w = u0 := (Finset.mem_insert.mp (Finset.mem_sdiff.mp hw1).1).resolve_right (Finset.mem_sdiff.mp hw1).2
              exact Finset.disjoint_left.mp hdisjSX (Finset.mem_sdiff.mp hw2).1 (hwu0 ▸ hu0X)
            · rw [Finset.sdiff_self]; exact Finset.disjoint_empty_left _
            · rw [Finset.card_insert_of_notMem hu0_notU0, Finset.card_insert_of_notMem hv_notV, Finset.card_erase_of_mem hvU]; omega
            · intro u hu v hv huv
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · rcases Finset.mem_insert.mp hv with rfl | hv'; · exact absurd rfl huv
                · exact hu0_U_all v (hUstar_sub (Finset.mem_of_mem_erase hv'))
              · rcases Finset.mem_insert.mp hv with rfl | hv'
                · exact (hu0_U_all u (hUstar_sub (Finset.mem_of_mem_erase hu'))).symm
                · exact hU0_C1 u hu' v hv' huv
        · -- `vstar ∉ Ustar`, so `U0 = Ustar`, `Ufull := U0`, `Vfull := Vstar`!
          have hU0_eq : U0 = Ustar := Finset.erase_eq_of_notMem hvU
          have hu0_notU0 : u0 ∉ U0 := fun h => Finset.disjoint_left.mp hdisjXU hu0X (hUstar_sub (Finset.mem_of_mem_erase h))
          refine ⟨U0, Vstar, (Finset.erase_subset _ _).trans (hUstar_sub.trans hUS), hVstar_sub.trans hVS,
            hdisj_star.mono_left (Finset.erase_subset _ _), Finset.Subset.refl _, Finset.erase_subset _ _, ?_,
            hVstar_cl, Or.inl rfl, insert u0 U0, Vstar,
            Finset.disjoint_insert_left.mpr ⟨fun h => Finset.disjoint_left.mp hdisjXV hu0X (hVstar_sub h), hdisj_star.mono_left (Finset.erase_subset _ _)⟩,
            Finset.subset_insert _ _, Finset.erase_subset _ _, ?_, ?_, ?_, ?_, hVstar_cl⟩
          · rw [Finset.sdiff_self, Finset.card_empty, zero_add, Finset.card_sdiff_of_subset (Finset.erase_subset _ _)]
            have := Finset.pred_card_le_card_erase (a := vstar) (s := Vstar); omega
          · refine Finset.disjoint_left.mpr (fun w hw1 hw2 => ?_)
            have hwu0 : w = u0 := (Finset.mem_insert.mp (Finset.mem_sdiff.mp hw1).1).resolve_right (Finset.mem_sdiff.mp hw1).2
            exact Finset.disjoint_left.mp hdisjSX (Finset.mem_sdiff.mp hw2).1 (hwu0 ▸ hu0X)
          · rw [Finset.sdiff_self]; exact Finset.disjoint_empty_left _
          · rw [Finset.card_insert_of_notMem hu0_notU0, hU0_eq]; omega
          · intro u hu v hv huv
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · rcases Finset.mem_insert.mp hv with rfl | hv'; · exact absurd rfl huv
              · exact hu0_U_all v (hUstar_sub (Finset.mem_of_mem_erase hv'))
            · rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact (hu0_U_all u (hUstar_sub (Finset.mem_of_mem_erase hu'))).symm
              · exact hU0_C1 u hu' v hv' huv
      obtain ⟨Ufull, Vfull, hUfS, hVfS, hdisj_f, hU0f, hV0f, hdiff1, hVf_cl, hUf_cl,
              Acl, Bcl, hdisj_cl, hU0cl, hV0cl, hcl_d1, hcl_d2, hcl_sum, hAcl_cl, hBcl_cl⟩ := hcl_pkg
      -- Build sorted padding `P := insert u0 P0` of size `t = k + 1 - U0.card`!
      let t := k + 1 - U0.card
      have ht_ge1 : 1 ≤ t := by omega
      have ht_le : t ≤ k + 1 - (U.card - lU - 1) := by
        have hU0e : Ustar.card - 1 ≤ U0.card := Finset.pred_card_le_card_erase (a := vstar) (s := Ustar)
        omega
      have hVstar_le_V : Vstar.card ≤ V.card := Finset.card_le_card hVstar_sub
      have hfb := hfb_ar Vstar.card hVstar_card hVstar_le_V t ht_ge1 ht_le
      have hV0_ge_b0 : (if Vstar.card = k then k else Vstar.card - 1) ≤ V0.card := by
        dsimp only [V0]
        split_ifs with hVk
        · rw [Finset.erase_eq_of_notMem (hvstar_notVk hVk)]; omega
        · have := Finset.pred_card_le_card_erase (a := vstar) (s := Vstar); omega
      let w_miss : Fin N → ℕ := fun x => (Vstar.filter (fun v => ¬ C2.Adj x v)).card
      have hmiss_sum_X : ∑ x ∈ X.erase u0, w_miss x ≤ (k - 1) * lV + hV_u0 - (k - 1) * (V.card - Vstar.card) := by
        have h1 : ∑ x ∈ X, w_miss x + (X.card - 1) * (V.card - Vstar.card) ≤ (X.card - 1) * lV + hV_u0 := hdcV.2
        rw [hXcard] at h1
        have hle : ∑ x ∈ X.erase u0, w_miss x ≤ ∑ x ∈ X, w_miss x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
        omega
      have hmiss_le_lV : ∀ x ∈ X, w_miss x ≤ lV := fun x hx => by
        dsimp only [w_miss]
        have hpart : (V.filter (C2.Adj x)).card + (V.filter (fun v => ¬ C2.Adj x v)).card = V.card := by
          have hd : Disjoint (V.filter (C2.Adj x)) (V.filter (fun v => ¬ C2.Adj x v)) :=
            Finset.disjoint_left.mpr (fun a h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
          rw [← Finset.card_union_of_disjoint hd]
          congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun h => by rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact ha,
                 fun ha => by by_cases hp : C2.Adj x a; exact Or.inl ⟨ha, hp⟩; exact Or.inr ⟨ha, hp⟩⟩
        have hsub : Vstar.filter (fun v => ¬ C2.Adj x v) ⊆ V.filter (fun v => ¬ C2.Adj x v) :=
          Finset.filter_subset_filter _ hVstar_sub
        have h1 := Finset.card_le_card hsub; have h2 := hX_V x hx; omega
      have hV0_deg_of_miss : ∀ x : Fin N, V0.card - w_miss x ≤ (V0.filter (C2.Adj x)).card := fun x => by
        dsimp only [w_miss]
        have hsub : V0 ⊆ V0.filter (C2.Adj x) ∪ Vstar.filter (fun v => ¬ C2.Adj x v) := fun v hv => by
          by_cases h : C2.Adj x v
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv, h⟩)
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
      have hV0_comm_of_miss : ∀ x y : Fin N, V0.card - w_miss x - w_miss y ≤
          (V0.filter (fun b => C2.Adj x b ∧ C2.Adj y b)).card := fun x y => by
        dsimp only [w_miss]
        have hsub : V0 ⊆ V0.filter (fun b => C2.Adj x b ∧ C2.Adj y b) ∪
            Vstar.filter (fun v => ¬ C2.Adj x v) ∪ Vstar.filter (fun v => ¬ C2.Adj y v) := fun v hv => by
          by_cases hx : C2.Adj x v
          · by_cases hy : C2.Adj y v
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hx, hy⟩))
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv, hy⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv, hx⟩))
        have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        omega
      have hu0_wmiss : w_miss u0 ≤ hV_u0 := by
        dsimp only [w_miss]
        have hpart : (V.filter (C2.Adj u0)).card + (V.filter (fun v => ¬ C2.Adj u0 v)).card = V.card := by
          have hd : Disjoint (V.filter (C2.Adj u0)) (V.filter (fun v => ¬ C2.Adj u0 v)) :=
            Finset.disjoint_left.mpr (fun a h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
          rw [← Finset.card_union_of_disjoint hd]
          congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun h => by rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact ha,
                 fun ha => by by_cases hp : C2.Adj u0 a; exact Or.inl ⟨ha, hp⟩; exact Or.inr ⟨ha, hp⟩⟩
        have hsub := Finset.card_le_card (Finset.filter_subset_filter (fun v => ¬ C2.Adj u0 v) hVstar_sub)
        omega
      -- Choose `P` and apply `padded_lemma_2_2`!
      have hex_P : ∃ P : Finset (Fin N), Disjoint P S ∧ P.card = t ∧
          (∀ x ∈ P, t + 3 ≤ (V0.filter (C2.Adj x)).card) ∧
          ((∀ x ∈ P, ∀ y ∈ P, x ≠ y → t + 2 ≤ (V0.filter (fun b => C2.Adj x b ∧ C2.Adj y b)).card) ∨
           (t ≤ 3 ∧ ∃ z0 ∈ P, ∀ x ∈ P, x ≠ z0 → t + 2 ≤ (V0.filter (fun b => C2.Adj z0 b ∧ C2.Adj x b)).card)) := by
        rcases hfb with ⟨ht1, hdeg4⟩ | ⟨ht2, hd_hi, hd_u0, hc_u0, hopt⟩
        · refine ⟨{u0}, (hdisjSX.mono_right (Finset.singleton_subset_iff.mpr hu0X)).symm, by rw [Finset.card_singleton, ht1],
            fun x hx => by rw [Finset.mem_singleton.mp hx]; have := hV0_deg_of_miss u0; omega,
            Or.inl (fun x hx y hy hxy => absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy)⟩
        · obtain ⟨f, hf_inj, hf_mem, hf_mono⟩ := exists_sorted_finset (X.erase u0) w_miss
          have her_card : (X.erase u0).card = k - 1 := by rw [Finset.card_erase_of_mem hu0X, hXcard]
          have ht_le_k1 : t - 1 ≤ (X.erase u0).card := by omega
          let P0 := (Finset.univ.filter (fun i : Fin (X.erase u0).card => i.val < t - 1)).image f
          let P := insert u0 P0
          have hP0_sub : P0 ⊆ X.erase u0 := Finset.image_subset_iff.mpr (fun i _ => hf_mem i)
          have hu0_notP0 : u0 ∉ P0 := fun h => (Finset.mem_erase.mp (hP0_sub h)).1 rfl
          have hP0_card : P0.card = t - 1 := by
            rw [Finset.card_image_of_injective _ hf_inj]
            exact card_fin_lt ht_le_k1
          have hP_card : P.card = t := by rw [Finset.card_insert_of_notMem hu0_notP0, hP0_card]; omega
          have hP_sub_X : P ⊆ X := Finset.insert_subset_iff.mpr ⟨hu0X, hP0_sub.trans (Finset.erase_subset _ _)⟩
          -- Markov bound helper: for any `idx : Fin (X.erase u0).card`, `((k - 1) - idx.val) * w_miss (f idx) <= E`!
          have hmarkov : ∀ idx : Fin (X.erase u0).card,
              (k - 1 - idx.val) * w_miss (f idx) ≤ (k - 1) * lV + hV_u0 - (k - 1) * (V.card - Vstar.card) := fun idx => by
            let Tail := Finset.univ.filter (fun j : Fin (X.erase u0).card => idx.val ≤ j.val)
            have hTail_card : Tail.card = k - 1 - idx.val := by
              have hcomp : (Finset.univ.filter (fun j : Fin (X.erase u0).card => j.val < idx.val)).card = idx.val :=
                card_fin_lt idx.isLt.le
              have hd : Disjoint Tail (Finset.univ.filter (fun j : Fin (X.erase u0).card => j.val < idx.val)) :=
                Finset.disjoint_left.mpr (fun j h1 h2 => by
                  have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
              have hun : Tail ∪ Finset.univ.filter (fun j : Fin (X.erase u0).card => j.val < idx.val) = Finset.univ := by
                ext j; simp only [Tail, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun _ => trivial, fun _ => le_or_gt idx.val j.val⟩
              have hsum := Finset.card_union_of_disjoint hd
              rw [hun, Finset.card_fin, hcomp] at hsum; omega
            have hTimg_sub : Tail.image f ⊆ X.erase u0 := Finset.image_subset_iff.mpr (fun j _ => hf_mem j)
            calc (k - 1 - idx.val) * w_miss (f idx)
                = Tail.card * w_miss (f idx) := by rw [hTail_card]
              _ = ∑ _j ∈ Tail, w_miss (f idx) := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ j ∈ Tail, w_miss (f j) := Finset.sum_le_sum (fun j hj => hf_mono idx j (Finset.mem_filter.mp hj).2)
              _ = ∑ x ∈ Tail.image f, w_miss x := (Finset.sum_image (fun a _ b _ h => hf_inj h)).symm
              _ ≤ ∑ x ∈ X.erase u0, w_miss x := Finset.sum_le_sum_of_subset_of_nonneg hTimg_sub (fun _ _ _ => Nat.zero_le _)
              _ ≤ (k - 1) * lV + hV_u0 - (k - 1) * (V.card - Vstar.card) := hmiss_sum_X
          have hw_hi : ∀ i : Fin (X.erase u0).card, i.val < t - 1 →
              w_miss (f i) ≤ min lV (((k - 1) * lV + hV_u0 - (k - 1) * (V.card - Vstar.card)) / (k - t + 1)) := fun i hi => by
            refine le_min (hmiss_le_lV _ (Finset.mem_of_mem_erase (hf_mem i))) ?_
            have hm := hmarkov ⟨t - 2, by omega⟩
            have hle_i : w_miss (f i) ≤ w_miss (f ⟨t - 2, by omega⟩) := hf_mono i ⟨t - 2, by omega⟩ (show i.val ≤ t - 2 by omega)
            rw [show k - 1 - (t - 2) = k - t + 1 by omega] at hm
            exact hle_i.trans (Nat.le_div_iff_mul_le (by omega : 0 < k - t + 1) |>.mpr (by rw [mul_comm]; exact hm))
          have hw_2 : ∀ i : Fin (X.erase u0).card, i.val + 1 < t - 1 →
              w_miss (f i) ≤ min lV (((k - 1) * lV + hV_u0 - (k - 1) * (V.card - Vstar.card)) / (k - t + 2)) := fun i hi => by
            refine le_min (hmiss_le_lV _ (Finset.mem_of_mem_erase (hf_mem i))) ?_
            have hm := hmarkov ⟨t - 3, by omega⟩
            have hle_i : w_miss (f i) ≤ w_miss (f ⟨t - 3, by omega⟩) := hf_mono i ⟨t - 3, by omega⟩ (show i.val ≤ t - 3 by omega)
            rw [show k - 1 - (t - 3) = k - t + 2 by omega] at hm
            exact hle_i.trans (Nat.le_div_iff_mul_le (by omega : 0 < k - t + 2) |>.mpr (by rw [mul_comm]; exact hm))
          refine ⟨P, (hdisjSX.mono_right hP_sub_X).symm, hP_card, fun x hx => ?_, ?_⟩
          · rcases Finset.mem_insert.mp hx with hxu | hx0
            · rw [hxu]; have := hV0_deg_of_miss u0; omega
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx0
              have := hw_hi i (Finset.mem_filter.mp hi).2; have := hV0_deg_of_miss (f i); omega
          · rcases hopt with ht3 | hcomm_2
            · refine Or.inr ⟨ht3, u0, Finset.mem_insert_self _ _, fun x hx hxu0 => ?_⟩
              have hx0 : x ∈ P0 := (Finset.mem_insert.mp hx).resolve_left hxu0
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx0
              have := hw_hi i (Finset.mem_filter.mp hi).2; have := hV0_comm_of_miss u0 (f i); omega
            · refine Or.inl (fun x hx y hy hxy => ?_)
              rcases Finset.mem_insert.mp hx with hxu | hx0
              · rw [hxu]
                have hy0 : y ∈ P0 := (Finset.mem_insert.mp hy).resolve_left (by rw [← hxu]; exact hxy.symm)
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy0
                have := hw_hi j (Finset.mem_filter.mp hj).2; have := hV0_comm_of_miss u0 (f j); omega
              · rcases Finset.mem_insert.mp hy with hyu | hy0
                · rw [hyu]
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx0
                  have := hw_hi i (Finset.mem_filter.mp hi).2; have := hV0_comm_of_miss (f i) u0; omega
                · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx0
                  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy0
                  have hij_ne : i.val ≠ j.val := fun h => hxy (congrArg f (Fin.ext h))
                  have hci := hV0_comm_of_miss (f i) (f j)
                  by_cases hij : i.val < j.val
                  · have h1 := hw_2 i (by have := (Finset.mem_filter.mp hj).2; omega)
                    have h2 := hw_hi j (Finset.mem_filter.mp hj).2; omega
                  · have h1 := hw_2 j (by have := (Finset.mem_filter.mp hi).2; omega)
                    have h2 := hw_hi i (Finset.mem_filter.mp hi).2; omega
      obtain ⟨P, hP_disj, hP_card, hP_deg, hP_comm⟩ := hex_P
      obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        padded_lemma_2_2 (R := C1) (B := C2) (by omega) hnoC1 hnoC2 hS_cov hdisjC hSge hUfS hVfS hdisj_f
          hU0f hV0f hdiff1 (Or.inr ⟨Acl, Bcl, hdisj_cl, hU0cl, hV0cl, hcl_d1, hcl_d2, hcl_sum, hAcl_cl, hBcl_cl⟩)
          hU0_ge3 hU0_le hV0_ge_k hUV_C2 (Or.inr hVf_cl) hUf_cl hP_disj hP_card
          (by rw [hP_card]; exact hP_deg) (by rw [hP_card]; exact hP_comm)
      exact ⟨V1, V2, h1, h2, h3, by omega, h5, h6, Or.inr ⟨h7, h8, h9⟩⟩

end Thm22aEngines

/- === Bundled from Thm2_2a_Wout.lean === -/

namespace Thm22aWout

open SimpleGraph Finset Thm2Common HopSpanning Thm2Thm41A Thm22aCore
open scoped Classical

private lemma walk_support_getElem {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {i : ℕ} (hi : i ≤ p.length) :
    p.support[i]'(by rw [p.length_support]; omega) = p.getVert i := by
  induction p generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0; rfl
  | cons h p ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (by simp only [SimpleGraph.Walk.length_cons] at hi; omega)

private lemma walk_of_isChain {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (hne : l ≠ []) (u v : V),
      l.IsChain G.Adj → l.head hne = u → l.getLast hne = v →
      ∃ p : G.Walk u v, p.support = l
  | [], hne, _, _, _, _, _ => absurd rfl hne
  | [a], _, u, v, _, hhd, hlast => by
    have hu : a = u := hhd
    have hv : a = v := hlast
    subst hu; subst hv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | a :: b :: t, _, u, v, hch, hhd, hlast => by
    have hu : a = u := hhd; subst hu
    have hab : G.Adj a b := List.IsChain.rel hch
    have hch_t : (b :: t).IsChain G.Adj := List.IsChain.tail hch
    have hlast_t : (b :: t).getLast (List.cons_ne_nil _ _) = v := by
      simpa only [List.getLast_cons (List.cons_ne_nil b t)] using hlast
    obtain ⟨qt, hqt⟩ := walk_of_isChain (b :: t) (List.cons_ne_nil _ _) b v hch_t rfl hlast_t
    exact ⟨SimpleGraph.Walk.cons hab qt, by simp [hqt]⟩

private lemma walk_getVert_reverse {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (j : ℕ) (hj : j ≤ p.length) :
    p.reverse.getVert j = p.getVert (p.length - j) := by
  have hlen_rev : p.reverse.length = p.length := SimpleGraph.Walk.length_reverse p
  rw [← walk_support_getElem p.reverse (by omega), ← walk_support_getElem p (by omega)]
  have hsup : p.reverse.support = p.support.reverse := SimpleGraph.Walk.support_reverse p
  have hlen_s : p.support.length = p.length + 1 := p.length_support
  have h1 : p.reverse.support[j]'(by rw [p.reverse.length_support]; omega) =
      p.support.reverse[j]'(by rw [List.length_reverse, hlen_s]; omega) := by
    simp only [hsup]
  rw [h1, List.getElem_reverse]
  congr 1; omega

/- ### 1. Shared `W_out` Closure From `A_ext_star` `C2`-Clique -/

set_option maxHeartbeats 1200000 in
private lemma wout_close_from_clique {N k loss_b : ℕ} (hk13 : 13 ≤ k)
    {C1 C2 : SimpleGraph (Fin N)}
    (hnoC1 : ¬ (cycleGraph (2 * k + 1) ⊑ C1)) (hnoC2 : ¬ (cycleGraph (2 * k + 1) ⊑ C2))
    {S A_ext B_ext X_base X_good : Finset (Fin N)}
    (hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C1.Adj u v ∨ C2.Adj u v)
    (hdisjC : ∀ u v, ¬ (C1.Adj u v ∧ C2.Adj u v))
    (hSge : 2 * k + 3 ≤ S.card)
    (hA_S : A_ext ⊆ S) (hB_S : B_ext ⊆ S) (hdisjAB : Disjoint A_ext B_ext)
    (hdisjSX : Disjoint S X_base) (hB_card : B_ext.card = k)
    (hXb_ge2 : 2 ≤ X_base.card) (hXg_sub : X_good ⊆ X_base) (hXg_ge : k - 3 ≤ X_good.card)
    (hXg_B : ∀ x ∈ X_good, ∀ b ∈ B_ext, C2.Adj x b)
    (hXb_A : ∀ x ∈ X_base, A_ext.card - loss_b ≤ (A_ext.filter (C1.Adj x)).card)
    (hAstar_cl : let Astar := A_ext.filter (fun a => 2 ≤ (X_base.filter (C1.Adj a)).card)
      ∀ u ∈ Astar, ∀ v ∈ Astar, u ≠ v → C2.Adj u v)
    (hAstar_ge : k + 2 ≤ A_ext.card - (X_base.card * loss_b) / (X_base.card - 1))
    (hpad_ar : 6 + loss_b + (X_base.card * loss_b) / (X_base.card - 1) ≤ A_ext.card) :
    CleanBip2 k C1 C2 S := by
  let Astar := A_ext.filter (fun a => 2 ≤ (X_base.filter (C1.Adj a)).card)
  have hAstar_sub : Astar ⊆ A_ext := Finset.filter_subset _ _
  have hdisj_star : Disjoint Astar B_ext := hdisjAB.mono_left hAstar_sub
  have hdisjXB : Disjoint X_base B_ext := (hdisjSX.mono_left hB_S).symm
  have hdisjXA : Disjoint X_base A_ext := (hdisjSX.mono_left hA_S).symm
  obtain ⟨x0_b, hx0_b⟩ := Finset.card_pos.mp (by omega : 0 < X_base.card)
  have hdcA := double_count_star hx0_b hXb_ge2 (hXb_A x0_b hx0_b) hXb_A
  have hdcA_sum : ∑ x ∈ X_base, (Astar.filter (fun a => ¬ C1.Adj x a)).card +
      (X_base.card - 1) * (A_ext.card - Astar.card) ≤ X_base.card * loss_b := by
    have h1 : ∑ x ∈ X_base, (Astar.filter (fun a => ¬ C1.Adj x a)).card +
        (X_base.card - 1) * (A_ext.card - Astar.card) ≤ (X_base.card - 1) * loss_b + loss_b := hdcA.2
    have h2 : (X_base.card - 1) * loss_b + loss_b = X_base.card * loss_b := by
      calc (X_base.card - 1) * loss_b + loss_b
          = (X_base.card - 1) * loss_b + 1 * loss_b := by rw [one_mul]
        _ = (X_base.card - 1 + 1) * loss_b := (add_mul _ _ _).symm
        _ = X_base.card * loss_b := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hrout_le : A_ext.card - Astar.card ≤ (X_base.card * loss_b) / (X_base.card - 1) := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < X_base.card - 1)).mpr ?_
    rw [mul_comm]; omega
  have hAstar_card : k + 2 ≤ Astar.card := by
    have := Finset.card_le_card hAstar_sub; omega
  -- No 2 vertex-disjoint `C2`-edges between `Astar` and `B_ext` (via `bip_alt_list` + `clique_path_list`)!
  have hno_C2_m2 : ∀ a1 ∈ Astar, ∀ a2 ∈ Astar, ∀ b1 ∈ B_ext, ∀ b2 ∈ B_ext,
      a1 ≠ a2 → b1 ≠ b2 → C2.Adj a1 b1 → C2.Adj a2 b2 → False := by
    intro a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha12 hb12 h1 h2
    obtain ⟨xg0, hxg0⟩ := Finset.card_pos.mp (by omega : 0 < X_good.card)
    have hb1_er : b1 ∈ B_ext.erase b2 := Finset.mem_erase.mpr ⟨hb12, hb1⟩
    have hBer_card : k - 3 ≤ (B_ext.erase b2).card := by rw [Finset.card_erase_of_mem hb2, hB_card]; omega
    obtain ⟨l_alt, hl_len, hl_nd, hl_sub, hl_ch, hl_ne, hl_hd, hl_last⟩ :=
      bip_alt_list (hdisjXB.symm.mono (Finset.erase_subset _ _) hXg_sub)
        (fun b hb x hx => (hXg_B x hx b (Finset.mem_of_mem_erase hb)).symm)
        hb1_er hxg0 (by omega : 1 ≤ k - 3) hBer_card hXg_ge
    obtain ⟨lA, hlA_len, hlA_nd, hlA_sub, hlA_ch, hlA_ne, hlA_hd, hlA_last⟩ :=
      clique_path_list hAstar_cl ha2 ha1 ha12.symm (by omega : 2 ≤ 6) (by omega : 6 ≤ Astar.card)
    let cyc := l_alt ++ [b2] ++ lA
    have hb2_not_alt : b2 ∉ l_alt := fun h => by
      rcases hl_sub b2 h with hB | hXg
      · exact (Finset.mem_erase.mp hB).1 rfl
      · exact Finset.disjoint_left.mp hdisjXB (hXg_sub hXg) hb2
    have hnd1 : (l_alt ++ [b2]).Nodup := List.nodup_append.mpr
      ⟨hl_nd, List.nodup_singleton b2, fun u hu v hv heq => by
        subst heq; exact hb2_not_alt ((List.mem_singleton.mp hv) ▸ hu)⟩
    have hcyc_nd : cyc.Nodup := List.nodup_append.mpr ⟨hnd1, hlA_nd, fun u hu v hv heq => by
      subst heq; have hvA := hlA_sub _ hv
      rcases List.mem_append.mp hu with h1' | h2'
      · rcases hl_sub _ h1' with hB | hXg
        · exact Finset.disjoint_left.mp hdisj_star hvA (Finset.mem_of_mem_erase hB)
        · exact Finset.disjoint_left.mp hdisjXA (hXg_sub hXg) (hAstar_sub hvA)
      · exact Finset.disjoint_left.mp hdisj_star hvA ((List.mem_singleton.mp h2') ▸ hb2)⟩
    have hch1 : (l_alt ++ [b2]).IsChain C2.Adj :=
      isChain_append_of_ne_nil hl_ne (List.cons_ne_nil _ _) hl_ch (List.IsChain.singleton b2)
        (by rw [hl_last]; exact hXg_B xg0 hxg0 b2 hb2)
    have hcyc_ch : cyc.IsChain C2.Adj :=
      isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hlA_ne
        hch1 hlA_ch (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton, hlA_hd]; exact h2.symm)
    have hclen : cyc.length = 2 * k + 1 := by
      dsimp only [cyc]; rw [List.length_append, List.length_append, hl_len, hlA_len]
      simp only [List.length_cons, List.length_nil]; clear * - hk13; omega
    exact hnoC2 (cycle_of_list (by omega) cyc hclen hcyc_nd hcyc_ch (by
      rw [List.getLast_append_of_ne_nil _ hlA_ne, hlA_last,
          List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hl_ne _),
          List.head_append_of_ne_nil hl_ne, hl_hd]
      exact h1))
  have : Nonempty (Fin N) := ⟨x0_b⟩
  obtain ⟨vstar, hv_noC2, _⟩ := star_center_of_no_matching' hdisj_star hno_C2_m2
  let A0 := Astar.erase vstar
  let B0' := B_ext.erase vstar
  have hA0_ge : k + 1 ≤ A0.card := by
    dsimp only [A0]; have := Finset.pred_card_le_card_erase (a := vstar) (s := Astar); omega
  have hB0'_ge : k - 1 ≤ B0'.card := by
    dsimp only [B0']; have := Finset.pred_card_le_card_erase (a := vstar) (s := B_ext); omega
  have hB0'_le : B0'.card ≤ k := by
    dsimp only [B0']; exact (Finset.card_le_card (Finset.erase_subset _ _)).trans hB_card.le
  have hcross_C1 : ∀ b ∈ B0', ∀ a ∈ A0, C1.Adj b a := fun b hb a ha =>
    ((hS_cov a (hA_S (hAstar_sub (Finset.mem_of_mem_erase ha))) b (hB_S (Finset.mem_of_mem_erase hb))
      (fun h => Finset.disjoint_left.mp hdisj_star (Finset.mem_of_mem_erase ha) (h ▸ Finset.mem_of_mem_erase hb))).resolve_right
      (hv_noC2 a ha b hb)).symm
  -- Build `P ⊆ X_base` of size `t := k + 1 - B0'.card ∈ {1, 2}` from the smallest `w_miss` vertices!
  let w_miss : Fin N → ℕ := fun x => (Astar.filter (fun a => ¬ C1.Adj x a)).card
  have hw_le_loss : ∀ x ∈ X_base, w_miss x ≤ loss_b := fun x hx => by
    dsimp only [w_miss]
    have hpart : (A_ext.filter (C1.Adj x)).card + (A_ext.filter (fun a => ¬ C1.Adj x a)).card = A_ext.card := by
      have hd : Disjoint (A_ext.filter (C1.Adj x)) (A_ext.filter (fun a => ¬ C1.Adj x a)) :=
        Finset.disjoint_left.mpr (fun a h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact ha,
             fun ha => by by_cases hp : C1.Adj x a; exact Or.inl ⟨ha, hp⟩; exact Or.inr ⟨ha, hp⟩⟩
    have hsub := Finset.card_le_card (Finset.filter_subset_filter (fun a => ¬ C1.Adj x a) hAstar_sub)
    have hdeg := hXb_A x hx; omega
  have hA0_deg : ∀ x : Fin N, A0.card - w_miss x ≤ (A0.filter (C1.Adj x)).card := fun x => by
    dsimp only [w_miss]
    have hsub : A0 ⊆ A0.filter (C1.Adj x) ∪ Astar.filter (fun a => ¬ C1.Adj x a) := fun a ha => by
      by_cases h : C1.Adj x a
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase ha, h⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
  have hA0_comm : ∀ x y : Fin N, A0.card - w_miss x - w_miss y ≤
      (A0.filter (fun a => C1.Adj x a ∧ C1.Adj y a)).card := fun x y => by
    dsimp only [w_miss]
    have hsub : A0 ⊆ A0.filter (fun a => C1.Adj x a ∧ C1.Adj y a) ∪
        Astar.filter (fun a => ¬ C1.Adj x a) ∪ Astar.filter (fun a => ¬ C1.Adj y a) := fun a ha => by
      by_cases hx : C1.Adj x a
      · by_cases hy : C1.Adj y a
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hx, hy⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase ha, hy⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase ha, hx⟩))
    have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  obtain ⟨f, hf_inj, hf_mem, hf_mono⟩ := exists_sorted_finset X_base w_miss
  let i0 : Fin X_base.card := ⟨0, by omega⟩
  let i1 : Fin X_base.card := ⟨1, by omega⟩
  have hfi0_le : w_miss (f i0) ≤ loss_b := hw_le_loss _ (hf_mem i0)
  have hfi1_bound : (A_ext.card - Astar.card) + w_miss (f i1) ≤ (X_base.card * loss_b) / (X_base.card - 1) := by
    let Tail : Finset (Fin X_base.card) := Finset.univ.erase i0
    have hTail_card : Tail.card = X_base.card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hsum_t : (X_base.card - 1) * w_miss (f i1) ≤ ∑ x ∈ X_base, w_miss x := by
      calc (X_base.card - 1) * w_miss (f i1)
          = Tail.card * w_miss (f i1) := by rw [hTail_card]
        _ = ∑ _j ∈ Tail, w_miss (f i1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ j ∈ Tail, w_miss (f j) := Finset.sum_le_sum (fun j hj => hf_mono i1 j (by
            have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1
            have : j.val ≠ 0 := fun h => hne (Fin.ext h)
            exact show (1 : ℕ) ≤ j.val by omega))
        _ = ∑ x ∈ Tail.image f, w_miss x := (Finset.sum_image (fun a _ b _ h => hf_inj h)).symm
        _ ≤ ∑ x ∈ X_base, w_miss x := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr (fun j _ => hf_mem j)) (fun _ _ _ => Nat.zero_le _)
    have hdcA' : ∑ x ∈ X_base, w_miss x + (X_base.card - 1) * (A_ext.card - Astar.card) ≤ X_base.card * loss_b := hdcA_sum
    have hmul : (X_base.card - 1) * ((A_ext.card - Astar.card) + w_miss (f i1)) ≤ X_base.card * loss_b := by
      rw [mul_add]; omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < X_base.card - 1)).mpr (by rw [mul_comm]; exact hmul)
  have hfi0_le_i1 : w_miss (f i0) ≤ w_miss (f i1) := hf_mono i0 i1 (show (0 : ℕ) ≤ 1 by omega)
  have hA0_pred : Astar.card - 1 ≤ A0.card := Finset.pred_card_le_card_erase (a := vstar) (s := Astar)
  have hAstar_le : Astar.card ≤ A_ext.card := Finset.card_le_card hAstar_sub
  let t := k + 1 - B0'.card
  have hex_P : ∃ P : Finset (Fin N), Disjoint P S ∧ P.card = t ∧
      (∀ x ∈ P, t + 3 ≤ (A0.filter (C1.Adj x)).card) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → t + 2 ≤ (A0.filter (fun a => C1.Adj x a ∧ C1.Adj y a)).card) := by
    by_cases ht1 : t = 1
    · refine ⟨{f i0}, (hdisjSX.mono_right (Finset.singleton_subset_iff.mpr (hf_mem i0))).symm,
        by rw [Finset.card_singleton, ht1],
        fun x hx => by rw [Finset.mem_singleton.mp hx]; have := hA0_deg (f i0); omega,
        fun x hx y hy hxy => absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy⟩
    · have ht2 : t = 2 := by omega
      have hne01 : f i0 ≠ f i1 := fun h => by
        have := congrArg Fin.val (hf_inj h); dsimp only [i0, i1] at this; omega
      refine ⟨{f i0, f i1},
        (hdisjSX.mono_right (Finset.insert_subset_iff.mpr ⟨hf_mem i0, Finset.singleton_subset_iff.mpr (hf_mem i1)⟩)).symm,
        by rw [Finset.card_pair hne01, ht2], fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · rcases Finset.mem_insert.mp hx with h1 | h2
        · rw [h1]; have := hA0_deg (f i0); omega
        · rw [Finset.mem_singleton.mp h2]; have := hA0_deg (f i1); omega
      · rcases Finset.mem_insert.mp hx with h1 | h2
        · have hy1 : y = f i1 := Finset.mem_singleton.mp ((Finset.mem_insert.mp hy).resolve_left (by rw [← h1]; exact hxy.symm))
          rw [h1, hy1]; have := hA0_comm (f i0) (f i1); omega
        · have hx1 : x = f i1 := Finset.mem_singleton.mp h2
          have hy0 : y = f i0 := (Finset.mem_insert.mp hy).resolve_right (by intro hy1; rw [Finset.mem_singleton.mp hy1, hx1] at hxy; exact hxy rfl)
          rw [hx1, hy0]; have := hA0_comm (f i1) (f i0); omega
  obtain ⟨P, hP_disj, hP_card, hP_deg, hP_comm⟩ := hex_P
  obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    padded_lemma_2_2 (R := C2) (B := C1) (Afull := B0') (A0 := B0') (Bfull := A0) (B0 := A0)
      (by omega) hnoC2 hnoC1
      (fun u hu v hv hne => (hS_cov u hu v hv hne).symm)
      (fun u v ⟨h1', h2'⟩ => hdisjC u v ⟨h2', h1'⟩) hSge
      ((Finset.erase_subset _ _).trans hB_S) ((Finset.erase_subset _ _).trans (hAstar_sub.trans hA_S))
      (hdisj_star.symm.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
      (Finset.Subset.refl B0') (Finset.Subset.refl A0)
      (by simp only [Finset.sdiff_self, Finset.card_empty]; omega)
      (Or.inl (by omega)) (by omega) hB0'_le (by omega) hcross_C1
      (Or.inl ⟨rfl, hA0_ge⟩) (Or.inl rfl) hP_disj hP_card
      (by rw [hP_card]; exact hP_deg) (Or.inl (by rw [hP_card]; exact hP_comm))
  simp only [Finset.sdiff_self, Finset.card_empty] at h4
  exact ⟨V1, V2, h1, h2, h3, by omega, h5, h6, Or.inl ⟨h7, h8, h9⟩⟩

/- ### 1b. Isolated Clique Helpers (`wout_clique_A1`, `wout_clique_B3`) -/

private lemma wout_clique_A1 {N k lU lV hU_u0 hV_u0 h_eff : ℕ} (hk13 : 13 ≤ k)
    {C1 C2 : SimpleGraph (Fin N)} (hnoC1 : ¬ (cycleGraph (2 * k + 1) ⊑ C1))
    {S U A_ext X X' : Finset (Fin N)} {u0 : Fin N}
    (hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C1.Adj u v ∨ C2.Adj u v)
    (hUS : U ⊆ S) (hUA : U ⊆ A_ext) (hAext_S : A_ext ⊆ S) (hdisjSX : Disjoint S X)
    (hAext_card : A_ext.card = U.card + lV)
    (hu0X : u0 ∈ X) (hX'eq : X' = X.erase u0) (hX'card : X'.card = k - 1)
    (hu0_U : U.card - hU_u0 ≤ (U.filter (C1.Adj u0)).card)
    (hX_U : ∀ x ∈ X, U.card - lU ≤ (U.filter (C1.Adj x)).card)
    (hX'_Aext : ∀ x ∈ X', A_ext.card - (lU + h_eff + hV_u0) ≤ (A_ext.filter (C1.Adj x)).card)
    (hA1_hop : hopBool (k - 2) (U.card + lV - 4) (U.card + lV - lU - h_eff - hV_u0 - 4) = true)
    (hA1_comm : 2 ≤ U.card - 2 - hU_u0 - lU) :
    let Astar := A_ext.filter (fun a => 2 ≤ (X'.filter (C1.Adj a)).card)
    ∀ a1 ∈ Astar, ∀ a2 ∈ Astar, a1 ≠ a2 → C2.Adj a1 a2 := by
  intro Astar a1 ha1 a2 ha2 ha12
  have hX'sub : X' ⊆ X := hX'eq ▸ Finset.erase_subset _ _
  refine (hS_cov a1 (hAext_S (Finset.mem_filter.mp ha1).1) a2 (hAext_S (Finset.mem_filter.mp ha2).1) ha12).resolve_left (fun hC1 => hnoC1 ?_)
  obtain ⟨xa, hxa⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp ha1).2; omega : 0 < (X'.filter (C1.Adj a1)).card)
  obtain ⟨xb, hxb⟩ := Finset.card_pos.mp (by
    have := (Finset.mem_filter.mp ha2).2
    have := Finset.pred_card_le_card_erase (a := xa) (s := X'.filter (C1.Adj a2)); omega :
    0 < ((X'.filter (C1.Adj a2)).erase xa).card)
  have hxaX' := (Finset.mem_filter.mp hxa).1; have ha1xa := (Finset.mem_filter.mp hxa).2
  have hxba := (Finset.mem_erase.mp hxb).1
  have hxbX' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxb)).1
  have ha2xb := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxb)).2
  obtain ⟨xc, hxc⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxba, hxbX'⟩), Finset.card_erase_of_mem hxaX', hX'card]; omega :
    0 < ((X'.erase xa).erase xb).card)
  have hxcb := (Finset.mem_erase.mp hxc).1
  have hxca := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hxc)).1
  have hxcX' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxc)
  let U2 := (U.erase a1).erase a2
  have hU2_card : U.card - 2 ≤ U2.card := by
    dsimp only [U2]
    have h1 := Finset.pred_card_le_card_erase (a := a2) (s := U.erase a1)
    have h2 := Finset.pred_card_le_card_erase (a := a1) (s := U); omega
  have hcomm_u0 : ∀ x ∈ X, 2 ≤ (U2.filter (fun w => C1.Adj u0 w ∧ C1.Adj x w)).card := fun x hx => by
    have hsub : U2 ⊆ U2.filter (fun w => C1.Adj u0 w ∧ C1.Adj x w) ∪
        U.filter (fun w => ¬ C1.Adj u0 w) ∪ U.filter (fun w => ¬ C1.Adj x w) := fun w hw => by
      have hwU := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
      by_cases h1 : C1.Adj u0 w
      · by_cases h2 : C1.Adj x w
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h1, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwU, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwU, h1⟩))
    have hpart : ∀ y : Fin N, (U.filter (C1.Adj y)).card + (U.filter (fun w => ¬ C1.Adj y w)).card = U.card := fun y => by
      have hd' : Disjoint (U.filter (C1.Adj y)) (U.filter (fun w => ¬ C1.Adj y w)) :=
        Finset.disjoint_left.mpr (fun a h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
      rw [← Finset.card_union_of_disjoint hd']
      congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact ha,
             fun ha => by by_cases hp' : C1.Adj y a; exact Or.inl ⟨ha, hp'⟩; exact Or.inr ⟨ha, hp'⟩⟩
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h2 := hpart u0; have h3 := hpart x; have h4 := hX_U x hx; omega
  obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by have := hcomm_u0 xa (hX'sub hxaX'); omega :
    0 < (U2.filter (fun w => C1.Adj u0 w ∧ C1.Adj xa w)).card)
  obtain ⟨w2, hw2⟩ := Finset.card_pos.mp (by
    have := hcomm_u0 xc (hX'sub hxcX')
    have := Finset.pred_card_le_card_erase (a := w1) (s := U2.filter (fun w => C1.Adj u0 w ∧ C1.Adj xc w)); omega :
    0 < ((U2.filter (fun w => C1.Adj u0 w ∧ C1.Adj xc w)).erase w1).card)
  have hw1U2 := (Finset.mem_filter.mp hw1).1
  have hu0w1 := (Finset.mem_filter.mp hw1).2.1; have hxaw1 := (Finset.mem_filter.mp hw1).2.2
  have hw21 := (Finset.mem_erase.mp hw2).1
  have hw2U2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw2)).1
  have hu0w2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw2)).2.1
  have hxcw2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw2)).2.2
  let Xh := X'.erase xa
  let Ah := (((A_ext.erase a1).erase a2).erase w1).erase w2
  have hXh_card : Xh.card = k - 2 := by rw [Finset.card_erase_of_mem hxaX', hX'card]; omega
  have hAh_card : Ah.card = U.card + lV - 4 := by
    have ha1A : a1 ∈ A_ext := (Finset.mem_filter.mp ha1).1
    have ha2A : a2 ∈ A_ext.erase a1 := Finset.mem_erase.mpr ⟨ha12.symm, (Finset.mem_filter.mp ha2).1⟩
    have hw1A : w1 ∈ (A_ext.erase a1).erase a2 := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw1U2).1,
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hw1U2)).1,
        hUA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw1U2))⟩⟩
    have hw2A : w2 ∈ ((A_ext.erase a1).erase a2).erase w1 := Finset.mem_erase.mpr ⟨hw21,
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw2U2).1,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hw2U2)).1,
          hUA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw2U2))⟩⟩⟩
    dsimp only [Ah]
    rw [Finset.card_erase_of_mem hw2A, Finset.card_erase_of_mem hw1A, Finset.card_erase_of_mem ha2A,
        Finset.card_erase_of_mem ha1A, hAext_card]; omega
  have hAh_deg : ∀ x ∈ Xh, U.card + lV - lU - h_eff - hV_u0 - 4 ≤ (Ah.filter (C1.Adj x)).card := fun x hx => by
    have hsub : A_ext.filter (C1.Adj x) ⊆ Ah.filter (C1.Adj x) ∪ ({a1, a2, w1, w2} : Finset (Fin N)) := fun w hw => by
      by_cases c1 : w = a1; · exact Finset.mem_union_right _ (c1 ▸ Finset.mem_insert_self _ _)
      · by_cases c2 : w = a2; · exact Finset.mem_union_right _ (c2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · by_cases c3 : w = w1; · exact Finset.mem_union_right _ (c3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · by_cases c4 : w = w2; · exact Finset.mem_union_right _ (c4 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨c4, Finset.mem_erase.mpr ⟨c3, Finset.mem_erase.mpr ⟨c2, Finset.mem_erase.mpr ⟨c1, (Finset.mem_filter.mp hw).1⟩⟩⟩⟩,
                 (Finset.mem_filter.mp hw).2⟩)
    have h1 := hX'_Aext x (Finset.mem_of_mem_erase hx)
    have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 : ({a1, a2, w1, w2} : Finset (Fin N)).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)) _)
    omega
  have hAh_sub : Ah ⊆ A_ext := ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hdisj_Xh_Ah : Disjoint Xh Ah :=
    (hdisjSX.mono hAext_S ((Finset.erase_subset _ _).trans hX'sub)).symm.mono_right hAh_sub
  obtain ⟨l_hop, hlh_len, hlh_nd, hlh_sub, hlh_ch, hlh_ne, hlh_hd, hlh_last⟩ :=
    hop_path_list hdisj_Xh_Ah hAh_deg (by rw [hXh_card, hAh_card]; exact hopBool_sound (by omega) hA1_hop)
      (Finset.mem_erase.mpr ⟨hxca, hxcX'⟩) (Finset.mem_erase.mpr ⟨hxba, hxbX'⟩) hxcb
  let pref := [a2, a1, xa, w1, u0, w2]
  let cyc := pref ++ l_hop
  have hpref_nd : pref.Nodup := by
    have ha2_nX : a2 ∉ X := fun h => Finset.disjoint_left.mp hdisjSX (hAext_S (Finset.mem_filter.mp ha2).1) h
    have ha1_nX : a1 ∉ X := fun h => Finset.disjoint_left.mp hdisjSX (hAext_S (Finset.mem_filter.mp ha1).1) h
    have hw1_nX : w1 ∉ X := fun h => Finset.disjoint_left.mp hdisjSX (hUS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw1U2))) h
    have hw2_nX : w2 ∉ X := fun h => Finset.disjoint_left.mp hdisjSX (hUS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw2U2))) h
    have hxau0 : xa ≠ u0 := (Finset.mem_erase.mp (hX'eq ▸ hxaX')).1
    simp only [pref, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ha12.symm, fun h => ha2_nX (h ▸ hX'sub hxaX'), (Finset.mem_erase.mp hw1U2).1.symm, fun h => ha2_nX (h ▸ hu0X), (Finset.mem_erase.mp hw2U2).1.symm⟩,
           ⟨fun h => ha1_nX (h ▸ hX'sub hxaX'), (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw1U2)).1.symm, fun h => ha1_nX (h ▸ hu0X), (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw2U2)).1.symm⟩,
           ⟨fun h => hw1_nX (h ▸ hX'sub hxaX'), hxau0, fun h => hw2_nX (h ▸ hX'sub hxaX')⟩,
           ⟨fun h => hw1_nX (h ▸ hu0X), hw21.symm⟩,
           fun h => hw2_nX (h ▸ hu0X)⟩
  have hcyc_nd : cyc.Nodup := List.nodup_append.mpr ⟨hpref_nd, hlh_nd, fun u hu v hv heq => by
    subst heq
    simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases Finset.mem_union.mp (hlh_sub _ hv) with hXh | hAh
    · have hvX : u ∈ X := hX'sub (Finset.mem_of_mem_erase hXh)
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp hdisjSX (hAext_S (Finset.mem_filter.mp ha2).1) hvX
      · exact Finset.disjoint_left.mp hdisjSX (hAext_S (Finset.mem_filter.mp ha1).1) hvX
      · exact (Finset.mem_erase.mp hXh).1 rfl
      · exact Finset.disjoint_left.mp hdisjSX (hUS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw1U2))) hvX
      · exact (Finset.mem_erase.mp (hX'eq ▸ Finset.mem_of_mem_erase hXh)).1 rfl
      · exact Finset.disjoint_left.mp hdisjSX (hUS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw2U2))) hvX
    · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hAh))).1 rfl
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hAh)))).1 rfl
      · exact Finset.disjoint_left.mp hdisjSX (hAext_S (hAh_sub hAh)) (hX'sub hxaX')
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hAh)).1 rfl
      · exact Finset.disjoint_left.mp hdisjSX (hAext_S (hAh_sub hAh)) hu0X
      · exact (Finset.mem_erase.mp hAh).1 rfl⟩
  have hpref_ch : pref.IsChain C1.Adj :=
    List.IsChain.cons_cons hC1.symm (List.IsChain.cons_cons ha1xa
      (List.IsChain.cons_cons hxaw1 (List.IsChain.cons_cons hu0w1.symm
        (List.IsChain.cons_cons hu0w2 (List.IsChain.singleton w2)))))
  have hcyc_ch : cyc.IsChain C1.Adj :=
    isChain_append_of_ne_nil (List.cons_ne_nil _ _) hlh_ne hpref_ch hlh_ch
      (by rw [hlh_hd]; exact hxcw2.symm)
  have hclen : cyc.length = 2 * k + 1 := by
    dsimp only [cyc, pref]; rw [List.length_append, hlh_len, hXh_card]
    simp only [List.length_cons, List.length_nil]; clear * - hk13; omega
  exact cycle_of_list (by omega) cyc hclen hcyc_nd hcyc_ch (by
    rw [List.getLast_append_of_ne_nil _ hlh_ne, hlh_last,
        List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
    exact ha2xb.symm)

private lemma wout_clique_B3 {N k lU lV h_eff : ℕ} (hk13 : 13 ≤ k)
    {C1 C2 : SimpleGraph (Fin N)} (hnoC1 : ¬ (cycleGraph (2 * k + 1) ⊑ C1))
    {S U A_ext X X' X_g : Finset (Fin N)} {u0 x_bad : Fin N}
    (hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C1.Adj u v ∨ C2.Adj u v)
    (hUS : U ⊆ S) (hUA : U ⊆ A_ext) (hAext_S : A_ext ⊆ S) (hdisjSX : Disjoint S X)
    (hAext_card : A_ext.card = U.card + lV)
    (hu0X : u0 ∈ X) (hX'eq : X' = X.erase u0) (hxbad_X' : x_bad ∈ X')
    (hXg_eq : X_g = X'.erase x_bad) (hXg_card : X_g.card = k - 2)
    (hX_U : ∀ x ∈ X, U.card - lU ≤ (U.filter (C1.Adj x)).card)
    (hXg_Aext : ∀ x ∈ X_g, A_ext.card - (lU + h_eff) ≤ (A_ext.filter (C1.Adj x)).card)
    (hB3_hop : hopBool (k - 3) (U.card + lV - 5) (U.card + lV - lU - h_eff - 5) = true)
    (hB3_comm : 3 ≤ U.card - 2 - 2 * lU) :
    let Astar := A_ext.filter (fun a => 2 ≤ (X_g.filter (C1.Adj a)).card)
    ∀ a1 ∈ Astar, ∀ a2 ∈ Astar, a1 ≠ a2 → C2.Adj a1 a2 := by
  intro Astar a1 ha1 a2 ha2 ha12
  have hX'sub : X' ⊆ X := hX'eq ▸ Finset.erase_subset _ _
  have hXg_sub : X_g ⊆ X' := hXg_eq ▸ Finset.erase_subset _ _
  refine (hS_cov a1 (hAext_S (Finset.mem_filter.mp ha1).1) a2 (hAext_S (Finset.mem_filter.mp ha2).1) ha12).resolve_left (fun hC1 => hnoC1 ?_)
  obtain ⟨xa, hxa⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp ha1).2; omega : 0 < (X_g.filter (C1.Adj a1)).card)
  obtain ⟨xb, hxb⟩ := Finset.card_pos.mp (by
    have := (Finset.mem_filter.mp ha2).2
    have := Finset.pred_card_le_card_erase (a := xa) (s := X_g.filter (C1.Adj a2)); omega :
    0 < ((X_g.filter (C1.Adj a2)).erase xa).card)
  have hxaXg := (Finset.mem_filter.mp hxa).1; have ha1xa := (Finset.mem_filter.mp hxa).2
  have hxba := (Finset.mem_erase.mp hxb).1
  have hxbXg := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxb)).1
  have ha2xb := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxb)).2
  obtain ⟨xc, hxc⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxba, hxbXg⟩), Finset.card_erase_of_mem hxaXg, hXg_card]; omega :
    0 < ((X_g.erase xa).erase xb).card)
  have hxcb := (Finset.mem_erase.mp hxc).1
  have hxca := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hxc)).1
  have hxcXg := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxc)
  let U2 := (U.erase a1).erase a2
  have hU2_card : U.card - 2 ≤ U2.card := by
    dsimp only [U2]
    have h1 := Finset.pred_card_le_card_erase (a := a2) (s := U.erase a1)
    have h2 := Finset.pred_card_le_card_erase (a := a1) (s := U); omega
  have hcomm_U2 : ∀ x ∈ X, ∀ y ∈ X, 3 ≤ (U2.filter (fun w => C1.Adj x w ∧ C1.Adj y w)).card := fun x hx y hy => by
    have hsub : U2 ⊆ U2.filter (fun w => C1.Adj x w ∧ C1.Adj y w) ∪
        U.filter (fun w => ¬ C1.Adj x w) ∪ U.filter (fun w => ¬ C1.Adj y w) := fun w hw => by
      have hwU := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
      by_cases h1 : C1.Adj x w
      · by_cases h2 : C1.Adj y w
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h1, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwU, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwU, h1⟩))
    have hpart : ∀ z : Fin N, (U.filter (C1.Adj z)).card + (U.filter (fun w => ¬ C1.Adj z w)).card = U.card := fun z => by
      have hd' : Disjoint (U.filter (C1.Adj z)) (U.filter (fun w => ¬ C1.Adj z w)) :=
        Finset.disjoint_left.mpr (fun a h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
      rw [← Finset.card_union_of_disjoint hd']
      congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact ha,
             fun ha => by by_cases hp' : C1.Adj z a; exact Or.inl ⟨ha, hp'⟩; exact Or.inr ⟨ha, hp'⟩⟩
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h2 := hpart x; have h3 := hpart y; have h4 := hX_U x hx; have h5 := hX_U y hy; omega
  obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by have := hcomm_U2 xa (hX'sub (hXg_sub hxaXg)) u0 hu0X; omega :
    0 < (U2.filter (fun w => C1.Adj xa w ∧ C1.Adj u0 w)).card)
  obtain ⟨w2, hw2⟩ := Finset.card_pos.mp (by
    have := hcomm_U2 u0 hu0X x_bad (hX'sub hxbad_X')
    have := Finset.pred_card_le_card_erase (a := w1) (s := U2.filter (fun w => C1.Adj u0 w ∧ C1.Adj x_bad w)); omega :
    0 < ((U2.filter (fun w => C1.Adj u0 w ∧ C1.Adj x_bad w)).erase w1).card)
  obtain ⟨w3, hw3⟩ := Finset.card_pos.mp (by
    have := hcomm_U2 x_bad (hX'sub hxbad_X') xc (hX'sub (hXg_sub hxcXg))
    have h1 := Finset.pred_card_le_card_erase (a := w1) (s := U2.filter (fun w => C1.Adj x_bad w ∧ C1.Adj xc w))
    have h2 := Finset.pred_card_le_card_erase (a := w2) (s := (U2.filter (fun w => C1.Adj x_bad w ∧ C1.Adj xc w)).erase w1)
    omega : 0 < (((U2.filter (fun w => C1.Adj x_bad w ∧ C1.Adj xc w)).erase w1).erase w2).card)
  have hw1U2 := (Finset.mem_filter.mp hw1).1
  have hxaw1 := (Finset.mem_filter.mp hw1).2.1; have hu0w1 := (Finset.mem_filter.mp hw1).2.2
  have hw21 := (Finset.mem_erase.mp hw2).1
  have hw2U2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw2)).1
  have hu0w2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw2)).2.1
  have hxbw2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw2)).2.2
  have hw32 := (Finset.mem_erase.mp hw3).1
  have hw31 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw3)).1
  have hw3U2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw3))).1
  have hxbw3 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw3))).2.1
  have hxcw3 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw3))).2.2
  let Xh := X_g.erase xa
  let Ah := ((((A_ext.erase a1).erase a2).erase w1).erase w2).erase w3
  have hXh_card : Xh.card = k - 3 := by rw [Finset.card_erase_of_mem hxaXg, hXg_card]; omega
  have hAh_card : Ah.card = U.card + lV - 5 := by
    have ha1A : a1 ∈ A_ext := (Finset.mem_filter.mp ha1).1
    have ha2A : a2 ∈ A_ext.erase a1 := Finset.mem_erase.mpr ⟨ha12.symm, (Finset.mem_filter.mp ha2).1⟩
    have hw1A : w1 ∈ (A_ext.erase a1).erase a2 := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw1U2).1,
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hw1U2)).1,
        hUA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw1U2))⟩⟩
    have hw2A : w2 ∈ ((A_ext.erase a1).erase a2).erase w1 := Finset.mem_erase.mpr ⟨hw21,
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw2U2).1,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hw2U2)).1,
          hUA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw2U2))⟩⟩⟩
    have hw3A : w3 ∈ (((A_ext.erase a1).erase a2).erase w1).erase w2 := Finset.mem_erase.mpr ⟨hw32,
      Finset.mem_erase.mpr ⟨hw31, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw3U2).1,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hw3U2)).1,
          hUA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw3U2))⟩⟩⟩⟩
    dsimp only [Ah]
    rw [Finset.card_erase_of_mem hw3A, Finset.card_erase_of_mem hw2A, Finset.card_erase_of_mem hw1A,
        Finset.card_erase_of_mem ha2A, Finset.card_erase_of_mem ha1A, hAext_card]; omega
  have hAh_deg : ∀ x ∈ Xh, U.card + lV - lU - h_eff - 5 ≤ (Ah.filter (C1.Adj x)).card := fun x hx => by
    have hsub : A_ext.filter (C1.Adj x) ⊆ Ah.filter (C1.Adj x) ∪ ({a1, a2, w1, w2, w3} : Finset (Fin N)) := fun w hw => by
      by_cases c1 : w = a1; · exact Finset.mem_union_right _ (c1 ▸ Finset.mem_insert_self _ _)
      · by_cases c2 : w = a2; · exact Finset.mem_union_right _ (c2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · by_cases c3 : w = w1; · exact Finset.mem_union_right _ (c3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · by_cases c4 : w = w2; · exact Finset.mem_union_right _ (c4 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
            · by_cases c5 : w = w3; · exact Finset.mem_union_right _ (c5 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                  ⟨Finset.mem_erase.mpr ⟨c5, Finset.mem_erase.mpr ⟨c4, Finset.mem_erase.mpr ⟨c3, Finset.mem_erase.mpr ⟨c2, Finset.mem_erase.mpr ⟨c1, (Finset.mem_filter.mp hw).1⟩⟩⟩⟩⟩,
                   (Finset.mem_filter.mp hw).2⟩)
    have h1 := hXg_Aext x (Finset.mem_of_mem_erase hx)
    have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 : ({a1, a2, w1, w2, w3} : Finset (Fin N)).card ≤ 5 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)) _)) _)
    omega
  have hAh_sub : Ah ⊆ A_ext := (((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans
    (Finset.erase_subset _ _)).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hdisj_Xh_Ah : Disjoint Xh Ah :=
    (hdisjSX.mono hAext_S ((Finset.erase_subset _ _).trans (hXg_sub.trans hX'sub))).symm.mono_right hAh_sub
  obtain ⟨l_hop, hlh_len, hlh_nd, hlh_sub, hlh_ch, hlh_ne, hlh_hd, hlh_last⟩ :=
    hop_path_list hdisj_Xh_Ah hAh_deg (by rw [hXh_card, hAh_card]; exact hopBool_sound (by omega) hB3_hop)
      (Finset.mem_erase.mpr ⟨hxca, hxcXg⟩) (Finset.mem_erase.mpr ⟨hxba, hxbXg⟩) hxcb
  let pref := [a2, a1, xa, w1, u0, w2, x_bad, w3]
  let cyc := pref ++ l_hop
  have hpref_nd : pref.Nodup := by
    have ha2_nX : a2 ∉ X := fun h => Finset.disjoint_left.mp hdisjSX (hAext_S (Finset.mem_filter.mp ha2).1) h
    have ha1_nX : a1 ∉ X := fun h => Finset.disjoint_left.mp hdisjSX (hAext_S (Finset.mem_filter.mp ha1).1) h
    have hw1_nX : w1 ∉ X := fun h => Finset.disjoint_left.mp hdisjSX (hUS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw1U2))) h
    have hw2_nX : w2 ∉ X := fun h => Finset.disjoint_left.mp hdisjSX (hUS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw2U2))) h
    have hw3_nX : w3 ∉ X := fun h => Finset.disjoint_left.mp hdisjSX (hUS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw3U2))) h
    have hxaX : xa ∈ X := hX'sub (hXg_sub hxaXg)
    have hxbX : x_bad ∈ X := hX'sub hxbad_X'
    have hxau0 : xa ≠ u0 := (Finset.mem_erase.mp (hX'eq ▸ hXg_sub hxaXg)).1
    have hxaxb : xa ≠ x_bad := (Finset.mem_erase.mp (hXg_eq ▸ hxaXg)).1
    have hxbu0 : x_bad ≠ u0 := (Finset.mem_erase.mp (hX'eq ▸ hxbad_X')).1
    simp only [pref, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ha12.symm, fun h => ha2_nX (h ▸ hxaX), (Finset.mem_erase.mp hw1U2).1.symm, fun h => ha2_nX (h ▸ hu0X),
            (Finset.mem_erase.mp hw2U2).1.symm, fun h => ha2_nX (h ▸ hxbX), (Finset.mem_erase.mp hw3U2).1.symm⟩,
           ⟨fun h => ha1_nX (h ▸ hxaX), (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw1U2)).1.symm, fun h => ha1_nX (h ▸ hu0X),
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw2U2)).1.symm, fun h => ha1_nX (h ▸ hxbX),
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw3U2)).1.symm⟩,
           ⟨fun h => hw1_nX (h ▸ hxaX), hxau0, fun h => hw2_nX (h ▸ hxaX), hxaxb, fun h => hw3_nX (h ▸ hxaX)⟩,
           ⟨fun h => hw1_nX (h ▸ hu0X), hw21.symm, fun h => hw1_nX (h ▸ hxbX), hw31.symm⟩,
           ⟨fun h => hw2_nX (h ▸ hu0X), hxbu0.symm, fun h => hw3_nX (h ▸ hu0X)⟩,
           ⟨fun h => hw2_nX (h ▸ hxbX), hw32.symm⟩,
           fun h => hw3_nX (h ▸ hxbX)⟩
  have hcyc_nd : cyc.Nodup := List.nodup_append.mpr ⟨hpref_nd, hlh_nd, fun u hu v hv heq => by
    subst heq
    simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases Finset.mem_union.mp (hlh_sub _ hv) with hXh | hAh
    · have hvXg := Finset.mem_of_mem_erase hXh
      have hvX := hX'sub (hXg_sub hvXg)
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp hdisjSX (hAext_S (Finset.mem_filter.mp ha2).1) hvX
      · exact Finset.disjoint_left.mp hdisjSX (hAext_S (Finset.mem_filter.mp ha1).1) hvX
      · exact (Finset.mem_erase.mp hXh).1 rfl
      · exact Finset.disjoint_left.mp hdisjSX (hUS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw1U2))) hvX
      · exact (Finset.mem_erase.mp (hX'eq ▸ hXg_sub hvXg)).1 rfl
      · exact Finset.disjoint_left.mp hdisjSX (hUS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw2U2))) hvX
      · exact (Finset.mem_erase.mp (hXg_eq ▸ hvXg)).1 rfl
      · exact Finset.disjoint_left.mp hdisjSX (hUS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw3U2))) hvX
    · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hAh)))).1 rfl
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hAh))))).1 rfl
      · exact Finset.disjoint_left.mp hdisjSX (hAext_S (hAh_sub hAh)) (hX'sub (hXg_sub hxaXg))
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hAh))).1 rfl
      · exact Finset.disjoint_left.mp hdisjSX (hAext_S (hAh_sub hAh)) hu0X
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hAh)).1 rfl
      · exact Finset.disjoint_left.mp hdisjSX (hAext_S (hAh_sub hAh)) (hX'sub hxbad_X')
      · exact (Finset.mem_erase.mp hAh).1 rfl⟩
  have hpref_ch : pref.IsChain C1.Adj :=
    List.IsChain.cons_cons hC1.symm (List.IsChain.cons_cons ha1xa
      (List.IsChain.cons_cons hxaw1 (List.IsChain.cons_cons hu0w1.symm
        (List.IsChain.cons_cons hu0w2 (List.IsChain.cons_cons hxbw2.symm
          (List.IsChain.cons_cons hxbw3 (List.IsChain.singleton w3)))))))
  have hcyc_ch : cyc.IsChain C1.Adj :=
    isChain_append_of_ne_nil (List.cons_ne_nil _ _) hlh_ne hpref_ch hlh_ch
      (by rw [hlh_hd]; exact hxcw3.symm)
  have hclen : cyc.length = 2 * k + 1 := by
    dsimp only [cyc, pref]; rw [List.length_append, hlh_len, hXh_card]
    simp only [List.length_cons, List.length_nil]; clear * - hk13; omega
  exact cycle_of_list (by omega) cyc hclen hcyc_nd hcyc_ch (by
    rw [List.getLast_append_of_ne_nil _ hlh_ne, hlh_last,
        List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
    exact ha2xb.symm)

/- ### 2. Main `W_out` Closure (`subcase_2a_wout`) -/

set_option maxHeartbeats 1600000 in
/-- When `Vstar` is NOT a `C1`-clique (`∃ v1 ≠ v2 ∈ Vstar, C2.Adj v1 v2`) and `V.card - lV = k`:
closes BOTH all `M1` `W_out` rows (`hU_u0 = 0, hV_u0 <= 1`) AND the 3 `M2` `W_out` rows (`hV_u0 = 0, hU_u0 = 3`)! -/
lemma subcase_2a_wout {N k lU lV hU_u0 hV_u0 h_eff : ℕ} (hk13 : 13 ≤ k)
    {C1 C2 G : SimpleGraph (Fin N)}
    (hnoC1 : ¬ (cycleGraph (2 * k + 1) ⊑ C1)) (hnoC2 : ¬ (cycleGraph (2 * k + 1) ⊑ C2))
    {S U V X : Finset (Fin N)} {u0 : Fin N}
    (hcov : ∀ u v, u ≠ v → C1.Adj u v ∨ C2.Adj u v ∨ G.Adj u v)
    (hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C1.Adj u v ∨ C2.Adj u v)
    (hdisjC : ∀ u v, ¬ (C1.Adj u v ∧ C2.Adj u v))
    (hSge : 2 * k + 3 ≤ S.card)
    (hUS : U ⊆ S) (hVS : V ⊆ S) (hdisjUV : Disjoint U V) (hdisjSX : Disjoint S X)
    (hXcard : X.card = k) (hu0X : u0 ∈ X)
    (hGh : ∀ x ∈ X.erase u0, (S.filter (G.Adj x)).card ≤ h_eff)
    (hu0_U : U.card - hU_u0 ≤ (U.filter (C1.Adj u0)).card)
    (hu0_V : V.card - hV_u0 ≤ (V.filter (C2.Adj u0)).card)
    (hX_U : ∀ x ∈ X, U.card - lU ≤ (U.filter (C1.Adj x)).card)
    (hX_V : ∀ x ∈ X, V.card - lV ≤ (V.filter (C2.Adj x)).card)
    (hv12_ex : let Vstar := V.filter (fun v => 2 ≤ (X.filter (C2.Adj v)).card)
      ∃ v1 ∈ Vstar, ∃ v2 ∈ Vstar, v1 ≠ v2 ∧ C2.Adj v1 v2)
    (hV_eqk : V.card - lV = k) (hlV2 : 2 ≤ lV) (hlVk : lV < k)
    (hhV1 : hV_u0 ≤ 1) (hheff1 : h_eff ≤ 1)
    (hBm1 : hopBool (k - 1) (V.card - 2) (V.card - lV - 2) = true)
    (hA1_hop : hopBool (k - 2) (U.card + lV - 4) (U.card + lV - lU - h_eff - hV_u0 - 4) = true)
    (hA1_comm : 2 ≤ U.card - 2 - hU_u0 - lU)
    (hA1_star : k + 2 ≤ (U.card + lV) - ((k - 1) * (lU + h_eff + hV_u0)) / (k - 2))
    (hA1_pad : 6 + (lU + h_eff + hV_u0) + ((k - 1) * (lU + h_eff + hV_u0)) / (k - 2) ≤ U.card + lV)
    (hB_cond : hV_u0 = 1 →
      hU_u0 = 0 ∧
      hopBool (k - 3) (U.card + lV - 5) (U.card + lV - lU - h_eff - 5) = true ∧
      3 ≤ U.card - 2 - 2 * lU ∧
      k + 2 ≤ (U.card + lV) - ((k - 2) * (lU + h_eff)) / (k - 3) ∧
      6 + (lU + h_eff) + ((k - 2) * (lU + h_eff)) / (k - 3) ≤ U.card + lV) :
    CleanBip2 k C1 C2 S := by
  obtain ⟨v1, hv1, v2, hv2, hv12, hC2_v12⟩ := hv12_ex
  have hv1V : v1 ∈ V := (Finset.mem_filter.mp hv1).1
  have hv2V : v2 ∈ V := (Finset.mem_filter.mp hv2).1
  have hN1_ge2 : 2 ≤ (X.filter (C2.Adj v1)).card := (Finset.mem_filter.mp hv1).2
  have hN2_ge2 : 2 ≤ (X.filter (C2.Adj v2)).card := (Finset.mem_filter.mp hv2).2
  have hdisjXV : Disjoint X V := (hdisjSX.mono_left hVS).symm
  have hdisjXU : Disjoint X U := (hdisjSX.mono_left hUS).symm
  let V' := (V.erase v1).erase v2
  have hV'sub : V' ⊆ V := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hV'card : V'.card = V.card - 2 := by
    dsimp only [V']
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv12.symm, hv2V⟩), Finset.card_erase_of_mem hv1V]; omega
  have hdisjXV' : Disjoint X V' := hdisjXV.mono_right hV'sub
  -- Bipartite `C2`-graph `F` on `(X, V')`.
  let F : SimpleGraph (Fin N) :=
    { Adj := fun u v => ((u ∈ X ∧ v ∈ V') ∨ (u ∈ V' ∧ v ∈ X)) ∧ C2.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm.imp And.symm And.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => C2.loopless.irrefl _ h.2⟩ }
  have hbip : ∀ u v : Fin N, F.Adj u v → (u ∈ X ∧ v ∈ V') ∨ (u ∈ V' ∧ v ∈ X) := fun _ _ h => h.1
  have hF_of_C2 : ∀ x ∈ X, ∀ w ∈ V', C2.Adj x w → F.Adj x w := fun _ hx _ hw h => ⟨Or.inl ⟨hx, hw⟩, h⟩
  have hX_V' : ∀ x ∈ X, V.card - lV - 2 ≤ (V'.filter (C2.Adj x)).card := fun x hx => by
    have hsub : V.filter (C2.Adj x) ⊆ V'.filter (C2.Adj x) ∪ ({v1, v2} : Finset (Fin N)) := fun w hw => by
      by_cases c1 : w = v1; · exact Finset.mem_union_right _ (c1 ▸ Finset.mem_insert_self _ _)
      · by_cases c2 : w = v2; · exact Finset.mem_union_right _ (c2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨c2, Finset.mem_erase.mpr ⟨c1, (Finset.mem_filter.mp hw).1⟩⟩, (Finset.mem_filter.mp hw).2⟩)
    have h1 := hX_V x hx
    have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 : ({v1, v2} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two; omega
  -- Helper: ANY simple `(a, b)`-path in `F` (`a ∈ X, b ∈ X`) with `C2.Adj a v1 ∧ C2.Adj b v2` has length `<= 2 * k - 4`!
  have hpath_le_2k4 : ∀ {a b : Fin N}, a ∈ X → b ∈ X → C2.Adj a v1 → C2.Adj b v2 →
      ∀ p : F.Walk a b, p.IsPath → p.length ≤ 2 * k - 4 := by
    intro a b haX hbX ha1 hb2 p hp
    have hpar : ∀ j ≤ p.length, (j % 2 = 0 → p.getVert j ∈ X) ∧ (j % 2 = 1 → p.getVert j ∈ V') := by
      intro j hj; induction j with
      | zero => exact ⟨fun _ => by rw [SimpleGraph.Walk.getVert_zero]; exact haX, fun h => by omega⟩
      | succ j ih =>
        have ⟨ih0, ih1⟩ := ih (by omega)
        have hadj := p.adj_getVert_succ (by omega : j < p.length)
        rcases hbip _ _ hadj with ⟨hX, hW⟩ | ⟨hW, hX⟩
        · exact ⟨fun _ => absurd (ih1 (by omega)) (Finset.disjoint_left.mp hdisjXV' hX), fun _ => hW⟩
        · exact ⟨fun _ => hX, fun _ => absurd hW (Finset.disjoint_left.mp hdisjXV' (ih0 (by omega)))⟩
    have hp_even : p.length % 2 = 0 := by
      by_contra hodd
      have hW := (hpar p.length le_rfl).2 (by omega)
      rw [SimpleGraph.Walk.getVert_length] at hW
      exact Finset.disjoint_left.mp hdisjXV' hbX hW
    have hp_le_2k2 : p.length ≤ 2 * k - 2 := by
      let r := p.length / 2 + 1
      have hget_inj : ∀ i j, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j := by
        intro i j hi hj heq
        have hga : p.support[i]'(by rw [p.length_support]; omega) = p.getVert i := walk_support_getElem p hi
        have hgb : p.support[j]'(by rw [p.length_support]; omega) = p.getVert j := walk_support_getElem p hj
        exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp (by rw [hga, hgb, heq])
      have hinj : Function.Injective (fun i : Fin r => p.getVert (2 * i.val)) := fun i j hij =>
        Fin.ext (by have := hget_inj (2 * i.val) (2 * j.val) (by omega) (by omega) hij; omega)
      have hsub : (Finset.univ.image (fun i : Fin r => p.getVert (2 * i.val))) ⊆ X :=
        Finset.image_subset_iff.mpr (fun i _ => (hpar (2 * i.val) (by omega)).1 (by omega))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hXcard] at hcard; omega
    by_contra hgt
    have hp_eq : p.length = 2 * k - 2 := by omega
    -- `p.support ++ [v2, v1]` is a `C2`-`C_{2k+1}`!
    let cyc := p.support ++ [v2, v1]
    have hsup_mem : ∀ w ∈ p.support, w ∈ X ∨ w ∈ V' := fun w hw => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      rw [walk_support_getElem p (by rw [p.length_support] at hj; omega)]
      by_cases hev : j % 2 = 0
      · exact Or.inl ((hpar j (by rw [p.length_support] at hj; omega)).1 hev)
      · exact Or.inr ((hpar j (by rw [p.length_support] at hj; omega)).2 (by omega))
    have hcyc_nd : cyc.Nodup := List.nodup_append.mpr
      ⟨hp.support_nodup, List.nodup_cons.mpr ⟨fun h => hv12 (List.mem_singleton.mp h).symm, List.nodup_singleton v1⟩,
       fun u hu v hv heq => by
         subst heq
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
         rcases hsup_mem _ hu with hX | hV'
         · rcases hv with rfl | rfl
           · exact Finset.disjoint_left.mp hdisjXV hX hv2V
           · exact Finset.disjoint_left.mp hdisjXV hX hv1V
         · rcases hv with rfl | rfl
           · exact (Finset.mem_erase.mp hV').1 rfl
           · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hV')).1 rfl⟩
    have hp_ch : p.support.IsChain C2.Adj := (SimpleGraph.Walk.isChain_adj_support p).imp (fun _ _ h => h.2)
    have hcyc_ch : cyc.IsChain C2.Adj :=
      isChain_append_of_ne_nil p.support_ne_nil (List.cons_ne_nil _ _) hp_ch
        (List.IsChain.cons_cons hC2_v12.symm (List.IsChain.singleton v1))
        (by rw [SimpleGraph.Walk.getLast_support]; exact hb2)
    have hclen : cyc.length = 2 * k + 1 := by
      dsimp only [cyc]; rw [List.length_append, p.length_support, hp_eq]
      simp only [List.length_cons, List.length_nil]; clear * - hk13; omega
    exact hnoC2 (cycle_of_list (by omega) cyc hclen hcyc_nd hcyc_ch (by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil p.support_ne_nil, SimpleGraph.Walk.head_support]
      exact ha1.symm))
  -- Split into Case 1 (`∃ x1 ∈ N1.erase u0, x2 ∈ N2.erase u0, x1 ≠ x2`) vs Case 2!
  let N1 := X.filter (C2.Adj v1)
  let N2 := X.filter (C2.Adj v2)
  have hN1'_pos : 0 < (N1.erase u0).card := by
    dsimp only [N1]; have := Finset.pred_card_le_card_erase (a := u0) (s := X.filter (C2.Adj v1)); omega
  have hN2'_pos : 0 < (N2.erase u0).card := by
    dsimp only [N2]; have := Finset.pred_card_le_card_erase (a := u0) (s := X.filter (C2.Adj v2)); omega
  by_cases hcase1 : ∃ x1 ∈ N1.erase u0, ∃ x2 ∈ N2.erase u0, x1 ≠ x2
  · -- CASE 1: `u0 ∉ {x1, x2}`!
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ := hcase1
    have hx1u0 : x1 ≠ u0 := (Finset.mem_erase.mp hx1).1
    have hx2u0 : x2 ≠ u0 := (Finset.mem_erase.mp hx2).1
    have hx1X : x1 ∈ X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx1)).1
    have hx2X : x2 ∈ X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx2)).1
    have hv1x1 : C2.Adj x1 v1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx1)).2.symm
    have hv2x2 : C2.Adj x2 v2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx2)).2.symm
    let X' := X.erase u0
    have hX'sub : X' ⊆ X := Finset.erase_subset _ _
    have hX'card : X'.card = k - 1 := by rw [Finset.card_erase_of_mem hu0X, hXcard]
    have hx1X' : x1 ∈ X' := Finset.mem_erase.mpr ⟨hx1u0, hx1X⟩
    have hx2X' : x2 ∈ X' := Finset.mem_erase.mpr ⟨hx2u0, hx2X⟩
    -- Build `(x1, x2)`-path `p` of length `2 * k - 4` in `F` covering ALL of `X'`!
    have hX'_F : ∀ x ∈ X', V.card - lV - 2 ≤ (V'.filter (F.Adj x)).card := fun x hx => by
      have heq : V'.filter (F.Adj x) = V'.filter (C2.Adj x) := by
        ext w; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hw, h⟩ => ⟨hw, h.2⟩, fun ⟨hw, h⟩ => ⟨hw, hF_of_C2 x (hX'sub hx) w hw h⟩⟩
      rw [heq]; exact hX_V' x (hX'sub hx)
    obtain ⟨l, hl_len, hl_nd, hl_sub, hl_ch, hl_ne, hl_hd, hl_last⟩ :=
      hop_path_list (G := F) (hdisjXV'.mono_left hX'sub) hX'_F
        (by rw [hX'card, hV'card]; exact hopBool_sound (by omega) hBm1) hx1X' hx2X' hx12
    obtain ⟨p, hp_sup⟩ := walk_of_isChain l hl_ne x1 x2 hl_ch hl_hd hl_last
    have hp_path : p.IsPath := by rw [SimpleGraph.Walk.isPath_def, hp_sup]; exact hl_nd
    have hp_len : p.length = 2 * (k - 1) - 2 := by
      have h1 := p.length_support; rw [hp_sup, hl_len, hX'card] at h1; omega
    have hmax : ∀ p' : F.Walk x1 x2, p'.IsPath → p'.length ≤ 2 * (k - 1) - 2 := fun p' hp' => by
      have := hpath_le_2k4 hx1X hx2X hv1x1 hv2x2 p' hp'; omega
    have hpar_p : ∀ j ≤ p.length, (j % 2 = 0 → p.getVert j ∈ X') ∧ (j % 2 = 1 → p.getVert j ∈ V') := by
      intro j hj; induction j with
      | zero => exact ⟨fun _ => by rw [SimpleGraph.Walk.getVert_zero]; exact hx1X', fun h => by omega⟩
      | succ j ih =>
        have ⟨ih0, ih1⟩ := ih (by omega)
        have hmem : p.getVert (j + 1) ∈ X' ∪ V' := by
          have := walk_support_getElem p hj; rw [← this]
          exact hl_sub _ (hp_sup ▸ List.getElem_mem _)
        have hadj := p.adj_getVert_succ (by omega : j < p.length)
        rcases Finset.mem_union.mp hmem with hX' | hW
        · refine ⟨fun _ => hX', fun hodd => ?_⟩
          exfalso
          rcases hbip _ _ hadj with ⟨_, hW'⟩ | ⟨hW', _⟩
          · exact Finset.disjoint_left.mp hdisjXV' (hX'sub hX') hW'
          · exact Finset.disjoint_left.mp hdisjXV' (hX'sub (ih0 (by omega))) hW'
        · refine ⟨fun hev => ?_, fun _ => hW⟩
          exfalso
          rcases hbip _ _ hadj with ⟨hX', _⟩ | ⟨_, hX'⟩
          · exact Finset.disjoint_left.mp hdisjXV' hX' (ih1 (by omega))
          · exact Finset.disjoint_left.mp hdisjXV' hX' hW
    have hget_inj : ∀ a b, a ≤ p.length → b ≤ p.length → p.getVert a = p.getVert b → a = b := by
      intro a b ha hb heq
      have hga : p.support[a]'(by rw [p.length_support]; omega) = p.getVert a := walk_support_getElem p ha
      have hgb : p.support[b]'(by rw [p.length_support]; omega) = p.getVert b := walk_support_getElem p hb
      exact (List.Nodup.getElem_inj_iff hp_path.support_nodup).mp (by rw [hga, hgb, heq])
    let xv : Fin (k - 1) → Fin N := fun i => p.getVert (2 * i.val)
    let wv : Fin (k - 1 - 1) → Fin N := fun i => p.getVert (2 * i.val + 1)
    have hxv_inj : Function.Injective xv := fun a b hab => Fin.ext (by
      have := hget_inj (2 * a.val) (2 * b.val) (by omega) (by omega) hab; omega)
    have hwv_inj : Function.Injective wv := fun a b hab => Fin.ext (by
      have := hget_inj (2 * a.val + 1) (2 * b.val + 1) (by omega) (by omega) hab; omega)
    let Xin := Finset.univ.image xv
    let Win := Finset.univ.image wv
    have hXin_sub : Xin ⊆ X' := Finset.image_subset_iff.mpr (fun i _ => (hpar_p (2 * i.val) (by omega)).1 (by omega))
    have hXin_eq : Xin = X' := Finset.eq_of_subset_of_card_le hXin_sub
      (by rw [Finset.card_image_of_injective _ hxv_inj, Finset.card_fin, hX'card])
    have hWin_sub : Win ⊆ V' := Finset.image_subset_iff.mpr (fun i _ => (hpar_p (2 * i.val + 1) (by omega)).2 (by omega))
    have hWin_card : Win.card = k - 2 := by rw [Finset.card_image_of_injective _ hwv_inj, Finset.card_fin]; omega
    have hu0_not_Xin : u0 ∉ Xin := by rw [hXin_eq]; exact Finset.notMem_erase u0 X
    let Wout := V' \ Win
    have hWout_sub : Wout ⊆ V' := Finset.sdiff_subset
    have hWout_card : Wout.card = lV := by
      dsimp only [Wout]; rw [Finset.card_sdiff_of_subset hWin_sub, hV'card, hWin_card]; omega
    let B_ext := insert v1 (insert v2 Win)
    have hv2_notWin : v2 ∉ Win := fun h => (Finset.mem_erase.mp (hWin_sub h)).1 rfl
    have hv1_notWin : v1 ∉ Win := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hWin_sub h))).1 rfl
    have hBext_card : B_ext.card = k := by
      dsimp only [B_ext]
      rw [Finset.card_insert_of_notMem (fun h => by
            rcases Finset.mem_insert.mp h with h1 | h2; exact hv12 h1; exact hv1_notWin h2),
          Finset.card_insert_of_notMem hv2_notWin, hWin_card]; omega
    have hBext_sub_V : B_ext ⊆ V := Finset.insert_subset_iff.mpr ⟨hv1V,
      Finset.insert_subset_iff.mpr ⟨hv2V, hWin_sub.trans hV'sub⟩⟩
    have hdisj_Bext_Wout : Disjoint B_ext Wout := Finset.disjoint_left.mpr (fun w hw1 hw2 => by
      have hwV' := (Finset.mem_sdiff.mp hw2).1; have hw_nWin := (Finset.mem_sdiff.mp hw2).2
      rcases Finset.mem_insert.mp hw1 with rfl | hw1'
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hwV')).1 rfl
      · rcases Finset.mem_insert.mp hw1' with rfl | hwWin
        · exact (Finset.mem_erase.mp hwV').1 rfl
        · exact hw_nWin hwWin)
    have hV_eq_Bext_Wout : B_ext ∪ Wout = V := Finset.eq_of_subset_of_card_le
      (Finset.union_subset hBext_sub_V (hWout_sub.trans hV'sub))
      (by rw [Finset.card_union_of_disjoint hdisj_Bext_Wout, hBext_card, hWout_card]; omega)
    let A_ext := U ∪ Wout
    have hdisj_U_Wout : Disjoint U Wout := hdisjUV.mono_right (hWout_sub.trans hV'sub)
    have hAext_card : A_ext.card = U.card + lV := by
      dsimp only [A_ext]; rw [Finset.card_union_of_disjoint hdisj_U_Wout, hWout_card]
    have hAext_S : A_ext ⊆ S := Finset.union_subset hUS ((hWout_sub.trans hV'sub).trans hVS)
    have hBext_S : B_ext ⊆ S := hBext_sub_V.trans hVS
    have hdisj_Aext_Bext : Disjoint A_ext B_ext :=
      Finset.disjoint_union_left.mpr ⟨hdisjUV.mono_right hBext_sub_V, hdisj_Bext_Wout.symm⟩
    -- Helper: ANY `x ∈ X` with `(Wout.filter (C2.Adj x)).card = 0` is `100%` `C2` to `B_ext`!
    have hgood_Bext : ∀ x ∈ X, (Wout.filter (C2.Adj x)).card = 0 → ∀ b ∈ B_ext, C2.Adj x b := by
      intro x hxX h0 b hb
      have hsub : V.filter (C2.Adj x) ⊆ B_ext.filter (C2.Adj x) := fun w hw => by
        have hwV := (Finset.mem_filter.mp hw).1; have hxw := (Finset.mem_filter.mp hw).2
        rcases Finset.mem_union.mp (hV_eq_Bext_Wout.symm ▸ hwV) with hB | hW
        · exact Finset.mem_filter.mpr ⟨hB, hxw⟩
        · exfalso
          have hpos : 0 < (Wout.filter (C2.Adj x)).card :=
            Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hW, hxw⟩⟩
          omega
      have hcard_eq : (B_ext.filter (C2.Adj x)).card = B_ext.card :=
        le_antisymm (Finset.card_le_card (Finset.filter_subset _ _))
          (by have := Finset.card_le_card hsub; have := hX_V x hxX; omega)
      have hfeq : B_ext.filter (C2.Adj x) = B_ext :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hcard_eq])
      exact (Finset.mem_filter.mp (hfeq.symm ▸ hb)).2
    -- Helper: for ANY `x ∈ X` and `c`, `(Wout.filter (C2.Adj x)).card <= c` implies
    -- `A_ext.card - (lU + h_eff + c) <= (A_ext.filter (C1.Adj x)).card`!
    have hAext_deg : ∀ x ∈ X', ∀ c : ℕ, (Wout.filter (C2.Adj x)).card ≤ c →
        A_ext.card - (lU + h_eff + c) ≤ (A_ext.filter (C1.Adj x)).card := by
      intro x hxX' c hc
      have hxX : x ∈ X := hX'sub hxX'
      have hWout_C1 : Wout.card - h_eff - c ≤ (Wout.filter (C1.Adj x)).card := by
        have hsub : Wout ⊆ Wout.filter (C1.Adj x) ∪ Wout.filter (C2.Adj x) ∪ S.filter (G.Adj x) := fun w hw => by
          have hwS : w ∈ S := hVS (hV'sub (hWout_sub hw))
          have hne : x ≠ w := fun h => Finset.disjoint_left.mp hdisjSX hwS (h ▸ hxX)
          rcases hcov x w hne with h1 | h2 | h3
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h1⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwS, h3⟩)
        have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have h2 := hGh x hxX'; omega
      have hdisj_f : Disjoint (U.filter (C1.Adj x)) (Wout.filter (C1.Adj x)) :=
        hdisj_U_Wout.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsub_A : U.filter (C1.Adj x) ∪ Wout.filter (C1.Adj x) ⊆ A_ext.filter (C1.Adj x) :=
        Finset.union_subset (Finset.filter_subset_filter _ Finset.subset_union_left)
          (Finset.filter_subset_filter _ Finset.subset_union_right)
      have h1 := Finset.card_le_card hsub_A
      rw [Finset.card_union_of_disjoint hdisj_f] at h1
      have h2 := hX_U x hxX; omega
    -- Apply `bip_disjoint_ext` to `u0` on BOTH `p` AND `p.reverse`!
    obtain ⟨Yidx_f, hYf_cov, hYf_disj⟩ := bip_disjoint_ext F hdisjXV' hbip hx1X hx2X hx12
      (by omega : 2 ≤ k - 1) p hp_path hp_len hmax hu0X hu0_not_Xin
    have hp_rev_len : p.reverse.length = 2 * (k - 1) - 2 := by rw [SimpleGraph.Walk.length_reverse, hp_len]
    have hmax_rev : ∀ p' : F.Walk x2 x1, p'.IsPath → p'.length ≤ 2 * (k - 1) - 2 := fun p' hp' => by
      have := hmax p'.reverse hp'.reverse; rw [SimpleGraph.Walk.length_reverse] at this; exact this
    have hu0_not_Xrev : u0 ∉ Finset.univ.image (fun i : Fin (k - 1) => p.reverse.getVert (2 * i.val)) := by
      intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      rw [walk_getVert_reverse p (2 * i.val) (by omega)] at hi
      have hmem' : u0 ∈ Xin := Finset.mem_image.mpr ⟨⟨k - 2 - i.val, by omega⟩, Finset.mem_univ _, by
        dsimp only [xv]; rw [← hi]; congr 1; omega⟩
      exact hu0_not_Xin hmem'
    obtain ⟨Yidx_r, hYr_cov, hYr_disj⟩ := bip_disjoint_ext F hdisjXV' hbip hx2X hx1X hx12.symm
      (by omega : 2 ≤ k - 1) p.reverse hp_path.reverse hp_rev_len hmax_rev hu0X hu0_not_Xrev
    have hWin_rev_eq : Finset.univ.image (fun j : Fin (k - 1 - 1) => p.reverse.getVert (2 * j.val + 1)) = Win := by
      ext w; simp only [Win, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨⟨k - 3 - j.val, by omega⟩, ?_⟩
        rw [walk_getVert_reverse p (2 * j.val + 1) (by omega)]; dsimp only [wv]; congr 1; omega
      · rintro ⟨i, rfl⟩
        refine ⟨⟨k - 3 - i.val, by omega⟩, ?_⟩
        rw [walk_getVert_reverse p (2 * (k - 3 - i.val) + 1) (by omega)]; dsimp only [wv]; congr 1; omega
    -- Helper: `Wout.filter (F.Adj x) = Wout.filter (C2.Adj x)` for `x ∈ X`.
    have hWout_F_eq : ∀ x ∈ X, Wout.filter (F.Adj x) = Wout.filter (C2.Adj x) := fun x hx => by
      ext w; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, h.2⟩, fun ⟨hw, h⟩ => ⟨hw, hF_of_C2 x hx w (hWout_sub hw) h⟩⟩
    -- Count misses of `u0` in `Win` and `Wout`: `m_in + m_out <= hV_u0 <= 1`!
    let Win_miss := Win.filter (fun w => ¬ C2.Adj u0 w)
    let Wout_miss := Wout.filter (fun w => ¬ C2.Adj u0 w)
    have hm_sum : Win_miss.card + Wout_miss.card ≤ hV_u0 := by
      have hd : Disjoint Win_miss Wout_miss :=
        (Finset.disjoint_sdiff).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsub : Win_miss ∪ Wout_miss ⊆ V.filter (fun w => ¬ C2.Adj u0 w) :=
        Finset.union_subset (Finset.filter_subset_filter _ (hWin_sub.trans hV'sub))
          (Finset.filter_subset_filter _ (hWout_sub.trans hV'sub))
      have hpart : (V.filter (C2.Adj u0)).card + (V.filter (fun w => ¬ C2.Adj u0 w)).card = V.card := by
        have hd' : Disjoint (V.filter (C2.Adj u0)) (V.filter (fun w => ¬ C2.Adj u0 w)) :=
          Finset.disjoint_left.mpr (fun a h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
        rw [← Finset.card_union_of_disjoint hd']
        congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => by rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact ha,
               fun ha => by by_cases hp' : C2.Adj u0 a; exact Or.inl ⟨ha, hp'⟩; exact Or.inr ⟨ha, hp'⟩⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd] at h1; omega
    by_cases hm_in0 : Win_miss.card = 0
    · -- CASE 1A: `u0` is `100%` `C2` to `Win`!
      have hu0_Win : ∀ i : Fin (k - 1 - 1), C2.Adj u0 (wv i) := fun i => by
        by_contra hnc
        have hpos : 0 < Win_miss.card :=
          Finset.card_pos.mpr ⟨wv i, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hnc⟩⟩
        omega
      have hYf_all : ∀ i : Fin (k - 1 - 1), i ∈ Yidx_f := fun i =>
        hYf_cov i (hF_of_C2 u0 hu0X (wv i) (hWin_sub (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)) (hu0_Win i))
      have hYr_all : ∀ j : Fin (k - 1 - 1), j ∈ Yidx_r := fun j => by
        have hw_mem : p.reverse.getVert (2 * j.val + 1) ∈ Win :=
          hWin_rev_eq ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hw_mem
        exact hYr_cov j (hF_of_C2 u0 hu0X _ (hWin_sub hw_mem) (hi ▸ hu0_Win i))
      -- Every `x ∈ X'` is disjoint from `u0` in `Wout`, so `Wout.filter (C2.Adj x) ⊆ Wout_miss`!
      have hX'_Wout_sub : ∀ x ∈ X', Wout.filter (C2.Adj x) ⊆ Wout_miss := by
        intro x hxX' w hw
        have hwW := (Finset.mem_filter.mp hw).1; have hxw := (Finset.mem_filter.mp hw).2
        refine Finset.mem_filter.mpr ⟨hwW, fun hu0w => ?_⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hXin_eq.symm ▸ hxX')
        have hxu0 : xv i ≠ u0 := (Finset.mem_erase.mp hxX').1
        by_cases hilt : i.val < k - 1 - 1
        · have hdis := hYf_disj u0 (Finset.mem_insert_self _ _) (xv i)
            (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i.val, hilt⟩, hYf_all ⟨i.val, hilt⟩, rfl⟩)) hxu0.symm
          have hw1 : w ∈ Wout.filter (F.Adj u0) := by rw [hWout_F_eq u0 hu0X]; exact Finset.mem_filter.mpr ⟨hwW, hu0w⟩
          have hw2 : w ∈ Wout.filter (F.Adj (xv i)) := by rw [hWout_F_eq _ (hX'sub hxX')]; exact hw
          exact Finset.disjoint_left.mp hdis hw1 hw2
        · have hi_eq : i.val = k - 2 := by omega
          have hx_eq_r0 : xv i = p.reverse.getVert (2 * (⟨0, by omega⟩ : Fin (k - 1 - 1)).val) := by
            rw [show 2 * (⟨0, by omega⟩ : Fin (k - 1 - 1)).val = 0 by rfl, walk_getVert_reverse p 0 (by omega)]
            dsimp only [xv]; congr 1; omega
          have hdis := hYr_disj u0 (Finset.mem_insert_self _ _) (xv i)
            (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, by omega⟩, hYr_all ⟨0, by omega⟩, hx_eq_r0.symm⟩)) hxu0.symm
          rw [hWin_rev_eq] at hdis
          change Disjoint (Wout.filter (F.Adj u0)) (Wout.filter (F.Adj (xv i))) at hdis
          have hw1 : w ∈ Wout.filter (F.Adj u0) := by rw [hWout_F_eq u0 hu0X]; exact Finset.mem_filter.mpr ⟨hwW, hu0w⟩
          have hw2 : w ∈ Wout.filter (F.Adj (xv i)) := by rw [hWout_F_eq _ (hX'sub hxX')]; exact hw
          exact Finset.disjoint_left.mp hdis hw1 hw2
      have hX'_Wout_le : ∀ x ∈ X', (Wout.filter (C2.Adj x)).card ≤ hV_u0 := fun x hx =>
        (Finset.card_le_card (hX'_Wout_sub x hx)).trans (by omega)
      have hX'_Aext : ∀ x ∈ X', A_ext.card - (lU + h_eff + hV_u0) ≤ (A_ext.filter (C1.Adj x)).card :=
        fun x hx => hAext_deg x hx hV_u0 (hX'_Wout_le x hx)
      -- Count `X_good := X'.filter (fun x => (Wout.filter (C2.Adj x)).card = 0)`: `>= k - 3`!
      let X_good := X'.filter (fun x => (Wout.filter (C2.Adj x)).card = 0)
      have hXg_ge : k - 3 ≤ X_good.card := by
        let Xbad_f := (Finset.univ.image (fun i : Fin (k - 1 - 1) => xv ⟨i.val, by omega⟩)).filter
          (fun x => 0 < (Wout.filter (C2.Adj x)).card)
        have hXbad_le : Xbad_f.card ≤ hV_u0 := by
          have hpw : (Xbad_f : Set (Fin N)).PairwiseDisjoint (fun x => Wout.filter (C2.Adj x)) := by
            intro a ha b hb hab
            have ha_img := (Finset.mem_filter.mp ha).1; have hb_img := (Finset.mem_filter.mp hb).1
            obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp ha_img
            obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hb_img
            have haX : xv ⟨ia.val, by omega⟩ ∈ X := hX'sub (hXin_eq ▸ Finset.mem_image.mpr ⟨⟨ia.val, by omega⟩, Finset.mem_univ _, rfl⟩)
            have hbX : xv ⟨ib.val, by omega⟩ ∈ X := hX'sub (hXin_eq ▸ Finset.mem_image.mpr ⟨⟨ib.val, by omega⟩, Finset.mem_univ _, rfl⟩)
            have hd := hYf_disj (xv ⟨ia.val, by omega⟩)
              (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ia, hYf_all ia, rfl⟩))
              (xv ⟨ib.val, by omega⟩)
              (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ib, hYf_all ib, rfl⟩)) hab
            change Disjoint (Wout.filter (F.Adj (xv ⟨ia.val, by omega⟩))) (Wout.filter (F.Adj (xv ⟨ib.val, by omega⟩))) at hd
            rw [hWout_F_eq _ haX, hWout_F_eq _ hbX] at hd; exact hd
          have hbi_sub : Xbad_f.biUnion (fun x => Wout.filter (C2.Adj x)) ⊆ Wout_miss :=
            Finset.biUnion_subset.mpr (fun x hx => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
              exact hX'_Wout_sub _ (hXin_eq ▸ Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, rfl⟩))
          have h1 : Xbad_f.card ≤ ∑ x ∈ Xbad_f, (Wout.filter (C2.Adj x)).card :=
            calc Xbad_f.card = ∑ _x ∈ Xbad_f, 1 := by simp
              _ ≤ ∑ x ∈ Xbad_f, (Wout.filter (C2.Adj x)).card :=
                Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
          rw [← Finset.card_biUnion hpw] at h1
          exact h1.trans ((Finset.card_le_card hbi_sub).trans (by omega))
        have hsub : X' ⊆ X_good ∪ Xbad_f ∪ {x2} := fun x hx => by
          by_cases h0 : (Wout.filter (C2.Adj x)).card = 0
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h0⟩))
          · by_cases hx2' : x = x2
            · exact Finset.mem_union_right _ (hx2' ▸ Finset.mem_singleton_self _)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hXin_eq.symm ▸ hx)
              have hilt : i.val < k - 1 - 1 := by
                by_contra hge
                have hi_eq : i.val = k - 2 := by omega
                have hxx2 : xv i = x2 := by
                  dsimp only [xv]; rw [show 2 * i.val = p.length by omega, SimpleGraph.Walk.getVert_length]
                exact hx2' hxx2
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨⟨i.val, hilt⟩, Finset.mem_univ _, rfl⟩, by omega⟩))
        have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        rw [Finset.card_singleton] at h1; omega
      -- Prove `Astar := A_ext.filter (fun a => 2 <= (X'.filter (C1.Adj a)).card)` is a `C2`-clique (Case A1)!
      have hAstar_cl := wout_clique_A1 hk13 hnoC1 hS_cov hUS Finset.subset_union_left hAext_S hdisjSX
        hAext_card hu0X rfl hX'card hu0_U hX_U hX'_Aext hA1_hop hA1_comm
      -- Close via `wout_close_from_clique`!
      exact wout_close_from_clique hk13 hnoC1 hnoC2 hS_cov hdisjC hSge hAext_S hBext_S hdisj_Aext_Bext
        (hdisjSX.mono_right hX'sub) hBext_card (by omega) (Finset.filter_subset _ _) hXg_ge
        (fun x hx b hb => hgood_Bext x (hX'sub (Finset.mem_filter.mp hx).1) (Finset.mem_filter.mp hx).2 b hb)
        hX'_Aext hAstar_cl
        (by rw [hAext_card, hX'card]; exact hA1_star)
        (by rw [hAext_card, hX'card]; exact hA1_pad)
    · -- CASE 1B: `Win_miss.card = 1 ∧ Wout_miss.card = 0 ∧ hV_u0 = 1`!
      have hhV_eq1 : hV_u0 = 1 := by omega
      have hm_in1 : Win_miss.card = 1 := by omega
      have hm_out0 : Wout_miss.card = 0 := by omega
      obtain ⟨hhU0, hB3_hop, hB3_comm, hB3_star, hB3_pad⟩ := hB_cond hhV_eq1
      have hu0_Wout : ∀ w ∈ Wout, C2.Adj u0 w := fun w hw => by
        by_contra hnc
        have hpos : 0 < Wout_miss.card := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hnc⟩⟩
        omega
      obtain ⟨w_miss, hw_miss⟩ := Finset.card_pos.mp (by omega : 0 < Win_miss.card)
      obtain ⟨i_miss, _, hi_miss⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw_miss).1
      have hWin_other : ∀ i : Fin (k - 1 - 1), i ≠ i_miss → C2.Adj u0 (wv i) := fun i hi => by
        by_contra hnc
        have hne : wv i ≠ w_miss := fun h => hi (hwv_inj (h.trans hi_miss.symm))
        have hsub : ({w_miss, wv i} : Finset (Fin N)) ⊆ Win_miss :=
          Finset.insert_subset_iff.mpr ⟨hw_miss, Finset.singleton_subset_iff.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hnc⟩)⟩
        have h2 : 2 ≤ Win_miss.card := by
          calc 2 = ({w_miss, wv i} : Finset (Fin N)).card := (Finset.card_pair hne.symm).symm
            _ ≤ Win_miss.card := Finset.card_le_card hsub
        omega
      -- Every `x ∈ X'` EXCEPT possibly ONE `x_bad ∈ X'` has `0` `C2`-edges to `Wout`!
      have hzero_f : ∀ i : Fin (k - 1 - 1), i ≠ i_miss → (Wout.filter (C2.Adj (xv ⟨i.val, by omega⟩))).card = 0 := by
        intro i hi
        have hiY : i ∈ Yidx_f := hYf_cov i (hF_of_C2 u0 hu0X (wv i)
          (hWin_sub (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)) (hWin_other i hi))
        have hxX' : xv ⟨i.val, by omega⟩ ∈ X' := hXin_eq ▸ Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, rfl⟩
        have hdis := hYf_disj u0 (Finset.mem_insert_self _ _) (xv ⟨i.val, by omega⟩)
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hiY, rfl⟩)) (Finset.mem_erase.mp hxX').1.symm
        change Disjoint (Wout.filter (F.Adj u0)) (Wout.filter (F.Adj (xv ⟨i.val, by omega⟩))) at hdis
        rw [hWout_F_eq u0 hu0X, hWout_F_eq _ (hX'sub hxX')] at hdis
        exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (fun w hw =>
          Finset.disjoint_left.mp hdis (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hu0_Wout _ (Finset.mem_filter.mp hw).1⟩) hw))
      have hzero_r : ∀ j : Fin (k - 1 - 1), j.val ≠ k - 3 - i_miss.val →
          (Wout.filter (C2.Adj (xv ⟨k - 2 - j.val, by omega⟩))).card = 0 := by
        intro j hj
        let i' : Fin (k - 1 - 1) := ⟨k - 3 - j.val, by omega⟩
        have hi'_ne : i' ≠ i_miss := fun h => hj (by have := congrArg Fin.val h; dsimp only [i'] at this; omega)
        have hrev_w : p.reverse.getVert (2 * j.val + 1) = wv i' := by
          rw [walk_getVert_reverse p (2 * j.val + 1) (by omega)]; dsimp only [wv, i']; congr 1; omega
        have hjY : j ∈ Yidx_r := hYr_cov j (hF_of_C2 u0 hu0X _
          (hrev_w ▸ hWin_sub (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩)) (hrev_w ▸ hWin_other i' hi'_ne))
        have hrev_x : p.reverse.getVert (2 * j.val) = xv ⟨k - 2 - j.val, by omega⟩ := by
          rw [walk_getVert_reverse p (2 * j.val) (by omega)]; dsimp only [xv]; congr 1; omega
        have hxX' : xv ⟨k - 2 - j.val, by omega⟩ ∈ X' :=
          hXin_eq ▸ Finset.mem_image.mpr ⟨⟨k - 2 - j.val, by omega⟩, Finset.mem_univ _, rfl⟩
        have hdis := hYr_disj u0 (Finset.mem_insert_self _ _) (xv ⟨k - 2 - j.val, by omega⟩)
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjY, hrev_x⟩)) (Finset.mem_erase.mp hxX').1.symm
        rw [hWin_rev_eq] at hdis
        change Disjoint (Wout.filter (F.Adj u0)) (Wout.filter (F.Adj (xv ⟨k - 2 - j.val, by omega⟩))) at hdis
        rw [hWout_F_eq u0 hu0X, hWout_F_eq _ (hX'sub hxX')] at hdis
        exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (fun w hw =>
          Finset.disjoint_left.mp hdis (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hu0_Wout _ (Finset.mem_filter.mp hw).1⟩) hw))
      -- Pick `x_bad ∈ X'`: `x1` if `i_miss = 0`, `x2` otherwise (covers ALL `i_miss`!)
      let x_bad : Fin N := if i_miss.val = 0 then xv ⟨0, by omega⟩ else xv ⟨k - 2, by omega⟩
      have hxbad_X' : x_bad ∈ X' := by
        dsimp only [x_bad]; split_ifs
        · exact hXin_eq ▸ Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
        · exact hXin_eq ▸ Finset.mem_image.mpr ⟨⟨k - 2, by omega⟩, Finset.mem_univ _, rfl⟩
      let X_g := X'.erase x_bad
      have hXg_sub : X_g ⊆ X' := Finset.erase_subset _ _
      have hXg_card : X_g.card = k - 2 := by rw [Finset.card_erase_of_mem hxbad_X', hX'card]; omega
      have hXg_zero : ∀ x ∈ X_g, (Wout.filter (C2.Adj x)).card = 0 := by
        intro x hx
        have hxX' := Finset.mem_of_mem_erase hx; have hxb := (Finset.mem_erase.mp hx).1
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hXin_eq.symm ▸ hxX')
        by_cases hilt : i.val < k - 1 - 1
        · by_cases him : i.val = i_miss.val
          · -- `i.val = i_miss.val`: if `i_miss = 0`, contradicts `hxb`; else `j = k - 2 - i.val` has `0 < j < k - 2` and `j ≠ k - 3 - i_miss`!
            have hi0 : i_miss.val ≠ 0 := fun h0 => by
              have hxe : xv i = x_bad := by
                dsimp only [x_bad]; rw [if_pos h0]; congr 1; exact Fin.ext (by dsimp; omega)
              exact hxb hxe
            have hzr := hzero_r ⟨k - 2 - i.val, by omega⟩ (by dsimp; omega)
            have hidx : (⟨k - 2 - (k - 2 - i.val), by omega⟩ : Fin (k - 1)) = i := Fin.ext (by dsimp; omega)
            rw [hidx] at hzr; exact hzr
          · exact hzero_f ⟨i.val, hilt⟩ (fun h => him (congrArg Fin.val h))
        · have hi_eq : i.val = k - 2 := by omega
          -- `i = k - 2`: if `i_miss ≠ 0`, contradicts `hxb`; if `i_miss = 0`, `j = 0 ≠ k - 3` gives `hzero_r 0`!
          have hi0 : i_miss.val = 0 := by
            by_contra hne0
            have hxe : xv i = x_bad := by
              dsimp only [x_bad]; rw [if_neg hne0]; congr 1; exact Fin.ext (by dsimp; omega)
            exact hxb hxe
          have hzr := hzero_r ⟨0, by omega⟩ (by dsimp; omega)
          have hidx : (⟨k - 2 - 0, by omega⟩ : Fin (k - 1)) = i := Fin.ext (by dsimp; omega)
          rw [hidx] at hzr; exact hzr
      have hXg_Aext : ∀ x ∈ X_g, A_ext.card - (lU + h_eff) ≤ (A_ext.filter (C1.Adj x)).card :=
        fun x hx => by have := hAext_deg x (hXg_sub hx) 0 (by rw [hXg_zero x hx]); omega
      -- Prove `Astar := A_ext.filter (fun a => 2 <= (X_g.filter (C1.Adj a)).card)` is a `C2`-clique (Case B3)!
      have hAstar_cl := wout_clique_B3 hk13 hnoC1 hS_cov hUS Finset.subset_union_left hAext_S hdisjSX
        hAext_card hu0X rfl hxbad_X' rfl hXg_card hX_U hXg_Aext hB3_hop hB3_comm
      -- Close via `wout_close_from_clique` with `X_base := X_g, X_good := X_g`!
      exact wout_close_from_clique hk13 hnoC1 hnoC2 hS_cov hdisjC hSge hAext_S hBext_S hdisj_Aext_Bext
        (hdisjSX.mono_right (hXg_sub.trans hX'sub)) hBext_card (by omega) (Finset.Subset.refl X_g) (by omega)
        (fun x hx b hb => hgood_Bext x (hX'sub (hXg_sub hx)) (hXg_zero x hx) b hb)
        hXg_Aext hAstar_cl
        (by rw [hAext_card, hXg_card]; exact hB3_star)
        (by rw [hAext_card, hXg_card]; exact hB3_pad)
  · -- CASE 2: `∀ x1 ∈ N1.erase u0, ∀ x2 ∈ N2.erase u0, x1 = x2` → PURE CONTRADICTION!
    exfalso
    push Not at hcase1
    obtain ⟨xstar, hxstar1⟩ := Finset.card_pos.mp hN1'_pos
    obtain ⟨xstar2, hxstar2⟩ := Finset.card_pos.mp hN2'_pos
    have hxeq : xstar = xstar2 := hcase1 xstar hxstar1 xstar2 hxstar2
    subst hxeq
    have hxsu0 : xstar ≠ u0 := (Finset.mem_erase.mp hxstar1).1
    have hxsX : xstar ∈ X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxstar1)).1
    have hv2xs : C2.Adj xstar v2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxstar2)).2.symm
    have hN1_sub : N1 ⊆ {u0, xstar} := fun x hx => by
      by_cases hxu : x = u0
      · exact hxu ▸ Finset.mem_insert_self _ _
      · have h1 := hcase1 x (Finset.mem_erase.mpr ⟨hxu, hx⟩) xstar hxstar2
        exact h1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hN2_sub : N2 ⊆ {u0, xstar} := fun x hx => by
      by_cases hxu : x = u0
      · exact hxu ▸ Finset.mem_insert_self _ _
      · have h1 := hcase1 xstar hxstar1 x (Finset.mem_erase.mpr ⟨hxu, hx⟩)
        exact h1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hu0_N1 : u0 ∈ N1 := by
      by_contra hnu0
      have hsub : N1 ⊆ {xstar} := fun x hx =>
        (Finset.mem_insert.mp (hN1_sub hx)).resolve_left (fun h => hnu0 (h ▸ hx))
      have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; dsimp only [N1] at this; omega
    have hv1u0 : C2.Adj u0 v1 := (Finset.mem_filter.mp hu0_N1).2.symm
    -- Every `x ∈ X \ {u0, xstar}` has `>= k` `C2`-neighbours in `V'`!
    have hother_V' : ∀ x ∈ X, x ≠ u0 → x ≠ xstar → k ≤ (V'.filter (C2.Adj x)).card := by
      intro x hxX hxu hxs
      have hnv1 : ¬ C2.Adj x v1 := fun h => by
        have hmem := hN1_sub (Finset.mem_filter.mpr ⟨hxX, h.symm⟩)
        rcases Finset.mem_insert.mp hmem with rfl | h'
        · exact hxu rfl
        · exact hxs (Finset.mem_singleton.mp h')
      have hnv2 : ¬ C2.Adj x v2 := fun h => by
        have hmem := hN2_sub (Finset.mem_filter.mpr ⟨hxX, h.symm⟩)
        rcases Finset.mem_insert.mp hmem with rfl | h'
        · exact hxu rfl
        · exact hxs (Finset.mem_singleton.mp h')
      have hsub : V.filter (C2.Adj x) ⊆ V'.filter (C2.Adj x) := fun w hw => by
        have hwV := (Finset.mem_filter.mp hw).1; have hxw := (Finset.mem_filter.mp hw).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hnv2 (h ▸ hxw),
          Finset.mem_erase.mpr ⟨fun h => hnv1 (h ▸ hxw), hwV⟩⟩, hxw⟩
      have h1 := Finset.card_le_card hsub; have h2 := hX_V x hxX; omega
    -- Pick `z ∈ (X.erase u0).erase xstar` and build `(u0, xstar)`-path `p` of length `2 * (k - 1) - 2` in `F` on `(X.erase z, V')`!
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxsu0, hxsX⟩), Finset.card_erase_of_mem hu0X, hXcard]; omega :
      0 < ((X.erase u0).erase xstar).card)
    have hzx : z ≠ xstar := (Finset.mem_erase.mp hz).1
    have hzu : z ≠ u0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
    have hzX : z ∈ X := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
    let Xz := X.erase z
    have hXz_sub : Xz ⊆ X := Finset.erase_subset _ _
    have hXz_card : Xz.card = k - 1 := by rw [Finset.card_erase_of_mem hzX, hXcard]
    have hXz_F : ∀ x ∈ Xz, V.card - lV - 2 ≤ (V'.filter (F.Adj x)).card := fun x hx => by
      have heq : V'.filter (F.Adj x) = V'.filter (C2.Adj x) := by
        ext w; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hw, h⟩ => ⟨hw, h.2⟩, fun ⟨hw, h⟩ => ⟨hw, hF_of_C2 x (hXz_sub hx) w hw h⟩⟩
      rw [heq]; exact hX_V' x (hXz_sub hx)
    obtain ⟨l, hl_len, hl_nd, hl_sub, hl_ch, hl_ne, hl_hd, hl_last⟩ :=
      hop_path_list (G := F) (hdisjXV'.mono_left hXz_sub) hXz_F
        (by rw [hXz_card, hV'card]; exact hopBool_sound (by omega) hBm1)
        (Finset.mem_erase.mpr ⟨hzu.symm, hu0X⟩) (Finset.mem_erase.mpr ⟨hzx.symm, hxsX⟩) hxsu0.symm
    obtain ⟨p, hp_sup⟩ := walk_of_isChain l hl_ne u0 xstar hl_ch hl_hd hl_last
    have hp_path : p.IsPath := by rw [SimpleGraph.Walk.isPath_def, hp_sup]; exact hl_nd
    have hp_len : p.length = 2 * (k - 1) - 2 := by
      have h1 := p.length_support; rw [hp_sup, hl_len, hXz_card] at h1; omega
    have hmax : ∀ p' : F.Walk u0 xstar, p'.IsPath → p'.length ≤ 2 * (k - 1) - 2 := fun p' hp' => by
      have := hpath_le_2k4 hu0X hxsX hv1u0 hv2xs p' hp'; omega
    have hpar_p : ∀ j ≤ p.length, (j % 2 = 0 → p.getVert j ∈ Xz) ∧ (j % 2 = 1 → p.getVert j ∈ V') := by
      intro j hj; induction j with
      | zero => exact ⟨fun _ => by rw [SimpleGraph.Walk.getVert_zero]; exact Finset.mem_erase.mpr ⟨hzu.symm, hu0X⟩, fun h => by omega⟩
      | succ j ih =>
        have ⟨ih0, ih1⟩ := ih (by omega)
        have hmem : p.getVert (j + 1) ∈ Xz ∪ V' := by
          have := walk_support_getElem p hj; rw [← this]
          exact hl_sub _ (hp_sup ▸ List.getElem_mem _)
        have hadj := p.adj_getVert_succ (by omega : j < p.length)
        rcases Finset.mem_union.mp hmem with hXz | hW
        · refine ⟨fun _ => hXz, fun hodd => ?_⟩
          exfalso; rcases hbip _ _ hadj with ⟨_, hW'⟩ | ⟨hW', _⟩
          · exact Finset.disjoint_left.mp hdisjXV' (hXz_sub hXz) hW'
          · exact Finset.disjoint_left.mp hdisjXV' (hXz_sub (ih0 (by omega))) hW'
        · refine ⟨fun hev => ?_, fun _ => hW⟩
          exfalso; rcases hbip _ _ hadj with ⟨hX', _⟩ | ⟨_, hX'⟩
          · exact Finset.disjoint_left.mp hdisjXV' hX' (ih1 (by omega))
          · exact Finset.disjoint_left.mp hdisjXV' hX' hW
    have hget_inj : ∀ a b, a ≤ p.length → b ≤ p.length → p.getVert a = p.getVert b → a = b := by
      intro a b ha hb heq
      have hga : p.support[a]'(by rw [p.length_support]; omega) = p.getVert a := walk_support_getElem p ha
      have hgb : p.support[b]'(by rw [p.length_support]; omega) = p.getVert b := walk_support_getElem p hb
      exact (List.Nodup.getElem_inj_iff hp_path.support_nodup).mp (by rw [hga, hgb, heq])
    let xv : Fin (k - 1) → Fin N := fun i => p.getVert (2 * i.val)
    let wv : Fin (k - 1 - 1) → Fin N := fun i => p.getVert (2 * i.val + 1)
    have hwv_inj : Function.Injective wv := fun a b hab => Fin.ext (by
      have := hget_inj (2 * a.val + 1) (2 * b.val + 1) (by omega) (by omega) hab; omega)
    let Win := Finset.univ.image wv
    have hWin_sub : Win ⊆ V' := Finset.image_subset_iff.mpr (fun i _ => (hpar_p (2 * i.val + 1) (by omega)).2 (by omega))
    have hWin_card : Win.card = k - 2 := by rw [Finset.card_image_of_injective _ hwv_inj, Finset.card_fin]; omega
    let Wout := V' \ Win
    have hWout_card : Wout.card = lV := by
      dsimp only [Wout]; rw [Finset.card_sdiff_of_subset hWin_sub, hV'card, hWin_card]; omega
    have hz_not_Xin : z ∉ Finset.univ.image xv := by
      intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      have hmem : z ∈ Xz := hi ▸ (hpar_p (2 * i.val) (by omega)).1 (by omega)
      exact (Finset.mem_erase.mp hmem).1 rfl
    obtain ⟨Yidx, hY_cov, hY_disj⟩ := bip_disjoint_ext F hdisjXV' hbip hu0X hxsX hxsu0.symm
      (by omega : 2 ≤ k - 1) p hp_path hp_len hmax hzX hz_not_Xin
    let Uset := insert z (Yidx.image (fun i : Fin (k - 1 - 1) => p.getVert (2 * i.val)))
    have hWout_F_eq : ∀ x ∈ X, Wout.filter (F.Adj x) = Wout.filter (C2.Adj x) := fun x hx => by
      ext w; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, h.2⟩, fun ⟨hw, h⟩ => ⟨hw, hF_of_C2 x hx w (Finset.mem_sdiff.mp hw).1 h⟩⟩
    have hpw : (Uset : Set (Fin N)).PairwiseDisjoint (fun u => Wout.filter (F.Adj u)) :=
      fun u hu v hv huv => hY_disj u hu v hv huv
    have hbi_le : (∑ u ∈ Uset, (Wout.filter (F.Adj u)).card) ≤ lV := by
      rw [← Finset.card_biUnion hpw, ← hWout_card]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
    -- Lower-bound `z`'s neighbours in `Wout`: `>= k - Yidx.card`!
    have hz_out : k - Yidx.card ≤ (Wout.filter (F.Adj z)).card := by
      rw [hWout_F_eq z hzX]
      have hsub : V'.filter (C2.Adj z) ⊆ Wout.filter (C2.Adj z) ∪ Yidx.image wv := fun w hw => by
        have hwV' := (Finset.mem_filter.mp hw).1; have hzw := (Finset.mem_filter.mp hw).2
        by_cases hwW : w ∈ Win
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwW
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hY_cov i (hF_of_C2 z hzX _ hwV' hzw), rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwV', hwW⟩, hzw⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_image_le (f := wv) (s := Yidx)
      have h3 := hother_V' z hzX hzu hzx; omega
    -- Lower-bound each `i ∈ Yidx`: `>= 2` if `i.val ≠ 0`, and `>= lV - hV_u0 >= 1` if `i.val = 0`!
    have hy_out : ∀ i ∈ Yidx, (if i.val = 0 then 1 else 2) ≤ (Wout.filter (F.Adj (p.getVert (2 * i.val)))).card := by
      intro i _
      have hyX : p.getVert (2 * i.val) ∈ X := hXz_sub ((hpar_p (2 * i.val) (by omega)).1 (by omega))
      rw [hWout_F_eq _ hyX]
      have hsub : V'.filter (C2.Adj (p.getVert (2 * i.val))) ⊆ Wout.filter (C2.Adj (p.getVert (2 * i.val))) ∪ Win := fun w hw => by
        by_cases hwW : w ∈ Win
        · exact Finset.mem_union_right _ hwW
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hwW⟩, (Finset.mem_filter.mp hw).2⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      split_ifs with hi0
      · have hyu0 : p.getVert (2 * i.val) = u0 := by rw [hi0, mul_zero, SimpleGraph.Walk.getVert_zero]
        rw [hyu0] at h1 ⊢
        have hu0_V' : V.card - hV_u0 - 2 ≤ (V'.filter (C2.Adj u0)).card := by
          have hsub' : V.filter (C2.Adj u0) ⊆ V'.filter (C2.Adj u0) ∪ ({v1, v2} : Finset (Fin N)) := fun w hw => by
            by_cases c1 : w = v1; · exact Finset.mem_union_right _ (c1 ▸ Finset.mem_insert_self _ _)
            · by_cases c2 : w = v2; · exact Finset.mem_union_right _ (c2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                  ⟨Finset.mem_erase.mpr ⟨c2, Finset.mem_erase.mpr ⟨c1, (Finset.mem_filter.mp hw).1⟩⟩, (Finset.mem_filter.mp hw).2⟩)
          have h2' := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
          have h3' : ({v1, v2} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two; omega
        omega
      · have hne_u0 : p.getVert (2 * i.val) ≠ u0 := fun h => by
          have := hget_inj (2 * i.val) 0 (by omega) (by omega) (h.trans (SimpleGraph.Walk.getVert_zero p).symm); omega
        have hne_xs : p.getVert (2 * i.val) ≠ xstar := fun h => by
          have := hget_inj (2 * i.val) p.length (by omega) le_rfl (h.trans (SimpleGraph.Walk.getVert_length p).symm); omega
        have h3 := hother_V' _ hyX hne_u0 hne_xs; omega
    have hz_not_img : z ∉ Yidx.image (fun i : Fin (k - 1 - 1) => p.getVert (2 * i.val)) := fun h => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact hz_not_Xin (Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, hi⟩)
    have hsum_eq : ∑ u ∈ Uset, (Wout.filter (F.Adj u)).card =
        (Wout.filter (F.Adj z)).card + ∑ i ∈ Yidx, (Wout.filter (F.Adj (p.getVert (2 * i.val)))).card := by
      dsimp only [Uset]
      rw [Finset.sum_insert hz_not_img, Finset.sum_image (fun a _ b _ hab =>
        Fin.ext (by have := hget_inj (2 * a.val) (2 * b.val) (by omega) (by omega) hab; omega))]
    have hsum_y : 2 * Yidx.card - 1 ≤ ∑ i ∈ Yidx, (Wout.filter (F.Adj (p.getVert (2 * i.val)))).card := by
      have hle := Finset.sum_le_sum hy_out
      have hif : ∑ i ∈ Yidx, (if i.val = 0 then (1 : ℕ) else 2) =
          if (⟨0, by omega⟩ : Fin (k - 1 - 1)) ∈ Yidx then 2 * Yidx.card - 1 else 2 * Yidx.card := by
        by_cases h0 : (⟨0, by omega⟩ : Fin (k - 1 - 1)) ∈ Yidx
        · rw [if_pos h0, ← Finset.insert_erase h0, Finset.sum_insert (Finset.notMem_erase _ _)]
          simp only [↓reduceIte]
          have hrest : ∑ i ∈ Yidx.erase ⟨0, by omega⟩, (if i.val = 0 then (1 : ℕ) else 2) = 2 * (Yidx.card - 1) := by
            calc ∑ i ∈ Yidx.erase ⟨0, by omega⟩, (if i.val = 0 then (1 : ℕ) else 2)
                = ∑ _i ∈ Yidx.erase ⟨0, by omega⟩, (2 : ℕ) := Finset.sum_congr rfl (fun i hi => by
                  have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
                  exact if_neg (fun h => hne (Fin.ext h)))
              _ = (Yidx.erase ⟨0, by omega⟩).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
              _ = 2 * (Yidx.card - 1) := by rw [Finset.card_erase_of_mem h0, mul_comm]
          rw [hrest, Finset.insert_erase h0]; have hpos : 0 < Yidx.card := Finset.card_pos.mpr ⟨_, h0⟩; omega
        · rw [if_neg h0]
          calc ∑ i ∈ Yidx, (if i.val = 0 then (1 : ℕ) else 2)
              = ∑ _i ∈ Yidx, (2 : ℕ) := Finset.sum_congr rfl (fun i hi =>
                if_neg (fun h => h0 (by convert hi; exact h.symm)))
            _ = Yidx.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
            _ = 2 * Yidx.card := mul_comm _ _
      split_ifs at hif <;> omega
    have hY_le : Yidx.card ≤ k - 2 := (Finset.card_le_univ Yidx).trans (by rw [Fintype.card_fin]; omega)
    -- Wait: if `Yidx.card = 0`, `k - 0 <= lV < k` contradiction; if `Yidx.card >= 1`, `(k - s) + (2*s - 1) = k + s - 1 >= k > lV` contradiction!
    omega

end Thm22aWout

/- === Bundled from Thm2_2a_Main.lean === -/

namespace Thm22aMain

open SimpleGraph Finset Thm2Common HopSpanning Thm2Thm41A Thm22aCore Thm22aEngines Thm22aWout
open scoped Classical

/- ### 1. Exact Arithmetic Package (`SideArith` + `decide` for `k <= 29` + Closed Form for `k >= 30`) -/

private def allNat (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range (hi + 1 - lo)).all (fun d => p (lo + d))

private lemma allNat_sound {lo hi : ℕ} {p : ℕ → Bool} (h : allNat lo hi p = true) :
    ∀ x, lo ≤ x → x ≤ hi → p x = true := by
  intro x hlo hhi
  unfold allNat at h
  rw [List.all_eq_true] at h
  have hd : x - lo ∈ List.range (hi + 1 - lo) := List.mem_range.mpr (by omega)
  have h1 := h (x - lo) hd
  rw [show lo + (x - lo) = x by omega] at h1
  exact h1

def SideArith (k wU wV lU lV hU0 hV0 heff : ℕ) : Prop :=
  let dU := wU - lU
  let dV := wV - lV
  3 ≤ dU ∧ 3 ≤ dV ∧
  hopBool (k - 1) (wV - 2) (dV - 2) = true ∧
  ((hopBool k (wU - 2) (dU - 2) = true ∧ hopBool (k - 1) (wU - 2) (dU - 2) = true ∧
    hU0 < k - 1 ∧ hV0 < k - 1) ∨
   (hopBool (k - 3) (wU - 2) (dU - 2) = true ∧ hU0 = 0 ∧ hV0 ≤ 1 ∧ heff ≤ 1 ∧
    k ≤ dV ∧ k - 2 ≤ dU ∧ 5 ≤ wU - 2 * lU ∧
    (dV = k → 2 ≤ lV ∧ (heff = 0 ∨ 3 ≤ lV)) ∧
    ∀ b : ℕ, dV ≤ b → b ≤ wV →
      let r := wV - b
      let E := (k - 1) * lV + hV0 - (k - 1) * r
      let b0 := if b = k then k else b - 1
      ∀ t : ℕ, 1 ≤ t → t ≤ k + 1 - (dU - 1) →
        (t = 1 ∧ 4 ≤ b0 - hV0) ∨
        (2 ≤ t ∧
          let m_hi := min lV (E / (k - t + 1))
          let m_2 := min lV (E / (k - t + 2))
          t + 3 ≤ b0 - m_hi ∧ t + 3 ≤ b0 - hV0 ∧ t + 2 ≤ b0 - hV0 - m_hi ∧
          (t ≤ 3 ∨ t + 2 ≤ b0 - m_2 - m_hi)))) ∧
  (hopBool k (wV - 2) (dV - 2) = true ∨
   (dV = k ∧ 2 ≤ lV ∧ lV < k ∧ hV0 ≤ 1 ∧ heff ≤ 1 ∧
    hopBool (k - 2) (wU + lV - 4) (wU + lV - lU - heff - hV0 - 4) = true ∧
    2 ≤ wU - 2 - hU0 - lU ∧
    k + 2 ≤ (wU + lV) - ((k - 1) * (lU + heff + hV0)) / (k - 2) ∧
    6 + (lU + heff + hV0) + ((k - 1) * (lU + heff + hV0)) / (k - 2) ≤ wU + lV ∧
    (hV0 = 1 →
      hU0 = 0 ∧
      hopBool (k - 3) (wU + lV - 5) (wU + lV - lU - heff - 5) = true ∧
      3 ≤ wU - 2 - 2 * lU ∧
      k + 2 ≤ (wU + lV) - ((k - 2) * (lU + heff)) / (k - 3) ∧
      6 + (lU + heff) + ((k - 2) * (lU + heff)) / (k - 3) ≤ wU + lV)))

private def checkSideBool (k wU wV lU lV hU0 hV0 heff : ℕ) : Bool :=
  let dU := wU - lU
  let dV := wV - lV
  let base := decide (3 ≤ dU ∧ 3 ≤ dV) && hopBool (k - 1) (wV - 2) (dV - 2)
  let std := hopBool k (wU - 2) (dU - 2) && hopBool (k - 1) (wU - 2) (dU - 2) &&
    decide (hU0 < k - 1 ∧ hV0 < k - 1)
  let fb := hopBool (k - 3) (wU - 2) (dU - 2) &&
    decide (hU0 = 0 ∧ hV0 ≤ 1 ∧ heff ≤ 1 ∧ k ≤ dV ∧ k - 2 ≤ dU ∧ 5 ≤ wU - 2 * lU ∧
      (dV = k → 2 ≤ lV ∧ (heff = 0 ∨ 3 ≤ lV))) &&
    allNat dV wV (fun b =>
      let r := wV - b
      let E := (k - 1) * lV + hV0 - (k - 1) * r
      let b0 := if b = k then k else b - 1
      allNat 1 (k + 1 - (dU - 1)) (fun t =>
        if t = 1 then decide (4 ≤ b0 - hV0)
        else
          let m_hi := min lV (E / (k - t + 1))
          let m_2 := min lV (E / (k - t + 2))
          decide (2 ≤ t ∧ t + 3 ≤ b0 - m_hi ∧ t + 3 ≤ b0 - hV0 ∧
            t + 2 ≤ b0 - hV0 - m_hi ∧ (t ≤ 3 ∨ t + 2 ≤ b0 - m_2 - m_hi))))
  let wout := hopBool k (wV - 2) (dV - 2) ||
    (decide (dV = k ∧ 2 ≤ lV ∧ lV < k ∧ hV0 ≤ 1 ∧ heff ≤ 1 ∧
      2 ≤ wU - 2 - hU0 - lU ∧
      k + 2 ≤ (wU + lV) - ((k - 1) * (lU + heff + hV0)) / (k - 2) ∧
      6 + (lU + heff + hV0) + ((k - 1) * (lU + heff + hV0)) / (k - 2) ≤ wU + lV) &&
     hopBool (k - 2) (wU + lV - 4) (wU + lV - lU - heff - hV0 - 4) &&
     (if hV0 = 1 then
       decide (hU0 = 0 ∧ 3 ≤ wU - 2 - 2 * lU ∧
         k + 2 ≤ (wU + lV) - ((k - 2) * (lU + heff)) / (k - 3) ∧
         6 + (lU + heff) + ((k - 2) * (lU + heff)) / (k - 3) ≤ wU + lV) &&
       hopBool (k - 3) (wU + lV - 5) (wU + lV - lU - heff - 5)
      else true))
  base && (std || fb) && wout

private lemma checkSideBool_sound {k wU wV lU lV hU0 hV0 heff : ℕ}
    (h : checkSideBool k wU wV lU lV hU0 hV0 heff = true) :
    SideArith k wU wV lU lV hU0 hV0 heff := by
  unfold checkSideBool at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hcl⟩, hwo⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rcases hcl with ⟨⟨ha, hb⟩, hc, hd⟩ | ⟨⟨ha, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩, hall⟩
    · exact Or.inl ⟨ha, hb, hc, hd⟩
    · refine Or.inr ⟨ha, hb1, hb2, hb3, hb4, hb5, hb6, hb7, fun b hbl hbu t htl htu => ?_⟩
      have hb_ok := allNat_sound hall b hbl hbu
      have ht_ok := allNat_sound hb_ok t htl htu
      by_cases ht1 : t = 1
      · simp only [ht1, ↓reduceIte, decide_eq_true_eq] at ht_ok
        exact Or.inl ⟨ht1, ht_ok⟩
      · simp only [ht1, ↓reduceIte, decide_eq_true_eq] at ht_ok
        exact Or.inr ht_ok
  · rcases hwo with hkV | ⟨⟨⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8⟩, hA1h⟩, hB⟩
    · exact Or.inl hkV
    · refine Or.inr ⟨hw1, hw2, hw3, hw4, hw5, hA1h, hw6, hw7, hw8, fun h1' => ?_⟩
      simp only [h1', ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hB
      exact ⟨hB.1.1, hB.2, hB.1.2.1, hB.1.2.2.1, hB.1.2.2.2⟩

private def checkRow2a (k s h heff : ℕ) : Bool :=
  let W := s - 2
  let dW := (s - h + 1) / 2 - 2
  let g := W - 2 * dW
  allNat 0 (g + 2) (fun eA =>
    let wA := dW + eA
    let wB := W - wA
    let lU1 := g + 4
    let lV1 := g + 4 - eA + heff
    let lU2 := min (g + 4) (max 3 (2 + h + eA)) + heff
    let lV2 := (if eA = g + 2 ∧ h = 1 then 2 else g + 3 - eA) + heff
    checkSideBool k wA wB lU1 lV1 0 h heff &&
    checkSideBool k wA wB lU2 lV2 (2 + h) (g + 2 - eA) heff)

private def check2a_small : Bool :=
  checkRow2a 13 37 0 0 &&
  allNat 14 16 (fun k => checkRow2a k (3 * k) 1 1) &&
  allNat 0 1 (fun h => checkRow2a 13 38 h 0) &&
  allNat 17 29 (fun k => allNat ((29 * k + 10) / 10) (3 * k) (fun s => checkRow2a k s 1 1))

private lemma check2a_small_true : check2a_small = true := by decide

private lemma hopBool_large_helper {k r w l : ℕ} (hk30 : 30 ≤ k) (hr1 : k - 1 ≤ r) (hr2 : r ≤ k)
    (hw_le : w ≤ 3 * k) (hl_le : l ≤ 8) (hd_lb : 29 * k ≤ 20 * (w - l) + 209) :
    hopBool r (w - 2) (w - l - 2) = true := by
  have hd_ge : 30 ≤ w - l := by omega
  apply hopBool_of_large (by omega)
  intro _
  have h1 : 20 * (w - l) + 209 ≥ 29 * k := by omega
  have h2 : (r - 1) * (20 * (w - l)) + (r - 1) * 209 ≥ (r - 1) * (29 * k) := by
    have := Nat.mul_le_mul_left (r - 1) h1
    rw [mul_add] at this; exact this
  have h3 : 20 * ((w - 2) + 2 + (r - 1) * r) < 20 * ((r - 1) * (w - l - 2 + 2) + r) := by
    have h4 : w - 2 + 2 = w := by omega
    have h5 : w - l - 2 + 2 = w - l := by omega
    have h6 : r = (r - 1) + 1 := by omega
    have h7 : 20 * ((r - 1) * (w - l)) = (r - 1) * (20 * (w - l)) := by ring
    have h8 : k ≤ r + 1 := by omega
    have h9 : 28 ≤ r - 1 := by omega
    rw [h4, h5]
    nlinarith
  omega

private lemma arith2a_all {k s h heff eA : ℕ}
    (hvalid :
      (17 ≤ k ∧ h = 1 ∧ heff = 1 ∧ 29 * k + 1 ≤ 10 * s ∧ s ≤ 3 * k) ∨
      (k = 13 ∧ s = 37 ∧ h = 0 ∧ heff = 0) ∨
      ((k = 14 ∨ k = 15 ∨ k = 16) ∧ s = 3 * k ∧ h = 1 ∧ heff = 1) ∨
      (k = 13 ∧ s = 38 ∧ h ≤ 1 ∧ heff = 0))
    (heA : eA ≤ (s - 2) - 2 * ((s - h + 1) / 2 - 2) + 2) :
    let W := s - 2
    let dW := (s - h + 1) / 2 - 2
    let g := W - 2 * dW
    let wA := dW + eA
    let wB := W - wA
    SideArith k wA wB (g + 4) (g + 4 - eA + heff) 0 h heff ∧
    SideArith k wA wB (min (g + 4) (max 3 (2 + h + eA)) + heff)
      ((if eA = g + 2 ∧ h = 1 then 2 else g + 3 - eA) + heff) (2 + h) (g + 2 - eA) heff := by
  have hsm := check2a_small_true
  unfold check2a_small at hsm
  simp only [Bool.and_eq_true] at hsm
  obtain ⟨⟨⟨hB2, hB3⟩, hB4⟩, hB1⟩ := hsm
  have fromRow : ∀ (hrow : checkRow2a k s h heff = true),
      let W := s - 2; let dW := (s - h + 1) / 2 - 2; let g := W - 2 * dW
      let wA := dW + eA; let wB := W - wA
      SideArith k wA wB (g + 4) (g + 4 - eA + heff) 0 h heff ∧
      SideArith k wA wB (min (g + 4) (max 3 (2 + h + eA)) + heff)
        ((if eA = g + 2 ∧ h = 1 then 2 else g + 3 - eA) + heff) (2 + h) (g + 2 - eA) heff := by
    intro hrow
    unfold checkRow2a at hrow
    have h1 := allNat_sound hrow eA (Nat.zero_le _) heA
    simp only [Bool.and_eq_true] at h1
    exact ⟨checkSideBool_sound h1.1, checkSideBool_sound h1.2⟩
  rcases hvalid with ⟨hk17, hh1, hheff1, hs_lb, hs_ub⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨hk3, hs3k, hh1, hheff1⟩ | ⟨rfl, rfl, hh1, rfl⟩
  · by_cases hk29 : k ≤ 29
    · have hk_ok := allNat_sound hB1 k hk17 hk29
      have hs_ok := allNat_sound hk_ok s (by omega) hs_ub
      subst hh1; subst hheff1; exact fromRow hs_ok
    · -- `30 ≤ k`: pure Standard Case on BOTH `M1` & `M2` and BOTH sides!
      have hk30 : 30 ≤ k := by omega
      subst hh1; subst hheff1
      dsimp only
      set W := s - 2; set dW := (s - 1 + 1) / 2 - 2; set g := W - 2 * dW
      set wA := dW + eA; set wB := W - wA
      have hg_rng : 2 ≤ g ∧ g ≤ 3 := by omega
      have hdW_lb : 29 * k ≤ 20 * dW + 49 := by omega
      have hwA_le : wA ≤ 3 * k := by omega
      have hwB_le : wB ≤ 3 * k := by omega
      have hif_le : (if eA = g + 2 ∧ 1 = 1 then 2 else g + 3 - eA) ≤ 6 := by split_ifs <;> omega
      have hwB_lV2 : dW - 6 ≤ wB - ((if eA = g + 2 ∧ 1 = 1 then 2 else g + 3 - eA) + 1) := by
        split_ifs <;> omega
      constructor
      · refine ⟨by omega, by omega,
          hopBool_large_helper hk30 le_rfl (by omega) hwB_le (by omega) (by omega),
          Or.inl ⟨hopBool_large_helper hk30 (by omega) le_rfl hwA_le (by omega) (by omega),
                  hopBool_large_helper hk30 le_rfl (by omega) hwA_le (by omega) (by omega), by omega, by omega⟩,
          Or.inl (hopBool_large_helper hk30 (by omega) le_rfl hwB_le (by omega) (by omega))⟩
      · refine ⟨by omega, by omega,
          hopBool_large_helper hk30 le_rfl (by omega) hwB_le (by omega) (by omega),
          Or.inl ⟨hopBool_large_helper hk30 (by omega) le_rfl hwA_le (by omega) (by omega),
                  hopBool_large_helper hk30 le_rfl (by omega) hwA_le (by omega) (by omega), by omega, by omega⟩,
          Or.inl (hopBool_large_helper hk30 (by omega) le_rfl hwB_le (by omega) (by omega))⟩
  · exact fromRow hB2
  · subst hs3k; subst hh1; subst hheff1
    exact fromRow (allNat_sound hB3 k (by omega) (by omega))
  · exact fromRow (allNat_sound hB4 h (Nat.zero_le _) hh1)

/- ### 2. Unified Side Dispatcher (`run_side_2a`) -/

private lemma run_side_2a {N k lU lV hU_u0 hV_u0 h_eff : ℕ} (hk13 : 13 ≤ k)
    {C1 C2 G : SimpleGraph (Fin N)}
    (hnoC1 : ¬ (cycleGraph (2 * k + 1) ⊑ C1)) (hnoC2 : ¬ (cycleGraph (2 * k + 1) ⊑ C2))
    {S U V X : Finset (Fin N)} {u0 : Fin N}
    (hcov : ∀ u v, u ≠ v → C1.Adj u v ∨ C2.Adj u v ∨ G.Adj u v)
    (hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C1.Adj u v ∨ C2.Adj u v)
    (hdisjC : ∀ u v, ¬ (C1.Adj u v ∧ C2.Adj u v))
    (hSge : 2 * k + 3 ≤ S.card)
    (hUS : U ⊆ S) (hVS : V ⊆ S) (hdisjUV : Disjoint U V) (hdisjSX : Disjoint S X)
    (hXcard : X.card = k) (hu0X : u0 ∈ X)
    (hGh : ∀ x ∈ X.erase u0, (S.filter (G.Adj x)).card ≤ h_eff)
    (hu0_U : U.card - hU_u0 ≤ (U.filter (C1.Adj u0)).card)
    (hu0_V : V.card - hV_u0 ≤ (V.filter (C2.Adj u0)).card)
    (hX_U : ∀ x ∈ X, U.card - lU ≤ (U.filter (C1.Adj x)).card)
    (hX_V : ∀ x ∈ X, V.card - lV ≤ (V.filter (C2.Adj x)).card)
    (har : SideArith k U.card V.card lU lV hU_u0 hV_u0 h_eff) :
    CleanBip2 k C1 C2 S := by
  obtain ⟨hU_min3, hV_min3, hBm1, hcl_ar, hwo_ar⟩ := har
  let Vstar := V.filter (fun v => 2 ≤ (X.filter (C2.Adj v)).card)
  by_cases hVcl : ∀ u ∈ Vstar, ∀ v ∈ Vstar, u ≠ v → C1.Adj u v
  · exact subcase_2a_clique_side hk13 hnoC1 hnoC2 hcov hS_cov hdisjC hSge hUS hVS hdisjUV hdisjSX
      hXcard hu0X hGh hu0_U hu0_V hX_U hX_V hVcl hBm1 hU_min3 hV_min3 hcl_ar
  · rcases hwo_ar with hVk_hop | ⟨hV_eqk, hlV2, hlVk, hhV1, hheff1, hA1_hop, hA1_comm, hA1_star, hA1_pad, hB_cond⟩
    · exfalso
      exact hVcl (clique_of_hop_k (by omega) hnoC2
        (fun u hu v hv hne => (hS_cov u hu v hv hne).symm) hVS
        (hdisjSX.mono_left hVS).symm hXcard (fun x hx => by have := hX_V x hx; omega) hVk_hop)
    · push Not at hVcl
      obtain ⟨v1, hv1, v2, hv2, hv12, hnC1⟩ := hVcl
      have hC2_v12 : C2.Adj v1 v2 :=
        (hS_cov v1 (hVS (Finset.mem_filter.mp hv1).1) v2 (hVS (Finset.mem_filter.mp hv2).1) hv12).resolve_left hnC1
      exact subcase_2a_wout hk13 hnoC1 hnoC2 hcov hS_cov hdisjC hSge hUS hVS hdisjUV hdisjSX
        hXcard hu0X hGh hu0_U hu0_V hX_U hX_V ⟨v1, hv1, v2, hv2, hv12, hC2_v12⟩
        hV_eqk hlV2 hlVk hhV1 hheff1 hBm1 hA1_hop hA1_comm hA1_star hA1_pad hB_cond

/- ### 3. Main Theorem for `H3.R1.H2.R1.H2.R1.H1` -/

lemma subcase_2a_h1_main :
    ∀ (N k h eA : ℕ), 13 ≤ k → h ≤ 1 →
    ∀ (R B G : SimpleGraph (Fin N)) (S M W A B0 M1 M2 : Finset (Fin N)) (z0 y0 : Fin N),
    let dW := (S.card - h + 1) / 2 - 2
    let g := W.card - 2 * dW
    (∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) →
    (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v) ∧ ¬ (R.Adj u v ∧ G.Adj u v) ∧ ¬ (B.Adj u v ∧ G.Adj u v)) →
    Disjoint S M → (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → (∀ x ∈ M, (S.filter (G.Adj x)).card ≤ h) →
    2 * k + 3 ≤ S.card → S.card ≤ 3 * k → 2 * k + 1 ≤ M.card →
    W ⊆ S → W.card = S.card - 2 → A = W.filter (R.Adj z0) → B0 = W \ A →
    A.card = dW + eA → eA ≤ g + 2 → z0 ∈ M1 → y0 ∈ M2 →
    (A.filter (R.Adj y0)).card ≤ 2 → dW ≤ (W.filter (R.Adj y0)).card →
    M1 = M.filter (fun x => (B0.filter (R.Adj x)).card ≤ g + 4 - eA ∧ A.card - (g + 4) ≤ (A.filter (R.Adj x)).card) →
    M2 = M.filter (fun y => (A.filter (R.Adj y)).card ≤ min (g + 4) (max 3 (2 + h + eA)) ∧
      (B0.filter (B.Adj y)).card ≤ if eA = g + 2 ∧ h = 1 then 2 else g + 3 - eA) →
    (((17 ≤ k ∧ h = 1 ∧ 29 * k + 1 ≤ 10 * S.card) ∨ (k = 13 ∧ S.card = 37 ∧ M.card = 29 ∧ h = 0) ∨
      (k ∈ ({14, 15, 16} : Finset ℕ) ∧ S.card = 3 * k ∧ h = 1)) ∧ (k ≤ M1.card ∨ k ≤ M2.card) ∨
     (k = 13 ∧ S.card = 38 ∧ M.card = 29 ∧ ∃ M0 : Finset (Fin N), M0 ⊆ M ∧ 15 ≤ M0.card ∧
      (∀ x ∈ M0, ∀ v ∈ S, ¬ G.Adj x v) ∧ (13 ≤ (M1 ∩ M0).card ∨ 13 ≤ (M2 ∩ M0).card))) →
    ¬ (cycleGraph (2 * k + 1) ⊑ R) → ¬ (cycleGraph (2 * k + 1) ⊑ B) →
    CleanBip2 k R B S := by
  intro N k h eA hk13 hh1 R B G S M W A B0 M1 M2 z0 y0 dW g
    hcov hdisj hSM hSind hGh hSge hSle _hMge hWS hWcard hAeq hB0eq
    hAcard heA hz0 hy0 hyA hyW hM1eq hM2eq hbr hnoR hnoB
  have hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v := fun u hu v hv huv =>
    (hcov u v huv).imp_right (fun h' => h'.resolve_right (hSind u hu v hv))
  have hdisjC : ∀ u v, ¬ (R.Adj u v ∧ B.Adj u v) := fun u v => (hdisj u v).1
  have hAS : A ⊆ S := (hAeq ▸ Finset.filter_subset _ W).trans hWS
  have hB0S : B0 ⊆ S := (hB0eq ▸ Finset.sdiff_subset).trans hWS
  have hdisjAB0 : Disjoint A B0 := by rw [hB0eq]; exact Finset.disjoint_sdiff
  have hB0card : B0.card = W.card - A.card := by
    rw [hB0eq, Finset.card_sdiff_of_subset (hAeq ▸ Finset.filter_subset _ W)]
  have hM1M : M1 ⊆ M := hM1eq ▸ Finset.filter_subset _ M
  have hM2M : M2 ⊆ M := hM2eq ▸ Finset.filter_subset _ M
  -- Extract unified `(heff, M1', M2')` with `M1' ⊆ M1, M2' ⊆ M2`, `k ≤ M1'.card ∨ k ≤ M2'.card`, and `SideArith`!
  have hpkg : ∃ (heff : ℕ) (M1' M2' : Finset (Fin N)),
      M1' ⊆ M1 ∧ M2' ⊆ M2 ∧
      (∀ x ∈ M1', (S.filter (G.Adj x)).card ≤ heff) ∧
      (∀ y ∈ M2', (S.filter (G.Adj y)).card ≤ heff) ∧
      (k ≤ M1'.card ∨ k ≤ M2'.card) ∧
      SideArith k A.card B0.card (g + 4) (g + 4 - eA + heff) 0 h heff ∧
      SideArith k A.card B0.card (min (g + 4) (max 3 (2 + h + eA)) + heff)
        ((if eA = g + 2 ∧ h = 1 then 2 else g + 3 - eA) + heff) (2 + h) (g + 2 - eA) heff := by
    have hW_sub : W.card = S.card - 2 := hWcard
    have hA_sub : A.card = dW + eA := hAcard
    have hB_sub : B0.card = (S.card - 2) - (dW + eA) := by rw [hB0card, hWcard, hAcard]
    have hg_eq : g = (S.card - 2) - 2 * ((S.card - h + 1) / 2 - 2) := by
      dsimp only [g, dW]; rw [hWcard]
    rcases hbr with ⟨hbr123, hsz⟩ | ⟨hk13', hS38, _hM29, M0, hM0M, _hM0card, hM0G, hsz⟩
    · refine ⟨h, M1, M2, Finset.Subset.refl _, Finset.Subset.refl _,
        fun x hx => hGh x (hM1M hx), fun y hy => hGh y (hM2M hy), hsz, ?_⟩
      have hval :
          (17 ≤ k ∧ h = 1 ∧ h = 1 ∧ 29 * k + 1 ≤ 10 * S.card ∧ S.card ≤ 3 * k) ∨
          (k = 13 ∧ S.card = 37 ∧ h = 0 ∧ h = 0) ∨
          ((k = 14 ∨ k = 15 ∨ k = 16) ∧ S.card = 3 * k ∧ h = 1 ∧ h = 1) ∨
          (k = 13 ∧ S.card = 38 ∧ h ≤ 1 ∧ h = 0) := by
        rcases hbr123 with ⟨a, b, c⟩ | ⟨a, b, _, c⟩ | ⟨a, b, c⟩
        · exact Or.inl ⟨a, b, b, c, hSle⟩
        · exact Or.inr (Or.inl ⟨a, b, c, c⟩)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at a
          exact Or.inr (Or.inr (Or.inl ⟨a, b, c, c⟩))
      have har := arith2a_all (eA := eA) hval (by rw [← hg_eq]; exact heA)
      dsimp only at har
      rw [← hB_sub, ← hA_sub, ← hg_eq] at har
      exact har
    · refine ⟨0, M1 ∩ M0, M2 ∩ M0, Finset.inter_subset_left, Finset.inter_subset_left,
        fun x hx => by
          have : S.filter (G.Adj x) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v hv =>
            hM0G x (Finset.mem_inter.mp hx).2 v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2)
          rw [this, Finset.card_empty],
        fun y hy => by
          have : S.filter (G.Adj y) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v hv =>
            hM0G y (Finset.mem_inter.mp hy).2 v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2)
          rw [this, Finset.card_empty],
        by omega, ?_⟩
      have har := arith2a_all (k := k) (s := S.card) (h := h) (heff := 0) (eA := eA)
        (Or.inr (Or.inr (Or.inr ⟨hk13', hS38, hh1, rfl⟩))) (by rw [← hg_eq]; exact heA)
      dsimp only at har
      rw [← hB_sub, ← hA_sub, ← hg_eq] at har
      exact har
  obtain ⟨heff, M1', M2', hM1'_sub, hM2'_sub, hM1'_G, hM2'_G, hM_or, har1, har2⟩ := hpkg
  rcases hM_or with hM1_ge | hM2_ge
  · -- `M1` side: `C1 := R, C2 := B, U := A, V := B0, u0 := z0`!
    have hM1'_er : k - 1 ≤ (M1'.erase z0).card := by
      have := Finset.pred_card_le_card_erase (a := z0) (s := M1'); omega
    obtain ⟨X0, hX0_sub, hX0_card⟩ := Finset.exists_subset_card_eq hM1'_er
    let X := insert z0 X0
    have hz0_nX0 : z0 ∉ X0 := fun h => (Finset.mem_erase.mp (hX0_sub h)).1 rfl
    have hXcard : X.card = k := by rw [Finset.card_insert_of_notMem hz0_nX0, hX0_card]; omega
    have hX_M1 : X ⊆ M1 := Finset.insert_subset_iff.mpr ⟨hz0, hX0_sub.trans ((Finset.erase_subset _ _).trans hM1'_sub)⟩
    have hXer_eq : X.erase z0 = X0 := Finset.erase_insert hz0_nX0
    have hz0_A : A.card - 0 ≤ (A.filter (R.Adj z0)).card := by
      have hfeq : A.filter (R.Adj z0) = A := Finset.filter_true_of_mem (fun a ha => (Finset.mem_filter.mp (hAeq ▸ ha)).2)
      rw [hfeq]; omega
    have hz0_B0 : B0.card - h ≤ (B0.filter (B.Adj z0)).card := by
      have hsub : B0 ⊆ B0.filter (B.Adj z0) ∪ S.filter (G.Adj z0) := fun b hb => by
        have hbW : b ∈ W := (Finset.mem_sdiff.mp (hB0eq ▸ hb)).1
        have hnbA : b ∉ A := (Finset.mem_sdiff.mp (hB0eq ▸ hb)).2
        have hnR : ¬ R.Adj z0 b := fun hR => hnbA (hAeq ▸ Finset.mem_filter.mpr ⟨hbW, hR⟩)
        have hne : z0 ≠ b := fun h' => Finset.disjoint_left.mp hSM (hB0S hb) (h' ▸ hM1M hz0)
        rcases (hcov z0 b hne).resolve_left hnR with hB | hG
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hB⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB0S hb, hG⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := hGh z0 (hM1M hz0); omega
    have hX_A : ∀ x ∈ X, A.card - (g + 4) ≤ (A.filter (R.Adj x)).card := fun x hx =>
      (Finset.mem_filter.mp (hM1eq ▸ hX_M1 hx)).2.2
    have hX_B0 : ∀ x ∈ X, B0.card - (g + 4 - eA + heff) ≤ (B0.filter (B.Adj x)).card := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx0
      · omega
      · have hsub : B0 ⊆ B0.filter (B.Adj x) ∪ B0.filter (R.Adj x) ∪ S.filter (G.Adj x) := fun b hb => by
          have hne : x ≠ b := fun h' => Finset.disjoint_left.mp hSM (hB0S hb) (h' ▸ hM1M (hX_M1 hx))
          rcases hcov x b hne with hR | hB | hG
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hR⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hB⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB0S hb, hG⟩)
        have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have h2 := (Finset.mem_filter.mp (hM1eq ▸ hX_M1 hx)).2.1
        have h3 := hM1'_G x (Finset.mem_of_mem_erase (hX0_sub hx0)); omega
    exact run_side_2a hk13 hnoR hnoB hcov hS_cov hdisjC hSge hAS hB0S hdisjAB0
      (hSM.mono_right (hX_M1.trans hM1M)) hXcard (Finset.mem_insert_self _ _)
      (fun x hx => hM1'_G x (Finset.mem_of_mem_erase (hX0_sub (hXer_eq ▸ hx))))
      hz0_A hz0_B0 hX_A hX_B0 har1
  · -- `M2` side: `C1 := B, C2 := R, U := A, V := B0, u0 := y0`!
    have hM2'_er : k - 1 ≤ (M2'.erase y0).card := by
      have := Finset.pred_card_le_card_erase (a := y0) (s := M2'); omega
    obtain ⟨X0, hX0_sub, hX0_card⟩ := Finset.exists_subset_card_eq hM2'_er
    let X := insert y0 X0
    have hy0_nX0 : y0 ∉ X0 := fun h => (Finset.mem_erase.mp (hX0_sub h)).1 rfl
    have hXcard : X.card = k := by rw [Finset.card_insert_of_notMem hy0_nX0, hX0_card]; omega
    have hX_M2 : X ⊆ M2 := Finset.insert_subset_iff.mpr ⟨hy0, hX0_sub.trans ((Finset.erase_subset _ _).trans hM2'_sub)⟩
    have hXer_eq : X.erase y0 = X0 := Finset.erase_insert hy0_nX0
    have hy0_A : A.card - (2 + h) ≤ (A.filter (B.Adj y0)).card := by
      have hsub : A ⊆ A.filter (B.Adj y0) ∪ A.filter (R.Adj y0) ∪ S.filter (G.Adj y0) := fun a ha => by
        have hne : y0 ≠ a := fun h' => Finset.disjoint_left.mp hSM (hAS ha) (h' ▸ hM2M hy0)
        rcases hcov y0 a hne with hR | hB | hG
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hR⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hB⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hAS ha, hG⟩)
      have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have h2 := hGh y0 (hM2M hy0); omega
    have hy0_B0 : B0.card - (g + 2 - eA) ≤ (B0.filter (R.Adj y0)).card := by
      have hsub : W.filter (R.Adj y0) ⊆ A.filter (R.Adj y0) ∪ B0.filter (R.Adj y0) := fun w hw => by
        have hwW := (Finset.mem_filter.mp hw).1; have hR := (Finset.mem_filter.mp hw).2
        by_cases hwA : w ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwA, hR⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB0eq ▸ Finset.mem_sdiff.mpr ⟨hwW, hwA⟩, hR⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      clear * - h1 hB0card hWcard hAcard hSge hk13 hh1 hyA hyW heA
      dsimp only [g, dW] at *; omega
    have hX_A : ∀ y ∈ X, A.card - (min (g + 4) (max 3 (2 + h + eA)) + heff) ≤ (A.filter (B.Adj y)).card := fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hy0'
      · omega
      · have hsub : A ⊆ A.filter (B.Adj y) ∪ A.filter (R.Adj y) ∪ S.filter (G.Adj y) := fun a ha => by
          have hne : y ≠ a := fun h' => Finset.disjoint_left.mp hSM (hAS ha) (h' ▸ hM2M (hX_M2 hy))
          rcases hcov y a hne with hR | hB | hG
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hR⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hB⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hAS ha, hG⟩)
        have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have h2 := (Finset.mem_filter.mp (hM2eq ▸ hX_M2 hy)).2.1
        have h3 := hM2'_G y (Finset.mem_of_mem_erase (hX0_sub hy0')); omega
    have hX_B0 : ∀ y ∈ X, B0.card - ((if eA = g + 2 ∧ h = 1 then 2 else g + 3 - eA) + heff) ≤ (B0.filter (R.Adj y)).card := fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hy0'
      · split_ifs <;> omega
      · have hsub : B0 ⊆ B0.filter (R.Adj y) ∪ B0.filter (B.Adj y) ∪ S.filter (G.Adj y) := fun b hb => by
          have hne : y ≠ b := fun h' => Finset.disjoint_left.mp hSM (hB0S hb) (h' ▸ hM2M (hX_M2 hy))
          rcases hcov y b hne with hR | hB | hG
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hR⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hB⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB0S hb, hG⟩)
        have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have h2 := (Finset.mem_filter.mp (hM2eq ▸ hX_M2 hy)).2.2
        have h3 := hM2'_G y (Finset.mem_of_mem_erase (hX0_sub hy0')); omega
    obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ :=
      run_side_2a hk13 hnoB hnoR
        (fun u v huv => (hcov u v huv).elim (fun h' => Or.inr (Or.inl h')) (fun h' => h'.elim Or.inl (fun h'' => Or.inr (Or.inr h''))))
        (fun u hu v hv huv => (hS_cov u hu v hv huv).symm)
        (fun u v ⟨h1', h2'⟩ => hdisjC u v ⟨h2', h1'⟩)
        hSge hAS hB0S hdisjAB0 (hSM.mono_right (hX_M2.trans hM2M)) hXcard (Finset.mem_insert_self _ _)
        (fun y hy => hM2'_G y (Finset.mem_of_mem_erase (hX0_sub (hXer_eq ▸ hy))))
        hy0_A hy0_B0 hX_A hX_B0 har2
    exact ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7.symm⟩

end Thm22aMain

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 :=
  Thm22aMain.subcase_2a_h1_main
