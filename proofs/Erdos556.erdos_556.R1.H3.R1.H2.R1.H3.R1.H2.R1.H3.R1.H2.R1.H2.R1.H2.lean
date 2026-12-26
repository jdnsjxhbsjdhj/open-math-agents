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

/- === Bundled from Thm2_2a_Core.lean === -/

namespace Thm22aCore

open SimpleGraph Finset Thm2Common HopSpanning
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

/- ### 3. Universal-Vertex Bipartite Hopping Lemma (`hop_path_list_with_univ`) -/

set_option maxHeartbeats 1200000 in
/-- Universal-vertex bipartite hopping lemma: if `|X| >= 2`, `|X| <= d + 1`, `W.card + 1 <= 2 * d`,
`z0 ∈ X` is adjacent to ALL of `W`, and every `x ∈ X` has `d <= |N_G(x) ∩ W|`, then for ANY
`x1 ≠ x2 ∈ X`, there is an `X`-spanning `G`-path in `X ∪ W` from `x1` to `x2` (`2 * |X| - 1` vertices)! -/
lemma hop_path_list_with_univ {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {X W : Finset (Fin N)} (hdisj : Disjoint X W)
    {z0 : Fin N} (hz0X : z0 ∈ X) (hz0_all : ∀ w ∈ W, G.Adj z0 w)
    {d : ℕ} (hdeg : ∀ x ∈ X, d ≤ (W.filter (G.Adj x)).card)
    (hr2 : 2 ≤ X.card) (hrd : X.card ≤ d + 1) (hw2d : W.card + 1 ≤ 2 * d)
    {x1 x2 : Fin N} (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hx12 : x1 ≠ x2) :
    ∃ l : List (Fin N), l.length = 2 * X.card - 1 ∧ l.Nodup ∧
      (∀ z ∈ l, z ∈ X ∪ W) ∧ l.IsChain G.Adj ∧
      ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2 := by
  let F : SimpleGraph (Fin N) := {
    Adj := fun u v => ((u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) ∧ G.Adj u v
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm.imp And.symm And.symm, h2.symm⟩⟩
    loopless := ⟨fun _ ⟨_, h2⟩ => G.loopless.irrefl _ h2⟩
  }
  have hbip : ∀ u v : Fin N, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X) := fun _ _ h => h.1
  have hF_of_G : ∀ x ∈ X, ∀ w ∈ W, G.Adj x w → F.Adj x w := fun _ hx _ hw h => ⟨Or.inl ⟨hx, hw⟩, h⟩
  -- Existence of a simple `(x1, x2)`-path of length 2 in `F`.
  have hex_w0 : ∃ w0 ∈ W, F.Adj x1 w0 ∧ F.Adj w0 x2 := by
    have hu := Finset.card_union_add_card_inter (W.filter (G.Adj x1)) (W.filter (G.Adj x2))
    have hle : (W.filter (G.Adj x1) ∪ W.filter (G.Adj x2)).card ≤ W.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ W) (Finset.filter_subset _ W))
    have h1 := hdeg x1 hx1; have h2 := hdeg x2 hx2
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter (G.Adj x1) ∩ W.filter (G.Adj x2)).card)
    have h1w := Finset.mem_filter.mp (Finset.mem_inter.mp hw0).1
    have h2w := Finset.mem_filter.mp (Finset.mem_inter.mp hw0).2
    exact ⟨w0, h1w.1, hF_of_G x1 hx1 w0 h1w.1 h1w.2, (hF_of_G x2 hx2 w0 h1w.1 h2w.2).symm⟩
  -- Pick a maximum-length simple `(x1, x2)`-path `p` in `F`.
  have hex_max : ∃ p : F.Walk x1 x2, p.IsPath ∧ (∀ p' : F.Walk x1 x2, p'.IsPath → p'.length ≤ p.length) := by
    let Slen := (Finset.range (N + 1)).filter (fun L => ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = L)
    have hSne : Slen.Nonempty := by
      obtain ⟨w0, hw0, h1, h2⟩ := hex_w0
      let p0 : F.Walk x1 x2 := SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)
      have hp0_path : p0.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_singleton _⟩⟩
        · rcases List.mem_cons.mp h with h' | h'
          · exact Finset.disjoint_left.mp hdisj hx1 (h' ▸ hw0)
          · exact hx12 (List.mem_singleton.mp h')
        · exact Finset.disjoint_left.mp hdisj (List.mem_singleton.mp h ▸ hx2) hw0
      have hlen_le : p0.length ≤ N := by
        have := List.Nodup.length_le_card hp0_path.support_nodup
        simp only [SimpleGraph.Walk.length_support, Fintype.card_fin] at this; omega
      exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp [p0] at hlen_le; omega), p0, hp0_path, rfl⟩⟩
    let Lmax := Slen.max' hSne
    obtain ⟨p, hp_path, hp_len⟩ := (Finset.mem_filter.mp (Finset.max'_mem Slen hSne)).2
    refine ⟨p, hp_path, fun p' hp' => ?_⟩
    have hlt : p'.length < N + 1 := by
      have := List.Nodup.length_le_card hp'.support_nodup
      simp only [SimpleGraph.Walk.length_support, Fintype.card_fin] at this; omega
    have hmem : p'.length ∈ Slen := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, p', hp', rfl⟩
    rw [hp_len]; exact Finset.le_max' Slen _ hmem
  obtain ⟨p, hp_path, hmax⟩ := hex_max
  -- Parity and vertex count of `p`.
  have hp_len2 : 2 ≤ p.length := by
    obtain ⟨w0, hw0, h1, h2⟩ := hex_w0
    let p0 : F.Walk x1 x2 := SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)
    have hp0_path : p0.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_singleton _⟩⟩
      · rcases List.mem_cons.mp h with h' | h'
        · exact Finset.disjoint_left.mp hdisj hx1 (h' ▸ hw0)
        · exact hx12 (List.mem_singleton.mp h')
      · exact Finset.disjoint_left.mp hdisj (List.mem_singleton.mp h ▸ hx2) hw0
    exact hmax p0 hp0_path
  have hpar : ∀ j ≤ p.length, (j % 2 = 0 → p.getVert j ∈ X) ∧ (j % 2 = 1 → p.getVert j ∈ W) := by
    intro j hj; induction j with
    | zero => exact ⟨fun _ => by rw [SimpleGraph.Walk.getVert_zero]; exact hx1, fun h => by omega⟩
    | succ j ih =>
      have ⟨ih0, ih1⟩ := ih (by omega)
      have hadj := p.adj_getVert_succ (by omega : j < p.length)
      rcases hbip _ _ hadj with ⟨hX, hW⟩ | ⟨hW, hX⟩
      · constructor
        · intro hev; exfalso; exact Finset.disjoint_left.mp hdisj hX (ih1 (by omega))
        · intro _; exact hW
      · constructor
        · intro _; exact hX
        · intro hodd; exfalso; exact Finset.disjoint_left.mp hdisj (ih0 (by omega)) hW
  have hp_even : p.length % 2 = 0 := by
    by_contra hodd
    have hW := (hpar p.length le_rfl).2 (by omega)
    rw [SimpleGraph.Walk.getVert_length] at hW
    exact Finset.disjoint_left.mp hdisj hx2 hW
  let r := p.length / 2 + 1
  have hr_ge2 : 2 ≤ r := by omega
  have hp_len_eq : p.length = 2 * r - 2 := by omega
  let xv : Fin r → Fin N := fun i => p.getVert (2 * i.val)
  let wv : Fin (r - 1) → Fin N := fun i => p.getVert (2 * i.val + 1)
  have hxv_X : ∀ i : Fin r, xv i ∈ X := fun i => (hpar (2 * i.val) (by omega)).1 (by omega)
  have hwv_W : ∀ i : Fin (r - 1), wv i ∈ W := fun i => (hpar (2 * i.val + 1) (by omega)).2 (by omega)
  have hget_inj : ∀ a b, a ≤ p.length → b ≤ p.length → p.getVert a = p.getVert b → a = b := by
    intro a b ha hb heq
    have hnd := hp_path.support_nodup
    have hlen_s : p.support.length = p.length + 1 := p.length_support
    have hga : p.support[a]'(by omega) = p.getVert a := walk_support_getElem p (by omega)
    have hgb : p.support[b]'(by omega) = p.getVert b := walk_support_getElem p (by omega)
    exact (List.Nodup.getElem_inj_iff hnd).mp (by rw [hga, hgb, heq])
  have hxv_inj : Function.Injective xv := fun a b hab => Fin.ext (by
    have := hget_inj (2 * a.val) (2 * b.val) (by omega) (by omega) hab; omega)
  have hwv_inj : Function.Injective wv := fun a b hab => Fin.ext (by
    have := hget_inj (2 * a.val + 1) (2 * b.val + 1) (by omega) (by omega) hab; omega)
  let Xin := Finset.univ.image xv
  let Win := Finset.univ.image wv
  have hXin_sub : Xin ⊆ X := Finset.image_subset_iff.mpr (fun i _ => hxv_X i)
  have hWin_sub : Win ⊆ W := Finset.image_subset_iff.mpr (fun i _ => hwv_W i)
  have hXin_card : Xin.card = r := by rw [Finset.card_image_of_injective _ hxv_inj, Finset.card_fin]
  have hWin_card : Win.card = r - 1 := by rw [Finset.card_image_of_injective _ hwv_inj, Finset.card_fin]
  have hr_le_X : r ≤ X.card := by rw [← hXin_card]; exact Finset.card_le_card hXin_sub
  -- If `r = X.card`, `p.support` is the desired spanning path!
  by_cases hr_eq : r = X.card
  · refine ⟨p.support, by rw [p.length_support]; omega, hp_path.support_nodup, fun z hz => ?_, ?_,
      SimpleGraph.Walk.support_ne_nil p, SimpleGraph.Walk.head_support p, SimpleGraph.Walk.getLast_support p⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      rw [walk_support_getElem]
      rw [p.length_support] at hj
      by_cases hev : j % 2 = 0
      · exact Finset.mem_union_left _ ((hpar j (by omega)).1 hev)
      · exact Finset.mem_union_right _ ((hpar j (by omega)).2 (by omega))
    · have hchF : p.support.IsChain F.Adj := SimpleGraph.Walk.isChain_adj_support p
      exact hchF.imp (fun _ _ h => h.2)
  · -- Contradiction from `r < X.card` (so `r <= d`)!
    exfalso
    have hr_lt : r < X.card := by omega
    have hr_le_d : r ≤ d := by omega
    let Wout := W \ Win
    have hWout_card : Wout.card = W.card - (r - 1) := by rw [Finset.card_sdiff_of_subset hWin_sub, hWin_card]
    have hF_W_deg : ∀ x ∈ X, (W.filter (F.Adj x)).card = (W.filter (G.Adj x)).card := fun x hx => by
      congr 1; ext w; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, h.2⟩, fun ⟨hw, h⟩ => ⟨hw, hF_of_G x hx w hw h⟩⟩
    -- Helper: build a simple `(x1, x2)`-walk from a nodup `F`-chain list of length `2 * r + 1`!
    have hcontra_list : ∀ l : List (Fin N), l.length = 2 * r + 1 → l.Nodup → l.IsChain F.Adj →
        ∀ hne : l ≠ [], l.head hne = x1 → l.getLast hne = x2 → False := fun l hlen hnd hch hne hhd hlast => by
      obtain ⟨q, hq_sup⟩ := walk_of_isChain l hne x1 x2 hch hhd hlast
      have hq_path : q.IsPath := (SimpleGraph.Walk.isPath_def q).mpr (hq_sup ▸ hnd)
      have hq_len : q.length = 2 * r := by have := q.length_support; rw [hq_sup, hlen] at this; omega
      have := hmax q hq_path; omega
    -- Case A: `z0 ∉ Xin`.
    by_cases hz0_in : z0 ∈ Xin
    · -- Case B: `z0 = xv m ∈ Xin`. Pick `z ∈ X \ Xin`.
      obtain ⟨m, _, hzm⟩ := Finset.mem_image.mp hz0_in
      obtain ⟨z, hz_diff⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hXin_sub, hXin_card]; omega : 0 < (X \ Xin).card)
      have hzX := (Finset.mem_sdiff.mp hz_diff).1
      have hz_notin := (Finset.mem_sdiff.mp hz_diff).2
      have hmax_p : ∀ p' : F.Walk x1 x2, p'.IsPath → p'.length ≤ 2 * r - 2 := fun p' hp' => hp_len_eq ▸ hmax p' hp'
      obtain ⟨Yidx, hYcov, hYdisj⟩ := bip_disjoint_ext F hdisj hbip hx1 hx2 hx12 hr_ge2 p hp_path hp_len_eq hmax_p hzX hz_notin
      -- Also apply `bip_disjoint_ext` to `p.reverse` to rule out `z` adjacent to `wv (m - 1)`!
      have hprev_path : p.reverse.IsPath := hp_path.reverse
      have hprev_len : p.reverse.length = 2 * r - 2 := by rw [SimpleGraph.Walk.length_reverse]; exact hp_len_eq
      have hmax_rev : ∀ p' : F.Walk x2 x1, p'.IsPath → p'.length ≤ 2 * r - 2 := fun p' hp' => by
        have := hmax_p p'.reverse hp'.reverse; rwa [SimpleGraph.Walk.length_reverse] at this
      have hrev_gv : ∀ j ≤ p.length, p.reverse.getVert j = p.getVert (p.length - j) := fun j hj =>
        walk_getVert_reverse p j hj
      have hz_notin_rev : z ∉ Finset.univ.image (fun i : Fin r => p.reverse.getVert (2 * i.val)) := fun h => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
        rw [hrev_gv (2 * i.val) (by omega)] at hi
        have heq : p.length - 2 * i.val = 2 * (r - 1 - i.val) := by omega
        rw [heq] at hi
        exact hz_notin (Finset.mem_image.mpr ⟨⟨r - 1 - i.val, by omega⟩, Finset.mem_univ _, hi⟩)
      obtain ⟨Yidx_r, hYcov_r, hYdisj_r⟩ := bip_disjoint_ext F hdisj hbip hx2 hx1 hx12.symm hr_ge2 p.reverse hprev_path hprev_len hmax_rev hzX hz_notin_rev
      -- `N_F(z) ∩ Wout` has size `>= d - s >= 1`.
      let Nz_in := Win.filter (F.Adj z)
      let Nz_out := Wout.filter (F.Adj z)
      have hNz_split : (W.filter (F.Adj z)).card = Nz_in.card + Nz_out.card := by
        have hd : Disjoint Nz_in Nz_out := Finset.disjoint_sdiff.mono (Finset.filter_subset _ Win) (Finset.filter_subset _ Wout)
        rw [← Finset.card_union_of_disjoint hd]
        congr 1; ext w; simp only [Nz_in, Nz_out, Wout, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun ⟨hw, ha⟩ => by by_cases h : w ∈ Win; exact Or.inl ⟨h, ha⟩; exact Or.inr ⟨⟨hw, h⟩, ha⟩,
               fun h => by rcases h with ⟨h1, ha⟩ | ⟨⟨hw, _⟩, ha⟩; exact ⟨hWin_sub h1, ha⟩; exact ⟨hw, ha⟩⟩
      have hNz_in_le : Nz_in.card ≤ r - 1 := (Finset.card_le_card (Finset.filter_subset _ Win)).trans (le_of_eq hWin_card)
      have hNz_tot : d ≤ Nz_in.card + Nz_out.card := by rw [← hNz_split, hF_W_deg z hzX]; exact hdeg z hzX
      have hNz_out_pos : 1 ≤ Nz_out.card := by omega
      have hz0_out_all : ∀ w ∈ Wout, F.Adj z0 w := fun w hw => hF_of_G z0 hz0X w (Finset.mem_sdiff.mp hw).1 (hz0_all w (Finset.mem_sdiff.mp hw).1)
      -- Helper: no `i ∈ Yidx` has `xv i = z0`, and no `j ∈ Yidx_r` has `p.reverse.getVert (2*j) = z0`!
      have hm_notY : ∀ i : Fin (r - 1), i.val = m.val → ¬ F.Adj z (wv i) := fun i hi hadj => by
        have hiY : i ∈ Yidx := hYcov i hadj
        have hxv_mem : z0 ∈ insert z (Yidx.image (fun j : Fin (r - 1) => p.getVert (2 * j.val))) :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hiY, by show p.getVert (2 * i.val) = z0; rw [hi]; exact hzm⟩)
        have hz0_ne_z : z ≠ z0 := fun h => hz_notin (h ▸ hz0_in)
        have hdj := hYdisj z (Finset.mem_insert_self _ _) z0 hxv_mem hz0_ne_z
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < Nz_out.card)
        have huW := (Finset.mem_filter.mp hu).1
        exact Finset.disjoint_left.mp hdj hu (Finset.mem_filter.mpr ⟨huW, hz0_out_all u huW⟩)
      have hm_notYr : ∀ i : Fin (r - 1), i.val + 1 = m.val → ¬ F.Adj z (wv i) := fun i hi hadj => by
        let j : Fin (r - 1) := ⟨r - 2 - i.val, by omega⟩
        have hrev_wv : p.reverse.getVert (2 * j.val + 1) = wv i := by
          rw [hrev_gv (2 * j.val + 1) (by omega)]
          have heq : p.length - (2 * j.val + 1) = 2 * i.val + 1 := by dsimp only [j]; omega
          rw [heq]
        have hjY : j ∈ Yidx_r := hYcov_r j (hrev_wv.symm ▸ hadj)
        have hrev_xv : p.reverse.getVert (2 * j.val) = z0 := by
          rw [hrev_gv (2 * j.val) (by omega)]
          have heq : p.length - 2 * j.val = 2 * m.val := by dsimp only [j]; omega
          rw [heq]; exact hzm
        have hxv_mem : z0 ∈ insert z (Yidx_r.image (fun j : Fin (r - 1) => p.reverse.getVert (2 * j.val))) :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjY, hrev_xv⟩)
        have hz0_ne_z : z ≠ z0 := fun h => hz_notin (h ▸ hz0_in)
        have hdj := hYdisj_r z (Finset.mem_insert_self _ _) z0 hxv_mem hz0_ne_z
        have hWin_rev_eq : Finset.univ.image (fun j : Fin (r - 1) => p.reverse.getVert (2 * j.val + 1)) = Win := by
          ext w; simp only [Win, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, rfl⟩
            refine ⟨⟨r - 2 - a.val, by omega⟩, ?_⟩
            rw [hrev_gv (2 * a.val + 1) (by omega)]
            have heq : p.length - (2 * a.val + 1) = 2 * (r - 2 - a.val) + 1 := by omega
            rw [heq]
          · rintro ⟨a, rfl⟩
            refine ⟨⟨r - 2 - a.val, by omega⟩, ?_⟩
            rw [hrev_gv (2 * (r - 2 - a.val) + 1) (by omega)]
            have heq : p.length - (2 * (r - 2 - a.val) + 1) = 2 * a.val + 1 := by omega
            rw [heq]
        rw [hWin_rev_eq] at hdj
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < Nz_out.card)
        have huW := (Finset.mem_filter.mp hu).1
        exact Finset.disjoint_left.mp hdj hu (Finset.mem_filter.mpr ⟨huW, hz0_out_all u huW⟩)
      -- Therefore `Nz_in.card <= r - 2`, so `2 <= Nz_out.card`!
      have hNz_in_le2 : Nz_in.card ≤ r - 2 := by
        have hex_miss_wv : ∃ i0 : Fin (r - 1), ¬ F.Adj z (wv i0) := by
          by_cases hm0 : m.val = 0
          · exact ⟨⟨0, by omega⟩, hm_notY ⟨0, by omega⟩ (by dsimp; omega)⟩
          · exact ⟨⟨m.val - 1, by omega⟩, hm_notYr ⟨m.val - 1, by omega⟩ (by dsimp; omega)⟩
        obtain ⟨i0, hi0⟩ := hex_miss_wv
        have hsub : Nz_in ⊆ Win.erase (wv i0) := fun w hw =>
          Finset.mem_erase.mpr ⟨fun heq => hi0 (heq ▸ (Finset.mem_filter.mp hw).2), (Finset.mem_filter.mp hw).1⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩), hWin_card] at this
        omega
      have hNz_out_ge2 : 2 ≤ Nz_out.card := by omega
      -- Now split on `Nz_in.card = 0` vs `1 <= Nz_in.card`!
      by_cases hs0 : Nz_in.card = 0
      · -- `s = 0`: `|Nz_out| >= d`, pick `m'` adjacent to `m` on `p`: `N(xv m') ∩ Wout` intersects `Nz_out`!
        let m' : Fin r := if hlt : m.val + 1 < r then ⟨m.val + 1, hlt⟩ else ⟨m.val - 1, by omega⟩
        have hm'_out : d - (r - 1) ≤ (Wout.filter (F.Adj (xv m'))).card := by
          have hsub : W.filter (F.Adj (xv m')) ⊆ Win ∪ Wout.filter (F.Adj (xv m')) := fun w hw => by
            by_cases h : w ∈ Win; · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, h⟩, (Finset.mem_filter.mp hw).2⟩)
          have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have h2 := hdeg (xv m') (hxv_X m'); rw [← hF_W_deg _ (hxv_X m')] at h2; omega
        obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by
          have hu := Finset.card_union_add_card_inter Nz_out (Wout.filter (F.Adj (xv m')))
          have hle : (Nz_out ∪ Wout.filter (F.Adj (xv m'))).card ≤ Wout.card :=
            Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ Wout) (Finset.filter_subset _ Wout))
          omega : 0 < (Nz_out ∩ Wout.filter (F.Adj (xv m'))).card)
        have hu1W := (Finset.mem_filter.mp (Finset.mem_inter.mp hu1).1).1
        have hzu1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu1).1).2
        have hm'u1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu1).2).2
        obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hu1).1]; omega : 0 < (Nz_out.erase u1).card)
        have hu21 := (Finset.mem_erase.mp hu2).1
        have hu2W := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2)).1
        have hzu2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2)).2
        -- Splice `[z0, u2, z, u1, xv m']` (or reversed if `m' < m`) into `p.support` replacing the edge `z0 - wv - xv m'`!
        let pos : ℕ := if m.val + 1 < r then 2 * m.val else 2 * (m.val - 1)
        have hpos_le : pos + 2 ≤ p.length := by dsimp only [pos]; split_ifs <;> omega
        let pref := p.support.take pos
        let suff := p.support.drop (pos + 3)
        let mid : List (Fin N) := if m.val + 1 < r then [z0, u2, z, u1, xv m'] else [xv m', u1, z, u2, z0]
        let l := pref ++ mid ++ suff
        have hp_sup_len : p.support.length = p.length + 1 := p.length_support
        have hl_len : l.length = 2 * r + 1 := by
          have hml : mid.length = 5 := by dsimp only [mid]; split_ifs <;> rfl
          dsimp only [l, pref, suff]
          rw [List.length_append, List.length_append, List.length_take, List.length_drop, hml, hp_sup_len]; omega
        -- Check `mid` vertices: `{z0, xv m'}` are `p.support[pos], p.support[pos+2]`, while `{u2, z, u1}` are NOT in `p.support`!
        have hnotin_p : ∀ w ∈ ({u1, u2, z} : Finset (Fin N)), w ∉ p.support := fun w hw hp => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
          rw [walk_support_getElem] at hw
          rw [hp_sup_len] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          by_cases hev : j % 2 = 0
          · have hX := (hpar j (by omega)).1 hev
            rcases hw with h1 | h2 | h3
            · exact Finset.disjoint_left.mp hdisj hX (h1 ▸ (Finset.mem_sdiff.mp hu1W).1)
            · exact Finset.disjoint_left.mp hdisj hX (h2 ▸ (Finset.mem_sdiff.mp hu2W).1)
            · exact hz_notin (Finset.mem_image.mpr ⟨⟨j / 2, by omega⟩, Finset.mem_univ _, by
                show p.getVert (2 * (j / 2)) = z; rw [show 2 * (j / 2) = j by omega]; exact h3⟩)
          · have hW := (hpar j (by omega)).2 (by omega)
            have hWin_m : p.getVert j ∈ Win := Finset.mem_image.mpr ⟨⟨j / 2, by omega⟩, Finset.mem_univ _, by
              show p.getVert (2 * (j / 2) + 1) = p.getVert j; rw [show 2 * (j / 2) + 1 = j by omega]⟩
            rcases hw with h1 | h2 | h3
            · exact (Finset.mem_sdiff.mp hu1W).2 (h1 ▸ hWin_m)
            · exact (Finset.mem_sdiff.mp hu2W).2 (h2 ▸ hWin_m)
            · exact Finset.disjoint_left.mp hdisj hzX (h3 ▸ hW)
        have hpos_0 : p.support[pos]'(by omega) = if m.val + 1 < r then z0 else xv m' := by
          rw [walk_support_getElem]; dsimp only [pos, m']
          split_ifs with hlt
          · exact hzm
          · rfl
        have hpos_2 : p.support[pos + 2]'(by omega) = if m.val + 1 < r then xv m' else z0 := by
          rw [walk_support_getElem]; dsimp only [pos, m']
          split_ifs with hlt
          · show p.getVert (2 * m.val + 2) = p.getVert (2 * (m.val + 1)); congr 1
          · show p.getVert (2 * (m.val - 1) + 2) = z0; rw [show 2 * (m.val - 1) + 2 = 2 * m.val by omega]; exact hzm
        have hmid_nd : mid.Nodup := by
          have hz0_ne_m' : z0 ≠ xv m' := by
            intro heq; rw [← hzm] at heq
            have := hxv_inj heq; dsimp only [m'] at this; split_ifs at this <;> simp [Fin.ext_iff] at this <;> omega
          have hz_ne_z0 : z ≠ z0 := fun h => hz_notin (h ▸ hz0_in)
          have hz_ne_m' : z ≠ xv m' := fun h => hz_notin (h ▸ Finset.mem_image.mpr ⟨m', Finset.mem_univ _, rfl⟩)
          have hXW_ne : ∀ a ∈ X, ∀ b ∈ W, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
          dsimp only [mid]; split_ifs
          · refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_singleton _⟩⟩⟩⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with h | h | h | h
              · exact hXW_ne z0 hz0X u2 (Finset.mem_sdiff.mp hu2W).1 h
              · exact hz_ne_z0 h.symm
              · exact hXW_ne z0 hz0X u1 (Finset.mem_sdiff.mp hu1W).1 h
              · exact hz0_ne_m' h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with h | h | h
              · exact hXW_ne z hzX u2 (Finset.mem_sdiff.mp hu2W).1 h.symm
              · exact hu21 h
              · exact hXW_ne (xv m') (hxv_X m') u2 (Finset.mem_sdiff.mp hu2W).1 h.symm
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with h | h
              · exact hXW_ne z hzX u1 (Finset.mem_sdiff.mp hu1W).1 h
              · exact hz_ne_m' h
            · exact hXW_ne (xv m') (hxv_X m') u1 (Finset.mem_sdiff.mp hu1W).1 (List.mem_singleton.mp h).symm
          · refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_singleton _⟩⟩⟩⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with h | h | h | h
              · exact hXW_ne (xv m') (hxv_X m') u1 (Finset.mem_sdiff.mp hu1W).1 h
              · exact hz_ne_m' h.symm
              · exact hXW_ne (xv m') (hxv_X m') u2 (Finset.mem_sdiff.mp hu2W).1 h
              · exact hz0_ne_m' h.symm
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with h | h | h
              · exact hXW_ne z hzX u1 (Finset.mem_sdiff.mp hu1W).1 h.symm
              · exact hu21 h.symm
              · exact hXW_ne z0 hz0X u1 (Finset.mem_sdiff.mp hu1W).1 h.symm
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with h | h
              · exact hXW_ne z hzX u2 (Finset.mem_sdiff.mp hu2W).1 h
              · exact hz_ne_z0 h
            · exact hXW_ne z0 hz0X u2 (Finset.mem_sdiff.mp hu2W).1 (List.mem_singleton.mp h).symm
        have hpref_nd : pref.Nodup := hp_path.support_nodup.take
        have hsuff_nd : suff.Nodup := hp_path.support_nodup.drop
        have hdisj_pm : ∀ a ∈ pref, ∀ b ∈ mid, a ≠ b := fun a ha b hb heq => by
          subst heq
          obtain ⟨ja, hja, rfl⟩ := List.getElem_of_mem ha
          rw [List.length_take] at hja
          have hj_lt : ja < pos := by omega
          rw [List.getElem_take] at hb
          have hmem_case : p.support[ja]'(by omega) = p.support[pos]'(by omega) ∨
              p.support[ja]'(by omega) = p.support[pos + 2]'(by omega) ∨
              p.support[ja]'(by omega) ∈ ({u1, u2, z} : Finset (Fin N)) := by
            dsimp only [mid] at hb; split_ifs at hb with hlt
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with h | h | h | h | h
              · exact Or.inl (by rw [hpos_0, if_pos hlt]; exact h)
              · exact Or.inr (Or.inr (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
              · exact Or.inr (Or.inr (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
              · exact Or.inr (Or.inr (h ▸ Finset.mem_insert_self _ _))
              · exact Or.inr (Or.inl (by rw [hpos_2, if_pos hlt]; exact h))
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with h | h | h | h | h
              · exact Or.inl (by rw [hpos_0, if_neg hlt]; exact h)
              · exact Or.inr (Or.inr (h ▸ Finset.mem_insert_self _ _))
              · exact Or.inr (Or.inr (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
              · exact Or.inr (Or.inr (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
              · exact Or.inr (Or.inl (by rw [hpos_2, if_neg hlt]; exact h))
          rcases hmem_case with h1 | h2 | h3
          · have := (List.Nodup.getElem_inj_iff hp_path.support_nodup).mp h1; omega
          · have := (List.Nodup.getElem_inj_iff hp_path.support_nodup).mp h2; omega
          · exact hnotin_p _ h3 (List.getElem_mem _)
        have hdisj_ps : ∀ a ∈ pref ++ mid, ∀ b ∈ suff, a ≠ b := fun a ha b hb heq => by
          subst heq
          obtain ⟨jb, hjb, rfl⟩ := List.getElem_of_mem hb
          rw [List.length_drop] at hjb
          rw [List.getElem_drop] at ha
          rcases List.mem_append.mp ha with hap | ham
          · obtain ⟨ja, hja, heqa⟩ := List.getElem_of_mem hap
            rw [List.length_take] at hja; rw [List.getElem_take] at heqa
            have := (List.Nodup.getElem_inj_iff hp_path.support_nodup).mp heqa; omega
          · have hmem_case : p.support[pos + 3 + jb]'(by omega) = p.support[pos]'(by omega) ∨
                p.support[pos + 3 + jb]'(by omega) = p.support[pos + 2]'(by omega) ∨
                p.support[pos + 3 + jb]'(by omega) ∈ ({u1, u2, z} : Finset (Fin N)) := by
              dsimp only [mid] at ham; split_ifs at ham with hlt
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ham
                rcases ham with h | h | h | h | h
                · exact Or.inl (by rw [hpos_0, if_pos hlt]; exact h)
                · exact Or.inr (Or.inr (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                · exact Or.inr (Or.inr (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
                · exact Or.inr (Or.inr (h ▸ Finset.mem_insert_self _ _))
                · exact Or.inr (Or.inl (by rw [hpos_2, if_pos hlt]; exact h))
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ham
                rcases ham with h | h | h | h | h
                · exact Or.inl (by rw [hpos_0, if_neg hlt]; exact h)
                · exact Or.inr (Or.inr (h ▸ Finset.mem_insert_self _ _))
                · exact Or.inr (Or.inr (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
                · exact Or.inr (Or.inr (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                · exact Or.inr (Or.inl (by rw [hpos_2, if_neg hlt]; exact h))
            rcases hmem_case with h1 | h2 | h3
            · have := (List.Nodup.getElem_inj_iff hp_path.support_nodup).mp h1; omega
            · have := (List.Nodup.getElem_inj_iff hp_path.support_nodup).mp h2; omega
            · exact hnotin_p _ h3 (List.getElem_mem _)
        have hl_nd : l.Nodup := List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hpref_nd, hmid_nd, hdisj_pm⟩, hsuff_nd, hdisj_ps⟩
        have hmid_ch : mid.IsChain F.Adj := by
          dsimp only [mid]; split_ifs
          · exact List.IsChain.cons_cons (hz0_out_all u2 hu2W) (List.IsChain.cons_cons hzu2.symm
              (List.IsChain.cons_cons hzu1 (List.IsChain.cons_cons hm'u1.symm (List.IsChain.singleton _))))
          · exact List.IsChain.cons_cons hm'u1 (List.IsChain.cons_cons hzu1.symm
              (List.IsChain.cons_cons hzu2 (List.IsChain.cons_cons (hz0_out_all u2 hu2W).symm (List.IsChain.singleton _))))
        have hp_ch : p.support.IsChain F.Adj := SimpleGraph.Walk.isChain_adj_support p
        have hmid_ne : mid ≠ [] := by dsimp only [mid]; split_ifs <;> exact List.cons_ne_nil _ _
        have hmid_hd : mid.head hmid_ne = p.support[pos]'(by omega) := by
          rw [hpos_0]; dsimp only [mid]; split_ifs <;> rfl
        have hmid_last : mid.getLast hmid_ne = p.support[pos + 2]'(by omega) := by
          rw [hpos_2]; dsimp only [mid]; split_ifs <;> rfl
        have hch1 : (pref ++ mid).IsChain F.Adj := by
          by_cases hp0 : pref = []
          · rw [hp0, List.nil_append]; exact hmid_ch
          · refine isChain_append_of_ne_nil hp0 hmid_ne (hp_ch.take pos) hmid_ch ?_
            rw [hmid_hd, List.getLast_eq_getElem]
            have hpl : pref.length = pos := by dsimp only [pref]; rw [List.length_take]; omega
            have hpos_gt : 0 < pos := by cases h : pref with | nil => exact absurd h hp0 | cons _ _ => rw [h] at hpl; simp at hpl; omega
            have hg : pref[pref.length - 1]'(by omega) = p.support[pos - 1]'(by omega) := by
              dsimp only [pref]; rw [List.getElem_take]; congr 1; rw [List.length_take]; omega
            rw [hg, walk_support_getElem, walk_support_getElem]
            have h1 := (List.isChain_iff_getElem.mp hp_ch) (pos - 1) (by omega)
            rw [walk_support_getElem, walk_support_getElem] at h1
            rwa [show pos - 1 + 1 = pos by omega] at h1
        have hl_ch : l.IsChain F.Adj := by
          by_cases hs0' : suff = []
          · dsimp only [l]; rw [hs0', List.append_nil]; exact hch1
          · refine isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hmid_ne) hs0' hch1 (hp_ch.drop (pos + 3)) ?_
            rw [List.getLast_append_of_ne_nil _ hmid_ne, hmid_last, List.head_eq_getElem_zero]
            have hps : pos + 3 < p.support.length := by
              have : 0 < suff.length := List.length_pos_of_ne_nil hs0'
              dsimp only [suff] at this; rw [List.length_drop] at this; omega
            have hg : suff[0]'(List.length_pos_of_ne_nil hs0') = p.support[pos + 3]'(by omega) := by
              dsimp only [suff]; rw [List.getElem_drop]
            rw [hg]
            exact (List.isChain_iff_getElem.mp hp_ch) (pos + 2) (by omega)
        have hl_ne : l ≠ [] := List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ hmid_ne) _
        have hl_hd : l.head hl_ne = x1 := by
          dsimp only [l]
          rw [List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hmid_ne)]
          by_cases hp0 : pref = []
          · have hpos0 : pos = 0 := by
              have : pref.length = 0 := by rw [hp0]; rfl
              dsimp only [pref] at this; rw [List.length_take] at this; omega
            simp only [hp0, List.nil_append, hmid_hd, walk_support_getElem, hpos0, SimpleGraph.Walk.getVert_zero]
          · rw [List.head_append_of_ne_nil hp0, List.head_eq_getElem_zero]
            have hg : pref[0]'(List.length_pos_of_ne_nil hp0) = p.support[0]'(by omega) := by dsimp only [pref]; rw [List.getElem_take]
            rw [hg]; simp only [walk_support_getElem, SimpleGraph.Walk.getVert_zero]
        have hl_last : l.getLast hl_ne = x2 := by
          dsimp only [l]
          by_cases hs0' : suff = []
          · have hpos_end : pos + 2 = p.length := by
              have : suff.length = 0 := by rw [hs0']; rfl
              dsimp only [suff] at this; rw [List.length_drop, hp_sup_len] at this; omega
            simp only [hs0', List.append_nil, List.getLast_append_of_ne_nil _ hmid_ne, hmid_last,
                walk_support_getElem, hpos_end, SimpleGraph.Walk.getVert_length]
          · rw [List.getLast_append_of_ne_nil _ hs0', List.getLast_eq_getElem]
            have hps : pos + 3 < p.support.length := by
              have : 0 < suff.length := List.length_pos_of_ne_nil hs0'
              dsimp only [suff] at this; rw [List.length_drop] at this; omega
            have hg : suff[suff.length - 1]'(by have := List.length_pos_of_ne_nil hs0'; omega) =
                p.support[p.length]'(by omega) := by
              dsimp only [suff]; rw [List.getElem_drop]; congr 1
              rw [List.length_drop, hp_sup_len]; omega
            rw [hg, walk_support_getElem, SimpleGraph.Walk.getVert_length]
        exact hcontra_list l hl_len hl_nd hl_ch hl_ne hl_hd hl_last
      · -- `1 <= Nz_in.card`: pick `i0` with `F.Adj z (wv i0)`. By pairwise disjointness, `xv i0` MUST be adjacent to ALL of `Win`!
        obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < Nz_in.card)
        obtain ⟨i0, _, hi0_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw0).1
        have hzi0 : F.Adj z (wv i0) := hi0_eq ▸ (Finset.mem_filter.mp hw0).2
        -- Wait: we need `xv i0` adjacent to ALL of `Win` when `i0 < m`, OR `xv (i0 + 1)` adjacent to ALL of `Win` when `m < i0`!
        have hex_full_win : ∀ (q : F.Walk x1 x2), q.IsPath → q.length = 2 * r - 2 →
            -- Actually do it directly for `p` (when `i0.val < m.val`) and `p.reverse` (when `m.val < i0.val`)!
            True := fun _ _ _ => trivial
        -- Prove a single helper for ANY max-length path `q` with `q.getVert (2 * iq + 1)` adj to `z` and `iq < mq` where `q.getVert (2 * mq) = z0`!
        have hkill_lt : ∀ {a b : Fin N} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
            (q : F.Walk a b) (hq_p : q.IsPath) (hq_l : q.length = 2 * r - 2)
            (hq_max : ∀ q' : F.Walk a b, q'.IsPath → q'.length ≤ 2 * r - 2)
            (mq : Fin r) (iq : Fin (r - 1))
            (hmq : q.getVert (2 * mq.val) = z0) (hiq_lt : iq.val < mq.val)
            (hz_notq : z ∉ Finset.univ.image (fun j : Fin r => q.getVert (2 * j.val)))
            (hziq : F.Adj z (q.getVert (2 * iq.val + 1))), False := by
          intro a b ha hb hab q hq_p hq_l hq_max mq iq hmq hiq_lt hz_notq hziq
          let xq : Fin r → Fin N := fun j => q.getVert (2 * j.val)
          let wq : Fin (r - 1) → Fin N := fun j => q.getVert (2 * j.val + 1)
          have hparq : ∀ j ≤ q.length, (j % 2 = 0 → q.getVert j ∈ X) ∧ (j % 2 = 1 → q.getVert j ∈ W) := by
            intro j hj; induction j with
            | zero => exact ⟨fun _ => by rw [SimpleGraph.Walk.getVert_zero]; exact ha, fun h => by omega⟩
            | succ j ih =>
              have ⟨ih0, ih1⟩ := ih (by omega)
              rcases hbip _ _ (q.adj_getVert_succ (by omega : j < q.length)) with ⟨hX, hW⟩ | ⟨hW, hX⟩
              · exact ⟨fun hev => absurd (ih1 (by omega)) (Finset.disjoint_left.mp hdisj hX), fun _ => hW⟩
              · exact ⟨fun _ => hX, fun hodd => absurd hW (Finset.disjoint_left.mp hdisj (ih0 (by omega)))⟩
          have hq_inj : ∀ s t, s ≤ q.length → t ≤ q.length → q.getVert s = q.getVert t → s = t := fun s t hs ht heq => by
            have hlen_s := q.length_support
            have hgs : q.support[s]'(by omega) = q.getVert s := walk_support_getElem q (by omega)
            have hgt : q.support[t]'(by omega) = q.getVert t := walk_support_getElem q (by omega)
            exact (List.Nodup.getElem_inj_iff hq_p.support_nodup).mp (by rw [hgs, hgt, heq])
          have hxq_inj : Function.Injective xq := fun u v h => Fin.ext (by have := hq_inj (2 * u.val) (2 * v.val) (by omega) (by omega) h; omega)
          have hwq_inj : Function.Injective wq := fun u v h => Fin.ext (by have := hq_inj (2 * u.val + 1) (2 * v.val + 1) (by omega) (by omega) h; omega)
          let Winq := Finset.univ.image wq
          let Woutq := W \ Winq
          have hWinq_sub : Winq ⊆ W := Finset.image_subset_iff.mpr (fun j _ => (hparq (2 * j.val + 1) (by omega)).2 (by omega))
          have hWinq_card : Winq.card = r - 1 := by rw [Finset.card_image_of_injective _ hwq_inj, Finset.card_fin]
          have hWoutq_card : Woutq.card = W.card - (r - 1) := by rw [Finset.card_sdiff_of_subset hWinq_sub, hWinq_card]
          obtain ⟨Yq, hYq_cov, hYq_disj⟩ := bip_disjoint_ext F hdisj hbip ha hb hab hr_ge2 q hq_p hq_l hq_max hzX hz_notq
          have hiq_Y : iq ∈ Yq := hYq_cov iq hziq
          -- Show `iq.val + 1 < mq.val` (i.e. `iq.val != mq.val - 1`) via `q.reverse`!
          have hiq_ne_m1 : iq.val + 1 < mq.val := by
            by_contra hge
            have hiq_eq : iq.val + 1 = mq.val := by omega
            have hrevq_gv : ∀ j ≤ q.length, q.reverse.getVert j = q.getVert (q.length - j) := fun j hj =>
              walk_getVert_reverse q j hj
            have hz_notqr : z ∉ Finset.univ.image (fun j : Fin r => q.reverse.getVert (2 * j.val)) := fun h => by
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
              rw [hrevq_gv (2 * j.val) (by omega), show q.length - 2 * j.val = 2 * (r - 1 - j.val) by omega] at hj
              exact hz_notq (Finset.mem_image.mpr ⟨⟨r - 1 - j.val, by omega⟩, Finset.mem_univ _, hj⟩)
            have hqr_max : ∀ q' : F.Walk b a, q'.IsPath → q'.length ≤ 2 * r - 2 := fun q' hq' => by
              have := hq_max q'.reverse hq'.reverse; rwa [SimpleGraph.Walk.length_reverse] at this
            obtain ⟨Yqr, hYqr_cov, hYqr_disj⟩ := bip_disjoint_ext F hdisj hbip hb ha hab.symm hr_ge2 q.reverse hq_p.reverse
              (by rw [SimpleGraph.Walk.length_reverse]; exact hq_l) hqr_max hzX hz_notqr
            let jr : Fin (r - 1) := ⟨r - 2 - iq.val, by omega⟩
            have hjr_w : q.reverse.getVert (2 * jr.val + 1) = wq iq := by
              rw [hrevq_gv (2 * jr.val + 1) (by omega), show q.length - (2 * jr.val + 1) = 2 * iq.val + 1 by dsimp only [jr]; omega]
            have hjr_x : q.reverse.getVert (2 * jr.val) = z0 := by
              rw [hrevq_gv (2 * jr.val) (by omega), show q.length - 2 * jr.val = 2 * mq.val by dsimp only [jr]; omega]; exact hmq
            have hz0_in_r : z0 ∈ insert z (Yqr.image (fun j : Fin (r - 1) => q.reverse.getVert (2 * j.val))) :=
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨jr, hYqr_cov jr (hjr_w.symm ▸ hziq), hjr_x⟩)
            have hWinqr_eq : Finset.univ.image (fun j : Fin (r - 1) => q.reverse.getVert (2 * j.val + 1)) = Winq := by
              ext w; simp only [Winq, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨c, rfl⟩; refine ⟨⟨r - 2 - c.val, by omega⟩, ?_⟩
                rw [hrevq_gv (2 * c.val + 1) (by omega), show q.length - (2 * c.val + 1) = 2 * (r - 2 - c.val) + 1 by omega]
              · rintro ⟨c, rfl⟩; refine ⟨⟨r - 2 - c.val, by omega⟩, ?_⟩
                rw [hrevq_gv (2 * (r - 2 - c.val) + 1) (by omega), show q.length - (2 * (r - 2 - c.val) + 1) = 2 * c.val + 1 by omega]
            have hdj := hYqr_disj z (Finset.mem_insert_self _ _) z0 hz0_in_r (fun h => hz_notq (h ▸ Finset.mem_image.mpr ⟨mq, Finset.mem_univ _, hmq⟩))
            rw [hWinqr_eq] at hdj
            have hNzq_out : 1 ≤ (Woutq.filter (F.Adj z)).card := by
              have hsub : W.filter (F.Adj z) ⊆ Winq ∪ Woutq.filter (F.Adj z) := fun w hw => by
                by_cases h : w ∈ Winq; · exact Finset.mem_union_left _ h
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, h⟩, (Finset.mem_filter.mp hw).2⟩)
              have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              have h2 := hdeg z hzX; rw [← hF_W_deg z hzX] at h2; omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (Woutq.filter (F.Adj z)).card)
            exact Finset.disjoint_left.mp hdj hu (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
              hF_of_G z0 hz0X u (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1 (hz0_all u (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1)⟩)
          -- Prove `xq ⟨iq.val, _⟩` is adjacent to ALL of `Winq` (specifically `wq (mq - 1)`)!
          let iq_r : Fin r := ⟨iq.val, by omega⟩
          have hxiq_all_in : (Winq.filter (F.Adj (xq iq_r))).card = r - 1 := by
            by_contra hne_in
            have hle_in : (Winq.filter (F.Adj (xq iq_r))).card ≤ r - 2 := by
              have := (Finset.card_le_card (Finset.filter_subset (F.Adj (xq iq_r)) Winq)).trans (le_of_eq hWinq_card); omega
            let U := insert z (Yq.image (fun j : Fin (r - 1) => q.getVert (2 * j.val)))
            have hsum_disj : ∑ u ∈ U, (Woutq.filter (F.Adj u)).card ≤ Woutq.card := by
              have hun : (U.biUnion (fun u => Woutq.filter (F.Adj u))).card = ∑ u ∈ U, (Woutq.filter (F.Adj u)).card :=
                Finset.card_biUnion (fun u hu v hv huv => hYq_disj u hu v hv huv)
              rw [← hun]
              exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ Woutq))
            have hz_not_img : z ∉ Yq.image (fun j : Fin (r - 1) => q.getVert (2 * j.val)) := fun h => by
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
              exact hz_notq (Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, hj⟩)
            have hU_split : ∑ u ∈ U, (Woutq.filter (F.Adj u)).card =
                (Woutq.filter (F.Adj z)).card + ∑ j ∈ Yq, (Woutq.filter (F.Adj (q.getVert (2 * j.val)))).card := by
              rw [Finset.sum_insert hz_not_img, Finset.sum_image (fun a _ b _ hab => Fin.ext (by
                have := hq_inj (2 * a.val) (2 * b.val) (by omega) (by omega) hab; omega))]
            have hYq_ge : (Winq.filter (F.Adj z)).card ≤ Yq.card := by
              have hsub : Winq.filter (F.Adj z) ⊆ Yq.image wq := fun w hw => by
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
                exact Finset.mem_image.mpr ⟨j, hYq_cov j (Finset.mem_filter.mp hw).2, rfl⟩
              exact (Finset.card_le_card hsub).trans Finset.card_image_le
            have hz_out_lb : d - Yq.card ≤ (Woutq.filter (F.Adj z)).card := by
              have hsub : W.filter (F.Adj z) ⊆ Winq.filter (F.Adj z) ∪ Woutq.filter (F.Adj z) := fun w hw => by
                by_cases h : w ∈ Winq
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hw).2⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, h⟩, (Finset.mem_filter.mp hw).2⟩)
              have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              have h2 := hdeg z hzX; rw [← hF_W_deg z hzX] at h2; omega
            have hxiq_out_lb : d - (r - 2) ≤ (Woutq.filter (F.Adj (q.getVert (2 * iq.val)))).card := by
              have hsub : W.filter (F.Adj (xq iq_r)) ⊆ Winq.filter (F.Adj (xq iq_r)) ∪ Woutq.filter (F.Adj (xq iq_r)) := fun w hw => by
                by_cases h : w ∈ Winq
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hw).2⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, h⟩, (Finset.mem_filter.mp hw).2⟩)
              have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              have h2 := hdeg (xq iq_r) ((hparq (2 * iq.val) (by omega)).1 (by omega))
              rw [← hF_W_deg (xq iq_r) ((hparq (2 * iq.val) (by omega)).1 (by omega))] at h2
              show d - (r - 2) ≤ (Woutq.filter (F.Adj (xq iq_r))).card; omega
            have hother_lb : ∀ j ∈ Yq, d - (r - 1) ≤ (Woutq.filter (F.Adj (q.getVert (2 * j.val)))).card := fun j _ => by
              have hxX := (hparq (2 * j.val) (by omega)).1 (by omega)
              have hsub : W.filter (F.Adj (q.getVert (2 * j.val))) ⊆ Winq ∪ Woutq.filter (F.Adj (q.getVert (2 * j.val))) := fun w hw => by
                by_cases h : w ∈ Winq; · exact Finset.mem_union_left _ h
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, h⟩, (Finset.mem_filter.mp hw).2⟩)
              have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              have h2 := hdeg _ hxX; rw [← hF_W_deg _ hxX] at h2; omega
            have hsum_Y : (d - (r - 2)) + (Yq.card - 1) * (d - (r - 1)) ≤
                ∑ j ∈ Yq, (Woutq.filter (F.Adj (q.getVert (2 * j.val)))).card := by
              rw [← Finset.add_sum_erase _ _ hiq_Y]
              have hrest : (Yq.card - 1) * (d - (r - 1)) ≤ ∑ j ∈ Yq.erase iq, (Woutq.filter (F.Adj (q.getVert (2 * j.val)))).card := by
                calc (Yq.card - 1) * (d - (r - 1))
                    = (Yq.erase iq).card * (d - (r - 1)) := by rw [Finset.card_erase_of_mem hiq_Y]
                  _ = ∑ _j ∈ Yq.erase iq, (d - (r - 1)) := by rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ ∑ j ∈ Yq.erase iq, (Woutq.filter (F.Adj (q.getVert (2 * j.val)))).card :=
                      Finset.sum_le_sum (fun j hj => hother_lb j (Finset.mem_of_mem_erase hj))
              omega
            have hYq_pos : 1 ≤ Yq.card := Finset.card_pos.mpr ⟨iq, hiq_Y⟩
            have hYq_le : Yq.card ≤ r - 1 := by
              calc Yq.card ≤ (Finset.univ : Finset (Fin (r - 1))).card := Finset.card_le_card (Finset.subset_univ _)
                _ = r - 1 := Finset.card_fin _
            have hmul : (Yq.card - 1) * (d - (r - 1)) ≥ (Yq.card - 1) * 1 := Nat.mul_le_mul_left _ (by omega)
            rw [hU_split] at hsum_disj
            clear * - hsum_disj hz_out_lb hsum_Y hWoutq_card hw2d hr_ge2 hr_le_d hYq_pos hYq_le hmul; omega
          -- So `F.Adj (xq iq_r) (wq (mq - 1))` holds!
          have hxiq_wm1 : F.Adj (xq iq_r) (wq ⟨mq.val - 1, by omega⟩) := by
            have heq : Winq.filter (F.Adj (xq iq_r)) = Winq :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Winq) (by rw [hxiq_all_in, hWinq_card])
            have hmem : wq ⟨mq.val - 1, by omega⟩ ∈ Winq.filter (F.Adj (xq iq_r)) := by
              rw [heq]; exact Finset.mem_image.mpr ⟨⟨mq.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩
            exact (Finset.mem_filter.mp hmem).2
          -- Pick `u1 ∈ Woutq.filter (F.Adj z)`.
          have hNzq_pos : 0 < (Woutq.filter (F.Adj z)).card := by
            have hsub : W.filter (F.Adj z) ⊆ Winq ∪ Woutq.filter (F.Adj z) := fun w hw => by
              by_cases h : w ∈ Winq; · exact Finset.mem_union_left _ h
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, h⟩, (Finset.mem_filter.mp hw).2⟩)
            have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have h2 := hdeg z hzX; rw [← hF_W_deg z hzX] at h2; omega
          obtain ⟨u1, hu1⟩ := Finset.card_pos.mp hNzq_pos
          have hu1W := (Finset.mem_filter.mp hu1).1
          have hzu1 := (Finset.mem_filter.mp hu1).2
          have hz0u1 : F.Adj z0 u1 := hF_of_G z0 hz0X u1 (Finset.mem_sdiff.mp hu1W).1 (hz0_all u1 (Finset.mem_sdiff.mp hu1W).1)
          -- Build the 5-part spliced list of length `2 * r + 1`:
          -- `q.support[0..2*iq]` ++ `(q.support[2*iq+2 .. 2*mq-1]).reverse` ++ `[wq iq, z, u1]` ++ `q.support[2*mq .. 2*r-2]`!
          let s1 := q.support.take (2 * iq.val + 1)
          let s2 := ((q.support.drop (2 * iq.val + 2)).take (2 * mq.val - 2 * iq.val - 2)).reverse
          let s3 := [wq iq, z, u1]
          let s4 := q.support.drop (2 * mq.val)
          let lq := s1 ++ s2 ++ s3 ++ s4
          have hq_sup_len : q.support.length = 2 * r - 1 := by rw [q.length_support, hq_l]; omega
          have hs1_len : s1.length = 2 * iq.val + 1 := by dsimp only [s1]; rw [List.length_take, hq_sup_len]; omega
          have hs2_len : s2.length = 2 * mq.val - 2 * iq.val - 2 := by
            dsimp only [s2]; rw [List.length_reverse, List.length_take, List.length_drop, hq_sup_len]; omega
          have hs4_len : s4.length = 2 * r - 1 - 2 * mq.val := by dsimp only [s4]; rw [List.length_drop, hq_sup_len]
          have hlq_len : lq.length = 2 * r + 1 := by
            dsimp only [lq, s3]; rw [List.length_append, List.length_append, List.length_append, hs1_len, hs2_len, hs4_len]
            simp only [List.length_cons, List.length_nil]; omega
          -- Check `lq.Nodup` via index disjointness in `q.support` + `{z, u1} ∉ q.support`!
          have hzu1_notq : z ∉ q.support ∧ u1 ∉ q.support := by
            constructor <;> intro hm <;> obtain ⟨j, hj, heqj⟩ := List.getElem_of_mem hm <;>
              rw [walk_support_getElem] at heqj <;> rw [hq_sup_len] at hj
            · by_cases hev : j % 2 = 0
              · exact hz_notq (Finset.mem_image.mpr ⟨⟨j / 2, by omega⟩, Finset.mem_univ _, by
                  show q.getVert (2 * (j / 2)) = z; rw [show 2 * (j / 2) = j by omega]; exact heqj⟩)
              · exact Finset.disjoint_left.mp hdisj hzX (heqj ▸ (hparq j (by omega)).2 (by omega))
            · by_cases hev : j % 2 = 0
              · exact Finset.disjoint_left.mp hdisj ((hparq j (by omega)).1 hev) (heqj ▸ (Finset.mem_sdiff.mp hu1W).1)
              · exact (Finset.mem_sdiff.mp hu1W).2 (heqj ▸ Finset.mem_image.mpr ⟨⟨j / 2, by omega⟩, Finset.mem_univ _, by
                  show q.getVert (2 * (j / 2) + 1) = q.getVert j; rw [show 2 * (j / 2) + 1 = j by omega]⟩)
          have hmem_idx : ∀ {L : List (Fin N)} {x : Fin N}, x ∈ L →
              (L = s1 → ∃ (j : ℕ) (hj : j < 2 * iq.val + 1), q.support[j]'(by omega) = x) ∧
              (L = s2 → ∃ (j : ℕ) (hj : 2 * iq.val + 2 ≤ j ∧ j < 2 * mq.val), q.support[j]'(by omega) = x) ∧
              (L = s4 → ∃ (j : ℕ) (hj : 2 * mq.val ≤ j ∧ j < 2 * r - 1), q.support[j]'(by omega) = x) := fun {L x} hx => by
            refine ⟨fun hL => ?_, fun hL => ?_, fun hL => ?_⟩
            · subst hL; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
              rw [hs1_len] at hj; exact ⟨j, hj, by dsimp only [s1]; rw [List.getElem_take]⟩
            · subst hL; rw [List.mem_reverse] at hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
              rw [List.length_take, List.length_drop, hq_sup_len] at hj
              refine ⟨2 * iq.val + 2 + j, ⟨by omega, by omega⟩, ?_⟩
              rw [List.getElem_take, List.getElem_drop]
            · subst hL; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
              rw [hs4_len] at hj; exact ⟨2 * mq.val + j, ⟨by omega, by omega⟩, by dsimp only [s4]; rw [List.getElem_drop]⟩
          have hwq_eq : wq iq = q.support[2 * iq.val + 1]'(by omega) := (walk_support_getElem q (by omega)).symm
          have hnd_s1 : s1.Nodup := hq_p.support_nodup.take
          have hnd_s2 : s2.Nodup := List.nodup_reverse.mpr (hq_p.support_nodup.drop.take)
          have hnd_s3 : s3.Nodup := by
            refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_singleton _⟩⟩
            · rcases List.mem_cons.mp h with h1 | h2
              · exact hzu1_notq.1 (h1 ▸ hwq_eq ▸ List.getElem_mem _)
              · exact hzu1_notq.2 ((List.mem_singleton.mp h2) ▸ hwq_eq ▸ List.getElem_mem _)
            · exact Finset.disjoint_left.mp hdisj hzX ((List.mem_singleton.mp h) ▸ (Finset.mem_sdiff.mp hu1W).1)
          have hnd_s4 : s4.Nodup := hq_p.support_nodup.drop
          have hnd12 : (s1 ++ s2).Nodup := List.nodup_append.mpr ⟨hnd_s1, hnd_s2, fun u hu v hv heq => by
            subst heq; obtain ⟨j1, hj1, he1⟩ := (hmem_idx hu).1 rfl; obtain ⟨j2, ⟨hj2a, _⟩, he2⟩ := (hmem_idx hv).2.1 rfl
            have := (List.Nodup.getElem_inj_iff hq_p.support_nodup).mp (he1.trans he2.symm); omega⟩
          have hnd123 : (s1 ++ s2 ++ s3).Nodup := List.nodup_append.mpr ⟨hnd12, hnd_s3, fun u hu v hv heq => by
            subst heq
            have hu_idx : ∃ (j : ℕ) (hj : j < 2 * iq.val + 1 ∨ (2 * iq.val + 2 ≤ j ∧ j < 2 * mq.val)), q.support[j]'(by rcases hj with h | ⟨_, h⟩ <;> omega) = u := by
              rcases List.mem_append.mp hu with h1 | h2
              · obtain ⟨j, hj, he⟩ := (hmem_idx h1).1 rfl; exact ⟨j, Or.inl hj, he⟩
              · obtain ⟨j, ⟨hja, hjb⟩, he⟩ := (hmem_idx h2).2.1 rfl; exact ⟨j, Or.inr ⟨hja, hjb⟩, he⟩
            obtain ⟨j, hj, hej⟩ := hu_idx
            simp only [s3, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · have := (List.Nodup.getElem_inj_iff hq_p.support_nodup).mp (hej.trans hwq_eq); rcases hj with h | ⟨h, _⟩ <;> omega
            · exact hzu1_notq.1 (hej ▸ List.getElem_mem _)
            · exact hzu1_notq.2 (hej ▸ List.getElem_mem _)⟩
          have hlq_nd : lq.Nodup := List.nodup_append.mpr ⟨hnd123, hnd_s4, fun u hu v hv heq => by
            subst heq; obtain ⟨j4, ⟨hj4a, _⟩, he4⟩ := (hmem_idx hv).2.2 rfl
            rcases List.mem_append.mp hu with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · obtain ⟨j1, hj1, he1⟩ := (hmem_idx h1).1 rfl
                have := (List.Nodup.getElem_inj_iff hq_p.support_nodup).mp (he1.trans he4.symm); omega
              · obtain ⟨j2, ⟨_, hj2b⟩, he2⟩ := (hmem_idx h2).2.1 rfl
                have := (List.Nodup.getElem_inj_iff hq_p.support_nodup).mp (he2.trans he4.symm); omega
            · simp only [s3, List.mem_cons, List.not_mem_nil, or_false] at h3
              rcases h3 with rfl | rfl | rfl
              · have := (List.Nodup.getElem_inj_iff hq_p.support_nodup).mp (hwq_eq.symm.trans he4.symm); omega
              · exact hzu1_notq.1 (he4 ▸ List.getElem_mem _)
              · exact hzu1_notq.2 (he4 ▸ List.getElem_mem _)⟩
          -- Check `lq.IsChain F.Adj`!
          have hq_ch : q.support.IsChain F.Adj := SimpleGraph.Walk.isChain_adj_support q
          have hs1_ne : s1 ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hs2_ne : s2 ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hs3_ne : s3 ≠ [] := List.cons_ne_nil _ _
          have hs4_ne : s4 ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hs1_last : s1.getLast hs1_ne = xq iq_r := by
            rw [List.getLast_eq_getElem]; dsimp only [s1]; rw [List.getElem_take, walk_support_getElem]
            show q.getVert (s1.length - 1) = q.getVert (2 * iq.val); congr 1; omega
          have hs2_hd : s2.head hs2_ne = wq ⟨mq.val - 1, by omega⟩ := by
            rw [List.head_eq_getElem_zero]; dsimp only [s2]
            rw [List.getElem_reverse, List.getElem_take, List.getElem_drop, walk_support_getElem]
            show q.getVert _ = q.getVert (2 * (mq.val - 1) + 1)
            congr 1; rw [List.length_take, List.length_drop, hq_sup_len]; omega
          have hs2_last : s2.getLast hs2_ne = q.getVert (2 * iq.val + 2) := by
            rw [List.getLast_eq_getElem]; dsimp only [s2]
            rw [List.getElem_reverse, List.getElem_take, List.getElem_drop, walk_support_getElem]
            congr 1; rw [List.length_reverse]; omega
          have hs4_hd : s4.head hs4_ne = z0 := by
            rw [List.head_eq_getElem_zero]; dsimp only [s4]; rw [List.getElem_drop, walk_support_getElem]
            simp only [Nat.add_zero]; exact hmq
          have hch_s2 : s2.IsChain F.Adj := by
            dsimp only [s2]
            exact (List.isChain_reverse.mpr (((hq_ch.drop (2 * iq.val + 2)).take (2 * mq.val - 2 * iq.val - 2)).imp (fun _ _ h => h.symm)))
          have hch_s3 : s3.IsChain F.Adj :=
            List.IsChain.cons_cons hziq.symm (List.IsChain.cons_cons hzu1 (List.IsChain.singleton u1))
          have hch12 : (s1 ++ s2).IsChain F.Adj :=
            isChain_append_of_ne_nil hs1_ne hs2_ne (hq_ch.take _) hch_s2 (by rw [hs1_last, hs2_hd]; exact hxiq_wm1)
          have hch123 : (s1 ++ s2 ++ s3).IsChain F.Adj :=
            isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hs2_ne) hs3_ne hch12 hch_s3 (by
              rw [List.getLast_append_of_ne_nil _ hs2_ne, hs2_last]; exact (q.adj_getVert_succ (by omega : 2 * iq.val + 1 < q.length)).symm)
          have hlq_ch : lq.IsChain F.Adj :=
            isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hs3_ne) hs4_ne hch123 (hq_ch.drop _) (by
              rw [List.getLast_append_of_ne_nil _ hs3_ne, hs4_hd]
              show F.Adj u1 z0; exact hz0u1.symm)
          have hlq_ne : lq ≠ [] := List.append_ne_nil_of_right_ne_nil _ hs4_ne
          have hlq_hd : lq.head hlq_ne = a := by
            dsimp only [lq]
            have h12 : s1 ++ s2 ≠ [] := List.append_ne_nil_of_left_ne_nil hs1_ne s2
            have h123 : s1 ++ s2 ++ s3 ≠ [] := List.append_ne_nil_of_left_ne_nil h12 s3
            rw [List.head_append_of_ne_nil h123, List.head_append_of_ne_nil h12,
                List.head_append_of_ne_nil hs1_ne, List.head_eq_getElem_zero]
            dsimp only [s1]; rw [List.getElem_take, walk_support_getElem, SimpleGraph.Walk.getVert_zero]
          have hlq_last : lq.getLast hlq_ne = b := by
            dsimp only [lq]; rw [List.getLast_append_of_ne_nil _ hs4_ne, List.getLast_eq_getElem]
            dsimp only [s4]; rw [List.getElem_drop, walk_support_getElem]
            rw [show 2 * mq.val + (s4.length - 1) = q.length by omega, SimpleGraph.Walk.getVert_length]
          obtain ⟨q', hq'_sup⟩ := walk_of_isChain lq hlq_ne a b hlq_ch hlq_hd hlq_last
          have hq'_path : q'.IsPath := (SimpleGraph.Walk.isPath_def q').mpr (hq'_sup ▸ hlq_nd)
          have hq'_len : q'.length = 2 * r := by have := q'.length_support; rw [hq'_sup, hlq_len] at this; omega
          have := hq_max q' hq'_path; omega
        -- Apply `hkill_lt` to `p` (if `i0 < m`) or `p.reverse` (if `m < i0`)!
        have hi0_ne_m : i0.val ≠ m.val := fun h => hm_notY i0 h hzi0
        by_cases hlt : i0.val < m.val
        · exact hkill_lt hx1 hx2 hx12 p hp_path hp_len_eq hmax_p m i0 hzm hlt hz_notin hzi0
        · let mr : Fin r := ⟨r - 1 - m.val, by omega⟩
          let ir : Fin (r - 1) := ⟨r - 2 - i0.val, by omega⟩
          have hmr : p.reverse.getVert (2 * mr.val) = z0 := by
            rw [hrev_gv (2 * mr.val) (by omega), show p.length - 2 * mr.val = 2 * m.val by dsimp only [mr]; omega]; exact hzm
          have hir : F.Adj z (p.reverse.getVert (2 * ir.val + 1)) := by
            rw [hrev_gv (2 * ir.val + 1) (by omega), show p.length - (2 * ir.val + 1) = 2 * i0.val + 1 by dsimp only [ir]; omega]; exact hzi0
          exact hkill_lt hx2 hx1 hx12.symm p.reverse hprev_path hprev_len hmax_rev mr ir hmr (by dsimp only [mr, ir]; omega) hz_notin_rev hir
    · -- Case A: `z0 ∉ Xin`. Apply `bip_disjoint_ext` to `z0`!
      have hmax_p : ∀ p' : F.Walk x1 x2, p'.IsPath → p'.length ≤ 2 * r - 2 := fun p' hp' => hp_len_eq ▸ hmax p' hp'
      obtain ⟨Yidx, hYcov, hYdisj⟩ := bip_disjoint_ext F hdisj hbip hx1 hx2 hx12 hr_ge2 p hp_path hp_len_eq hmax_p hz0X hz0_in
      let i0 : Fin (r - 1) := ⟨0, by omega⟩
      have hi0_Y : i0 ∈ Yidx := hYcov i0 (hF_of_G z0 hz0X (wv i0) (hwv_W i0) (hz0_all (wv i0) (hwv_W i0)))
      have hx0_mem : xv ⟨0, by omega⟩ ∈ insert z0 (Yidx.image (fun j : Fin (r - 1) => p.getVert (2 * j.val))) :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i0, hi0_Y, rfl⟩)
      have hz0_ne : z0 ≠ xv ⟨0, by omega⟩ := fun h => hz0_in (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩)
      have hdj := hYdisj z0 (Finset.mem_insert_self _ _) (xv ⟨0, by omega⟩) hx0_mem hz0_ne
      have hx0_out0 : (Wout.filter (F.Adj (xv ⟨0, by omega⟩))).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun w hw hadj =>
          Finset.disjoint_left.mp hdj (Finset.mem_filter.mpr ⟨hw, hF_of_G z0 hz0X w (Finset.mem_sdiff.mp hw).1 (hz0_all w (Finset.mem_sdiff.mp hw).1)⟩)
            (Finset.mem_filter.mpr ⟨hw, hadj⟩)))
      have hsub : W.filter (F.Adj (xv ⟨0, by omega⟩)) ⊆ Win ∪ Wout.filter (F.Adj (xv ⟨0, by omega⟩)) := fun w hw => by
        by_cases h : w ∈ Win; · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, h⟩, (Finset.mem_filter.mp hw).2⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := hdeg (xv ⟨0, by omega⟩) (hxv_X ⟨0, by omega⟩)
      rw [← hF_W_deg _ (hxv_X ⟨0, by omega⟩)] at h2
      omega

end Thm22aCore

/- === Bundled from Thm2_2a_Split.lean === -/

namespace Thm22aSplit

open SimpleGraph Finset Thm2Common HopSpanning Thm22aCore
open scoped Classical

private lemma star_center_of_no_matching' {V : Type*} [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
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
        have : 1 ≤ B.card := Finset.card_pos.mpr ⟨b0, hb0⟩; omega
    · push Not at ha_other
      refine ⟨a0, fun a ha b hb hab => ?_, ?_⟩
      · exact ha_other a (Finset.mem_of_mem_erase ha) (Finset.mem_erase.mp ha).1 b (Finset.mem_of_mem_erase hb) hab
      · have ha0_notB : a0 ∉ B := fun h => Finset.disjoint_left.mp hdisj ha0 h
        rw [Finset.erase_eq_of_notMem ha0_notB, Finset.card_erase_of_mem ha0]
        have : 1 ≤ A.card := Finset.card_pos.mpr ⟨a0, ha0⟩; omega
  · push Not at hex
    obtain ⟨v0⟩ := ‹Nonempty V›
    refine ⟨v0, fun a ha b hb hab => hex a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab, ?_⟩
    by_cases hvA : v0 ∈ A
    · have hvB : v0 ∉ B := fun h => Finset.disjoint_left.mp hdisj hvA h
      rw [Finset.erase_eq_of_notMem hvB, Finset.card_erase_of_mem hvA]
      have : 1 ≤ A.card := Finset.card_pos.mpr ⟨v0, hvA⟩; omega
    · rw [Finset.erase_eq_of_notMem hvA]
      have := Finset.pred_card_le_card_erase (a := v0) (s := B); omega

/- ### 1. Exact Decidable Parameter Picker (`split_arith_all`) -/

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

private def anyNat (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range (hi + 1 - lo)).any (fun d => p (lo + d))

private lemma anyNat_sound {lo hi : ℕ} {p : ℕ → Bool} (h : anyNat lo hi p = true) :
    ∃ x, lo ≤ x ∧ x ≤ hi ∧ p x = true := by
  unfold anyNat at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hd, hpd⟩ := h
  have hdlt := List.mem_range.mp hd
  exact ⟨lo + d, by omega, by omega, hpd⟩

private def hopUnivBool (r w d : ℕ) : Bool :=
  decide (2 ≤ r ∧ r ≤ d + 1 ∧ w + 1 ≤ 2 * d)

private def validTuple (h eA r1 r1p : ℕ) : Bool :=
  let r2 := 12 - r1
  let r2p := 11 - r1p
  let wA := 17 + eA
  let wB := 19 - eA
  let lA1 := 6
  let lB1 := 6 - eA
  let lA2 := min 6 (max 3 (2 + h + eA))
  let lB2 := if eA = 4 ∧ h = 1 then 2 else 5 - eA
  let dA1 := wA - lA1
  let dB1 := wB - lB1
  let dA2 := wA - lA2
  let dB2 := wB - lB2
  decide (3 ≤ r1 ∧ r1 ≤ 9 ∧ 2 ≤ r1p ∧ r1p ≤ r1 ∧ 2 ≤ r2p ∧ r2p ≤ r2) &&
  decide (5 ≤ wA - lA1 - (r2p * lA2) / (r2p - 1) ∧
          4 ≤ wB - (r1p * lB1) / (r1p - 1) - (r2p * lB2) / (r2p - 1)) &&
  hopUnivBool r1 (wA - 3) (dA1 - 3) &&
  hopBool r2 (wB - 3) (dB2 - 3) &&
  hopBool r1 (wB - 3) (dB1 - 3) &&
  hopBool r2 (wA - 3) (dA2 - 3) &&
  hopUnivBool r1p (wA - 4) (dA1 - 4) &&
  hopUnivBool r1p (wA - 3) (dA1 - 3) &&
  hopBool r2p (wB - 5) (dB2 - 5) &&
  hopBool r1p (wB - 5) (dB1 - 5) &&
  hopBool r2p (wA - 5) (dA2 - 5)

private def checkSplitAll : Bool :=
  allNat 0 1 (fun h =>
    allNat 0 4 (fun eA =>
      allNat 3 12 (fun m1 =>
        allNat (max 3 (15 - m1)) 12 (fun m2 =>
          anyNat (max 3 (12 - m2)) (min 9 m1) (fun r1 =>
            validTuple h eA r1 (r1 - 1) || validTuple h eA r1 r1)))))

private lemma checkSplitAll_true : checkSplitAll = true := by decide

private lemma split_arith_all {h eA m1 m2 : ℕ} (hh : h ≤ 1) (heA : eA ≤ 4)
    (hm1 : 3 ≤ m1) (hm1u : m1 ≤ 12) (hm2 : 3 ≤ m2) (hm2u : m2 ≤ 12) (hsum : 15 ≤ m1 + m2) :
    let wA := 17 + eA
    let wB := 19 - eA
    let lA1 := 6
    let lB1 := 6 - eA
    let lA2 := min 6 (max 3 (2 + h + eA))
    let lB2 := if eA = 4 ∧ h = 1 then 2 else 5 - eA
    let dA1 := wA - lA1
    let dB1 := wB - lB1
    let dA2 := wA - lA2
    let dB2 := wB - lB2
    ∃ r1 r2 r1p r2p : ℕ,
      r1 + r2 = 12 ∧ r1p + r2p = 11 ∧
      3 ≤ r1 ∧ r1 ≤ m1 ∧ 3 ≤ r2 ∧ r2 ≤ m2 ∧
      2 ≤ r1p ∧ r1p ≤ r1 ∧ 2 ≤ r2p ∧ r2p ≤ r2 ∧
      5 ≤ wA - lA1 - (r2p * lA2) / (r2p - 1) ∧
      4 ≤ wB - (r1p * lB1) / (r1p - 1) - (r2p * lB2) / (r2p - 1) ∧
      (r1 ≤ dA1 - 3 + 1 ∧ wA - 3 + 1 ≤ 2 * (dA1 - 3)) ∧
      hopBool r2 (wB - 3) (dB2 - 3) = true ∧
      hopBool r1 (wB - 3) (dB1 - 3) = true ∧
      hopBool r2 (wA - 3) (dA2 - 3) = true ∧
      (r1p ≤ dA1 - 4 + 1 ∧ wA - 4 + 1 ≤ 2 * (dA1 - 4)) ∧
      (r1p ≤ dA1 - 3 + 1 ∧ wA - 3 + 1 ≤ 2 * (dA1 - 3)) ∧
      hopBool r2p (wB - 5) (dB2 - 5) = true ∧
      hopBool r1p (wB - 5) (dB1 - 5) = true ∧
      hopBool r2p (wA - 5) (dA2 - 5) = true := by
  have h1 := allNat_sound checkSplitAll_true h (Nat.zero_le _) hh
  have h2 := allNat_sound h1 eA (Nat.zero_le _) heA
  have h3 := allNat_sound h2 m1 hm1 hm1u
  have h4 := allNat_sound h3 m2 (by omega) hm2u
  obtain ⟨r1, hr1_lo, hr1_hi, hr1_ok⟩ := anyNat_sound h4
  have hex : ∃ r1p, validTuple h eA r1 r1p = true := by
    rw [Bool.or_eq_true] at hr1_ok
    rcases hr1_ok with h' | h'
    · exact ⟨r1 - 1, h'⟩
    · exact ⟨r1, h'⟩
  obtain ⟨r1p, hvt⟩ := hex
  unfold validTuple hopUnivBool at hvt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvt
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr1_3, hr1_9, hr1p_2, hr1p_le, hr2p_2, hr2p_le⟩, hA2, hB2⟩, _, hu1a, hu1b⟩,
    h12_b2⟩, h12_b1⟩, h12_a2⟩, _, hu2a, hu2b⟩, _, hu3a, hu3b⟩, h11_b2⟩, h11_b1⟩, h11_a2⟩ := hvt
  exact ⟨r1, 12 - r1, r1p, 11 - r1p, by omega, by omega,
    hr1_3, by omega, by omega, by omega, hr1p_2, hr1p_le, hr2p_2, hr2p_le,
    hA2, hB2, ⟨hu1a, hu1b⟩, h12_b2, h12_b1, h12_a2, ⟨hu2a, hu2b⟩, ⟨hu3a, hu3b⟩,
    h11_b2, h11_b1, h11_a2⟩

/- ### 2. Unified Hop Oracles & Two-Hop Cycle Gluing (`glue_two_hops`) -/

private lemma hop_oracle_std {N d sub : ℕ} {C : SimpleGraph (Fin N)}
    {Y W ex : Finset (Fin N)} (hdisj : Disjoint Y W)
    (hY2 : 2 ≤ Y.card) (hsub_le : sub ≤ W.card) (hex_le : (W ∩ ex).card ≤ sub)
    (hdeg : ∀ x ∈ Y, d ≤ (W.filter (C.Adj x)).card)
    (hhop : hopBool Y.card (W.card - sub) (d - sub) = true) :
    ∀ x1 ∈ Y, ∀ x2 ∈ Y, x1 ≠ x2 →
      ∃ l : List (Fin N), l.length = 2 * Y.card - 1 ∧ l.Nodup ∧
        (∀ z ∈ l, z ∈ Y ∪ (W \ ex)) ∧ l.IsChain C.Adj ∧
        ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2 := by
  intro x1 hx1 x2 hx2 hx12
  have hsdiff_card : W.card - sub ≤ (W \ ex).card := by
    have h1 : (W \ ex).card + (W ∩ ex).card = W.card := Finset.card_sdiff_add_card_inter W ex
    omega
  obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq hsdiff_card
  have hW'W : W' ⊆ W := hW'sub.trans Finset.sdiff_subset
  have hdeg' : ∀ x ∈ Y, d - sub ≤ (W'.filter (C.Adj x)).card := fun x hx => by
    have hsub : W.filter (C.Adj x) ⊆ W'.filter (C.Adj x) ∪ (W \ W') := fun w hw => by
      by_cases hw' : w ∈ W'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw', (Finset.mem_filter.mp hw).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hw'⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (W \ W').card = sub := by rw [Finset.card_sdiff_of_subset hW'W, hW'card]; omega
    have h3 := hdeg x hx; omega
  obtain ⟨l, hl1, hl2, hl3, hl4, hl5⟩ :=
    hop_path_list (hdisj.mono_right hW'W) hdeg' (by rw [hW'card]; exact hopBool_sound hY2 hhop) hx1 hx2 hx12
  exact ⟨l, hl1, hl2, fun z hz => by
    rcases Finset.mem_union.mp (hl3 z hz) with hY | hW'
    · exact Finset.mem_union_left _ hY
    · exact Finset.mem_union_right _ (hW'sub hW'), hl4, hl5⟩

private lemma hop_oracle_univ {N d sub : ℕ} {C : SimpleGraph (Fin N)}
    {Y W ex : Finset (Fin N)} {z0 : Fin N} (hdisj : Disjoint Y W)
    (hz0Y : z0 ∈ Y) (hz0_all : ∀ w ∈ W, C.Adj z0 w)
    (hY2 : 2 ≤ Y.card) (hsub_le : sub ≤ W.card) (hex_le : (W ∩ ex).card ≤ sub)
    (hdeg : ∀ x ∈ Y, d ≤ (W.filter (C.Adj x)).card)
    (hrd : Y.card ≤ d - sub + 1) (hw2d : W.card - sub + 1 ≤ 2 * (d - sub)) :
    ∀ x1 ∈ Y, ∀ x2 ∈ Y, x1 ≠ x2 →
      ∃ l : List (Fin N), l.length = 2 * Y.card - 1 ∧ l.Nodup ∧
        (∀ z ∈ l, z ∈ Y ∪ (W \ ex)) ∧ l.IsChain C.Adj ∧
        ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2 := by
  intro x1 hx1 x2 hx2 hx12
  have hsdiff_card : W.card - sub ≤ (W \ ex).card := by
    have h1 : (W \ ex).card + (W ∩ ex).card = W.card := Finset.card_sdiff_add_card_inter W ex
    omega
  obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq hsdiff_card
  have hW'W : W' ⊆ W := hW'sub.trans Finset.sdiff_subset
  have hdeg' : ∀ x ∈ Y, d - sub ≤ (W'.filter (C.Adj x)).card := fun x hx => by
    have hsub : W.filter (C.Adj x) ⊆ W'.filter (C.Adj x) ∪ (W \ W') := fun w hw => by
      by_cases hw' : w ∈ W'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw', (Finset.mem_filter.mp hw).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hw'⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (W \ W').card = sub := by rw [Finset.card_sdiff_of_subset hW'W, hW'card]; omega
    have h3 := hdeg x hx; omega
  obtain ⟨l, hl1, hl2, hl3, hl4, hl5⟩ :=
    hop_path_list_with_univ (hdisj.mono_right hW'W) hz0Y (fun w hw => hz0_all w (hW'W hw))
      hdeg' hY2 hrd (by rw [hW'card]; exact hw2d) hx1 hx2 hx12
  exact ⟨l, hl1, hl2, fun z hz => by
    rcases Finset.mem_union.mp (hl3 z hz) with hY | hW'
    · exact Finset.mem_union_left _ hY
    · exact Finset.mem_union_right _ (hW'sub hW'), hl4, hl5⟩

private lemma glue_two_hops {N : ℕ} {C : SimpleGraph (Fin N)}
    (hnoC : ¬ (cycleGraph 27 ⊑ C))
    {Y1 Y2 U V : Finset (Fin N)}
    (hY1_ge2 : 2 ≤ Y1.card) (hY2_ge2 : 2 ≤ Y2.card)
    (hdisj_Y : Disjoint Y1 Y2) (hdisj_UV : Disjoint U V)
    (_hdisj_1U : Disjoint Y1 U) (hdisj_1V : Disjoint Y1 V)
    (hdisj_2U : Disjoint Y2 U) (_hdisj_2V : Disjoint Y2 V)
    {p1 p2 : List (Fin N)}
    (hp1_nd : p1.Nodup) (hp2_nd : p2.Nodup) (hp_disj : ∀ w ∈ p1, w ∉ p2)
    (hp1_ch : p1.IsChain C.Adj) (hp2_ch : p2.IsChain C.Adj)
    (hp1_ne : p1 ≠ []) (hp2_ne : p2 ≠ [])
    (hp1_nY : ∀ w ∈ p1, w ∉ Y1 ∧ w ∉ Y2) (hp2_nY : ∀ w ∈ p2, w ∉ Y1 ∧ w ∉ Y2)
    (hlen : p1.length + p2.length + 2 * (Y1.card + Y2.card) = 29)
    (ha1_deg : 2 ≤ (Y1.filter (C.Adj (p1.head hp1_ne))).card)
    (ha2_deg : 2 ≤ (Y1.filter (C.Adj (p2.getLast hp2_ne))).card)
    (hb1_deg : 2 ≤ (Y2.filter (C.Adj (p1.getLast hp1_ne))).card)
    (hb2_deg : 2 ≤ (Y2.filter (C.Adj (p2.head hp2_ne))).card)
    (hhop1 : ∀ x1 ∈ Y1, ∀ x2 ∈ Y1, x1 ≠ x2 →
      ∃ l : List (Fin N), l.length = 2 * Y1.card - 1 ∧ l.Nodup ∧
        (∀ z ∈ l, z ∈ Y1 ∪ (U \ (p1 ++ p2).toFinset)) ∧ l.IsChain C.Adj ∧
        ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2)
    (hhop2 : ∀ y1 ∈ Y2, ∀ y2 ∈ Y2, y1 ≠ y2 →
      ∃ l : List (Fin N), l.length = 2 * Y2.card - 1 ∧ l.Nodup ∧
        (∀ z ∈ l, z ∈ Y2 ∪ (V \ (p1 ++ p2).toFinset)) ∧ l.IsChain C.Adj ∧
        ∃ hne : l ≠ [], l.head hne = y1 ∧ l.getLast hne = y2) :
    False := by
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (Y1.filter (C.Adj (p1.head hp1_ne))).card)
  obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (a := x1) (s := Y1.filter (C.Adj (p2.getLast hp2_ne))); omega :
    0 < ((Y1.filter (C.Adj (p2.getLast hp2_ne))).erase x1).card)
  obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (Y2.filter (C.Adj (p1.getLast hp1_ne))).card)
  obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (a := y1) (s := Y2.filter (C.Adj (p2.head hp2_ne))); omega :
    0 < ((Y2.filter (C.Adj (p2.head hp2_ne))).erase y1).card)
  have hx1Y := (Finset.mem_filter.mp hx1).1; have ha1x1 := (Finset.mem_filter.mp hx1).2
  have hx21 := (Finset.mem_erase.mp hx2).1
  have hx2Y := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx2)).1
  have ha2x2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx2)).2
  have hy1Y := (Finset.mem_filter.mp hy1).1; have hb1y1 := (Finset.mem_filter.mp hy1).2
  have hy21 := (Finset.mem_erase.mp hy2).1
  have hy2Y := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy2)).1
  have hb2y2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy2)).2
  obtain ⟨l1, hl1_len, hl1_nd, hl1_sub, hl1_ch, hl1_ne, hl1_hd, hl1_last⟩ := hhop1 x2 hx2Y x1 hx1Y hx21
  obtain ⟨l2, hl2_len, hl2_nd, hl2_sub, hl2_ch, hl2_ne, hl2_hd, hl2_last⟩ := hhop2 y1 hy1Y y2 hy2Y hy21.symm
  let cyc := p1 ++ l2 ++ p2 ++ l1
  have hl2_disj_p1 : ∀ w ∈ p1, w ∉ l2 := fun w hwp hwl => by
    rcases Finset.mem_union.mp (hl2_sub w hwl) with hY | hV
    · exact (hp1_nY w hwp).2 hY
    · exact (Finset.mem_sdiff.mp hV).2 (List.mem_toFinset.mpr (List.mem_append_left p2 hwp))
  have hl2_disj_p2 : ∀ w ∈ p2, w ∉ l2 := fun w hwp hwl => by
    rcases Finset.mem_union.mp (hl2_sub w hwl) with hY | hV
    · exact (hp2_nY w hwp).2 hY
    · exact (Finset.mem_sdiff.mp hV).2 (List.mem_toFinset.mpr (List.mem_append_right p1 hwp))
  have hl1_disj_p1 : ∀ w ∈ p1, w ∉ l1 := fun w hwp hwl => by
    rcases Finset.mem_union.mp (hl1_sub w hwl) with hY | hU
    · exact (hp1_nY w hwp).1 hY
    · exact (Finset.mem_sdiff.mp hU).2 (List.mem_toFinset.mpr (List.mem_append_left p2 hwp))
  have hl1_disj_p2 : ∀ w ∈ p2, w ∉ l1 := fun w hwp hwl => by
    rcases Finset.mem_union.mp (hl1_sub w hwl) with hY | hU
    · exact (hp2_nY w hwp).1 hY
    · exact (Finset.mem_sdiff.mp hU).2 (List.mem_toFinset.mpr (List.mem_append_right p1 hwp))
  have hl1_disj_l2 : ∀ w ∈ l2, w ∉ l1 := fun w hw2 hw1 => by
    rcases Finset.mem_union.mp (hl2_sub w hw2) with hY2 | hV
    · rcases Finset.mem_union.mp (hl1_sub w hw1) with hY1 | hU
      · exact Finset.disjoint_left.mp hdisj_Y hY1 hY2
      · exact Finset.disjoint_left.mp hdisj_2U hY2 (Finset.mem_sdiff.mp hU).1
    · rcases Finset.mem_union.mp (hl1_sub w hw1) with hY1 | hU
      · exact Finset.disjoint_left.mp hdisj_1V hY1 (Finset.mem_sdiff.mp hV).1
      · exact Finset.disjoint_left.mp hdisj_UV (Finset.mem_sdiff.mp hU).1 (Finset.mem_sdiff.mp hV).1
  have hnd1 : (p1 ++ l2).Nodup := List.nodup_append.mpr ⟨hp1_nd, hl2_nd, fun u hu v hv heq => hl2_disj_p1 u hu (heq ▸ hv)⟩
  have hnd2 : (p1 ++ l2 ++ p2).Nodup := List.nodup_append.mpr ⟨hnd1, hp2_nd, fun u hu v hv heq => by
    subst heq; rcases List.mem_append.mp hu with h1 | h2
    · exact hp_disj _ h1 hv
    · exact hl2_disj_p2 _ hv h2⟩
  have hcyc_nd : cyc.Nodup := List.nodup_append.mpr ⟨hnd2, hl1_nd, fun u hu v hv heq => by
    subst heq; rcases List.mem_append.mp hu with h12 | hp2
    · rcases List.mem_append.mp h12 with hp1 | hl2'
      · exact hl1_disj_p1 _ hp1 hv
      · exact hl1_disj_l2 _ hl2' hv
    · exact hl1_disj_p2 _ hp2 hv⟩
  have hch1 : (p1 ++ l2).IsChain C.Adj :=
    isChain_append_of_ne_nil hp1_ne hl2_ne hp1_ch hl2_ch (by rw [hl2_hd]; exact hb1y1)
  have hch2 : (p1 ++ l2 ++ p2).IsChain C.Adj :=
    isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hl2_ne) hp2_ne hch1 hp2_ch
      (by rw [List.getLast_append_of_ne_nil _ hl2_ne, hl2_last]; exact hb2y2.symm)
  have hcyc_ch : cyc.IsChain C.Adj :=
    isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hp2_ne) hl1_ne hch2 hl1_ch
      (by rw [List.getLast_append_of_ne_nil _ hp2_ne, hl1_hd]; exact ha2x2)
  have hclen : cyc.length = 27 := by
    dsimp only [cyc]; rw [List.length_append, List.length_append, List.length_append, hl1_len, hl2_len]
    omega
  exact hnoC (cycle_of_list (by omega : 3 ≤ 27) cyc hclen hcyc_nd hcyc_ch (by
    rw [List.getLast_append_of_ne_nil _ hl1_ne, hl1_last,
        List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hp1_ne _) _),
        List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hp1_ne _),
        List.head_append_of_ne_nil hp1_ne]
    exact ha1x1.symm))

/- ### 3. Absorption + Two-Clique Closure (`split_close_ordered`) -/

set_option maxHeartbeats 1200000 in
private lemma split_close_ordered {N : ℕ}
    {C1 C2 : SimpleGraph (Fin N)}
    (hnoC1 : ¬ (cycleGraph 27 ⊑ C1)) (_hnoC2 : ¬ (cycleGraph 27 ⊑ C2))
    {S A B0 A0 B0' : Finset (Fin N)}
    (hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C1.Adj u v ∨ C2.Adj u v)
    (hS38 : S.card = 38)
    (hA0_A : A0 ⊆ A) (hB0'_B : B0' ⊆ B0)
    (hA_S : A ⊆ S) (hB0_S : B0 ⊆ S) (hdisjAB0 : Disjoint A B0)
    (hA0_ge4 : 4 ≤ A0.card) (hB0'_ge3 : 3 ≤ B0'.card)
    (hA0_cl : ∀ u ∈ A0, ∀ v ∈ A0, u ≠ v → C1.Adj u v)
    (hB0'_cl : ∀ u ∈ B0', ∀ v ∈ B0', u ≠ v → C1.Adj u v)
    (_hcross : ∀ a ∈ A0, ∀ b ∈ B0', C2.Adj a b)
    -- Abstract forbidden-path oracles (`12`-hop for `C2` of length `5`, `11`-hop for `C1` of length `7`,
    -- `11`-hop for `C2` of length `7` on `VA1` and on `VB1`!):
    (hno_C2_12 : ∀ a1 ∈ A0, ∀ a2 ∈ A0, a1 ≠ a2 → ∀ b1 ∈ B0', ∀ b2 ∈ B0', b1 ≠ b2 →
      ∀ w ∈ S, w ∉ A0 → w ∉ B0' → C2.Adj a1 w → C2.Adj w b1 → False)
    (hno_C1_11 : ∀ a1 ∈ A0, ∀ a2 ∈ A0, a1 ≠ a2 → ∀ b1 ∈ B0', ∀ b2 ∈ B0', ∀ b3 ∈ B0',
      b1 ≠ b2 → b1 ≠ b3 → b2 ≠ b3 →
      ∀ w1 ∈ S, ∀ w2 ∈ S, w1 ≠ w2 → w1 ∉ A0 → w1 ∉ B0' → w2 ∉ A0 → w2 ∉ B0' →
      C1.Adj a1 w1 → C1.Adj w1 b1 → C1.Adj b2 w2 → C1.Adj w2 a2 → False)
    (hno_C2_VA : ∀ a1 ∈ A0, ∀ a2 ∈ A0, a1 ≠ a2 → ∀ b1 ∈ B0', ∀ b2 ∈ B0', ∀ b3 ∈ B0',
      b1 ≠ b2 → b1 ≠ b3 → b2 ≠ b3 →
      ∀ u1 ∈ S, ∀ u2 ∈ S, u1 ≠ u2 → u1 ∉ A0 → u1 ∉ B0' → u2 ∉ A0 → u2 ∉ B0' →
      C2.Adj b1 u1 → C2.Adj u1 u2 → C2.Adj u2 b2 → False)
    (hno_C2_VB : ∀ a1 ∈ A0, ∀ a2 ∈ A0, ∀ a3 ∈ A0, a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
      ∀ b1 ∈ B0', ∀ b2 ∈ B0', b1 ≠ b2 →
      ∀ v1 ∈ S, ∀ v2 ∈ S, v1 ≠ v2 → v1 ∉ A0 → v1 ∉ B0' → v2 ∉ A0 → v2 ∉ B0' →
      C2.Adj a1 v1 → C2.Adj v1 v2 → C2.Adj v2 a2 → False) :
    CleanBip2 13 C1 C2 S := by
  have hA0_S : A0 ⊆ S := hA0_A.trans hA_S
  have hB0'_S : B0' ⊆ S := hB0'_B.trans hB0_S
  have hdisj0 : Disjoint A0 B0' := hdisjAB0.mono hA0_A hB0'_B
  -- Fact B1: every `w ∈ S \ (A0 ∪ B0')` is `100%` `C1` to `A0` OR `100%` `C1` to `B0'`!
  have hB1 : ∀ w ∈ S \ (A0 ∪ B0'), (∀ a ∈ A0, C1.Adj w a) ∨ (∀ b ∈ B0', C1.Adj w b) := by
    intro w hw
    have hwS := (Finset.mem_sdiff.mp hw).1
    have hwn := (Finset.mem_sdiff.mp hw).2
    have hwnA : w ∉ A0 := fun h => hwn (Finset.mem_union_left _ h)
    have hwnB : w ∉ B0' := fun h => hwn (Finset.mem_union_right _ h)
    by_contra hnot; push Not at hnot
    obtain ⟨⟨a1, ha1, hnA⟩, ⟨b1, hb1, hnB⟩⟩ := hnot
    have hC2a : C2.Adj a1 w := (hS_cov w hwS a1 (hA0_S ha1) (fun h => hwnA (h ▸ ha1))).resolve_left hnA |>.symm
    have hC2b : C2.Adj w b1 := (hS_cov w hwS b1 (hB0'_S hb1) (fun h => hwnB (h ▸ hb1))).resolve_left hnB
    obtain ⟨a2, ha2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha1]; omega : 0 < (A0.erase a1).card)
    obtain ⟨b2, hb2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb1]; omega : 0 < (B0'.erase b1).card)
    exact hno_C2_12 a1 ha1 a2 (Finset.mem_of_mem_erase ha2) (Finset.mem_erase.mp ha2).1.symm
      b1 hb1 b2 (Finset.mem_of_mem_erase hb2) (Finset.mem_erase.mp hb2).1.symm w hwS hwnA hwnB hC2a hC2b
  -- Partition `S` into `VA` and `VB`:
  let SA := (S \ (A0 ∪ B0')).filter (fun w => ∀ a ∈ A0, C1.Adj w a)
  let SB := (S \ (A0 ∪ B0')).filter (fun w => ¬ (∀ a ∈ A0, C1.Adj w a))
  have hSB_B0' : ∀ w ∈ SB, ∀ b ∈ B0', C1.Adj w b := fun w hw =>
    (hB1 w (Finset.mem_filter.mp hw).1).resolve_left (Finset.mem_filter.mp hw).2
  have hSA_A0 : ∀ w ∈ SA, ∀ a ∈ A0, C1.Adj w a := fun w hw => (Finset.mem_filter.mp hw).2
  have hdisj_SA_SB : Disjoint SA SB :=
    Finset.disjoint_left.mpr (fun w h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
  have hdisj_SA_A0 : Disjoint SA A0 :=
    Finset.disjoint_left.mpr (fun w h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_union_left _ h2))
  have hdisj_SA_B0' : Disjoint SA B0' :=
    Finset.disjoint_left.mpr (fun w h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_union_right _ h2))
  have hdisj_SB_A0 : Disjoint SB A0 :=
    Finset.disjoint_left.mpr (fun w h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_union_left _ h2))
  have hdisj_SB_B0' : Disjoint SB B0' :=
    Finset.disjoint_left.mpr (fun w h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_union_right _ h2))
  -- Check `E_{C1}(SA, B0')` and `E_{C1}(A0, SB)`:
  -- (1) Cannot BOTH be nonempty!
  have hnot_both : ¬ ((∃ u ∈ SA, ∃ b ∈ B0', C1.Adj u b) ∧ (∃ a ∈ A0, ∃ v ∈ SB, C1.Adj a v)) := by
    rintro ⟨⟨u, hu, b1, hb1, hub⟩, ⟨a2, ha2, v, hv, hav⟩⟩
    obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha2]; omega : 0 < (A0.erase a2).card)
    obtain ⟨b2, hb2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb1]; omega : 0 < (B0'.erase b1).card)
    obtain ⟨b3, hb3⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hb2, Finset.card_erase_of_mem hb1]; omega : 0 < ((B0'.erase b1).erase b2).card)
    have huS := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
    have hvS := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj_SA_SB hu (h ▸ hv)
    exact hno_C1_11 a1 (Finset.mem_of_mem_erase ha1) a2 ha2 (Finset.mem_erase.mp ha1).1
      b1 hb1 b2 (Finset.mem_of_mem_erase hb2) b3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3))
      (Finset.mem_erase.mp hb2).1.symm (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb3)).1.symm (Finset.mem_erase.mp hb3).1.symm
      u huS v hvS huv (fun h => Finset.disjoint_left.mp hdisj_SA_A0 hu h) (fun h => Finset.disjoint_left.mp hdisj_SA_B0' hu h)
      (fun h => Finset.disjoint_left.mp hdisj_SB_A0 hv h) (fun h => Finset.disjoint_left.mp hdisj_SB_B0' hv h)
      (hSA_A0 u hu a1 (Finset.mem_of_mem_erase ha1)).symm hub
      (hSB_B0' v hv b2 (Finset.mem_of_mem_erase hb2)).symm hav.symm
  -- (2) `E_{C1}(SA, B0')` has no 2-matching!
  have hno_m2_SA : ∀ u1 ∈ SA, ∀ u2 ∈ SA, ∀ b1 ∈ B0', ∀ b2 ∈ B0',
      u1 ≠ u2 → b1 ≠ b2 → C1.Adj u1 b1 → C1.Adj u2 b2 → False := by
    intro u1 hu1 u2 hu2 b1 hb1 b2 hb2 hu12 hb12 h1 h2
    obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_two_mem (by omega : 2 ≤ A0.card)
    obtain ⟨b3, hb3⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb12.symm, hb2⟩), Finset.card_erase_of_mem hb1]; omega :
      0 < ((B0'.erase b1).erase b2).card)
    exact hno_C1_11 a1 ha1 a2 ha2 ha12 b1 hb1 b2 hb2 b3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3))
      hb12 (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb3)).1.symm (Finset.mem_erase.mp hb3).1.symm
      u1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu1).1).1 u2 (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).1 hu12
      (fun h => Finset.disjoint_left.mp hdisj_SA_A0 hu1 h) (fun h => Finset.disjoint_left.mp hdisj_SA_B0' hu1 h)
      (fun h => Finset.disjoint_left.mp hdisj_SA_A0 hu2 h) (fun h => Finset.disjoint_left.mp hdisj_SA_B0' hu2 h)
      (hSA_A0 u1 hu1 a1 ha1).symm h1 h2.symm (hSA_A0 u2 hu2 a2 ha2)
  -- (3) `E_{C1}(A0, SB)` has no 2-matching!
  have hno_m2_SB : ∀ a1 ∈ A0, ∀ a2 ∈ A0, ∀ v1 ∈ SB, ∀ v2 ∈ SB,
      a1 ≠ a2 → v1 ≠ v2 → C1.Adj a1 v1 → C1.Adj a2 v2 → False := by
    intro a1 ha1 a2 ha2 v1 hv1 v2 hv2 ha12 hv12 h1 h2
    obtain ⟨b1, hb1, b2, hb2, hb12⟩ := exists_two_mem (by omega : 2 ≤ B0'.card)
    obtain ⟨b3, hb3⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb12.symm, hb2⟩), Finset.card_erase_of_mem hb1]; omega :
      0 < ((B0'.erase b1).erase b2).card)
    exact hno_C1_11 a1 ha1 a2 ha2 ha12 b1 hb1 b2 hb2 b3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3))
      hb12 (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb3)).1.symm (Finset.mem_erase.mp hb3).1.symm
      v1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv1).1).1 v2 (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv2).1).1 hv12
      (fun h => Finset.disjoint_left.mp hdisj_SB_A0 hv1 h) (fun h => Finset.disjoint_left.mp hdisj_SB_B0' hv1 h)
      (fun h => Finset.disjoint_left.mp hdisj_SB_A0 hv2 h) (fun h => Finset.disjoint_left.mp hdisj_SB_B0' hv2 h)
      h1 (hSB_B0' v1 hv1 b1 hb1) (hSB_B0' v2 hv2 b2 hb2).symm h2.symm
  -- Delete at most ONE vertex `c1` so that `(SA.erase c1) × (B0'.erase c1)` AND `(A0.erase c1) × (SB.erase c1)` are `100%` `C2`!
  obtain ⟨a_wit, _⟩ := Finset.card_pos.mp (by omega : 0 < A0.card)
  have : Nonempty (Fin N) := ⟨a_wit⟩
  have hex_c1 : ∃ c1 : Fin N,
      (∀ u ∈ SA.erase c1, ∀ b ∈ B0'.erase c1, C2.Adj u b) ∧
      (∀ a ∈ A0.erase c1, ∀ v ∈ SB.erase c1, C2.Adj a v) := by
    by_cases hSA_ex : ∃ u ∈ SA, ∃ b ∈ B0', C1.Adj u b
    · have hSB_no : ∀ a ∈ A0, ∀ v ∈ SB, ¬ C1.Adj a v := fun a ha v hv h => hnot_both ⟨hSA_ex, a, ha, v, hv, h⟩
      obtain ⟨c1, hc1, _⟩ := star_center_of_no_matching' hdisj_SA_B0' hno_m2_SA
      refine ⟨c1, fun u hu b hb => ?_, fun a ha v hv => ?_⟩
      · have hu' := Finset.mem_of_mem_erase hu; have hb' := Finset.mem_of_mem_erase hb
        exact (hS_cov u (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu').1).1 b (hB0'_S hb')
          (fun h => Finset.disjoint_left.mp hdisj_SA_B0' hu' (h ▸ hb'))).resolve_left (hc1 u hu b hb)
      · have ha' := Finset.mem_of_mem_erase ha; have hv' := Finset.mem_of_mem_erase hv
        exact (hS_cov a (hA0_S ha') v (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv').1).1
          (fun h => Finset.disjoint_left.mp hdisj_SB_A0 hv' (h ▸ ha'))).resolve_left (hSB_no a ha' v hv')
    · push Not at hSA_ex
      obtain ⟨c1, hc1, _⟩ := star_center_of_no_matching' hdisj_SB_A0.symm hno_m2_SB
      refine ⟨c1, fun u hu b hb => ?_, fun a ha v hv => ?_⟩
      · have hu' := Finset.mem_of_mem_erase hu; have hb' := Finset.mem_of_mem_erase hb
        exact (hS_cov u (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu').1).1 b (hB0'_S hb')
          (fun h => Finset.disjoint_left.mp hdisj_SA_B0' hu' (h ▸ hb'))).resolve_left (hSA_ex u hu' b hb')
      · have ha' := Finset.mem_of_mem_erase ha; have hv' := Finset.mem_of_mem_erase hv
        exact (hS_cov a (hA0_S ha') v (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv').1).1
          (fun h => Finset.disjoint_left.mp hdisj_SB_A0 hv' (h ▸ ha'))).resolve_left (hc1 a ha v hv)
  obtain ⟨c1, hSA_C2, hSB_C2⟩ := hex_c1
  let VA1 := (A0 ∪ SA).erase c1
  let VB1 := (B0' ∪ SB).erase c1
  have hVA1_S : VA1 ⊆ S := (Finset.erase_subset _ _).trans (Finset.union_subset hA0_S
    (fun w hw => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1))
  have hVB1_S : VB1 ⊆ S := (Finset.erase_subset _ _).trans (Finset.union_subset hB0'_S
    (fun w hw => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1))
  have hdisj_AB : Disjoint (A0 ∪ SA) (B0' ∪ SB) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj0, hdisj_SB_A0.symm⟩,
      Finset.disjoint_union_right.mpr ⟨hdisj_SA_B0', hdisj_SA_SB⟩⟩
  have hdisj_1 : Disjoint VA1 VB1 := hdisj_AB.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hun_S : (A0 ∪ SA) ∪ (B0' ∪ SB) = S := by
    ext w; simp only [Finset.mem_union]
    constructor
    · intro hw
      rcases hw with (h | h) | (h | h)
      · exact hA0_S h
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
      · exact hB0'_S h
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
    · intro hwS
      by_cases hA : w ∈ A0; · exact Or.inl (Or.inl hA)
      · by_cases hB : w ∈ B0'; · exact Or.inr (Or.inl hB)
        · have hsd : w ∈ S \ (A0 ∪ B0') := Finset.mem_sdiff.mpr ⟨hwS, fun h => by
            rcases Finset.mem_union.mp h with h1 | h2; exact hA h1; exact hB h2⟩
          by_cases hp : ∀ a ∈ A0, C1.Adj w a
          · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hsd, hp⟩))
          · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hsd, hp⟩))
  have hsum_1 : 37 ≤ VA1.card + VB1.card := by
    have hun_er : VA1 ∪ VB1 = S.erase c1 := by
      dsimp only [VA1, VB1]; rw [← Finset.erase_union_distrib, hun_S]
    have h1 := Finset.card_union_of_disjoint hdisj_1
    rw [hun_er] at h1
    have h2 := Finset.pred_card_le_card_erase (a := c1) (s := S); omega
  -- `VA1` is a `C1`-clique!
  have hVA1_cl : ∀ u ∈ VA1, ∀ v ∈ VA1, u ≠ v → C1.Adj u v := by
    intro u hu v hv huv
    have hu' := Finset.mem_of_mem_erase hu; have hv' := Finset.mem_of_mem_erase hv
    rcases Finset.mem_union.mp hu' with huA | huS
    · rcases Finset.mem_union.mp hv' with hvA | hvS
      · exact hA0_cl u huA v hvA huv
      · exact (hSA_A0 v hvS u huA).symm
    · rcases Finset.mem_union.mp hv' with hvA | hvS
      · exact hSA_A0 u huS v hvA
      · refine (hS_cov u (hVA1_S hu) v (hVA1_S hv) huv).resolve_right (fun hC2 => ?_)
        obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_two_mem (by omega : 2 ≤ A0.card)
        have hB0''_ge2 : 2 ≤ (B0'.erase c1).card := by
          have := Finset.pred_card_le_card_erase (a := c1) (s := B0'); omega
        obtain ⟨b1, hb1, b2, hb2, hb12⟩ := exists_two_mem hB0''_ge2
        obtain ⟨b3, hb3⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb12.symm, Finset.mem_of_mem_erase hb2⟩),
              Finset.card_erase_of_mem (Finset.mem_of_mem_erase hb1)]; omega :
          0 < ((B0'.erase b1).erase b2).card)
        exact hno_C2_VA a1 ha1 a2 ha2 ha12 b1 (Finset.mem_of_mem_erase hb1) b2 (Finset.mem_of_mem_erase hb2)
          b3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3))
          hb12 (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb3)).1.symm (Finset.mem_erase.mp hb3).1.symm
          u (hVA1_S hu) v (hVA1_S hv) huv
          (fun h => Finset.disjoint_left.mp hdisj_SA_A0 huS h) (fun h => Finset.disjoint_left.mp hdisj_SA_B0' huS h)
          (fun h => Finset.disjoint_left.mp hdisj_SA_A0 hvS h) (fun h => Finset.disjoint_left.mp hdisj_SA_B0' hvS h)
          (hSA_C2 u (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, huS⟩) b1 hb1).symm hC2
          (hSA_C2 v (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, hvS⟩) b2 hb2)
  -- `VB1` is a `C1`-clique!
  have hVB1_cl : ∀ u ∈ VB1, ∀ v ∈ VB1, u ≠ v → C1.Adj u v := by
    intro u hu v hv huv
    have hu' := Finset.mem_of_mem_erase hu; have hv' := Finset.mem_of_mem_erase hv
    rcases Finset.mem_union.mp hu' with huB | huS
    · rcases Finset.mem_union.mp hv' with hvB | hvS
      · exact hB0'_cl u huB v hvB huv
      · exact (hSB_B0' v hvS u huB).symm
    · rcases Finset.mem_union.mp hv' with hvB | hvS
      · exact hSB_B0' u huS v hvB
      · refine (hS_cov u (hVB1_S hu) v (hVB1_S hv) huv).resolve_right (fun hC2 => ?_)
        have hA0'_ge3 : 3 ≤ (A0.erase c1).card := by
          have := Finset.pred_card_le_card_erase (a := c1) (s := A0); omega
        obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_two_mem (by omega : 2 ≤ (A0.erase c1).card)
        obtain ⟨a3, ha3⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha12.symm, ha2⟩), Finset.card_erase_of_mem ha1]; omega :
          0 < (((A0.erase c1).erase a1).erase a2).card)
        obtain ⟨b1, hb1, b2, hb2, hb12⟩ := exists_two_mem (by omega : 2 ≤ B0'.card)
        exact hno_C2_VB a1 (Finset.mem_of_mem_erase ha1) a2 (Finset.mem_of_mem_erase ha2)
          a3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha3)))
          ha12 (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha3)).1.symm (Finset.mem_erase.mp ha3).1.symm
          b1 hb1 b2 hb2 hb12 u (hVB1_S hu) v (hVB1_S hv) huv
          (fun h => Finset.disjoint_left.mp hdisj_SB_A0 huS h) (fun h => Finset.disjoint_left.mp hdisj_SB_B0' huS h)
          (fun h => Finset.disjoint_left.mp hdisj_SB_A0 hvS h) (fun h => Finset.disjoint_left.mp hdisj_SB_B0' hvS h)
          (hSB_C2 a1 ha1 u (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, huS⟩)) hC2
          (hSB_C2 a2 ha2 v (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, hvS⟩)).symm
  -- No 2 vertex-disjoint `C1`-edges between `VA1` and `VB1` (via `two_clique_join_edges`)!
  have hno_m2_1 : ∀ u1 ∈ VA1, ∀ u2 ∈ VA1, ∀ v1 ∈ VB1, ∀ v2 ∈ VB1,
      u1 ≠ u2 → v1 ≠ v2 → C1.Adj u1 v1 → C1.Adj u2 v2 → False := fun u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu12 hv12 h1 h2 =>
    hnoC1 (two_clique_join_edges (by omega : 5 ≤ 27) hdisj_1 hVA1_cl hVB1_cl hu1 hu2 hu12 hv1 hv2 hv12 h1 h2 (by omega))
  obtain ⟨vstar, hv_noC1, _⟩ := star_center_of_no_matching' hdisj_1 hno_m2_1
  let V1 := VA1.erase vstar
  let V2 := VB1.erase vstar
  have hV1_S : V1 ⊆ S := (Finset.erase_subset _ _).trans hVA1_S
  have hV2_S : V2 ⊆ S := (Finset.erase_subset _ _).trans hVB1_S
  have hdisj_V : Disjoint V1 V2 := hdisj_1.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hsum_V : S.card ≤ V1.card + V2.card + 2 := by
    have hun_v : V1 ∪ V2 = (VA1 ∪ VB1).erase vstar := by
      dsimp only [V1, V2]; rw [Finset.erase_union_distrib]
    have h1 := Finset.card_union_of_disjoint hdisj_V
    rw [hun_v] at h1
    have h2 := Finset.pred_card_le_card_erase (a := vstar) (s := VA1 ∪ VB1)
    rw [Finset.card_union_of_disjoint hdisj_1] at h2; omega
  have hV1_le26 : V1.card ≤ 26 := by
    by_contra hgt; push Not at hgt
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ := exists_two_mem (by omega : 2 ≤ V1.card)
    obtain ⟨l, hl1, hl2, hl3, hl4, hl5, hl6, hl7⟩ :=
      clique_path_list (fun u hu v hv huv => hVA1_cl u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) huv)
        hu1 hu2 hu12 (by omega : 2 ≤ 27) (by dsimp only [V1] at hgt; omega)
    exact hnoC1 (cycle_of_list (by omega) l hl1 hl2 hl4
      (by rw [hl6, hl7]; exact hVA1_cl u2 (Finset.mem_of_mem_erase hu2) u1 (Finset.mem_of_mem_erase hu1) hu12.symm))
  have hV2_le26 : V2.card ≤ 26 := by
    by_contra hgt; push Not at hgt
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ := exists_two_mem (by omega : 2 ≤ V2.card)
    obtain ⟨l, hl1, hl2, hl3, hl4, hl5, hl6, hl7⟩ :=
      clique_path_list (fun u hu v hv huv => hVB1_cl u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) huv)
        hu1 hu2 hu12 (by omega : 2 ≤ 27) (by dsimp only [V2] at hgt; omega)
    exact hnoC1 (cycle_of_list (by omega) l hl1 hl2 hl4
      (by rw [hl6, hl7]; exact hVB1_cl u2 (Finset.mem_of_mem_erase hu2) u1 (Finset.mem_of_mem_erase hu1) hu12.symm))
  exact ⟨V1, V2, hV1_S, hV2_S, hdisj_V, hsum_V, hV1_le26, hV2_le26,
    Or.inr ⟨fun u hu v hv huv => hVA1_cl u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) huv,
            fun u hu v hv huv => hVB1_cl u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) huv,
            fun u hu v hv => (hS_cov u (hV1_S hu) v (hV2_S hv)
              (fun h => Finset.disjoint_left.mp hdisj_V hu (h ▸ hv))).resolve_left (hv_noC1 u hu v hv)⟩⟩

/- ### 4. Main Theorem for `H3.R1.H2.R1.H2.R1.H2` (Branch 4 Split-`M1`/`M2`) -/

private lemma list_inter_card_le {N : ℕ} (W : Finset (Fin N)) (l : List (Fin N))
    (n_not : ℕ) (h : n_not ≤ (l.filter (fun w => w ∉ W)).length) (hnd : l.Nodup) :
    (W ∩ l.toFinset).card ≤ l.length - n_not := by
  have h1 : (W ∩ l.toFinset).card + (l.toFinset \ W).card = l.toFinset.card := by
    rw [Finset.inter_comm]; exact Finset.card_inter_add_card_sdiff l.toFinset W
  have h2 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
  have h3 : (l.filter (fun w => w ∉ W)).Nodup := hnd.filter _
  have h4 : (l.filter (fun w => w ∉ W)).toFinset ⊆ l.toFinset \ W := fun w hw => by
    have hwf := List.mem_filter.mp (List.mem_toFinset.mp hw)
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hwf.1, of_decide_eq_true hwf.2⟩
  have h5 := Finset.card_le_card h4
  rw [List.toFinset_card_of_nodup h3] at h5; omega

set_option maxHeartbeats 1600000 in
lemma subcase_2a_h2_main :
    ∀ (N h eA : ℕ), h ≤ 1 →
    ∀ (R B G : SimpleGraph (Fin N)) (S M M0 W A B0 M1 M2 : Finset (Fin N)) (z0 y0 : Fin N),
    (∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) →
    (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v) ∧ ¬ (R.Adj u v ∧ G.Adj u v) ∧ ¬ (B.Adj u v ∧ G.Adj u v)) →
    Disjoint S M → (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → (∀ x ∈ M, (S.filter (G.Adj x)).card ≤ h) →
    S.card = 38 → M.card = 29 → M0 ⊆ M → 15 ≤ M0.card → (∀ x ∈ M0, ∀ v ∈ S, ¬ G.Adj x v) →
    W ⊆ S → W.card = 36 → A = W.filter (R.Adj z0) → B0 = W \ A →
    A.card = 17 + eA → eA ≤ 4 → z0 ∈ M1 → y0 ∈ M2 →
    (A.filter (R.Adj y0)).card ≤ 2 → 17 ≤ (W.filter (R.Adj y0)).card →
    M1 = M.filter (fun x => (B0.filter (R.Adj x)).card ≤ 6 - eA ∧ A.card - 6 ≤ (A.filter (R.Adj x)).card) →
    M2 = M.filter (fun y => (A.filter (R.Adj y)).card ≤ min 6 (max 3 (2 + h + eA)) ∧
      (B0.filter (B.Adj y)).card ≤ if eA = 4 ∧ h = 1 then 2 else 5 - eA) →
    M ⊆ M1 ∪ M2 → (M1 ∩ M0).card ≤ 12 → (M2 ∩ M0).card ≤ 12 →
    ¬ (cycleGraph 27 ⊑ R) → ¬ (cycleGraph 27 ⊑ B) →
    CleanBip2 13 R B S := by
  intro N h eA hh1 R B G S M M0 W A B0 M1 M2 z0 y0 hcov hdisj hSM hSind hGh
    hS38 _hM29 hM0M hM0card hM0G hWS hW36 hAeq hB0eq hAcard heA hz0 _hy0 _hyA _hyW
    hM1eq hM2eq hMsub hm1u hm2u hnoR hnoB
  have hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v := fun u hu v hv huv =>
    (hcov u v huv).imp_right (fun h' => h'.resolve_right (hSind u hu v hv))
  have hAS : A ⊆ S := (hAeq ▸ Finset.filter_subset _ W).trans hWS
  have hB0S : B0 ⊆ S := (hB0eq ▸ Finset.sdiff_subset).trans hWS
  have hdisjAB0 : Disjoint A B0 := by rw [hB0eq]; exact Finset.disjoint_sdiff
  have hB0card : B0.card = 19 - eA := by
    rw [hB0eq, Finset.card_sdiff_of_subset (hAeq ▸ Finset.filter_subset _ W), hW36, hAcard]; omega
  have hM1M : M1 ⊆ M := hM1eq ▸ Finset.filter_subset _ M
  have hM2M : M2 ⊆ M := hM2eq ▸ Finset.filter_subset _ M
  have hdisj_M1M2 : Disjoint M1 M2 := Finset.disjoint_left.mpr (fun x h1 h2 => by
    have ha1 := (Finset.mem_filter.mp (hM1eq ▸ h1)).2.2
    have ha2 := (Finset.mem_filter.mp (hM2eq ▸ h2)).2.1
    omega)
  have hm_sum : 15 ≤ (M1 ∩ M0).card + (M2 ∩ M0).card := by
    have hsub : M0 ⊆ (M1 ∩ M0) ∪ (M2 ∩ M0) := fun x hx => by
      rcases Finset.mem_union.mp (hMsub (hM0M hx)) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h2, hx⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
  -- Extract exact `(r1, r2, r1p, r2p)` via `split_arith_all`!
  obtain ⟨r1, r2, r1p, r2p, hr12, hr12p, hr1_3, hr1_m1, hr2_3, hr2_m2, hr1p_2, hr1p_le, hr2p_2, hr2p_le,
    hA2_ar, hB2_ar, ⟨hu1a, hu1b⟩, h12_b2, h12_b1, h12_a2, ⟨hu2a, hu2b⟩, ⟨hu3a, hu3b⟩,
    h11_b2, h11_b1, h11_a2⟩ := split_arith_all hh1 heA (by omega) hm1u (by omega) hm2u hm_sum
  -- Build `X1' ⊆ X1` (`z0 ∈ X1'`, `X1.erase z0 ⊆ M1 ∩ M0`) and `X2' ⊆ X2 ⊆ M2 ∩ M0`!
  have hM1er : r1 - 1 ≤ ((M1 ∩ M0).erase z0).card := by
    have := Finset.pred_card_le_card_erase (a := z0) (s := M1 ∩ M0); omega
  obtain ⟨X1_0, hX1_0_sub, hX1_0_card⟩ := Finset.exists_subset_card_eq hM1er
  obtain ⟨X1p_0, hX1p_0_sub, hX1p_0_card⟩ := Finset.exists_subset_card_eq (by omega : r1p - 1 ≤ X1_0.card)
  let X1 := insert z0 X1_0
  let X1' := insert z0 X1p_0
  have hz0_nX1_0 : z0 ∉ X1_0 := fun h => (Finset.mem_erase.mp (hX1_0_sub h)).1 rfl
  have hz0_nX1p_0 : z0 ∉ X1p_0 := fun h => hz0_nX1_0 (hX1p_0_sub h)
  have hX1_card : X1.card = r1 := by rw [Finset.card_insert_of_notMem hz0_nX1_0, hX1_0_card]; omega
  have hX1'_card : X1'.card = r1p := by rw [Finset.card_insert_of_notMem hz0_nX1p_0, hX1p_0_card]; omega
  have hX1'_sub : X1' ⊆ X1 := Finset.insert_subset_insert z0 hX1p_0_sub
  have hX1_M1 : X1 ⊆ M1 := Finset.insert_subset_iff.mpr ⟨hz0, hX1_0_sub.trans ((Finset.erase_subset _ _).trans Finset.inter_subset_left)⟩
  obtain ⟨X2, hX2_sub0, hX2_card⟩ := Finset.exists_subset_card_eq hr2_m2
  obtain ⟨X2', hX2'_sub, hX2'_card⟩ := Finset.exists_subset_card_eq (by omega : r2p ≤ X2.card)
  have hX2_M2 : X2 ⊆ M2 := hX2_sub0.trans Finset.inter_subset_left
  have hX2_M0 : X2 ⊆ M0 := hX2_sub0.trans Finset.inter_subset_right
  have hdisj_X12 : Disjoint X1 X2 := hdisj_M1M2.mono hX1_M1 hX2_M2
  have hdisj_SX1 : Disjoint S X1 := hSM.mono_right (hX1_M1.trans hM1M)
  have hdisj_SX2 : Disjoint S X2 := hSM.mono_right (hX2_M2.trans hM2M)
  -- Universal `z0` in `A`, and degrees of `X1, X2` into `A, B0`!
  have hz0_A : ∀ a ∈ A, R.Adj z0 a := fun a ha => (Finset.mem_filter.mp (hAeq ▸ ha)).2
  let lA1 := 6
  let lB1 := 6 - eA
  let lA2 := min 6 (max 3 (2 + h + eA))
  let lB2 := if eA = 4 ∧ h = 1 then 2 else 5 - eA
  have hX1_A_R : ∀ x ∈ X1, A.card - lA1 ≤ (A.filter (R.Adj x)).card := fun x hx =>
    (Finset.mem_filter.mp (hM1eq ▸ hX1_M1 hx)).2.2
  have hX1_B_B : ∀ x ∈ X1, B0.card - lB1 ≤ (B0.filter (B.Adj x)).card := fun x hx => by
    rcases Finset.mem_insert.mp hx with hxz | hx0
    · rw [hxz]
      have hsub : B0 ⊆ B0.filter (B.Adj z0) ∪ S.filter (G.Adj z0) := fun b hb => by
        have hbW : b ∈ W := (Finset.mem_sdiff.mp (hB0eq ▸ hb)).1
        have hnbA : b ∉ A := (Finset.mem_sdiff.mp (hB0eq ▸ hb)).2
        have hnR : ¬ R.Adj z0 b := fun hR => hnbA (hAeq ▸ Finset.mem_filter.mpr ⟨hbW, hR⟩)
        have hne : z0 ≠ b := fun h' => Finset.disjoint_left.mp hSM (hB0S hb) (h' ▸ hM1M hz0)
        rcases (hcov z0 b hne).resolve_left hnR with hB | hG
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hB⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB0S hb, hG⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := hGh z0 (hM1M hz0); dsimp only [lB1]; omega
    · have hxM0 : x ∈ M0 := (Finset.mem_inter.mp (Finset.mem_of_mem_erase (hX1_0_sub hx0))).2
      have hsub : B0 ⊆ B0.filter (B.Adj x) ∪ B0.filter (R.Adj x) := fun b hb => by
        have hne : x ≠ b := fun h' => Finset.disjoint_left.mp hSM (hB0S hb) (h' ▸ hM1M (hX1_M1 hx))
        rcases (hcov x b hne).imp_right (fun h' => h'.resolve_right (hM0G x hxM0 b (hB0S hb))) with hR | hB
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hR⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hB⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := (Finset.mem_filter.mp (hM1eq ▸ hX1_M1 hx)).2.1; dsimp only [lB1]; omega
  have hX2_A_B : ∀ y ∈ X2, A.card - lA2 ≤ (A.filter (B.Adj y)).card := fun y hy => by
    have hsub : A ⊆ A.filter (B.Adj y) ∪ A.filter (R.Adj y) := fun a ha => by
      have hne : y ≠ a := fun h' => Finset.disjoint_left.mp hSM (hAS ha) (h' ▸ hM2M (hX2_M2 hy))
      rcases (hcov y a hne).imp_right (fun h' => h'.resolve_right (hM0G y (hX2_M0 hy) a (hAS ha))) with hR | hB
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hR⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hB⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := (Finset.mem_filter.mp (hM2eq ▸ hX2_M2 hy)).2.1; dsimp only [lA2]; omega
  have hX2_B_R : ∀ y ∈ X2, B0.card - lB2 ≤ (B0.filter (R.Adj y)).card := fun y hy => by
    have hsub : B0 ⊆ B0.filter (R.Adj y) ∪ B0.filter (B.Adj y) := fun b hb => by
      have hne : y ≠ b := fun h' => Finset.disjoint_left.mp hSM (hB0S hb) (h' ▸ hM2M (hX2_M2 hy))
      rcases (hcov y b hne).imp_right (fun h' => h'.resolve_right (hM0G y (hX2_M0 hy) b (hB0S hb))) with hR | hB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hR⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hB⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := (Finset.mem_filter.mp (hM2eq ▸ hX2_M2 hy)).2.2; dsimp only [lB2]; omega
  -- Twin-anchor sets `A2 ⊆ A` (`|A2| >= 5`) and `B2 ⊆ B0` (`|B2| >= 4`) defined on `(X1', X2')`!
  let A2 := A.filter (fun a => 2 ≤ (X1'.filter (R.Adj a)).card ∧ 2 ≤ (X2'.filter (B.Adj a)).card)
  let B2 := B0.filter (fun b => 2 ≤ (X1'.filter (B.Adj b)).card ∧ 2 ≤ (X2'.filter (R.Adj b)).card)
  have hA2_sub : A2 ⊆ A := Finset.filter_subset _ _
  have hB2_sub : B2 ⊆ B0 := Finset.filter_subset _ _
  have hA2_card : 5 ≤ A2.card := by
    let A1s := A.filter (fun a => 2 ≤ (X1'.filter (R.Adj a)).card)
    let A2s := A.filter (fun a => 2 ≤ (X2'.filter (B.Adj a)).card)
    have hA1s_out : A.card - A1s.card ≤ lA1 := by
      have hz0_A' : A.card - 0 ≤ (A.filter (R.Adj z0)).card := by
        rw [Finset.filter_true_of_mem hz0_A]; omega
      have h1 : (X1'.card - 1) * (A.card - A1s.card) ≤ (X1'.card - 1) * lA1 + 0 :=
        (double_count_star (Finset.mem_insert_self z0 X1p_0) (by omega : 2 ≤ X1'.card) hz0_A'
          (fun x hx => hX1_A_R x (hX1'_sub hx))).1
      rw [hX1'_card, add_zero] at h1
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have hA2s_out : A.card - A2s.card ≤ (r2p * lA2) / (r2p - 1) := by
      obtain ⟨y_w, hy_w⟩ := Finset.card_pos.mp (by omega : 0 < X2'.card)
      have h1 : (X2'.card - 1) * (A.card - A2s.card) ≤ (X2'.card - 1) * lA2 + lA2 :=
        (double_count_star hy_w (by omega : 2 ≤ X2'.card) (hX2_A_B y_w (hX2'_sub hy_w))
          (fun y hy => hX2_A_B y (hX2'_sub hy))).1
      rw [hX2'_card] at h1
      have hmul : (r2p - 1) * lA2 + lA2 = r2p * lA2 := by
        calc (r2p - 1) * lA2 + lA2 = (r2p - 1) * lA2 + 1 * lA2 := by rw [one_mul]
          _ = (r2p - 1 + 1) * lA2 := (add_mul _ _ _).symm
          _ = r2p * lA2 := by rw [Nat.sub_add_cancel (by omega)]
      refine (Nat.le_div_iff_mul_le (by omega : 0 < r2p - 1)).mpr ?_
      rw [mul_comm]; omega
    have hsub : A ⊆ A2 ∪ (A \ A1s) ∪ (A \ A2s) := fun a ha => by
      by_cases h1 : a ∈ A1s
      · by_cases h2 : a ∈ A2s
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨ha, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, h1⟩))
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hs1 : (A \ A1s).card = A.card - A1s.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hs2 : (A \ A2s).card = A.card - A2s.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    rw [hs1, hs2] at h1
    dsimp only [lA1, lA2] at hA1s_out hA2s_out; omega
  have hB2_card : 4 ≤ B2.card := by
    let B1s := B0.filter (fun b => 2 ≤ (X1'.filter (B.Adj b)).card)
    let B2s := B0.filter (fun b => 2 ≤ (X2'.filter (R.Adj b)).card)
    have hB1s_out : B0.card - B1s.card ≤ (r1p * lB1) / (r1p - 1) := by
      have h1 : (X1'.card - 1) * (B0.card - B1s.card) ≤ (X1'.card - 1) * lB1 + lB1 :=
        (double_count_star (Finset.mem_insert_self z0 X1p_0) (by omega : 2 ≤ X1'.card)
          (hX1_B_B z0 (Finset.mem_insert_self _ _)) (fun x hx => hX1_B_B x (hX1'_sub hx))).1
      rw [hX1'_card] at h1
      have hmul : (r1p - 1) * lB1 + lB1 = r1p * lB1 := by
        calc (r1p - 1) * lB1 + lB1 = (r1p - 1) * lB1 + 1 * lB1 := by rw [one_mul]
          _ = (r1p - 1 + 1) * lB1 := (add_mul _ _ _).symm
          _ = r1p * lB1 := by rw [Nat.sub_add_cancel (by omega)]
      refine (Nat.le_div_iff_mul_le (by omega : 0 < r1p - 1)).mpr ?_
      rw [mul_comm]; omega
    have hB2s_out : B0.card - B2s.card ≤ (r2p * lB2) / (r2p - 1) := by
      obtain ⟨y_w, hy_w⟩ := Finset.card_pos.mp (by omega : 0 < X2'.card)
      have h1 : (X2'.card - 1) * (B0.card - B2s.card) ≤ (X2'.card - 1) * lB2 + lB2 :=
        (double_count_star hy_w (by omega : 2 ≤ X2'.card) (hX2_B_R y_w (hX2'_sub hy_w))
          (fun y hy => hX2_B_R y (hX2'_sub hy))).1
      rw [hX2'_card] at h1
      have hmul : (r2p - 1) * lB2 + lB2 = r2p * lB2 := by
        calc (r2p - 1) * lB2 + lB2 = (r2p - 1) * lB2 + 1 * lB2 := by rw [one_mul]
          _ = (r2p - 1 + 1) * lB2 := (add_mul _ _ _).symm
          _ = r2p * lB2 := by rw [Nat.sub_add_cancel (by omega)]
      refine (Nat.le_div_iff_mul_le (by omega : 0 < r2p - 1)).mpr ?_
      rw [mul_comm]; omega
    have hsub : B0 ⊆ B2 ∪ (B0 \ B1s) ∪ (B0 \ B2s) := fun b hb => by
      by_cases h1 : b ∈ B1s
      · by_cases h2 : b ∈ B2s
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hb, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb, h1⟩))
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hs1 : (B0 \ B1s).card = B0.card - B1s.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hs2 : (B0 \ B2s).card = B0.card - B2s.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    rw [hs1, hs2] at h1
    dsimp only [lB1, lB2] at hB1s_out hB2s_out; omega
  -- Helper degree lift from `X1', X2'` to `X1, X2`:
  have hA2_R1 : ∀ a ∈ A2, 2 ≤ (X1.filter (R.Adj a)).card := fun a ha =>
    (Finset.mem_filter.mp ha).2.1.trans (Finset.card_le_card (Finset.filter_subset_filter _ hX1'_sub))
  have hA2_B2 : ∀ a ∈ A2, 2 ≤ (X2.filter (B.Adj a)).card := fun a ha =>
    (Finset.mem_filter.mp ha).2.2.trans (Finset.card_le_card (Finset.filter_subset_filter _ hX2'_sub))
  have hB2_B1 : ∀ b ∈ B2, 2 ≤ (X1.filter (B.Adj b)).card := fun b hb =>
    (Finset.mem_filter.mp hb).2.1.trans (Finset.card_le_card (Finset.filter_subset_filter _ hX1'_sub))
  have hB2_R2 : ∀ b ∈ B2, 2 ≤ (X2.filter (R.Adj b)).card := fun b hb =>
    (Finset.mem_filter.mp hb).2.2.trans (Finset.card_le_card (Finset.filter_subset_filter _ hX2'_sub))
  -- Reusable 12-hop (`L = 5`) killers for `R` and `B`!
  have hkill_R12 : ∀ a1 ∈ A2, ∀ a2 ∈ A2, a1 ≠ a2 → ∀ b1 ∈ B2, ∀ b2 ∈ B2, b1 ≠ b2 →
      ∀ w ∈ S, w ≠ a1 → w ≠ a2 → w ≠ b1 → w ≠ b2 → R.Adj a1 w → R.Adj w b1 → R.Adj b2 a2 → False := by
    intro a1 ha1 a2 ha2 ha12 b1 hb1 b2 hb2 hb12 w hwS hwa1 hwa2 hwb1 hwb2 h1 h2 h3
    let p1 := [a1, w, b1]; let p2 := [b2, a2]
    have hp1_nd : p1.Nodup := by
      simp only [p1, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hwa1.symm, fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha1) (h ▸ hB2_sub hb1)⟩, hwb1⟩
    have hp2_nd : p2.Nodup := List.nodup_cons.mpr
      ⟨fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha2) ((List.mem_singleton.mp h) ▸ hB2_sub hb2), List.nodup_singleton _⟩
    have hp_disj : ∀ z ∈ p1, z ∉ p2 := fun z hz1 hz2 => by
      simp only [p1, p2, List.mem_cons, List.mem_nil_iff, or_false] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h' | h'
      · exact Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha1) (h' ▸ hB2_sub hb2)
      · exact ha12 h'
      · exact hwb2 h'
      · exact hwa2 h'
      · exact hb12 h'
      · exact Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha2) (h' ▸ hB2_sub hb1)
    have hp12_nd : (p1 ++ p2).Nodup := List.nodup_append.mpr ⟨hp1_nd, hp2_nd, fun u hu v hv heq => hp_disj u hu (heq ▸ hv)⟩
    have hA_inter : (A ∩ (p1 ++ p2).toFinset).card ≤ 3 := by
      have hsub : A ∩ (p1 ++ p2).toFinset ⊆ {a1, w, a2} := fun z hz => by
        have hzA := (Finset.mem_inter.mp hz).1
        have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
        simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
        rcases hzp with rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact absurd (hB2_sub hb1) (Finset.disjoint_left.mp hdisjAB0 hzA)
        · exact absurd (hB2_sub hb2) (Finset.disjoint_left.mp hdisjAB0 hzA)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _))
    have hB_inter : (B0 ∩ (p1 ++ p2).toFinset).card ≤ 3 := by
      have hsub : B0 ∩ (p1 ++ p2).toFinset ⊆ {w, b1, b2} := fun z hz => by
        have hzB := (Finset.mem_inter.mp hz).1
        have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
        simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
        rcases hzp with rfl | rfl | rfl | rfl | rfl
        · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha1))
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha2))
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _))
    exact glue_two_hops hnoR (by omega) (by omega) hdisj_X12 hdisjAB0
      (hdisj_SX1.mono_left hAS).symm (hdisj_SX1.mono_left hB0S).symm
      (hdisj_SX2.mono_left hAS).symm (hdisj_SX2.mono_left hB0S).symm
      hp1_nd hp2_nd hp_disj
      (List.IsChain.cons_cons h1 (List.IsChain.cons_cons h2 (List.IsChain.singleton b1)))
      (List.IsChain.cons_cons h3 (List.IsChain.singleton a2))
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (fun z hz => by
        have hzS : z ∈ S := by
          simp only [p1, List.mem_cons, List.mem_nil_iff, or_false] at hz
          rcases hz with rfl | rfl | rfl; exact hAS (hA2_sub ha1); exact hwS; exact hB0S (hB2_sub hb1)
        exact ⟨Finset.disjoint_left.mp hdisj_SX1 hzS, Finset.disjoint_left.mp hdisj_SX2 hzS⟩)
      (fun z hz => by
        have hzS : z ∈ S := by
          simp only [p2, List.mem_cons, List.mem_nil_iff, or_false] at hz
          rcases hz with rfl | rfl; exact hB0S (hB2_sub hb2); exact hAS (hA2_sub ha2)
        exact ⟨Finset.disjoint_left.mp hdisj_SX1 hzS, Finset.disjoint_left.mp hdisj_SX2 hzS⟩)
      (by dsimp only [p1, p2]; simp only [List.length_cons, List.length_nil]; rw [hX1_card, hX2_card]; omega)
      (hA2_R1 a1 ha1) (hA2_R1 a2 ha2) (hB2_R2 b1 hb1) (hB2_R2 b2 hb2)
      (hop_oracle_univ (hdisj_SX1.mono_left hAS).symm (Finset.mem_insert_self _ _) hz0_A (by omega) (by omega) hA_inter
        hX1_A_R (by rw [hX1_card, hAcard]; exact hu1a) (by rw [hAcard]; exact hu1b))
      (hop_oracle_std (hdisj_SX2.mono_left hB0S).symm (by omega) (by omega) hB_inter
        hX2_B_R (by rw [hX2_card, hB0card]; exact h12_b2))
  have hkill_B12 : ∀ a1 ∈ A2, ∀ a2 ∈ A2, a1 ≠ a2 → ∀ b1 ∈ B2, ∀ b2 ∈ B2, b1 ≠ b2 →
      ∀ w ∈ S, w ≠ a1 → w ≠ a2 → w ≠ b1 → w ≠ b2 → B.Adj a1 w → B.Adj w b1 → B.Adj b2 a2 → False := by
    intro a1 ha1 a2 ha2 ha12 b1 hb1 b2 hb2 hb12 w hwS hwa1 hwa2 hwb1 hwb2 h1 h2 h3
    let p1 := [a1, w, b1]; let p2 := [b2, a2]
    have hp1_nd : p1.Nodup := by
      simp only [p1, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hwa1.symm, fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha1) (h ▸ hB2_sub hb1)⟩, hwb1⟩
    have hp2_nd : p2.Nodup := List.nodup_cons.mpr
      ⟨fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha2) ((List.mem_singleton.mp h) ▸ hB2_sub hb2), List.nodup_singleton _⟩
    have hp_disj : ∀ z ∈ p1, z ∉ p2 := fun z hz1 hz2 => by
      simp only [p1, p2, List.mem_cons, List.mem_nil_iff, or_false] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h' | h'
      · exact Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha1) (h' ▸ hB2_sub hb2)
      · exact ha12 h'
      · exact hwb2 h'
      · exact hwa2 h'
      · exact hb12 h'
      · exact Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha2) (h' ▸ hB2_sub hb1)
    have hA_inter : (A ∩ (p1 ++ p2).toFinset).card ≤ 3 := by
      have hsub : A ∩ (p1 ++ p2).toFinset ⊆ {a1, w, a2} := fun z hz => by
        have hzA := (Finset.mem_inter.mp hz).1
        have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
        simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
        rcases hzp with rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact absurd (hB2_sub hb1) (Finset.disjoint_left.mp hdisjAB0 hzA)
        · exact absurd (hB2_sub hb2) (Finset.disjoint_left.mp hdisjAB0 hzA)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _))
    have hB_inter : (B0 ∩ (p1 ++ p2).toFinset).card ≤ 3 := by
      have hsub : B0 ∩ (p1 ++ p2).toFinset ⊆ {w, b1, b2} := fun z hz => by
        have hzB := (Finset.mem_inter.mp hz).1
        have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
        simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
        rcases hzp with rfl | rfl | rfl | rfl | rfl
        · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha1))
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha2))
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _))
    exact glue_two_hops hnoB (by omega) (by omega) hdisj_X12.symm hdisjAB0
      (hdisj_SX2.mono_left hAS).symm (hdisj_SX2.mono_left hB0S).symm
      (hdisj_SX1.mono_left hAS).symm (hdisj_SX1.mono_left hB0S).symm
      hp1_nd hp2_nd hp_disj
      (List.IsChain.cons_cons h1 (List.IsChain.cons_cons h2 (List.IsChain.singleton b1)))
      (List.IsChain.cons_cons h3 (List.IsChain.singleton a2))
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (fun z hz => by
        have hzS : z ∈ S := by
          simp only [p1, List.mem_cons, List.mem_nil_iff, or_false] at hz
          rcases hz with rfl | rfl | rfl; exact hAS (hA2_sub ha1); exact hwS; exact hB0S (hB2_sub hb1)
        exact ⟨Finset.disjoint_left.mp hdisj_SX2 hzS, Finset.disjoint_left.mp hdisj_SX1 hzS⟩)
      (fun z hz => by
        have hzS : z ∈ S := by
          simp only [p2, List.mem_cons, List.mem_nil_iff, or_false] at hz
          rcases hz with rfl | rfl; exact hB0S (hB2_sub hb2); exact hAS (hA2_sub ha2)
        exact ⟨Finset.disjoint_left.mp hdisj_SX2 hzS, Finset.disjoint_left.mp hdisj_SX1 hzS⟩)
      (by dsimp only [p1, p2]; simp only [List.length_cons, List.length_nil]; rw [hX1_card, hX2_card]; omega)
      (hA2_B2 a1 ha1) (hA2_B2 a2 ha2) (hB2_B1 b1 hb1) (hB2_B1 b2 hb2)
      (hop_oracle_std (hdisj_SX2.mono_left hAS).symm (by omega) (by omega) hA_inter
        hX2_A_B (by rw [hX2_card, hAcard]; exact h12_a2))
      (hop_oracle_std (hdisj_SX1.mono_left hB0S).symm (by omega) (by omega) hB_inter
        hX1_B_B (by rw [hX1_card, hB0card]; exact h12_b1))
  -- Step A: Forbidden Pattern Theorem — `A2 × B2` cannot have BOTH a Red 2-matching AND a Blue 2-matching!
  have hno_both_m2 : ¬ ((∃ a1 ∈ A2, ∃ a2 ∈ A2, ∃ b1 ∈ B2, ∃ b2 ∈ B2, a1 ≠ a2 ∧ b1 ≠ b2 ∧ R.Adj a1 b1 ∧ R.Adj a2 b2) ∧
                        (∃ c1 ∈ A2, ∃ c2 ∈ A2, ∃ d1 ∈ B2, ∃ d2 ∈ B2, c1 ≠ c2 ∧ d1 ≠ d2 ∧ B.Adj c1 d1 ∧ B.Adj c2 d2)) := by
    rintro ⟨⟨a1, ha1, a2, ha2, b1, hb1, b2, hb2, ha12, hb12, hR1, hR2⟩,
            ⟨c1, hc1, c2, hc2, d1, hd1, d2, hd2, hc12, hd12, hB1, hB2⟩⟩
    have hblue_cross : ∀ u ∈ ({a1, a2} : Finset (Fin N)), ∀ v ∈ (A2.erase a1).erase a2, B.Adj u v := by
      intro u hu v hv
      have hv2 := (Finset.mem_erase.mp hv).1
      have hv1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
      have hvA := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · refine (hS_cov u (hAS (hA2_sub ha1)) v (hAS (hA2_sub hvA)) hv1.symm).resolve_left (fun hR => ?_)
        exact hkill_R12 v hvA a2 ha2 hv2 b1 hb1 b2 hb2 hb12 u (hAS (hA2_sub ha1)) hv1.symm ha12
          (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha1) (h ▸ hB2_sub hb1))
          (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha1) (h ▸ hB2_sub hb2)) hR.symm hR1 hR2.symm
      · have hu2 : u = a2 := Finset.mem_singleton.mp hu'; subst hu2
        refine (hS_cov u (hAS (hA2_sub ha2)) v (hAS (hA2_sub hvA)) hv2.symm).resolve_left (fun hR => ?_)
        exact hkill_R12 v hvA a1 ha1 hv1 b2 hb2 b1 hb1 hb12.symm u (hAS (hA2_sub ha2)) hv2.symm ha12.symm
          (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha2) (h ▸ hB2_sub hb2))
          (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub ha2) (h ▸ hB2_sub hb1)) hR.symm hR2 hR1.symm
    have hrest_ge3 : 3 ≤ ((A2.erase a1).erase a2).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha12.symm, ha2⟩), Finset.card_erase_of_mem ha1]; omega
    by_cases hc1_in : c1 ∈ ({a1, a2} : Finset (Fin N))
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
        have := Finset.pred_card_le_card_erase (a := c2) (s := (A2.erase a1).erase a2); omega :
        0 < (((A2.erase a1).erase a2).erase c2).card)
      have hvc2 := (Finset.mem_erase.mp hv).1
      have hv_rest := Finset.mem_of_mem_erase hv
      have hvA := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv_rest)
      have hvc1 : v ≠ c1 := fun h => by
        rcases Finset.mem_insert.mp hc1_in with rfl | h'
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv_rest)).1 h
        · exact (Finset.mem_erase.mp hv_rest).1 (h.trans (Finset.mem_singleton.mp h'))
      exact hkill_B12 v hvA c2 hc2 hvc2 d1 hd1 d2 hd2 hd12 c1 (hAS (hA2_sub hc1)) hvc1.symm hc12
        (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub hc1) (h ▸ hB2_sub hd1))
        (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub hc1) (h ▸ hB2_sub hd2))
        (hblue_cross c1 hc1_in v hv_rest).symm hB1 hB2.symm
    · have hc1_rest : c1 ∈ (A2.erase a1).erase a2 := Finset.mem_erase.mpr
        ⟨fun h => hc1_in (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
         Finset.mem_erase.mpr ⟨fun h => hc1_in (h ▸ Finset.mem_insert_self _ _), hc1⟩⟩
      have hex_u : ∃ u ∈ ({a1, a2} : Finset (Fin N)), u ≠ c2 := by
        by_cases h1 : a1 = c2
        · exact ⟨a2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun h => ha12 (h1.trans h.symm)⟩
        · exact ⟨a1, Finset.mem_insert_self _ _, h1⟩
      obtain ⟨u, hu_in, huc2⟩ := hex_u
      have huA : u ∈ A2 := by rcases Finset.mem_insert.mp hu_in with rfl | h'; exact ha1; exact (Finset.mem_singleton.mp h') ▸ ha2
      have huc1 : u ≠ c1 := fun h => hc1_in (h ▸ hu_in)
      exact hkill_B12 u huA c2 hc2 huc2 d1 hd1 d2 hd2 hd12 c1 (hAS (hA2_sub hc1)) huc1.symm hc12
        (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub hc1) (h ▸ hB2_sub hd1))
        (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub hc1) (h ▸ hB2_sub hd2))
        (hblue_cross u hu_in c1 hc1_rest) hB1 hB2.symm
  -- Reusable 11-hop (`L = 7`) killers for `R` (`subA = 4, subB = 5`) and `B` (`subA = 5, subB = 5`)!
  have hkill_R11_std : ∀ p1 p2 : List (Fin N),
      p1.Nodup → p2.Nodup → (∀ z ∈ p1, z ∉ p2) →
      p1.IsChain R.Adj → p2.IsChain R.Adj →
      ∀ (hp1 : p1 ≠ []) (hp2 : p2 ≠ []),
      (∀ z ∈ p1, z ∈ S) → (∀ z ∈ p2, z ∈ S) →
      p1.length + p2.length = 7 →
      p1.head hp1 ∈ A2 → p2.getLast hp2 ∈ A2 → p1.getLast hp1 ∈ B2 → p2.head hp2 ∈ B2 →
      (A ∩ (p1 ++ p2).toFinset).card ≤ 4 → (B0 ∩ (p1 ++ p2).toFinset).card ≤ 5 → False := by
    intro p1 p2 hp1_nd hp2_nd hp_disj hp1_ch hp2_ch hp1 hp2 hp1S hp2S hlen ha1 ha2 hb1 hb2 hAi hBi
    exact glue_two_hops hnoR (by omega) (by omega) (hdisj_X12.mono hX1'_sub hX2'_sub) hdisjAB0
      (hdisj_SX1.mono hAS hX1'_sub).symm (hdisj_SX1.mono hB0S hX1'_sub).symm
      (hdisj_SX2.mono hAS hX2'_sub).symm (hdisj_SX2.mono hB0S hX2'_sub).symm
      hp1_nd hp2_nd hp_disj hp1_ch hp2_ch hp1 hp2
      (fun z hz => ⟨Finset.disjoint_left.mp (hdisj_SX1.mono_right hX1'_sub) (hp1S z hz),
                    Finset.disjoint_left.mp (hdisj_SX2.mono_right hX2'_sub) (hp1S z hz)⟩)
      (fun z hz => ⟨Finset.disjoint_left.mp (hdisj_SX1.mono_right hX1'_sub) (hp2S z hz),
                    Finset.disjoint_left.mp (hdisj_SX2.mono_right hX2'_sub) (hp2S z hz)⟩)
      (by rw [hX1'_card, hX2'_card]; omega)
      (Finset.mem_filter.mp ha1).2.1 (Finset.mem_filter.mp ha2).2.1
      (Finset.mem_filter.mp hb1).2.2 (Finset.mem_filter.mp hb2).2.2
      (hop_oracle_univ (hdisj_SX1.mono hAS hX1'_sub).symm (Finset.mem_insert_self _ _) hz0_A (by omega) (by omega) hAi
        (fun x hx => hX1_A_R x (hX1'_sub hx)) (by rw [hX1'_card, hAcard]; exact hu2a) (by rw [hAcard]; exact hu2b))
      (hop_oracle_std (hdisj_SX2.mono hB0S hX2'_sub).symm (by omega) (by omega) hBi
        (fun y hy => hX2_B_R y (hX2'_sub hy)) (by rw [hX2'_card, hB0card]; exact h11_b2))
  have hkill_B11_std : ∀ p1 p2 : List (Fin N),
      p1.Nodup → p2.Nodup → (∀ z ∈ p1, z ∉ p2) →
      p1.IsChain B.Adj → p2.IsChain B.Adj →
      ∀ (hp1 : p1 ≠ []) (hp2 : p2 ≠ []),
      (∀ z ∈ p1, z ∈ S) → (∀ z ∈ p2, z ∈ S) →
      p1.length + p2.length = 7 →
      p1.head hp1 ∈ A2 → p2.getLast hp2 ∈ A2 → p1.getLast hp1 ∈ B2 → p2.head hp2 ∈ B2 →
      (A ∩ (p1 ++ p2).toFinset).card ≤ 5 → (B0 ∩ (p1 ++ p2).toFinset).card ≤ 5 → False := by
    intro p1 p2 hp1_nd hp2_nd hp_disj hp1_ch hp2_ch hp1 hp2 hp1S hp2S hlen ha1 ha2 hb1 hb2 hAi hBi
    exact glue_two_hops hnoB (by omega) (by omega) (hdisj_X12.mono hX1'_sub hX2'_sub).symm hdisjAB0
      (hdisj_SX2.mono hAS hX2'_sub).symm (hdisj_SX2.mono hB0S hX2'_sub).symm
      (hdisj_SX1.mono hAS hX1'_sub).symm (hdisj_SX1.mono hB0S hX1'_sub).symm
      hp1_nd hp2_nd hp_disj hp1_ch hp2_ch hp1 hp2
      (fun z hz => ⟨Finset.disjoint_left.mp (hdisj_SX2.mono_right hX2'_sub) (hp1S z hz),
                    Finset.disjoint_left.mp (hdisj_SX1.mono_right hX1'_sub) (hp1S z hz)⟩)
      (fun z hz => ⟨Finset.disjoint_left.mp (hdisj_SX2.mono_right hX2'_sub) (hp2S z hz),
                    Finset.disjoint_left.mp (hdisj_SX1.mono_right hX1'_sub) (hp2S z hz)⟩)
      (by rw [hX1'_card, hX2'_card]; omega)
      (Finset.mem_filter.mp ha1).2.2 (Finset.mem_filter.mp ha2).2.2
      (Finset.mem_filter.mp hb1).2.1 (Finset.mem_filter.mp hb2).2.1
      (hop_oracle_std (hdisj_SX2.mono hAS hX2'_sub).symm (by omega) (by omega) hAi
        (fun y hy => hX2_A_B y (hX2'_sub hy)) (by rw [hX2'_card, hAcard]; exact h11_a2))
      (hop_oracle_std (hdisj_SX1.mono hB0S hX1'_sub).symm (by omega) (by omega) hBi
        (fun x hx => hX1_B_B x (hX1'_sub hx)) (by rw [hX1'_card, hB0card]; exact h11_b1))
  -- Dispatch the 2 symmetric cases: NO Blue 2-matching in `A2 × B2` (`C1 := B, C2 := R`) vs NO Red 2-matching (`C1 := R, C2 := B`)!
  have : Nonempty (Fin N) := ⟨z0⟩
  by_cases hno_Bm2 : ∀ a1 ∈ A2, ∀ a2 ∈ A2, ∀ b1 ∈ B2, ∀ b2 ∈ B2, a1 ≠ a2 → b1 ≠ b2 → B.Adj a1 b1 → B.Adj a2 b2 → False
  · -- Case 1: `C1 := B, C2 := R` (`A0 × B0'` is `100%` Red, `A0` & `B0'` are Blue cliques!)
    obtain ⟨v0, hv0_noB, _⟩ := star_center_of_no_matching' (hdisjAB0.mono hA2_sub hB2_sub) hno_Bm2
    let A0 := A2.erase v0; let B0' := B2.erase v0
    have hA0_ge4 : 4 ≤ A0.card := by dsimp only [A0]; have := Finset.pred_card_le_card_erase (a := v0) (s := A2); omega
    have hB0'_ge3 : 3 ≤ B0'.card := by dsimp only [B0']; have := Finset.pred_card_le_card_erase (a := v0) (s := B2); omega
    have hA0_A2 : A0 ⊆ A2 := Finset.erase_subset _ _
    have hB0'_B2 : B0' ⊆ B2 := Finset.erase_subset _ _
    have hcross : ∀ a ∈ A0, ∀ b ∈ B0', R.Adj a b := fun a ha b hb =>
      (hS_cov a (hAS (hA2_sub (hA0_A2 ha))) b (hB0S (hB2_sub (hB0'_B2 hb)))
        (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha)) (h ▸ hB2_sub (hB0'_B2 hb)))).resolve_right (hv0_noB a ha b hb)
    have hA0_cl : ∀ u ∈ A0, ∀ v ∈ A0, u ≠ v → B.Adj u v := fun u hu v hv huv =>
      (hS_cov u (hAS (hA2_sub (hA0_A2 hu))) v (hAS (hA2_sub (hA0_A2 hv))) huv).resolve_left (fun hR => by
        obtain ⟨a3, ha3⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩), Finset.card_erase_of_mem hu]; omega :
          0 < ((A0.erase u).erase v).card)
        obtain ⟨b1, hb1, b2, hb2, hb12⟩ := exists_two_mem (by omega : 2 ≤ B0'.card)
        exact hkill_R12 u (hA0_A2 hu) a3 (hA0_A2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha3)))
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha3)).1.symm b1 (hB0'_B2 hb1) b2 (hB0'_B2 hb2) hb12
          v (hAS (hA2_sub (hA0_A2 hv))) huv.symm (Finset.mem_erase.mp ha3).1.symm
          (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 hv)) (h ▸ hB2_sub (hB0'_B2 hb1)))
          (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 hv)) (h ▸ hB2_sub (hB0'_B2 hb2)))
          hR (hcross v hv b1 hb1) (hcross a3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha3)) b2 hb2).symm)
    have hB0'_cl : ∀ u ∈ B0', ∀ v ∈ B0', u ≠ v → B.Adj u v := fun u hu v hv huv =>
      (hS_cov u (hB0S (hB2_sub (hB0'_B2 hu))) v (hB0S (hB2_sub (hB0'_B2 hv))) huv).resolve_left (fun hR => by
        obtain ⟨b3, hb3⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩), Finset.card_erase_of_mem hu]; omega :
          0 < ((B0'.erase u).erase v).card)
        obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_two_mem (by omega : 2 ≤ A0.card)
        exact hkill_R12 a1 (hA0_A2 ha1) a2 (hA0_A2 ha2) ha12 v (hB0'_B2 hv)
          b3 (hB0'_B2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3))) (Finset.mem_erase.mp hb3).1.symm
          u (hB0S (hB2_sub (hB0'_B2 hu)))
          (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha1)) (h ▸ hB2_sub (hB0'_B2 hu)))
          (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha2)) (h ▸ hB2_sub (hB0'_B2 hu)))
          huv (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb3)).1.symm
          (hcross a1 ha1 u hu) hR (hcross a2 ha2 b3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3))).symm)
    obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ :=
      split_close_ordered hnoB hnoR (fun u hu v hv huv => (hS_cov u hu v hv huv).symm) hS38
        (hA0_A2.trans hA2_sub) (hB0'_B2.trans hB2_sub) hAS hB0S hdisjAB0 hA0_ge4 hB0'_ge3 hA0_cl hB0'_cl hcross
        -- `hno_C2_12` (Red, 12-hop):
        (fun a1 ha1 a2 ha2 ha12 b1 hb1 b2 hb2 hb12 w hwS hwnA hwnB h1 h2 =>
          hkill_R12 a1 (hA0_A2 ha1) a2 (hA0_A2 ha2) ha12 b1 (hB0'_B2 hb1) b2 (hB0'_B2 hb2) hb12
            w hwS (fun h => hwnA (h ▸ ha1)) (fun h => hwnA (h ▸ ha2)) (fun h => hwnB (h ▸ hb1)) (fun h => hwnB (h ▸ hb2))
            h1 h2 (hcross a2 ha2 b2 hb2).symm)
        -- `hno_C1_11` (Blue, 11-hop, `p1 = [a1, w1, b1, b3]`, `p2 = [b2, w2, a2]`):
        (fun a1 ha1 a2 ha2 ha12 b1 hb1 b2 hb2 b3 hb3 hb12 hb13 hb23 w1 hw1S w2 hw2S hw12 hw1nA hw1nB hw2nA hw2nB h1 h2 h3 h4 => by
          let p1 := [a1, w1, b1, b3]; let p2 := [b2, w2, a2]
          have hAB : ∀ a ∈ A0, ∀ b ∈ B0', a ≠ b := fun a ha b hb h =>
            Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha)) (h ▸ hB2_sub (hB0'_B2 hb))
          have hp1_nd : p1.Nodup := by
            simp only [p1, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨fun h => hw1nA (h ▸ ha1), hAB a1 ha1 b1 hb1, hAB a1 ha1 b3 hb3⟩,
                   ⟨fun h => hw1nB (h ▸ hb1), fun h => hw1nB (h ▸ hb3)⟩, hb13⟩
          have hp2_nd : p2.Nodup := by
            simp only [p2, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨fun h => hw2nB (h ▸ hb2), (hAB a2 ha2 b2 hb2).symm⟩, fun h => hw2nA (h ▸ ha2)⟩
          have hp_disj : ∀ z ∈ p1, z ∉ p2 := fun z hz1 hz2 => by
            simp only [p1, p2, List.mem_cons, List.mem_nil_iff, or_false] at hz1 hz2
            rcases hz1 with rfl | rfl | rfl | rfl <;> rcases hz2 with h' | h' | h'
            · exact hAB z ha1 b2 hb2 h'
            · exact hw2nA (h' ▸ ha1)
            · exact ha12 h'
            · exact hw1nB (h' ▸ hb2)
            · exact hw12 h'
            · exact hw1nA (h' ▸ ha2)
            · exact hb12 h'
            · exact hw2nB (h' ▸ hb1)
            · exact (hAB a2 ha2 z hb1).symm h'
            · exact hb23 h'.symm
            · exact hw2nB (h' ▸ hb3)
            · exact (hAB a2 ha2 z hb3).symm h'
          have hAi : (A ∩ (p1 ++ p2).toFinset).card ≤ 5 := by
            have hsub : A ∩ (p1 ++ p2).toFinset ⊆ {a1, w1, w2, a2} := fun z hz => by
              have hzA := (Finset.mem_inter.mp hz).1; have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
              simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
              rcases hzp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · exact absurd (hB2_sub (hB0'_B2 hb1)) (Finset.disjoint_left.mp hdisjAB0 hzA)
              · exact absurd (hB2_sub (hB0'_B2 hb3)) (Finset.disjoint_left.mp hdisjAB0 hzA)
              · exact absurd (hB2_sub (hB0'_B2 hb2)) (Finset.disjoint_left.mp hdisjAB0 hzA)
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)) _)) |>.trans (by omega)
          have hBi : (B0 ∩ (p1 ++ p2).toFinset).card ≤ 5 := by
            have hsub : B0 ∩ (p1 ++ p2).toFinset ⊆ {w1, b1, b3, b2, w2} := fun z hz => by
              have hzB := (Finset.mem_inter.mp hz).1; have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
              simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
              rcases hzp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha1)))
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
              · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha2)))
            exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)) _)) _))
          exact hkill_B11_std p1 p2 hp1_nd hp2_nd hp_disj
            (List.IsChain.cons_cons h1 (List.IsChain.cons_cons h2 (List.IsChain.cons_cons (hB0'_cl b1 hb1 b3 hb3 hb13) (List.IsChain.singleton b3))))
            (List.IsChain.cons_cons h3 (List.IsChain.cons_cons h4 (List.IsChain.singleton a2)))
            (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            (fun z hz => by simp only [p1, List.mem_cons, List.mem_nil_iff, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl
                            exact hAS (hA2_sub (hA0_A2 ha1)); exact hw1S; exact hB0S (hB2_sub (hB0'_B2 hb1)); exact hB0S (hB2_sub (hB0'_B2 hb3)))
            (fun z hz => by simp only [p2, List.mem_cons, List.mem_nil_iff, or_false] at hz; rcases hz with rfl | rfl | rfl
                            exact hB0S (hB2_sub (hB0'_B2 hb2)); exact hw2S; exact hAS (hA2_sub (hA0_A2 ha2)))
            rfl (hA0_A2 ha1) (hA0_A2 ha2) (hB0'_B2 hb3) (hB0'_B2 hb2) hAi hBi)
        -- `hno_C2_VA` (Red, 11-hop, `p1 = [a1, b1, u1, u2, b2]`, `p2 = [b3, a2]`, `|A ∩ ex| <= 4`!):
        (fun a1 ha1 a2 ha2 ha12 b1 hb1 b2 hb2 b3 hb3 hb12 hb13 hb23 u1 hu1S u2 hu2S hu12 hu1nA hu1nB hu2nA hu2nB h1 h2 h3 => by
          let p1 := [a1, b1, u1, u2, b2]; let p2 := [b3, a2]
          have hAB : ∀ a ∈ A0, ∀ b ∈ B0', a ≠ b := fun a ha b hb h =>
            Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha)) (h ▸ hB2_sub (hB0'_B2 hb))
          have hp1_nd : p1.Nodup := by
            simp only [p1, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨hAB a1 ha1 b1 hb1, fun h => hu1nA (h ▸ ha1), fun h => hu2nA (h ▸ ha1), hAB a1 ha1 b2 hb2⟩,
                   ⟨fun h => hu1nB (h ▸ hb1), fun h => hu2nB (h ▸ hb1), hb12⟩,
                   ⟨hu12, fun h => hu1nB (h ▸ hb2)⟩, fun h => hu2nB (h ▸ hb2)⟩
          have hp2_nd : p2.Nodup := List.nodup_cons.mpr ⟨fun h => (hAB a2 ha2 b3 hb3).symm (List.mem_singleton.mp h), List.nodup_singleton _⟩
          have hp_disj : ∀ z ∈ p1, z ∉ p2 := fun z hz1 hz2 => by
            simp only [p1, p2, List.mem_cons, List.mem_nil_iff, or_false] at hz1 hz2
            rcases hz1 with rfl | rfl | rfl | rfl | rfl <;> rcases hz2 with h' | h'
            · exact hAB z ha1 b3 hb3 h'
            · exact ha12 h'
            · exact hb13 h'
            · exact (hAB a2 ha2 z hb1).symm h'
            · exact hu1nB (h' ▸ hb3)
            · exact hu1nA (h' ▸ ha2)
            · exact hu2nB (h' ▸ hb3)
            · exact hu2nA (h' ▸ ha2)
            · exact hb23 h'
            · exact (hAB a2 ha2 z hb2).symm h'
          have hAi : (A ∩ (p1 ++ p2).toFinset).card ≤ 4 := by
            have hsub : A ∩ (p1 ++ p2).toFinset ⊆ {a1, u1, u2, a2} := fun z hz => by
              have hzA := (Finset.mem_inter.mp hz).1; have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
              simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
              rcases hzp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact absurd (hB2_sub (hB0'_B2 hb1)) (Finset.disjoint_left.mp hdisjAB0 hzA)
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · exact absurd (hB2_sub (hB0'_B2 hb2)) (Finset.disjoint_left.mp hdisjAB0 hzA)
              · exact absurd (hB2_sub (hB0'_B2 hb3)) (Finset.disjoint_left.mp hdisjAB0 hzA)
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)) _))
          have hBi : (B0 ∩ (p1 ++ p2).toFinset).card ≤ 5 := by
            have hsub : B0 ∩ (p1 ++ p2).toFinset ⊆ {b1, u1, u2, b2, b3} := fun z hz => by
              have hzB := (Finset.mem_inter.mp hz).1; have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
              simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
              rcases hzp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha1)))
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
              · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha2)))
            exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)) _)) _))
          exact hkill_R11_std p1 p2 hp1_nd hp2_nd hp_disj
            (List.IsChain.cons_cons (hcross a1 ha1 b1 hb1) (List.IsChain.cons_cons h1 (List.IsChain.cons_cons h2 (List.IsChain.cons_cons h3 (List.IsChain.singleton b2)))))
            (List.IsChain.cons_cons (hcross a2 ha2 b3 hb3).symm (List.IsChain.singleton a2))
            (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            (fun z hz => by simp only [p1, List.mem_cons, List.mem_nil_iff, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl
                            exact hAS (hA2_sub (hA0_A2 ha1)); exact hB0S (hB2_sub (hB0'_B2 hb1)); exact hu1S; exact hu2S; exact hB0S (hB2_sub (hB0'_B2 hb2)))
            (fun z hz => by simp only [p2, List.mem_cons, List.mem_nil_iff, or_false] at hz; rcases hz with rfl | rfl
                            exact hB0S (hB2_sub (hB0'_B2 hb3)); exact hAS (hA2_sub (hA0_A2 ha2)))
            rfl (hA0_A2 ha1) (hA0_A2 ha2) (hB0'_B2 hb2) (hB0'_B2 hb3) hAi hBi)
        -- `hno_C2_VB` (Red, 11-hop with the `z0` zero-loss miracle: `p1 = [a1, v1, v2, a2, b1]`, `p2 = [b2, a3]`!):
        (fun a1 ha1 a2 ha2 a3 ha3 ha12 ha13 ha23 b1 hb1 b2 hb2 hb12 v1 hv1S v2 hv2S hv12 hv1nA hv1nB hv2nA hv2nB h1 h2 h3 => by
          -- First: NEITHER `v1` NOR `v2` can have a Red neighbour in `X1.erase z0` if it lies in `A`!
          have hv_noX1 : ∀ v ∈ ({v1, v2} : Finset (Fin N)), v ∈ A → ∀ x ∈ X1'.erase z0, ¬ R.Adj x v := by
            intro v hv_in hvA x hx hRxv
            have hxv_z0 : x ≠ z0 := (Finset.mem_erase.mp hx).1
            have hxX1 : x ∈ X1 := hX1'_sub (Finset.mem_of_mem_erase hx)
            have hv_deg2 : 2 ≤ (X1.filter (R.Adj v)).card := by
              have hsub : ({z0, x} : Finset (Fin N)) ⊆ X1.filter (R.Adj v) :=
                Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, (hz0_A v hvA).symm⟩,
                  Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hxX1, hRxv.symm⟩)⟩
              calc 2 = ({z0, x} : Finset (Fin N)).card := (Finset.card_pair hxv_z0.symm).symm
                _ ≤ (X1.filter (R.Adj v)).card := Finset.card_le_card hsub
            -- Build 12-hop Red `C_{27}` with `p1 = [v, a_t, b1]`, `p2 = [b2, a3]`!
            have hex_at : ∃ a_t ∈ A0, a_t ≠ a3 ∧ v ≠ a_t ∧ v ≠ a3 ∧ v ∉ B0' ∧ v ∈ S ∧ R.Adj v a_t := by
              rcases Finset.mem_insert.mp hv_in with rfl | hv'
              · exact ⟨a1, ha1, ha13, fun h => hv1nA (h ▸ ha1), fun h => hv1nA (h ▸ ha3), hv1nB, hv1S, h1.symm⟩
              · rw [Finset.mem_singleton.mp hv']
                exact ⟨a2, ha2, ha23, fun h => hv2nA (h ▸ ha2), fun h => hv2nA (h ▸ ha3), hv2nB, hv2S, h3⟩
            obtain ⟨a_t, hat, hat3, hv_at, hv_a3, hvnB, hvS', hRvat⟩ := hex_at
            let q1 := [v, a_t, b1]; let q2 := [b2, a3]
            have hq1_nd : q1.Nodup := by
              simp only [q1, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
              exact ⟨⟨hv_at, fun h => hvnB (h ▸ hb1)⟩, fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 hat)) (h ▸ hB2_sub (hB0'_B2 hb1))⟩
            have hq2_nd : q2.Nodup := List.nodup_cons.mpr
              ⟨fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha3)) ((List.mem_singleton.mp h) ▸ hB2_sub (hB0'_B2 hb2)), List.nodup_singleton _⟩
            have hq_disj : ∀ z ∈ q1, z ∉ q2 := fun z hz1 hz2 => by
              simp only [q1, q2, List.mem_cons, List.mem_nil_iff, or_false] at hz1 hz2
              rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h' | h'
              · exact hvnB (h' ▸ hb2)
              · exact hv_a3 h'
              · exact Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 hat)) (h' ▸ hB2_sub (hB0'_B2 hb2))
              · exact hat3 h'
              · exact hb12 h'
              · exact Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha3)) (h' ▸ hB2_sub (hB0'_B2 hb1))
            have hAi : (A ∩ (q1 ++ q2).toFinset).card ≤ 3 := by
              have hsub : A ∩ (q1 ++ q2).toFinset ⊆ {v, a_t, a3} := fun z hz => by
                have hzA := (Finset.mem_inter.mp hz).1; have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
                simp only [q1, q2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
                rcases hzp with rfl | rfl | rfl | rfl | rfl
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                · exact absurd (hB2_sub (hB0'_B2 hb1)) (Finset.disjoint_left.mp hdisjAB0 hzA)
                · exact absurd (hB2_sub (hB0'_B2 hb2)) (Finset.disjoint_left.mp hdisjAB0 hzA)
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _))
            have hBi : (B0 ∩ (q1 ++ q2).toFinset).card ≤ 3 := by
              have hsub : B0 ∩ (q1 ++ q2).toFinset ⊆ {v, b1, b2} := fun z hz => by
                have hzB := (Finset.mem_inter.mp hz).1; have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
                simp only [q1, q2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
                rcases hzp with rfl | rfl | rfl | rfl | rfl
                · exact Finset.mem_insert_self _ _
                · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 hat)))
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha3)))
              exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _))
            exact glue_two_hops hnoR (by omega) (by omega) hdisj_X12 hdisjAB0
              (hdisj_SX1.mono_left hAS).symm (hdisj_SX1.mono_left hB0S).symm
              (hdisj_SX2.mono_left hAS).symm (hdisj_SX2.mono_left hB0S).symm
              hq1_nd hq2_nd hq_disj
              (List.IsChain.cons_cons hRvat (List.IsChain.cons_cons (hcross a_t hat b1 hb1) (List.IsChain.singleton b1)))
              (List.IsChain.cons_cons (hcross a3 ha3 b2 hb2).symm (List.IsChain.singleton a3))
              (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
              (fun z hz => by
                have hzS : z ∈ S := by simp only [q1, List.mem_cons, List.mem_nil_iff, or_false] at hz; rcases hz with rfl | rfl | rfl
                                       exact hvS'; exact hAS (hA2_sub (hA0_A2 hat)); exact hB0S (hB2_sub (hB0'_B2 hb1))
                exact ⟨Finset.disjoint_left.mp hdisj_SX1 hzS, Finset.disjoint_left.mp hdisj_SX2 hzS⟩)
              (fun z hz => by
                have hzS : z ∈ S := by simp only [q2, List.mem_cons, List.mem_nil_iff, or_false] at hz; rcases hz with rfl | rfl
                                       exact hB0S (hB2_sub (hB0'_B2 hb2)); exact hAS (hA2_sub (hA0_A2 ha3))
                exact ⟨Finset.disjoint_left.mp hdisj_SX1 hzS, Finset.disjoint_left.mp hdisj_SX2 hzS⟩)
              (by dsimp only [q1, q2]; simp only [List.length_cons, List.length_nil]; rw [hX1_card, hX2_card]; omega)
              hv_deg2 (hA2_R1 a3 (hA0_A2 ha3)) (hB2_R2 b1 (hB0'_B2 hb1)) (hB2_R2 b2 (hB0'_B2 hb2))
              (hop_oracle_univ (hdisj_SX1.mono_left hAS).symm (Finset.mem_insert_self _ _) hz0_A (by omega) (by omega) hAi
                hX1_A_R (by rw [hX1_card, hAcard]; exact hu1a) (by rw [hAcard]; exact hu1b))
              (hop_oracle_std (hdisj_SX2.mono_left hB0S).symm (by omega) (by omega) hBi
                hX2_B_R (by rw [hX2_card, hB0card]; exact h12_b2))
          -- Now build 11-hop Red `C_{27}` with `p1 = [a1, v1, v2, a2, b1]`, `p2 = [b2, a3]`!
          let p1 := [a1, v1, v2, a2, b1]; let p2 := [b2, a3]
          have hAB : ∀ a ∈ A0, ∀ b ∈ B0', a ≠ b := fun a ha b hb h =>
            Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha)) (h ▸ hB2_sub (hB0'_B2 hb))
          have hp1_nd : p1.Nodup := by
            simp only [p1, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨fun h => hv1nA (h ▸ ha1), fun h => hv2nA (h ▸ ha1), ha12, hAB a1 ha1 b1 hb1⟩,
                   ⟨hv12, fun h => hv1nA (h ▸ ha2), fun h => hv1nB (h ▸ hb1)⟩,
                   ⟨fun h => hv2nA (h ▸ ha2), fun h => hv2nB (h ▸ hb1)⟩, hAB a2 ha2 b1 hb1⟩
          have hp2_nd : p2.Nodup := List.nodup_cons.mpr ⟨fun h => (hAB a3 ha3 b2 hb2).symm (List.mem_singleton.mp h), List.nodup_singleton _⟩
          have hp_disj : ∀ z ∈ p1, z ∉ p2 := fun z hz1 hz2 => by
            simp only [p1, p2, List.mem_cons, List.mem_nil_iff, or_false] at hz1 hz2
            rcases hz1 with rfl | rfl | rfl | rfl | rfl <;> rcases hz2 with h' | h'
            · exact hAB z ha1 b2 hb2 h'
            · exact ha13 h'
            · exact hv1nB (h' ▸ hb2)
            · exact hv1nA (h' ▸ ha3)
            · exact hv2nB (h' ▸ hb2)
            · exact hv2nA (h' ▸ ha3)
            · exact hAB z ha2 b2 hb2 h'
            · exact ha23 h'
            · exact hb12 h'
            · exact (hAB a3 ha3 z hb1).symm h'
          have hBi : (B0 ∩ (p1 ++ p2).toFinset).card ≤ 5 := by
            have hsub : B0 ∩ (p1 ++ p2).toFinset ⊆ {v1, v2, b1, b2} := fun z hz => by
              have hzB := (Finset.mem_inter.mp hz).1; have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
              simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
              rcases hzp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha1)))
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha2)))
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha3)))
            exact ((Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)) _))).trans (by omega)
          -- Direct `hop_path_list_with_univ` on `(X1', A \ (p1 ++ p2).toFinset)` using `hv_noX1` (`d = A.card - lA1 - 3`)!
          have hhop_A_spec : ∀ x1 ∈ X1', ∀ x2 ∈ X1', x1 ≠ x2 →
              ∃ l : List (Fin N), l.length = 2 * X1'.card - 1 ∧ l.Nodup ∧
                (∀ z ∈ l, z ∈ X1' ∪ (A \ (p1 ++ p2).toFinset)) ∧ l.IsChain R.Adj ∧
                ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2 := by
            intro x1 hx1 x2 hx2 hx12
            let A' := A \ (p1 ++ p2).toFinset
            have hA'_le : A'.card ≤ A.card - 3 := by
              have hsub3 : ({a1, a2, a3} : Finset (Fin N)) ⊆ A ∩ (p1 ++ p2).toFinset :=
                Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hA2_sub (hA0_A2 ha1), List.mem_toFinset.mpr (by simp [p1, p2])⟩,
                  Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hA2_sub (hA0_A2 ha2), List.mem_toFinset.mpr (by simp [p1, p2])⟩,
                    Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hA2_sub (hA0_A2 ha3), List.mem_toFinset.mpr (by simp [p1, p2])⟩)⟩⟩
              have h3 : 3 ≤ (A ∩ (p1 ++ p2).toFinset).card := by
                have h3' : ({a1, a2, a3} : Finset (Fin N)).card = 3 := by
                  rw [Finset.card_insert_of_notMem (fun h => by rcases Finset.mem_insert.mp h with h' | h'; exact ha12 h'; exact ha13 (Finset.mem_singleton.mp h')),
                      Finset.card_pair ha23]
                rw [← h3']; exact Finset.card_le_card hsub3
              have hsd := Finset.card_sdiff_add_card_inter A (p1 ++ p2).toFinset; dsimp only [A']; omega
            have hA'_ge : A.card - 5 ≤ A'.card := by
              have hle5 : (A ∩ (p1 ++ p2).toFinset).card ≤ 5 := by
                have hsub : A ∩ (p1 ++ p2).toFinset ⊆ {a1, v1, v2, a2, a3} := fun z hz => by
                  have hzA := (Finset.mem_inter.mp hz).1; have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
                  simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
                  rcases hzp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                  · exact absurd (hB2_sub (hB0'_B2 hb1)) (Finset.disjoint_left.mp hdisjAB0 hzA)
                  · exact absurd (hB2_sub (hB0'_B2 hb2)) (Finset.disjoint_left.mp hdisjAB0 hzA)
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
                exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
                  (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)) _)) _))
              have hsd := Finset.card_sdiff_add_card_inter A (p1 ++ p2).toFinset; dsimp only [A']; omega
            have hdegA' : ∀ x ∈ X1', A.card - lA1 - 3 ≤ (A'.filter (R.Adj x)).card := fun x hx => by
              by_cases hxz : x = z0
              · subst hxz; rw [Finset.filter_true_of_mem (fun w hw => hz0_A w (Finset.mem_sdiff.mp hw).1)]; dsimp only [lA1, A'] at hA'_ge ⊢; omega
              · have hxer : x ∈ X1'.erase z0 := Finset.mem_erase.mpr ⟨hxz, hx⟩
                have hsub : A.filter (R.Adj x) ⊆ A'.filter (R.Adj x) ∪ ({a1, a2, a3} : Finset (Fin N)) := fun w hw => by
                  have hwA := (Finset.mem_filter.mp hw).1; have hRxw := (Finset.mem_filter.mp hw).2
                  by_cases hwp : w ∈ (p1 ++ p2).toFinset
                  · have hzp := List.mem_toFinset.mp hwp
                    simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
                    rcases hzp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
                    · exact absurd hRxw (hv_noX1 w (Finset.mem_insert_self _ _) hwA x hxer)
                    · exact absurd hRxw (hv_noX1 w (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hwA x hxer)
                    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                    · exact absurd (hB2_sub (hB0'_B2 hb1)) (Finset.disjoint_left.mp hdisjAB0 hwA)
                    · exact absurd (hB2_sub (hB0'_B2 hb2)) (Finset.disjoint_left.mp hdisjAB0 hwA)
                    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwA, hwp⟩, hRxw⟩)
                have h1' := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
                have h2' := hX1_A_R x (hX1'_sub hx)
                have h3' : ({a1, a2, a3} : Finset (Fin N)).card ≤ 3 :=
                  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)
                omega
            exact hop_path_list_with_univ ((hdisj_SX1.mono hAS hX1'_sub).symm.mono_right Finset.sdiff_subset)
              (Finset.mem_insert_self _ _) (fun w hw => hz0_A w (Finset.mem_sdiff.mp hw).1)
              hdegA' (by omega) (by rw [hX1'_card, hAcard]; exact hu3a) (by dsimp only [A'] at hA'_le; rw [hAcard] at hA'_le ⊢; dsimp only [lA1]; omega)
              hx1 hx2 hx12
          exact glue_two_hops hnoR (by omega) (by omega) (hdisj_X12.mono hX1'_sub hX2'_sub) hdisjAB0
            (hdisj_SX1.mono hAS hX1'_sub).symm (hdisj_SX1.mono hB0S hX1'_sub).symm
            (hdisj_SX2.mono hAS hX2'_sub).symm (hdisj_SX2.mono hB0S hX2'_sub).symm
            hp1_nd hp2_nd hp_disj
            (List.IsChain.cons_cons h1 (List.IsChain.cons_cons h2 (List.IsChain.cons_cons h3 (List.IsChain.cons_cons (hcross a2 ha2 b1 hb1) (List.IsChain.singleton b1)))))
            (List.IsChain.cons_cons (hcross a3 ha3 b2 hb2).symm (List.IsChain.singleton a3))
            (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            (fun z hz => by
              have hzS : z ∈ S := by simp only [p1, List.mem_cons, List.mem_nil_iff, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl
                                     exact hAS (hA2_sub (hA0_A2 ha1)); exact hv1S; exact hv2S; exact hAS (hA2_sub (hA0_A2 ha2)); exact hB0S (hB2_sub (hB0'_B2 hb1))
              exact ⟨Finset.disjoint_left.mp (hdisj_SX1.mono_right hX1'_sub) hzS, Finset.disjoint_left.mp (hdisj_SX2.mono_right hX2'_sub) hzS⟩)
            (fun z hz => by
              have hzS : z ∈ S := by simp only [p2, List.mem_cons, List.mem_nil_iff, or_false] at hz; rcases hz with rfl | rfl
                                     exact hB0S (hB2_sub (hB0'_B2 hb2)); exact hAS (hA2_sub (hA0_A2 ha3))
              exact ⟨Finset.disjoint_left.mp (hdisj_SX1.mono_right hX1'_sub) hzS, Finset.disjoint_left.mp (hdisj_SX2.mono_right hX2'_sub) hzS⟩)
            (by dsimp only [p1, p2]; simp only [List.length_cons, List.length_nil]; rw [hX1'_card, hX2'_card]; omega)
            (Finset.mem_filter.mp (hA0_A2 ha1)).2.1 (Finset.mem_filter.mp (hA0_A2 ha3)).2.1
            (Finset.mem_filter.mp (hB0'_B2 hb1)).2.2 (Finset.mem_filter.mp (hB0'_B2 hb2)).2.2
            hhop_A_spec
            (hop_oracle_std (hdisj_SX2.mono hB0S hX2'_sub).symm (by omega) (by omega) hBi
              (fun y hy => hX2_B_R y (hX2'_sub hy)) (by rw [hX2'_card, hB0card]; exact h11_b2)))
    exact ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7.symm⟩
  · -- Case 2: `C1 := R, C2 := B` (`A0 × B0'` is `100%` Blue, `A0` & `B0'` are Red cliques!)
    have hno_Rm2 : ∀ a1 ∈ A2, ∀ a2 ∈ A2, ∀ b1 ∈ B2, ∀ b2 ∈ B2, a1 ≠ a2 → b1 ≠ b2 → R.Adj a1 b1 → R.Adj a2 b2 → False := by
      push Not at hno_Bm2
      obtain ⟨c1, hc1, c2, hc2, d1, hd1, d2, hd2, hc12, hd12, hB1, hB2⟩ := hno_Bm2
      intro a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha12 hb12 hR1 hR2
      exact hno_both_m2 ⟨⟨a1, ha1, a2, ha2, b1, hb1, b2, hb2, ha12, hb12, hR1, hR2⟩,
                         ⟨c1, hc1, c2, hc2, d1, hd1, d2, hd2, hc12, hd12, hB1, hB2.1⟩⟩
    obtain ⟨v0, hv0_noR, _⟩ := star_center_of_no_matching' (hdisjAB0.mono hA2_sub hB2_sub) hno_Rm2
    let A0 := A2.erase v0; let B0' := B2.erase v0
    have hA0_ge4 : 4 ≤ A0.card := by dsimp only [A0]; have := Finset.pred_card_le_card_erase (a := v0) (s := A2); omega
    have hB0'_ge3 : 3 ≤ B0'.card := by dsimp only [B0']; have := Finset.pred_card_le_card_erase (a := v0) (s := B2); omega
    have hA0_A2 : A0 ⊆ A2 := Finset.erase_subset _ _
    have hB0'_B2 : B0' ⊆ B2 := Finset.erase_subset _ _
    have hcross : ∀ a ∈ A0, ∀ b ∈ B0', B.Adj a b := fun a ha b hb =>
      (hS_cov a (hAS (hA2_sub (hA0_A2 ha))) b (hB0S (hB2_sub (hB0'_B2 hb)))
        (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha)) (h ▸ hB2_sub (hB0'_B2 hb)))).resolve_left (hv0_noR a ha b hb)
    have hA0_cl : ∀ u ∈ A0, ∀ v ∈ A0, u ≠ v → R.Adj u v := fun u hu v hv huv =>
      (hS_cov u (hAS (hA2_sub (hA0_A2 hu))) v (hAS (hA2_sub (hA0_A2 hv))) huv).resolve_right (fun hB => by
        obtain ⟨a3, ha3⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩), Finset.card_erase_of_mem hu]; omega :
          0 < ((A0.erase u).erase v).card)
        obtain ⟨b1, hb1, b2, hb2, hb12⟩ := exists_two_mem (by omega : 2 ≤ B0'.card)
        exact hkill_B12 u (hA0_A2 hu) a3 (hA0_A2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha3)))
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha3)).1.symm b1 (hB0'_B2 hb1) b2 (hB0'_B2 hb2) hb12
          v (hAS (hA2_sub (hA0_A2 hv))) huv.symm (Finset.mem_erase.mp ha3).1.symm
          (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 hv)) (h ▸ hB2_sub (hB0'_B2 hb1)))
          (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 hv)) (h ▸ hB2_sub (hB0'_B2 hb2)))
          hB (hcross v hv b1 hb1) (hcross a3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha3)) b2 hb2).symm)
    have hB0'_cl : ∀ u ∈ B0', ∀ v ∈ B0', u ≠ v → R.Adj u v := fun u hu v hv huv =>
      (hS_cov u (hB0S (hB2_sub (hB0'_B2 hu))) v (hB0S (hB2_sub (hB0'_B2 hv))) huv).resolve_right (fun hB => by
        obtain ⟨b3, hb3⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩), Finset.card_erase_of_mem hu]; omega :
          0 < ((B0'.erase u).erase v).card)
        obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_two_mem (by omega : 2 ≤ A0.card)
        exact hkill_B12 a1 (hA0_A2 ha1) a2 (hA0_A2 ha2) ha12 v (hB0'_B2 hv)
          b3 (hB0'_B2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3))) (Finset.mem_erase.mp hb3).1.symm
          u (hB0S (hB2_sub (hB0'_B2 hu)))
          (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha1)) (h ▸ hB2_sub (hB0'_B2 hu)))
          (fun h => Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha2)) (h ▸ hB2_sub (hB0'_B2 hu)))
          huv (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb3)).1.symm
          (hcross a1 ha1 u hu) hB (hcross a2 ha2 b3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3))).symm)
    exact split_close_ordered hnoR hnoB hS_cov hS38
      (hA0_A2.trans hA2_sub) (hB0'_B2.trans hB2_sub) hAS hB0S hdisjAB0 hA0_ge4 hB0'_ge3 hA0_cl hB0'_cl hcross
      -- `hno_C2_12` (Blue, 12-hop):
      (fun a1 ha1 a2 ha2 ha12 b1 hb1 b2 hb2 hb12 w hwS hwnA hwnB h1 h2 =>
        hkill_B12 a1 (hA0_A2 ha1) a2 (hA0_A2 ha2) ha12 b1 (hB0'_B2 hb1) b2 (hB0'_B2 hb2) hb12
          w hwS (fun h => hwnA (h ▸ ha1)) (fun h => hwnA (h ▸ ha2)) (fun h => hwnB (h ▸ hb1)) (fun h => hwnB (h ▸ hb2))
          h1 h2 (hcross a2 ha2 b2 hb2).symm)
      -- `hno_C1_11` (Red, 11-hop, `p1 = [a1, w1, b1, b3]`, `p2 = [b2, w2, a2]`, `|A ∩ ex| <= 4`!):
      (fun a1 ha1 a2 ha2 ha12 b1 hb1 b2 hb2 b3 hb3 hb12 hb13 hb23 w1 hw1S w2 hw2S hw12 hw1nA hw1nB hw2nA hw2nB h1 h2 h3 h4 => by
        let p1 := [a1, w1, b1, b3]; let p2 := [b2, w2, a2]
        have hAB : ∀ a ∈ A0, ∀ b ∈ B0', a ≠ b := fun a ha b hb h =>
          Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha)) (h ▸ hB2_sub (hB0'_B2 hb))
        have hp1_nd : p1.Nodup := by
          simp only [p1, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨fun h => hw1nA (h ▸ ha1), hAB a1 ha1 b1 hb1, hAB a1 ha1 b3 hb3⟩,
                 ⟨fun h => hw1nB (h ▸ hb1), fun h => hw1nB (h ▸ hb3)⟩, hb13⟩
        have hp2_nd : p2.Nodup := by
          simp only [p2, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨fun h => hw2nB (h ▸ hb2), (hAB a2 ha2 b2 hb2).symm⟩, fun h => hw2nA (h ▸ ha2)⟩
        have hp_disj : ∀ z ∈ p1, z ∉ p2 := fun z hz1 hz2 => by
          simp only [p1, p2, List.mem_cons, List.mem_nil_iff, or_false] at hz1 hz2
          rcases hz1 with rfl | rfl | rfl | rfl <;> rcases hz2 with h' | h' | h'
          · exact hAB z ha1 b2 hb2 h'
          · exact hw2nA (h' ▸ ha1)
          · exact ha12 h'
          · exact hw1nB (h' ▸ hb2)
          · exact hw12 h'
          · exact hw1nA (h' ▸ ha2)
          · exact hb12 h'
          · exact hw2nB (h' ▸ hb1)
          · exact (hAB a2 ha2 z hb1).symm h'
          · exact hb23 h'.symm
          · exact hw2nB (h' ▸ hb3)
          · exact (hAB a2 ha2 z hb3).symm h'
        have hAi : (A ∩ (p1 ++ p2).toFinset).card ≤ 4 := by
          have hsub : A ∩ (p1 ++ p2).toFinset ⊆ {a1, w1, w2, a2} := fun z hz => by
            have hzA := (Finset.mem_inter.mp hz).1; have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
            simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
            rcases hzp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact absurd (hB2_sub (hB0'_B2 hb1)) (Finset.disjoint_left.mp hdisjAB0 hzA)
            · exact absurd (hB2_sub (hB0'_B2 hb3)) (Finset.disjoint_left.mp hdisjAB0 hzA)
            · exact absurd (hB2_sub (hB0'_B2 hb2)) (Finset.disjoint_left.mp hdisjAB0 hzA)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)) _))
        have hBi : (B0 ∩ (p1 ++ p2).toFinset).card ≤ 5 := by
          have hsub : B0 ∩ (p1 ++ p2).toFinset ⊆ {w1, b1, b3, b2, w2} := fun z hz => by
            have hzB := (Finset.mem_inter.mp hz).1; have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
            simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
            rcases hzp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha1)))
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
            · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha2)))
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)) _)) _))
        exact hkill_R11_std p1 p2 hp1_nd hp2_nd hp_disj
          (List.IsChain.cons_cons h1 (List.IsChain.cons_cons h2 (List.IsChain.cons_cons (hB0'_cl b1 hb1 b3 hb3 hb13) (List.IsChain.singleton b3))))
          (List.IsChain.cons_cons h3 (List.IsChain.cons_cons h4 (List.IsChain.singleton a2)))
          (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          (fun z hz => by simp only [p1, List.mem_cons, List.mem_nil_iff, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl
                          exact hAS (hA2_sub (hA0_A2 ha1)); exact hw1S; exact hB0S (hB2_sub (hB0'_B2 hb1)); exact hB0S (hB2_sub (hB0'_B2 hb3)))
          (fun z hz => by simp only [p2, List.mem_cons, List.mem_nil_iff, or_false] at hz; rcases hz with rfl | rfl | rfl
                          exact hB0S (hB2_sub (hB0'_B2 hb2)); exact hw2S; exact hAS (hA2_sub (hA0_A2 ha2)))
          rfl (hA0_A2 ha1) (hA0_A2 ha2) (hB0'_B2 hb3) (hB0'_B2 hb2) hAi hBi)
      -- `hno_C2_VA` (Blue, 11-hop, `p1 = [a1, b1, u1, u2, b2]`, `p2 = [b3, a2]`):
      (fun a1 ha1 a2 ha2 ha12 b1 hb1 b2 hb2 b3 hb3 hb12 hb13 hb23 u1 hu1S u2 hu2S hu12 hu1nA hu1nB hu2nA hu2nB h1 h2 h3 => by
        let p1 := [a1, b1, u1, u2, b2]; let p2 := [b3, a2]
        have hAB : ∀ a ∈ A0, ∀ b ∈ B0', a ≠ b := fun a ha b hb h =>
          Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha)) (h ▸ hB2_sub (hB0'_B2 hb))
        have hp1_nd : p1.Nodup := by
          simp only [p1, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hAB a1 ha1 b1 hb1, fun h => hu1nA (h ▸ ha1), fun h => hu2nA (h ▸ ha1), hAB a1 ha1 b2 hb2⟩,
                 ⟨fun h => hu1nB (h ▸ hb1), fun h => hu2nB (h ▸ hb1), hb12⟩,
                 ⟨hu12, fun h => hu1nB (h ▸ hb2)⟩, fun h => hu2nB (h ▸ hb2)⟩
        have hp2_nd : p2.Nodup := List.nodup_cons.mpr ⟨fun h => (hAB a2 ha2 b3 hb3).symm (List.mem_singleton.mp h), List.nodup_singleton _⟩
        have hp_disj : ∀ z ∈ p1, z ∉ p2 := fun z hz1 hz2 => by
          simp only [p1, p2, List.mem_cons, List.mem_nil_iff, or_false] at hz1 hz2
          rcases hz1 with rfl | rfl | rfl | rfl | rfl <;> rcases hz2 with h' | h'
          · exact hAB z ha1 b3 hb3 h'
          · exact ha12 h'
          · exact hb13 h'
          · exact (hAB a2 ha2 z hb1).symm h'
          · exact hu1nB (h' ▸ hb3)
          · exact hu1nA (h' ▸ ha2)
          · exact hu2nB (h' ▸ hb3)
          · exact hu2nA (h' ▸ ha2)
          · exact hb23 h'
          · exact (hAB a2 ha2 z hb2).symm h'
        have hAi : (A ∩ (p1 ++ p2).toFinset).card ≤ 5 := by
          have hsub : A ∩ (p1 ++ p2).toFinset ⊆ {a1, u1, u2, a2} := fun z hz => by
            have hzA := (Finset.mem_inter.mp hz).1; have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
            simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
            rcases hzp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact absurd (hB2_sub (hB0'_B2 hb1)) (Finset.disjoint_left.mp hdisjAB0 hzA)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact absurd (hB2_sub (hB0'_B2 hb2)) (Finset.disjoint_left.mp hdisjAB0 hzA)
            · exact absurd (hB2_sub (hB0'_B2 hb3)) (Finset.disjoint_left.mp hdisjAB0 hzA)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          exact ((Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)) _))).trans (by omega)
        have hBi : (B0 ∩ (p1 ++ p2).toFinset).card ≤ 5 := by
          have hsub : B0 ∩ (p1 ++ p2).toFinset ⊆ {b1, u1, u2, b2, b3} := fun z hz => by
            have hzB := (Finset.mem_inter.mp hz).1; have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
            simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
            rcases hzp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha1)))
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
            · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha2)))
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)) _)) _))
        exact hkill_B11_std p1 p2 hp1_nd hp2_nd hp_disj
          (List.IsChain.cons_cons (hcross a1 ha1 b1 hb1) (List.IsChain.cons_cons h1 (List.IsChain.cons_cons h2 (List.IsChain.cons_cons h3 (List.IsChain.singleton b2)))))
          (List.IsChain.cons_cons (hcross a2 ha2 b3 hb3).symm (List.IsChain.singleton a2))
          (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          (fun z hz => by simp only [p1, List.mem_cons, List.mem_nil_iff, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl
                          exact hAS (hA2_sub (hA0_A2 ha1)); exact hB0S (hB2_sub (hB0'_B2 hb1)); exact hu1S; exact hu2S; exact hB0S (hB2_sub (hB0'_B2 hb2)))
          (fun z hz => by simp only [p2, List.mem_cons, List.mem_nil_iff, or_false] at hz; rcases hz with rfl | rfl
                          exact hB0S (hB2_sub (hB0'_B2 hb3)); exact hAS (hA2_sub (hA0_A2 ha2)))
          rfl (hA0_A2 ha1) (hA0_A2 ha2) (hB0'_B2 hb2) (hB0'_B2 hb3) hAi hBi)
      -- `hno_C2_VB` (Blue, 11-hop, `subA = 5` directly!):
      (fun a1 ha1 a2 ha2 a3 ha3 ha12 ha13 ha23 b1 hb1 b2 hb2 hb12 v1 hv1S v2 hv2S hv12 hv1nA hv1nB hv2nA hv2nB h1 h2 h3 => by
        let p1 := [a1, v1, v2, a2, b1]; let p2 := [b2, a3]
        have hAB : ∀ a ∈ A0, ∀ b ∈ B0', a ≠ b := fun a ha b hb h =>
          Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha)) (h ▸ hB2_sub (hB0'_B2 hb))
        have hp1_nd : p1.Nodup := by
          simp only [p1, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨fun h => hv1nA (h ▸ ha1), fun h => hv2nA (h ▸ ha1), ha12, hAB a1 ha1 b1 hb1⟩,
                 ⟨hv12, fun h => hv1nA (h ▸ ha2), fun h => hv1nB (h ▸ hb1)⟩,
                 ⟨fun h => hv2nA (h ▸ ha2), fun h => hv2nB (h ▸ hb1)⟩, hAB a2 ha2 b1 hb1⟩
        have hp2_nd : p2.Nodup := List.nodup_cons.mpr ⟨fun h => (hAB a3 ha3 b2 hb2).symm (List.mem_singleton.mp h), List.nodup_singleton _⟩
        have hp_disj : ∀ z ∈ p1, z ∉ p2 := fun z hz1 hz2 => by
          simp only [p1, p2, List.mem_cons, List.mem_nil_iff, or_false] at hz1 hz2
          rcases hz1 with rfl | rfl | rfl | rfl | rfl <;> rcases hz2 with h' | h'
          · exact hAB z ha1 b2 hb2 h'
          · exact ha13 h'
          · exact hv1nB (h' ▸ hb2)
          · exact hv1nA (h' ▸ ha3)
          · exact hv2nB (h' ▸ hb2)
          · exact hv2nA (h' ▸ ha3)
          · exact hAB z ha2 b2 hb2 h'
          · exact ha23 h'
          · exact hb12 h'
          · exact (hAB a3 ha3 z hb1).symm h'
        have hAi : (A ∩ (p1 ++ p2).toFinset).card ≤ 5 := by
          have hsub : A ∩ (p1 ++ p2).toFinset ⊆ {a1, v1, v2, a2, a3} := fun z hz => by
            have hzA := (Finset.mem_inter.mp hz).1; have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
            simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
            rcases hzp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            · exact absurd (hB2_sub (hB0'_B2 hb1)) (Finset.disjoint_left.mp hdisjAB0 hzA)
            · exact absurd (hB2_sub (hB0'_B2 hb2)) (Finset.disjoint_left.mp hdisjAB0 hzA)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)) _)) _))
        have hBi : (B0 ∩ (p1 ++ p2).toFinset).card ≤ 5 := by
          have hsub : B0 ∩ (p1 ++ p2).toFinset ⊆ {v1, v2, b1, b2} := fun z hz => by
            have hzB := (Finset.mem_inter.mp hz).1; have hzp := List.mem_toFinset.mp (Finset.mem_inter.mp hz).2
            simp only [p1, p2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hzp
            rcases hzp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha1)))
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha2)))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            · exact absurd hzB (Finset.disjoint_left.mp hdisjAB0 (hA2_sub (hA0_A2 ha3)))
          exact ((Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)) _))).trans (by omega)
        exact hkill_B11_std p1 p2 hp1_nd hp2_nd hp_disj
          (List.IsChain.cons_cons h1 (List.IsChain.cons_cons h2 (List.IsChain.cons_cons h3 (List.IsChain.cons_cons (hcross a2 ha2 b1 hb1) (List.IsChain.singleton b1)))))
          (List.IsChain.cons_cons (hcross a3 ha3 b2 hb2).symm (List.IsChain.singleton a3))
          (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          (fun z hz => by simp only [p1, List.mem_cons, List.mem_nil_iff, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl
                          exact hAS (hA2_sub (hA0_A2 ha1)); exact hv1S; exact hv2S; exact hAS (hA2_sub (hA0_A2 ha2)); exact hB0S (hB2_sub (hB0'_B2 hb1)))
          (fun z hz => by simp only [p2, List.mem_cons, List.mem_nil_iff, or_false] at hz; rcases hz with rfl | rfl
                          exact hB0S (hB2_sub (hB0'_B2 hb2)); exact hAS (hA2_sub (hA0_A2 ha3)))
          rfl (hA0_A2 ha1) (hA0_A2 ha3) (hB0'_B2 hb1) (hB0'_B2 hb2) hAi hBi)

end Thm22aSplit

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 :=
  Thm22aSplit.subcase_2a_h2_main
