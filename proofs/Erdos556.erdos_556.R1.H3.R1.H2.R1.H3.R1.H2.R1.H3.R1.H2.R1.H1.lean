import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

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

/- === Bundled from Thm2_2b_Core.lean === -/

namespace Thm22bCore

open SimpleGraph Finset Thm2Common HopSpanning Thm2Thm41A
open scoped Classical

/- ### Part 2: Subcase 2b (`subcase_2b_i` + `subcase_2b_ii`) -/

/-- Helper: given `Xsub` (`1 <= |Xsub|`), `Wsub`, `x_start, x_end ∈ Xsub` (`x_start ≠ x_end` if `2 <= |Xsub|`),
return an `Xsub`-spanning `G`-path of length `2 * Xsub.card - 1` inside `Xsub ∪ Wsub`! -/
private lemma path_or_single {N : ℕ} {G : SimpleGraph (Fin N)}
    {Xsub Wsub : Finset (Fin N)} (hdisj : Disjoint Xsub Wsub)
    {x_start x_end : Fin N} (hs : x_start ∈ Xsub) (he : x_end ∈ Xsub)
    (h1_eq : Xsub.card = 1 → x_start = x_end)
    (h2_ne : 2 ≤ Xsub.card → x_start ≠ x_end)
    {d : ℕ} (hdeg : 2 ≤ Xsub.card → ∀ x ∈ Xsub, d ≤ (Wsub.filter (G.Adj x)).card)
    (hhop : 2 ≤ Xsub.card →
      (Xsub.card = 2 ∧ Wsub.card + 1 ≤ 2 * d) ∨
      (3 ≤ Xsub.card ∧ Wsub.card + 2 ≤ 2 * d ∧
        Wsub.card + 2 + (Xsub.card - 1) * Xsub.card < (Xsub.card - 1) * (d + 2) + Xsub.card)) :
    ∃ l : List (Fin N), l.length = 2 * Xsub.card - 1 ∧ l.Nodup ∧
      (∀ v ∈ l, v ∈ Xsub ∪ Wsub) ∧ l.IsChain G.Adj ∧
      ∃ hne : l ≠ [], l.head hne = x_start ∧ l.getLast hne = x_end := by
  by_cases h1 : Xsub.card = 1
  · exact ⟨[x_start], by simp [h1], List.nodup_singleton x_start, fun v hv => (List.mem_singleton.mp hv) ▸ Finset.mem_union_left _ hs,
      List.IsChain.singleton x_start, List.cons_ne_nil _ _, rfl, by simp [h1_eq h1]⟩
  · have h2 : 2 ≤ Xsub.card := by have := Finset.card_pos.mpr ⟨x_start, hs⟩; omega
    exact hop_path_list hdisj (hdeg h2) (hhop h2) hs he (h2_ne h2)

/-- Close `K[S]` into 1-cleanly bipartite-structured from complete monochromatic `A0 × B0` (Blue),
either directly via `lemma_2_2` (when `k + 1 <= A0.card`) or via `padded_lemma_2_2` (with `P` containing `z0`)! -/
lemma close_monochromatic_bip {N k : ℕ} (hk4 : 4 ≤ k)
    {R B : SimpleGraph (Fin N)}
    (hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R)) (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B))
    {S A0 B0 : Finset (Fin N)}
    (hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (hdisjRB : ∀ u v, ¬ (R.Adj u v ∧ B.Adj u v))
    (hS_ge : 2 * k + 3 ≤ S.card)
    (hA0S : A0 ⊆ S) (hB0S : B0 ⊆ S) (hdisj0 : Disjoint A0 B0)
    (hB0_k1 : k + 1 ≤ B0.card) (hA0_ge3 : 3 ≤ A0.card) (hAB_sum : 2 * k - 1 ≤ A0.card + B0.card)
    (hAB_blue : ∀ a ∈ A0, ∀ b ∈ B0, B.Adj a b)
    (hpad : A0.card ≤ k → ∃ P : Finset (Fin N), Disjoint P S ∧ P.card = k + 1 - A0.card ∧
      (∀ x ∈ P, P.card + 3 ≤ (B0.filter (B.Adj x)).card) ∧
      ((∀ x ∈ P, ∀ y ∈ P, x ≠ y → P.card + 2 ≤ (B0.filter (fun b => B.Adj x b ∧ B.Adj y b)).card) ∨
       (P.card ≤ 3 ∧ ∃ z0 ∈ P, ∀ x ∈ P, x ≠ z0 → P.card + 2 ≤ (B0.filter (fun b => B.Adj z0 b ∧ B.Adj x b)).card))) :
    ∃ V1 V2 : Finset (Fin N),
      V1 ⊆ S ∧ V2 ⊆ S ∧ Disjoint V1 V2 ∧
      S.card ≤ V1.card + V2.card + 2 ∧
      V1.card ≤ 2 * k ∧ V2.card ≤ 2 * k ∧
      (((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v) ∧
        (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v) ∧
        (∀ u ∈ V1, ∀ v ∈ V2, R.Adj u v)) ∨
       ((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → R.Adj u v) ∧
        (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → R.Adj u v) ∧
        (∀ u ∈ V1, ∀ v ∈ V2, B.Adj u v))) := by
  by_cases hA_k1 : k + 1 ≤ A0.card
  · -- Straight `lemma_2_2` (with `R` and `B` swapped since `A0 × B0` is Blue)!
    have hA0_R : ∀ u ∈ A0, ∀ v ∈ A0, u ≠ v → R.Adj u v := fun u hu v hv huv =>
      (hS_cov u (hA0S hu) v (hA0S hv) huv).resolve_right (fun hBuv => by
        obtain ⟨b1, hb1, b2, hb2, hb12⟩ := exists_two_mem (by omega : 2 ≤ B0.card)
        have hsub : ({u, v} : Finset (Fin N)) ⊆ A0 := Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
        exact hnoB (bip_edge_cycle (by omega) hdisj0 hAB_blue huv
          (fun h => Finset.disjoint_left.mp hdisj0 hu h) (fun h => Finset.disjoint_left.mp hdisj0 hv h)
          hb1 hb2 hb12 hBuv (hAB_blue u hu b1 hb1) (hAB_blue v hv b2 hb2)
          (by rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair huv]; omega) (by omega)))
    have hB0_R : ∀ u ∈ B0, ∀ v ∈ B0, u ≠ v → R.Adj u v := fun u hu v hv huv =>
      (hS_cov u (hB0S hu) v (hB0S hv) huv).resolve_right (fun hBuv => by
        obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_two_mem (by omega : 2 ≤ A0.card)
        have hsub : ({u, v} : Finset (Fin N)) ⊆ B0 := Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
        exact hnoB (bip_edge_cycle (by omega) hdisj0.symm (fun b hb a ha => (hAB_blue a ha b hb).symm) huv
          (fun h => Finset.disjoint_left.mp hdisj0 h hu) (fun h => Finset.disjoint_left.mp hdisj0 h hv)
          ha1 ha2 ha12 hBuv (hAB_blue a1 ha1 u hu).symm (hAB_blue a2 ha2 v hv).symm
          (by rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair huv]; omega) (by omega)))
    obtain ⟨c0, hc0, V1, V2, hd12, hun12, hV1k, hV2k, hV1R, hV2R, h12B⟩ :=
      lemma_2_2 (R := B) (B := R) (by omega) hA0S hB0S hdisj0 hA_k1 (by omega)
        (fun u hu v hv hne => (hS_cov u hu v hv hne).symm) (fun u _ v _ ⟨h1, h2⟩ => hdisjRB u v ⟨h2, h1⟩)
        hnoB hnoR hA0_R hB0_R hAB_blue (by omega)
    have hV1S : V1 ⊆ S := fun x hx => Finset.mem_of_mem_erase (hun12 ▸ Finset.mem_union_left _ hx)
    have hV2S : V2 ⊆ S := fun x hx => Finset.mem_of_mem_erase (hun12 ▸ Finset.mem_union_right _ hx)
    have hsum12 : S.card ≤ V1.card + V2.card + 2 := by
      have h1 := Finset.card_union_of_disjoint hd12
      rw [hun12, Finset.card_erase_of_mem hc0] at h1; omega
    exact ⟨V1, V2, hV1S, hV2S, hd12, hsum12, hV1k, hV2k, Or.inr ⟨hV1R, hV2R, h12B⟩⟩
  · push Not at hA_k1
    obtain ⟨P, hPdisj, hPcard, hPdeg, hPcomm⟩ := hpad (by omega)
    have hsum : 2 * k - 1 ≤ A0.card + B0.card ∨
        ∃ Acl Bcl : Finset (Fin N), Disjoint Acl Bcl ∧ A0 ⊆ Acl ∧ B0 ⊆ Bcl ∧
          Disjoint (Acl \ A0) (S \ (A0 ∪ B0)) ∧ Disjoint (Bcl \ B0) (S \ (A0 ∪ B0)) ∧
          2 * k - 1 ≤ Acl.card + Bcl.card ∧
          (∀ u ∈ Acl, ∀ v ∈ Acl, u ≠ v → R.Adj u v) ∧ (∀ u ∈ Bcl, ∀ v ∈ Bcl, u ≠ v → R.Adj u v) := by
      -- Note: when `A0.card + B0.card >= 2*k - 1`, `Or.inl`! Wait: check if `A0.card + B0.card >= 2*k - 1` ALWAYS holds in 2b!
      -- In 2b: `B0.card >= k + 1` and `A0.card >= k - 2`, so `A0.card + B0.card >= 2*k - 1` ALWAYS!!
      exact Or.inl (by omega)
    obtain ⟨V1, V2, hV1S, hV2S, hd12, hsum12, hV1k, hV2k, hV1R, hV2R, h12B⟩ :=
      padded_lemma_2_2 hk4 hnoR hnoB hS_cov hdisjRB hS_ge hA0S hB0S hdisj0
        (Finset.Subset.refl _) (Finset.Subset.refl _) (by simp) hsum hA0_ge3 (by omega) (by omega)
        hAB_blue (Or.inl ⟨rfl, hB0_k1⟩) (Or.inl rfl) hPdisj hPcard hPdeg hPcomm
    exact ⟨V1, V2, hV1S, hV2S, hd12, by simp at hsum12; omega, hV1k, hV2k, Or.inr ⟨hV1R, hV2R, h12B⟩⟩

set_option maxHeartbeats 800000 in
/-- Subcase 2b(i) (generic colour `C1`, complementary `C2` — call with `(R, B)` for `z ∈ M_R` and `(B, R)` for `z ∈ M_B`!):
given one bridge `z ∈ M \ (X1 ∪ X2)` and `X1, X2 ⊆ M` (`Disjoint X1 X2`, `|X1| + |X2| = k - 1`, `|X1| >= 1, |X2| >= 1`),
proves `A'' × B''` has ZERO `C1`-edges (hence is `100%` `C2`)! -/
lemma subcase_2b_i_cross {N k : ℕ} (hk4 : 4 ≤ k)
    {C1 C2 : SimpleGraph (Fin N)}
    (hnoC1 : ¬ (cycleGraph (2 * k + 1) ⊑ C1))
    {S A Bset X1 X2 : Finset (Fin N)}
    (hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C1.Adj u v ∨ C2.Adj u v)
    (hAS : A ⊆ S) (hBS : Bset ⊆ S) (hdisjAB : Disjoint A Bset)
    (hdisjSX1 : Disjoint S X1) (hdisjSX2 : Disjoint S X2) (hdisjX12 : Disjoint X1 X2)
    {z x_mid x_first y_mid y_last : Fin N}
    (hzS : z ∉ S) (hzX1 : z ∉ X1) (hzX2 : z ∉ X2)
    (hx_mid : x_mid ∈ X1) (hx_first : x_first ∈ X1)
    (hx1_eq : X1.card = 1 → x_first = x_mid) (hx2_ne : 2 ≤ X1.card → x_first ≠ x_mid)
    (hy_mid : y_mid ∈ X2) (hy_last : y_last ∈ X2)
    (hy1_eq : X2.card = 1 → y_mid = y_last) (hy2_ne : 2 ≤ X2.card → y_mid ≠ y_last)
    (hsumX : X1.card + X2.card = k - 1)
    -- Common bridge neighbours of `z` with `x_mid` in `A` (`>= 2`) and `y_mid` in `Bset` (`>= 2`)!
    (hzA_comm : 2 ≤ (A.filter (fun a => C1.Adj z a ∧ C1.Adj x_mid a)).card)
    (hzB_comm : 2 ≤ (Bset.filter (fun b => C1.Adj z b ∧ C1.Adj y_mid b)).card)
    -- Hopping on `A \ {u, a*}` (size `|A| - 2`) and `Bset \ {v, b*}` (size `|Bset| - 2`)!
    {dA dB : ℕ}
    (hdegA : 2 ≤ X1.card → ∀ x ∈ X1, dA + 2 ≤ (A.filter (C1.Adj x)).card)
    (hdegB : 2 ≤ X2.card → ∀ y ∈ X2, dB + 2 ≤ (Bset.filter (C1.Adj y)).card)
    (hhopA : 2 ≤ X1.card →
      (X1.card = 2 ∧ (A.card - 2) + 1 ≤ 2 * dA) ∨
      (3 ≤ X1.card ∧ (A.card - 2) + 2 ≤ 2 * dA ∧
        (A.card - 2) + 2 + (X1.card - 1) * X1.card < (X1.card - 1) * (dA + 2) + X1.card))
    (hhopB : 2 ≤ X2.card →
      (X2.card = 2 ∧ (Bset.card - 2) + 1 ≤ 2 * dB) ∨
      (3 ≤ X2.card ∧ (Bset.card - 2) + 2 ≤ 2 * dB ∧
        (Bset.card - 2) + 2 + (X2.card - 1) * X2.card < (X2.card - 1) * (dB + 2) + X2.card)) :
    ∀ u ∈ A.filter (C1.Adj x_first), ∀ v ∈ Bset.filter (C1.Adj y_last), C2.Adj u v := by
  intro u hu v hv
  have huA : u ∈ A := (Finset.mem_filter.mp hu).1
  have hux : C1.Adj x_first u := (Finset.mem_filter.mp hu).2
  have hvB : v ∈ Bset := (Finset.mem_filter.mp hv).1
  have hvy : C1.Adj y_last v := (Finset.mem_filter.mp hv).2
  have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisjAB huA (h ▸ hvB)
  refine (hS_cov u (hAS huA) v (hBS hvB) huv).resolve_left (fun hC1uv => hnoC1 ?_)
  -- Pick `a* ∈ (N(z) ∩ N(x_mid) ∩ A).erase u` and `b* ∈ (N(z) ∩ N(y_mid) ∩ Bset).erase v`!
  obtain ⟨astar, hastar⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (a := u) (s := A.filter (fun a => C1.Adj z a ∧ C1.Adj x_mid a))
    omega : 0 < ((A.filter (fun a => C1.Adj z a ∧ C1.Adj x_mid a)).erase u).card)
  have hau : astar ≠ u := (Finset.mem_erase.mp hastar).1
  have haA : astar ∈ A := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hastar)).1
  have hza : C1.Adj z astar := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hastar)).2.1
  have hxa : C1.Adj x_mid astar := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hastar)).2.2
  obtain ⟨bstar, hbstar⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (a := v) (s := Bset.filter (fun b => C1.Adj z b ∧ C1.Adj y_mid b))
    omega : 0 < ((Bset.filter (fun b => C1.Adj z b ∧ C1.Adj y_mid b)).erase v).card)
  have hbv : bstar ≠ v := (Finset.mem_erase.mp hbstar).1
  have hbB : bstar ∈ Bset := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hbstar)).1
  have hzb : C1.Adj z bstar := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hbstar)).2.1
  have hyb : C1.Adj y_mid bstar := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hbstar)).2.2
  -- Build `l1` (`x_first ~> x_mid` in `X1 ∪ A'`) and `l2` (`y_mid ~> y_last` in `X2 ∪ B'`)!
  let A' := (A.erase u).erase astar
  let B' := (Bset.erase v).erase bstar
  have hA'_card : A'.card = A.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hau, haA⟩), Finset.card_erase_of_mem huA]; omega
  have hB'_card : B'.card = Bset.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbv, hbB⟩), Finset.card_erase_of_mem hvB]; omega
  have hdegA' : 2 ≤ X1.card → ∀ x ∈ X1, dA ≤ (A'.filter (C1.Adj x)).card := fun h2 x hx => by
    have hsub : A.filter (C1.Adj x) ⊆ A'.filter (C1.Adj x) ∪ {u, astar} := by
      intro w hw; by_cases h1 : w = u
      · exact Finset.mem_union_right _ (h1 ▸ Finset.mem_insert_self _ _)
      · by_cases h2w : w = astar
        · exact Finset.mem_union_right _ (h2w ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2w,
            Finset.mem_erase.mpr ⟨h1, (Finset.mem_filter.mp hw).1⟩⟩, (Finset.mem_filter.mp hw).2⟩)
    have h1 := hdegA h2 x hx
    have h2' := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 : ({u, astar} : Finset (Fin N)).card = 2 := Finset.card_pair hau.symm
    omega
  have hdegB' : 2 ≤ X2.card → ∀ y ∈ X2, dB ≤ (B'.filter (C1.Adj y)).card := fun h2 y hy => by
    have hsub : Bset.filter (C1.Adj y) ⊆ B'.filter (C1.Adj y) ∪ {v, bstar} := by
      intro w hw; by_cases h1 : w = v
      · exact Finset.mem_union_right _ (h1 ▸ Finset.mem_insert_self _ _)
      · by_cases h2w : w = bstar
        · exact Finset.mem_union_right _ (h2w ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2w,
            Finset.mem_erase.mpr ⟨h1, (Finset.mem_filter.mp hw).1⟩⟩, (Finset.mem_filter.mp hw).2⟩)
    have h1 := hdegB h2 y hy
    have h2' := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 : ({v, bstar} : Finset (Fin N)).card = 2 := Finset.card_pair hbv.symm
    omega
  obtain ⟨l1, hl1_len, hl1_nd, hl1_sub, hl1_ch, hl1_ne, hl1_hd, hl1_last⟩ :=
    path_or_single (hdisjSX1.symm.mono_right ((Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _)).trans hAS))
      hx_first hx_mid hx1_eq hx2_ne hdegA' (fun h2 => by rw [hA'_card]; exact hhopA h2)
  obtain ⟨l2, hl2_len, hl2_nd, hl2_sub, hl2_ch, hl2_ne, hl2_hd, hl2_last⟩ :=
    path_or_single (hdisjSX2.symm.mono_right ((Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _)).trans hBS))
      hy_mid hy_last hy1_eq hy2_ne hdegB' (fun h2 => by rw [hB'_card]; exact hhopB h2)
  -- Cycle: `[u] ++ l1 ++ [astar, z, bstar] ++ l2 ++ [v]`!
  -- Length: `1 + (2*|X1| - 1) + 3 + (2*|X2| - 1) + 1 = 2*(|X1| + |X2|) + 3 = 2*k + 1`!
  let cyc := [u] ++ l1 ++ [astar, z, bstar] ++ l2 ++ [v]
  have h1S : ∀ w ∈ l1, w ∈ X1 ∨ w ∈ A' := fun w hw => Finset.mem_union.mp (hl1_sub w hw)
  have h2S : ∀ w ∈ l2, w ∈ X2 ∨ w ∈ B' := fun w hw => Finset.mem_union.mp (hl2_sub w hw)
  have hu_not1 : ∀ w ∈ l1, u ≠ w := fun w hw h => by
    subst h; rcases h1S u hw with hX | hA
    · exact Finset.disjoint_left.mp hdisjSX1 (hAS huA) hX
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hA)).1 rfl
  have hmid_nd : ([astar, z, bstar] : List (Fin N)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨fun h => hzS (h ▸ hAS haA), fun h => Finset.disjoint_left.mp hdisjAB haA (h ▸ hbB)⟩,
      fun h => hzS (h ▸ hBS hbB)⟩
  have hmid_disj1 : ∀ w ∈ [u] ++ l1, ∀ y ∈ ([astar, z, bstar] : List (Fin N)), w ≠ y := by
    intro w hw y hy hwy; subst hwy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases List.mem_append.mp hw with hu' | hl1
    · rw [List.mem_singleton.mp hu'] at hy
      rcases hy with h | h | h
      · exact hau h.symm
      · exact hzS (h ▸ hAS huA)
      · exact Finset.disjoint_left.mp hdisjAB huA (h ▸ hbB)
    · rcases h1S w hl1 with hX | hA
      · rcases hy with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hdisjSX1 (hAS haA) hX
        · exact hzX1 hX
        · exact Finset.disjoint_left.mp hdisjSX1 (hBS hbB) hX
      · rcases hy with rfl | rfl | rfl
        · exact (Finset.mem_erase.mp hA).1 rfl
        · exact hzS (hAS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA)))
        · exact Finset.disjoint_left.mp hdisjAB (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA)) hbB
  have hdisj_pref_l2 : ∀ w ∈ [u] ++ l1 ++ [astar, z, bstar], ∀ y ∈ l2, w ≠ y := by
    intro w hw y hy hwy; subst hwy
    rcases h2S w hy with hX2 | hB'
    · rcases List.mem_append.mp hw with h1 | hm
      · rcases List.mem_append.mp h1 with hu' | hl1
        · exact Finset.disjoint_left.mp hdisjSX2 (hAS ((List.mem_singleton.mp hu') ▸ huA)) hX2
        · rcases h1S w hl1 with hX1 | hA'
          · exact Finset.disjoint_left.mp hdisjX12 hX1 hX2
          · exact Finset.disjoint_left.mp hdisjSX2 (hAS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA'))) hX2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hdisjSX2 (hAS haA) hX2
        · exact hzX2 hX2
        · exact Finset.disjoint_left.mp hdisjSX2 (hBS hbB) hX2
    · rcases List.mem_append.mp hw with h1 | hm
      · rcases List.mem_append.mp h1 with hu' | hl1
        · exact Finset.disjoint_left.mp hdisjAB ((List.mem_singleton.mp hu') ▸ huA) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB'))
        · rcases h1S w hl1 with hX1 | hA'
          · exact Finset.disjoint_left.mp hdisjSX1 (hBS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB'))) hX1
          · exact Finset.disjoint_left.mp hdisjAB (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA'))
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB'))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hdisjAB haA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB'))
        · exact hzS (hBS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB')))
        · exact (Finset.mem_erase.mp hB').1 rfl
  have hv_not_pref : ∀ w ∈ [u] ++ l1 ++ [astar, z, bstar] ++ l2, w ≠ v := by
    intro w hw h; subst h
    rcases List.mem_append.mp hw with h1 | hl2
    · rcases List.mem_append.mp h1 with h2 | hm
      · rcases List.mem_append.mp h2 with hu' | hl1
        · exact huv (List.mem_singleton.mp hu').symm
        · rcases h1S w hl1 with hX1 | hA'
          · exact Finset.disjoint_left.mp hdisjSX1 (hBS hvB) hX1
          · exact Finset.disjoint_left.mp hdisjAB (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA')) hvB
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h
        · exact Finset.disjoint_left.mp hdisjAB (h ▸ haA) hvB
        · exact hzS (h ▸ hBS hvB)
        · exact hbv h.symm
    · rcases h2S w hl2 with hX2 | hB'
      · exact Finset.disjoint_left.mp hdisjSX2 (hBS hvB) hX2
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hB')).1 rfl
  have hcyc_nd : cyc.Nodup :=
    List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_singleton u, hl1_nd,
      fun w hw y hy => (List.mem_singleton.mp hw) ▸ hu_not1 y hy⟩, hmid_nd, hmid_disj1⟩, hl2_nd, hdisj_pref_l2⟩,
      List.nodup_singleton v, fun w hw y hy => (List.mem_singleton.mp hy) ▸ hv_not_pref w hw⟩
  have hch1 : ([u] ++ l1).IsChain C1.Adj :=
    isChain_append_of_ne_nil (List.cons_ne_nil _ _) hl1_ne (List.IsChain.singleton u) hl1_ch (by rw [List.getLast_singleton, hl1_hd]; exact hux.symm)
  have hch2 : ([u] ++ l1 ++ [astar, z, bstar]).IsChain C1.Adj :=
    isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hl1_ne) (List.cons_ne_nil _ _) hch1
      (List.IsChain.cons_cons hza.symm (List.IsChain.cons_cons hzb (List.IsChain.singleton bstar)))
      (by rw [List.getLast_append_of_ne_nil _ hl1_ne, hl1_last]; exact hxa)
  have hch3 : ([u] ++ l1 ++ [astar, z, bstar] ++ l2).IsChain C1.Adj :=
    isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hl2_ne hch2 hl2_ch
      (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), hl2_hd]
          simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hyb.symm)
  have hcyc_ch : cyc.IsChain C1.Adj :=
    isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hl2_ne) (List.cons_ne_nil _ _) hch3
      (List.IsChain.singleton v) (by rw [List.getLast_append_of_ne_nil _ hl2_ne, hl2_last]; exact hvy)
  have hX1_pos : 1 ≤ X1.card := Finset.card_pos.mpr ⟨x_mid, hx_mid⟩
  have hX2_pos : 1 ≤ X2.card := Finset.card_pos.mpr ⟨y_mid, hy_mid⟩
  refine cycle_of_list (by omega) cyc (by simp [cyc, hl1_len, hl2_len]; omega) hcyc_nd hcyc_ch ?_
  rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
      List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hl2_ne),
      List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hl1_ne),
      List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
  exact hC1uv.symm

set_option maxHeartbeats 1600000 in
/-- Subcase 2b(ii) (generic colour `C1`, complementary `C2`):
given TWO distinct bridges `z1, z2 ∈ M \ (X1 ∪ X2)` with `>= 3` common `C1`-neighbours in `A` (or symmetrically in `Bset`)
and `|X1| + |X2| = k - 2`, proves `A'' × B''` is `100%` `C2`! -/
lemma subcase_2b_ii_cross_A {N k : ℕ} (hk4 : 4 ≤ k)
    {C1 C2 : SimpleGraph (Fin N)}
    (hnoC1 : ¬ (cycleGraph (2 * k + 1) ⊑ C1))
    {S A Bset X1 X2 : Finset (Fin N)}
    (hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C1.Adj u v ∨ C2.Adj u v)
    (hAS : A ⊆ S) (hBS : Bset ⊆ S) (hdisjAB : Disjoint A Bset)
    (hdisjSX1 : Disjoint S X1) (hdisjSX2 : Disjoint S X2) (hdisjX12 : Disjoint X1 X2)
    {z1 z2 x_mid x_first y_mid y_last : Fin N} (hz12 : z1 ≠ z2)
    (hz1S : z1 ∉ S) (hz2S : z2 ∉ S)
    (hz1X1 : z1 ∉ X1) (hz1X2 : z1 ∉ X2) (hz2X1 : z2 ∉ X1) (hz2X2 : z2 ∉ X2)
    (hx_mid : x_mid ∈ X1) (hx_first : x_first ∈ X1)
    (hx1_eq : X1.card = 1 → x_first = x_mid) (hx2_ne : 2 ≤ X1.card → x_first ≠ x_mid)
    (hy_mid : y_mid ∈ X2) (hy_last : y_last ∈ X2)
    (hy1_eq : X2.card = 1 → y_mid = y_last) (hy2_ne : 2 ≤ X2.card → y_mid ≠ y_last)
    (hsumX : X1.card + X2.card = k - 2)
    (hz1A_comm : 2 ≤ (A.filter (fun a => C1.Adj z1 a ∧ C1.Adj x_mid a)).card)
    (hz12A_comm : 3 ≤ (A.filter (fun a => C1.Adj z1 a ∧ C1.Adj z2 a)).card)
    (hz2B_comm : 2 ≤ (Bset.filter (fun b => C1.Adj z2 b ∧ C1.Adj y_mid b)).card)
    {dA dB : ℕ}
    (hdegA : 2 ≤ X1.card → ∀ x ∈ X1, dA + 3 ≤ (A.filter (C1.Adj x)).card)
    (hdegB : 2 ≤ X2.card → ∀ y ∈ X2, dB + 2 ≤ (Bset.filter (C1.Adj y)).card)
    (hhopA : 2 ≤ X1.card →
      (X1.card = 2 ∧ (A.card - 3) + 1 ≤ 2 * dA) ∨
      (3 ≤ X1.card ∧ (A.card - 3) + 2 ≤ 2 * dA ∧
        (A.card - 3) + 2 + (X1.card - 1) * X1.card < (X1.card - 1) * (dA + 2) + X1.card))
    (hhopB : 2 ≤ X2.card →
      (X2.card = 2 ∧ (Bset.card - 2) + 1 ≤ 2 * dB) ∨
      (3 ≤ X2.card ∧ (Bset.card - 2) + 2 ≤ 2 * dB ∧
        (Bset.card - 2) + 2 + (X2.card - 1) * X2.card < (X2.card - 1) * (dB + 2) + X2.card)) :
    ∀ u ∈ A.filter (C1.Adj x_first), ∀ v ∈ Bset.filter (C1.Adj y_last), C2.Adj u v := by
  intro u hu v hv
  have huA : u ∈ A := (Finset.mem_filter.mp hu).1
  have hux : C1.Adj x_first u := (Finset.mem_filter.mp hu).2
  have hvB : v ∈ Bset := (Finset.mem_filter.mp hv).1
  have hvy : C1.Adj y_last v := (Finset.mem_filter.mp hv).2
  have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisjAB huA (h ▸ hvB)
  refine (hS_cov u (hAS huA) v (hBS hvB) huv).resolve_left (fun hC1uv => hnoC1 ?_)
  obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (a := u) (s := A.filter (fun a => C1.Adj z1 a ∧ C1.Adj x_mid a))
    omega : 0 < ((A.filter (fun a => C1.Adj z1 a ∧ C1.Adj x_mid a)).erase u).card)
  have ha1u : a1 ≠ u := (Finset.mem_erase.mp ha1).1
  have ha1A : a1 ∈ A := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha1)).1
  have hz1a1 : C1.Adj z1 a1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha1)).2.1
  have hxa1 : C1.Adj x_mid a1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha1)).2.2
  obtain ⟨a2, ha2⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (a := a1) (s := (A.filter (fun a => C1.Adj z1 a ∧ C1.Adj z2 a)).erase u)
    have := Finset.pred_card_le_card_erase (a := u) (s := A.filter (fun a => C1.Adj z1 a ∧ C1.Adj z2 a))
    omega : 0 < (((A.filter (fun a => C1.Adj z1 a ∧ C1.Adj z2 a)).erase u).erase a1).card)
  have ha21 : a2 ≠ a1 := (Finset.mem_erase.mp ha2).1
  have ha2u : a2 ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha2)).1
  have ha2A : a2 ∈ A := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha2))).1
  have hz1a2 : C1.Adj z1 a2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha2))).2.1
  have hz2a2 : C1.Adj z2 a2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha2))).2.2
  obtain ⟨bstar, hbstar⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (a := v) (s := Bset.filter (fun b => C1.Adj z2 b ∧ C1.Adj y_mid b))
    omega : 0 < ((Bset.filter (fun b => C1.Adj z2 b ∧ C1.Adj y_mid b)).erase v).card)
  have hbv : bstar ≠ v := (Finset.mem_erase.mp hbstar).1
  have hbB : bstar ∈ Bset := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hbstar)).1
  have hz2b : C1.Adj z2 bstar := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hbstar)).2.1
  have hyb : C1.Adj y_mid bstar := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hbstar)).2.2
  let A' := ((A.erase u).erase a1).erase a2
  let B' := (Bset.erase v).erase bstar
  have hA'_card : A'.card = A.card - 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha21, Finset.mem_erase.mpr ⟨ha2u, ha2A⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha1u, ha1A⟩), Finset.card_erase_of_mem huA]; omega
  have hB'_card : B'.card = Bset.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbv, hbB⟩), Finset.card_erase_of_mem hvB]; omega
  have hdegA' : 2 ≤ X1.card → ∀ x ∈ X1, dA ≤ (A'.filter (C1.Adj x)).card := fun h2 x hx => by
    have hsub : A.filter (C1.Adj x) ⊆ A'.filter (C1.Adj x) ∪ ({u, a1, a2} : Finset (Fin N)) := by
      intro w hw; by_cases h1 : w = u
      · exact Finset.mem_union_right _ (h1 ▸ Finset.mem_insert_self _ _)
      · by_cases h2w : w = a1
        · exact Finset.mem_union_right _ (h2w ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · by_cases h3w : w = a2
          · exact Finset.mem_union_right _ (h3w ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h3w,
              Finset.mem_erase.mpr ⟨h2w, Finset.mem_erase.mpr ⟨h1, (Finset.mem_filter.mp hw).1⟩⟩⟩, (Finset.mem_filter.mp hw).2⟩)
    have h1 := hdegA h2 x hx
    have h2' := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 : ({u, a1, a2} : Finset (Fin N)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_le_two) 1)
    omega
  have hdegB' : 2 ≤ X2.card → ∀ y ∈ X2, dB ≤ (B'.filter (C1.Adj y)).card := fun h2 y hy => by
    have hsub : Bset.filter (C1.Adj y) ⊆ B'.filter (C1.Adj y) ∪ {v, bstar} := by
      intro w hw; by_cases h1 : w = v
      · exact Finset.mem_union_right _ (h1 ▸ Finset.mem_insert_self _ _)
      · by_cases h2w : w = bstar
        · exact Finset.mem_union_right _ (h2w ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2w,
            Finset.mem_erase.mpr ⟨h1, (Finset.mem_filter.mp hw).1⟩⟩, (Finset.mem_filter.mp hw).2⟩)
    have h1 := hdegB h2 y hy
    have h2' := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 : ({v, bstar} : Finset (Fin N)).card = 2 := Finset.card_pair hbv.symm
    omega
  obtain ⟨l1, hl1_len, hl1_nd, hl1_sub, hl1_ch, hl1_ne, hl1_hd, hl1_last⟩ :=
    path_or_single (hdisjSX1.symm.mono_right ((Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _))).trans hAS))
      hx_first hx_mid hx1_eq hx2_ne hdegA' (fun h2 => by rw [hA'_card]; exact hhopA h2)
  obtain ⟨l2, hl2_len, hl2_nd, hl2_sub, hl2_ch, hl2_ne, hl2_hd, hl2_last⟩ :=
    path_or_single (hdisjSX2.symm.mono_right ((Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _)).trans hBS))
      hy_mid hy_last hy1_eq hy2_ne hdegB' (fun h2 => by rw [hB'_card]; exact hhopB h2)
  -- Cycle: `[u] ++ l1 ++ [a1, z1, a2, z2, bstar] ++ l2 ++ [v]`!
  -- Length: `1 + (2*|X1| - 1) + 5 + (2*|X2| - 1) + 1 = 2*(|X1| + |X2|) + 5 = 2*k + 1`!
  let mid5 := [a1, z1, a2, z2, bstar]
  let cyc := [u] ++ l1 ++ mid5 ++ l2 ++ [v]
  have h1S : ∀ w ∈ l1, w ∈ X1 ∨ w ∈ A' := fun w hw => Finset.mem_union.mp (hl1_sub w hw)
  have h2S : ∀ w ∈ l2, w ∈ X2 ∨ w ∈ B' := fun w hw => Finset.mem_union.mp (hl2_sub w hw)
  have hmid5_nd : mid5.Nodup := by
    simp only [mid5, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨fun h => hz1S (h ▸ hAS ha1A), ha21.symm, fun h => hz2S (h ▸ hAS ha1A),
            fun h => Finset.disjoint_left.mp hdisjAB ha1A (h ▸ hbB)⟩,
      ⟨fun h => hz1S (h ▸ hAS ha2A), hz12, fun h => hz1S (h ▸ hBS hbB)⟩,
      ⟨fun h => hz2S (h ▸ hAS ha2A), fun h => Finset.disjoint_left.mp hdisjAB ha2A (h ▸ hbB)⟩,
      fun h => hz2S (h ▸ hBS hbB)⟩
  have hu_not1 : ∀ w ∈ l1, u ≠ w := fun w hw h => by
    subst h; rcases h1S u hw with hX | hA
    · exact Finset.disjoint_left.mp hdisjSX1 (hAS huA) hX
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))).1 rfl
  have hmid5_disj1 : ∀ w ∈ [u] ++ l1, ∀ y ∈ mid5, w ≠ y := by
    intro w hw y hy hwy; subst hwy
    simp only [mid5, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases List.mem_append.mp hw with hu' | hl1
    · rw [List.mem_singleton.mp hu'] at hy
      rcases hy with h | h | h | h | h
      · exact ha1u h.symm
      · exact hz1S (h ▸ hAS huA)
      · exact ha2u h.symm
      · exact hz2S (h ▸ hAS huA)
      · exact Finset.disjoint_left.mp hdisjAB huA (h ▸ hbB)
    · rcases h1S w hl1 with hX | hA
      · rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hdisjSX1 (hAS ha1A) hX
        · exact hz1X1 hX
        · exact Finset.disjoint_left.mp hdisjSX1 (hAS ha2A) hX
        · exact hz2X1 hX
        · exact Finset.disjoint_left.mp hdisjSX1 (hBS hbB) hX
      · rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hA)).1 rfl
        · exact hz1S (hAS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))))
        · exact (Finset.mem_erase.mp hA).1 rfl
        · exact hz2S (hAS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))))
        · exact Finset.disjoint_left.mp hdisjAB (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))) hbB
  have hdisj_pref_l2 : ∀ w ∈ [u] ++ l1 ++ mid5, ∀ y ∈ l2, w ≠ y := by
    intro w hw y hy hwy; subst hwy
    rcases h2S w hy with hX2 | hB'
    · rcases List.mem_append.mp hw with h1 | hm
      · rcases List.mem_append.mp h1 with hu' | hl1
        · exact Finset.disjoint_left.mp hdisjSX2 (hAS ((List.mem_singleton.mp hu') ▸ huA)) hX2
        · rcases h1S w hl1 with hX1 | hA'
          · exact Finset.disjoint_left.mp hdisjX12 hX1 hX2
          · exact Finset.disjoint_left.mp hdisjSX2 (hAS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA')))) hX2
      · simp only [mid5, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hdisjSX2 (hAS ha1A) hX2
        · exact hz1X2 hX2
        · exact Finset.disjoint_left.mp hdisjSX2 (hAS ha2A) hX2
        · exact hz2X2 hX2
        · exact Finset.disjoint_left.mp hdisjSX2 (hBS hbB) hX2
    · rcases List.mem_append.mp hw with h1 | hm
      · rcases List.mem_append.mp h1 with hu' | hl1
        · exact Finset.disjoint_left.mp hdisjAB ((List.mem_singleton.mp hu') ▸ huA) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB'))
        · rcases h1S w hl1 with hX1 | hA'
          · exact Finset.disjoint_left.mp hdisjSX1 (hBS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB'))) hX1
          · exact Finset.disjoint_left.mp hdisjAB (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA')))
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB'))
      · simp only [mid5, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hdisjAB ha1A (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB'))
        · exact hz1S (hBS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB')))
        · exact Finset.disjoint_left.mp hdisjAB ha2A (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB'))
        · exact hz2S (hBS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB')))
        · exact (Finset.mem_erase.mp hB').1 rfl
  have hv_not_pref : ∀ w ∈ [u] ++ l1 ++ mid5 ++ l2, w ≠ v := by
    intro w hw h; subst h
    rcases List.mem_append.mp hw with h1 | hl2
    · rcases List.mem_append.mp h1 with h2 | hm
      · rcases List.mem_append.mp h2 with hu' | hl1
        · exact huv (List.mem_singleton.mp hu').symm
        · rcases h1S w hl1 with hX1 | hA'
          · exact Finset.disjoint_left.mp hdisjSX1 (hBS hvB) hX1
          · exact Finset.disjoint_left.mp hdisjAB (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA'))) hvB
      · simp only [mid5, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h
        · exact Finset.disjoint_left.mp hdisjAB (h ▸ ha1A) hvB
        · exact hz1S (h ▸ hBS hvB)
        · exact Finset.disjoint_left.mp hdisjAB (h ▸ ha2A) hvB
        · exact hz2S (h ▸ hBS hvB)
        · exact hbv h.symm
    · rcases h2S w hl2 with hX2 | hB'
      · exact Finset.disjoint_left.mp hdisjSX2 (hBS hvB) hX2
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hB')).1 rfl
  have hcyc_nd : cyc.Nodup :=
    List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_singleton u, hl1_nd,
      fun w hw y hy => (List.mem_singleton.mp hw) ▸ hu_not1 y hy⟩, hmid5_nd, hmid5_disj1⟩, hl2_nd, hdisj_pref_l2⟩,
      List.nodup_singleton v, fun w hw y hy => (List.mem_singleton.mp hy) ▸ hv_not_pref w hw⟩
  have hch1 : ([u] ++ l1).IsChain C1.Adj :=
    isChain_append_of_ne_nil (List.cons_ne_nil _ _) hl1_ne (List.IsChain.singleton u) hl1_ch (by rw [List.getLast_singleton, hl1_hd]; exact hux.symm)
  have hmid5_ch : mid5.IsChain C1.Adj :=
    List.IsChain.cons_cons hz1a1.symm (List.IsChain.cons_cons hz1a2
      (List.IsChain.cons_cons hz2a2.symm (List.IsChain.cons_cons hz2b (List.IsChain.singleton bstar))))
  have hch2 : ([u] ++ l1 ++ mid5).IsChain C1.Adj :=
    isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hl1_ne) (List.cons_ne_nil _ _) hch1 hmid5_ch
      (by rw [List.getLast_append_of_ne_nil _ hl1_ne, hl1_last]; exact hxa1)
  have hch3 : ([u] ++ l1 ++ mid5 ++ l2).IsChain C1.Adj :=
    isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hl2_ne hch2 hl2_ch
      (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), hl2_hd]
          simp only [mid5, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hyb.symm)
  have hcyc_ch : cyc.IsChain C1.Adj :=
    isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hl2_ne) (List.cons_ne_nil _ _) hch3
      (List.IsChain.singleton v) (by rw [List.getLast_append_of_ne_nil _ hl2_ne, hl2_last]; exact hvy)
  have hX1_pos : 1 ≤ X1.card := Finset.card_pos.mpr ⟨x_mid, hx_mid⟩
  have hX2_pos : 1 ≤ X2.card := Finset.card_pos.mpr ⟨y_mid, hy_mid⟩
  refine cycle_of_list (by omega) cyc (by simp only [cyc, mid5, List.length_append, List.length_cons, List.length_nil, hl1_len, hl2_len]; omega) hcyc_nd hcyc_ch ?_
  rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
      List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hl2_ne),
      List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hl1_ne),
      List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
  exact hC1uv.symm

/-- Inclusion-Exclusion for 3 bridges `z1, z2, z3` in `W = A ⊔ Bset`: some pair shares `>= 3` `C1`-neighbours
in `A` or in `Bset`, provided `13 <= 3 * dW - W.card`! -/
lemma three_bridges_pair_comm3 {N dW : ℕ} {C1 : SimpleGraph (Fin N)}
    {W A Bset : Finset (Fin N)} (hAB_un : A ∪ Bset = W)
    {z1 z2 z3 : Fin N}
    (h1 : dW ≤ (W.filter (C1.Adj z1)).card) (h2 : dW ≤ (W.filter (C1.Adj z2)).card) (h3 : dW ≤ (W.filter (C1.Adj z3)).card)
    (harith : W.card + 13 ≤ 3 * dW) :
    ∃ a b : Fin N, ((a = z1 ∧ b = z2) ∨ (a = z1 ∧ b = z3) ∨ (a = z2 ∧ b = z3)) ∧
      (3 ≤ (A.filter (fun w => C1.Adj a w ∧ C1.Adj b w)).card ∨
       3 ≤ (Bset.filter (fun w => C1.Adj a w ∧ C1.Adj b w)).card) := by
  let S1 := W.filter (C1.Adj z1)
  let S2 := W.filter (C1.Adj z2)
  let S3 := W.filter (C1.Adj z3)
  have hsum : 3 * dW ≤ W.card + (S1 ∩ S2).card + (S1 ∩ S3).card + (S2 ∩ S3).card := by
    have h12 := Finset.card_union_add_card_inter S1 S2
    have h123 := Finset.card_union_add_card_inter (S1 ∪ S2) S3
    have hsub : (S1 ∪ S2) ∪ S3 ⊆ W := Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    have hdist : (S1 ∪ S2) ∩ S3 = (S1 ∩ S3) ∪ (S2 ∩ S3) := Finset.union_inter_distrib_right S1 S2 S3
    have hu := Finset.card_union_le (S1 ∩ S3) (S2 ∩ S3)
    change dW ≤ S1.card at h1; change dW ≤ S2.card at h2; change dW ≤ S3.card at h3
    rw [hdist] at h123; omega
  have hpair_split : ∀ a b : Fin N,
      (W.filter (C1.Adj a) ∩ W.filter (C1.Adj b)).card ≤
      (A.filter (fun w => C1.Adj a w ∧ C1.Adj b w)).card + (Bset.filter (fun w => C1.Adj a w ∧ C1.Adj b w)).card := by
    intro a b
    have hsub : W.filter (C1.Adj a) ∩ W.filter (C1.Adj b) ⊆
        A.filter (fun w => C1.Adj a w ∧ C1.Adj b w) ∪ Bset.filter (fun w => C1.Adj a w ∧ C1.Adj b w) := by
      intro w hw
      have h1w := Finset.mem_filter.mp (Finset.mem_inter.mp hw).1
      have h2w := Finset.mem_filter.mp (Finset.mem_inter.mp hw).2
      rcases Finset.mem_union.mp (hAB_un.symm ▸ h1w.1) with hA | hB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, h1w.2, h2w.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB, h1w.2, h2w.2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hp12 := hpair_split z1 z2
  have hp13 := hpair_split z1 z3
  have hp23 := hpair_split z2 z3
  by_contra hnone; push Not at hnone
  have h12' := hnone z1 z2 (Or.inl ⟨rfl, rfl⟩)
  have h13' := hnone z1 z3 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23' := hnone z2 z3 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  dsimp only [S1, S2, S3] at hsum; omega

end Thm22bCore

/- === Bundled from Thm2_Thm41_Arith.lean === -/

namespace Thm2Thm41Arith

open Finset

/- ### 1. Branch parameter extraction (all 4 branches of Theorem 4.1) -/

/-- The 4-branch parameter condition from `def H3`. -/
def ValidBranch (k s m h : ℕ) : Prop :=
  13 ≤ k ∧ h ≤ 1 ∧ 2 * k + 3 ≤ s ∧ s ≤ 3 * k ∧ 2 * k + 1 ≤ m ∧
  ((17 ≤ k ∧ h = 1 ∧ 29 * k + 1 ≤ 10 * s) ∨
   (k = 13 ∧ s = 37 ∧ m = 29 ∧ h = 0) ∨
   (k ∈ ({14, 15, 16} : Finset ℕ) ∧ s = 3 * k ∧ h = 1) ∨
   (k = 13 ∧ s = 38 ∧ m = 29))

lemma validBranch_of_H3 {k s m : ℕ} (hk13 : 13 ≤ k)
    (hbr :
      (17 ≤ k ∧ ∃ a : ℕ, 2 * k + 1 < a ∧ a ≤ s ∧ s ≤ 3 * k ∧
        m = 8 * k + 1 - (a + s) ∧
        (8 * k + 1) * (8 * k) ≤ 6 * (a * s + k * m)) ∨
      (k = 13 ∧ s = 37 ∧ m = 29) ∨
      (k ∈ ({14, 15, 16} : Finset ℕ) ∧ s = 3 * k ∧ 2 * k + 1 ≤ m) ∨
      (k = 13 ∧ s = 38 ∧ m = 29)) :
    ∃ h : ℕ, (h = 0 → k = 13 ∧ s = 37 ∧ m = 29) ∧ ValidBranch k s m h := by
  rcases hbr with ⟨hk17, a, ha_gt, ha_le, hs_le, hm_eq, hdens⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hk_in, hs_eq, hm_ge⟩ | ⟨rfl, rfl, rfl⟩
  · have ha_sum : a + s ≤ 8 * k + 1 := by omega
    have h29 : 29 * k + 1 ≤ 10 * s := by
      by_contra hlt; push Not at hlt
      have h1 : (8 * k + 1) * (8 * k) ≤ 6 * (s * s + k * (8 * k + 1 - 2 * s)) := by
        have hstep : a * s + k * (8 * k + 1 - (a + s)) ≤ s * s + k * (8 * k + 1 - 2 * s) := by
          zify [ha_sum, show 2 * s ≤ 8 * k + 1 by omega]
          have hka : (k : ℤ) ≤ (s : ℤ) := by omega
          have has : (a : ℤ) ≤ (s : ℤ) := by omega
          nlinarith
        rw [hm_eq] at hdens; omega
      zify [show 2 * s ≤ 8 * k + 1 by omega] at h1
      have hltZ : 10 * (s : ℤ) ≤ 29 * (k : ℤ) := by omega
      have hkZ : (17 : ℤ) ≤ (k : ℤ) := by omega
      have hsZ : (2 * k + 2 : ℤ) ≤ (s : ℤ) := by omega
      nlinarith
    exact ⟨1, fun h => by omega, hk13, le_rfl, by omega, hs_le, by omega, Or.inl ⟨hk17, rfl, h29⟩⟩
  · exact ⟨0, fun _ => ⟨rfl, rfl, rfl⟩, by omega, by omega, by omega, by omega, by omega, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · have hks : k = 14 ∨ k = 15 ∨ k = 16 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in; exact hk_in
    exact ⟨1, fun h => by omega, hk13, le_rfl, by omega, by omega, hm_ge, Or.inr (Or.inr (Or.inl ⟨hk_in, hs_eq, rfl⟩))⟩
  · exact ⟨1, fun h => by omega, by omega, le_rfl, by omega, by omega, by omega, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩

/- ### 2. Outcome A arithmetic (`harith_step3` and `harith_step4`) for ALL `k >= 13` -/

private def checkOA3 (k s h vr cgr : ℕ) : Bool :=
  let d0 := (s - h + 1) / 2
  if k * d0 ≤ k * vr + (s - vr) then
    let v0p := s - vr - cgr
    let nb_min := if h = 0 then k - 1 else (k + 1) / 2 - 1
    let sig := max 2 ((2 * k - vr + 1) / 2)
    let dr1 := v0p / nb_min
    let drs := v0p / (nb_min - 1)
    let drm := v0p / (k - sig + 1)
    let extra := if sig = 2 then dr1 + drs
                 else if sig = 3 then max dr1 drs + drm
                 else max (max dr1 drs + drm) (2 * drm)
    decide (k + 2 ≤ vr ∧ sig ≤ k - 1 ∧ 2 * sig + 3 ≤ 2 * k + 1 ∧ 2 * k + 1 ≤ vr + 2 * sig + 1 ∧
      2 + (sig - 2) + 2 * h + extra < v0p)
  else true

private def checkOA4 (k s h vr cgr cr : ℕ) : Bool :=
  let d0 := (s - h + 1) / 2
  if k * d0 ≤ k * vr + (s - vr) then
    let v0 := s - vr
    let vrpp := vr - cr
    let v0pp := v0 - cgr - (1 - cr)
    if v0pp ≤ k then
      decide (3 ≤ v0pp ∧ k ≤ vrpp ∧ v0 < 2 * v0pp ∧ 2 ≤ d0 - 1 - cr ∧
        (k + 1 - v0pp = 1 ∨
         (k + 1 - v0pp = 2 ∧ (vrpp - 2) + 1 ≤ 2 * (d0 - 3 - cr)) ∨
         (3 ≤ k + 1 - v0pp ∧ (vrpp - 2) + 2 ≤ 2 * (d0 - 3 - cr) ∧
          (vrpp - 2) + 2 + (k - v0pp) * (k + 1 - v0pp) < (k - v0pp) * (d0 - 3 - cr + 2) + (k + 1 - v0pp))))
    else true
  else true

private def checkOA_ksh (k s h : ℕ) : Bool :=
  let vr_lo := k
  (List.range (2 * k + 1 - vr_lo)).all (fun dv =>
    let vr := vr_lo + dv
    (List.range (h + 1)).all (fun cgr =>
      checkOA3 k s h vr cgr &&
      checkOA4 k s h vr cgr 0 &&
      checkOA4 k s h vr cgr 1))

private def checkOA_small : Bool :=
  checkOA_ksh 13 37 0 &&
  checkOA_ksh 13 38 1 &&
  checkOA_ksh 14 42 1 &&
  checkOA_ksh 15 45 1 &&
  checkOA_ksh 16 48 1 &&
  (List.range 23).all (fun i =>
    let k := i + 17
    let s_lo := (29 * k + 10) / 10
    (List.range (3 * k + 1 - s_lo)).all (fun ds =>
      checkOA_ksh k (s_lo + ds) 1))

private lemma checkOA_small_true : checkOA_small = true := by decide

private lemma checkOA_ksh_sound {k s h : ℕ} (hk13 : 13 ≤ k) (hh1 : h ≤ 1)
    (hs_ge : 2 * k + 11 ≤ s) (hs_le : s ≤ 3 * k) (hok : checkOA_ksh k s h = true) :
    (∀ vr cgr : ℕ,
      k * ((s - h + 1) / 2) ≤ k * vr + (s - vr) → vr ≤ 2 * k → cgr ≤ h →
      let v0p := s - vr - cgr
      let nb_min := if h = 0 then k - 1 else (k + 1) / 2 - 1
      let sig := max 2 ((2 * k - vr + 1) / 2)
      let dr1 := v0p / nb_min
      let drs := v0p / (nb_min - 1)
      let drm := v0p / (k - sig + 1)
      let extra := if sig = 2 then dr1 + drs
                   else if sig = 3 then max dr1 drs + drm
                   else max (max dr1 drs + drm) (2 * drm)
      k + 2 ≤ vr ∧ sig ≤ k - 1 ∧ 2 * sig + 3 ≤ 2 * k + 1 ∧ 2 * k + 1 ≤ vr + 2 * sig + 1 ∧
      2 + (sig - 2) + 2 * h + extra < v0p) ∧
    (∀ vr cgr cr : ℕ,
      k * ((s - h + 1) / 2) ≤ k * vr + (s - vr) → vr ≤ 2 * k → cgr ≤ h → cr ≤ 1 →
      let v0 := s - vr
      let vrpp := vr - cr
      let v0pp := v0 - cgr - (1 - cr)
      v0pp ≤ k →
      3 ≤ v0pp ∧ k ≤ vrpp ∧ v0 < 2 * v0pp ∧ 2 ≤ (s - h + 1) / 2 - 1 - cr ∧
      (k + 1 - v0pp = 1 ∨
       (k + 1 - v0pp = 2 ∧ (vrpp - 2) + 1 ≤ 2 * ((s - h + 1) / 2 - 3 - cr)) ∨
       (3 ≤ k + 1 - v0pp ∧ (vrpp - 2) + 2 ≤ 2 * ((s - h + 1) / 2 - 3 - cr) ∧
        (vrpp - 2) + 2 + (k - v0pp) * (k + 1 - v0pp) < (k - v0pp) * ((s - h + 1) / 2 - 3 - cr + 2) + (k + 1 - v0pp)))) := by
  have hvr_ge_k : ∀ vr, k * ((s - h + 1) / 2) ≤ k * vr + (s - vr) → k ≤ vr := by
    intro vr hdeg; by_contra hlt; push Not at hlt
    have h1 : k * vr ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
    have h2 : k * (k + 5) ≤ k * ((s - h + 1) / 2) := Nat.mul_le_mul_left k (by omega)
    have : k * (k - 1) + s < k * (k + 5) := by
      zify [show 1 ≤ k by omega]; nlinarith
    omega
  have h1 : ∀ vr, k ≤ vr → vr ≤ 2 * k → ∀ cgr ≤ h,
      checkOA3 k s h vr cgr = true ∧ checkOA4 k s h vr cgr 0 = true ∧ checkOA4 k s h vr cgr 1 = true := by
    intro vr hvr1 hvr2 cgr hcgr
    have hvr' := (List.all_eq_true.mp hok) (vr - k) (List.mem_range.mpr (by omega))
    have hcgr' := (List.all_eq_true.mp hvr') cgr (List.mem_range.mpr (by omega))
    have heq : k + (vr - k) = vr := by omega
    simp only [heq, Bool.and_eq_true] at hcgr'
    exact ⟨hcgr'.1.1, hcgr'.1.2, hcgr'.2⟩
  constructor
  · intro vr cgr hdeg hvr hcgr
    have hc := (h1 vr (hvr_ge_k vr hdeg) hvr cgr hcgr).1
    unfold checkOA3 at hc
    rw [if_pos hdeg] at hc
    exact of_decide_eq_true hc
  · intro vr cgr cr hdeg hvr hcgr hcr v0 vrpp v0pp hv0pp
    have hcr01 : cr = 0 ∨ cr = 1 := by omega
    rcases hcr01 with rfl | rfl
    · have hc := (h1 vr (hvr_ge_k vr hdeg) hvr cgr hcgr).2.1
      unfold checkOA4 at hc
      rw [if_pos hdeg, if_pos hv0pp] at hc
      exact of_decide_eq_true hc
    · have hc := (h1 vr (hvr_ge_k vr hdeg) hvr cgr hcgr).2.2
      unfold checkOA4 at hc
      rw [if_pos hdeg, if_pos hv0pp] at hc
      exact of_decide_eq_true hc

lemma arith_outcome_A {k s m h : ℕ} (hvb : ValidBranch k s m h) :
    (∀ vr cgr : ℕ,
      k * ((s - h + 1) / 2) ≤ k * vr + (s - vr) → vr ≤ 2 * k → cgr ≤ h →
      let v0p := s - vr - cgr
      let nb_min := if h = 0 then k - 1 else (k + 1) / 2 - 1
      let sig := max 2 ((2 * k - vr + 1) / 2)
      let dr1 := v0p / nb_min
      let drs := v0p / (nb_min - 1)
      let drm := v0p / (k - sig + 1)
      let extra := if sig = 2 then dr1 + drs
                   else if sig = 3 then max dr1 drs + drm
                   else max (max dr1 drs + drm) (2 * drm)
      k + 2 ≤ vr ∧ sig ≤ k - 1 ∧ 2 * sig + 3 ≤ 2 * k + 1 ∧ 2 * k + 1 ≤ vr + 2 * sig + 1 ∧
      2 + (sig - 2) + 2 * h + extra < v0p) ∧
    (∀ vr cgr cr : ℕ,
      k * ((s - h + 1) / 2) ≤ k * vr + (s - vr) → vr ≤ 2 * k → cgr ≤ h → cr ≤ 1 →
      let v0 := s - vr
      let vrpp := vr - cr
      let v0pp := v0 - cgr - (1 - cr)
      v0pp ≤ k →
      3 ≤ v0pp ∧ k ≤ vrpp ∧ v0 < 2 * v0pp ∧ 2 ≤ (s - h + 1) / 2 - 1 - cr ∧
      (k + 1 - v0pp = 1 ∨
       (k + 1 - v0pp = 2 ∧ (vrpp - 2) + 1 ≤ 2 * ((s - h + 1) / 2 - 3 - cr)) ∨
       (3 ≤ k + 1 - v0pp ∧ (vrpp - 2) + 2 ≤ 2 * ((s - h + 1) / 2 - 3 - cr) ∧
        (vrpp - 2) + 2 + (k - v0pp) * (k + 1 - v0pp) < (k - v0pp) * ((s - h + 1) / 2 - 3 - cr + 2) + (k + 1 - v0pp)))) := by
  have hall := checkOA_small_true
  unfold checkOA_small at hall
  simp only [Bool.and_eq_true] at hall
  rcases hvb with ⟨hk13, hh1, hs_ge, hs_le, hm_ge, hbr⟩
  rcases hbr with ⟨hk17, rfl, h29⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨hk_in, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · by_cases hk40 : k < 40
    · have hi : k - 17 ∈ List.range 23 := List.mem_range.mpr (by omega)
      have h1 := List.all_eq_true.mp hall.2 (k - 17) hi
      have heq1 : k - 17 + 17 = k := by omega
      simp only [heq1] at h1
      have hs_lo_le : (29 * k + 10) / 10 ≤ s := by omega
      have h2 := List.all_eq_true.mp h1 (s - (29 * k + 10) / 10) (List.mem_range.mpr (by omega))
      have heq2 : (29 * k + 10) / 10 + (s - (29 * k + 10) / 10) = s := by omega
      rw [heq2] at h2
      exact checkOA_ksh_sound hk13 le_rfl (by omega) hs_le h2
    · -- Closed-form proof for `k >= 40, h = 1, 29 * k + 1 <= 10 * s, s <= 3 * k`!
      push Not at hk40
      have hd0_eq : (s - 1 + 1) / 2 = s / 2 := by congr 1; omega
      have hvr_lb : ∀ vr, k * (s / 2) ≤ k * vr + (s - vr) → vr ≤ 2 * k → 14 * k ≤ 10 * vr := by
        intro vr hdeg hvr
        by_contra hlt; push Not at hlt
        let d0 := s / 2
        have hsd : s - 1 ≤ 2 * d0 := by omega
        have : 20 * (k * vr + (s - vr)) < 20 * (k * d0) := by
          zify [show vr ≤ s by omega]
          have h1 : 10 * (vr : ℤ) ≤ 14 * (k : ℤ) - 1 := by omega
          have h2 : 29 * (k : ℤ) + 1 ≤ 10 * (s : ℤ) := by omega
          have h3 : (s : ℤ) - 1 ≤ 2 * (d0 : ℤ) := by omega
          have h4 : (40 : ℤ) ≤ (k : ℤ) := by omega
          nlinarith
        dsimp only [d0] at this; omega
      constructor
      · intro vr cgr hdeg hvr hcgr
        rw [hd0_eq] at hdeg
        have hvr14 := hvr_lb vr hdeg hvr
        dsimp only
        have hnb : (k + 1) / 2 - 1 ≥ 19 := by omega
        have hsig_le : 10 * max 2 ((2 * k - vr + 1) / 2) ≤ 3 * k + 10 := by omega
        have hv0p_ge : s - vr - cgr ≥ s - vr - 1 := by omega
        have hdr1 : (s - vr - cgr) / ((k + 1) / 2 - 1) ≤ (s - vr - cgr) / 18 :=
          Nat.div_le_div_left (by omega) (by omega)
        have hdrs : (s - vr - cgr) / ((k + 1) / 2 - 1 - 1) ≤ (s - vr - cgr) / 18 :=
          Nat.div_le_div_left (by omega) (by omega)
        have hdrm : (s - vr - cgr) / (k - max 2 ((2 * k - vr + 1) / 2) + 1) ≤ (s - vr - cgr) / 18 :=
          Nat.div_le_div_left (by omega) (by omega)
        have hextra : (if max 2 ((2 * k - vr + 1) / 2) = 2 then
              (s - vr - cgr) / ((k + 1) / 2 - 1) + (s - vr - cgr) / ((k + 1) / 2 - 1 - 1)
            else if max 2 ((2 * k - vr + 1) / 2) = 3 then
              max ((s - vr - cgr) / ((k + 1) / 2 - 1)) ((s - vr - cgr) / ((k + 1) / 2 - 1 - 1)) +
                (s - vr - cgr) / (k - max 2 ((2 * k - vr + 1) / 2) + 1)
            else max (max ((s - vr - cgr) / ((k + 1) / 2 - 1)) ((s - vr - cgr) / ((k + 1) / 2 - 1 - 1)) +
                (s - vr - cgr) / (k - max 2 ((2 * k - vr + 1) / 2) + 1))
              (2 * ((s - vr - cgr) / (k - max 2 ((2 * k - vr + 1) / 2) + 1)))) ≤
            2 * ((s - vr - cgr) / 18) := by
          split_ifs <;> omega
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        simp only [show ¬ ((1 : ℕ) = 0) by omega, ↓reduceIte]
        omega
      · intro vr cgr cr hdeg hvr hcgr hcr v0 vrpp v0pp hv0pp
        rw [hd0_eq] at hdeg ⊢
        have hvr14 := hvr_lb vr hdeg hvr
        dsimp only [v0, vrpp, v0pp] at hv0pp ⊢
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        by_cases ht1 : k + 1 - (s - vr - cgr - (1 - cr)) = 1
        · exact Or.inl ht1
        · by_cases ht2 : k + 1 - (s - vr - cgr - (1 - cr)) = 2
          · exact Or.inr (Or.inl ⟨ht2, by omega⟩)
          · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
            have ht3 : 3 ≤ k + 1 - (s - vr - cgr - (1 - cr)) := by omega
            have hlin1 : 2 ≤ k - (s - vr - cgr - (1 - cr)) := by omega
            have hlin2 : k + 1 - (s - vr - cgr - (1 - cr)) ≤ s / 2 - 3 - cr + 2 := by omega
            have h1 : 2 * (s / 2 - 3 - cr + 2 - (k + 1 - (s - vr - cgr - (1 - cr)))) ≤
                (k - (s - vr - cgr - (1 - cr))) * (s / 2 - 3 - cr + 2 - (k + 1 - (s - vr - cgr - (1 - cr)))) :=
              Nat.mul_le_mul_right _ hlin1
            have h2 : (k - (s - vr - cgr - (1 - cr))) * (k + 1 - (s - vr - cgr - (1 - cr))) +
                (k - (s - vr - cgr - (1 - cr))) * (s / 2 - 3 - cr + 2 - (k + 1 - (s - vr - cgr - (1 - cr)))) =
                (k - (s - vr - cgr - (1 - cr))) * (s / 2 - 3 - cr + 2) := by
              rw [← Nat.mul_add, Nat.add_sub_of_le hlin2]
            omega
  · exact checkOA_ksh_sound (by omega) (by omega) (by omega) (by omega) hall.1.1.1.1.1
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in
    rcases hk_in with rfl | rfl | rfl
    · exact checkOA_ksh_sound (by omega) (by omega) (by omega) (by omega) hall.1.1.1.2
    · exact checkOA_ksh_sound (by omega) (by omega) (by omega) (by omega) hall.1.1.2
    · exact checkOA_ksh_sound (by omega) (by omega) (by omega) (by omega) hall.1.2
  · have hh1' : h = 0 ∨ h = 1 := by omega
    rcases hh1' with rfl | rfl
    · exact checkOA_ksh_sound (by omega) (by omega) (by omega) (by omega) (by decide : checkOA_ksh 13 38 0 = true)
    · exact checkOA_ksh_sound (by omega) (by omega) (by omega) (by omega) hall.1.1.1.1.2

/- ### 3. Outcome B Step B1 arithmetic (`hhop_s2`, `hhop_sk2`, `hrev_arith`, `h3br_arith`) -/

lemma arith_outcome_B_extract {k s m h : ℕ} (hvb : ValidBranch k s m h) :
    let w := s - 2
    let d0 := (s - h + 1) / 2
    let dW := d0 - 2
    let g := w - 2 * dW
    w = 2 * dW + g ∧ 1 ≤ g ∧ g ≤ 3 ∧
    w - (k - 2) < (dW - 2) + 2 * (dW - (k - 2)) ∧
    w - (k - 2) < (dW - (k - 2)) + (k - 2) * (dW - (k - 2)) ∧
    w + k + 2 ≤ 3 * dW ∧
    w + 13 ≤ 3 * dW := by
  rcases hvb with ⟨hk13, hh1, hs_ge, hs_le, hm_ge, hbr⟩
  dsimp only
  have hg_basic : s - 2 = 2 * ((s - h + 1) / 2 - 2) + (s - 2 - 2 * ((s - h + 1) / 2 - 2)) ∧
      1 ≤ s - 2 - 2 * ((s - h + 1) / 2 - 2) ∧
      s - 2 - 2 * ((s - h + 1) / 2 - 2) ≤ 3 := by omega
  rcases hbr with ⟨hk17, rfl, h29⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨hk_in, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨hg_basic.1, hg_basic.2.1, hg_basic.2.2, by omega, ?_, by omega, by omega⟩
    have hmul : 4 * ((s - 1 + 1) / 2 - 2 - (k - 2)) ≤ (k - 2) * ((s - 1 + 1) / 2 - 2 - (k - 2)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in
    rcases hk_in with rfl | rfl | rfl <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · have hh01 : h = 0 ∨ h = 1 := by omega
    rcases hh01 with rfl | rfl <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end Thm2Thm41Arith

/- === Bundled from Thm2_2b_Main.lean === -/

namespace Thm22bMain

open SimpleGraph Finset Thm2Common HopSpanning Thm2Thm41A Thm22bCore Thm2Thm41Arith
open scoped Classical

/- ### 1. Subcase 2b Arithmetic (`k = 13..35` by `decide`, `k >= 36` closed-form) -/

private def hopBool (r w d : ℕ) : Bool :=
  if r ≤ 1 then true
  else if r = 2 then decide (w + 1 ≤ 2 * d)
  else decide (w + 2 ≤ 2 * d ∧ w + 2 + (r - 1) * r < (r - 1) * (d + 2) + r)

private lemma hopBool_sound {r w d : ℕ} (hr2 : 2 ≤ r) (hok : hopBool r w d = true) :
    (r = 2 ∧ w + 1 ≤ 2 * d) ∨
    (3 ≤ r ∧ w + 2 ≤ 2 * d ∧ w + 2 + (r - 1) * r < (r - 1) * (d + 2) + r) := by
  unfold hopBool at hok
  rw [if_neg (by omega : ¬ r ≤ 1)] at hok
  by_cases h2 : r = 2
  · rw [if_pos h2] at hok; exact Or.inl ⟨h2, of_decide_eq_true hok⟩
  · rw [if_neg h2] at hok; obtain ⟨h1, h3⟩ := of_decide_eq_true hok; exact Or.inr ⟨by omega, h1, h3⟩

private lemma hopBool_of_large {r w d : ℕ} (h1 : w + 2 ≤ 2 * d)
    (h2 : 3 ≤ r → w + 2 + (r - 1) * r < (r - 1) * (d + 2) + r) : hopBool r w d = true := by
  unfold hopBool
  split_ifs with hr1 hr2
  · rfl
  · exact decide_eq_true (by omega)
  · exact decide_eq_true ⟨h1, h2 (by omega)⟩

private lemma hopBool_concave {r R w d : ℕ} (hr3 : 3 ≤ r) (hrR : r ≤ R)
    (h3 : hopBool 3 w d = true) (hR : hopBool R w d = true) : hopBool r w d = true := by
  by_cases hR3 : R = 3
  · have : r = 3 := by omega
    rw [this]; exact h3
  · rcases hopBool_sound (by omega : 2 ≤ 3) h3 with ⟨h, _⟩ | ⟨_, hw2d, h3q⟩
    · omega
    rcases hopBool_sound (by omega : 2 ≤ R) hR with ⟨h, _⟩ | ⟨_, _, hRq⟩
    · omega
    refine hopBool_of_large hw2d (fun _ => ?_)
    have hRgt : (0 : ℤ) < (R : ℤ) - 3 := by omega
    have hr3z : (0 : ℤ) ≤ (r : ℤ) - 3 := by omega
    have hRrz : (0 : ℤ) ≤ (R : ℤ) - (r : ℤ) := by omega
    have h3z : (0 : ℤ) < 2 * ((d : ℤ) + 2) + 3 - ((w : ℤ) + 2 + 6) := by omega
    have hRz : (0 : ℤ) < ((R : ℤ) - 1) * ((d : ℤ) + 2) + (R : ℤ) - ((w : ℤ) + 2 + ((R : ℤ) - 1) * (R : ℤ)) := by
      zify [show 1 ≤ R by omega] at hRq; omega
    have hid : ((R : ℤ) - 3) * (((r : ℤ) - 1) * ((d : ℤ) + 2) + (r : ℤ) - ((w : ℤ) + 2 + ((r : ℤ) - 1) * (r : ℤ))) =
        ((R : ℤ) - (r : ℤ)) * (2 * ((d : ℤ) + 2) + 3 - ((w : ℤ) + 2 + 6)) +
        ((r : ℤ) - 3) * (((R : ℤ) - 1) * ((d : ℤ) + 2) + (R : ℤ) - ((w : ℤ) + 2 + ((R : ℤ) - 1) * (R : ℤ))) +
        ((R : ℤ) - 3) * ((r : ℤ) - 3) * ((R : ℤ) - (r : ℤ)) := by ring
    have hpos : (0 : ℤ) < ((R : ℤ) - 3) * (((r : ℤ) - 1) * ((d : ℤ) + 2) + (r : ℤ) - ((w : ℤ) + 2 + ((r : ℤ) - 1) * (r : ℤ))) := by
      rw [hid]
      have ha : (0 : ℤ) ≤ ((R : ℤ) - (r : ℤ)) * (2 * ((d : ℤ) + 2) + 3 - ((w : ℤ) + 2 + 6)) := by nlinarith
      have hb : (0 : ℤ) ≤ ((r : ℤ) - 3) * (((R : ℤ) - 1) * ((d : ℤ) + 2) + (R : ℤ) - ((w : ℤ) + 2 + ((R : ℤ) - 1) * (R : ℤ))) := by nlinarith
      have hc : (0 : ℤ) ≤ ((R : ℤ) - 3) * ((r : ℤ) - 3) * ((R : ℤ) - (r : ℤ)) :=
        mul_nonneg (mul_nonneg (le_of_lt hRgt) hr3z) hRrz
      have hd : (0 : ℤ) < ((R : ℤ) - (r : ℤ)) * (2 * ((d : ℤ) + 2) + 3 - ((w : ℤ) + 2 + 6)) +
          ((r : ℤ) - 3) * (((R : ℤ) - 1) * ((d : ℤ) + 2) + (R : ℤ) - ((w : ℤ) + 2 + ((R : ℤ) - 1) * (R : ℤ))) := by nlinarith
      linarith
    have hqz : (0 : ℤ) < ((r : ℤ) - 1) * ((d : ℤ) + 2) + (r : ℤ) - ((w : ℤ) + 2 + ((r : ℤ) - 1) * (r : ℤ)) := by nlinarith
    zify [show 1 ≤ r by omega]; omega

private def hopRange (R w d : ℕ) : Bool :=
  hopBool 2 w d && hopBool 3 w d && hopBool R w d

private lemma hopBool_of_hopRange {r R w d : ℕ} (_hR3 : 3 ≤ R) (hrR : r ≤ R)
    (hok : hopRange R w d = true) : hopBool r w d = true := by
  simp only [hopRange, Bool.and_eq_true] at hok
  by_cases h1 : r ≤ 1
  · unfold hopBool; rw [if_pos h1]
  · by_cases h2 : r = 2
    · rw [h2]; exact hok.1.1
    · exact hopBool_concave (by omega) hrR hok.1.2 hok.2

private def check2b_ksh (k s h : ℕ) : Bool :=
  let w := s - 2
  let dW := (s - h + 1) / 2 - 2
  let g := w - 2 * dW
  (List.range (g + 3)).all (fun eA =>
    let wA := dW + eA
    let wB := w - wA
    let bcap := if eA = g + 2 ∧ h = 1 then 2 else g + 3 - eA
    let dA1 := wA - (g + 4)
    let dA1_bon := wA - (g + 3)
    let dB1 := wB - (g + 4 + h - eA)
    let dB1_bon := wB - (g + 3 + h - eA)
    let dA2 := wA - (min (g + 4) (max 3 (2 + h + eA)) + h)
    let dB2 := wB - (bcap + h)
    let BppR := dW - 2
    let AppB := wA - 2 - h
    let tR := k + 1 - dA1
    let tB := k + 1 - dB1
    decide (2 * (g + 4) < wA ∧ 4 ≤ dW - (wB - bcap - 1) + 2 ∧
      2 + h ≤ bcap + 1 ∧ 2 + h ≤ dW - (wA - (min (g + 4) (max 3 (2 + h + eA)) + 1)) ∧
      k + 1 ≤ BppR ∧ k + 1 ≤ AppB ∧ k + 1 ≤ wB - h ∧
      3 ≤ dA1 ∧ 2 * k - 1 ≤ dA1 + BppR ∧ tR ≤ 3 ∧
      (tR = 0 ∨ (tR + 3 ≤ BppR - (g + 4 + h - eA) ∧ tR + 2 ≤ BppR - h - (g + 4 + h - eA))) ∧
      3 ≤ dB1 ∧ 2 * k - 1 ≤ dB1 + AppB ∧ tB ≤ 2 ∧
      (tB = 0 ∨ tB + 3 ≤ AppB - (g + 4)) ∧
      (tR ≤ 2 ∨ (k + 1 ≤ wA ∧ 3 ≤ BppR - 12 ∧ hopBool (k - 4) (wB - 4) (dB2 - 4) = true))) &&
    (hopBool (k - 2) (wA - 2) (dA1_bon - 2) && hopBool (k - 2) (wB - 2) (dB1_bon - 2) &&
     hopBool (k - 3) (wA - 3) (dA1_bon - 3) && hopBool (k - 3) (wA - 2) (dA1_bon - 2) &&
     hopBool (k - 3) (wB - 3) (dB1_bon - 3) && hopBool (k - 3) (wB - 2) (dB1_bon - 2)) &&
    (hopRange (k - 3) (wA - 2) (dA1 - 2) && hopRange (k - 3) (wB - 2) (dB1 - 2) &&
     hopRange (k - 4) (wA - 3) (dA1 - 3) && hopRange (k - 4) (wB - 3) (dB1 - 3) &&
     hopRange (k - 2) (wB - 2) (dB2 - 2) && hopRange (k - 2) (wA - 2) (dA2 - 2) &&
     hopRange (k - 3) (wB - 3) (dB2 - 3) && hopRange (k - 3) (wA - 3) (dA2 - 3)))

private def check2b_small : Bool :=
  check2b_ksh 13 37 0 &&
  check2b_ksh 13 38 1 &&
  check2b_ksh 14 42 1 &&
  check2b_ksh 15 45 1 &&
  check2b_ksh 16 48 1 &&
  (List.range 19).all (fun i =>
    let k := i + 17
    let s_lo := (29 * k + 10) / 10
    (List.range (3 * k + 1 - s_lo)).all (fun ds =>
      check2b_ksh k (s_lo + ds) 1))

set_option maxHeartbeats 1600000 in
private lemma check2b_small_true : check2b_small = true := by decide

private abbrev dW2b (s h : ℕ) : ℕ := (s - h + 1) / 2 - 2
private abbrev g2b (s h : ℕ) : ℕ := (s - 2) - 2 * dW2b s h
private abbrev wA2b (s h eA : ℕ) : ℕ := dW2b s h + eA
private abbrev wB2b (s h eA : ℕ) : ℕ := (s - 2) - wA2b s h eA
private abbrev bcap2b (s h eA : ℕ) : ℕ := if eA = g2b s h + 2 ∧ h = 1 then 2 else g2b s h + 3 - eA

/-- Unified arithmetic package for Subcase 2b across ALL `k >= 13` and ALL 4 branches. -/
private structure Arith2b (k s h eA : ℕ) : Prop where
  hdisj_M12 : 2 * (g2b s h + 4) < wA2b s h eA
  hzB_B_min : 2 + h ≤ bcap2b s h eA + 1 ∧ 2 + h ≤ dW2b s h - (wA2b s h eA - (min (g2b s h + 4) (max 3 (2 + h + eA)) + 1))
  hBppR_k1 : k + 1 ≤ dW2b s h - 2
  hAppB_k1 : k + 1 ≤ wA2b s h eA - 2 - h
  hwB_h_k1 : k + 1 ≤ wB2b s h eA - h
  hdA1_ge3 : 3 ≤ wA2b s h eA - (g2b s h + 4)
  hsum_R : 2 * k - 1 ≤ (wA2b s h eA - (g2b s h + 4)) + (dW2b s h - 2)
  htR_le3 : k + 1 - (wA2b s h eA - (g2b s h + 4)) ≤ 3
  hpad_R : k + 1 - (wA2b s h eA - (g2b s h + 4)) = 0 ∨
    ((k + 1 - (wA2b s h eA - (g2b s h + 4))) + 3 ≤ (dW2b s h - 2) - (g2b s h + 4 + h - eA) ∧
     (k + 1 - (wA2b s h eA - (g2b s h + 4))) + 2 ≤ (dW2b s h - 2) - h - (g2b s h + 4 + h - eA))
  hdB1_ge3 : 3 ≤ wB2b s h eA - (g2b s h + 4 + h - eA)
  hsum_B : 2 * k - 1 ≤ (wB2b s h eA - (g2b s h + 4 + h - eA)) + (wA2b s h eA - 2 - h)
  htB_le2 : k + 1 - (wB2b s h eA - (g2b s h + 4 + h - eA)) ≤ 2
  hpad_B : k + 1 - (wB2b s h eA - (g2b s h + 4 + h - eA)) = 0 ∨
    (k + 1 - (wB2b s h eA - (g2b s h + 4 + h - eA))) + 3 ≤ (wA2b s h eA - 2 - h) - (g2b s h + 4)
  htR_corner : k + 1 - (wA2b s h eA - (g2b s h + 4)) ≤ 2 ∨
    (k + 1 ≤ wA2b s h eA ∧ 3 ≤ (dW2b s h - 2) - 12 ∧
     hopBool (k - 4) (wB2b s h eA - 4) (wB2b s h eA - (bcap2b s h eA + h) - 4) = true)
  hhop_2bi : ∀ r1 r2, 1 ≤ r1 → 1 ≤ r2 → r1 + r2 = k - 1 →
    let dAu := if r2 = 1 then wA2b s h eA - (g2b s h + 3) else wA2b s h eA - (g2b s h + 4)
    let dBu := if r2 = 1 then wB2b s h eA - (g2b s h + 3 + h - eA) else wB2b s h eA - (g2b s h + 4 + h - eA)
    let dA2 := wA2b s h eA - (min (g2b s h + 4) (max 3 (2 + h + eA)) + h)
    let dB2 := wB2b s h eA - (bcap2b s h eA + h)
    hopBool r1 (wA2b s h eA - 2) (dAu - 2) = true ∧ hopBool r2 (wB2b s h eA - 2) (dB2 - 2) = true ∧
    hopBool r1 (wB2b s h eA - 2) (dBu - 2) = true ∧ hopBool r2 (wA2b s h eA - 2) (dA2 - 2) = true
  hhop_2bii : ∀ r1 r2, 1 ≤ r1 → 1 ≤ r2 → r1 + r2 = k - 2 →
    let dAu := if r2 = 1 then wA2b s h eA - (g2b s h + 3) else wA2b s h eA - (g2b s h + 4)
    let dBu := if r2 = 1 then wB2b s h eA - (g2b s h + 3 + h - eA) else wB2b s h eA - (g2b s h + 4 + h - eA)
    let dA2 := wA2b s h eA - (min (g2b s h + 4) (max 3 (2 + h + eA)) + h)
    let dB2 := wB2b s h eA - (bcap2b s h eA + h)
    hopBool r1 (wA2b s h eA - 3) (dAu - 3) = true ∧ hopBool r2 (wB2b s h eA - 2) (dB2 - 2) = true ∧
    hopBool r1 (wA2b s h eA - 2) (dAu - 2) = true ∧ hopBool r2 (wB2b s h eA - 3) (dB2 - 3) = true ∧
    hopBool r1 (wB2b s h eA - 3) (dBu - 3) = true ∧ hopBool r2 (wA2b s h eA - 2) (dA2 - 2) = true ∧
    hopBool r1 (wB2b s h eA - 2) (dBu - 2) = true ∧ hopBool r2 (wA2b s h eA - 3) (dA2 - 3) = true

private lemma arith2b_of_check {k s h eA : ℕ} (hk13 : 13 ≤ k)
    (heA : eA ≤ (s - 2) - 2 * ((s - h + 1) / 2 - 2) + 2)
    (hok : check2b_ksh k s h = true) : Arith2b k s h eA := by
  have h1 := List.all_eq_true.mp hok eA (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at h1
  have hbase := of_decide_eq_true h1.1.1
  have hbon := h1.1.2
  have hrng := h1.2
  refine {
    hdisj_M12 := hbase.1,
    hzB_B_min := ⟨hbase.2.2.1, hbase.2.2.2.1⟩,
    hBppR_k1 := hbase.2.2.2.2.1,
    hAppB_k1 := hbase.2.2.2.2.2.1,
    hwB_h_k1 := hbase.2.2.2.2.2.2.1,
    hdA1_ge3 := hbase.2.2.2.2.2.2.2.1,
    hsum_R := hbase.2.2.2.2.2.2.2.2.1,
    htR_le3 := hbase.2.2.2.2.2.2.2.2.2.1,
    hpad_R := hbase.2.2.2.2.2.2.2.2.2.2.1,
    hdB1_ge3 := hbase.2.2.2.2.2.2.2.2.2.2.2.1,
    hsum_B := hbase.2.2.2.2.2.2.2.2.2.2.2.2.1,
    htB_le2 := hbase.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpad_B := hbase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    htR_corner := hbase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hhop_2bi := fun r1 r2 hr1 hr2 hsum => by
      by_cases h21 : r2 = 1
      · have hr1_eq : r1 = k - 2 := by omega
        subst h21; subst hr1_eq
        simp only [ite_true]
        exact ⟨hbon.1.1.1.1.1, rfl, hbon.1.1.1.1.2, rfl⟩
      · simp only [if_neg h21]
        exact ⟨hopBool_of_hopRange (by omega) (by omega) hrng.1.1.1.1.1.1.1,
               hopBool_of_hopRange (by omega) (by omega) hrng.1.1.1.2,
               hopBool_of_hopRange (by omega) (by omega) hrng.1.1.1.1.1.1.2,
               hopBool_of_hopRange (by omega) (by omega) hrng.1.1.2⟩,
    hhop_2bii := fun r1 r2 hr1 hr2 hsum => by
      by_cases h21 : r2 = 1
      · have hr1_eq : r1 = k - 3 := by omega
        subst h21; subst hr1_eq
        simp only [ite_true]
        exact ⟨hbon.1.1.1.2, rfl, hbon.1.1.2, rfl, hbon.1.2, rfl, hbon.2, rfl⟩
      · simp only [if_neg h21]
        exact ⟨hopBool_of_hopRange (by omega) (by omega) hrng.1.1.1.1.1.2,
               hopBool_of_hopRange (by omega) (by omega) hrng.1.1.1.2,
               hopBool_of_hopRange (by omega) (by omega) hrng.1.1.1.1.1.1.1,
               hopBool_of_hopRange (by omega) (by omega) hrng.1.2,
               hopBool_of_hopRange (by omega) (by omega) hrng.1.1.1.1.2,
               hopBool_of_hopRange (by omega) (by omega) hrng.1.1.2,
               hopBool_of_hopRange (by omega) (by omega) hrng.1.1.1.1.1.1.2,
               hopBool_of_hopRange (by omega) (by omega) hrng.2⟩
  }

private lemma arith2b_all {k s m h eA : ℕ} (hvb : ValidBranch k s m h)
    (heA : eA ≤ (s - 2) - 2 * ((s - h + 1) / 2 - 2) + 2) : Arith2b k s h eA := by
  have hall := check2b_small_true
  unfold check2b_small at hall
  simp only [Bool.and_eq_true] at hall
  rcases hvb with ⟨hk13, hh1, hs_ge, hs_le, hm_ge, hbr⟩
  rcases hbr with ⟨hk17, rfl, h29⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨hk_in, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · by_cases hk36 : k < 36
    · have hi := List.all_eq_true.mp hall.2 (k - 17) (List.mem_range.mpr (by omega))
      have heq1 : k - 17 + 17 = k := by omega
      simp only [heq1] at hi
      have h2 := List.all_eq_true.mp hi (s - (29 * k + 10) / 10) (List.mem_range.mpr (by omega))
      have heq2 : (29 * k + 10) / 10 + (s - (29 * k + 10) / 10) = s := by omega
      rw [heq2] at h2
      exact arith2b_of_check hk13 heA h2
    · -- Closed-form `k >= 36, h = 1, 29 * k + 1 <= 10 * s, s <= 3 * k`!
      push Not at hk36
      have hhop_gen' : ∀ r w0 d0, r ≤ k - 2 → dW2b s 1 - 5 ≤ w0 → w0 ≤ dW2b s 1 + 5 → w0 - 11 ≤ d0 →
          hopBool r w0 d0 = true := by
        intro r w0 d0 hr hw_lo hw_hi hd0
        refine hopBool_of_large (by dsimp only [dW2b] at *; omega) (fun hr3 => ?_)
        have hlin : (r - 1) * (d0 + 2 - r) ≥ 2 * (d0 + 2 - r) := Nat.mul_le_mul_right _ (by omega)
        have hmul_eq : (r - 1) * r + (r - 1) * (d0 + 2 - r) = (r - 1) * (d0 + 2) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le (by dsimp only [dW2b] at *; omega)]
        by_cases hr10 : r ≤ 10
        · dsimp only [dW2b] at *; omega
        · have hlin2 : (r - 1) * (d0 + 2 - r) ≥ 10 * (d0 + 2 - r) := Nat.mul_le_mul_right _ (by omega)
          dsimp only [dW2b] at *; omega
      refine {
        hdisj_M12 := by dsimp only [wA2b, dW2b, g2b] at *; omega,
        hzB_B_min := ⟨by dsimp only [bcap2b, g2b, dW2b] at *; split_ifs <;> omega, by dsimp only [wA2b, dW2b, g2b] at *; omega⟩,
        hBppR_k1 := by dsimp only [dW2b] at *; omega,
        hAppB_k1 := by dsimp only [wA2b, dW2b] at *; omega,
        hwB_h_k1 := by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega,
        hdA1_ge3 := by dsimp only [wA2b, dW2b, g2b] at *; omega,
        hsum_R := by dsimp only [wA2b, dW2b, g2b] at *; omega,
        htR_le3 := by dsimp only [wA2b, dW2b, g2b] at *; omega,
        hpad_R := Or.inl (by dsimp only [wA2b, dW2b, g2b] at *; omega),
        hdB1_ge3 := by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega,
        hsum_B := by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega,
        htB_le2 := by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega,
        hpad_B := Or.inl (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega),
        htR_corner := Or.inl (by dsimp only [wA2b, dW2b, g2b] at *; omega),
        hhop_2bi := fun r1 r2 hr1 hr2 hsum => by
          refine ⟨hhop_gen' r1 _ _ (by omega) (by dsimp only [wA2b, dW2b] at *; omega) (by dsimp only [wA2b, dW2b] at *; omega) (by dsimp only [wA2b, dW2b, g2b] at *; split_ifs <;> omega),
                  hhop_gen' r2 _ _ (by omega) (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega) (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega) (by dsimp only [wB2b, wA2b, dW2b, g2b, bcap2b] at *; split_ifs <;> omega),
                  hhop_gen' r1 _ _ (by omega) (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega) (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega) (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; split_ifs <;> omega),
                  hhop_gen' r2 _ _ (by omega) (by dsimp only [wA2b, dW2b] at *; omega) (by dsimp only [wA2b, dW2b] at *; omega) (by dsimp only [wA2b, dW2b, g2b] at *; omega)⟩,
        hhop_2bii := fun r1 r2 hr1 hr2 hsum => by
          refine ⟨hhop_gen' r1 _ _ (by omega) (by dsimp only [wA2b, dW2b] at *; omega) (by dsimp only [wA2b, dW2b] at *; omega) (by dsimp only [wA2b, dW2b, g2b] at *; split_ifs <;> omega),
                  hhop_gen' r2 _ _ (by omega) (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega) (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega) (by dsimp only [wB2b, wA2b, dW2b, g2b, bcap2b] at *; split_ifs <;> omega),
                  hhop_gen' r1 _ _ (by omega) (by dsimp only [wA2b, dW2b] at *; omega) (by dsimp only [wA2b, dW2b] at *; omega) (by dsimp only [wA2b, dW2b, g2b] at *; split_ifs <;> omega),
                  hhop_gen' r2 _ _ (by omega) (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega) (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega) (by dsimp only [wB2b, wA2b, dW2b, g2b, bcap2b] at *; split_ifs <;> omega),
                  hhop_gen' r1 _ _ (by omega) (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega) (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega) (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; split_ifs <;> omega),
                  hhop_gen' r2 _ _ (by omega) (by dsimp only [wA2b, dW2b] at *; omega) (by dsimp only [wA2b, dW2b] at *; omega) (by dsimp only [wA2b, dW2b, g2b] at *; omega),
                  hhop_gen' r1 _ _ (by omega) (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega) (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; omega) (by dsimp only [wB2b, wA2b, dW2b, g2b] at *; split_ifs <;> omega),
                  hhop_gen' r2 _ _ (by omega) (by dsimp only [wA2b, dW2b] at *; omega) (by dsimp only [wA2b, dW2b] at *; omega) (by dsimp only [wA2b, dW2b, g2b] at *; omega)⟩
      }
  · exact arith2b_of_check (by omega) heA hall.1.1.1.1.1
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in
    rcases hk_in with rfl | rfl | rfl
    · exact arith2b_of_check (by omega) heA hall.1.1.1.2
    · exact arith2b_of_check (by omega) heA hall.1.1.2
    · exact arith2b_of_check (by omega) heA hall.1.2
  · have hh01 : h = 0 ∨ h = 1 := by omega
    rcases hh01 with rfl | rfl
    · exact arith2b_of_check (by omega) heA (by decide : check2b_ksh 13 38 0 = true)
    · exact arith2b_of_check (by omega) heA hall.1.1.1.1.2

/- ### 2. 3-Bridge Corner Lemma (`|M1| = 2, t_R = 3` at `k ∈ {13, 15}, eA = 0`) -/

set_option maxHeartbeats 3200000 in
/-- If `X1 = {z0}`, `|X2| = k - 4 >= 2`, and 3 distinct bridges `z1, z2, z3 ∈ M \ (X1 ∪ X2)`
have `|N_R(z1) ∩ A| >= 2`, `|N_R(z1) ∩ N_R(z2) ∩ B0| >= 3`, `|N_R(z2) ∩ N_R(z3) ∩ B0| >= 3`,
`|N_R(z3) ∩ N_R(y0) ∩ B0| >= 4`, then `A × (N_R(yg) ∩ B0)` is `100%` Blue! -/
private lemma subcase_2b_3bridge_cross {N k : ℕ} (hk13 : 13 ≤ k)
    {R B : SimpleGraph (Fin N)} (hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R))
    {S A B0 X2 : Finset (Fin N)}
    (hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (hAS : A ⊆ S) (hBS : B0 ⊆ S) (hdisjAB : Disjoint A B0) (hdisjSX2 : Disjoint S X2)
    {z0 y0 yg z1 z2 z3 : Fin N}
    (hz0S : z0 ∉ S) (hz0X2 : z0 ∉ X2) (hz0A : ∀ a ∈ A, R.Adj z0 a)
    (hy0 : y0 ∈ X2) (hyg : yg ∈ X2) (hy0g : y0 ≠ yg) (hX2card : X2.card = k - 4)
    (hz1S : z1 ∉ S) (hz2S : z2 ∉ S) (hz3S : z3 ∉ S)
    (hz1X2 : z1 ∉ X2) (hz2X2 : z2 ∉ X2) (hz3X2 : z3 ∉ X2)
    (hz10 : z1 ≠ z0) (hz20 : z2 ≠ z0) (hz30 : z3 ≠ z0)
    (hz12 : z1 ≠ z2) (hz13 : z1 ≠ z3) (hz23 : z2 ≠ z3)
    (hz1A : 2 ≤ (A.filter (R.Adj z1)).card)
    (hz12B : 3 ≤ (B0.filter (fun b => R.Adj z1 b ∧ R.Adj z2 b)).card)
    (hz23B : 3 ≤ (B0.filter (fun b => R.Adj z2 b ∧ R.Adj z3 b)).card)
    (hz3yB : 4 ≤ (B0.filter (fun b => R.Adj z3 b ∧ R.Adj y0 b)).card)
    {dB : ℕ} (hdegB : ∀ y ∈ X2, dB + 4 ≤ (B0.filter (R.Adj y)).card)
    (hhopB : hopBool (k - 4) (B0.card - 4) dB = true) :
    ∀ u ∈ A, ∀ v ∈ B0.filter (R.Adj yg), B.Adj u v := by
  intro u huA v hv
  have hvB : v ∈ B0 := (Finset.mem_filter.mp hv).1
  have hvy : R.Adj yg v := (Finset.mem_filter.mp hv).2
  have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisjAB huA (h ▸ hvB)
  refine (hS_cov u (hAS huA) v (hBS hvB) huv).resolve_left (fun hRuv => hnoR ?_)
  obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (a := u) (s := A.filter (R.Adj z1))
    omega : 0 < ((A.filter (R.Adj z1)).erase u).card)
  have ha1u : a1 ≠ u := (Finset.mem_erase.mp ha1).1
  have ha1A : a1 ∈ A := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha1)).1
  have hz1a1 : R.Adj z1 a1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha1)).2
  obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (a := v) (s := B0.filter (fun b => R.Adj z1 b ∧ R.Adj z2 b))
    omega : 0 < ((B0.filter (fun b => R.Adj z1 b ∧ R.Adj z2 b)).erase v).card)
  have hb1v : b1 ≠ v := (Finset.mem_erase.mp hb1).1
  have hb1B : b1 ∈ B0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb1)).1
  have hz1b1 : R.Adj z1 b1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb1)).2.1
  have hz2b1 : R.Adj z2 b1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb1)).2.2
  obtain ⟨b2, hb2⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (a := b1) (s := (B0.filter (fun b => R.Adj z2 b ∧ R.Adj z3 b)).erase v)
    have := Finset.pred_card_le_card_erase (a := v) (s := B0.filter (fun b => R.Adj z2 b ∧ R.Adj z3 b))
    omega : 0 < (((B0.filter (fun b => R.Adj z2 b ∧ R.Adj z3 b)).erase v).erase b1).card)
  have hb21 : b2 ≠ b1 := (Finset.mem_erase.mp hb2).1
  have hb2v : b2 ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb2)).1
  have hb2B : b2 ∈ B0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb2))).1
  have hz2b2 : R.Adj z2 b2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb2))).2.1
  have hz3b2 : R.Adj z3 b2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb2))).2.2
  obtain ⟨b3, hb3⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (a := b2) (s := ((B0.filter (fun b => R.Adj z3 b ∧ R.Adj y0 b)).erase v).erase b1)
    have := Finset.pred_card_le_card_erase (a := b1) (s := (B0.filter (fun b => R.Adj z3 b ∧ R.Adj y0 b)).erase v)
    have := Finset.pred_card_le_card_erase (a := v) (s := B0.filter (fun b => R.Adj z3 b ∧ R.Adj y0 b))
    omega : 0 < ((((B0.filter (fun b => R.Adj z3 b ∧ R.Adj y0 b)).erase v).erase b1).erase b2).card)
  have hb32 : b3 ≠ b2 := (Finset.mem_erase.mp hb3).1
  have hb31 : b3 ≠ b1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb3)).1
  have hb3v : b3 ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3))).1
  have hb3B : b3 ∈ B0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3)))).1
  have hz3b3 : R.Adj z3 b3 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3)))).2.1
  have hy0b3 : R.Adj y0 b3 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3)))).2.2
  let exB : Finset (Fin N) := {v, b1, b2, b3}
  let B' := B0 \ exB
  have hexB_sub : exB ⊆ B0 := by
    intro w hw
    simp only [exB, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hvB
    · exact hb1B
    · exact hb2B
    · exact hb3B
  have hexB_card : exB.card = 4 := by
    have hv_n : v ∉ ({b1, b2, b3} : Finset (Fin N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hb1v.symm, hb2v.symm, hb3v.symm⟩
    have hb1_n : b1 ∉ ({b2, b3} : Finset (Fin N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hb21.symm, hb31.symm⟩
    have hb2_n : b2 ∉ ({b3} : Finset (Fin N)) := by
      simp only [Finset.mem_singleton]; exact hb32.symm
    change (insert v (insert b1 (insert b2 ({b3} : Finset (Fin N))))).card = 4
    rw [Finset.card_insert_of_notMem hv_n, Finset.card_insert_of_notMem hb1_n,
        Finset.card_insert_of_notMem hb2_n, Finset.card_singleton]
  have hB'_card : B'.card = B0.card - 4 := by
    have hsdiff : B'.card + exB.card = B0.card := Finset.card_sdiff_add_card_eq_card hexB_sub
    clear * - hsdiff hexB_card; omega
  have hdegB' : ∀ y ∈ X2, dB ≤ (B'.filter (R.Adj y)).card := fun y hy => by
    have hsub : B0.filter (R.Adj y) ⊆ B'.filter (R.Adj y) ∪ exB := by
      intro w hw
      by_cases hex : w ∈ exB
      · exact Finset.mem_union_right _ hex
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hex⟩, (Finset.mem_filter.mp hw).2⟩)
    have h1 := hdegB y hy
    have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have hB'_sub : B' ⊆ B0 := Finset.sdiff_subset
  obtain ⟨l2, hl2_len, hl2_nd, hl2_sub, hl2_ch, hl2_ne, hl2_hd, hl2_last⟩ :=
    hop_path_list (hdisjSX2.symm.mono_right (hB'_sub.trans hBS)) hdegB'
      (by rw [hX2card, hB'_card]; exact hopBool_sound (by omega) hhopB) hy0 hyg hy0g
  -- Cycle: `[u, z0, a1, z1, b1, z2, b2, z3, b3] ++ l2 ++ [v]` (length `9 + (2*(k-4)-1) + 1 = 2*k + 1`)!
  let pref9 := [u, z0, a1, z1, b1, z2, b2, z3, b3]
  let cyc := pref9 ++ l2 ++ [v]
  have hAB_ne : ∀ a ∈ A, ∀ b ∈ B0, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisjAB ha (h ▸ hb)
  have hS_ne_z : ∀ s ∈ S, ∀ z' : Fin N, z' ∉ S → s ≠ z' := fun s hs z' hz' h => hz' (h ▸ hs)
  have hpref9_nd : pref9.Nodup := by
    have h1 : ([b2, z3, b3] : List (Fin N)).Nodup := by
      refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_singleton _⟩⟩
      · rcases List.mem_cons.mp h with rfl | h'
        · exact hz3S (hBS hb2B)
        · exact hb32 (List.mem_singleton.mp h').symm
      · exact hz3S (List.mem_singleton.mp h ▸ hBS hb3B)
    have h2 : ([z1, b1, z2] : List (Fin N)).Nodup := by
      refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_singleton _⟩⟩
      · rcases List.mem_cons.mp h with rfl | h'
        · exact hz1S (hBS hb1B)
        · exact hz12 (List.mem_singleton.mp h')
      · exact hz2S (List.mem_singleton.mp h ▸ hBS hb1B)
    have h3 : ([u, z0, a1] : List (Fin N)).Nodup := by
      refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_singleton _⟩⟩
      · rcases List.mem_cons.mp h with rfl | h'
        · exact hz0S (hAS huA)
        · exact ha1u (List.mem_singleton.mp h').symm
      · exact hz0S (List.mem_singleton.mp h ▸ hAS ha1A)
    have h21 : ([z1, b1, z2] ++ [b2, z3, b3]).Nodup := List.nodup_append.mpr ⟨h2, h1, fun x hx y hy hxy => by
      subst hxy
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with h | hy'
        · exact hz1S (h ▸ hBS hb2B)
        · rcases List.mem_cons.mp hy' with h | h
          · exact hz13 h
          · exact hz1S (List.mem_singleton.mp h ▸ hBS hb3B)
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · rcases List.mem_cons.mp hy with h | hy'
          · exact hb21 h.symm
          · rcases List.mem_cons.mp hy' with h | h
            · exact hz3S (h ▸ hBS hb1B)
            · exact hb31 (List.mem_singleton.mp h).symm
        · have hx2 : x = z2 := List.mem_singleton.mp hx''; subst hx2
          rcases List.mem_cons.mp hy with h | hy'
          · exact hz2S (h ▸ hBS hb2B)
          · rcases List.mem_cons.mp hy' with h | h
            · exact hz23 h
            · exact hz2S (List.mem_singleton.mp h ▸ hBS hb3B)⟩
    have h321 : ([u, z0, a1] ++ ([z1, b1, z2] ++ [b2, z3, b3])).Nodup := List.nodup_append.mpr ⟨h3, h21, fun x hx y hy hxy => by
      subst hxy
      have hy_cls : x ∈ B0 ∨ x = z1 ∨ x = z2 ∨ x = z3 := by
        rcases List.mem_append.mp hy with hy1 | hy2
        · rcases List.mem_cons.mp hy1 with rfl | h'; · exact Or.inr (Or.inl rfl)
          rcases List.mem_cons.mp h' with rfl | h''; · exact Or.inl hb1B
          exact Or.inr (Or.inr (Or.inl (List.mem_singleton.mp h'')))
        · rcases List.mem_cons.mp hy2 with rfl | h'; · exact Or.inl hb2B
          rcases List.mem_cons.mp h' with rfl | h''; · exact Or.inr (Or.inr (Or.inr rfl))
          exact Or.inl (List.mem_singleton.mp h'' ▸ hb3B)
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases hy_cls with hB | rfl | rfl | rfl
        · exact hAB_ne x huA x hB rfl
        · exact hz1S (hAS huA)
        · exact hz2S (hAS huA)
        · exact hz3S (hAS huA)
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · rcases hy_cls with hB | h | h | h
          · exact hz0S (hBS hB)
          · exact hz10 h.symm
          · exact hz20 h.symm
          · exact hz30 h.symm
        · have hx1 : x = a1 := List.mem_singleton.mp hx''; subst hx1
          rcases hy_cls with hB | rfl | rfl | rfl
          · exact hAB_ne x ha1A x hB rfl
          · exact hz1S (hAS ha1A)
          · exact hz2S (hAS ha1A)
          · exact hz3S (hAS ha1A)⟩
    simpa only [pref9, List.cons_append, List.nil_append] using h321
  have hdisj_p9_l2 : ∀ w ∈ pref9, ∀ y ∈ l2, w ≠ y := by
    intro w hw y hy hwy; subst hwy
    have hw_cls : w ∈ A ∨ w ∈ ({b1, b2, b3} : Finset (Fin N)) ∨ w = z0 ∨ w = z1 ∨ w = z2 ∨ w = z3 := by
      simp only [pref9, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl huA
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl ha1A
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    rcases Finset.mem_union.mp (hl2_sub w hy) with hX2 | hB'
    · rcases hw_cls with hA | hB3 | rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp hdisjSX2 (hAS hA) hX2
      · have hwB : w ∈ B0 := by
          rcases Finset.mem_insert.mp hB3 with rfl | h1; exact hb1B
          rcases Finset.mem_insert.mp h1 with rfl | h2; exact hb2B
          exact Finset.mem_singleton.mp h2 ▸ hb3B
        exact Finset.disjoint_left.mp hdisjSX2 (hBS hwB) hX2
      · exact hz0X2 hX2
      · exact hz1X2 hX2
      · exact hz2X2 hX2
      · exact hz3X2 hX2
    · rcases hw_cls with hA | hB3 | rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp hdisjAB hA (hB'_sub hB')
      · have hw_ex : w ∈ exB := by
          rcases Finset.mem_insert.mp hB3 with rfl | h1
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact (Finset.mem_singleton.mp h2) ▸
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        exact (Finset.mem_sdiff.mp hB').2 hw_ex
      · exact hz0S (hBS (hB'_sub hB'))
      · exact hz1S (hBS (hB'_sub hB'))
      · exact hz2S (hBS (hB'_sub hB'))
      · exact hz3S (hBS (hB'_sub hB'))
  have hv_not_pre : ∀ w ∈ pref9 ++ l2, w ≠ v := by
    intro w hw h; subst h
    rcases List.mem_append.mp hw with hp | hl
    · simp only [pref9, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h | h | h | h | h | h | h | h
      · exact huv h.symm
      · exact hz0S (h ▸ hBS hvB)
      · exact Finset.disjoint_left.mp hdisjAB (h ▸ ha1A) hvB
      · exact hz1S (h ▸ hBS hvB)
      · exact hb1v h.symm
      · exact hz2S (h ▸ hBS hvB)
      · exact hb2v h.symm
      · exact hz3S (h ▸ hBS hvB)
      · exact hb3v h.symm
    · rcases Finset.mem_union.mp (hl2_sub w hl) with hX2 | hB'
      · exact Finset.disjoint_left.mp hdisjSX2 (hBS hvB) hX2
      · exact (Finset.mem_sdiff.mp hB').2 (Finset.mem_insert_self _ _)
  have hcyc_nd : cyc.Nodup :=
    List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hpref9_nd, hl2_nd, hdisj_p9_l2⟩,
      List.nodup_singleton v, fun w hw y hy => (List.mem_singleton.mp hy) ▸ hv_not_pre w hw⟩
  have hp9_ch : pref9.IsChain R.Adj :=
    List.IsChain.cons_cons (hz0A u huA).symm
    (List.IsChain.cons_cons (hz0A a1 ha1A)
    (List.IsChain.cons_cons hz1a1.symm
    (List.IsChain.cons_cons hz1b1
    (List.IsChain.cons_cons hz2b1.symm
    (List.IsChain.cons_cons hz2b2
    (List.IsChain.cons_cons hz3b2.symm
    (List.IsChain.cons_cons hz3b3 (List.IsChain.singleton b3))))))))
  have hch1 : (pref9 ++ l2).IsChain R.Adj :=
    isChain_append_of_ne_nil (List.cons_ne_nil _ _) hl2_ne hp9_ch hl2_ch (by
      have hl9 : pref9.getLast (List.cons_ne_nil _ _) = b3 := by
        simp only [pref9, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
      rw [hl9, hl2_hd]; exact hy0b3.symm)
  have hcyc_ch : cyc.IsChain R.Adj :=
    isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hl2_ne) (List.cons_ne_nil _ _) hch1
      (List.IsChain.singleton v) (by rw [List.getLast_append_of_ne_nil _ hl2_ne, hl2_last]; exact hvy)
  have hclen : cyc.length = 2 * k + 1 := by
    have hp9len : pref9.length = 9 := by simp only [pref9, List.length_cons, List.length_nil]
    dsimp only [cyc]
    rw [List.length_append, List.length_append, hp9len, hl2_len, hX2card, List.length_singleton]
    clear * - hk13; omega
  refine cycle_of_list (by clear * - hk13; omega) cyc hclen hcyc_nd hcyc_ch ?_
  rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
      List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hl2_ne),
      List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
  exact hRuv.symm

/- ### 3. Main Subcase 2b Closure (`Ctx2b`, `close_R_2b`, `close_B_2b`, `run_2bi`, `run_2bii`, `subcase_2b_main`) -/

private abbrev CleanBip2 {N : ℕ} (k : ℕ) (R B : SimpleGraph (Fin N)) (S : Finset (Fin N)) : Prop :=
  ∃ V1 V2 : Finset (Fin N), V1 ⊆ S ∧ V2 ⊆ S ∧ Disjoint V1 V2 ∧ S.card ≤ V1.card + V2.card + 2 ∧
    V1.card ≤ 2 * k ∧ V2.card ≤ 2 * k ∧
    (((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v) ∧ (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v) ∧ (∀ u ∈ V1, ∀ v ∈ V2, R.Adj u v)) ∨
     ((∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → R.Adj u v) ∧ (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → R.Adj u v) ∧ (∀ u ∈ V1, ∀ v ∈ V2, B.Adj u v)))

private structure Ctx2b {N : ℕ} (k h eA dW g bcap : ℕ) (R B : SimpleGraph (Fin N))
    (S M W A B0 M1 M2 : Finset (Fin N)) (z0 y0 yg : Fin N) : Prop where
  hk13 : 13 ≤ k
  hh1 : h ≤ 1
  hSge : 2 * k + 3 ≤ S.card
  hWS : W ⊆ S
  hWcard : W.card = S.card - 2
  hdW_eq : dW = (S.card - h + 1) / 2 - 2
  hg_def : g = W.card - 2 * dW
  hg_eq : W.card = 2 * dW + g
  hg1 : 1 ≤ g
  hbcap_def : bcap = if eA = g + 2 ∧ h = 1 then 2 else g + 3 - eA
  hAcard : A.card = dW + eA
  hBcard : B0.card = W.card - A.card
  heAle : eA ≤ g + 2
  h3br_ar : W.card + 13 ≤ 3 * dW
  hAS : A ⊆ S
  hBS : B0 ⊆ S
  hdisjAB : Disjoint A B0
  hAB_un : A ∪ B0 = W
  hSM : Disjoint S M
  hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v
  hRB : ∀ u v, ¬ (R.Adj u v ∧ B.Adj u v)
  hM1M : M1 ⊆ M
  hM2M : M2 ⊆ M
  hdisjM12 : Disjoint M1 M2
  hz0M1 : z0 ∈ M1
  hy0M2 : y0 ∈ M2
  hygM2 : yg ∈ M2
  hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R)
  hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B)
  har : Arith2b k S.card h eA
  hcomp_R : ∀ (U : Finset (Fin N)), U ⊆ S → ∀ x ∈ M, U.card - (U.filter (B.Adj x)).card - h ≤ (U.filter (R.Adj x)).card
  hcomp_B : ∀ (U : Finset (Fin N)), U ⊆ S → ∀ x ∈ M, U.card - (U.filter (R.Adj x)).card - h ≤ (U.filter (B.Adj x)).card
  hz0_A_all : ∀ a ∈ A, R.Adj z0 a
  hz0_B_B : ∀ U ⊆ B0, U.card - h ≤ (U.filter (B.Adj z0)).card
  hy0_B_R : dW - 2 ≤ (B0.filter (R.Adj y0)).card
  hyg_B_R : dW - 2 ≤ (B0.filter (R.Adj yg)).card
  hy0_A_B : A.card - 2 - h ≤ (A.filter (B.Adj y0)).card
  hyg_A_B : A.card - 2 - h ≤ (A.filter (B.Adj yg)).card
  hz_maj : ∀ z ∈ M, dW ≤ (W.filter (R.Adj z)).card ∨ dW ≤ (W.filter (B.Adj z)).card
  hzR_comm : ∀ z ∈ M, z ∉ M1 → z ∉ M2 → dW ≤ (W.filter (R.Adj z)).card →
    2 ≤ (A.filter (fun a => R.Adj z a ∧ R.Adj z0 a)).card ∧
    2 ≤ (B0.filter (fun b => R.Adj z b ∧ R.Adj y0 b)).card
  hzB_comm : ∀ z ∈ M, z ∉ M1 → z ∉ M2 → dW ≤ (W.filter (B.Adj z)).card →
    2 ≤ (A.filter (fun a => B.Adj z a ∧ B.Adj y0 a)).card ∧
    2 ≤ (B0.filter (fun b => B.Adj z b ∧ B.Adj z0 b)).card
  hM1_R_A : ∀ x ∈ M1, A.card - (g + 4) ≤ (A.filter (R.Adj x)).card
  hM1_R_B : ∀ x ∈ M1, (B0.filter (R.Adj x)).card ≤ g + 4 - eA
  hM1_B_B : ∀ x ∈ M1, B0.card - (g + 4 + h - eA) ≤ (B0.filter (B.Adj x)).card
  hM2_R_B : ∀ y ∈ M2, B0.card - (bcap + h) ≤ (B0.filter (R.Adj y)).card
  hM2_B_A : ∀ y ∈ M2, A.card - (min (g + 4) (max 3 (2 + h + eA)) + h) ≤ (A.filter (B.Adj y)).card

private lemma close_R_2b {N k h eA dW g bcap : ℕ} {R B : SimpleGraph (Fin N)}
    {S M W A B0 M1 M2 : Finset (Fin N)} {z0 y0 yg : Fin N}
    (ctx : Ctx2b k h eA dW g bcap R B S M W A B0 M1 M2 z0 y0 yg)
    (A'' : Finset (Fin N)) (y_last : Fin N)
    (hA''sub : A'' ⊆ A) (hA''ge : A.card - (g + 4) ≤ A''.card)
    (hM1_pad2 : A''.card ≤ k → 2 ≤ M1.card)
    (hM1_pad3 : A''.card + 2 ≤ k → 3 ≤ M1.card ∨ (∃ z_pad ∈ M, z_pad ∉ M1 ∧ 6 ≤ ((B0.filter (R.Adj y_last)).filter (B.Adj z_pad)).card ∧ 2 ≤ M1.card))
    (hyB_ge : dW - 2 ≤ (B0.filter (R.Adj y_last)).card)
    (hBlue : ∀ u ∈ A'', ∀ v ∈ B0.filter (R.Adj y_last), B.Adj u v) :
    CleanBip2 k R B S := by
  set B'' := B0.filter (R.Adj y_last)
  have hdW : dW2b S.card h = dW := ctx.hdW_eq.symm
  have hg : g2b S.card h = g := by dsimp only [g2b]; rw [← ctx.hWcard, hdW, ctx.hg_def]
  have hwA : wA2b S.card h eA = A.card := by dsimp only [wA2b]; rw [hdW, ctx.hAcard]
  have hB''_k1 : k + 1 ≤ B''.card := by have := ctx.har.hBppR_k1; rw [hdW] at this; omega
  have hA''_ge3 : 3 ≤ A''.card := by have := ctx.har.hdA1_ge3; rw [hwA, hg] at this; omega
  have hAB_sum : 2 * k - 1 ≤ A''.card + B''.card := by
    have := ctx.har.hsum_R; rw [hwA, hdW, hg] at this; omega
  refine close_monochromatic_bip (B0 := B'') (by have := ctx.hk13; omega) ctx.hnoR ctx.hnoB ctx.hS_cov ctx.hRB ctx.hSge
    (hA''sub.trans ctx.hAS) ((Finset.filter_subset _ B0 : B'' ⊆ B0).trans ctx.hBS)
    (ctx.hdisjAB.mono hA''sub (Finset.filter_subset _ B0 : B'' ⊆ B0)) hB''_k1 hA''_ge3 hAB_sum hBlue ?_
  intro hA''le
  let t := k + 1 - A''.card
  have ht1 : 1 ≤ t := by omega
  have ht3 : t ≤ 3 := by have := ctx.har.htR_le3; rw [hwA, hg] at this; omega
  have hpad_ar := ctx.har.hpad_R
  rw [hwA, hdW, hg] at hpad_ar
  have hpad_ar' : t + 3 ≤ (dW - 2) - (g + 4 + h - eA) ∧ t + 2 ≤ (dW - 2) - h - (g + 4 + h - eA) := by
    rcases hpad_ar with h0 | ⟨h1, h2⟩
    · exfalso; omega
    · exact ⟨by omega, by omega⟩
  have hB''_M1_deg : ∀ x ∈ M1, B''.card - (g + 4 + h - eA) ≤ (B''.filter (B.Adj x)).card := fun x hx => by
    have h1 := ctx.hM1_R_B x hx
    have h2 := ctx.hcomp_B B'' ((Finset.filter_subset _ B0 : B'' ⊆ B0).trans ctx.hBS) x (ctx.hM1M hx)
    have h3 : (B''.filter (R.Adj x)).card ≤ (B0.filter (R.Adj x)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ B0))
    have := ctx.heAle
    omega
  have hcomm_z0 : ∀ x : Fin N, (B''.filter (B.Adj x)).card - h ≤ (B''.filter (fun b => B.Adj z0 b ∧ B.Adj x b)).card := fun x => by
    have hu := Finset.card_union_add_card_inter (B''.filter (B.Adj z0)) (B''.filter (B.Adj x))
    have hle : (B''.filter (B.Adj z0) ∪ B''.filter (B.Adj x)).card ≤ B''.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ B'') (Finset.filter_subset _ B''))
    have heq : B''.filter (B.Adj z0) ∩ B''.filter (B.Adj x) = B''.filter (fun b => B.Adj z0 b ∧ B.Adj x b) := by
      ext b; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
    have h0 := ctx.hz0_B_B B'' (Finset.filter_subset _ B0)
    rw [heq] at hu; omega
  by_cases hM1_ge_t : t ≤ M1.card
  · obtain ⟨P0, hP0sub, hP0card⟩ := Finset.exists_subset_card_eq (by rw [Finset.card_erase_of_mem ctx.hz0M1]; omega : t - 1 ≤ (M1.erase z0).card)
    let P := insert z0 P0
    have hz0_notP0 : z0 ∉ P0 := fun h => (Finset.mem_erase.mp (hP0sub h)).1 rfl
    have hPM1 : P ⊆ M1 := Finset.insert_subset_iff.mpr ⟨ctx.hz0M1, hP0sub.trans (Finset.erase_subset _ _)⟩
    have hPcard : P.card = t := by rw [Finset.card_insert_of_notMem hz0_notP0, hP0card]; omega
    refine ⟨P, (ctx.hSM.mono_right (hPM1.trans ctx.hM1M)).symm, hPcard,
      fun x hx => by have := hB''_M1_deg x (hPM1 hx); omega,
      Or.inr ⟨by omega, z0, Finset.mem_insert_self _ _, fun x hx _ => by
        have := hB''_M1_deg x (hPM1 hx); have := hcomm_z0 x; omega⟩⟩
  · have hM1_2 : 2 ≤ M1.card := hM1_pad2 hA''le
    have hA''_le2 : A''.card + 2 ≤ k := by omega
    rcases hM1_pad3 hA''_le2 with h3 | ⟨z_pad, hz_M, hz_notM1, hz_deg6, _⟩
    · exfalso; omega
    · have hM1_eq2 : M1.card = 2 := by omega
      have ht_eq3 : t = 3 := by omega
      let P := insert z_pad M1
      have hPM : P ⊆ M := Finset.insert_subset_iff.mpr ⟨hz_M, ctx.hM1M⟩
      have hPcard : P.card = t := by rw [Finset.card_insert_of_notMem hz_notM1, hM1_eq2, ht_eq3]
      refine ⟨P, (ctx.hSM.mono_right hPM).symm, hPcard, fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · omega
          · have := hB''_M1_deg x hx1; omega,
        Or.inr ⟨by omega, z0, Finset.mem_insert_of_mem ctx.hz0M1, fun x hx _ => by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · have := hcomm_z0 x; have := ctx.hh1; omega
          · have := hB''_M1_deg x hx1; have := hcomm_z0 x; omega⟩⟩

private lemma close_B_2b {N k h eA dW g bcap : ℕ} {R B : SimpleGraph (Fin N)}
    {S M W A B0 M1 M2 : Finset (Fin N)} {z0 y0 yg : Fin N}
    (ctx : Ctx2b k h eA dW g bcap R B S M W A B0 M1 M2 z0 y0 yg)
    (B'' : Finset (Fin N)) (y_last : Fin N)
    (hB''sub : B'' ⊆ B0) (hB''ge : B0.card - (g + 4 + h - eA) ≤ B''.card)
    (hM1_pad : B''.card ≤ k → 2 ≤ M1.card)
    (hyA_ge : A.card - 2 - h ≤ (A.filter (B.Adj y_last)).card)
    (hRed : ∀ u ∈ A.filter (B.Adj y_last), ∀ v ∈ B'', R.Adj u v) :
    CleanBip2 k R B S := by
  set A'' := A.filter (B.Adj y_last)
  have hdW : dW2b S.card h = dW := ctx.hdW_eq.symm
  have hg : g2b S.card h = g := by dsimp only [g2b]; rw [← ctx.hWcard, hdW, ctx.hg_def]
  have hwA : wA2b S.card h eA = A.card := by dsimp only [wA2b]; rw [hdW, ctx.hAcard]
  have hwB : wB2b S.card h eA = B0.card := by dsimp only [wB2b]; rw [← ctx.hWcard, hwA, ctx.hBcard]
  have hA''_k1 : k + 1 ≤ A''.card := by have := ctx.har.hAppB_k1; rw [hwA] at this; omega
  have hB''_ge3 : 3 ≤ B''.card := by have := ctx.har.hdB1_ge3; rw [hwB, hg] at this; omega
  have hAB_sum : 2 * k - 1 ≤ B''.card + A''.card := by
    have := ctx.har.hsum_B; rw [hwB, hwA, hg] at this; omega
  obtain ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7⟩ :=
    close_monochromatic_bip (R := B) (B := R) (B0 := A'') (by have := ctx.hk13; omega) ctx.hnoB ctx.hnoR
      (fun u hu v hv hne => (ctx.hS_cov u hu v hv hne).symm)
      (fun u v ⟨h1, h2⟩ => ctx.hRB u v ⟨h2, h1⟩) ctx.hSge (hB''sub.trans ctx.hBS)
      ((Finset.filter_subset _ A : A'' ⊆ A).trans ctx.hAS)
      (ctx.hdisjAB.mono (Finset.filter_subset _ A : A'' ⊆ A) hB''sub).symm hA''_k1 hB''_ge3 hAB_sum
      (fun b hb a ha => (hRed a ha b hb).symm) (by
        intro hB''le
        let t := k + 1 - B''.card
        have ht1 : 1 ≤ t := by omega
        have ht2 : t ≤ 2 := by have := ctx.har.htB_le2; rw [hwB, hg] at this; omega
        have hM1_2 : 2 ≤ M1.card := hM1_pad hB''le
        have hpad_ar := ctx.har.hpad_B
        rw [hwB, hwA, hg] at hpad_ar
        have hpad_ar' : t + 3 ≤ (A.card - 2 - h) - (g + 4) := by
          rcases hpad_ar with h0 | h1
          · exfalso; omega
          · omega
        obtain ⟨P0, hP0sub, hP0card⟩ := Finset.exists_subset_card_eq (by rw [Finset.card_erase_of_mem ctx.hz0M1]; omega : t - 1 ≤ (M1.erase z0).card)
        let P := insert z0 P0
        have hz0_notP0 : z0 ∉ P0 := fun h => (Finset.mem_erase.mp (hP0sub h)).1 rfl
        have hPM1 : P ⊆ M1 := Finset.insert_subset_iff.mpr ⟨ctx.hz0M1, hP0sub.trans (Finset.erase_subset _ _)⟩
        have hPcard : P.card = t := by rw [Finset.card_insert_of_notMem hz0_notP0, hP0card]; omega
        have hA''_M1_deg : ∀ x ∈ M1, A''.card - (g + 4) ≤ (A''.filter (R.Adj x)).card := fun x hx => by
          have h1 := ctx.hM1_R_A x hx
          have hsub : A.filter (R.Adj x) ⊆ A''.filter (R.Adj x) ∪ (A \ A'') := fun a ha => by
            by_cases ha' : a ∈ A''
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha', (Finset.mem_filter.mp ha).2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ha).1, ha'⟩)
          have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hleA : A''.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ A)
          have hsdiff : (A \ A'').card = A.card - A''.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ A)
          omega
        refine ⟨P, (ctx.hSM.mono_right (hPM1.trans ctx.hM1M)).symm, hPcard,
          fun x hx => by have := hA''_M1_deg x (hPM1 hx); omega,
          Or.inr ⟨by omega, z0, Finset.mem_insert_self _ _, fun x hx _ => by
            have heq : A''.filter (fun a => R.Adj z0 a ∧ R.Adj x a) = A''.filter (R.Adj x) := by
              ext a; simp only [Finset.mem_filter]; exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ctx.hz0_A_all a (Finset.filter_subset _ A h1), h2⟩⟩
            rw [heq]; have := hA''_M1_deg x (hPM1 hx); omega⟩⟩)
  exact ⟨V1, V2, h1, h2, h3, h4, h5, h6, h7.symm⟩

private lemma run_2bi {N k h eA dW g bcap : ℕ} {R B : SimpleGraph (Fin N)}
    {S M W A B0 M1 M2 : Finset (Fin N)} {z0 y0 yg : Fin N}
    (ctx : Ctx2b k h eA dW g bcap R B S M W A B0 M1 M2 z0 y0 yg)
    (X1' X2' : Finset (Fin N)) (y_last z : Fin N)
    (h1M : X1' ⊆ M1) (h2M : X2' ⊆ M2) (hz01 : z0 ∈ X1') (hy02 : y0 ∈ X2') (hyl2 : y_last ∈ X2')
    (hy1eq : X2'.card = 1 → y0 = y_last) (hy2ne : 2 ≤ X2'.card → y0 ≠ y_last)
    (hbonX1 : X2'.card = 1 → ∀ x ∈ X1', (B0.filter (R.Adj x)).card ≤ g + 3 - eA ∧ A.card - (g + 3) ≤ (A.filter (R.Adj x)).card)
    (hyB : dW - 2 ≤ (B0.filter (R.Adj y_last)).card) (hyA : A.card - 2 - h ≤ (A.filter (B.Adj y_last)).card)
    (hsum : X1'.card + X2'.card = k - 1) (hpadM1 : 2 ≤ X1'.card → 3 ≤ M1.card)
    (hzM : z ∈ M) (hz1 : z ∉ M1) (hz2 : z ∉ M2) :
    CleanBip2 k R B S := by
  have hdW : dW2b S.card h = dW := ctx.hdW_eq.symm
  have hg : g2b S.card h = g := by dsimp only [g2b]; rw [← ctx.hWcard, hdW, ctx.hg_def]
  have hwA : wA2b S.card h eA = A.card := by dsimp only [wA2b]; rw [hdW, ctx.hAcard]
  have hwB : wB2b S.card h eA = B0.card := by dsimp only [wB2b]; rw [← ctx.hWcard, hwA, ctx.hBcard]
  have hbcap : bcap2b S.card h eA = bcap := by dsimp only [bcap2b]; rw [hg, ctx.hbcap_def]
  have hg3 : g ≤ 3 := by
    have := ctx.hdW_eq; have := ctx.hWcard; have := ctx.hg_def; have := ctx.hh1; have := ctx.hSge; have := ctx.hk13; omega
  have hdW16 : 16 ≤ dW := by have := ctx.har.hBppR_k1; rw [hdW] at this; have := ctx.hk13; omega
  have hA16 : 16 ≤ A.card := by have := ctx.hAcard; omega
  have hB14 : 14 ≤ B0.card := by have := ctx.hBcard; have := ctx.hAcard; have := ctx.hg_eq; have := ctx.heAle; omega
  have hbcap6 : bcap ≤ 6 := by have := ctx.hbcap_def; split_ifs at this <;> omega
  have hh1 := ctx.hh1
  have heAle := ctx.heAle
  have hX1pos : 1 ≤ X1'.card := Finset.card_pos.mpr ⟨z0, hz01⟩
  have hX2pos : 1 ≤ X2'.card := Finset.card_pos.mpr ⟨y0, hy02⟩
  have hex_xf : ∃ xf ∈ X1', (X1'.card = 1 → xf = z0) ∧ (2 ≤ X1'.card → xf ≠ z0) := by
    by_cases h2 : 2 ≤ X1'.card
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hz01]; omega : 0 < (X1'.erase z0).card)
      exact ⟨x, Finset.mem_of_mem_erase hx, fun h => by omega, fun _ => (Finset.mem_erase.mp hx).1⟩
    · exact ⟨z0, hz01, fun _ => rfl, fun h => absurd h h2⟩
  obtain ⟨xf, hxf1, hxf_eq, hxf_ne⟩ := hex_xf
  have hhop := ctx.har.hhop_2bi X1'.card X2'.card hX1pos hX2pos hsum
  rw [hwA, hwB, hg, hbcap] at hhop
  have hdisj12' : Disjoint X1' X2' := ctx.hdisjM12.mono h1M h2M
  have hzS : z ∉ S := fun h => Finset.disjoint_left.mp ctx.hSM h hzM
  have hzX1' : z ∉ X1' := fun h => hz1 (h1M h)
  have hzX2' : z ∉ X2' := fun h => hz2 (h2M h)
  rcases ctx.hz_maj z hzM with hzR | hzB
  · obtain ⟨hzA_c, hzB_c⟩ := ctx.hzR_comm z hzM hz1 hz2 hzR
    let dAu := if X2'.card = 1 then A.card - (g + 3) else A.card - (g + 4)
    let dB2 := B0.card - (bcap + h)
    have hdegA' : 2 ≤ X1'.card → ∀ x ∈ X1', (dAu - 2) + 2 ≤ (A.filter (R.Adj x)).card := fun _ x hx => by
      dsimp only [dAu]; split_ifs with h1
      · have := (hbonX1 h1 x hx).2; omega
      · have := ctx.hM1_R_A x (h1M hx); omega
    have hdegB' : 2 ≤ X2'.card → ∀ y ∈ X2', (dB2 - 2) + 2 ≤ (B0.filter (R.Adj y)).card := fun _ y hy => by
      have := ctx.hM2_R_B y (h2M hy); dsimp only [dB2]; omega
    have hBlue := subcase_2b_i_cross (C1 := R) (C2 := B) (by have := ctx.hk13; omega) ctx.hnoR ctx.hS_cov ctx.hAS ctx.hBS ctx.hdisjAB
      (ctx.hSM.mono_right (h1M.trans ctx.hM1M)) (ctx.hSM.mono_right (h2M.trans ctx.hM2M)) hdisj12' hzS hzX1' hzX2'
      hz01 hxf1 hxf_eq hxf_ne hy02 hyl2 hy1eq hy2ne hsum hzA_c hzB_c hdegA' hdegB'
      (fun h2 => hopBool_sound h2 hhop.1) (fun h2 => hopBool_sound h2 hhop.2.1)
    refine close_R_2b ctx (A.filter (R.Adj xf)) y_last (Finset.filter_subset _ _) (ctx.hM1_R_A xf (h1M hxf1))
      (fun hAle => by
        by_cases h1 : X1'.card = 1
        · exfalso
          have heq : A.filter (R.Adj xf) = A := by rw [hxf_eq h1]; exact Finset.filter_true_of_mem ctx.hz0_A_all
          have hAk1 : k + 1 ≤ A.card := by have := ctx.har.hBppR_k1; rw [hdW] at this; have := ctx.hAcard; omega
          rw [heq] at hAle; omega
        · exact (by omega : 2 ≤ X1'.card).trans (Finset.card_le_card h1M))
      (fun hAle2 => by
        by_cases h1 : X1'.card = 1
        · exfalso
          have heq : A.filter (R.Adj xf) = A := by rw [hxf_eq h1]; exact Finset.filter_true_of_mem ctx.hz0_A_all
          have hAk1 : k + 1 ≤ A.card := by have := ctx.har.hBppR_k1; rw [hdW] at this; have := ctx.hAcard; omega
          rw [heq] at hAle2; omega
        · exact Or.inl (hpadM1 (by omega)))
      hyB hBlue
  · obtain ⟨hzA_c, hzB_c⟩ := ctx.hzB_comm z hzM hz1 hz2 hzB
    let dBu := if X2'.card = 1 then B0.card - (g + 3 + h - eA) else B0.card - (g + 4 + h - eA)
    let dA2 := A.card - (min (g + 4) (max 3 (2 + h + eA)) + h)
    have hdegA' : 2 ≤ X2'.card → ∀ y ∈ X2', (dA2 - 2) + 2 ≤ (A.filter (B.Adj y)).card := fun _ y hy => by
      have := ctx.hM2_B_A y (h2M hy); dsimp only [dA2]; omega
    have hdegB' : 2 ≤ X1'.card → ∀ x ∈ X1', (dBu - 2) + 2 ≤ (B0.filter (B.Adj x)).card := fun _ x hx => by
      dsimp only [dBu]; split_ifs with h1
      · have hR := (hbonX1 h1 x hx).1; have hC := ctx.hcomp_B B0 ctx.hBS x (ctx.hM1M (h1M hx)); omega
      · have := ctx.hM1_B_B x (h1M hx); omega
    have hRed := subcase_2b_i_cross (C1 := B) (C2 := R) (by have := ctx.hk13; omega) ctx.hnoB
      (fun u hu v hv hne => (ctx.hS_cov u hu v hv hne).symm) ctx.hAS ctx.hBS ctx.hdisjAB
      (ctx.hSM.mono_right (h2M.trans ctx.hM2M)) (ctx.hSM.mono_right (h1M.trans ctx.hM1M)) hdisj12'.symm hzS hzX2' hzX1'
      hy02 hyl2 (fun h => (hy1eq h).symm) (fun h => (hy2ne h).symm) hz01 hxf1
      (fun h => (hxf_eq h).symm) (fun h => (hxf_ne h).symm) (by omega) hzA_c hzB_c hdegA' hdegB'
      (fun h2 => hopBool_sound h2 hhop.2.2.2) (fun h2 => hopBool_sound h2 hhop.2.2.1)
    refine close_B_2b ctx (B0.filter (B.Adj xf)) y_last (Finset.filter_subset _ _) (ctx.hM1_B_B xf (h1M hxf1)) ?_ hyA hRed
    intro hBle
    by_cases h1 : X1'.card = 1
    · exfalso
      have hB1 : B0.card - h ≤ (B0.filter (B.Adj xf)).card := by rw [hxf_eq h1]; exact ctx.hz0_B_B B0 (Finset.Subset.refl _)
      have hwB1 : k + 1 ≤ B0.card - h := by have := ctx.har.hwB_h_k1; rw [hwB] at this; exact this
      omega
    · exact (hpadM1 (by omega)).trans' (by omega)

set_option maxHeartbeats 800000 in
private lemma run_2bii {N k h eA dW g bcap : ℕ} {R B : SimpleGraph (Fin N)}
    {S M W A B0 M1 M2 : Finset (Fin N)} {z0 y0 yg : Fin N}
    (ctx : Ctx2b k h eA dW g bcap R B S M W A B0 M1 M2 z0 y0 yg)
    (X1' X2' : Finset (Fin N))
    (h1M : X1' ⊆ M1) (h2M : X2' ⊆ M2) (hz01 : z0 ∈ X1') (hy02 : y0 ∈ X2') (hyg2 : yg ∈ X2')
    (hX2_2 : 2 ≤ X2'.card) (hy0g : y0 ≠ yg)
    (hsum : X1'.card + X2'.card = k - 2) (hbr5 : 5 ≤ (M \ (M1 ∪ M2)).card)
    (hpad_case : 2 ≤ X1'.card → 3 ≤ M1.card ∨ (X1'.card = 2 ∧ M1.card = 2 ∧ X2'.card = k - 4)) :
    CleanBip2 k R B S := by
  have hdW : dW2b S.card h = dW := ctx.hdW_eq.symm
  have hg : g2b S.card h = g := by dsimp only [g2b]; rw [← ctx.hWcard, hdW, ctx.hg_def]
  have hwA : wA2b S.card h eA = A.card := by dsimp only [wA2b]; rw [hdW, ctx.hAcard]
  have hwB : wB2b S.card h eA = B0.card := by dsimp only [wB2b]; rw [← ctx.hWcard, hwA, ctx.hBcard]
  have hbcap : bcap2b S.card h eA = bcap := by dsimp only [bcap2b]; rw [hg, ctx.hbcap_def]
  have hg3 : g ≤ 3 := by
    have := ctx.hdW_eq; have := ctx.hWcard; have := ctx.hg_def; have := ctx.hh1; have := ctx.hSge; have := ctx.hk13; omega
  have hdW16 : 16 ≤ dW := by have := ctx.har.hBppR_k1; rw [hdW] at this; have := ctx.hk13; omega
  have hA16 : 16 ≤ A.card := by have := ctx.hAcard; omega
  have hB14 : 14 ≤ B0.card := by have := ctx.hBcard; have := ctx.hAcard; have := ctx.hg_eq; have := ctx.heAle; omega
  have hbcap6 : bcap ≤ 6 := by have := ctx.hbcap_def; split_ifs at this <;> omega
  have hh1 := ctx.hh1
  have heAle := ctx.heAle
  have hX1pos : 1 ≤ X1'.card := Finset.card_pos.mpr ⟨z0, hz01⟩
  have hX2pos : 1 ≤ X2'.card := by omega
  have hex_xf : ∃ xf ∈ X1', (X1'.card = 1 → xf = z0) ∧ (2 ≤ X1'.card → xf ≠ z0) := by
    by_cases h2 : 2 ≤ X1'.card
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hz01]; omega : 0 < (X1'.erase z0).card)
      exact ⟨x, Finset.mem_of_mem_erase hx, fun h => by omega, fun _ => (Finset.mem_erase.mp hx).1⟩
    · exact ⟨z0, hz01, fun _ => rfl, fun h => absurd h h2⟩
  obtain ⟨xf, hxf1, hxf_eq, hxf_ne⟩ := hex_xf
  have hhop := ctx.har.hhop_2bii X1'.card X2'.card hX1pos hX2pos hsum
  rw [hwA, hwB, hg, hbcap] at hhop
  have hdisj12' : Disjoint X1' X2' := ctx.hdisjM12.mono h1M h2M
  set Br := M \ (M1 ∪ M2)
  set BrR := Br.filter (fun z => dW ≤ (W.filter (R.Adj z)).card)
  set BrB := Br.filter (fun z => dW ≤ (W.filter (B.Adj z)).card)
  have hBr_cov : Br ⊆ BrR ∪ BrB := fun z hz => by
    rcases ctx.hz_maj z (Finset.mem_sdiff.mp hz).1 with hR | hB
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hR⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hB⟩)
  have hBr_sum : Br.card ≤ BrR.card + BrB.card := (Finset.card_le_card hBr_cov).trans (Finset.card_union_le _ _)
  have hex_triple : ∀ (T : Finset (Fin N)), 3 ≤ T.card →
      ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c := fun T hT => by
    obtain ⟨a, ha, b, hb, hab⟩ := exists_two_mem (by omega : 2 ≤ T.card)
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩), Finset.card_erase_of_mem ha]; omega : 0 < ((T.erase a).erase b).card)
    exact ⟨a, ha, b, hb, c, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc), hab,
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1.symm, (Finset.mem_erase.mp hc).1.symm⟩
  have hnot12 : ∀ z ∈ Br, z ∈ M ∧ z ∉ M1 ∧ z ∉ M2 := fun z hz =>
    ⟨(Finset.mem_sdiff.mp hz).1, fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ h),
     fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ h)⟩
  by_cases hBrR3 : 3 ≤ BrR.card
  · obtain ⟨u1, hu1, u2, hu2, u3, hu3, h12, h13, h23⟩ := hex_triple BrR hBrR3
    obtain ⟨z1, z2, hpair, hcomm3⟩ := three_bridges_pair_comm3 ctx.hAB_un
      (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hu3).2 ctx.h3br_ar
    have hz12_prop : z1 ∈ BrR ∧ z2 ∈ BrR ∧ z1 ≠ z2 := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hu1, hu2, h12⟩
      · exact ⟨hu1, hu3, h13⟩
      · exact ⟨hu2, hu3, h23⟩
    obtain ⟨hz1R, hz2R, hz12ne⟩ := hz12_prop
    obtain ⟨hz1M, hz1_1, hz1_2⟩ := hnot12 z1 (Finset.filter_subset _ _ hz1R)
    obtain ⟨hz2M, hz2_1, hz2_2⟩ := hnot12 z2 (Finset.filter_subset _ _ hz2R)
    obtain ⟨hz1A_c, _⟩ := ctx.hzR_comm z1 hz1M hz1_1 hz1_2 (Finset.mem_filter.mp hz1R).2
    obtain ⟨_, hz2B_c⟩ := ctx.hzR_comm z2 hz2M hz2_1 hz2_2 (Finset.mem_filter.mp hz2R).2
    have hBlue : ∀ u ∈ A.filter (R.Adj xf), ∀ v ∈ B0.filter (R.Adj yg), B.Adj u v := by
      rcases hcomm3 with hA3 | hB3
      · refine subcase_2b_ii_cross_A (C1 := R) (C2 := B) (by have := ctx.hk13; omega) ctx.hnoR ctx.hS_cov ctx.hAS ctx.hBS ctx.hdisjAB
          (ctx.hSM.mono_right (h1M.trans ctx.hM1M)) (ctx.hSM.mono_right (h2M.trans ctx.hM2M)) hdisj12'
          hz12ne (fun h => Finset.disjoint_left.mp ctx.hSM h hz1M) (fun h => Finset.disjoint_left.mp ctx.hSM h hz2M)
          (fun h => hz1_1 (h1M h)) (fun h => hz1_2 (h2M h)) (fun h => hz2_1 (h1M h)) (fun h => hz2_2 (h2M h))
          hz01 hxf1 hxf_eq hxf_ne hy02 hyg2 (fun h => by omega) (fun _ => hy0g) hsum hz1A_c hA3 hz2B_c
          (dA := A.card - (g + 4) - 3) (dB := B0.card - (bcap + h) - 2)
          (fun _ x hx => by have := ctx.hM1_R_A x (h1M hx); omega)
          (fun _ y hy => by have := ctx.hM2_R_B y (h2M hy); omega)
          (fun h2 => by
            have h1 := hhop.1; simp only [show X2'.card ≠ 1 by omega, ↓reduceIte] at h1
            exact hopBool_sound h2 h1)
          (fun h2 => hopBool_sound h2 hhop.2.1)
      · have hB3' : 3 ≤ (B0.filter (fun b => R.Adj z2 b ∧ R.Adj z1 b)).card := by
          have heq : B0.filter (fun b => R.Adj z2 b ∧ R.Adj z1 b) = B0.filter (fun b => R.Adj z1 b ∧ R.Adj z2 b) := by
            ext b; simp only [Finset.mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
          rw [heq]; exact hB3
        have hSw := subcase_2b_ii_cross_A (C1 := R) (C2 := B) (by have := ctx.hk13; omega) ctx.hnoR ctx.hS_cov ctx.hBS ctx.hAS ctx.hdisjAB.symm
          (ctx.hSM.mono_right (h2M.trans ctx.hM2M)) (ctx.hSM.mono_right (h1M.trans ctx.hM1M)) hdisj12'.symm
          hz12ne.symm (fun h => Finset.disjoint_left.mp ctx.hSM h hz2M) (fun h => Finset.disjoint_left.mp ctx.hSM h hz1M)
          (fun h => hz2_2 (h2M h)) (fun h => hz2_1 (h1M h)) (fun h => hz1_2 (h2M h)) (fun h => hz1_1 (h1M h))
          hy02 hyg2 (fun h => by omega) (fun _ => hy0g.symm) hz01 hxf1 (fun h => (hxf_eq h).symm)
          (fun h => (hxf_ne h).symm) (by omega) hz2B_c hB3' hz1A_c
          (dA := B0.card - (bcap + h) - 3) (dB := A.card - (g + 4) - 2)
          (fun _ y hy => by have := ctx.hM2_R_B y (h2M hy); omega)
          (fun _ x hx => by have := ctx.hM1_R_A x (h1M hx); omega)
          (fun h2 => hopBool_sound h2 hhop.2.2.2.1)
          (fun h2 => by
            have h1 := hhop.2.2.1; simp only [show X2'.card ≠ 1 by omega, ↓reduceIte] at h1
            exact hopBool_sound h2 h1)
        exact fun u hu v hv => (hSw v hv u hu).symm
    by_cases hneed_corner : (A.filter (R.Adj xf)).card + 2 ≤ k ∧ M1.card ≤ 2 ∧
        ¬ ∃ z_pad ∈ BrR, 6 ≤ ((B0.filter (R.Adj yg)).filter (B.Adj z_pad)).card
    · obtain ⟨hAle2, hM1le2, hno_zpad⟩ := hneed_corner
      push Not at hno_zpad
      have hX1_2 : 2 ≤ X1'.card := by
        by_contra h1
        have heq : A.filter (R.Adj xf) = A := by rw [hxf_eq (by omega)]; exact Finset.filter_true_of_mem ctx.hz0_A_all
        have hAk1 : k + 1 ≤ A.card := by have := ctx.har.hBppR_k1; rw [hdW] at this; have := ctx.hAcard; omega
        rw [heq] at hAle2; omega
      have hcorner_eq : X1'.card = 2 ∧ M1.card = 2 ∧ X2'.card = k - 4 := by
        rcases hpad_case hX1_2 with h3 | hc
        · omega
        · exact hc
      have htr_ar := ctx.har.htR_corner
      rw [hwA, hwB, hdW, hg, hbcap] at htr_ar
      have ht3_true : k + 1 ≤ A.card ∧ 3 ≤ (dW - 2) - 12 ∧ hopBool (k - 4) (B0.card - 4) (B0.card - (bcap + h) - 4) = true := by
        rcases htr_ar with hle2 | hok
        · exfalso; have := ctx.hM1_R_A xf (h1M hxf1); omega
        · exact hok
      set B'' := B0.filter (R.Adj yg)
      have hBrR_R : ∀ z ∈ BrR, B''.card - 6 ≤ (B''.filter (R.Adj z)).card := fun z hz => by
        have h1 := hno_zpad z hz
        have h2 := ctx.hcomp_R B'' ((Finset.filter_subset _ _).trans ctx.hBS) z (hnot12 z (Finset.filter_subset _ _ hz)).1
        omega
      have hpair_B3 : ∀ a ∈ BrR, ∀ b ∈ BrR, 3 ≤ (B0.filter (fun w => R.Adj a w ∧ R.Adj b w)).card := fun a ha b hb => by
        have h1 := hBrR_R a ha; have h2 := hBrR_R b hb
        have hu := Finset.card_union_add_card_inter (B''.filter (R.Adj a)) (B''.filter (R.Adj b))
        have hle : (B''.filter (R.Adj a) ∪ B''.filter (R.Adj b)).card ≤ B''.card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ B'') (Finset.filter_subset _ B''))
        have hsub : B''.filter (R.Adj a) ∩ B''.filter (R.Adj b) ⊆ B0.filter (fun w => R.Adj a w ∧ R.Adj b w) := fun w hw => by
          have h1w := Finset.mem_filter.mp (Finset.mem_inter.mp hw).1
          have h2w := Finset.mem_filter.mp (Finset.mem_inter.mp hw).2
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1w.1).1, h1w.2, h2w.2⟩
        have h3 := Finset.card_le_card hsub; have hB''ge : dW - 2 ≤ B''.card := ctx.hyg_B_R; omega
      have hu1A2 : 2 ≤ (A.filter (R.Adj u1)).card := by
        obtain ⟨hM, h1, h2⟩ := hnot12 u1 (Finset.filter_subset _ _ hu1)
        have h := (ctx.hzR_comm u1 hM h1 h2 (Finset.mem_filter.mp hu1).2).1
        have hsub : A.filter (fun a => R.Adj u1 a ∧ R.Adj z0 a) ⊆ A.filter (R.Adj u1) := fun a ha =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1⟩
        exact h.trans (Finset.card_le_card hsub)
      have hu3y4 : 4 ≤ (B0.filter (fun b => R.Adj u3 b ∧ R.Adj y0 b)).card := by
        have h1 := hBrR_R u3 hu3
        have hsub1 : B''.filter (R.Adj u3) ⊆ B0.filter (R.Adj u3) :=
          Finset.filter_subset_filter _ (Finset.filter_subset _ _)
        have hB''ge : dW - 2 ≤ B''.card := ctx.hyg_B_R
        have hu3B : dW - 8 ≤ (B0.filter (R.Adj u3)).card := (by omega : dW - 8 ≤ (B''.filter (R.Adj u3)).card).trans (Finset.card_le_card hsub1)
        have hu := Finset.card_union_add_card_inter (B0.filter (R.Adj u3)) (B0.filter (R.Adj y0))
        have hle : (B0.filter (R.Adj u3) ∪ B0.filter (R.Adj y0)).card ≤ B0.card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ B0) (Finset.filter_subset _ B0))
        have heq : B0.filter (R.Adj u3) ∩ B0.filter (R.Adj y0) = B0.filter (fun b => R.Adj u3 b ∧ R.Adj y0 b) := by
          ext b; simp only [Finset.mem_inter, Finset.mem_filter]
          exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩⟩
        have := ctx.hy0_B_R; have := ctx.hBcard; have := ctx.hAcard; have := ctx.hg_eq; have := ctx.heAle
        rw [heq] at hu; omega
      obtain ⟨hu1M, hu1_1, hu1_2⟩ := hnot12 u1 (Finset.filter_subset _ _ hu1)
      obtain ⟨hu2M, hu2_1, hu2_2⟩ := hnot12 u2 (Finset.filter_subset _ _ hu2)
      obtain ⟨hu3M, hu3_1, hu3_2⟩ := hnot12 u3 (Finset.filter_subset _ _ hu3)
      have hBlue_full := subcase_2b_3bridge_cross ctx.hk13 ctx.hnoR ctx.hS_cov ctx.hAS ctx.hBS ctx.hdisjAB
        (ctx.hSM.mono_right (h2M.trans ctx.hM2M))
        (fun h => Finset.disjoint_left.mp ctx.hSM h (ctx.hM1M ctx.hz0M1))
        (fun h => Finset.disjoint_left.mp ctx.hdisjM12 ctx.hz0M1 (h2M h)) ctx.hz0_A_all
        hy02 hyg2 hy0g hcorner_eq.2.2
        (fun h => Finset.disjoint_left.mp ctx.hSM h hu1M) (fun h => Finset.disjoint_left.mp ctx.hSM h hu2M)
        (fun h => Finset.disjoint_left.mp ctx.hSM h hu3M)
        (fun h => hu1_2 (h2M h)) (fun h => hu2_2 (h2M h)) (fun h => hu3_2 (h2M h))
        (fun h => hu1_1 (h ▸ ctx.hz0M1)) (fun h => hu2_1 (h ▸ ctx.hz0M1)) (fun h => hu3_1 (h ▸ ctx.hz0M1))
        h12 h13 h23 hu1A2 (hpair_B3 u1 hu1 u2 hu2) (hpair_B3 u2 hu2 u3 hu3) hu3y4
        (fun y hy => by have := ctx.hM2_R_B y (h2M hy); omega) ht3_true.2.2
      exact close_R_2b ctx A yg (Finset.Subset.refl _) (by omega)
        (fun h => absurd ht3_true.1 (by omega)) (fun h => absurd ht3_true.1 (by omega)) ctx.hyg_B_R hBlue_full
    · refine close_R_2b ctx (A.filter (R.Adj xf)) yg (Finset.filter_subset _ _) (ctx.hM1_R_A xf (h1M hxf1))
        (fun hAle => by
          by_cases hX1_1 : X1'.card = 1
          · exfalso
            have heq : A.filter (R.Adj xf) = A := by rw [hxf_eq hX1_1]; exact Finset.filter_true_of_mem ctx.hz0_A_all
            have hAk1 : k + 1 ≤ A.card := by have := ctx.har.hBppR_k1; rw [hdW] at this; have := ctx.hAcard; omega
            rw [heq] at hAle; omega
          · exact (by omega : 2 ≤ X1'.card).trans (Finset.card_le_card h1M))
        (fun hAle2 => by
          by_cases hM3 : 3 ≤ M1.card
          · exact Or.inl hM3
          · by_cases hX1_1 : X1'.card = 1
            · exfalso
              have heq : A.filter (R.Adj xf) = A := by rw [hxf_eq hX1_1]; exact Finset.filter_true_of_mem ctx.hz0_A_all
              have hAk1 : k + 1 ≤ A.card := by have := ctx.har.hBppR_k1; rw [hdW] at this; have := ctx.hAcard; omega
              rw [heq] at hAle2; omega
            · push Not at hneed_corner
              obtain ⟨z_pad, hz_padR, hz_deg6⟩ := hneed_corner hAle2 (by omega)
              obtain ⟨hzM, hz1, _⟩ := hnot12 z_pad (Finset.filter_subset _ _ hz_padR)
              have hM1_2 : 2 ≤ M1.card := (by omega : 2 ≤ X1'.card).trans (Finset.card_le_card h1M)
              exact Or.inr ⟨z_pad, hzM, hz1, hz_deg6, hM1_2⟩)
        ctx.hyg_B_R hBlue
  · have hBrB3 : 3 ≤ BrB.card := by omega
    obtain ⟨u1, hu1, u2, hu2, u3, hu3, h12, h13, h23⟩ := hex_triple BrB hBrB3
    obtain ⟨z1, z2, hpair, hcomm3⟩ := three_bridges_pair_comm3 ctx.hAB_un
      (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hu3).2 ctx.h3br_ar
    have hz12_prop : z1 ∈ BrB ∧ z2 ∈ BrB ∧ z1 ≠ z2 := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hu1, hu2, h12⟩
      · exact ⟨hu1, hu3, h13⟩
      · exact ⟨hu2, hu3, h23⟩
    obtain ⟨hz1B, hz2B, hz12ne⟩ := hz12_prop
    obtain ⟨hz1M, hz1_1, hz1_2⟩ := hnot12 z1 (Finset.filter_subset _ _ hz1B)
    obtain ⟨hz2M, hz2_1, hz2_2⟩ := hnot12 z2 (Finset.filter_subset _ _ hz2B)
    obtain ⟨hz1A_c, _⟩ := ctx.hzB_comm z1 hz1M hz1_1 hz1_2 (Finset.mem_filter.mp hz1B).2
    obtain ⟨_, hz2B_c⟩ := ctx.hzB_comm z2 hz2M hz2_1 hz2_2 (Finset.mem_filter.mp hz2B).2
    have hRed : ∀ u ∈ A.filter (B.Adj yg), ∀ v ∈ B0.filter (B.Adj xf), R.Adj u v := by
      rcases hcomm3 with hA3 | hB3
      · refine subcase_2b_ii_cross_A (C1 := B) (C2 := R) (by have := ctx.hk13; omega) ctx.hnoB
          (fun u hu v hv hne => (ctx.hS_cov u hu v hv hne).symm) ctx.hAS ctx.hBS ctx.hdisjAB
          (ctx.hSM.mono_right (h2M.trans ctx.hM2M)) (ctx.hSM.mono_right (h1M.trans ctx.hM1M)) hdisj12'.symm
          hz12ne (fun h => Finset.disjoint_left.mp ctx.hSM h hz1M) (fun h => Finset.disjoint_left.mp ctx.hSM h hz2M)
          (fun h => hz1_2 (h2M h)) (fun h => hz1_1 (h1M h)) (fun h => hz2_2 (h2M h)) (fun h => hz2_1 (h1M h))
          hy02 hyg2 (fun h => by omega) (fun _ => hy0g.symm) hz01 hxf1
          (fun h => (hxf_eq h).symm) (fun h => (hxf_ne h).symm) (by omega) hz1A_c hA3 hz2B_c
          (dA := A.card - (min (g + 4) (max 3 (2 + h + eA)) + h) - 3)
          (dB := B0.card - (g + 4 + h - eA) - 2)
          (fun _ y hy => by have := ctx.hM2_B_A y (h2M hy); omega)
          (fun _ x hx => by have := ctx.hM1_B_B x (h1M hx); omega)
          (fun h2 => hopBool_sound h2 hhop.2.2.2.2.2.2.2)
          (fun h2 => by
            have h1 := hhop.2.2.2.2.2.2.1; simp only [show X2'.card ≠ 1 by omega, ↓reduceIte] at h1
            exact hopBool_sound h2 h1)
      · have hB3' : 3 ≤ (B0.filter (fun b => B.Adj z2 b ∧ B.Adj z1 b)).card := by
          have heq : B0.filter (fun b => B.Adj z2 b ∧ B.Adj z1 b) = B0.filter (fun b => B.Adj z1 b ∧ B.Adj z2 b) := by
            ext b; simp only [Finset.mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
          rw [heq]; exact hB3
        have hSw := subcase_2b_ii_cross_A (C1 := B) (C2 := R) (by have := ctx.hk13; omega) ctx.hnoB
          (fun u hu v hv hne => (ctx.hS_cov u hu v hv hne).symm) ctx.hBS ctx.hAS ctx.hdisjAB.symm
          (ctx.hSM.mono_right (h1M.trans ctx.hM1M)) (ctx.hSM.mono_right (h2M.trans ctx.hM2M)) hdisj12'
          hz12ne.symm (fun h => Finset.disjoint_left.mp ctx.hSM h hz2M) (fun h => Finset.disjoint_left.mp ctx.hSM h hz1M)
          (fun h => hz2_1 (h1M h)) (fun h => hz2_2 (h2M h)) (fun h => hz1_1 (h1M h)) (fun h => hz1_2 (h2M h))
          hz01 hxf1 hxf_eq hxf_ne hy02 hyg2 (fun h => by omega) (fun _ => hy0g) hsum hz2B_c hB3' hz1A_c
          (dA := B0.card - (g + 4 + h - eA) - 3)
          (dB := A.card - (min (g + 4) (max 3 (2 + h + eA)) + h) - 2)
          (fun _ x hx => by have := ctx.hM1_B_B x (h1M hx); omega)
          (fun _ y hy => by have := ctx.hM2_B_A y (h2M hy); omega)
          (fun h2 => by
            have h1 := hhop.2.2.2.2.1; simp only [show X2'.card ≠ 1 by omega, ↓reduceIte] at h1
            exact hopBool_sound h2 h1)
          (fun h2 => hopBool_sound h2 hhop.2.2.2.2.2.1)
        exact fun u hu v hv => (hSw v hv u hu).symm
    refine close_B_2b ctx (B0.filter (B.Adj xf)) yg (Finset.filter_subset _ _) (ctx.hM1_B_B xf (h1M hxf1)) ?_ ctx.hyg_A_B hRed
    intro hBle
    by_cases hX1_1 : X1'.card = 1
    · exfalso
      have hB1 : B0.card - h ≤ (B0.filter (B.Adj xf)).card := by rw [hxf_eq hX1_1]; exact ctx.hz0_B_B B0 (Finset.Subset.refl _)
      have hwB1 : k + 1 ≤ B0.card - h := by have := ctx.har.hwB_h_k1; rw [hwB] at this; exact this
      omega
    · exact (by omega : 2 ≤ X1'.card).trans (Finset.card_le_card h1M)

set_option maxHeartbeats 800000 in
private lemma mk_ctx2b {N k h eA : ℕ} (hk13 : 13 ≤ k) (hh1 : h ≤ 1)
    {R B G : SimpleGraph (Fin N)} {S M W A B0 X1 X2 M1 M2 : Finset (Fin N)} {z0 y0 yg : Fin N}
    (hcov : ∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hdisj_all : ∀ u v, ¬ (R.Adj u v ∧ B.Adj u v) ∧ ¬ (R.Adj u v ∧ G.Adj u v) ∧ ¬ (B.Adj u v ∧ G.Adj u v))
    (hSM : Disjoint S M) (hSind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (hGh : ∀ x ∈ M, (S.filter (G.Adj x)).card ≤ h)
    (hSge : 2 * k + 3 ≤ S.card) (hSle : S.card ≤ 3 * k) (hMge : 2 * k + 1 ≤ M.card)
    (hbr : (17 ≤ k ∧ h = 1 ∧ 29 * k + 1 ≤ 10 * S.card) ∨ (k = 13 ∧ S.card = 37 ∧ M.card = 29 ∧ h = 0) ∨
           (k ∈ ({14, 15, 16} : Finset ℕ) ∧ S.card = 3 * k ∧ h = 1) ∨ (k = 13 ∧ S.card = 38 ∧ M.card = 29))
    (hWS : W ⊆ S) (hWcard : W.card = S.card - 2)
    (hAeq : A = W.filter (R.Adj z0)) (hBeq : B0 = W \ A)
    (hAcard : A.card = ((S.card - h + 1) / 2 - 2) + eA)
    (heAle : eA ≤ W.card - 2 * ((S.card - h + 1) / 2 - 2) + 2)
    (hz0X1 : z0 ∈ X1) (hy0X2 : y0 ∈ X2) (hygX2 : yg ∈ X2)
    (hy0A2 : (A.filter (R.Adj y0)).card ≤ 2) (hygA2 : (A.filter (R.Adj yg)).card ≤ 2)
    (hy0R : (S.card - h + 1) / 2 - 2 ≤ (W.filter (R.Adj y0)).card)
    (hygR : (S.card - h + 1) / 2 - 2 ≤ (W.filter (R.Adj yg)).card)
    (hM1eq : M1 = M.filter (fun x => (B0.filter (R.Adj x)).card ≤ W.card - 2 * ((S.card - h + 1) / 2 - 2) + 4 - eA ∧
      A.card - (W.card - 2 * ((S.card - h + 1) / 2 - 2) + 4) ≤ (A.filter (R.Adj x)).card))
    (hM2eq : M2 = M.filter (fun y => (A.filter (R.Adj y)).card ≤ min (W.card - 2 * ((S.card - h + 1) / 2 - 2) + 4) (max 3 (2 + h + eA)) ∧
      (B0.filter (B.Adj y)).card ≤ if eA = W.card - 2 * ((S.card - h + 1) / 2 - 2) + 2 ∧ h = 1 then 2
        else W.card - 2 * ((S.card - h + 1) / 2 - 2) + 3 - eA))
    (hX1M1 : X1 ⊆ M1) (hX2M2 : X2 ⊆ M2)
    (hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R)) (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B)) :
    let dW := (S.card - h + 1) / 2 - 2
    let g := W.card - 2 * dW
    let bcap := if eA = g + 2 ∧ h = 1 then 2 else g + 3 - eA
    Ctx2b k h eA dW g bcap R B S M W A B0 M1 M2 z0 y0 yg := by
  intro dW g bcap
  have hvb : ValidBranch k S.card M.card h := ⟨hk13, hh1, hSge, hSle, hMge, hbr⟩
  have harB := arith_outcome_B_extract hvb
  have har := arith2b_all (eA := eA) hvb (by rw [← hWcard]; exact heAle)
  have hg_eq : W.card = 2 * dW + g := by dsimp only [dW, g]; rw [hWcard]; exact harB.1
  have hg1 : 1 ≤ g := by dsimp only [dW, g]; rw [hWcard]; exact harB.2.1
  have h3br_ar : W.card + 13 ≤ 3 * dW := by dsimp only [dW]; rw [hWcard]; exact harB.2.2.2.2.2.2
  have hAS : A ⊆ S := (hAeq ▸ Finset.filter_subset _ _).trans hWS
  have hBS : B0 ⊆ S := (hBeq ▸ Finset.sdiff_subset).trans hWS
  have hdisjAB : Disjoint A B0 := hBeq ▸ Finset.disjoint_sdiff
  have hAB_un : A ∪ B0 = W := by rw [hBeq]; exact Finset.union_sdiff_of_subset (hAeq ▸ Finset.filter_subset _ _)
  have hBcard : B0.card = W.card - A.card := by rw [hBeq]; exact Finset.card_sdiff_of_subset (hAeq ▸ Finset.filter_subset _ _)
  have hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v := fun u hu v hv hne =>
    (hcov u v hne).imp_right (fun h0 => h0.resolve_right (hSind u hu v hv))
  have hRB : ∀ u v, ¬ (R.Adj u v ∧ B.Adj u v) := fun u v => (hdisj_all u v).1
  have hM1M : M1 ⊆ M := hM1eq ▸ Finset.filter_subset _ _
  have hM2M : M2 ⊆ M := hM2eq ▸ Finset.filter_subset _ _
  have hdisjM12 : Disjoint M1 M2 := Finset.disjoint_left.mpr (fun x hx1 hx2 => by
    rw [hM1eq] at hx1; rw [hM2eq] at hx2
    have h1 := (Finset.mem_filter.mp hx1).2.2
    have h2 := (Finset.mem_filter.mp hx2).2.1
    have h3 := har.hdisj_M12
    dsimp only [wA2b, g2b, dW2b] at h3
    rw [← hWcard, ← hAcard] at h3
    clear * - h1 h2 h3; omega)
  have hcomp_R : ∀ (U : Finset (Fin N)), U ⊆ S → ∀ x ∈ M,
      U.card - (U.filter (B.Adj x)).card - h ≤ (U.filter (R.Adj x)).card := fun U hUS x hx => by
    have hsub : U ⊆ U.filter (R.Adj x) ∪ U.filter (B.Adj x) ∪ S.filter (G.Adj x) := by
      intro w hw; have hne : x ≠ w := fun heq => Finset.disjoint_left.mp hSM (hUS (heq ▸ hw)) hx
      rcases hcov x w hne with h1 | h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h1⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hUS hw, h3⟩)
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h2 := hGh x hx; clear * - h1 h2; omega
  have hcomp_B : ∀ (U : Finset (Fin N)), U ⊆ S → ∀ x ∈ M,
      U.card - (U.filter (R.Adj x)).card - h ≤ (U.filter (B.Adj x)).card := fun U hUS x hx => by
    have hsub : U ⊆ U.filter (B.Adj x) ∪ U.filter (R.Adj x) ∪ S.filter (G.Adj x) := by
      intro w hw; have hne : x ≠ w := fun heq => Finset.disjoint_left.mp hSM (hUS (heq ▸ hw)) hx
      rcases hcov x w hne with h1 | h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h1⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hUS hw, h3⟩)
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h2 := hGh x hx; clear * - h1 h2; omega
  have hW_split : ∀ (F : SimpleGraph (Fin N)) (x : Fin N),
      (W.filter (F.Adj x)).card ≤ (A.filter (F.Adj x)).card + (B0.filter (F.Adj x)).card := fun F x => by
    have hsub : W.filter (F.Adj x) ⊆ A.filter (F.Adj x) ∪ B0.filter (F.Adj x) := fun w hw => by
      rcases Finset.mem_union.mp (hAB_un.symm ▸ (Finset.mem_filter.mp hw).1) with hA | hB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, (Finset.mem_filter.mp hw).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB, (Finset.mem_filter.mp hw).2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hRB_sum : ∀ (U : Finset (Fin N)) (x : Fin N),
      (U.filter (R.Adj x)).card + (U.filter (B.Adj x)).card ≤ U.card := fun U x => by
    have hd : Disjoint (U.filter (R.Adj x)) (U.filter (B.Adj x)) :=
      Finset.disjoint_left.mpr (fun w h1 h2 => hRB x w ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩)
    exact (Finset.card_union_of_disjoint hd).symm.trans_le (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
  have hz0_A_all : ∀ a ∈ A, R.Adj z0 a := fun a ha => (Finset.mem_filter.mp (hAeq ▸ ha)).2
  have hz0_B_noR : ∀ b ∈ B0, ¬ R.Adj z0 b := fun b hb hR =>
    (Finset.mem_sdiff.mp (hBeq ▸ hb)).2 (hAeq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hBeq ▸ hb)).1, hR⟩)
  have hz0_B_B : ∀ U ⊆ B0, U.card - h ≤ (U.filter (B.Adj z0)).card := fun U hU => by
    have h0 : (U.filter (R.Adj z0)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun b hb => hz0_B_noR b (hU hb)))
    have h1 := hcomp_B U (hU.trans hBS) z0 (hM1M (hX1M1 hz0X1)); clear * - h0 h1; omega
  have hy0_B_R : dW - 2 ≤ (B0.filter (R.Adj y0)).card := by have h1 := hW_split R y0; clear * - h1 hy0R hy0A2; omega
  have hyg_B_R : dW - 2 ≤ (B0.filter (R.Adj yg)).card := by have h1 := hW_split R yg; clear * - h1 hygR hygA2; omega
  have hy0_A_B : A.card - 2 - h ≤ (A.filter (B.Adj y0)).card := by
    have h1 := hcomp_B A hAS y0 (hM2M (hX2M2 hy0X2)); clear * - h1 hy0A2; omega
  have hyg_A_B : A.card - 2 - h ≤ (A.filter (B.Adj yg)).card := by
    have h1 := hcomp_B A hAS yg (hM2M (hX2M2 hygX2)); clear * - h1 hygA2; omega
  have hz_maj : ∀ z ∈ M, dW ≤ (W.filter (R.Adj z)).card ∨ dW ≤ (W.filter (B.Adj z)).card := fun z hz => by
    have h1 := hcomp_R W hWS z hz
    by_cases hR : dW ≤ (W.filter (R.Adj z)).card
    · exact Or.inl hR
    · exact Or.inr (by clear * - h1 hR hg_eq hg1 hh1; omega)
  have hdW_s : dW2b S.card h = dW := rfl
  have hg_s : g2b S.card h = g := by dsimp only [g2b]; rw [← hWcard]
  have hwA_s : wA2b S.card h eA = A.card := by dsimp only [wA2b]; rw [hdW_s, hAcard]
  have hbcap_s : bcap2b S.card h eA = bcap := by dsimp only [bcap2b]; rw [hg_s]
  have hzR_comm : ∀ z ∈ M, z ∉ M1 → z ∉ M2 → dW ≤ (W.filter (R.Adj z)).card →
      2 ≤ (A.filter (fun a => R.Adj z a ∧ R.Adj z0 a)).card ∧
      2 ≤ (B0.filter (fun b => R.Adj z b ∧ R.Adj y0 b)).card := by
    intro z hz hz1 hz2 hzR
    have hzB_ge : g + 5 - eA ≤ (B0.filter (R.Adj z)).card := by
      by_contra hlt; push Not at hlt
      have h1 := hW_split R z
      have hA_ge : A.card - (g + 4) ≤ (A.filter (R.Adj z)).card := by clear * - h1 hlt hzR hAcard heAle; omega
      exact hz1 (hM1eq ▸ Finset.mem_filter.mpr ⟨hz, by clear * - hlt; omega, hA_ge⟩)
    have hzA_ge : 2 ≤ (A.filter (R.Adj z)).card := by
      by_contra hlt; push Not at hlt
      have h1 : (A.filter (R.Adj z)).card ≤ min (g + 4) (max 3 (2 + h + eA)) := by clear * - hlt; omega
      have h2 : ¬ (B0.filter (B.Adj z)).card ≤ bcap := fun hb => hz2 (hM2eq ▸ Finset.mem_filter.mpr ⟨hz, h1, hb⟩)
      have h2' : bcap + 1 ≤ (B0.filter (B.Adj z)).card := by clear * - h2; omega
      have h3 := hRB_sum B0 z; have h4 := hW_split R z
      have h5 : bcap = g + 3 - eA ∨ (eA = g + 2 ∧ h = 1 ∧ bcap = 2) := by
        dsimp only [bcap]; split_ifs with hif; exact Or.inr ⟨hif.1, hif.2, rfl⟩; exact Or.inl rfl
      rcases h5 with h5 | ⟨heq, hh, hbc⟩
      · clear * - h2' h3 h4 h5 hlt hzR hAcard hBcard hg_eq heAle; omega
      · clear * - h2' h3 h4 hlt hzR hAcard hBcard hg_eq heAle heq hh hbc; omega
    have hA_eq : A.filter (fun a => R.Adj z a ∧ R.Adj z0 a) = A.filter (R.Adj z) := by
      ext a; simp only [Finset.mem_filter]; exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hz0_A_all a h1⟩⟩
    have hB_comm : 2 ≤ (B0.filter (fun b => R.Adj z b ∧ R.Adj y0 b)).card := by
      have hu := Finset.card_union_add_card_inter (B0.filter (R.Adj z)) (B0.filter (R.Adj y0))
      have hle : (B0.filter (R.Adj z) ∪ B0.filter (R.Adj y0)).card ≤ B0.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ B0) (Finset.filter_subset _ B0))
      have heq : B0.filter (R.Adj z) ∩ B0.filter (R.Adj y0) = B0.filter (fun b => R.Adj z b ∧ R.Adj y0 b) := by
        ext b; simp only [Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩⟩
      rw [heq] at hu; clear * - hu hle hzB_ge hy0_B_R hBcard hAcard hg_eq heAle; omega
    exact ⟨hA_eq.symm ▸ hzA_ge, hB_comm⟩
  have hzB_comm : ∀ z ∈ M, z ∉ M1 → z ∉ M2 → dW ≤ (W.filter (B.Adj z)).card →
      2 ≤ (A.filter (fun a => B.Adj z a ∧ B.Adj y0 a)).card ∧
      2 ≤ (B0.filter (fun b => B.Adj z b ∧ B.Adj z0 b)).card := by
    intro z hz hz1 hz2 hzB
    have hzA_ge5 : 5 ≤ (A.filter (B.Adj z)).card := by
      by_cases h1 : g + 5 - eA ≤ (B0.filter (R.Adj z)).card
      · have h2 := hRB_sum B0 z; have h3 := hW_split B z
        clear * - h1 h2 h3 hzB hBcard hAcard hg_eq heAle; omega
      · push Not at h1
        have h2 : ¬ A.card - (g + 4) ≤ (A.filter (R.Adj z)).card := fun ha =>
          hz1 (hM1eq ▸ Finset.mem_filter.mpr ⟨hz, by clear * - h1; omega, ha⟩)
        have h3 := hcomp_B A hAS z hz
        clear * - h2 h3 hh1 hg1; omega
    have hzB_ge : 2 + h ≤ (B0.filter (B.Adj z)).card := by
      by_cases h1 : bcap + 1 ≤ (B0.filter (B.Adj z)).card
      · have hmin := har.hzB_B_min.1; rw [hbcap_s] at hmin
        clear * - h1 hmin; omega
      · push Not at h1
        have hb_le : (B0.filter (B.Adj z)).card ≤ bcap := by clear * - h1; omega
        have h2 : ¬ (A.filter (R.Adj z)).card ≤ min (g + 4) (max 3 (2 + h + eA)) := fun ha =>
          hz2 (hM2eq ▸ Finset.mem_filter.mpr ⟨hz, ha, hb_le⟩)
        have h3 := hRB_sum A z; have h4 := hW_split B z
        have h5 := har.hzB_B_min.2; rw [hdW_s, hwA_s, hg_s] at h5
        clear * - h2 h3 h4 h5 hzB; omega
    have hA_comm : 2 ≤ (A.filter (fun a => B.Adj z a ∧ B.Adj y0 a)).card := by
      have hu := Finset.card_union_add_card_inter (A.filter (B.Adj z)) (A.filter (B.Adj y0))
      have hle : (A.filter (B.Adj z) ∪ A.filter (B.Adj y0)).card ≤ A.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ A) (Finset.filter_subset _ A))
      have heq : A.filter (B.Adj z) ∩ A.filter (B.Adj y0) = A.filter (fun a => B.Adj z a ∧ B.Adj y0 a) := by
        ext a; simp only [Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩⟩
      rw [heq] at hu; clear * - hu hle hzA_ge5 hy0_A_B hh1; omega
    have hB_comm : 2 ≤ (B0.filter (fun b => B.Adj z b ∧ B.Adj z0 b)).card := by
      have hu := Finset.card_union_add_card_inter (B0.filter (B.Adj z)) (B0.filter (B.Adj z0))
      have hle : (B0.filter (B.Adj z) ∪ B0.filter (B.Adj z0)).card ≤ B0.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ B0) (Finset.filter_subset _ B0))
      have heq : B0.filter (B.Adj z) ∩ B0.filter (B.Adj z0) = B0.filter (fun b => B.Adj z b ∧ B.Adj z0 b) := by
        ext b; simp only [Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩⟩
      have h0 := hz0_B_B B0 (Finset.Subset.refl _)
      rw [heq] at hu; clear * - hu hle hzB_ge h0 hh1; omega
    exact ⟨hA_comm, hB_comm⟩
  exact {
    hk13 := hk13, hh1 := hh1, hSge := hSge,
    hWS := hWS, hWcard := hWcard, hdW_eq := rfl, hg_def := rfl, hg_eq := hg_eq, hg1 := hg1,
    hbcap_def := rfl, hAcard := hAcard, hBcard := hBcard, heAle := heAle, h3br_ar := h3br_ar,
    hAS := hAS, hBS := hBS, hdisjAB := hdisjAB, hAB_un := hAB_un, hSM := hSM,
    hS_cov := hS_cov, hRB := hRB, hM1M := hM1M, hM2M := hM2M, hdisjM12 := hdisjM12,
    hz0M1 := hX1M1 hz0X1, hy0M2 := hX2M2 hy0X2, hygM2 := hX2M2 hygX2,
    hnoR := hnoR, hnoB := hnoB, har := har, hcomp_R := hcomp_R, hcomp_B := hcomp_B,
    hz0_A_all := hz0_A_all, hz0_B_B := hz0_B_B, hy0_B_R := hy0_B_R, hyg_B_R := hyg_B_R,
    hy0_A_B := hy0_A_B, hyg_A_B := hyg_A_B, hz_maj := hz_maj, hzR_comm := hzR_comm, hzB_comm := hzB_comm,
    hM1_R_A := fun x hx => (Finset.mem_filter.mp (hM1eq ▸ hx)).2.2,
    hM1_R_B := fun x hx => (Finset.mem_filter.mp (hM1eq ▸ hx)).2.1,
    hM1_B_B := fun x hx => by
      have h1 := (Finset.mem_filter.mp (hM1eq ▸ hx)).2.1
      have h2 := hcomp_B B0 hBS x (hM1M hx)
      clear * - h1 h2 heAle; omega,
    hM2_R_B := fun y hy => by
      have h1 : (B0.filter (B.Adj y)).card ≤ bcap := (Finset.mem_filter.mp (hM2eq ▸ hy)).2.2
      have h2 := hcomp_R B0 hBS y (hM2M hy)
      clear * - h1 h2; omega,
    hM2_B_A := fun y hy => by
      have h1 := (Finset.mem_filter.mp (hM2eq ▸ hy)).2.1
      have h2 := hcomp_B A hAS y (hM2M hy)
      clear * - h1 h2; omega
  }

/-- Complete proof of Subcase 2b (`H3.R1.H2.R1.H1`) for ALL `k >= 13` and ALL 4 branches. -/
lemma subcase_2b_main {N k h eA : ℕ} (hk13 : 13 ≤ k) (hh1 : h ≤ 1)
    {R B G : SimpleGraph (Fin N)} {S M W A B0 X1 X2 M1 M2 : Finset (Fin N)} {z0 y0 yg : Fin N}
    (hcov : ∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hdisj_all : ∀ u v, ¬ (R.Adj u v ∧ B.Adj u v) ∧ ¬ (R.Adj u v ∧ G.Adj u v) ∧ ¬ (B.Adj u v ∧ G.Adj u v))
    (hSM : Disjoint S M) (hSind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (hGh : ∀ x ∈ M, (S.filter (G.Adj x)).card ≤ h)
    (hSge : 2 * k + 3 ≤ S.card) (hSle : S.card ≤ 3 * k) (hMge : 2 * k + 1 ≤ M.card)
    (hbr : (17 ≤ k ∧ h = 1 ∧ 29 * k + 1 ≤ 10 * S.card) ∨ (k = 13 ∧ S.card = 37 ∧ M.card = 29 ∧ h = 0) ∨
           (k ∈ ({14, 15, 16} : Finset ℕ) ∧ S.card = 3 * k ∧ h = 1) ∨ (k = 13 ∧ S.card = 38 ∧ M.card = 29))
    (hWS : W ⊆ S) (hWcard : W.card = S.card - 2)
    (hAeq : A = W.filter (R.Adj z0)) (hBeq : B0 = W \ A)
    (hAcard : A.card = ((S.card - h + 1) / 2 - 2) + eA)
    (heAle : eA ≤ W.card - 2 * ((S.card - h + 1) / 2 - 2) + 2)
    (hz0X1 : z0 ∈ X1) (hy0X2 : y0 ∈ X2) (hygX2 : yg ∈ X2) (hygne : 2 ≤ X2.card → yg ≠ y0)
    (hy0A2 : (A.filter (R.Adj y0)).card ≤ 2) (hygA2 : (A.filter (R.Adj yg)).card ≤ 2)
    (hy0R : (S.card - h + 1) / 2 - 2 ≤ (W.filter (R.Adj y0)).card)
    (hygR : (S.card - h + 1) / 2 - 2 ≤ (W.filter (R.Adj yg)).card)
    (hM1eq : M1 = M.filter (fun x => (B0.filter (R.Adj x)).card ≤ W.card - 2 * ((S.card - h + 1) / 2 - 2) + 4 - eA ∧
      A.card - (W.card - 2 * ((S.card - h + 1) / 2 - 2) + 4) ≤ (A.filter (R.Adj x)).card))
    (hM2eq : M2 = M.filter (fun y => (A.filter (R.Adj y)).card ≤ min (W.card - 2 * ((S.card - h + 1) / 2 - 2) + 4) (max 3 (2 + h + eA)) ∧
      (B0.filter (B.Adj y)).card ≤ if eA = W.card - 2 * ((S.card - h + 1) / 2 - 2) + 2 ∧ h = 1 then 2
        else W.card - 2 * ((S.card - h + 1) / 2 - 2) + 3 - eA))
    (hX1M1 : X1 ⊆ M1) (hX2M2 : X2 ⊆ M2) (hXsum : k - 2 ≤ X1.card + X2.card)
    (hbon1 : k - 1 ≤ X1.card + X2.card ∨ 3 ≤ X2.card)
    (hbon2 : 2 ≤ X2.card ∨ ∀ x ∈ X1, (B0.filter (R.Adj x)).card ≤ W.card - 2 * ((S.card - h + 1) / 2 - 2) + 3 - eA ∧
      A.card - (W.card - 2 * ((S.card - h + 1) / 2 - 2) + 3) ≤ (A.filter (R.Adj x)).card)
    (hex_z : ∃ z ∈ M, z ∉ M1 ∧ z ∉ M2)
    (hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R)) (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B)) :
    CleanBip2 k R B S := by
  have ctx := mk_ctx2b hk13 hh1 hcov hdisj_all hSM hSind hGh hSge hSle hMge hbr
    hWS hWcard hAeq hBeq hAcard heAle hz0X1 hy0X2 hygX2 hy0A2 hygA2 hy0R hygR
    hM1eq hM2eq hX1M1 hX2M2 hnoR hnoB
  dsimp only at ctx
  obtain ⟨z, hzM, hz1, hz2⟩ := hex_z
  have hX1_card_le : X1.card ≤ M1.card := Finset.card_le_card hX1M1
  have hX2_card_le : X2.card ≤ M2.card := Finset.card_le_card hX2M2
  have hM12_sum : k - 2 ≤ M1.card + M2.card := by clear * - hXsum hX1_card_le hX2_card_le; omega
  by_cases hX2_eq1 : X2.card = 1
  · have hX1_ge : k - 2 ≤ X1.card := by
      rcases hbon1 with h1 | h2
      · clear * - hX2_eq1 h1; omega
      · clear * - hX2_eq1 h2; omega
    have hbonX1 := hbon2.resolve_left (by clear * - hX2_eq1; omega)
    obtain ⟨P0, hP0sub, hP0card⟩ := Finset.exists_subset_card_eq (by
      rw [Finset.card_erase_of_mem hz0X1]; clear * - hX1_ge hk13; omega : k - 3 ≤ (X1.erase z0).card)
    let X1' := insert z0 P0
    have hz0_notP0 : z0 ∉ P0 := fun h => (Finset.mem_erase.mp (hP0sub h)).1 rfl
    have hX1'sub : X1' ⊆ X1 := Finset.insert_subset_iff.mpr ⟨hz0X1, hP0sub.trans (Finset.erase_subset _ _)⟩
    have hX1'card : X1'.card = k - 2 := by rw [Finset.card_insert_of_notMem hz0_notP0, hP0card]; clear * - hk13; omega
    exact run_2bi ctx X1' {y0} y0 z (hX1'sub.trans hX1M1) (Finset.singleton_subset_iff.mpr (hX2M2 hy0X2))
      (Finset.mem_insert_self _ _) (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
      (fun _ => rfl) (fun h => by simp at h) (fun _ x hx => hbonX1 x (hX1'sub hx))
      ctx.hy0_B_R ctx.hy0_A_B (by simp [hX1'card]; clear * - hk13; omega)
      (fun _ => by clear * - hX1_ge hX1_card_le hk13; omega) hzM hz1 hz2
  · have hX2_ge2 : 2 ≤ X2.card := by have hpos := Finset.card_pos.mpr ⟨y0, hy0X2⟩; clear * - hpos hX2_eq1; omega
    have hy0g : y0 ≠ yg := (hygne hX2_ge2).symm
    by_cases hM2_big : k - 2 ≤ M2.card
    · obtain ⟨Q0, hQ0sub, hQ0card⟩ := Finset.exists_subset_card_eq (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy0g.symm, hX2M2 hygX2⟩),
            Finset.card_erase_of_mem (hX2M2 hy0X2)]; clear * - hM2_big hk13; omega : k - 4 ≤ ((M2.erase y0).erase yg).card)
      let X2' := insert y0 (insert yg Q0)
      have hyg_notQ0 : yg ∉ Q0 := fun h => (Finset.mem_erase.mp (hQ0sub h)).1 rfl
      have hy0_notQ0 : y0 ∉ insert yg Q0 := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hy0g h1
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hQ0sub h2))).1 rfl
      have hX2'sub : X2' ⊆ M2 := Finset.insert_subset_iff.mpr ⟨hX2M2 hy0X2, Finset.insert_subset_iff.mpr ⟨hX2M2 hygX2,
        hQ0sub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩⟩
      have hX2'card : X2'.card = k - 2 := by rw [Finset.card_insert_of_notMem hy0_notQ0, Finset.card_insert_of_notMem hyg_notQ0, hQ0card]; clear * - hk13; omega
      exact run_2bi ctx {z0} X2' yg z (Finset.singleton_subset_iff.mpr (hX1M1 hz0X1)) hX2'sub
        (Finset.mem_singleton_self _) (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (fun h => by clear * - h hX2'card hk13; omega) (fun _ => hy0g) (fun h => by clear * - h hX2'card hk13; omega)
        ctx.hyg_B_R ctx.hyg_A_B (by simp [hX2'card]; clear * - hk13; omega) (fun h => by simp at h) hzM hz1 hz2
    · by_cases hcase3 : 3 ≤ M1.card ∧ k - 1 ≤ M1.card + M2.card
      · let r1 := k - 1 - M2.card
        obtain ⟨P0, hP0sub, hP0card⟩ := Finset.exists_subset_card_eq (by
          rw [Finset.card_erase_of_mem (hX1M1 hz0X1)]; clear * - hcase3 hM2_big hk13; omega : r1 - 1 ≤ (M1.erase z0).card)
        let X1' := insert z0 P0
        have hz0_notP0 : z0 ∉ P0 := fun h => (Finset.mem_erase.mp (hP0sub h)).1 rfl
        have hX1'sub : X1' ⊆ M1 := Finset.insert_subset_iff.mpr ⟨hX1M1 hz0X1, hP0sub.trans (Finset.erase_subset _ _)⟩
        have hX1'card : X1'.card = r1 := by rw [Finset.card_insert_of_notMem hz0_notP0, hP0card]; clear * - hM2_big hk13; omega
        exact run_2bi ctx X1' M2 yg z hX1'sub (Finset.Subset.refl _) (Finset.mem_insert_self _ _) (hX2M2 hy0X2) (hX2M2 hygX2)
          (fun h => by clear * - h hX2_ge2 hX2_card_le; omega) (fun _ => hy0g) (fun h => by clear * - h hX2_ge2 hX2_card_le; omega)
          ctx.hyg_B_R ctx.hyg_A_B (by clear * - hX1'card hM2_big hk13; omega) (fun _ => hcase3.1) hzM hz1 hz2
      · have hM12_le : M1.card + M2.card ≤ k - 1 := by clear * - hcase3 hM2_big; omega
        have hBr5 : 5 ≤ (M \ (M1 ∪ M2)).card := by
          have hsub : M1 ∪ M2 ⊆ M := Finset.union_subset ctx.hM1M ctx.hM2M
          have hun := Finset.card_union_of_disjoint ctx.hdisjM12
          rw [Finset.card_sdiff_of_subset hsub, hun]; clear * - hMge hM12_le hk13; omega
        by_cases hM2_k3 : M2.card = k - 3
        · exact run_2bii ctx {z0} M2 (Finset.singleton_subset_iff.mpr (hX1M1 hz0X1)) (Finset.Subset.refl _)
            (Finset.mem_singleton_self _) (hX2M2 hy0X2) (hX2M2 hygX2) (by clear * - hX2_ge2 hX2_card_le; omega) hy0g
            (by simp [hM2_k3]; clear * - hk13; omega) hBr5 (fun h => by simp at h)
        · have hM12_eq : M1.card + M2.card = k - 2 := by clear * - hM12_sum hM12_le hM2_big hM2_k3 hcase3; omega
          exact run_2bii ctx M1 M2 (Finset.Subset.refl _) (Finset.Subset.refl _)
            (hX1M1 hz0X1) (hX2M2 hy0X2) (hX2M2 hygX2) (by clear * - hX2_ge2 hX2_card_le; omega) hy0g hM12_eq hBr5 (fun h2 => by
              by_cases h3 : 3 ≤ M1.card
              · exact Or.inl h3
              · exact Or.inr ⟨by clear * - h2 h3; omega, by clear * - h2 h3; omega, by clear * - h2 h3 hM12_eq hk13; omega⟩)

end Thm22bMain

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 :=
  fun N k h eA hk13 hh1 R B G S M W A B0 X1 X2 M1 M2 z0 y0 yg => Thm22bMain.subcase_2b_main hk13 hh1
