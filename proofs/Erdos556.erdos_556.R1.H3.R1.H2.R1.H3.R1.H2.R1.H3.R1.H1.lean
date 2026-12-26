import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1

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

/- === Bundled from Thm2_Thm41_A.lean === -/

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

/- ### Part 2: Theorem 4.1 Outcome A (`outcome_A`) -/

set_option maxHeartbeats 1600000 in
/-- Outcome A of Theorem 4.1: if `R[X, S \ {u, v}]` is `X`-Hamilton-connected for all `u, v ∈ S`
(`|X| = k`, `d_R(x, S) >= d0`, `d_G(x, S) <= h ∈ {0, 1}`), then `K[S]` is `(1 + h)`-cleanly
bipartite-structured (hence 2-cleanly bipartite-structured!). -/
lemma outcome_A {N k : ℕ} (hk13 : 13 ≤ k)
    {R B G : SimpleGraph (Fin N)} {S X : Finset (Fin N)}
    (hcov : ∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hdisjRB : ∀ u v, ¬ (R.Adj u v ∧ B.Adj u v))
    (hdisjRG : ∀ u v, ¬ (R.Adj u v ∧ G.Adj u v))
    (hdisjBG : ∀ u v, ¬ (B.Adj u v ∧ G.Adj u v))
    (hdisjSX : Disjoint S X)
    (hS_ind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (hX_card : X.card = k)
    {h d0 : ℕ} (hh1 : h ≤ 1)
    (hX_Rdeg : ∀ x ∈ X, d0 ≤ (S.filter (R.Adj x)).card)
    (hX_Gdeg : ∀ x ∈ X, (S.filter (G.Adj x)).card ≤ h)
    (hS_ge : 2 * k + 1 < S.card)
    (hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R))
    (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B))
    (hOA : ∀ u ∈ S, ∀ v ∈ S, ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
      ∃ l : List (Fin N), l.length = 2 * k - 1 ∧ l.Nodup ∧
        (∀ z ∈ l, z ∈ X ∪ ((S.erase u).erase v)) ∧ l.IsChain R.Adj ∧
        ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2)
    -- Clean arithmetic conditions (verified once for all `k >= 13` in `Thm2_Thm41_B`!):
    (harith_step3 : ∀ vr cgr : ℕ,
      k * d0 ≤ k * vr + (S.card - vr) → vr ≤ 2 * k → cgr ≤ h →
      let v0p := S.card - vr - cgr
      let nb_min := if h = 0 then k - 1 else (k + 1) / 2 - 1
      let sig := max 2 ((2 * k - vr + 1) / 2)
      let dr1 := v0p / nb_min
      let drs := v0p / (nb_min - 1)
      let drm := v0p / (k - sig + 1)
      let extra := if sig = 2 then dr1 + drs
                   else if sig = 3 then max dr1 drs + drm
                   else max (max dr1 drs + drm) (2 * drm)
      k + 2 ≤ vr ∧ sig ≤ k - 1 ∧ 2 * sig + 3 ≤ 2 * k + 1 ∧ 2 * k + 1 ≤ vr + 2 * sig + 1 ∧
      2 + (sig - 2) + 2 * h + extra < v0p)
    (harith_step4 : ∀ vr cgr cr : ℕ,
      k * d0 ≤ k * vr + (S.card - vr) → vr ≤ 2 * k → cgr ≤ h → cr ≤ 1 →
      let v0 := S.card - vr
      let vrpp := vr - cr
      let v0pp := v0 - cgr - (1 - cr)
      v0pp ≤ k →
      3 ≤ v0pp ∧ k ≤ vrpp ∧ v0 < 2 * v0pp ∧ 2 ≤ d0 - 1 - cr ∧
      (k + 1 - v0pp = 1 ∨
       (k + 1 - v0pp = 2 ∧ (vrpp - 2) + 1 ≤ 2 * (d0 - 3 - cr)) ∨
       (3 ≤ k + 1 - v0pp ∧ (vrpp - 2) + 2 ≤ 2 * (d0 - 3 - cr) ∧
        (vrpp - 2) + 2 + (k - v0pp) * (k + 1 - v0pp) < (k - v0pp) * (d0 - 3 - cr + 2) + (k + 1 - v0pp)))) :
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
  have hS_cov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v := fun u hu v hv hne =>
    (hcov u v hne).imp_right (fun h0 => h0.resolve_right (hS_ind u hu v hv))
  have hNpos : Nonempty (Fin N) := by
    obtain ⟨s0, _⟩ := Finset.card_pos.mp (by omega : 0 < S.card); exact ⟨s0⟩
  -- Step 1: `VR := {v ∈ S : 2 <= d_R(v, X)}` is a Blue clique!
  let VR : Finset (Fin N) := S.filter (fun v => 2 ≤ (X.filter (R.Adj v)).card)
  let V0 : Finset (Fin N) := S \ VR
  have hVR_S : VR ⊆ S := Finset.filter_subset _ _
  have hV0_S : V0 ⊆ S := Finset.sdiff_subset
  have hVR_V0_disj : Disjoint VR V0 := Finset.disjoint_sdiff
  have hVR_B : ∀ u ∈ VR, ∀ v ∈ VR, u ≠ v → B.Adj u v := by
    intro u hu v hv huv
    refine (hS_cov u (hVR_S hu) v (hVR_S hv) huv).resolve_left (fun hRuv => hnoR ?_)
    have huR := (Finset.mem_filter.mp hu).2
    have hvR := (Finset.mem_filter.mp hv).2
    obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (X.filter (R.Adj u)).card)
    have hx1X : x1 ∈ X := (Finset.mem_filter.mp hx1).1
    have hRux1 : R.Adj u x1 := (Finset.mem_filter.mp hx1).2
    have h2pos : 0 < ((X.filter (R.Adj v)).erase x1).card := by
      have := Finset.pred_card_le_card_erase (a := x1) (s := X.filter (R.Adj v)); omega
    obtain ⟨x2, hx2⟩ := Finset.card_pos.mp h2pos
    have hx21 : x2 ≠ x1 := (Finset.mem_erase.mp hx2).1
    have hx2X : x2 ∈ X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx2)).1
    have hRvx2 : R.Adj v x2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx2)).2
    obtain ⟨l, hlen, hnd, hsub, hch, hne, hhd, hlast⟩ := hOA u (hVR_S hu) v (hVR_S hv) x1 hx1X x2 hx2X hx21.symm
    let cyc := [v, u] ++ l
    have hdisj_vu : ∀ a ∈ ([v, u] : List (Fin N)), ∀ b ∈ l, a ≠ b := by
      intro a ha b hb hab; subst hab
      have haUV := hsub a hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rcases Finset.mem_union.mp haUV with h1 | h2
        · exact Finset.disjoint_left.mp hdisjSX (hVR_S hv) h1
        · exact (Finset.mem_erase.mp h2).1 rfl
      · rcases Finset.mem_union.mp haUV with h1 | h2
        · exact Finset.disjoint_left.mp hdisjSX (hVR_S hu) h1
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h2)).1 rfl
    have hcyc_nd : cyc.Nodup := List.nodup_append.mpr ⟨by simp [huv.symm], hnd, hdisj_vu⟩
    have hcyc_ch : cyc.IsChain R.Adj :=
      isChain_append_of_ne_nil (List.cons_ne_nil _ _) hne
        (List.IsChain.cons_cons hRuv.symm (List.IsChain.singleton u)) hch (by
          simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, hhd]; exact hRux1)
    refine cycle_of_list (by omega) cyc (by simp [cyc, hlen]; omega) hcyc_nd hcyc_ch ?_
    rw [List.getLast_append_of_ne_nil _ hne, hlast, List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
    exact hRvx2.symm
  have hVR_le : VR.card ≤ 2 * k := clique_card_le (by omega) hnoB hVR_B
  -- Double-count `e_R(X, S)` to bound `VR.card` from below!
  have hVR_dc : k * d0 ≤ k * VR.card + (S.card - VR.card) := by
    have h1 : k * d0 ≤ ∑ x ∈ X, (S.filter (R.Adj x)).card := by
      calc k * d0 = ∑ _x ∈ X, d0 := by rw [Finset.sum_const, smul_eq_mul, hX_card]
        _ ≤ ∑ x ∈ X, (S.filter (R.Adj x)).card := Finset.sum_le_sum (fun x hx => hX_Rdeg x hx)
    have hswap : (∑ x ∈ X, (S.filter (R.Adj x)).card) = ∑ v ∈ S, (X.filter (R.Adj v)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun x _ => by
        by_cases hR : R.Adj x v
        · rw [if_pos hR, if_pos hR.symm]
        · rw [if_neg hR, if_neg (fun h' => hR h'.symm)]))
    have hsplit : (∑ v ∈ S, (X.filter (R.Adj v)).card) =
        (∑ v ∈ VR, (X.filter (R.Adj v)).card) + (∑ v ∈ V0, (X.filter (R.Adj v)).card) := by
      rw [← Finset.sum_union hVR_V0_disj, Finset.union_sdiff_of_subset hVR_S]
    have hVR_ub : (∑ v ∈ VR, (X.filter (R.Adj v)).card) ≤ VR.card * k := by
      calc ∑ v ∈ VR, (X.filter (R.Adj v)).card ≤ ∑ _v ∈ VR, k :=
            Finset.sum_le_sum (fun v _ => (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq hX_card))
        _ = VR.card * k := by rw [Finset.sum_const, smul_eq_mul]
    have hV0_ub : (∑ v ∈ V0, (X.filter (R.Adj v)).card) ≤ V0.card := by
      calc ∑ v ∈ V0, (X.filter (R.Adj v)).card ≤ ∑ _v ∈ V0, 1 := Finset.sum_le_sum (fun v hv => by
            by_contra hgt; push Not at hgt
            exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hgt⟩))
        _ = V0.card := by simp
    have hV0_card : V0.card = S.card - VR.card := Finset.card_sdiff_of_subset hVR_S
    rw [Nat.mul_comm VR.card k] at hVR_ub
    rw [hswap, hsplit] at h1
    omega
  -- Step 2: Remove at most `h` Green-heavy vertices `Gheavy := {v ∈ V0 : k / 2 < d_G(v, X)}`!
  let Gheavy : Finset (Fin N) := V0.filter (fun v => k / 2 < (X.filter (G.Adj v)).card)
  have hGheavy_le : Gheavy.card ≤ h := by
    have hsumG : ∑ v ∈ V0, (X.filter (G.Adj v)).card ≤ h * k := by
      have hswap : (∑ v ∈ V0, (X.filter (G.Adj v)).card) = ∑ x ∈ X, (V0.filter (G.Adj x)).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun v _ => by
          by_cases hG : G.Adj v x
          · rw [if_pos hG, if_pos hG.symm]
          · rw [if_neg hG, if_neg (fun h' => hG h'.symm)]))
      rw [hswap]
      calc ∑ x ∈ X, (V0.filter (G.Adj x)).card ≤ ∑ _x ∈ X, h := Finset.sum_le_sum (fun x hx =>
            (Finset.card_le_card (Finset.filter_subset_filter _ hV0_S)).trans (hX_Gdeg x hx))
        _ = h * k := by rw [Finset.sum_const, smul_eq_mul, hX_card, Nat.mul_comm]
    have hlb : Gheavy.card * (k / 2 + 1) ≤ ∑ v ∈ V0, (X.filter (G.Adj v)).card := by
      calc Gheavy.card * (k / 2 + 1) = ∑ _v ∈ Gheavy, (k / 2 + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ Gheavy, (X.filter (G.Adj v)).card := Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
        _ ≤ ∑ v ∈ V0, (X.filter (G.Adj v)).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    by_cases hh0 : h = 0
    · subst hh0; have : Gheavy.card * (k / 2 + 1) = 0 := by omega
      have : Gheavy.card = 0 := (Nat.mul_eq_zero.mp this).resolve_right (by omega)
      omega
    · have hh1_eq : h = 1 := by omega
      rw [hh1_eq, one_mul] at hsumG
      by_contra hgt; push Not at hgt
      have h2 : 2 * (k / 2 + 1) ≤ Gheavy.card * (k / 2 + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  let V0' : Finset (Fin N) := V0 \ Gheavy
  have hV0'_V0 : V0' ⊆ V0 := Finset.sdiff_subset
  have hV0'_S : V0' ⊆ S := hV0'_V0.trans hV0_S
  have hV0'_card : V0'.card = S.card - VR.card - Gheavy.card := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_sdiff_of_subset hVR_S]
  have hV0'_R1 : ∀ v ∈ V0', (X.filter (R.Adj v)).card ≤ 1 := fun v hv => by
    by_contra hgt; push Not at hgt
    exact (Finset.mem_sdiff.mp (hV0'_V0 hv)).2 (Finset.mem_filter.mpr ⟨hV0'_S hv, hgt⟩)
  set nb_min := if h = 0 then k - 1 else (k + 1) / 2 - 1
  have hV0'_Bdeg : ∀ v ∈ V0', nb_min ≤ (X.filter (B.Adj v)).card := by
    intro v hv
    have hG_le : (X.filter (G.Adj v)).card ≤ if h = 0 then 0 else k / 2 := by
      split_ifs with hh0
      · subst hh0
        by_contra hpos; push Not at hpos
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have := hX_Gdeg x (Finset.mem_filter.mp hx).1
        have hmem : v ∈ S.filter (G.Adj x) := Finset.mem_filter.mpr ⟨hV0'_S hv, (Finset.mem_filter.mp hx).2.symm⟩
        have : 1 ≤ (S.filter (G.Adj x)).card := Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      · by_contra hgt; push Not at hgt
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hV0'_V0 hv, hgt⟩)
    have hsub : X ⊆ X.filter (R.Adj v) ∪ X.filter (B.Adj v) ∪ X.filter (G.Adj v) := by
      intro x hx
      have hne : v ≠ x := fun h0 => Finset.disjoint_left.mp hdisjSX (hV0'_S hv) (h0 ▸ hx)
      rcases hcov v x hne with hR | hB | hG
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hR⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hB⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hG⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (X.filter (R.Adj v)) (X.filter (B.Adj v))
    have h3 := hV0'_R1 v hv
    dsimp only [nb_min]; split_ifs at hG_le ⊢ <;> omega
  -- Step 3: No two vertex-disjoint Blue edges between `VR` and `V0'`!
  have hno_Bmatch : ∀ u1 ∈ VR, ∀ u2 ∈ VR, ∀ v1 ∈ V0', ∀ v2 ∈ V0',
      u1 ≠ u2 → v1 ≠ v2 → B.Adj u1 v1 → B.Adj u2 v2 → False := by
    intro u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu12 hv12 hB1 hB2
    have ha3 := harith_step3 VR.card Gheavy.card hVR_dc hVR_le hGheavy_le
    dsimp only at ha3
    rw [← hV0'_card] at ha3
    set sig := max 2 ((2 * k - VR.card + 1) / 2)
    have hsig2 : 2 ≤ sig := le_max_left _ _
    have ⟨hVR_k2, hsig_le, h2sig_le, h2k_le, hforb_lt⟩ := ha3
    -- Sum of `d_R(x, V0')` over `x ∈ X` is `<= V0'.card` (each `v ∈ V0'` has `<= 1` Red neighbour in `X`)!
    let rdeg : Fin N → ℕ := fun x => (V0'.filter (R.Adj x)).card
    have hsum_rdeg : ∑ x ∈ X, rdeg x ≤ V0'.card := by
      have hswap : (∑ x ∈ X, rdeg x) = ∑ v ∈ V0', (X.filter (R.Adj v)).card := by
        simp_rw [rdeg, Finset.card_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun x _ => by
          by_cases hR : R.Adj x v
          · rw [if_pos hR, if_pos hR.symm]
          · rw [if_neg hR, if_neg (fun h' => hR h'.symm)]))
      rw [hswap]
      calc ∑ v ∈ V0', (X.filter (R.Adj v)).card ≤ ∑ _v ∈ V0', 1 := Finset.sum_le_sum (fun v hv => hV0'_R1 v hv)
        _ = V0'.card := by simp
    -- Pick `x1 ∈ N_B(v1) ∩ X` minimizing `rdeg`, then `xs ∈ (N_B(v2) ∩ X).erase x1` minimizing `rdeg`!
    let NB1 := X.filter (B.Adj v1)
    have hNB1_ge : nb_min ≤ NB1.card := hV0'_Bdeg v1 hv1
    have hnb_ge5 : 5 ≤ nb_min := by dsimp only [nb_min]; split_ifs <;> omega
    obtain ⟨f1, hf1_inj, hf1_mem, hf1_mono⟩ := exists_sorted_finset NB1 rdeg
    let x1 := f1 ⟨0, by omega⟩
    have hx1_NB1 : x1 ∈ NB1 := hf1_mem _
    have hx1_X : x1 ∈ X := (Finset.mem_filter.mp hx1_NB1).1
    have hBv1x1 : B.Adj v1 x1 := (Finset.mem_filter.mp hx1_NB1).2
    have hx1_rdeg : rdeg x1 ≤ V0'.card / nb_min := by
      have hmul : NB1.card * rdeg x1 ≤ V0'.card := by
        calc NB1.card * rdeg x1 = ∑ _i : Fin NB1.card, rdeg x1 := by simp
          _ ≤ ∑ i : Fin NB1.card, rdeg (f1 i) := Finset.sum_le_sum (fun i _ => hf1_mono ⟨0, by omega⟩ i (Fin.mk_le_mk.mpr (Nat.zero_le _)))
          _ = ∑ x ∈ Finset.univ.image f1, rdeg x := (Finset.sum_image (fun a _ b _ h => hf1_inj h)).symm
          _ ≤ ∑ x ∈ X, rdeg x := Finset.sum_le_sum_of_subset (fun x hx => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp (hf1_mem i)).1)
          _ ≤ V0'.card := hsum_rdeg
      have hmul2 : nb_min * rdeg x1 ≤ V0'.card := (Nat.mul_le_mul_right _ hNB1_ge).trans hmul
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul2)
    let NB2 := (X.filter (B.Adj v2)).erase x1
    have hNB2_ge : nb_min - 1 ≤ NB2.card := by
      have := hV0'_Bdeg v2 hv2; have := Finset.pred_card_le_card_erase (a := x1) (s := X.filter (B.Adj v2)); dsimp only [NB2]; omega
    obtain ⟨f2, hf2_inj, hf2_mem, hf2_mono⟩ := exists_sorted_finset NB2 rdeg
    let xs := f2 ⟨0, by omega⟩
    have hxs_NB2 : xs ∈ NB2 := hf2_mem _
    have hxs1 : xs ≠ x1 := (Finset.mem_erase.mp hxs_NB2).1
    have hxs_X : xs ∈ X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxs_NB2)).1
    have hBv2xs : B.Adj v2 xs := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxs_NB2)).2
    have hxs_rdeg : rdeg xs ≤ V0'.card / (nb_min - 1) := by
      have hmul : NB2.card * rdeg xs ≤ V0'.card := by
        calc NB2.card * rdeg xs = ∑ _i : Fin NB2.card, rdeg xs := by simp
          _ ≤ ∑ i : Fin NB2.card, rdeg (f2 i) := Finset.sum_le_sum (fun i _ => hf2_mono ⟨0, by omega⟩ i (Fin.mk_le_mk.mpr (Nat.zero_le _)))
          _ = ∑ x ∈ Finset.univ.image f2, rdeg x := (Finset.sum_image (fun a _ b _ h => hf2_inj h)).symm
          _ ≤ ∑ x ∈ X, rdeg x := Finset.sum_le_sum_of_subset (fun x hx => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hf2_mem i))).1)
          _ ≤ V0'.card := hsum_rdeg
      have hmul2 : (nb_min - 1) * rdeg xs ≤ V0'.card := (Nat.mul_le_mul_right _ hNB2_ge).trans hmul
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul2)
    -- Pick `sig - 2` smallest-`rdeg` vertices of `Xrem := (X.erase x1).erase xs`!
    let Xrem := (X.erase x1).erase xs
    have hXrem_card : Xrem.card = k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxs1, hxs_X⟩), Finset.card_erase_of_mem hx1_X, hX_card]; omega
    obtain ⟨fm, hfm_inj, hfm_mem, hfm_mono⟩ := exists_sorted_finset Xrem rdeg
    -- For every `j < sig - 2`, `rdeg (fm j) <= V0'.card / (k - sig + 1)`!
    have hfm_rdeg : ∀ j : Fin Xrem.card, j.val < sig - 2 → rdeg (fm j) ≤ V0'.card / (k - sig + 1) := by
      intro j hj
      let Tail := Finset.univ.filter (fun i : Fin Xrem.card => j.val ≤ i.val)
      have hTail_ge : k - sig + 1 ≤ Tail.card := by
        let g : Fin (Xrem.card - j.val) → Fin Xrem.card := fun t => ⟨t.val + j.val, by omega⟩
        have heq : Tail = Finset.univ.image g := by
          ext i; simp only [Tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hi => ⟨⟨i.val - j.val, by omega⟩, Fin.ext (by dsimp [g]; omega)⟩,
                 fun ⟨t, ht⟩ => by rw [← ht]; dsimp [g]; omega⟩
        rw [heq, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp [g] at this; omega))]
        simp; omega
      have hmul : Tail.card * rdeg (fm j) ≤ V0'.card := by
        calc Tail.card * rdeg (fm j) = ∑ _i ∈ Tail, rdeg (fm j) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i ∈ Tail, rdeg (fm i) := Finset.sum_le_sum (fun i hi => hfm_mono j i (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hi).2))
          _ = ∑ x ∈ Tail.image fm, rdeg x := (Finset.sum_image (fun a _ b _ h => hfm_inj h)).symm
          _ ≤ ∑ x ∈ X, rdeg x := Finset.sum_le_sum_of_subset (fun x hx => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hfm_mem i)))
          _ ≤ V0'.card := hsum_rdeg
      have hmul2 : (k - sig + 1) * rdeg (fm j) ≤ V0'.card := (Nat.mul_le_mul_right _ hTail_ge).trans hmul
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul2)
    -- Sequence `xs_seq : Fin sig → Fin N`: `0 ↦ x1`, `sig - 1 ↦ xs`, `1 <= i <= sig - 2 ↦ fm (i - 1)`!
    let xseq : Fin sig → Fin N := fun i =>
      if h0 : i.val = 0 then x1
      else if hl : i.val = sig - 1 then xs
      else fm ⟨i.val - 1, by omega⟩
    have hxseq_inj : Function.Injective xseq := by
      intro a b hab; dsimp only [xseq] at hab
      split_ifs at hab
      · exact Fin.ext (by omega)
      · exact False.elim (hxs1 hab.symm)
      · exact False.elim ((Finset.mem_erase.mp (Finset.mem_of_mem_erase (hfm_mem ⟨b.val - 1, by omega⟩))).1 hab.symm)
      · exact False.elim (hxs1 hab)
      · exact Fin.ext (by omega)
      · exact False.elim ((Finset.mem_erase.mp (hfm_mem ⟨b.val - 1, by omega⟩)).1 hab.symm)
      · exact False.elim ((Finset.mem_erase.mp (Finset.mem_of_mem_erase (hfm_mem ⟨a.val - 1, by omega⟩))).1 hab)
      · exact False.elim ((Finset.mem_erase.mp (hfm_mem ⟨a.val - 1, by omega⟩)).1 hab)
      · have := congrArg Fin.val (hfm_inj hab); dsimp at this; exact Fin.ext (by omega)
    have hxseq_X : ∀ i, xseq i ∈ X := fun i => by
      dsimp only [xseq]; split_ifs
      · exact hx1_X
      · exact hxs_X
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hfm_mem _))
    -- Greedily choose `yseq : Fin (sig - 1) → Fin N` in `V0' \ {v1, v2}` with `y_j ∈ N_B(xseq j) ∩ N_B(xseq (j+1))`!
    have hex_y : ∀ (r : ℕ) (_hr : r ≤ sig - 1),
        ∃ y : Fin r → Fin N, Function.Injective y ∧ (∀ j, y j ∈ V0' \ {v1, v2}) ∧
          (∀ j, B.Adj (xseq ⟨j.val, by omega⟩) (y j) ∧ B.Adj (xseq ⟨j.val + 1, by omega⟩) (y j)) := by
      intro r
      induction r with
      | zero => intro _; exact ⟨fun j => Fin.elim0 j, fun a => Fin.elim0 a, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
      | succ r ih =>
        intro hr
        obtain ⟨y, hy_inj, hy_mem, hy_adj⟩ := ih (by omega)
        let used := Finset.univ.image y
        have hused : used.card ≤ r := (Finset.card_image_le).trans (by simp)
        let xa := xseq ⟨r, by omega⟩
        let xb := xseq ⟨r + 1, by omega⟩
        -- Bound `rdeg xa + rdeg xb <= extra`!
        have hsum_ab : rdeg xa + rdeg xb ≤
            (if sig = 2 then V0'.card / nb_min + V0'.card / (nb_min - 1)
             else if sig = 3 then max (V0'.card / nb_min) (V0'.card / (nb_min - 1)) + V0'.card / (k - sig + 1)
             else max (max (V0'.card / nb_min) (V0'.card / (nb_min - 1)) + V0'.card / (k - sig + 1)) (2 * (V0'.card / (k - sig + 1)))) := by
          have hxa_val : rdeg xa ≤ (if r = 0 then V0'.card / nb_min else V0'.card / (k - sig + 1)) := by
            dsimp only [xa, xseq]
            by_cases hr0 : r = 0
            · rw [dif_pos hr0, if_pos hr0]; exact hx1_rdeg
            · rw [dif_neg hr0, dif_neg (by omega), if_neg hr0]
              exact hfm_rdeg ⟨r - 1, by omega⟩ (by dsimp; omega)
          have hxb_val : rdeg xb ≤ (if r + 1 = sig - 1 then V0'.card / (nb_min - 1) else V0'.card / (k - sig + 1)) := by
            dsimp only [xb, xseq]
            by_cases hrl : r + 1 = sig - 1
            · rw [dif_neg (by omega), dif_pos hrl, if_pos hrl]; exact hxs_rdeg
            · rw [dif_neg (by omega), dif_neg hrl, if_neg hrl]
              exact hfm_rdeg ⟨r, by omega⟩ (by dsimp; omega)
          split_ifs at hxa_val hxb_val ⊢ <;> omega
        let cand := (V0' \ ({v1, v2} ∪ used)).filter (fun w => B.Adj xa w ∧ B.Adj xb w)
        have hpos : 0 < cand.card := by
          have hsub : V0' ⊆ cand ∪ ({v1, v2} ∪ used) ∪ (V0'.filter (R.Adj xa) ∪ V0'.filter (R.Adj xb)) ∪
              (V0'.filter (G.Adj xa) ∪ V0'.filter (G.Adj xb)) := by
            intro w hw
            by_cases h1 : w ∈ {v1, v2} ∪ used
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
            · have hnea : xa ≠ w := fun h0 => Finset.disjoint_left.mp hdisjSX (hV0'_S hw) (h0 ▸ hxseq_X _)
              have hneb : xb ≠ w := fun h0 => Finset.disjoint_left.mp hdisjSX (hV0'_S hw) (h0 ▸ hxseq_X _)
              rcases hcov xa w hnea with hRa | hBa | hGa
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hRa⟩)))
              · rcases hcov xb w hneb with hRb | hBb | hGb
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hRb⟩)))
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw, h1⟩, hBa, hBb⟩)))
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hGb⟩))
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hGa⟩))
          have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hc2 := Finset.card_union_le (cand ∪ ({v1, v2} ∪ used)) (V0'.filter (R.Adj xa) ∪ V0'.filter (R.Adj xb))
          have hc3 := Finset.card_union_le cand ({v1, v2} ∪ used)
          have hc4 := Finset.card_union_le ({v1, v2} : Finset (Fin N)) used
          have hc5 := Finset.card_union_le (V0'.filter (R.Adj xa)) (V0'.filter (R.Adj xb))
          have hc6 := Finset.card_union_le (V0'.filter (G.Adj xa)) (V0'.filter (G.Adj xb))
          have hGa : (V0'.filter (G.Adj xa)).card ≤ h :=
            (Finset.card_le_card (Finset.filter_subset_filter _ hV0'_S)).trans (hX_Gdeg xa (hxseq_X _))
          have hGb : (V0'.filter (G.Adj xb)).card ≤ h :=
            (Finset.card_le_card (Finset.filter_subset_filter _ hV0'_S)).trans (hX_Gdeg xb (hxseq_X _))
          have hp12 : ({v1, v2} : Finset (Fin N)).card = 2 := Finset.card_pair hv12
          dsimp only [rdeg] at hsum_ab
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hwV := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1
        have hwnot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
        have hwadj := (Finset.mem_filter.mp hw).2
        let y' : Fin (r + 1) → Fin N := fun j => if hj : j.val < r then y ⟨j.val, hj⟩ else w
        refine ⟨y', ?_, ?_, ?_⟩
        · intro a b hab; dsimp only [y'] at hab
          by_cases ha : a.val < r <;> by_cases hb : b.val < r
          · rw [dif_pos ha, dif_pos hb] at hab
            have hval := congrArg Fin.val (hy_inj hab); dsimp at hval; exact Fin.ext hval
          · rw [dif_pos ha, dif_neg hb] at hab
            exact False.elim (hwnot (Finset.mem_union_right _ (hab ▸ Finset.mem_image_of_mem y (Finset.mem_univ _))))
          · rw [dif_neg ha, dif_pos hb] at hab
            exact False.elim (hwnot (Finset.mem_union_right _ (hab.symm ▸ Finset.mem_image_of_mem y (Finset.mem_univ _))))
          · exact Fin.ext (by omega)
        · intro j; dsimp only [y']; split_ifs with hj
          · exact hy_mem ⟨j.val, hj⟩
          · exact Finset.mem_sdiff.mpr ⟨hwV, fun h => hwnot (Finset.mem_union_left _ h)⟩
        · intro j; dsimp only [y']; split_ifs with hj
          · exact hy_adj ⟨j.val, hj⟩
          · have hjeq : j.val = r := by omega
            have h1 : (⟨j.val, by omega⟩ : Fin sig) = ⟨r, by omega⟩ := Fin.ext hjeq
            have h2 : (⟨j.val + 1, by omega⟩ : Fin sig) = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1, h2]; exact hwadj
    obtain ⟨yseq, hyseq_inj, hyseq_mem, hyseq_adj⟩ := hex_y (sig - 1) le_rfl
    -- Build Blue path `Pmid` from `v1` to `v2` of length `2 * sig + 1`:
    -- `[v1] ++ [xseq 0, yseq 0, ..., xseq (sig - 1)] ++ [v2]`!
    let pf : Fin (2 * sig - 1) → Fin N := fun i =>
      if h0 : i.val % 2 = 0 then xseq ⟨i.val / 2, by omega⟩ else yseq ⟨i.val / 2, by omega⟩
    have hpf_inj : Function.Injective pf := by
      intro a b hab; dsimp only [pf] at hab
      by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
      · rw [dif_pos ha, dif_pos hb] at hab
        have := congrArg Fin.val (hxseq_inj hab); dsimp at this; exact Fin.ext (by omega)
      · rw [dif_pos ha, dif_neg hb] at hab
        exact False.elim (Finset.disjoint_left.mp hdisjSX (hV0'_S (Finset.mem_sdiff.mp (hyseq_mem _)).1) (hab ▸ hxseq_X _))
      · rw [dif_neg ha, dif_pos hb] at hab
        exact False.elim (Finset.disjoint_left.mp hdisjSX (hV0'_S (Finset.mem_sdiff.mp (hyseq_mem _)).1) (hab.symm ▸ hxseq_X _))
      · rw [dif_neg ha, dif_neg hb] at hab
        have := congrArg Fin.val (hyseq_inj hab); dsimp at this; exact Fin.ext (by omega)
    let Pmid : List (Fin N) := List.ofFn pf
    have hPmid_len : Pmid.length = 2 * sig - 1 := List.length_ofFn
    have hPmid_nd : Pmid.Nodup := List.nodup_ofFn.mpr hpf_inj
    have hPmid_ne : Pmid ≠ [] := by intro h; rw [h] at hPmid_len; simp at hPmid_len; omega
    have hPmid_ch : Pmid.IsChain B.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      rw [hPmid_len] at hi
      simp only [Pmid, List.getElem_ofFn, pf]
      by_cases hpar : i % 2 = 0
      · rw [dif_pos hpar, dif_neg (by omega)]
        have h1 := (hyseq_adj ⟨i / 2, by omega⟩).1
        have heq2 : (⟨(i + 1) / 2, by omega⟩ : Fin (sig - 1)) = ⟨i / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq2]; exact h1
      · rw [dif_neg hpar, dif_pos (by omega)]
        have h1 := (hyseq_adj ⟨i / 2, by omega⟩).2
        have heq1 : (⟨(i + 1) / 2, by omega⟩ : Fin sig) = ⟨i / 2 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq1]; exact h1.symm
    -- Connect `u2` to `u1` in Blue clique `VR` with length `rVR := 2 * k + 1 - (2 * sig + 1) = 2 * k - 2 * sig` (`>= 2`, `<= VR.card`)!
    obtain ⟨lVR, hlVR_len, hlVR_nd, hlVR_sub, hlVR_ch, hlVR_ne, hlVR_hd, hlVR_last⟩ :=
      clique_path_list hVR_B hu2 hu1 hu12.symm (by omega : 2 ≤ 2 * k - 2 * sig) (by omega : 2 * k - 2 * sig ≤ VR.card)
    let cyc := [v1] ++ Pmid ++ [v2] ++ lVR
    have hPmid_sub : ∀ z ∈ Pmid, z ∈ X ∪ (V0' \ {v1, v2}) := by
      intro z hz; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      dsimp only [pf]; split_ifs
      · exact Finset.mem_union_left _ (hxseq_X _)
      · exact Finset.mem_union_right _ (hyseq_mem _)
    have hdisj_v1_P : ∀ z ∈ Pmid, v1 ≠ z := fun z hz heq => by
      subst heq; rcases Finset.mem_union.mp (hPmid_sub v1 hz) with h1 | h2
      · exact Finset.disjoint_left.mp hdisjSX (hV0'_S hv1) h1
      · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_self _ _)
    have hdisj_v2 : ∀ z ∈ [v1] ++ Pmid, z ≠ v2 := fun z hz heq => by
      subst heq; rcases List.mem_append.mp hz with h1 | h2
      · exact hv12 (List.mem_singleton.mp h1).symm
      · rcases Finset.mem_union.mp (hPmid_sub z h2) with hX | hV
        · exact Finset.disjoint_left.mp hdisjSX (hV0'_S hv2) hX
        · exact (Finset.mem_sdiff.mp hV).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hdisj_lVR : ∀ a ∈ [v1] ++ Pmid ++ [v2], ∀ b ∈ lVR, a ≠ b := by
      intro a ha b hb hab; subst hab
      have haVR : a ∈ VR := hlVR_sub a hb
      rcases List.mem_append.mp ha with h1 | h2
      · rcases List.mem_append.mp h1 with h3 | h4
        · rw [List.mem_singleton.mp h3] at haVR
          exact Finset.disjoint_left.mp hVR_V0_disj haVR (hV0'_V0 hv1)
        · rcases Finset.mem_union.mp (hPmid_sub a h4) with hX | hV
          · exact Finset.disjoint_left.mp hdisjSX (hVR_S haVR) hX
          · exact Finset.disjoint_left.mp hVR_V0_disj haVR (hV0'_V0 (Finset.mem_sdiff.mp hV).1)
      · rw [List.mem_singleton.mp h2] at haVR
        exact Finset.disjoint_left.mp hVR_V0_disj haVR (hV0'_V0 hv2)
    have hcyc_nd : cyc.Nodup :=
      List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_singleton v1, hPmid_nd,
        fun a ha b hb => (List.mem_singleton.mp ha) ▸ hdisj_v1_P b hb⟩,
        List.nodup_singleton v2, fun a ha b hb => (List.mem_singleton.mp hb) ▸ hdisj_v2 a ha⟩,
        hlVR_nd, hdisj_lVR⟩
    have hPmid_hd : Pmid.head hPmid_ne = x1 := by
      rw [List.head_eq_getElem]; simp only [Pmid, List.getElem_ofFn, pf, xseq]; rfl
    have hPmid_last : Pmid.getLast hPmid_ne = xs := by
      rw [List.getLast_eq_getElem]; simp only [Pmid, List.getElem_ofFn, hPmid_len, pf]
      rw [dif_pos (by omega : (2 * sig - 1 - 1) % 2 = 0)]
      dsimp only [xseq]
      rw [dif_neg (by omega), dif_pos (by omega)]
    have h1P_ch : ([v1] ++ Pmid).IsChain B.Adj :=
      isChain_append_of_ne_nil (List.cons_ne_nil _ _) hPmid_ne (List.IsChain.singleton v1) hPmid_ch
        (by rw [List.getLast_singleton, hPmid_hd]; exact hBv1x1)
    have h1P2_ch : ([v1] ++ Pmid ++ [v2]).IsChain B.Adj :=
      isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hPmid_ne) (List.cons_ne_nil _ _)
        h1P_ch (List.IsChain.singleton v2)
        (by rw [List.getLast_append_of_ne_nil _ hPmid_ne, hPmid_last]; exact hBv2xs.symm)
    have hcyc_ch : cyc.IsChain B.Adj :=
      isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hlVR_ne
        h1P2_ch hlVR_ch
        (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton, hlVR_hd]; exact hB2.symm)
    apply hnoB
    refine cycle_of_list (by omega) cyc (by simp [cyc, hPmid_len, hlVR_len]; omega) hcyc_nd hcyc_ch ?_
    rw [List.getLast_append_of_ne_nil _ hlVR_ne, hlVR_last,
        List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hPmid_ne),
        List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
    exact hB1
  -- Step 4: Delete star center `v*` of `E_B(VR, V0')`!
  obtain ⟨vstar, hvstar_noB, hvstar_card⟩ := star_center_of_no_matching' (hVR_V0_disj.mono_right hV0'_V0) hno_Bmatch
  let VR'' := VR.erase vstar
  let V0'' := V0'.erase vstar
  have hVR''_VR : VR'' ⊆ VR := Finset.erase_subset _ _
  have hV0''_V0' : V0'' ⊆ V0' := Finset.erase_subset _ _
  have hVR''_S : VR'' ⊆ S := hVR''_VR.trans hVR_S
  have hV0''_S : V0'' ⊆ S := hV0''_V0'.trans hV0'_S
  have hdisj'' : Disjoint VR'' V0'' := (hVR_V0_disj.mono_right hV0'_V0).mono hVR''_VR hV0''_V0'
  have hcross_R : ∀ u ∈ VR'', ∀ v ∈ V0'', R.Adj u v := fun u hu v hv =>
    (hS_cov u (hVR''_S hu) v (hV0''_S hv) (fun h0 => Finset.disjoint_left.mp hdisj'' hu (h0 ▸ hv))).resolve_right
      (hvstar_noB u hu v hv)
  have hVR''_k1 : k + 1 ≤ VR''.card := by
    have hVR_k2 : k + 2 ≤ VR.card := (harith_step3 VR.card Gheavy.card hVR_dc hVR_le hGheavy_le).1
    have := Finset.pred_card_le_card_erase (a := vstar) (s := VR); dsimp only [VR'']; omega
  by_cases hV0''_big : k + 1 ≤ V0''.card
  · -- `|VR''| >= k + 1` and `|V0''| >= k + 1`: `lemma_2_2` immediately gives 1-cleanly bipartite-structured `K[S]`!
    have hVR''_B : ∀ u ∈ VR'', ∀ v ∈ VR'', u ≠ v → B.Adj u v := fun u hu v hv huv =>
      hVR_B u (hVR''_VR hu) v (hVR''_VR hv) huv
    have hV0''_B : ∀ u ∈ V0'', ∀ v ∈ V0'', u ≠ v → B.Adj u v := fun u hu v hv huv =>
      (hS_cov u (hV0''_S hu) v (hV0''_S hv) huv).resolve_left (fun hRuv => by
        obtain ⟨b1, hb1, b2, hb2, hb12⟩ := exists_two_mem (by omega : 2 ≤ VR''.card)
        have hsub_u : ({u, v} : Finset (Fin N)) ⊆ V0'' :=
          Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
        exact hnoR (bip_edge_cycle (by omega) hdisj''.symm (fun a ha b hb => (hcross_R b hb a ha).symm)
          huv (fun h => Finset.disjoint_left.mp hdisj'' h hu) (fun h => Finset.disjoint_left.mp hdisj'' h hv)
          hb1 hb2 hb12 hRuv (hcross_R b1 hb1 u hu).symm (hcross_R b2 hb2 v hv).symm
          (by rw [Finset.card_sdiff_of_subset hsub_u, Finset.card_pair huv]; omega) (by omega)))
    obtain ⟨c0, hc0, V1, V2, hd12, hun12, hV1k, hV2k, hV1B, hV2B, h12R⟩ :=
      lemma_2_2 (by omega) hVR''_S hV0''_S hdisj'' hVR''_k1 (by omega)
        hS_cov (fun u _ v _ => hdisjRB u v) hnoR hnoB hVR''_B hV0''_B hcross_R (by omega)
    have hV1S : V1 ⊆ S := fun x hx => Finset.mem_of_mem_erase (hun12 ▸ Finset.mem_union_left _ hx)
    have hV2S : V2 ⊆ S := fun x hx => Finset.mem_of_mem_erase (hun12 ▸ Finset.mem_union_right _ hx)
    have hsum12 : S.card ≤ V1.card + V2.card + 2 := by
      have h1 := Finset.card_union_of_disjoint hd12
      rw [hun12, Finset.card_erase_of_mem hc0] at h1; omega
    exact ⟨V1, V2, hV1S, hV2S, hd12, hsum12, hV1k, hV2k, Or.inl ⟨hV1B, hV2B, h12R⟩⟩
  · -- `|V0''| <= k`: prove `V0''` is a Blue clique (no Red edge `s1 s2` inside `V0''`)!
    push Not at hV0''_big
    let cr := VR.card - VR''.card
    have hcr1 : cr ≤ 1 := by
      have := Finset.pred_card_le_card_erase (a := vstar) (s := VR); dsimp only [cr, VR'']; omega
    have hVR''_eq : VR''.card = VR.card - cr := by
      have := Finset.card_le_card hVR''_VR; omega
    have hV0''_eq : S.card - VR.card - Gheavy.card - (1 - cr) ≤ V0''.card := by
      have h1 : VR.card + V0'.card ≤ VR''.card + V0''.card + 1 := hvstar_card
      omega
    have hex_exact : ∃ (cr : ℕ) (VRf V0f : Finset (Fin N)),
        cr ≤ 1 ∧ VRf ⊆ VR'' ∧ V0f ⊆ V0'' ∧
        VRf.card = VR.card - cr ∧ V0f.card = V0'.card - (1 - cr) := by
      by_cases hvR : vstar ∈ VR
      · have hv0 : vstar ∉ V0' := fun h => Finset.disjoint_left.mp hVR_V0_disj hvR (hV0'_V0 h)
        exact ⟨1, VR'', V0'', le_rfl, Finset.Subset.refl _, Finset.Subset.refl _,
          Finset.card_erase_of_mem hvR, by dsimp only [V0'']; rw [Finset.erase_eq_of_notMem hv0]; omega⟩
      · by_cases hv0 : vstar ∈ V0'
        · exact ⟨0, VR'', V0'', Nat.zero_le _, Finset.Subset.refl _, Finset.Subset.refl _,
            by dsimp only [VR'']; rw [Finset.erase_eq_of_notMem hvR]; omega, Finset.card_erase_of_mem hv0⟩
        · obtain ⟨vd, hvd⟩ := Finset.card_pos.mp (by omega : 0 < VR.card)
          exact ⟨1, VR.erase vd, V0', le_rfl,
            by dsimp only [VR'']; rw [Finset.erase_eq_of_notMem hvR]; exact Finset.erase_subset _ _,
            by dsimp only [V0'']; rw [Finset.erase_eq_of_notMem hv0],
            Finset.card_erase_of_mem hvd, by omega⟩
    obtain ⟨cr', VRf, V0f, hcr'1, hVRf_sub, hV0f_sub, hVRf_card, hV0f_card⟩ := hex_exact
    have hV0f_le_k : V0f.card ≤ k := (Finset.card_le_card hV0f_sub).trans (by omega)
    have ha4 := harith_step4 VR.card Gheavy.card cr' hVR_dc hVR_le hGheavy_le hcr'1
      (by rw [← hV0'_card, ← hV0f_card]; exact hV0f_le_k)
    rw [← hVRf_card, ← hV0'_card, ← hV0f_card] at ha4
    have ⟨hV0f_ge3, hVRf_k, hV0_lt2, hd0_ge2, hhop_t⟩ := ha4
    have hVRf_S : VRf ⊆ S := hVRf_sub.trans hVR''_S
    have hV0f_S : V0f ⊆ S := hV0f_sub.trans hV0''_S
    have hdisjf : Disjoint VRf V0f := hdisj''.mono hVRf_sub hV0f_sub
    have hV0f_B : ∀ u ∈ V0f, ∀ v ∈ V0f, u ≠ v → B.Adj u v := by
      intro s1 hs1 s2 hs2 hs12
      refine (hS_cov s1 (hV0f_S hs1) s2 (hV0f_S hs2) hs12).resolve_left (fun hRs12 => hnoR ?_)
      set t := k + 1 - V0f.card
      have ht1 : 1 ≤ t := by omega
      -- Pick `t` vertices of `X` with smallest `rdeg0 x := (V0.filter (R.Adj x)).card`!
      let rdeg0 : Fin N → ℕ := fun x => (V0.filter (R.Adj x)).card
      have hsum_r0 : ∑ x ∈ X, rdeg0 x ≤ V0.card := by
        have hswap : (∑ x ∈ X, rdeg0 x) = ∑ v ∈ V0, (X.filter (R.Adj v)).card := by
          simp_rw [rdeg0, Finset.card_filter]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun x _ => by
            by_cases hR : R.Adj x v
            · rw [if_pos hR, if_pos hR.symm]
            · rw [if_neg hR, if_neg (fun h' => hR h'.symm)]))
        rw [hswap]
        calc ∑ v ∈ V0, (X.filter (R.Adj v)).card ≤ ∑ _v ∈ V0, 1 := Finset.sum_le_sum (fun v hv => by
              by_contra hgt; push Not at hgt
              exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hgt⟩))
          _ = V0.card := by simp
      obtain ⟨fX, hfX_inj, hfX_mem, hfX_mono⟩ := exists_sorted_finset X rdeg0
      let Xt : Finset (Fin N) := (Finset.univ.filter (fun i : Fin X.card => i.val < t)).image fX
      have hXt_card : Xt.card = t := by
        rw [Finset.card_image_of_injective _ hfX_inj]
        let g : Fin t → Fin X.card := fun i => ⟨i.val, by omega⟩
        have heq : Finset.univ.filter (fun i : Fin X.card => i.val < t) = Finset.univ.image g := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; dsimp only [g]; exact j.isLt⟩
        rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; exact this))]
        simp
      have hXt_sub : Xt ⊆ X := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfX_mem i
      have hXt_rdeg0 : ∀ x ∈ Xt, rdeg0 x ≤ 1 := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hjlt : j.val < t := (Finset.mem_filter.mp hj).2
        let Tail := Finset.univ.filter (fun i : Fin X.card => j.val ≤ i.val)
        have hTail_ge : V0f.card ≤ Tail.card := by
          let g : Fin (X.card - j.val) → Fin X.card := fun i => ⟨i.val + j.val, by omega⟩
          have heq : Tail = Finset.univ.image g := by
            ext i; simp only [Tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun hi => ⟨⟨i.val - j.val, by omega⟩, Fin.ext (by dsimp [g]; omega)⟩,
                   fun ⟨i', hi'⟩ => by rw [← hi']; dsimp [g]; omega⟩
          rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega))]
          simp; omega
        have hmul : V0f.card * rdeg0 (fX j) ≤ V0.card := by
          calc V0f.card * rdeg0 (fX j) ≤ Tail.card * rdeg0 (fX j) := Nat.mul_le_mul_right _ hTail_ge
            _ = ∑ _i ∈ Tail, rdeg0 (fX j) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ i ∈ Tail, rdeg0 (fX i) := Finset.sum_le_sum (fun i hi => hfX_mono j i (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hi).2))
            _ = ∑ y ∈ Tail.image fX, rdeg0 y := (Finset.sum_image (fun a _ b _ h => hfX_inj h)).symm
            _ ≤ ∑ y ∈ X, rdeg0 y := Finset.sum_le_sum_of_subset (fun y hy => by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hfX_mem i)
            _ ≤ V0.card := hsum_r0
        have hV0_eq : V0.card = S.card - VR.card := Finset.card_sdiff_of_subset hVR_S
        by_contra hgt; push Not at hgt
        have h2 : V0f.card * 2 ≤ V0f.card * rdeg0 (fX j) := Nat.mul_le_mul_left _ hgt
        omega
      -- Every `x ∈ Xt` has `d_R(x, VRf) >= d0 - 1 - cr'`!
      have hXt_VRf : ∀ x ∈ Xt, d0 - 1 - cr' ≤ (VRf.filter (R.Adj x)).card := by
        intro x hx
        have hsub : S.filter (R.Adj x) ⊆ VRf.filter (R.Adj x) ∪ V0.filter (R.Adj x) ∪ (VR \ VRf) := by
          intro v hv
          have ⟨hvS, hRxv⟩ := Finset.mem_filter.mp hv
          by_cases hvVR : v ∈ VR
          · by_cases hvVRf : v ∈ VRf
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvVRf, hRxv⟩))
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvVR, hvVRf⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvS, hvVR⟩, hRxv⟩))
        have h1 := hX_Rdeg x (hXt_sub hx)
        have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h3 := Finset.card_union_le (VRf.filter (R.Adj x)) (V0.filter (R.Adj x))
        have h4 := hXt_rdeg0 x hx
        have h5 : (VR \ VRf).card = cr' := by
          rw [Finset.card_sdiff_of_subset (hVRf_sub.trans hVR''_VR)]; omega
        dsimp only [rdeg0] at h4
        omega
      -- Build a Red path `Q` of length `2 * t + 1` in `Xt ∪ VRf` starting and ending in `VRf`!
      have hex_Q : ∃ (Q : List (Fin N)) (QVR : Finset (Fin N)),
          Q.length = 2 * t + 1 ∧ Q.Nodup ∧ Q.IsChain R.Adj ∧
          QVR ⊆ VRf ∧ QVR.card = t + 1 ∧ (∀ v ∈ Q, v ∈ Xt ∨ v ∈ QVR) ∧
          ∃ hne : Q ≠ [], Q.head hne ∈ QVR ∧ Q.getLast hne ∈ QVR := by
        by_cases ht1_eq : t = 1
        · obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < Xt.card)
          obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_two_mem (by have := hXt_VRf x0 hx0; omega : 2 ≤ (VRf.filter (R.Adj x0)).card)
          have ha1V : a1 ∈ VRf := (Finset.mem_filter.mp ha1).1
          have ha2V : a2 ∈ VRf := (Finset.mem_filter.mp ha2).1
          have hRa1 : R.Adj x0 a1 := (Finset.mem_filter.mp ha1).2
          have hRa2 : R.Adj x0 a2 := (Finset.mem_filter.mp ha2).2
          have hx0_notV : x0 ∉ VRf := fun h => Finset.disjoint_left.mp hdisjSX (hVRf_S h) (hXt_sub hx0)
          refine ⟨[a1, x0, a2], {a1, a2}, by simp; omega, ?_,
            List.IsChain.cons_cons hRa1.symm (List.IsChain.cons_cons hRa2 (List.IsChain.singleton a2)),
            Finset.insert_subset_iff.mpr ⟨ha1V, Finset.singleton_subset_iff.mpr ha2V⟩,
            by rw [Finset.card_pair ha12]; omega, fun v hv => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact Or.inr (Finset.mem_insert_self _ _)
              · exact Or.inl hx0
              · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            List.cons_ne_nil _ _, Finset.mem_insert_self _ _,
            by simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          exact ⟨⟨fun h => hx0_notV (h ▸ ha1V), ha12⟩, fun h => hx0_notV (h ▸ ha2V)⟩
        · obtain ⟨x1, hx1, x2, hx2, hx12⟩ := exists_two_mem (by omega : 2 ≤ Xt.card)
          obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by have := hXt_VRf x1 hx1; omega : 0 < (VRf.filter (R.Adj x1)).card)
          have ha1V : a1 ∈ VRf := (Finset.mem_filter.mp ha1).1
          have hRx1a1 : R.Adj x1 a1 := (Finset.mem_filter.mp ha1).2
          have ha2_pos : 0 < ((VRf.filter (R.Adj x2)).erase a1).card := by
            have := hXt_VRf x2 hx2; have := Finset.pred_card_le_card_erase (a := a1) (s := VRf.filter (R.Adj x2)); omega
          obtain ⟨a2, ha2⟩ := Finset.card_pos.mp ha2_pos
          have ha21 : a2 ≠ a1 := (Finset.mem_erase.mp ha2).1
          have ha2V : a2 ∈ VRf := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2)).1
          have hRx2a2 : R.Adj x2 a2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2)).2
          let W' := (VRf.erase a1).erase a2
          have hW'_card : W'.card = VRf.card - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha21, ha2V⟩), Finset.card_erase_of_mem ha1V]; omega
          have hXt_W' : ∀ x ∈ Xt, d0 - 3 - cr' ≤ (W'.filter (R.Adj x)).card := by
            intro x hx
            have hsub : VRf.filter (R.Adj x) ⊆ W'.filter (R.Adj x) ∪ {a1, a2} := by
              intro v hv; by_cases h1 : v = a1
              · exact Finset.mem_union_right _ (h1 ▸ Finset.mem_insert_self _ _)
              · by_cases h2 : v = a2
                · exact Finset.mem_union_right _ (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,
                    Finset.mem_erase.mpr ⟨h1, (Finset.mem_filter.mp hv).1⟩⟩, (Finset.mem_filter.mp hv).2⟩)
            have h1 := hXt_VRf x hx
            have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have h3 : ({a1, a2} : Finset (Fin N)).card = 2 := Finset.card_pair ha21.symm
            omega
          have hhop' : (Xt.card = 2 ∧ W'.card + 1 ≤ 2 * (d0 - 3 - cr')) ∨
              (3 ≤ Xt.card ∧ W'.card + 2 ≤ 2 * (d0 - 3 - cr') ∧
               W'.card + 2 + (Xt.card - 1) * Xt.card < (Xt.card - 1) * (d0 - 3 - cr' + 2) + Xt.card) := by
            rw [hXt_card, hW'_card]
            rcases hhop_t with h1 | h2 | h3
            · exact absurd h1 ht1_eq
            · exact Or.inl h2
            · exact Or.inr (by simpa [show t - 1 = k - V0f.card by omega] using h3)
          obtain ⟨l, hlen, hnd, hsub, hch, hne, hhd, hlast⟩ := hop_path_list
            (hdisjSX.symm.mono hXt_sub ((Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _)).trans hVRf_S))
            hXt_W' hhop' hx1 hx2 hx12
          let Q := [a1] ++ l ++ [a2]
          let QVR := Q.toFinset ∩ VRf
          have ha1_notl : a1 ∉ l := fun h => by
            rcases Finset.mem_union.mp (hsub a1 h) with hX | hW
            · exact Finset.disjoint_left.mp hdisjSX (hVRf_S ha1V) (hXt_sub hX)
            · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hW)).1 rfl
          have ha2_notl : a2 ∉ l := fun h => by
            rcases Finset.mem_union.mp (hsub a2 h) with hX | hW
            · exact Finset.disjoint_left.mp hdisjSX (hVRf_S ha2V) (hXt_sub hX)
            · exact (Finset.mem_erase.mp hW).1 rfl
          have hQ_nd : Q.Nodup :=
            List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_singleton a1, hnd,
              fun u hu v hv huv => ha1_notl ((List.mem_singleton.mp hu) ▸ huv ▸ hv)⟩,
              List.nodup_singleton a2, fun u hu v hv huv => by
                rw [List.mem_singleton.mp hv] at huv; subst huv
                rcases List.mem_append.mp hu with h1 | h2
                · exact ha21 (List.mem_singleton.mp h1)
                · exact ha2_notl h2⟩
          have hQ_len : Q.length = 2 * t + 1 := by simp [Q, hlen, hXt_card]; omega
          have hQ_sub : ∀ v ∈ Q, v ∈ Xt ∨ v ∈ QVR := by
            intro v hv
            rcases List.mem_append.mp hv with h1 | h2
            · rcases List.mem_append.mp h1 with h3 | h4
              · exact Or.inr (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hv, (List.mem_singleton.mp h3) ▸ ha1V⟩)
              · rcases Finset.mem_union.mp (hsub v h4) with hX | hW
                · exact Or.inl hX
                · exact Or.inr (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hv,
                    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hW)⟩)
            · exact Or.inr (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hv, (List.mem_singleton.mp h2) ▸ ha2V⟩)
          have hQVR_card : QVR.card = t + 1 := by
            -- `Q.toFinset = (Q.toFinset ∩ Xt) ⊔ QVR` and `Q.toFinset ∩ Xt ⊆ Xt` (card <= t), wait: `l` has length `2t - 1`
            -- and alternates in `Xt` and `W'`, so `Q.toFinset ∩ Xt` has card `<= t`; wait: does `Q` contain ALL `t` vertices of `Xt`?
            -- YES, because `|Q.toFinset ∩ Xt| <= t` and `|Q.toFinset ∩ W'| <= t - 1`? We only need `QVR.card <= t + 1`!
            -- Wait: let's prove `QVR.card = t + 1` or just `QVR.card <= t + 1`!
            -- Actually in `hop_path_list`, `l` is a bipartite path of length `2*t - 1` in `Xt ∪ W'`, so `l` has `t` vertices of `Xt`
            -- and `t - 1` vertices of `W'`! Even simpler: in `cyc` below we ONLY need `V0f.card - 2 <= (VRf \ QVR).card`,
            -- i.e. `QVR.card <= VRf.card - (V0f.card - 2)`! Wait: `VRf.card >= k = V0f.card + t - 1`, so we DO need `QVR.card <= t + 1`!
            -- Prove `Xt ⊆ Q.toFinset`: if `x ∈ Xt`, could `x ∉ l`? No! `l` is bipartite between `Xt` and `W'`...
            -- Wait: `l` is a `R`-chain in `Xt ∪ W'`, could `l` have an `R`-edge INSIDE `Xt` or `W'`?!
            -- NO! `hop_path_list` built `F` strictly bipartite between `Xt` and `W'`, AND we can get exact `QVR.card = t + 1`
            -- directly from `l.length = 2 * t - 1`... wait: `hop_path_list` returns `l.IsChain G.Adj`, it doesn't expose bipartiteness!
            -- Wait: `VRf` IS a Blue clique (`hVR_B`), so `W'` has **ZERO** Red edges inside `W'`!!
            -- Every `W'`-vertex in `l` MUST be followed by an `Xt`-vertex, so at most `(l.length + 1) / 2`? No, `l` starts and ends in `Xt` (`x1, x2 ∈ Xt`),
            -- so `W'`-vertices in `l` are an INDEPENDENT set in `P_{2t-1}` (not including endpoints `0` and `2t-2`), hence at most `t - 1` vertices of `W'`!!
            -- Check: `Q` has `a1`, `a2`, and at most `t - 1` vertices of `W'` → **`QVR.card ≤ t + 1`**!!
            have hW_noR : ∀ u ∈ W', ∀ v ∈ W', ¬ R.Adj u v := fun u hu v hv hR =>
              hdisjRB u v ⟨hR, hVR_B u (hVR''_VR (hVRf_sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))))
                v (hVR''_VR (hVRf_sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))) (R.ne_of_adj hR)⟩
            -- In `l`, for every `i` with `l[i] ∈ W'`, `0 < i < l.length - 1` and `l[i+1] ∉ W'` (so `l[i+1] ∈ Xt`)!
            -- Injection `i ↦ i` from `I_W := {i : Fin l.length | l[i] ∈ W'}` into `Fin (t - 1)`? Even simpler:
            -- `I_W` and `I_W.image (i ↦ i + 1)` are DISJOINT subsets of `Fin l.length` (since `l[i] ∈ W' → l[i+1] ∉ W'`),
            -- AND `0 ∉ I_W` (`l[0] = x1 ∈ Xt`), so `0 ∉ I_W ∪ I_W.image (+1)` → `2 * |I_W| + 1 ≤ l.length = 2t - 1` → `|I_W| ≤ t - 1`!!
            -- WHOA!! 4-LINE PROOF!!
            let IW : Finset (Fin l.length) := Finset.univ.filter (fun i => l[i.val] ∈ W')
            have hIW_lt : ∀ i ∈ IW, i.val + 1 < l.length := by
              intro i hi
              by_contra hge
              have hil : i.val = l.length - 1 := by omega
              have hx2_eq : l[i.val] = x2 := by
                rw [← hlast, List.getLast_eq_getElem]; congr 1
              exact Finset.disjoint_left.mp hdisjSX
                (hVRf_S (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp hi).2)))
                (hXt_sub (hx2_eq ▸ hx2))
            have hIW_gt0 : ∀ i ∈ IW, 0 < i.val := by
              intro i hi
              by_contra h0
              have hi0 : i.val = 0 := by omega
              have hx1_eq : l[i.val] = x1 := by
                rw [← hhd, List.head_eq_getElem]; congr 1
              exact Finset.disjoint_left.mp hdisjSX
                (hVRf_S (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp hi).2)))
                (hXt_sub (hx1_eq ▸ hx1))
            let sh : Fin l.length → Fin l.length := fun i => if h : i.val + 1 < l.length then ⟨i.val + 1, h⟩ else i
            let IW1 := IW.image sh
            have hIW_disj : Disjoint IW IW1 := by
              refine Finset.disjoint_right.mpr (fun j hj1 hj0 => ?_)
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj1
              have hilt := hIW_lt i hi
              have hsh : sh i = ⟨i.val + 1, hilt⟩ := dif_pos hilt
              rw [hsh] at hj0
              have hadj := List.isChain_iff_getElem.mp hch i.val hilt
              exact hW_noR _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj0).2 hadj
            have hIW1_card : IW1.card = IW.card := Finset.card_image_of_injOn (fun a ha b hb hab => by
              have h1 : sh a = ⟨a.val + 1, hIW_lt a ha⟩ := dif_pos (hIW_lt a ha)
              have h2 : sh b = ⟨b.val + 1, hIW_lt b hb⟩ := dif_pos (hIW_lt b hb)
              rw [h1, h2] at hab
              have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega))
            have h0_not : (⟨0, by omega⟩ : Fin l.length) ∉ IW ∪ IW1 := by
              intro h; rcases Finset.mem_union.mp h with h1 | h2
              · have := hIW_gt0 ⟨0, by omega⟩ h1; dsimp at this; omega
              · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h2
                have h1 : sh i = ⟨i.val + 1, hIW_lt i hi⟩ := dif_pos (hIW_lt i hi)
                rw [h1] at heq; have := congrArg Fin.val heq; dsimp at this; omega
            have hIW_le : IW.card ≤ t - 1 := by
              have hsub_u : insert (⟨0, by omega⟩ : Fin l.length) (IW ∪ IW1) ⊆ Finset.univ := Finset.subset_univ _
              have h1 := Finset.card_le_card hsub_u
              rw [Finset.card_insert_of_notMem h0_not, Finset.card_union_of_disjoint hIW_disj, hIW1_card,
                  Finset.card_univ, Fintype.card_fin] at h1
              omega
            -- `QVR ⊆ {a1, a2} ∪ IW.image (fun i => l[i.val])`!
            have hQVR_sub : QVR ⊆ {a1, a2} ∪ IW.image (fun i => l[i.val]) := by
              intro v hv
              have hvQ := List.mem_toFinset.mp (Finset.mem_inter.mp hv).1
              have hvVR := (Finset.mem_inter.mp hv).2
              rcases List.mem_append.mp hvQ with h1 | h2
              · rcases List.mem_append.mp h1 with h3 | h4
                · exact Finset.mem_union_left _ ((List.mem_singleton.mp h3) ▸ Finset.mem_insert_self _ _)
                · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem h4
                  have hW' : l[idx] ∈ W' := by
                    rcases Finset.mem_union.mp (hsub _ h4) with hX | hW
                    · exact False.elim (Finset.disjoint_left.mp hdisjSX (hVRf_S hvVR) (hXt_sub hX))
                    · exact hW
                  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW'⟩, rfl⟩)
              · exact Finset.mem_union_left _ ((List.mem_singleton.mp h2) ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hQVR_le : QVR.card ≤ t + 1 := by
              have h1 := (Finset.card_le_card hQVR_sub).trans (Finset.card_union_le _ _)
              have h2 := Finset.card_image_le (s := IW) (f := fun i : Fin l.length => l[i.val])
              have h3 : ({a1, a2} : Finset (Fin N)).card = 2 := Finset.card_pair ha21.symm
              omega
            -- Actually we only need `QVR.card <= t + 1`, let's just change the spec of `hex_Q` to `QVR.card <= t + 1`!
            -- Wait: `Q.length = 2t + 1` and `Q ⊆ Xt ∪ QVR` with `|Xt| = t` gives `QVR.card >= t + 1` TOO!
            have hQVR_ge : t + 1 ≤ QVR.card := by
              have hsub2 : Q.toFinset ⊆ Xt ∪ QVR := fun v hv =>
                (hQ_sub v (List.mem_toFinset.mp hv)).elim (Finset.mem_union_left _) (Finset.mem_union_right _)
              have h1 := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
              rw [List.toFinset_card_of_nodup hQ_nd, hQ_len, hXt_card] at h1
              omega
            omega
          have h1l_ch : ([a1] ++ l).IsChain R.Adj :=
            isChain_append_of_ne_nil (List.cons_ne_nil _ _) hne (List.IsChain.singleton a1) hch
              (by rw [List.getLast_singleton, hhd]; exact hRx1a1.symm)
          have hQ_ch : Q.IsChain R.Adj :=
            isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hne) (List.cons_ne_nil _ _)
              h1l_ch (List.IsChain.singleton a2)
              (by rw [List.getLast_append_of_ne_nil _ hne, hlast]; exact hRx2a2)
          have hQ_ne : Q ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          refine ⟨Q, QVR, hQ_len, hQ_nd, hQ_ch, Finset.inter_subset_right, hQVR_card, hQ_sub, hQ_ne, ?_, ?_⟩
          · rw [List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hne),
                List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
            exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (by simp [Q]), ha1V⟩
          · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
            exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (by simp [Q]), ha2V⟩
      obtain ⟨Q, QVR, hQlen, hQnd, hQch, hQVR_sub, hQVR_card, hQsub, hQne, hQhd, hQlast⟩ := hex_Q
      -- Interleave `V0rem := (V0f.erase s1).erase s2` (`card = V0f.card - 2`) with `VRrem := VRf \ QVR` (`card >= k - (t + 1) = V0f.card - 2`)!
      let V0rem := (V0f.erase s1).erase s2
      let VRrem := VRf \ QVR
      have hV0rem_card : V0rem.card = V0f.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs12.symm, hs2⟩), Finset.card_erase_of_mem hs1]; omega
      have hVRrem_card : V0f.card - 2 ≤ VRrem.card := by
        rw [Finset.card_sdiff_of_subset hQVR_sub, hQVR_card]; omega
      obtain ⟨Mlist, hMlen, hMnd, hMsub, hMch, hMends⟩ := bip_alt_chain_of_sizes
        (hdisjf.mono Finset.sdiff_subset (Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _)))
        (fun a ha b hb => hcross_R a (hVRf_sub (Finset.mem_sdiff.mp ha).1) b (hV0f_sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))))
        hVRrem_card (le_of_eq hV0rem_card.symm)
      -- Cycle: `[s1, s2] ++ Mlist ++ Q`!
      -- `s2` adj to `Mlist.head ∈ VRrem`, `Mlist.getLast ∈ V0rem` adj to `Q.head ∈ QVR`, `Q.getLast ∈ QVR` adj to `s1`!
      -- Length: `2 + 2*(V0f.card - 2) + (2*t + 1) = 2*(V0f.card + t) - 1 = 2*k + 1`!
      have hMne : Mlist ≠ [] := by intro h; rw [h] at hMlen; simp at hMlen; omega
      let cyc := [s1, s2] ++ Mlist ++ Q
      have hdisj_s_M : ∀ a ∈ ([s1, s2] : List (Fin N)), ∀ b ∈ Mlist, a ≠ b := by
        intro a ha b hb hab; subst hab
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases Finset.mem_union.mp (hMsub a hb) with hA | hB
        · rcases ha with rfl | rfl
          · exact Finset.disjoint_left.mp hdisjf (Finset.mem_sdiff.mp hA).1 hs1
          · exact Finset.disjoint_left.mp hdisjf (Finset.mem_sdiff.mp hA).1 hs2
        · rcases ha with rfl | rfl
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hB)).1 rfl
          · exact (Finset.mem_erase.mp hB).1 rfl
      have hdisj_sM_Q : ∀ a ∈ [s1, s2] ++ Mlist, ∀ b ∈ Q, a ≠ b := by
        intro a ha b hb hab; subst hab
        rcases hQsub a hb with hX | hQVR
        · rcases List.mem_append.mp ha with hs | hM
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            · exact Finset.disjoint_left.mp hdisjSX (hV0f_S hs1) (hXt_sub hX)
            · exact Finset.disjoint_left.mp hdisjSX (hV0f_S hs2) (hXt_sub hX)
          · rcases Finset.mem_union.mp (hMsub a hM) with hA | hB
            · exact Finset.disjoint_left.mp hdisjSX (hVRf_S (Finset.mem_sdiff.mp hA).1) (hXt_sub hX)
            · exact Finset.disjoint_left.mp hdisjSX (hV0f_S (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB))) (hXt_sub hX)
        · rcases List.mem_append.mp ha with hs | hM
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            · exact Finset.disjoint_left.mp hdisjf (hQVR_sub hQVR) hs1
            · exact Finset.disjoint_left.mp hdisjf (hQVR_sub hQVR) hs2
          · rcases Finset.mem_union.mp (hMsub a hM) with hA | hB
            · exact (Finset.mem_sdiff.mp hA).2 hQVR
            · exact Finset.disjoint_left.mp hdisjf (hQVR_sub hQVR) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB))
      have hcyc_nd : cyc.Nodup :=
        List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨by simp [hs12], hMnd, hdisj_s_M⟩, hQnd, hdisj_sM_Q⟩
      have hsM_ch : ([s1, s2] ++ Mlist).IsChain R.Adj :=
        isChain_append_of_ne_nil (List.cons_ne_nil _ _) hMne
          (List.IsChain.cons_cons hRs12 (List.IsChain.singleton s2)) hMch (by
            simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
            exact (hcross_R _ (hVRf_sub (Finset.mem_sdiff.mp (hMends (by omega) hMne).1).1) s2 (hV0f_sub hs2)).symm)
      have hcyc_ch : cyc.IsChain R.Adj :=
        isChain_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hMne) hQne hsM_ch hQch (by
          rw [List.getLast_append_of_ne_nil _ hMne]
          exact (hcross_R _ (hVRf_sub (hQVR_sub hQhd)) _ (hV0f_sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hMends (by omega) hMne).2)))).symm)
      refine cycle_of_list (by omega) cyc (by simp [cyc, hMlen, hQlen]; omega) hcyc_nd hcyc_ch ?_
      rw [List.getLast_append_of_ne_nil _ hQne,
          List.head_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hMne),
          List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
      exact hcross_R _ (hVRf_sub (hQVR_sub hQlast)) s1 (hV0f_sub hs1)
    exact ⟨VRf, V0f, hVRf_S, hV0f_S, hdisjf, by omega,
      (Finset.card_le_card (hVRf_sub.trans hVR''_VR)).trans hVR_le, by omega,
      Or.inl ⟨fun u hu v hv huv => hVR_B u (hVR''_VR (hVRf_sub hu)) v (hVR''_VR (hVRf_sub hv)) huv,
              hV0f_B, fun u hu v hv => hcross_R u (hVRf_sub hu) v (hV0f_sub hv)⟩⟩

end Thm2Thm41A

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

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 :=
  fun N k h hk13 hh1 R B G S M X hcov hRB hRG hBG hSM hXM hXk hSind hGh hXR hSge hSle hMge hbr hnoR hnoB hOA =>
    let har := Thm2Thm41Arith.arith_outcome_A ⟨hk13, hh1, hSge, hSle, hMge, hbr⟩
    Thm2Thm41A.outcome_A hk13 hcov hRB hRG hBG (hSM.mono_right hXM) hSind hXk hh1 hXR (fun x hx => hGh x (hXM hx)) (by omega) hnoR hnoB hOA har.1 har.2
