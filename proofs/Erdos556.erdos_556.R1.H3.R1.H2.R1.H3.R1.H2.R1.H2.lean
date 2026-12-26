import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1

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

/- === Bundled from Thm2_Thm31.lean === -/

namespace Thm2Thm31

open SimpleGraph Finset Thm2Common HopSpanning
open scoped Classical

/- ### Part 1: Sharp Clique-Insertion Lemma (`theta = q + 1`) -/

private lemma exists_non_same_path_pair {V : Type*} [DecidableEq V]
    (P : List (List V)) (hPne : ∀ p ∈ P, p ≠ []) (hnd : P.flatten.Nodup)
    {S : Finset V} (hS3 : 3 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧
      ∀ p (hp : p ∈ P), ¬ ((p.head (hPne p hp) = u ∧ p.getLast (hPne p hp) = v) ∨
                           (p.head (hPne p hp) = v ∧ p.getLast (hPne p hp) = u)) := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_two_mem (by omega : 2 ≤ S.card)
  have hS3' : 0 < ((S.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩), Finset.card_erase_of_mem ha]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hS3'
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
  have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
  by_cases h1 : ∀ p (hp : p ∈ P), ¬ ((p.head (hPne p hp) = a ∧ p.getLast (hPne p hp) = b) ∨
                                     (p.head (hPne p hp) = b ∧ p.getLast (hPne p hp) = a))
  · exact ⟨a, ha, b, hb, hab, h1⟩
  · push Not at h1
    obtain ⟨p0, hp0, hpair⟩ := h1
    refine ⟨a, ha, c, hcS, hca.symm, fun p hp hpc => ?_⟩
    -- Both `p0` and `p` contain `a`; since `P.flatten.Nodup`, we must have `p = p0`!
    have ha_p0 : a ∈ p0 := by rcases hpair with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact h ▸ List.head_mem _; exact h ▸ List.getLast_mem _]
    have ha_p : a ∈ p := by rcases hpc with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact h ▸ List.head_mem _; exact h ▸ List.getLast_mem _]
    obtain ⟨i, hi, hp0_eq⟩ := List.getElem_of_mem hp0
    obtain ⟨j, hj, hp_eq⟩ := List.getElem_of_mem hp
    have hij : i = j := by
      by_contra hne
      have hdisj : List.Disjoint P[i] P[j] := by
        have hpw := (List.nodup_flatten.mp hnd).2
        rw [List.pairwise_iff_getElem] at hpw
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hpw i j hi hj hlt
        · exact (hpw j i hj hi hgt).symm
      exact hdisj (hp0_eq ▸ ha_p0) (hp_eq ▸ ha_p)
    have hpp0 : p = p0 := by subst hij; exact hp_eq.symm.trans hp0_eq
    subst hpp0
    rcases hpair with ⟨h1h, h1l⟩ | ⟨h1h, h1l⟩ <;> rcases hpc with ⟨h2h, h2l⟩ | ⟨h2h, h2l⟩
    · exact hcb (h2l.symm.trans h1l)
    · exact hab (h2l.symm.trans h1l)
    · exact hab (h2h.symm.trans h1h)
    · exact hcb (h2h.symm.trans h1h)

private lemma isChain_reverse_symm {V : Type*} {G : SimpleGraph V} {l : List V}
    (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b s =>
      have hab : G.Adj a b := by cases h with | cons_cons h1 _ => exact h1
      have ht : (b :: s).IsChain G.Adj := by cases h with | cons_cons _ h2 => exact h2
      rw [List.reverse_cons]
      have hne1 : (b :: s).reverse ≠ [] := by simp
      refine isChain_append_of_ne_nil hne1 (List.cons_ne_nil _ _) (ih ht) (List.IsChain.singleton a) ?_
      have hlast : (b :: s).reverse.getLast hne1 = b := by simp
      rw [hlast]; exact hab.symm

private lemma nodup_flatten_of_replace_one {V : Type*} {L1 L2 : List (List V)} {p p' : List V}
    (hnd : (L1 ++ p :: L2).flatten.Nodup)
    (hp'nd : p'.Nodup)
    (hsub : ∀ x ∈ p', x ∈ p ∨ x ∉ (L1 ++ p :: L2).flatten) :
    (L1 ++ p' :: L2).flatten.Nodup := by
  simp only [List.flatten_append, List.flatten_cons] at hnd ⊢
  have h1 := List.nodup_append.mp hnd
  have h2 := List.nodup_append.mp h1.2.1
  refine List.nodup_append.mpr ⟨h1.1, List.nodup_append.mpr ⟨hp'nd, h2.2.1, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    subst hxy
    rcases hsub x hx with hxp | hxn
    · exact h2.2.2 x hxp x hy rfl
    · exact hxn (by simp [hy])
  · intro x hx y hy hxy
    subst hxy
    rcases List.mem_append.mp hy with hyp' | hy2
    · rcases hsub x hyp' with hxp | hxn
      · exact h1.2.2 x hx x (List.mem_append_left _ hxp) rfl
      · exact hxn (by simp [hx])
    · exact h1.2.2 x hx x (List.mem_append_right _ hy2) rfl

private lemma split_list_at_mem {α : Type*} {a : α} {L : List α} (ha : a ∈ L) :
    ∃ L1 L2 : List α, L = L1 ++ a :: L2 := List.append_of_mem ha

private lemma split_list_at_two_mem {α : Type*} {a b : α} {L : List α}
    (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    ∃ L1 L2 L3 : List α, (L = L1 ++ a :: L2 ++ b :: L3) ∨ (L = L1 ++ b :: L2 ++ a :: L3) := by
  obtain ⟨L1, R, rfl⟩ := List.append_of_mem ha
  have hb' : b ∈ L1 ∨ b ∈ R := by
    rcases List.mem_append.mp hb with h | h
    · exact Or.inl h
    · rcases List.mem_cons.mp h with rfl | h2
      · exact absurd rfl hab
      · exact Or.inr h2
  rcases hb' with hbL | hbR
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem hbL
    exact ⟨A, B, R, Or.inr (by simp [List.append_assoc])⟩
  · obtain ⟨B, C, rfl⟩ := List.append_of_mem hbR
    exact ⟨L1, B, C, Or.inl (by simp [List.append_assoc])⟩

/-- Core linear-forest induction for the Sharp Clique-Insertion Lemma (`theta = q + 1`). -/
private lemma linear_forest_build {V : Type*} [DecidableEq V] {B : SimpleGraph V}
    {V2 : Finset V} {q : ℕ} (hq : 1 ≤ q) :
    ∀ (l : List V), 1 ≤ l.length → l.length ≤ q → l.Nodup →
      (∀ x ∈ l, x ∉ V2) →
      (∀ x ∈ l, q + 1 ≤ (V2.filter (B.Adj x)).card) →
      ∃ P : List (List V),
        P ≠ [] ∧ P.length ≤ l.length ∧
        (∀ p ∈ P, 3 ≤ p.length ∧ p.IsChain B.Adj ∧
          ∀ hne : p ≠ [], p.head hne ∈ V2 ∧ p.getLast hne ∈ V2) ∧
        P.flatten.Nodup ∧
        (∀ v ∈ P.flatten, v ∈ l ∨ v ∈ V2) ∧
        (∀ x ∈ l, x ∈ P.flatten) ∧
        P.flatten.length = 2 * l.length + P.length := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x t ih =>
    intro _ hlen hnd hnotV2 hdeg
    cases t with
    | nil =>
      have hxdeg : 2 ≤ (V2.filter (B.Adj x)).card := by
        have := hdeg x List.mem_cons_self; omega
      obtain ⟨u, hu, v, hv, huv⟩ := exists_two_mem hxdeg
      have huV : u ∈ V2 := (Finset.mem_filter.mp hu).1
      have hvV : v ∈ V2 := (Finset.mem_filter.mp hv).1
      have hxu : B.Adj x u := (Finset.mem_filter.mp hu).2
      have hxv : B.Adj x v := (Finset.mem_filter.mp hv).2
      have hxnot : x ∉ V2 := hnotV2 x List.mem_cons_self
      refine ⟨[[u, x, v]], List.cons_ne_nil _ _, by simp, ?_, ?_, ?_, ?_, by simp⟩
      · intro p hp; rw [List.mem_singleton.mp hp]
        refine ⟨by simp, List.IsChain.cons_cons hxu.symm (List.IsChain.cons_cons hxv (List.IsChain.singleton v)),
          fun _ => ⟨huV, hvV⟩⟩
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨fun h => hxnot (h ▸ huV), huv⟩, fun h => hxnot (h.symm ▸ hvV)⟩
      · intro w hw; simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact Or.inr huV
        · exact Or.inl List.mem_cons_self
        · exact Or.inr hvV
      · intro y hy; rw [List.mem_singleton.mp hy]; simp
    | cons x' t' =>
      set rest := x' :: t'
      have hrest_len1 : 1 ≤ rest.length := by simp [rest]
      have hrest_lenq : rest.length ≤ q := by simp [rest] at hlen ⊢; omega
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hx_not_rest : x ∉ rest := (List.nodup_cons.mp hnd).1
      have hx_notV2 : x ∉ V2 := hnotV2 x List.mem_cons_self
      obtain ⟨P, hPne, hPlen, hPprops, hPnd, hPsub, hPcov, hPflat_len⟩ :=
        ih hrest_len1 hrest_lenq hrest_nd
          (fun y hy => hnotV2 y (List.mem_cons_of_mem _ hy))
          (fun y hy => hdeg y (List.mem_cons_of_mem _ hy))
      have hPne_el : ∀ p ∈ P, p ≠ [] := fun p hp h => by
        have := (hPprops p hp).1; rw [h] at this; simp at this
      have hx_not_flat : x ∉ P.flatten := fun h => by
        rcases hPsub x h with h1 | h2
        · exact hx_not_rest h1
        · exact hx_notV2 h2
      -- Count endpoints and internal vertices of `P` in `V2`!
      let V2used : Finset V := V2.filter (fun v => v ∈ P.flatten)
      let Ends : Finset V := P.attach.foldr (fun p acc =>
        insert (p.1.head (hPne_el p.1 p.2)) (insert (p.1.getLast (hPne_el p.1 p.2)) acc)) ∅
      have hmem_Ends : ∀ v, v ∈ Ends ↔ ∃ p, ∃ hp : p ∈ P,
          v = p.head (hPne_el p hp) ∨ v = p.getLast (hPne_el p hp) := by
        intro v
        suffices ∀ (L : List (List V)) (hL : ∀ p ∈ L, p ≠ []),
            v ∈ L.attach.foldr (fun p acc => insert (p.1.head (hL p.1 p.2)) (insert (p.1.getLast (hL p.1 p.2)) acc)) ∅ ↔
              ∃ p, ∃ hp : p ∈ L, v = p.head (hL p hp) ∨ v = p.getLast (hL p hp) from this P hPne_el
        intro L hL
        induction L with
        | nil => simp
        | cons a s ihL =>
          simp only [List.attach_cons, List.foldr_cons, Finset.mem_insert]
          have ih' := ihL (fun p hp => hL p (List.mem_cons_of_mem _ hp))
          have hmap : (List.map (fun x => (⟨x.1, List.mem_cons_of_mem a x.2⟩ : {y // y ∈ a :: s})) s.attach).foldr
              (fun p acc => insert (p.1.head (hL p.1 p.2)) (insert (p.1.getLast (hL p.1 p.2)) acc)) (∅ : Finset V) =
              s.attach.foldr (fun p acc => insert (p.1.head (hL p.1 (List.mem_cons_of_mem a p.2)))
                (insert (p.1.getLast (hL p.1 (List.mem_cons_of_mem a p.2))) acc)) (∅ : Finset V) := by
            rw [List.foldr_map]
          rw [hmap, ih']
          constructor
          · rintro (rfl | rfl | ⟨p, hp, h⟩)
            · exact ⟨a, List.mem_cons_self, Or.inl rfl⟩
            · exact ⟨a, List.mem_cons_self, Or.inr rfl⟩
            · exact ⟨p, List.mem_cons_of_mem _ hp, h⟩
          · rintro ⟨p, hp, h⟩
            rcases List.mem_cons.mp hp with rfl | hps
            · rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨p, hps, h⟩)
      have hEnds_sub : Ends ⊆ V2used := by
        intro v hv
        obtain ⟨p, hp, h⟩ := (hmem_Ends v).mp hv
        refine Finset.mem_filter.mpr ⟨?_, List.mem_flatten.mpr ⟨p, hp, ?_⟩⟩
        · rcases h with rfl | rfl
          · exact ((hPprops p hp).2.2 (hPne_el p hp)).1
          · exact ((hPprops p hp).2.2 (hPne_el p hp)).2
        · rcases h with rfl | rfl; exact List.head_mem _; exact List.getLast_mem _
      have hV2used_card : V2used.card = rest.length + P.length := by
        have hflat_card : P.flatten.toFinset.card = P.flatten.length := List.toFinset_card_of_nodup hPnd
        have hdisj_rv : Disjoint rest.toFinset V2used := Finset.disjoint_left.mpr (fun v hv1 hv2 =>
          hnotV2 v (List.mem_cons_of_mem _ (List.mem_toFinset.mp hv1)) (Finset.mem_filter.mp hv2).1)
        have hun : rest.toFinset ∪ V2used = P.flatten.toFinset := by
          ext v; simp only [Finset.mem_union, List.mem_toFinset, V2used, Finset.mem_filter]
          constructor
          · rintro (h | ⟨_, h⟩); exact hPcov v h; exact h
          · intro h; rcases hPsub v h with h1 | h2; exact Or.inl h1; exact Or.inr ⟨h2, h⟩
        have h1 := Finset.card_union_of_disjoint hdisj_rv
        rw [hun, hflat_card, List.toFinset_card_of_nodup hrest_nd, hPflat_len] at h1
        omega
      have hEnds_card : Ends.card = 2 * P.length := by
        -- Distinct paths in `P` have disjoint vertices, and each path has length >= 3 so head != getLast!
        have hhead_ne_last : ∀ p (hp : p ∈ P), p.head (hPne_el p hp) ≠ p.getLast (hPne_el p hp) := by
          intro p hp heq
          have hpnd : p.Nodup := (List.nodup_flatten.mp hPnd).1 p hp
          have hp3 : 3 ≤ p.length := (hPprops p hp).1
          rw [List.head_eq_getElem, List.getLast_eq_getElem] at heq
          have hidx : 0 = p.length - 1 := (List.Nodup.getElem_inj_iff hpnd).mp heq
          omega
        let endPair : Fin P.length → Finset V := fun i =>
          {P[i].head (hPne_el P[i] (List.getElem_mem i.isLt)),
           P[i].getLast (hPne_el P[i] (List.getElem_mem i.isLt))}
        have hEnds_eq : Ends = Finset.univ.biUnion endPair := by
          ext v; rw [hmem_Ends, Finset.mem_biUnion]
          constructor
          · rintro ⟨p, hp, h⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
            refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
            simp only [endPair, Finset.mem_insert, Finset.mem_singleton]; exact h
          · rintro ⟨i, _, hv⟩
            simp only [endPair, Finset.mem_insert, Finset.mem_singleton] at hv
            exact ⟨P[i], List.getElem_mem i.isLt, hv⟩
        rw [hEnds_eq, Finset.card_biUnion]
        · have h2 : ∀ i : Fin P.length, (endPair i).card = 2 := fun i =>
            Finset.card_pair (hhead_ne_last P[i] (List.getElem_mem i.isLt))
          simp [h2, mul_comm]
        · intro i _ j _ hij
          refine Finset.disjoint_left.mpr (fun v hvi hvj => ?_)
          have hdisj : List.Disjoint P[i.val] P[j.val] := by
            have hpw := (List.nodup_flatten.mp hPnd).2
            rw [List.pairwise_iff_getElem] at hpw
            rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
            · exact hpw i.val j.val i.isLt j.isLt hlt
            · exact (hpw j.val i.val j.isLt i.isLt hgt).symm
          have h1 : v ∈ P[i.val] := by
            simp only [endPair, Finset.mem_insert, Finset.mem_singleton] at hvi
            rcases hvi with rfl | rfl; exact List.head_mem _; exact List.getLast_mem _
          have h2 : v ∈ P[j.val] := by
            simp only [endPair, Finset.mem_insert, Finset.mem_singleton] at hvj
            rcases hvj with rfl | rfl; exact List.head_mem _; exact List.getLast_mem _
          exact hdisj h1 h2
      let Internals : Finset V := V2used \ Ends
      have hInt_card : Internals.card ≤ q - 2 := by
        rw [Finset.card_sdiff_of_subset hEnds_sub, hV2used_card, hEnds_card]
        have hPpos : 1 ≤ P.length := List.length_pos_iff.mpr hPne
        simp only [rest, List.length_cons] at hlen ⊢
        omega
      let Avail : Finset V := (V2.filter (B.Adj x)) \ Internals
      have hAvail_card : 3 ≤ Avail.card := by
        have h1 : (V2.filter (B.Adj x)).card ≤ Avail.card + Internals.card := by
          have hsub : V2.filter (B.Adj x) ⊆ Avail ∪ Internals := by
            intro v hv; by_cases h : v ∈ Internals
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := hdeg x List.mem_cons_self
        have hq2 : 2 ≤ q := by simp [rest] at hlen; omega
        omega
      obtain ⟨u, huA, v, hvA, huv, hnot_same⟩ := exists_non_same_path_pair P hPne_el hPnd hAvail_card
      have huV : u ∈ V2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huA).1).1
      have hxu : B.Adj x u := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huA).1).2
      have hu_notI : u ∉ Internals := (Finset.mem_sdiff.mp huA).2
      have hvV : v ∈ V2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvA).1).1
      have hxv : B.Adj x v := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvA).1).2
      have hv_notI : v ∉ Internals := (Finset.mem_sdiff.mp hvA).2
      -- Helper: orient a path `p ∈ P` so a given endpoint `w` is its `getLast`!
      have horient_last : ∀ (p : List V) (hp : p ∈ P) (w : V),
          (w = p.head (hPne_el p hp) ∨ w = p.getLast (hPne_el p hp)) →
          ∃ p' : List V, p'.length = p.length ∧ p'.Nodup ∧ (∀ z, z ∈ p' ↔ z ∈ p) ∧
            p'.IsChain B.Adj ∧ ∀ hne : p' ≠ [],
              p'.head hne ∈ V2 ∧ p'.getLast hne = w := by
        intro p hp w hw
        have hpnd : p.Nodup := (List.nodup_flatten.mp hPnd).1 p hp
        rcases hw with rfl | rfl
        · refine ⟨p.reverse, List.length_reverse, List.nodup_reverse.mpr hpnd, fun z => List.mem_reverse,
            isChain_reverse_symm (hPprops p hp).2.1, fun hne => ?_⟩
          refine ⟨?_, ?_⟩
          · rw [List.head_reverse]; exact ((hPprops p hp).2.2 (hPne_el p hp)).2
          · rw [List.getLast_reverse]
        · exact ⟨p, rfl, hpnd, fun _ => Iff.rfl, (hPprops p hp).2.1,
            fun hne => ⟨((hPprops p hp).2.2 hne).1, rfl⟩⟩
      -- Helper: if `w ∈ V2` is in `P.flatten` and `w ∉ Internals`, then `w ∈ Ends`!
      have hflat_to_end : ∀ w ∈ V2, w ∉ Internals → w ∈ P.flatten →
          ∃ p, ∃ hp : p ∈ P, w = p.head (hPne_el p hp) ∨ w = p.getLast (hPne_el p hp) := by
        intro w hwV hwI hwF
        have hwE : w ∈ Ends := by
          by_contra h; exact hwI (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hwV, hwF⟩, h⟩)
        exact (hmem_Ends w).mp hwE
      -- Split into 4 cases on `u ∈ P.flatten` and `v ∈ P.flatten` (reducing `u ∉, v ∈` by symmetry)!
      -- Actually handle all 3 structural cases cleanly via a symmetric helper for 1-in-1-out:
      have hone_in_one_out : ∀ (u0 v0 : V), u0 ∈ V2 → v0 ∈ V2 → u0 ≠ v0 →
          B.Adj x u0 → B.Adj x v0 → u0 ∉ Internals →
          u0 ∈ P.flatten → v0 ∉ P.flatten →
          ∃ P' : List (List V),
            P' ≠ [] ∧ P'.length ≤ (x :: rest).length ∧
            (∀ p ∈ P', 3 ≤ p.length ∧ p.IsChain B.Adj ∧
              ∀ hne : p ≠ [], p.head hne ∈ V2 ∧ p.getLast hne ∈ V2) ∧
            P'.flatten.Nodup ∧
            (∀ w ∈ P'.flatten, w ∈ x :: rest ∨ w ∈ V2) ∧
            (∀ y ∈ x :: rest, y ∈ P'.flatten) ∧
            P'.flatten.length = 2 * (x :: rest).length + P'.length := by
        intro u0 v0 hu0V hv0V huv0 hxu0 hxv0 hu0I hu0F hv0F
        obtain ⟨p, hp, hpe⟩ := hflat_to_end u0 hu0V hu0I hu0F
        obtain ⟨p', hp'len, hp'nd, hp'mem, hp'ch, hp'end⟩ := horient_last p hp u0 hpe
        obtain ⟨L1, L2, hPeq⟩ := split_list_at_mem hp
        let pnew := p' ++ [x, v0]
        let P' := L1 ++ pnew :: L2
        have hp'ne : p' ≠ [] := by intro h; have := (hPprops p hp).1; rw [← hp'len, h] at this; simp at this
        have hpnew_nd : pnew.Nodup := by
          refine List.nodup_append.mpr ⟨hp'nd, ?_, ?_⟩
          · simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
            exact ⟨fun h => hx_notV2 (h ▸ hv0V), List.not_mem_nil⟩
          · intro a ha b hb hab; subst hab
            rcases List.mem_cons.mp hb with rfl | hb1
            · exact hx_not_flat (List.mem_flatten.mpr ⟨p, hp, (hp'mem a).mp ha⟩)
            · rw [List.mem_singleton.mp hb1] at ha
              exact hv0F (List.mem_flatten.mpr ⟨p, hp, (hp'mem v0).mp ha⟩)
        have hP'nd : P'.flatten.Nodup := by
          refine nodup_flatten_of_replace_one (hPeq ▸ hPnd) hpnew_nd (fun z hz => ?_)
          rcases List.mem_append.mp hz with h1 | h2
          · exact Or.inl ((hp'mem z).mp h1)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact Or.inr (hPeq ▸ hx_not_flat)
            · rw [List.mem_singleton.mp h3]; exact Or.inr (hPeq ▸ hv0F)
        have hP'len : P'.length = P.length := by simp [P', hPeq]
        have hP'flat_len : P'.flatten.length = P.flatten.length + 2 := by
          have h1 : P.flatten.length = L1.flatten.length + p.length + L2.flatten.length := by
            rw [hPeq]; simp [Nat.add_assoc]
          have h2 : P'.flatten.length = L1.flatten.length + pnew.length + L2.flatten.length := by
            simp [P', Nat.add_assoc]
          have h3 : pnew.length = p.length + 2 := by simp [pnew, hp'len]
          omega
        refine ⟨P', by simp [P'], by rw [hP'len]; simp; omega, ?_, hP'nd, ?_, ?_, ?_⟩
        · intro q0 hq0
          simp only [P', List.mem_append, List.mem_cons] at hq0
          rcases hq0 with h1 | rfl | h2
          · exact hPprops q0 (hPeq ▸ List.mem_append_left _ h1)
          · refine ⟨by simp [pnew, hp'len]; have := (hPprops p hp).1; omega, ?_, fun hne => ?_⟩
            · refine isChain_append_of_ne_nil hp'ne (List.cons_ne_nil _ _) hp'ch
                (List.IsChain.cons_cons hxv0 (List.IsChain.singleton v0)) ?_
              rw [(hp'end hp'ne).2]; exact hxu0.symm
            · refine ⟨?_, ?_⟩
              · rw [List.head_append_of_ne_nil hp'ne]; exact (hp'end hp'ne).1
              · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp; exact hv0V
          · exact hPprops q0 (hPeq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h2))
        · intro w hw
          simp only [P', List.flatten_append, List.flatten_cons, List.mem_append] at hw
          rcases hw with h1 | (h2 | h3)
          · rcases hPsub w (hPeq ▸ by simp [h1]) with ha | hb
            · exact Or.inl (List.mem_cons_of_mem _ ha)
            · exact Or.inr hb
          · rcases List.mem_append.mp h2 with ha | hb
            · rcases hPsub w (List.mem_flatten.mpr ⟨p, hp, (hp'mem w).mp ha⟩) with h1 | h2
              · exact Or.inl (List.mem_cons_of_mem _ h1)
              · exact Or.inr h2
            · rcases List.mem_cons.mp hb with rfl | hb1
              · exact Or.inl List.mem_cons_self
              · rw [List.mem_singleton.mp hb1]; exact Or.inr hv0V
          · rcases hPsub w (hPeq ▸ by simp [h3]) with ha | hb
            · exact Or.inl (List.mem_cons_of_mem _ ha)
            · exact Or.inr hb
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hyr
          · exact List.mem_flatten.mpr ⟨pnew, by simp [P'], by simp [pnew]⟩
          · have hyf := hPcov y hyr
            rw [hPeq, List.flatten_append, List.flatten_cons] at hyf
            simp only [P', List.flatten_append, List.flatten_cons, List.mem_append] at hyf ⊢
            rcases hyf with h1 | (h2 | h3)
            · exact Or.inl h1
            · exact Or.inr (Or.inl (List.mem_append_left _ ((hp'mem y).mpr h2)))
            · exact Or.inr (Or.inr h3)
        · rw [hP'flat_len, hPflat_len, hP'len]; simp; omega
      by_cases huF : u ∈ P.flatten
      · by_cases hvF : v ∈ P.flatten
        · -- Case 3: BOTH `u` and `v` are endpoints of TWO DISTINCT paths `p1, p2 ∈ P`!
          obtain ⟨p1, hp1, hp1e⟩ := hflat_to_end u huV hu_notI huF
          obtain ⟨p2, hp2, hp2e⟩ := hflat_to_end v hvV hv_notI hvF
          have hp12_ne : p1 ≠ p2 := by
            rintro rfl
            rcases hp1e with h1 | h1 <;> rcases hp2e with h2 | h2
            · exact huv (h1.trans h2.symm)
            · exact hnot_same p1 hp1 (Or.inl ⟨h1.symm, h2.symm⟩)
            · exact hnot_same p1 hp1 (Or.inr ⟨h2.symm, h1.symm⟩)
            · exact huv (h1.trans h2.symm)
          obtain ⟨q1, hq1len, hq1nd, hq1mem, hq1ch, hq1end⟩ := horient_last p1 hp1 u hp1e
          obtain ⟨q2r, hq2rlen, hq2rnd, hq2rmem, hq2rch, hq2rend⟩ := horient_last p2 hp2 v hp2e
          let q2 := q2r.reverse
          have hq1ne : q1 ≠ [] := by intro h; have := (hPprops p1 hp1).1; rw [← hq1len, h] at this; simp at this
          have hq2rne : q2r ≠ [] := by intro h; have := (hPprops p2 hp2).1; rw [← hq2rlen, h] at this; simp at this
          have hq2ne : q2 ≠ [] := by simp [q2, hq2rne]
          have hq2len : q2.length = p2.length := by simp [q2, hq2rlen]
          have hq2nd : q2.Nodup := List.nodup_reverse.mpr hq2rnd
          have hq2mem : ∀ z, z ∈ q2 ↔ z ∈ p2 := fun z => List.mem_reverse.trans (hq2rmem z)
          have hq2ch : q2.IsChain B.Adj := isChain_reverse_symm hq2rch
          have hq2head : q2.head hq2ne = v := by simp [q2, List.head_reverse, (hq2rend hq2rne).2]
          have hq2last : q2.getLast hq2ne ∈ V2 := by simp [q2, List.getLast_reverse]; exact (hq2rend hq2rne).1
          -- Split `P` at `p1, p2` and merge into `q1 ++ x :: q2`!
          obtain ⟨L1, L2, L3, hPsplit⟩ := split_list_at_two_mem hp1 hp2 hp12_ne
          -- Regardless of order of `p1, p2`, replace with `P' := (q1 ++ x :: q2) :: (L1 ++ L2 ++ L3)`!
          let Rest := L1 ++ L2 ++ L3
          let pnew := q1 ++ x :: q2
          let P' := pnew :: Rest
          have hPerm : P.Perm (p1 :: p2 :: Rest) := by
            rcases hPsplit with h | h <;> rw [h]
            · have h1 : (L1 ++ p1 :: (L2 ++ p2 :: L3)).Perm (p1 :: (L1 ++ (L2 ++ p2 :: L3))) :=
                List.perm_middle (l₁ := L1) (a := p1) (l₂ := L2 ++ p2 :: L3)
              have h2 : (p1 :: (L1 ++ L2 ++ p2 :: L3)).Perm (p1 :: p2 :: (L1 ++ L2 ++ L3)) :=
                List.Perm.cons p1 (List.perm_middle (l₁ := L1 ++ L2) (a := p2) (l₂ := L3))
              simpa [List.append_assoc, Rest] using h1.trans (by simpa [List.append_assoc] using h2)
            · have h1 : (L1 ++ p2 :: (L2 ++ p1 :: L3)).Perm (p2 :: (L1 ++ (L2 ++ p1 :: L3))) :=
                List.perm_middle (l₁ := L1) (a := p2) (l₂ := L2 ++ p1 :: L3)
              have h2 : (p2 :: (L1 ++ L2 ++ p1 :: L3)).Perm (p2 :: p1 :: (L1 ++ L2 ++ L3)) :=
                List.Perm.cons p2 (List.perm_middle (l₁ := L1 ++ L2) (a := p1) (l₂ := L3))
              have h3 : (p2 :: p1 :: Rest).Perm (p1 :: p2 :: Rest) := List.Perm.swap p1 p2 Rest
              have h12 : (L1 ++ p2 :: L2 ++ p1 :: L3).Perm (p2 :: p1 :: Rest) := by
                simpa [List.append_assoc, Rest] using h1.trans (by simpa [List.append_assoc] using h2)
              exact h12.trans h3
          have hFlatPerm : P.flatten.Perm (p1 ++ p2 ++ Rest.flatten) := by
            have := hPerm.flatten; simpa [List.flatten_cons, List.append_assoc] using this
          have hFlatNd : (p1 ++ p2 ++ Rest.flatten).Nodup := (hFlatPerm.nodup_iff).mp hPnd
          have hpnew_nd : pnew.Nodup := by
            have h12 := (List.nodup_append.mp hFlatNd).1
            have ⟨_, _, hdisj12⟩ := List.nodup_append.mp h12
            refine List.nodup_append.mpr ⟨hq1nd, List.nodup_cons.mpr ⟨?_, hq2nd⟩, ?_⟩
            · intro hx2; exact hx_not_flat (List.mem_flatten.mpr ⟨p2, hp2, (hq2mem x).mp hx2⟩)
            · intro a ha b hb hab; subst hab
              rcases List.mem_cons.mp hb with rfl | hb2
              · exact hx_not_flat (List.mem_flatten.mpr ⟨p1, hp1, (hq1mem a).mp ha⟩)
              · exact hdisj12 a ((hq1mem a).mp ha) a ((hq2mem a).mp hb2) rfl
          have hP'nd : P'.flatten.Nodup := by
            simp only [P', List.flatten_cons]
            refine List.nodup_append.mpr ⟨hpnew_nd, (List.nodup_append.mp hFlatNd).2.1, ?_⟩
            intro a ha b hb hab; subst hab
            have hdisjR := (List.nodup_append.mp hFlatNd).2.2
            rcases List.mem_append.mp ha with ha1 | ha2
            · exact hdisjR a (List.mem_append_left _ ((hq1mem a).mp ha1)) a hb rfl
            · rcases List.mem_cons.mp ha2 with rfl | ha3
              · exact hx_not_flat (hFlatPerm.mem_iff.mpr (List.mem_append_right _ hb))
              · exact hdisjR a (List.mem_append_right _ ((hq2mem a).mp ha3)) a hb rfl
          have hP'len : P'.length + 1 = P.length := by
            have := hPerm.length_eq; simp [P'] at this ⊢; omega
          have hP'flat_len : P'.flatten.length = P.flatten.length + 1 := by
            have := hFlatPerm.length_eq
            simp only [P', pnew, List.flatten_cons, List.length_append, List.length_cons, hq1len, hq2len] at this ⊢
            omega
          refine ⟨P', List.cons_ne_nil _ _, by simp; omega, ?_, hP'nd, ?_, ?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hrR
            · refine ⟨by simp [pnew, hq1len, hq2len]; have := (hPprops p1 hp1).1; omega, ?_, fun hne => ?_⟩
              · refine isChain_append_of_ne_nil hq1ne (List.cons_ne_nil _ _) hq1ch ?_ ?_
                · cases hq2 : q2 with
                  | nil => exact absurd hq2 hq2ne
                  | cons hd tl =>
                    have hhd : hd = v := by rw [← hq2head]; simp [hq2]
                    rw [hq2] at hq2ch
                    exact List.IsChain.cons_cons (hhd ▸ hxv) hq2ch
                · rw [(hq1end hq1ne).2]; exact hxu.symm
              · refine ⟨?_, ?_⟩
                · rw [List.head_append_of_ne_nil hq1ne]; exact (hq1end hq1ne).1
                · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hq2ne]
                  exact hq2last
            · exact hPprops r (hPerm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrR)))
          · intro w hw
            simp only [P', pnew, List.flatten_cons, List.mem_append, List.mem_cons] at hw
            rcases hw with (h1 | rfl | h2) | h3
            · rcases hPsub w (List.mem_flatten.mpr ⟨p1, hp1, (hq1mem w).mp h1⟩) with ha | hb
              · exact Or.inl (List.mem_cons_of_mem _ ha)
              · exact Or.inr hb
            · exact Or.inl List.mem_cons_self
            · rcases hPsub w (List.mem_flatten.mpr ⟨p2, hp2, (hq2mem w).mp h2⟩) with ha | hb
              · exact Or.inl (List.mem_cons_of_mem _ ha)
              · exact Or.inr hb
            · rcases hPsub w (hFlatPerm.mem_iff.mpr (List.mem_append_right _ h3)) with ha | hb
              · exact Or.inl (List.mem_cons_of_mem _ ha)
              · exact Or.inr hb
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hyr
            · simp [P', pnew]
            · have hyf := hFlatPerm.mem_iff.mp (hPcov y hyr)
              simp only [List.mem_append] at hyf
              simp only [P', pnew, List.flatten_cons, List.mem_append, List.mem_cons]
              rcases hyf with (h1 | h2) | h3
              · exact Or.inl (Or.inl ((hq1mem y).mpr h1))
              · exact Or.inl (Or.inr (Or.inr ((hq2mem y).mpr h2)))
              · exact Or.inr h3
          · rw [hP'flat_len, hPflat_len]; simp; omega
        · exact hone_in_one_out u v huV hvV huv hxu hxv hu_notI huF hvF
      · by_cases hvF : v ∈ P.flatten
        · exact hone_in_one_out v u hvV huV huv.symm hxv hxu hv_notI hvF huF
        · -- Case 1: NEITHER `u` NOR `v` is in `P.flatten`: prepend `[u, x, v]`!
          let pnew := [u, x, v]
          let P' := pnew :: P
          have hpnew_nd : pnew.Nodup := by
            simp only [pnew, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              not_false_eq_true, List.nodup_nil, and_true]
            exact ⟨⟨fun h => hx_notV2 (h ▸ huV), huv⟩, fun h => hx_notV2 (h.symm ▸ hvV)⟩
          have hP'nd : P'.flatten.Nodup := by
            simp only [P', List.flatten_cons]
            refine List.nodup_append.mpr ⟨hpnew_nd, hPnd, fun a ha b hb hab => ?_⟩
            subst hab
            simp only [pnew, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl
            · exact huF hb
            · exact hx_not_flat hb
            · exact hvF hb
          refine ⟨P', List.cons_ne_nil _ _, by simp [P']; omega, ?_, hP'nd, ?_, ?_, ?_⟩
          · intro q0 hq0
            rcases List.mem_cons.mp hq0 with rfl | hqP
            · exact ⟨by simp [pnew], List.IsChain.cons_cons hxu.symm (List.IsChain.cons_cons hxv (List.IsChain.singleton v)),
                fun _ => ⟨huV, hvV⟩⟩
            · exact hPprops q0 hqP
          · intro w hw
            simp only [P', pnew, List.flatten_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with (rfl | rfl | rfl) | hP
            · exact Or.inr huV
            · exact Or.inl List.mem_cons_self
            · exact Or.inr hvV
            · rcases hPsub w hP with ha | hb
              · exact Or.inl (List.mem_cons_of_mem _ ha)
              · exact Or.inr hb
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hyr
            · simp [P', pnew]
            · simp [P', hPcov y hyr]
          · simp [P', pnew, hPflat_len]; omega

/-- Sharp Clique-Insertion Lemma (`theta = q + 1`):
if `V2` is a `B`-clique (`3 <= |V2|`), `q = 2*k + 1 - |V2| >= 1`, and `X` (disjoint from `V2`) has
`|X| >= q` with every `x ∈ X` having `>= q + 1` `B`-neighbours in `V2`, then `cycleGraph (2*k + 1) ⊑ B`. -/
lemma clique_insert_cycle {V : Type*} [DecidableEq V] {B : SimpleGraph V} {k : ℕ} (hk2 : 2 ≤ k)
    {V2 X : Finset V} (hdisj : Disjoint X V2)
    (hV2_cl : ∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v)
    (hV2_le : V2.card ≤ 2 * k) (hV2_ge : 3 ≤ V2.card)
    (hX_ge : 2 * k + 1 - V2.card ≤ X.card)
    (hdeg : ∀ x ∈ X, 2 * k + 1 - V2.card + 1 ≤ (V2.filter (B.Adj x)).card) :
    cycleGraph (2 * k + 1) ⊑ B := by
  set q := 2 * k + 1 - V2.card
  have hq1 : 1 ≤ q := by omega
  obtain ⟨lX, hlX_len, hlX_nd, hlX_sub⟩ := finset_choose_list X hX_ge
  obtain ⟨P, hPne, _, hPprops, hPnd, hPsub, hPcov, hPflat_len⟩ :=
    linear_forest_build hq1 lX (by omega) (le_of_eq hlX_len) hlX_nd
      (fun x hx => Finset.disjoint_left.mp hdisj (hlX_sub x hx))
      (fun x hx => hdeg x (hlX_sub x hx))
  have hPne_el : ∀ p ∈ P, p ≠ [] := fun p hp h => by
    have := (hPprops p hp).1; rw [h] at this; simp at this
  -- `P.flatten` is a `B`-chain because consecutive paths in `P` link in the `B`-clique `V2`!
  have hflat_ch : P.flatten.IsChain B.Adj := by
    suffices ∀ (L : List (List V)),
        (∀ p ∈ L, 3 ≤ p.length ∧ p.IsChain B.Adj ∧ ∀ hne : p ≠ [], p.head hne ∈ V2 ∧ p.getLast hne ∈ V2) →
        L.flatten.Nodup → L.flatten.IsChain B.Adj from this P hPprops hPnd
    intro L hLp hLnd
    induction L with
    | nil => simp
    | cons a s ih =>
      simp only [List.flatten_cons] at hLnd ⊢
      have ha := hLp a List.mem_cons_self
      have hane : a ≠ [] := by intro h; rw [h] at ha; simp at ha
      cases s with
      | nil => simpa using ha.2.1
      | cons b t =>
        have hsne : (b :: t).flatten ≠ [] := by
          intro h; simp only [List.flatten_cons, List.append_eq_nil_iff] at h
          have hb := hLp b (List.mem_cons_of_mem _ List.mem_cons_self)
          rw [h.1] at hb; simp at hb
        have hch_s : (b :: t).flatten.IsChain B.Adj :=
          ih (fun p hp => hLp p (List.mem_cons_of_mem _ hp)) (List.nodup_append.mp hLnd).2.1
        refine isChain_append_of_ne_nil hane hsne ha.2.1 hch_s ?_
        have hdisj_as := (List.nodup_append.mp hLnd).2.2
        have hbne : b ≠ [] := by
          intro h; have hb := hLp b (List.mem_cons_of_mem _ List.mem_cons_self)
          rw [h] at hb; simp at hb
        have hhd : (b :: t).flatten.head hsne = b.head hbne := by
          simp only [List.flatten_cons]; exact List.head_append_of_ne_nil hbne
        rw [hhd]
        have hne_end : a.getLast hane ≠ b.head hbne := fun heq =>
          hdisj_as (a.getLast hane) (List.getLast_mem hane) (b.head hbne)
            (List.mem_flatten.mpr ⟨b, List.mem_cons_self, List.head_mem hbne⟩) heq
        exact hV2_cl _ (ha.2.2 hane).2 _ ((hLp b (List.mem_cons_of_mem _ List.mem_cons_self)).2.2 hbne).1 hne_end
  have hflat_ne : P.flatten ≠ [] := by
    intro h; rw [h] at hPflat_len; simp at hPflat_len; omega
  have hflat_ends : P.flatten.head hflat_ne ∈ V2 ∧ P.flatten.getLast hflat_ne ∈ V2 := by
    constructor
    · have hhead_p : ∀ (L : List (List V)) (hL : ∀ p ∈ L, p ≠ []) (hne : L.flatten ≠ []),
          ∃ a, ∃ ha : a ∈ L, L.flatten.head hne = a.head (hL a ha) := by
        intro L hL hne
        cases L with
        | nil => simp at hne
        | cons a s =>
          refine ⟨a, List.mem_cons_self, ?_⟩
          simp only [List.flatten_cons]; exact List.head_append_of_ne_nil (hL a List.mem_cons_self)
      obtain ⟨a, ha, haeq⟩ := hhead_p P hPne_el hflat_ne
      rw [haeq]; exact ((hPprops a ha).2.2 (hPne_el a ha)).1
    · have hlast_p : ∃ b ∈ P, ∃ hbne : b ≠ [], P.flatten.getLast hflat_ne = b.getLast hbne := by
        have : ∀ (L : List (List V)) (hL : ∀ p ∈ L, p ≠ []) (hne : L.flatten ≠ []),
            ∃ b, ∃ hb : b ∈ L, L.flatten.getLast hne = b.getLast (hL b hb) := by
          intro L hL hne
          induction L with
          | nil => simp at hne
          | cons c t iht =>
            cases t with
            | nil => exact ⟨c, List.mem_cons_self, by simp⟩
            | cons d u =>
              have htne : (d :: u).flatten ≠ [] := by
                intro h; simp only [List.flatten_cons, List.append_eq_nil_iff] at h
                exact hL d (List.mem_cons_of_mem _ List.mem_cons_self) h.1
              obtain ⟨b, hb, hbeq⟩ := iht (fun p hp => hL p (List.mem_cons_of_mem _ hp)) htne
              refine ⟨b, List.mem_cons_of_mem _ hb, ?_⟩
              exact (List.getLast_append_of_ne_nil _ htne).trans hbeq
        obtain ⟨b, hb, hbeq⟩ := this P hPne_el hflat_ne
        exact ⟨b, hb, hPne_el b hb, hbeq⟩
      obtain ⟨b, hb, hbne, hbeq⟩ := hlast_p
      rw [hbeq]; exact ((hPprops b hb).2.2 hbne).2
  let Vrem : Finset V := V2.filter (fun v => v ∉ P.flatten)
  let cyc := P.flatten ++ Vrem.toList
  have hVrem_disj : ∀ a ∈ P.flatten, ∀ b ∈ Vrem.toList, a ≠ b := fun a ha b hb hab =>
    (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2 (hab ▸ ha)
  have hcyc_nd : cyc.Nodup := List.nodup_append.mpr ⟨hPnd, Vrem.nodup_toList, hVrem_disj⟩
  have hcyc_len : cyc.length = 2 * k + 1 := by
    have hV2used : (V2.filter (fun v => v ∈ P.flatten)).card + Vrem.card = V2.card := by
      have hdisj_pn : Disjoint (V2.filter (fun v => v ∈ P.flatten)) Vrem :=
        Finset.disjoint_left.mpr (fun v h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
      have hun_pn : V2.filter (fun v => v ∈ P.flatten) ∪ Vrem = V2 := by
        ext v; simp only [Vrem, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← Finset.card_union_of_disjoint hdisj_pn, hun_pn]
    have hflat_split : P.flatten.length = lX.length + (V2.filter (fun v => v ∈ P.flatten)).card := by
      have hdisj_lv : Disjoint lX.toFinset (V2.filter (fun v => v ∈ P.flatten)) :=
        Finset.disjoint_left.mpr (fun v hv1 hv2 =>
          Finset.disjoint_left.mp hdisj (hlX_sub v (List.mem_toFinset.mp hv1)) (Finset.mem_filter.mp hv2).1)
      have hun : lX.toFinset ∪ V2.filter (fun v => v ∈ P.flatten) = P.flatten.toFinset := by
        ext v; simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_filter]
        constructor
        · rintro (h | ⟨_, h⟩); exact hPcov v h; exact h
        · intro h; rcases hPsub v h with h1 | h2; exact Or.inl h1; exact Or.inr ⟨h2, h⟩
      have h1 := Finset.card_union_of_disjoint hdisj_lv
      rw [hun, List.toFinset_card_of_nodup hPnd, List.toFinset_card_of_nodup hlX_nd] at h1
      omega
    rw [List.length_append, Finset.length_toList]; omega
  have hcyc_ch : cyc.IsChain B.Adj := by
    by_cases hrem : Vrem.toList = []
    · simp only [cyc, hrem, List.append_nil]; exact hflat_ch
    · refine isChain_append_of_ne_nil hflat_ne hrem hflat_ch
        (isChain_of_clique hV2_cl Vrem.nodup_toList (fun v hv => (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1))
        ?_
      exact hV2_cl _ hflat_ends.2 _ (Finset.mem_filter.mp (Finset.mem_toList.mp (List.head_mem hrem))).1
        (hVrem_disj _ (List.getLast_mem hflat_ne) _ (List.head_mem hrem))
  refine cycle_of_list (by omega) cyc hcyc_len hcyc_nd hcyc_ch ?_
  have hne : cyc ≠ [] := by intro h; simp [h] at hcyc_len
  have hhd : cyc.head hne = P.flatten.head hflat_ne := List.head_append_of_ne_nil hflat_ne
  rw [hhd]
  by_cases hrem : Vrem.toList = []
  · have hlast : cyc.getLast hne = P.flatten.getLast hflat_ne := by simp [cyc, hrem]
    rw [hlast]
    have hne_hl : P.flatten.getLast hflat_ne ≠ P.flatten.head hflat_ne := by
      rw [List.getLast_eq_getElem, List.head_eq_getElem]
      intro heq
      have hidx : P.flatten.length - 1 = 0 := (List.Nodup.getElem_inj_iff hPnd).mp heq
      omega
    exact hV2_cl _ hflat_ends.2 _ hflat_ends.1 hne_hl
  · have hlast : cyc.getLast hne = Vrem.toList.getLast hrem := List.getLast_append_of_ne_nil _ hrem
    rw [hlast]
    exact hV2_cl _ (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getLast_mem hrem))).1 _ hflat_ends.1
      (hVrem_disj _ (List.head_mem hflat_ne) _ (List.getLast_mem hrem)).symm

/- ### Part 2: Common Cycle-from-Gaps & Greedy Assignment Helpers (Step 2.3) -/

private lemma cycle_of_gaps {V : Type*} [DecidableEq V] {B : SimpleGraph V} {k : ℕ} (hk2 : 2 ≤ k)
    (vs : Fin (k + 1) → V) (ms : Fin k → V)
    (hvs_inj : Function.Injective vs) (hms_inj : Function.Injective ms)
    (hdisj : ∀ i j, vs i ≠ ms j)
    (h01 : B.Adj (vs ⟨0, by omega⟩) (vs ⟨1, by omega⟩))
    (hgaps : ∀ j : Fin k,
      B.Adj (vs ⟨j.val + 1, by omega⟩) (ms j) ∧
      B.Adj (ms j) (vs (if h : j.val + 2 < k + 1 then ⟨j.val + 2, h⟩ else ⟨0, by omega⟩))) :
    cycleGraph (2 * k + 1) ⊑ B := by
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  let f : Fin (2 * k + 1) → V := fun i =>
    if h0 : i.val = 0 then vs ⟨0, by omega⟩
    else if hp : i.val % 2 = 1 then vs ⟨i.val / 2 + 1, by omega⟩
    else ms ⟨i.val / 2 - 1, by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab with ha0 hb0 ha1 hb1 hb0' hb1'
    · exact Fin.ext (by omega)
    · have := congrArg Fin.val (hvs_inj hab); dsimp at this; omega
    · exact False.elim (hdisj _ _ hab)
    · have := congrArg Fin.val (hvs_inj hab); dsimp at this; omega
    · have := congrArg Fin.val (hvs_inj hab); dsimp at this; exact Fin.ext (by omega)
    · exact False.elim (hdisj _ _ hab)
    · exact False.elim (hdisj _ _ hab.symm)
    · exact False.elim (hdisj _ _ hab.symm)
    · have := congrArg Fin.val (hms_inj hab); dsimp at this; exact Fin.ext (by omega)
  refine cycle_of_fin_seq (by omega) f hfinj (fun i => ?_)
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · have h1 : (i + 1).val = 1 := by
      show (i.val + 1 % (2 * k + 1)) % (2 * k + 1) = 1
      rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1), h0]; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)]
    have hf0 : f i = vs ⟨0, by omega⟩ := by dsimp only [f]; rw [dif_pos h0]
    have hf1 : f (i + 1) = vs ⟨1, by omega⟩ := by
      dsimp only [f]; rw [dif_neg (by omega), dif_pos (by omega)]
      congr 1; ext; dsimp; omega
    rw [hf0, hf1]; exact h01
  · by_cases hp : i.val % 2 = 1
    · have h1 : (i + 1).val = i.val + 1 := by
        show (i.val + 1 % (2 * k + 1)) % (2 * k + 1) = i.val + 1
        rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1), Nat.mod_eq_of_lt (by omega)]
      have hfi : f i = vs ⟨i.val / 2 + 1, by omega⟩ := by dsimp only [f]; rw [dif_neg h0, dif_pos hp]
      have hfi1 : f (i + 1) = ms ⟨i.val / 2, by omega⟩ := by
        dsimp only [f]; rw [dif_neg (by omega), dif_neg (by omega)]
        congr 1; ext; dsimp; omega
      rw [hfi, hfi1]; exact (hgaps ⟨i.val / 2, by omega⟩).1
    · by_cases hlast : i.val = 2 * k
      · have h1 : (i + 1).val = 0 := by
          show (i.val + 1 % (2 * k + 1)) % (2 * k + 1) = 0
          rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1), hlast, Nat.mod_self]
        have hfi : f i = ms ⟨k - 1, by omega⟩ := by
          dsimp only [f]; rw [dif_neg h0, dif_neg hp]; congr 1; ext; dsimp; omega
        have hfi1 : f (i + 1) = vs ⟨0, by omega⟩ := by dsimp only [f]; rw [dif_pos h1]
        rw [hfi, hfi1]
        have hg := (hgaps ⟨k - 1, by omega⟩).2
        rw [dif_neg (by dsimp; omega)] at hg; exact hg
      · have h1 : (i + 1).val = i.val + 1 := by
          show (i.val + 1 % (2 * k + 1)) % (2 * k + 1) = i.val + 1
          rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1), Nat.mod_eq_of_lt (by omega)]
        have hfi : f i = ms ⟨i.val / 2 - 1, by omega⟩ := by dsimp only [f]; rw [dif_neg h0, dif_neg hp]
        have hfi1 : f (i + 1) = vs ⟨i.val / 2 + 1, by omega⟩ := by
          dsimp only [f]; rw [dif_neg (by omega), dif_pos (by omega)]
          congr 1; ext; dsimp; omega
        rw [hfi, hfi1]
        have hg := (hgaps ⟨i.val / 2 - 1, by omega⟩).2
        rw [dif_pos (by dsimp; omega)] at hg
        have heq : (⟨i.val / 2 - 1 + 2, by omega⟩ : Fin (k + 1)) = ⟨i.val / 2 + 1, by omega⟩ := by
          ext; dsimp; omega
        rwa [heq] at hg

private lemma greedy_assign {V : Type*} [DecidableEq V] {k : ℕ}
    (A : Fin k → Finset V) (hA : ∀ j : Fin k, j.val + 1 ≤ (A j).card) :
    ∃ ms : Fin k → V, Function.Injective ms ∧ ∀ j : Fin k, ms j ∈ A j := by
  suffices ∀ r (hr : r ≤ k), ∃ ms : Fin r → V, Function.Injective ms ∧
      ∀ j : Fin r, ms j ∈ A ⟨j.val, by omega⟩ by
    obtain ⟨ms, h1, h2⟩ := this k le_rfl
    exact ⟨ms, h1, h2⟩
  intro r
  induction r with
  | zero => intro _; exact ⟨fun j => Fin.elim0 j, fun a => Fin.elim0 a, fun j => Fin.elim0 j⟩
  | succ r ih =>
    intro hr
    obtain ⟨ms, hms_inj, hms_mem⟩ := ih (by omega)
    let used : Finset V := Finset.univ.image ms
    have hused : used.card ≤ r := (Finset.card_image_le).trans (by simp)
    have hpos : 0 < (A ⟨r, by omega⟩ \ used).card := by
      have h1 := hA ⟨r, by omega⟩
      have h2 : (A ⟨r, by omega⟩).card ≤ (A ⟨r, by omega⟩ \ used).card + used.card := by
        have hsub : A ⟨r, by omega⟩ ⊆ (A ⟨r, by omega⟩ \ used) ∪ used := by
          intro x hx; by_cases h : x ∈ used
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      dsimp at h1; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    have hyA : y ∈ A ⟨r, by omega⟩ := (Finset.mem_sdiff.mp hy).1
    have hyU : y ∉ used := (Finset.mem_sdiff.mp hy).2
    let ms' : Fin (r + 1) → V := fun j => if hj : j.val < r then ms ⟨j.val, hj⟩ else y
    refine ⟨ms', ?_, ?_⟩
    · intro a b hab
      dsimp only [ms'] at hab
      by_cases ha : a.val < r <;> by_cases hb : b.val < r
      · rw [dif_pos ha, dif_pos hb] at hab
        have := congrArg Fin.val (hms_inj hab); exact Fin.ext this
      · rw [dif_pos ha, dif_neg hb] at hab
        exact False.elim (hyU (hab ▸ Finset.mem_image_of_mem ms (Finset.mem_univ _)))
      · rw [dif_neg ha, dif_pos hb] at hab
        exact False.elim (hyU (hab.symm ▸ Finset.mem_image_of_mem ms (Finset.mem_univ _)))
      · exact Fin.ext (by omega)
    · intro j; dsimp only [ms']
      by_cases hj : j.val < r
      · rw [dif_pos hj]; exact hms_mem ⟨j.val, hj⟩
      · rw [dif_neg hj]; have : j.val = r := by omega
        have heq : (⟨j.val, by omega⟩ : Fin k) = ⟨r, by omega⟩ := Fin.ext this
        rw [heq]; exact hyA

/-- Helper: sort a Finset `S` in ascending order of a weight function `w : V → ℕ`. -/
private lemma exists_sorted_finset {V : Type*} [DecidableEq V] (S : Finset V) (w : V → ℕ) :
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

/-- Step 2.3 (Audit Fix F2 — Unconditional Hall Lemma for `|V1| = k + 1`, `k >= 5`, `|T_B| >= 1`, `|M0| >= k`). -/
private lemma step_2_3_hall {V : Type*} [DecidableEq V] {R B G : SimpleGraph V} {k : ℕ} (hk5 : 5 ≤ k)
    {V1 TB M0 : Finset V} (hdisj1 : Disjoint V1 TB) (hdisj2 : Disjoint (V1 ∪ TB) M0)
    (hcov : ∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hV1_card : V1.card = k + 1) (hTB_ne : 1 ≤ TB.card) (hM0_ge : k ≤ M0.card)
    (hV1_B : ∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v)
    (hV1_noR : ∀ v ∈ V1, ∀ x ∈ M0, ¬ R.Adj v x)
    (hTB_R1 : ∀ u ∈ TB, (M0.filter (R.Adj u)).card ≤ 1)
    (hG_uniq : ∀ x ∈ M0, ∀ u ∈ V1 ∪ TB, ∀ v ∈ V1 ∪ TB, G.Adj x u → G.Adj x v → u = v) :
    cycleGraph (2 * k + 1) ⊑ B := by
  let gdeg : V → ℕ := fun v => (M0.filter (G.Adj v)).card
  -- Pairwise disjointness of `M0.filter (G.Adj v)` over `v ∈ V1 ∪ TB`
  have hG_disj : ∀ u ∈ V1 ∪ TB, ∀ v ∈ V1 ∪ TB, u ≠ v →
      Disjoint (M0.filter (G.Adj u)) (M0.filter (G.Adj v)) := by
    intro u hu v hv huv
    refine Finset.disjoint_left.mpr (fun x hxu hxv => huv (hG_uniq x (Finset.mem_filter.mp hxu).1
      u hu v hv (Finset.mem_filter.mp hxu).2.symm (Finset.mem_filter.mp hxv).2.symm))
  -- Sort `V1` in DESCENDING order of `gdeg` by reversing ascending sort!
  obtain ⟨f_asc, hf_inj, hf_mem, hf_mono⟩ := exists_sorted_finset V1 gdeg
  let vs : Fin (k + 1) → V := fun i => f_asc ⟨V1.card - 1 - i.val, by omega⟩
  have hvs_inj : Function.Injective vs := fun a b hab => by
    have := congrArg Fin.val (hf_inj hab); dsimp at this; exact Fin.ext (by omega)
  have hvs_mem : ∀ i, vs i ∈ V1 := fun i => hf_mem _
  have hvs_anti : ∀ i j : Fin (k + 1), i ≤ j → gdeg (vs j) ≤ gdeg (vs i) := fun i j hij =>
    hf_mono _ _ (show V1.card - 1 - j.val ≤ V1.card - 1 - i.val by omega)
  have hsum_V1 : (∑ i : Fin (k + 1), gdeg (vs i)) ≤ M0.card := by
    have hdisj_i : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))),
        i ≠ j → Disjoint (M0.filter (G.Adj (vs i))) (M0.filter (G.Adj (vs j))) := fun i _ j _ hij =>
      hG_disj (vs i) (Finset.mem_union_left _ (hvs_mem i)) (vs j) (Finset.mem_union_left _ (hvs_mem j))
        (fun h => hij (hvs_inj h))
    rw [← Finset.card_biUnion hdisj_i]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
  -- Helper: `x ∈ M0` is `B`-adjacent to `v ∈ V1` whenever `¬ G.Adj v x`!
  have hB_V1 : ∀ v ∈ V1, ∀ x ∈ M0, ¬ G.Adj v x → B.Adj v x := fun v hv x hx hnoG => by
    have hne : v ≠ x := fun h => Finset.disjoint_left.mp hdisj2 (Finset.mem_union_left _ hv) (h ▸ hx)
    rcases hcov v x hne with hR | hB | hG
    · exact False.elim (hV1_noR v hv x hx hR)
    · exact hB
    · exact False.elim (hnoG hG)
  by_cases hfull : gdeg (vs ⟨0, by omega⟩) = M0.card
  · -- Subcase A: `v_0` absorbs ALL `G`-edges of `M0`, so `v_1..v_k` and any `u0 ∈ TB` have ZERO `G`-edges to `M0`!
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < TB.card)
    have hG0_eq : M0.filter (G.Adj (vs ⟨0, by omega⟩)) = M0 :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hfull.symm)
    have hnoG_other : ∀ w ∈ V1 ∪ TB, w ≠ vs ⟨0, by omega⟩ → ∀ x ∈ M0, ¬ G.Adj w x := by
      intro w hw hw0 x hx hGwx
      have hx0 : x ∈ M0.filter (G.Adj (vs ⟨0, by omega⟩)) := hG0_eq.symm ▸ hx
      exact hw0 (hG_uniq x hx w hw (vs ⟨0, by omega⟩) (Finset.mem_union_left _ (hvs_mem _))
        hGwx.symm (Finset.mem_filter.mp hx0).2.symm)
    have hu0_ne_v0 : u0 ≠ vs ⟨0, by omega⟩ := fun h =>
      Finset.disjoint_left.mp hdisj1 (hvs_mem _) (h ▸ hu0)
    -- New cyclic order: `ws = (v_1, v_2, ..., v_k, u0)` with `B`-edge `v_1 — v_2`!
    -- Wait: put `u0` at index `2` so the two `u0`-gaps are filled FIRST (indices `0, 1`) by greedy assignment!
    -- Specifically, `ws : Fin (k + 1) → V`: `0 ↦ v_1, 1 ↦ v_2, 2 ↦ u0, j+1 ↦ v_{j+1}` for `j >= 2`!
    let ws : Fin (k + 1) → V := fun i =>
      if h0 : i.val = 0 then vs ⟨1, by omega⟩
      else if h1 : i.val = 1 then vs ⟨2, by omega⟩
      else if h2 : i.val = 2 then u0
      else vs ⟨i.val, by omega⟩
    have hws_inj : Function.Injective ws := by
      intro a b hab; dsimp only [ws] at hab
      split_ifs at hab
      · exact Fin.ext (by omega)
      · have := congrArg Fin.val (hvs_inj hab); dsimp at this; omega
      · exact False.elim (Finset.disjoint_left.mp hdisj1 (hvs_mem _) (hab ▸ hu0))
      · have := congrArg Fin.val (hvs_inj hab); dsimp at this; omega
      · have := congrArg Fin.val (hvs_inj hab); dsimp at this; omega
      · exact Fin.ext (by omega)
      · exact False.elim (Finset.disjoint_left.mp hdisj1 (hvs_mem _) (hab ▸ hu0))
      · have := congrArg Fin.val (hvs_inj hab); dsimp at this; omega
      · exact False.elim (Finset.disjoint_left.mp hdisj1 (hvs_mem _) (hab.symm ▸ hu0))
      · exact False.elim (Finset.disjoint_left.mp hdisj1 (hvs_mem _) (hab.symm ▸ hu0))
      · exact Fin.ext (by omega)
      · exact False.elim (Finset.disjoint_left.mp hdisj1 (hvs_mem _) (hab.symm ▸ hu0))
      · have := congrArg Fin.val (hvs_inj hab); dsimp at this; omega
      · have := congrArg Fin.val (hvs_inj hab); dsimp at this; omega
      · exact False.elim (Finset.disjoint_left.mp hdisj1 (hvs_mem _) (hab ▸ hu0))
      · have := congrArg Fin.val (hvs_inj hab); dsimp at this; exact Fin.ext this
    have hws_mem : ∀ i, ws i ∈ V1 ∪ TB := fun i => by
      dsimp only [ws]; split_ifs
      · exact Finset.mem_union_left _ (hvs_mem _)
      · exact Finset.mem_union_left _ (hvs_mem _)
      · exact Finset.mem_union_right _ hu0
      · exact Finset.mem_union_left _ (hvs_mem _)
    have hws_B : ∀ i : Fin (k + 1), ∀ x ∈ M0, (i.val ≠ 2 → B.Adj (ws i) x) ∧
        (i.val = 2 → ¬ R.Adj u0 x → B.Adj (ws i) x) := by
      intro i x hx
      constructor
      · intro hi2
        have hmemV1 : ws i ∈ V1 := by
          dsimp only [ws]; split_ifs <;> first | exact hvs_mem _ | omega
        have hnev0 : ws i ≠ vs ⟨0, by omega⟩ := by
          intro h; dsimp only [ws] at h; split_ifs at h
          · have := congrArg Fin.val (hvs_inj h); dsimp at this; omega
          · have := congrArg Fin.val (hvs_inj h); dsimp at this; omega
          · have := congrArg Fin.val (hvs_inj h); dsimp at this; omega
        exact hB_V1 (ws i) hmemV1 x hx (hnoG_other (ws i) (Finset.mem_union_left _ hmemV1) hnev0 x hx)
      · intro hi2 hnoR
        have hw2 : ws i = u0 := by dsimp only [ws]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos hi2]
        rw [hw2]
        have hne : u0 ≠ x := fun h => Finset.disjoint_left.mp hdisj2 (Finset.mem_union_right _ hu0) (h ▸ hx)
        rcases hcov u0 x hne with hR | hB | hG
        · exact False.elim (hnoR hR)
        · exact hB
        · exact False.elim (hnoG_other u0 (Finset.mem_union_right _ hu0) hu0_ne_v0 x hx hG)
    -- Gaps `j = 0, 1` touch `ws 2 = u0` (size `>= M0.card - 1 >= k - 1 >= 4 >= 2`); gaps `j >= 2` have ALL `M0`!
    let A : Fin k → Finset V := fun j =>
      if j.val ≤ 1 then M0.filter (fun x => ¬ R.Adj u0 x) else M0
    have hA_card : ∀ j : Fin k, j.val + 1 ≤ (A j).card := by
      intro j; dsimp only [A]
      split_ifs with hj
      · have h1 : (M0.filter (R.Adj u0)).card + (M0.filter (fun x => ¬ R.Adj u0 x)).card = M0.card := by
          have hd : Disjoint (M0.filter (R.Adj u0)) (M0.filter (fun x => ¬ R.Adj u0 x)) :=
            Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
          have hu : M0.filter (R.Adj u0) ∪ M0.filter (fun x => ¬ R.Adj u0 x) = M0 := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          rw [← Finset.card_union_of_disjoint hd, hu]
        have h2 := hTB_R1 u0 hu0
        omega
      · omega
    obtain ⟨ms, hms_inj, hms_mem⟩ := greedy_assign A hA_card
    have hms_M0 : ∀ j, ms j ∈ M0 := fun j => by
      have hm := hms_mem j; dsimp only [A] at hm
      split_ifs at hm; exact (Finset.mem_filter.mp hm).1; exact hm
    refine cycle_of_gaps (by omega) ws ms hws_inj hms_inj
      (fun i j h => Finset.disjoint_left.mp hdisj2 (hws_mem i) (h ▸ hms_M0 j))
      (hV1_B _ (hvs_mem _) _ (hvs_mem _) (fun h => by have := congrArg Fin.val (hvs_inj h); dsimp at this; omega))
      (fun j => ?_)
    have hm := hms_mem j; dsimp only [A] at hm
    by_cases hj0 : j.val = 0
    · rw [if_pos (by omega)] at hm
      have hM := (Finset.mem_filter.mp hm).1
      have hnoR := (Finset.mem_filter.mp hm).2
      rw [dif_pos (by omega)]
      exact ⟨(hws_B ⟨j.val + 1, by omega⟩ (ms j) hM).1 (by dsimp; omega),
             ((hws_B ⟨j.val + 2, by omega⟩ (ms j) hM).2 (by dsimp; omega) hnoR).symm⟩
    · by_cases hj1 : j.val = 1
      · rw [if_pos (by omega)] at hm
        have hM := (Finset.mem_filter.mp hm).1
        have hnoR := (Finset.mem_filter.mp hm).2
        rw [dif_pos (by omega)]
        exact ⟨(hws_B ⟨j.val + 1, by omega⟩ (ms j) hM).2 (by dsimp; omega) hnoR,
               ((hws_B ⟨j.val + 2, by omega⟩ (ms j) hM).1 (by dsimp; omega)).symm⟩
      · rw [if_neg (by omega)] at hm
        constructor
        · exact (hws_B ⟨j.val + 1, by omega⟩ (ms j) hm).1 (by dsimp; omega)
        · split_ifs with hlt
          · exact ((hws_B ⟨j.val + 2, hlt⟩ (ms j) hm).1 (by dsimp; omega)).symm
          · exact ((hws_B ⟨0, by omega⟩ (ms j) hm).1 (by dsimp; omega)).symm
  · -- Subcase B (`|G_0| <= |M0| - 1`): Hall's Marriage Theorem on `V1` alone!
    have hG0_lt : gdeg (vs ⟨0, by omega⟩) ≤ M0.card - 1 := by
      have : gdeg (vs ⟨0, by omega⟩) ≤ M0.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    let leftIdx : Fin k → Fin (k + 1) := fun j => ⟨j.val + 1, by omega⟩
    let rightIdx : Fin k → Fin (k + 1) := fun j =>
      if h : j.val + 2 < k + 1 then ⟨j.val + 2, h⟩ else ⟨0, by omega⟩
    let Gset : Fin (k + 1) → Finset V := fun i => M0.filter (G.Adj (vs i))
    let Agap : Fin k → Finset V := fun j => M0 \ (Gset (leftIdx j) ∪ Gset (rightIdx j))
    have hGset_disj : ∀ a b : Fin (k + 1), a ≠ b → Disjoint (Gset a) (Gset b) := fun a b hab =>
      hG_disj (vs a) (Finset.mem_union_left _ (hvs_mem a)) (vs b) (Finset.mem_union_left _ (hvs_mem b))
        (fun h => hab (hvs_inj h))
    -- Verify Hall's condition `∀ S : Finset (Fin k), S.card ≤ (S.biUnion Agap).card`!
    have hHall : ∀ S : Finset (Fin k), S.card ≤ (S.biUnion Agap).card := by
      intro S
      by_cases hS0 : S.card = 0
      · omega
      by_cases hS1 : S.card = 1
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS1
        simp only [Finset.card_singleton, Finset.singleton_biUnion]
        dsimp only [Agap]
        have hsub : Gset (leftIdx j) ∪ Gset (rightIdx j) ⊆ M0 :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [Finset.card_sdiff_of_subset hsub]
        have hle_un : (Gset (leftIdx j) ∪ Gset (rightIdx j)).card ≤ gdeg (vs (leftIdx j)) + gdeg (vs (rightIdx j)) :=
          Finset.card_union_le _ _
        -- Show `gdeg (vs (leftIdx j)) + gdeg (vs (rightIdx j)) ≤ M0.card - 1`!
        by_cases hjlast : j.val = k - 1
        · -- Gap `(v_k, v_0)`: `k * gdeg v_k <= sum_{i=1..k} gdeg v_i <= M0 - gdeg v_0`
          have hl : leftIdx j = ⟨k, by omega⟩ := Fin.ext (by dsimp [leftIdx]; omega)
          have hr : rightIdx j = ⟨0, by omega⟩ := by
            dsimp only [rightIdx]; rw [dif_neg (by omega)]
          rw [hl, hr] at hle_un ⊢
          have hge_k : gdeg (vs ⟨0, by omega⟩) + k * gdeg (vs ⟨k, by omega⟩) ≤ ∑ i : Fin (k + 1), gdeg (vs i) := by
            rw [Fin.sum_univ_succ]
            have h1 : k * gdeg (vs ⟨k, by omega⟩) = ∑ _i : Fin k, gdeg (vs ⟨k, by omega⟩) := by simp
            rw [h1]
            have h2 : ∑ i : Fin k, gdeg (vs ⟨k, by omega⟩) ≤ ∑ i : Fin k, gdeg (vs i.succ) :=
              Finset.sum_le_sum (fun i _ => hvs_anti i.succ ⟨k, by omega⟩ (Fin.le_def.mpr (by simp)))
            have h0eq : (0 : Fin (k + 1)) = ⟨0, by omega⟩ := rfl
            rw [h0eq]; omega
          have h5k : 5 * gdeg (vs ⟨k, by omega⟩) ≤ k * gdeg (vs ⟨k, by omega⟩) := Nat.mul_le_mul_right _ hk5
          omega
        · -- Gap `(v_{j+1}, v_{j+2})`: both indices >= 1, so `3 * gdeg (rightIdx j)` or `gdeg 0 + gdeg 1 + gdeg 2 <= M0`
          have h1 : gdeg (vs (leftIdx j)) ≤ gdeg (vs ⟨1, by omega⟩) :=
            hvs_anti ⟨1, by omega⟩ (leftIdx j) (Fin.le_def.mpr (by dsimp [leftIdx]; omega))
          have h2 : gdeg (vs (rightIdx j)) ≤ gdeg (vs ⟨2, by omega⟩) := by
            dsimp only [rightIdx]; rw [dif_pos (by omega)]
            exact hvs_anti ⟨2, by omega⟩ ⟨j.val + 2, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
          have h3 : gdeg (vs ⟨0, by omega⟩) + gdeg (vs ⟨1, by omega⟩) + gdeg (vs ⟨2, by omega⟩) ≤
              ∑ i : Fin (k + 1), gdeg (vs i) := by
            have hsub3 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (k + 1))) ⊆ Finset.univ :=
              Finset.subset_univ _
            have hle3 := Finset.sum_le_sum_of_subset (f := fun i => gdeg (vs i)) hsub3
            have hne01 : (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hne02 : (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨2, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hne12 : (⟨1, by omega⟩ : Fin (k + 1)) ≠ ⟨2, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
                Finset.sum_singleton] at hle3
            omega
          have h01 : gdeg (vs ⟨1, by omega⟩) ≤ gdeg (vs ⟨0, by omega⟩) :=
            hvs_anti ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_le_mk.mpr (by decide))
          have h12 : gdeg (vs ⟨2, by omega⟩) ≤ gdeg (vs ⟨1, by omega⟩) :=
            hvs_anti ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_le_mk.mpr (by decide))
          omega
      · -- `S.card >= 2`! Either `S` contains 2 non-adjacent gaps (`Agap j1 ∪ Agap j2 = M0`, card `>= k >= S.card`)
        -- OR `S` has size 2 and consists of two consecutive gaps `j, j + 1` sharing `v_{j+2}` (`>= 1`)!
        have hS2 : 2 ≤ S.card := by omega
        by_cases hex_disj : ∃ j1 ∈ S, ∃ j2 ∈ S,
            leftIdx j1 ≠ leftIdx j2 ∧ leftIdx j1 ≠ rightIdx j2 ∧
            rightIdx j1 ≠ leftIdx j2 ∧ rightIdx j1 ≠ rightIdx j2
        · obtain ⟨j1, hj1, j2, hj2, hll, hlr, hrl, hrr⟩ := hex_disj
          have hcovM0 : M0 ⊆ Agap j1 ∪ Agap j2 := by
            intro x hx
            by_cases h1 : x ∈ Gset (leftIdx j1) ∪ Gset (rightIdx j1)
            · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, fun h2 => ?_⟩)
              rcases Finset.mem_union.mp h1 with ha | ha <;> rcases Finset.mem_union.mp h2 with hb | hb
              · exact Finset.disjoint_left.mp (hGset_disj _ _ hll) ha hb
              · exact Finset.disjoint_left.mp (hGset_disj _ _ hlr) ha hb
              · exact Finset.disjoint_left.mp (hGset_disj _ _ hrl) ha hb
              · exact Finset.disjoint_left.mp (hGset_disj _ _ hrr) ha hb
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h1⟩)
          have hsub : Agap j1 ∪ Agap j2 ⊆ S.biUnion Agap :=
            Finset.union_subset (Finset.subset_biUnion_of_mem Agap hj1) (Finset.subset_biUnion_of_mem Agap hj2)
          have hle := Finset.card_le_card (hcovM0.trans hsub)
          have hS_le_k : S.card ≤ k := (Finset.card_le_univ S).trans (by simp)
          omega
        · -- No two gaps in `S` are vertex-disjoint! Since `k >= 5`, any 3 gaps in `P_k` have 2 disjoint gaps;
          -- thus `S.card = 2`, say `S = {j1, j2}` with `j1.val + 1 = j2.val`, sharing `v_{j1 + 2}` (index `>= 2 >= 1`)!
          push Not at hex_disj
          obtain ⟨j1, hj1, j2, hj2, hj12⟩ := exists_two_mem hS2
          -- Check that if `S.card >= 3`, we get a contradiction!
          have hS_eq2 : S.card = 2 := by
            by_contra hne2
            have hS3 : 3 ≤ S.card := by omega
            have her : 0 < ((S.erase j1).erase j2).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj12.symm, hj2⟩), Finset.card_erase_of_mem hj1]; omega
            obtain ⟨j3, hj3⟩ := Finset.card_pos.mp her
            have hj32 : j3 ≠ j2 := (Finset.mem_erase.mp hj3).1
            have hj31 : j3 ≠ j1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj3)).1
            have hj3S : j3 ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj3)
            -- Two distinct gaps `a, b ∈ Fin k` share a vertex iff `|a.val - b.val| = 1`!
            have hadj_iff : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.val + 1 = b.val ∨ b.val + 1 = a.val := by
              intro a ha b hb hab
              have hne_ll : leftIdx a ≠ leftIdx b := fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp [leftIdx] at this; omega))
              have hne_rr : rightIdx a ≠ rightIdx b := by
                intro h; apply hab; apply Fin.ext
                dsimp only [rightIdx] at h
                split_ifs at h with h1 h2 h3
                · have := congrArg Fin.val h; dsimp at this; omega
                · have := congrArg Fin.val h; dsimp at this; omega
                · have := congrArg Fin.val h; dsimp at this; omega
                · omega
              by_cases h1 : leftIdx a = rightIdx b
              · right; dsimp only [leftIdx, rightIdx] at h1
                split_ifs at h1 with hb2
                · have := congrArg Fin.val h1; dsimp at this; omega
                · have := congrArg Fin.val h1; dsimp at this; omega
              · have h2 : rightIdx a = leftIdx b := by
                  by_contra h2; exact hne_rr (hex_disj a ha b hb hne_ll h1 h2)
                left; dsimp only [leftIdx, rightIdx] at h2
                split_ifs at h2 with ha2
                · have := congrArg Fin.val h2; dsimp at this; omega
                · have := congrArg Fin.val h2; dsimp at this; omega
            have h12 := hadj_iff j1 hj1 j2 hj2 hj12
            have h13 := hadj_iff j1 hj1 j3 hj3S hj31.symm
            have h23 := hadj_iff j2 hj2 j3 hj3S hj32.symm
            omega
          -- Now `S.card = 2`: pick the shared index `c := rightIdx j1` (or `leftIdx j1`), show `c ≠ 0`!
          have hne_ll : leftIdx j1 ≠ leftIdx j2 := fun h => hj12 (Fin.ext (by have := congrArg Fin.val h; dsimp [leftIdx] at this; omega))
          have hne_rr : rightIdx j1 ≠ rightIdx j2 := by
            intro h; apply hj12; apply Fin.ext; dsimp only [rightIdx] at h
            split_ifs at h <;> (try have := congrArg Fin.val h; try dsimp at this) <;> omega
          have hshare : ∃ c : Fin (k + 1), c.val ≠ 0 ∧ M0 \ Gset c ⊆ Agap j1 ∪ Agap j2 := by
            by_cases h1 : leftIdx j1 = rightIdx j2
            · refine ⟨leftIdx j1, by dsimp [leftIdx]; omega, fun x hx => ?_⟩
              have hxM := (Finset.mem_sdiff.mp hx).1
              have hxnot := (Finset.mem_sdiff.mp hx).2
              by_cases hA1 : x ∈ Gset (leftIdx j1) ∪ Gset (rightIdx j1)
              · rcases Finset.mem_union.mp hA1 with ha | ha
                · exact False.elim (hxnot ha)
                · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxM, fun hA2 => ?_⟩)
                  rcases Finset.mem_union.mp hA2 with hb | hb
                  · have hne : rightIdx j1 ≠ leftIdx j2 := by
                      intro heq
                      dsimp only [leftIdx, rightIdx] at h1 heq
                      split_ifs at h1 heq <;> (try have := congrArg Fin.val h1; try have := congrArg Fin.val heq; try dsimp at *) <;> omega
                    exact Finset.disjoint_left.mp (hGset_disj _ _ hne) ha hb
                  · exact Finset.disjoint_left.mp (hGset_disj _ _ hne_rr) ha hb
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxM, hA1⟩)
            · have h2 : rightIdx j1 = leftIdx j2 := by
                by_contra h2; exact hne_rr (hex_disj j1 hj1 j2 hj2 hne_ll h1 h2)
              refine ⟨leftIdx j2, by dsimp [leftIdx]; omega, fun x hx => ?_⟩
              have hxM := (Finset.mem_sdiff.mp hx).1
              have hxnot := (Finset.mem_sdiff.mp hx).2
              by_cases hA1 : x ∈ Gset (leftIdx j1) ∪ Gset (rightIdx j1)
              · rcases Finset.mem_union.mp hA1 with ha | ha
                · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxM, fun hA2 => ?_⟩)
                  rcases Finset.mem_union.mp hA2 with hb | hb
                  · exact Finset.disjoint_left.mp (hGset_disj _ _ hne_ll) ha hb
                  · exact Finset.disjoint_left.mp (hGset_disj _ _ h1) ha hb
                · exact False.elim (hxnot (h2 ▸ ha))
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxM, hA1⟩)
          obtain ⟨c, hc0, hcov_c⟩ := hshare
          have hc_le : 2 * gdeg (vs c) ≤ M0.card := by
            have h0c : gdeg (vs c) ≤ gdeg (vs ⟨0, by omega⟩) :=
              hvs_anti ⟨0, by omega⟩ c (Fin.mk_le_mk.mpr (Nat.zero_le _))
            have hdisj0c : Disjoint (Gset ⟨0, by omega⟩) (Gset c) :=
              hGset_disj _ _ (fun h => hc0 (congrArg Fin.val h).symm)
            have hsub0c : Gset ⟨0, by omega⟩ ∪ Gset c ⊆ M0 :=
              Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hle := (Finset.card_union_of_disjoint hdisj0c).symm.trans_le (Finset.card_le_card hsub0c)
            dsimp only [Gset, gdeg] at hle h0c ⊢; omega
          have hsub : Agap j1 ∪ Agap j2 ⊆ S.biUnion Agap :=
            Finset.union_subset (Finset.subset_biUnion_of_mem Agap hj1) (Finset.subset_biUnion_of_mem Agap hj2)
          have hle := Finset.card_le_card (hcov_c.trans hsub)
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hle
          dsimp only [Gset, gdeg] at hc_le hle
          omega
    -- Apply Hall's Marriage Theorem!
    obtain ⟨ms, hms_inj, hms_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective Agap).mp hHall
    have hms_M0 : ∀ j, ms j ∈ M0 := fun j => (Finset.mem_sdiff.mp (hms_mem j)).1
    refine cycle_of_gaps (by omega) vs ms hvs_inj hms_inj
      (fun i j h => Finset.disjoint_left.mp hdisj2 (Finset.mem_union_left _ (hvs_mem i)) (h ▸ hms_M0 j))
      (hV1_B _ (hvs_mem _) _ (hvs_mem _) (fun h => by have := congrArg Fin.val (hvs_inj h); dsimp at this; omega))
      (fun j => ?_)
    have hm := Finset.mem_sdiff.mp (hms_mem j)
    have hnoL : ¬ G.Adj (vs (leftIdx j)) (ms j) := fun h =>
      hm.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm.1, h⟩))
    have hnoR : ¬ G.Adj (vs (rightIdx j)) (ms j) := fun h =>
      hm.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm.1, h⟩))
    exact ⟨hB_V1 _ (hvs_mem _) _ hm.1 hnoL, (hB_V1 _ (hvs_mem _) _ hm.1 hnoR).symm⟩

/-- Step 2.3 (General Method 1 for `2 <= |V1| <= k`). -/
private lemma step_2_3_method1 {V : Type*} [DecidableEq V] {R B G : SimpleGraph V} {k : ℕ} (hk5 : 5 ≤ k)
    {V1 TB M0 : Finset V} (hdisj1 : Disjoint V1 TB) (hdisj2 : Disjoint (V1 ∪ TB) M0)
    (hcov : ∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hV1_ge : 2 ≤ V1.card) (hV1_le : V1.card ≤ k)
    (htot : k + 1 ≤ V1.card + TB.card) (hM0_ge : k ≤ M0.card)
    (hV1_B : ∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v)
    (hV1_noR : ∀ v ∈ V1, ∀ x ∈ M0, ¬ R.Adj v x)
    (hTB_R1 : ∀ u ∈ TB, (M0.filter (R.Adj u)).card ≤ 1)
    (hG_uniq : ∀ x ∈ M0, ∀ u ∈ V1 ∪ TB, ∀ v ∈ V1 ∪ TB, G.Adj x u → G.Adj x v → u = v)
    (hsat : k + (M0.card + (V1.card + TB.card - k) - 1) / (V1.card + TB.card - k) + 2 ≤ M0.card)
    (hnonsat1 : k + M0.card / (V1.card - 1) + (M0.card - 1) / (V1.card + TB.card - k) + 1 ≤ M0.card)
    (hnonsat2 : k + 2 * ((M0.card - 1) / (V1.card + TB.card - k)) + 2 ≤ M0.card) :
    cycleGraph (2 * k + 1) ⊑ B := by
  let gdeg : V → ℕ := fun v => (M0.filter (G.Adj v)).card
  have hG_disj : ∀ u ∈ V1 ∪ TB, ∀ v ∈ V1 ∪ TB, u ≠ v →
      Disjoint (M0.filter (G.Adj u)) (M0.filter (G.Adj v)) := by
    intro u hu v hv huv
    refine Finset.disjoint_left.mpr (fun x hxu hxv => huv (hG_uniq x (Finset.mem_filter.mp hxu).1
      u hu v hv (Finset.mem_filter.mp hxu).2.symm (Finset.mem_filter.mp hxv).2.symm))
  -- Pick 2 smallest-`gdeg` vertices `a1, a2 ∈ V1`!
  obtain ⟨fV, hfV_inj, hfV_mem, hfV_mono⟩ := exists_sorted_finset V1 gdeg
  let a1 : V := fV ⟨0, by omega⟩
  let a2 : V := fV ⟨1, by omega⟩
  have ha12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val (hfV_inj h); dsimp at this; omega
  have ha1V : a1 ∈ V1 := hfV_mem _
  have ha2V : a2 ∈ V1 := hfV_mem _
  have ha1_le_a2 : gdeg a1 ≤ gdeg a2 := hfV_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
  -- `gdeg a2 <= M0.card / (V1.card - 1)` because `V1.card - 1` vertices of `V1` have `gdeg >= gdeg a2`!
  have ha2_le_dV : gdeg a2 ≤ M0.card / (V1.card - 1) := by
    have hmul : (V1.card - 1) * gdeg a2 ≤ M0.card := by
      let Sbig : Finset (Fin V1.card) := Finset.univ.filter (fun i : Fin V1.card => 1 ≤ i.val)
      have hSbig_card : Sbig.card = V1.card - 1 := by
        have hcompl : Sbig = Finset.univ.erase ⟨0, by omega⟩ := by
          ext i; simp only [Sbig, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          exact ⟨fun h heq => by rw [heq] at h; simp at h, fun h => by
            by_contra h0; apply h; ext; dsimp; omega⟩
        rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have h1 : Sbig.card * gdeg a2 ≤ ∑ i ∈ Sbig, gdeg (fV i) := by
        rw [← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum (fun i hi =>
          hfV_mono ⟨1, by omega⟩ i (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hi).2))
      have h2 : ∑ i ∈ Sbig, gdeg (fV i) ≤ M0.card := by
        rw [← Finset.card_biUnion (fun i _ j _ hij => hG_disj (fV i) (Finset.mem_union_left _ (hfV_mem i))
          (fV j) (Finset.mem_union_left _ (hfV_mem j)) (fun h => hij (hfV_inj h)))]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
      rw [hSbig_card] at h1; omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul)
  -- Sort `Rem := (V1 ∪ TB) \ {a1, a2}` in ascending `gdeg` order!
  let Rem : Finset V := (V1 ∪ TB) \ {a1, a2}
  have hRem_card : Rem.card = V1.card + TB.card - 2 := by
    have hsub : ({a1, a2} : Finset V) ⊆ V1 ∪ TB :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ ha1V, Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ ha2V)⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdisj1, Finset.card_pair ha12]
  obtain ⟨fR, hfR_inj, hfR_mem, hfR_mono⟩ := exists_sorted_finset Rem gdeg
  -- Total sum of `gdeg` over `{a1, a2}` + all of `Rem` is `<= M0.card`!
  have hsum_all : gdeg a1 + gdeg a2 + ∑ i : Fin Rem.card, gdeg (fR i) ≤ M0.card := by
    let allSet : Finset V := {a1, a2} ∪ Finset.univ.image fR
    have hdisj_img : Disjoint ({a1, a2} : Finset V) (Finset.univ.image fR) := by
      refine Finset.disjoint_right.mpr (fun v hv => ?_)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_sdiff.mp (hfR_mem i)).2
    have hsub_all : allSet ⊆ V1 ∪ TB := Finset.union_subset
      (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ ha1V, Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ ha2V)⟩)
      (fun v hv => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_sdiff.mp (hfR_mem i)).1)
    have hsum_le : ∑ v ∈ allSet, gdeg v ≤ M0.card := by
      rw [← Finset.card_biUnion (fun u hu v hv huv => hG_disj u (hsub_all hu) v (hsub_all hv) huv)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
    rw [Finset.sum_union hdisj_img, Finset.sum_pair ha12, Finset.sum_image (fun a _ b _ h => hfR_inj h)] at hsum_le
    exact hsum_le
  -- Order `vs : Fin (k + 1) → V`: `0 ↦ a1, 1 ↦ a2, j + 2 ↦ fR j` (`0 ≤ j ≤ k - 2`)!
  let vs : Fin (k + 1) → V := fun i =>
    if h0 : i.val = 0 then a1
    else if h1 : i.val = 1 then a2
    else fR ⟨i.val - 2, by omega⟩
  have hvs_inj : Function.Injective vs := by
    intro x y hxy; dsimp only [vs] at hxy
    split_ifs at hxy
    · exact Fin.ext (by omega)
    · exact False.elim (ha12 hxy)
    · exact False.elim ((Finset.mem_sdiff.mp (hfR_mem ⟨y.val - 2, by omega⟩)).2 (by rw [← hxy]; simp))
    · exact False.elim (ha12 hxy.symm)
    · exact Fin.ext (by omega)
    · exact False.elim ((Finset.mem_sdiff.mp (hfR_mem ⟨y.val - 2, by omega⟩)).2 (by rw [← hxy]; simp))
    · exact False.elim ((Finset.mem_sdiff.mp (hfR_mem ⟨x.val - 2, by omega⟩)).2 (by rw [hxy]; simp))
    · exact False.elim ((Finset.mem_sdiff.mp (hfR_mem ⟨x.val - 2, by omega⟩)).2 (by rw [hxy]; simp))
    · have := congrArg Fin.val (hfR_inj hxy); dsimp at this; exact Fin.ext (by omega)
  have hvs_mem : ∀ i, vs i ∈ V1 ∪ TB := fun i => by
    dsimp only [vs]; split_ifs
    · exact Finset.mem_union_left _ ha1V
    · exact Finset.mem_union_left _ ha2V
    · exact (Finset.mem_sdiff.mp (hfR_mem _)).1
  -- For any `v ∈ V1 ∪ TB`, number of non-`B` neighbours in `M0` is `<= gdeg v + (if v ∈ V1 then 0 else 1)`!
  have hnonB_le : ∀ v ∈ V1 ∪ TB,
      (M0.filter (fun x => ¬ B.Adj v x)).card ≤ gdeg v + if v ∈ V1 then 0 else 1 := by
    intro v hv
    have hsub : M0.filter (fun x => ¬ B.Adj v x) ⊆ M0.filter (G.Adj v) ∪ M0.filter (R.Adj v) := by
      intro x hx
      have hxM := (Finset.mem_filter.mp hx).1
      have hnoB := (Finset.mem_filter.mp hx).2
      have hne : v ≠ x := fun h => Finset.disjoint_left.mp hdisj2 hv (h ▸ hxM)
      rcases hcov v x hne with hR | hB | hG
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxM, hR⟩)
      · exact False.elim (hnoB hB)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxM, hG⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    split_ifs with hvV1
    · have hR0 : M0.filter (R.Adj v) = ∅ := Finset.filter_eq_empty_iff.mpr (fun x hx => hV1_noR v hvV1 x hx)
      rw [hR0, Finset.card_empty] at hle; exact hle
    · have hvTB : v ∈ TB := (Finset.mem_union.mp hv).resolve_left hvV1
      have := hTB_R1 v hvTB; dsimp only [gdeg]; omega
  -- Define allowed `M0`-set for each gap `j : Fin k`!
  let leftIdx : Fin k → Fin (k + 1) := fun j => ⟨j.val + 1, by omega⟩
  let rightIdx : Fin k → Fin (k + 1) := fun j =>
    if h : j.val + 2 < k + 1 then ⟨j.val + 2, h⟩ else ⟨0, by omega⟩
  let Agap : Fin k → Finset V := fun j =>
    M0.filter (fun x => B.Adj (vs (leftIdx j)) x ∧ B.Adj (vs (rightIdx j)) x)
  -- Bound `(Agap j).card >= k` for EVERY `j : Fin k` by splitting on saturation of `fR (k - 2)`!
  set d_sat := (M0.card + (V1.card + TB.card - k) - 1) / (V1.card + TB.card - k)
  set d_R := (M0.card - 1) / (V1.card + TB.card - k)
  have htail_sum : (V1.card + TB.card - k) * gdeg (fR ⟨k - 2, by omega⟩) ≤
      ∑ i : Fin Rem.card, gdeg (fR i) := by
    let Tail : Finset (Fin Rem.card) := Finset.univ.filter (fun i : Fin Rem.card => k - 2 ≤ i.val)
    have hTail_card : Tail.card = V1.card + TB.card - k := by
      let f : Fin (Rem.card - (k - 2)) → Fin Rem.card := fun j => ⟨j.val + (k - 2), by omega⟩
      have heq : Tail = Finset.univ.image f := by
        ext i; simp only [Tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi; refine ⟨⟨i.val - (k - 2), by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
        · rintro ⟨j, rfl⟩; dsimp [f]; omega
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega))]
      simp; omega
    calc (V1.card + TB.card - k) * gdeg (fR ⟨k - 2, by omega⟩)
      _ = ∑ _i ∈ Tail, gdeg (fR ⟨k - 2, by omega⟩) := by rw [Finset.sum_const, smul_eq_mul, hTail_card]
      _ ≤ ∑ i ∈ Tail, gdeg (fR i) := Finset.sum_le_sum (fun i hi =>
          hfR_mono ⟨k - 2, by omega⟩ i (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hi).2))
      _ ≤ ∑ i : Fin Rem.card, gdeg (fR i) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hAgap_ge : ∀ j : Fin k, k ≤ (Agap j).card := by
    intro j
    have hcard_miss : M0.card ≤ (Agap j).card +
        (M0.filter (fun x => ¬ B.Adj (vs (leftIdx j)) x)).card +
        (M0.filter (fun x => ¬ B.Adj (vs (rightIdx j)) x)).card := by
      have hsub : M0 ⊆ Agap j ∪ M0.filter (fun x => ¬ B.Adj (vs (leftIdx j)) x) ∪
          M0.filter (fun x => ¬ B.Adj (vs (rightIdx j)) x) := by
        intro x hx
        by_cases h1 : B.Adj (vs (leftIdx j)) x
        · by_cases h2 : B.Adj (vs (rightIdx j)) x
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h1⟩))
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le (Agap j) (M0.filter (fun x => ¬ B.Adj (vs (leftIdx j)) x))
      omega
    have hmL := hnonB_le (vs (leftIdx j)) (hvs_mem _)
    have hmR := hnonB_le (vs (rightIdx j)) (hvs_mem _)
    by_cases hsat_case : d_sat ≤ gdeg (fR ⟨k - 2, by omega⟩)
    · -- Saturated! Then `(tot - k) * d_sat >= M0.card`, forcing `gdeg (fR (k-2)) = d_sat` and `gdeg = 0` on all earlier!
      have hmul_sat : M0.card ≤ (V1.card + TB.card - k) * d_sat := by
        have hpos : 0 < V1.card + TB.card - k := by omega
        have hdiv := Nat.div_add_mod (M0.card + (V1.card + TB.card - k) - 1) (V1.card + TB.card - k)
        have hmod := Nat.mod_lt (M0.card + (V1.card + TB.card - k) - 1) hpos
        dsimp only [d_sat]; omega
      have hge_mul : (V1.card + TB.card - k) * d_sat ≤ (V1.card + TB.card - k) * gdeg (fR ⟨k - 2, by omega⟩) :=
        Nat.mul_le_mul_left _ hsat_case
      have hfk_eq : gdeg (fR ⟨k - 2, by omega⟩) = d_sat := by
        have h1 : (V1.card + TB.card - k) * gdeg (fR ⟨k - 2, by omega⟩) = (V1.card + TB.card - k) * d_sat := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < V1.card + TB.card - k) h1
      have hrest_zero : gdeg a1 = 0 ∧ gdeg a2 = 0 ∧ ∀ i : Fin Rem.card, i.val < k - 2 → gdeg (fR i) = 0 := by
        have hsum_tail_eq : ∑ i : Fin Rem.card, gdeg (fR i) = M0.card := by omega
        refine ⟨by omega, by omega, fun i hi => ?_⟩
        by_contra hpos
        let Tail : Finset (Fin Rem.card) := Finset.univ.filter (fun t : Fin Rem.card => k - 2 ≤ t.val)
        have hi_not : i ∉ Tail := by simp [Tail]; omega
        have hsub : insert i Tail ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset (f := fun t => gdeg (fR t)) hsub
        rw [Finset.sum_insert hi_not] at hle
        have hTail_ge : M0.card ≤ ∑ t ∈ Tail, gdeg (fR t) := by
          have hTail_card : Tail.card = V1.card + TB.card - k := by
            let f : Fin (Rem.card - (k - 2)) → Fin Rem.card := fun t => ⟨t.val + (k - 2), by omega⟩
            have heq : Tail = Finset.univ.image f := by
              ext t; simp only [Tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro ht; refine ⟨⟨t.val - (k - 2), by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
              · rintro ⟨t', rfl⟩; dsimp [f]; omega
            rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega))]
            simp; omega
          calc M0.card ≤ (V1.card + TB.card - k) * d_sat := hmul_sat
            _ = ∑ _t ∈ Tail, gdeg (fR ⟨k - 2, by omega⟩) := by rw [Finset.sum_const, smul_eq_mul, hTail_card, hfk_eq]
            _ ≤ ∑ t ∈ Tail, gdeg (fR t) := Finset.sum_le_sum (fun t ht =>
                hfR_mono ⟨k - 2, by omega⟩ t (Fin.mk_le_mk.mpr (Finset.mem_filter.mp ht).2))
        omega
      -- Every vertex `vs i` has `gdeg (vs i) = 0` EXCEPT `vs k = fR (k - 2)` which has `gdeg = d_sat`!
      have hg_vs : ∀ i : Fin (k + 1), gdeg (vs i) ≤ if i.val = k then d_sat else 0 := by
        intro i; dsimp only [vs]
        split_ifs with h0 h1 hik
        · omega
        · omega
        · omega
        · omega
        · have heq : (⟨i.val - 2, by omega⟩ : Fin Rem.card) = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hfk_eq]
        · exact le_of_eq (hrest_zero.2.2 ⟨i.val - 2, by omega⟩ (by dsimp; omega))
      have hL := hg_vs (leftIdx j)
      have hR := hg_vs (rightIdx j)
      have hnot_both_k : ¬ ((leftIdx j).val = k ∧ (rightIdx j).val = k) := by
        have hj_lt := j.isLt; dsimp only [leftIdx, rightIdx]; split_ifs <;> dsimp <;> omega
      split_ifs at hL hR hmL hmR <;> omega
    · -- Non-saturated: `gdeg (fR (k - 2)) <= d_R`!
      have hle_dR : gdeg (fR ⟨k - 2, by omega⟩) ≤ d_R := by
        have hpos : 0 < V1.card + TB.card - k := by omega
        have hlt : gdeg (fR ⟨k - 2, by omega⟩) < d_sat := by omega
        -- `d_sat = (M0.card + t - 1) / t` and `d_R = (M0.card - 1) / t`, so `d_sat = d_R + 1` (since `M0.card >= 1`)!
        have hdsat_eq : d_sat = d_R + 1 := by
          have heq : M0.card + (V1.card + TB.card - k) - 1 = (M0.card - 1) + (V1.card + TB.card - k) := by omega
          dsimp only [d_sat, d_R]
          rw [heq, Nat.add_div_right _ hpos]
        omega
      have hR_le : ∀ i : Fin Rem.card, i.val ≤ k - 2 → gdeg (fR i) ≤ d_R := fun i hi =>
        (hfR_mono i ⟨k - 2, by omega⟩ (Fin.mk_le_mk.mpr hi)).trans hle_dR
      -- Check the 3 gap types: `j = 0` (`a2, fR 0`), `j = k - 1` (`fR (k-2), a1`), `1 <= j <= k - 2` (`fR (j-1), fR j`)!
      by_cases hj0 : j.val = 0
      · have hL : vs (leftIdx j) = a2 := by dsimp only [vs, leftIdx]; rw [dif_neg (by omega), dif_pos (by omega)]
        have hR : vs (rightIdx j) = fR ⟨0, by omega⟩ := by
          have hr_eq : rightIdx j = ⟨2, by omega⟩ := by
            dsimp only [rightIdx]; rw [dif_pos (by omega)]; exact Fin.ext (by dsimp; omega)
          rw [hr_eq]; dsimp only [vs]; rw [dif_neg (by omega), dif_neg (by omega)]
        rw [hL, hR] at hcard_miss
        rw [hL] at hmL; rw [hR] at hmR
        rw [if_pos ha2V] at hmL
        have h0R := hR_le ⟨0, by omega⟩ (by dsimp; omega)
        split_ifs at hmR <;> omega
      · by_cases hjlast : j.val = k - 1
        · have hL : vs (leftIdx j) = fR ⟨k - 2, by omega⟩ := by
            dsimp only [vs, leftIdx]; rw [dif_neg (by omega), dif_neg (by omega)]
            exact congrArg fR (Fin.ext (by dsimp; omega))
          have hR : vs (rightIdx j) = a1 := by
            have hr_eq : rightIdx j = ⟨0, by omega⟩ := by
              dsimp only [rightIdx]; rw [dif_neg (by omega)]
            rw [hr_eq]; dsimp only [vs]; rw [dif_pos rfl]
          rw [hL, hR] at hcard_miss
          rw [hL] at hmL; rw [hR] at hmR
          rw [if_pos ha1V] at hmR
          split_ifs at hmL <;> omega
        · have hL : vs (leftIdx j) = fR ⟨j.val - 1, by omega⟩ := by
            dsimp only [vs, leftIdx]; rw [dif_neg (by omega), dif_neg (by omega)]
            exact congrArg fR (Fin.ext (by dsimp; omega))
          have hR : vs (rightIdx j) = fR ⟨j.val, by omega⟩ := by
            have hr_eq : rightIdx j = ⟨j.val + 2, by omega⟩ := by
              dsimp only [rightIdx]; rw [dif_pos (by omega)]
            rw [hr_eq]; dsimp only [vs]; rw [dif_neg (by omega), dif_neg (by omega)]
            exact congrArg fR (Fin.ext (by dsimp; omega))
          rw [hL, hR] at hcard_miss
          rw [hL] at hmL; rw [hR] at hmR
          have h1 := hR_le ⟨j.val - 1, by omega⟩ (by dsimp; omega)
          have h2 := hR_le ⟨j.val, by omega⟩ (by dsimp; omega)
          split_ifs at hmL hmR <;> omega
  obtain ⟨ms, hms_inj, hms_mem⟩ := greedy_assign Agap (fun j => (by omega : j.val + 1 ≤ k).trans (hAgap_ge j))
  refine cycle_of_gaps (by omega) vs ms hvs_inj hms_inj
    (fun i j h => Finset.disjoint_left.mp hdisj2 (hvs_mem i) (h ▸ (Finset.mem_filter.mp (hms_mem j)).1))
    (by
      have h0 : vs ⟨0, by omega⟩ = a1 := by dsimp [vs]
      have h1 : vs ⟨1, by omega⟩ = a2 := by dsimp [vs]
      rw [h0, h1]; exact hV1_B a1 ha1V a2 ha2V ha12)
    (fun j => ⟨(Finset.mem_filter.mp (hms_mem j)).2.1, (Finset.mem_filter.mp (hms_mem j)).2.2.symm⟩)

/- ### Part 3: Arithmetic Verification (`k >= 21` Closed-Form + `5 <= k <= 20` Kernel `decide`) -/

private def hopCheckB (nu w d : ℕ) : Bool :=
  if nu == 2 then w + 1 ≤ 2 * d
  else (3 ≤ nu) && (w + 2 ≤ 2 * d) && (w + 2 + (nu - 1) * nu < (nu - 1) * (d + 2) + nu)

private def method1CheckB (k v1 ub m0 : ℕ) : Bool :=
  let tot := v1 + ub
  let d_sat := (m0 + (tot - k) - 1) / (tot - k)
  let d_R := (m0 - 1) / (tot - k)
  let d_V := m0 / (v1 - 1)
  (k + 1 ≤ tot) && (2 ≤ v1) && (k ≤ m0) &&
  (k + d_sat + 2 ≤ m0) && (k + d_V + d_R + 1 ≤ m0) && (k + 2 * d_R + 2 ≤ m0)

private def thm31TupleOkB (k s t _d v1 v2 : ℕ) : Bool :=
  let m := 8 * k + 1 - (s + t)
  let ub := t - 2 * k
  if k + 2 ≤ v1 then
    let q1 := 2 * k + 1 - v1
    let q2 := 2 * k + 1 - v2
    (q1 + 2 ≤ v1) && (q2 + 2 ≤ v2) && (q1 + q2 ≤ m + 1)
  else if v1 == k + 1 then
    let q2 := 2 * k + 1 - v2
    let m2 := m - q2
    (q2 + 2 ≤ v2) && (k ≤ m2) && (1 ≤ ub) && hopCheckB k v2 (v2 - 2)
  else
    let q := 2 * k + 1 - v2
    let dr := v2 - (q + 1)
    let dr0 := v2 - q
    let mred := m - q + 1
    let hk := hopCheckB k v2 dr
    let hk1 := hopCheckB (k - 1) (v2 - 2) (dr - 2) ||
      ((k == 5 && s == 15 && t == 15) && hopCheckB (k - 1) (v2 - 2) (dr0 - 2))
    (2 ≤ v1) && (3 ≤ v2) && (q + 1 ≤ v2) && (k ≤ mred) && hk && hk1 && method1CheckB k v1 ub mred

private def thm31SmallAllOkB : Bool :=
  (List.range' 5 16).all fun k =>
    (List.range' (2 * k + 2) k).all fun s =>
      (List.range' (2 * k + 2) k).all fun t =>
        let m := 8 * k + 1 - (s + t)
        if (8 * k + 1) * (8 * k) ≤ 6 * (s * t + k * m) then
          (List.range 3).all fun d =>
            let d_ok := (d ≤ 1 && (t ≤ s || t ≤ 3 * k)) ||
              (d ≤ 2 && 13 ≤ k && (t ≤ s || (k == 13 && s == 37 && t == 39)))
            if d_ok then
              (List.range (d + 1)).all fun dact =>
                let sp := s - dact
                (List.range (sp / 2 + 1)).all fun v1 =>
                  let v2 := sp - v1
                  if v1 ≤ v2 && v2 ≤ 2 * k then
                    thm31TupleOkB k s t dact v1 v2
                  else true
            else true
        else true

private lemma thm31SmallAllOk_true : thm31SmallAllOkB = true := by decide

/-- Unified arithmetic package for Theorem 3.1 covering ALL `k >= 5`! -/
private lemma thm31_arith {k s t d dact v1 v2 : ℕ} (hk5 : 5 ≤ k)
    (hs_gt : 2 * k + 1 < s) (hs_le : s ≤ 3 * k + 1)
    (ht_gt : 2 * k + 1 < t) (ht_le : t ≤ 3 * k + 1)
    (hdens : (8 * k + 1) * (8 * k) ≤ 6 * (s * t + k * (8 * k + 1 - (s + t))))
    (hd_ok : (d ≤ 1 ∧ (t ≤ s ∨ t ≤ 3 * k)) ∨ (d ≤ 2 ∧ 13 ≤ k ∧ (t ≤ s ∨ (k = 13 ∧ s = 37 ∧ t = 39))))
    (hdact : dact ≤ d) (hsum : v1 + v2 = s - dact)
    (hv12 : v1 ≤ v2) (hv2_le : v2 ≤ 2 * k) :
    thm31TupleOkB k s t dact v1 v2 = true := by
  by_cases hk20 : k ≤ 20
  · have hall := thm31SmallAllOk_true
    simp only [thm31SmallAllOkB, List.all_eq_true] at hall
    have hk_mem : k ∈ List.range' 5 16 := List.mem_range'.mpr ⟨k - 5, by omega, by omega⟩
    have hs_mem : s ∈ List.range' (2 * k + 2) k := List.mem_range'.mpr ⟨s - (2 * k + 2), by omega, by omega⟩
    have ht_mem : t ∈ List.range' (2 * k + 2) k := List.mem_range'.mpr ⟨t - (2 * k + 2), by omega, by omega⟩
    have hd_mem : d ∈ List.range 3 := List.mem_range.mpr (by rcases hd_ok with ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
    have hda_mem : dact ∈ List.range (d + 1) := List.mem_range.mpr (by omega)
    have hv1_mem : v1 ∈ List.range ((s - dact) / 2 + 1) := List.mem_range.mpr (by omega)
    have h1 := hall k hk_mem s hs_mem t ht_mem
    simp only [if_pos hdens, List.all_eq_true] at h1
    have h2 := h1 d hd_mem
    have hd_bool : ((d ≤ 1 && (t ≤ s || t ≤ 3 * k)) ||
        (d ≤ 2 && 13 ≤ k && (t ≤ s || (k == 13 && s == 37 && t == 39)))) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      rcases hd_ok with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨⟨h1, h2⟩, h3.imp_right (fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩)⟩
    simp only [if_pos hd_bool, List.all_eq_true] at h2
    have h3 := h2 dact hda_mem v1 hv1_mem
    have hv2_eq : s - dact - v1 = v2 := by omega
    rw [hv2_eq] at h3
    rw [if_pos (by simp [hv12, hv2_le])] at h3
    exact h3
  · -- Closed-form proof for ALL `k >= 21` using `6 * s >= 17 * k - 5` and `6 * t >= 17 * k - 5`!
    have hk21 : 21 ≤ k := by omega
    have hst_le : s + t ≤ 8 * k + 1 := by omega
    have hprod : 11 * k * k + k ≤ 3 * (s - k) * (t - k) := by
      zify [hk5, hst_le, show k ≤ s by omega, show k ≤ t by omega] at hdens ⊢
      nlinarith
    have h6s : 17 * k - 5 ≤ 6 * s := by
      by_contra hlt; push Not at hlt
      have h1 : 3 * (s - k) * (t - k) ≤ 3 * (s - k) * (2 * k + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      zify [hk21, show k ≤ s by omega, show 5 ≤ 17 * k by omega] at hprod h1 hlt
      nlinarith only [hprod, h1, hlt, hk21]
    have h6t : 17 * k - 5 ≤ 6 * t := by
      by_contra hlt; push Not at hlt
      have h1 : 3 * (s - k) * (t - k) ≤ 3 * (2 * k + 1) * (t - k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      zify [hk21, show k ≤ t by omega, show 5 ≤ 17 * k by omega] at hprod h1 hlt
      nlinarith only [hprod, h1, hlt, hk21]
    have hd2 : dact ≤ 2 := by rcases hd_ok with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    set m := 8 * k + 1 - (s + t)
    set ub := t - 2 * k
    have hm_ge : 2 * k - 1 ≤ m := by omega
    have h6m_le : 6 * m ≤ 14 * k + 16 := by omega
    have h6ub : 5 * k - 5 ≤ 6 * ub := by omega
    dsimp only [thm31TupleOkB]
    split_ifs with hc1 hc2
    · -- Case 1a (`v1 >= k + 2`)
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · -- Case 1b (`v1 = k + 1`)
      have hv1_eq : v1 = k + 1 := by simpa using hc2
      simp only [Bool.and_eq_true, decide_eq_true_eq, hopCheckB, beq_iff_eq]
      rw [if_neg (by omega)]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have h6v2 : 11 * k - 23 ≤ 6 * v2 := by omega
      have hquad : v2 + 2 + (k - 1) * k < (k - 1) * (v2 - 2 + 2) + k := by
        have hk21Z : (21 : ℤ) ≤ k := by exact_mod_cast hk21
        have hv2_lin : 11 * k ≤ 6 * v2 + 23 := by omega
        have hv2Z : (11 * k : ℤ) ≤ 6 * v2 + 23 := by exact_mod_cast hv2_lin
        have hk1 : 1 ≤ k := by omega
        have hv2_ge2 : 2 ≤ v2 := by omega
        zify [hk1, hv2_ge2]
        nlinarith only [hk21Z, hv2Z]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, hquad⟩⟩
    · -- Case 2 (`v1 <= k`)
      have hv1_le : v1 ≤ k := by simp only [beq_iff_eq] at hc2; omega
      have h6v1 : 5 * k - 17 ≤ 6 * v1 := by omega
      have h6v2 : 11 * k - 17 ≤ 6 * v2 := by omega
      set q := 2 * k + 1 - v2
      have h6q : 6 * q ≤ k + 23 := by omega
      set dr := v2 - (q + 1)
      have h6dr : 10 * k - 46 ≤ 6 * dr := by omega
      set mred := m - q + 1
      have h6mred : 11 * k - 23 ≤ 6 * mred := by omega
      have hk21Z : (21 : ℤ) ≤ k := by exact_mod_cast hk21
      have hv2_leZ : (v2 : ℤ) ≤ 2 * k := by exact_mod_cast hv2_le
      have hdrZ : 10 * (k : ℤ) - 46 ≤ 6 * (dr : ℤ) := by
        have : 10 * k ≤ 6 * dr + 46 := by omega
        have h' : (10 * k : ℤ) ≤ 6 * dr + 46 := by exact_mod_cast this
        linarith
      have hhop1 : hopCheckB k v2 dr = true := by
        dsimp only [hopCheckB]; rw [if_neg (by simp; omega)]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hk1 : 1 ≤ k := by omega
        zify [hk1]
        nlinarith only [hk21Z, hv2_leZ, hdrZ]
      have hhop2 : hopCheckB (k - 1) (v2 - 2) (dr - 2) = true := by
        dsimp only [hopCheckB]; rw [if_neg (by simp; omega)]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have h2v2 : 2 ≤ v2 := by omega
        have h2dr : 2 ≤ dr := by omega
        have hk1 : 1 ≤ k := by omega
        have hk11 : 1 ≤ k - 1 := by omega
        zify [hk1, hk11, h2v2, h2dr]
        nlinarith only [hk21Z, hv2_leZ, hdrZ]
      have hm1 : method1CheckB k v1 ub mred = true := by
        dsimp only [method1CheckB]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        set tot := v1 + ub
        have h6tk : 4 * k - 22 ≤ 6 * (tot - k) := by omega
        have htk_pos : 0 < tot - k := by omega
        have hdsat5 : (mred + (tot - k) - 1) / (tot - k) ≤ 5 := by
          rw [Nat.div_le_iff_le_mul_add_pred htk_pos]; omega
        have hdR4 : (mred - 1) / (tot - k) ≤ 4 := by
          rw [Nat.div_le_iff_le_mul_add_pred htk_pos]; omega
        have hdV3 : mred / (v1 - 1) ≤ 3 := by
          rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < v1 - 1)]; omega
        refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, hhop1⟩, Or.inl hhop2⟩, hm1⟩

private lemma hop_of_hopCheckB {nu w d : ℕ} (h : hopCheckB nu w d = true) :
    (nu = 2 ∧ w + 1 ≤ 2 * d) ∨
    (3 ≤ nu ∧ w + 2 ≤ 2 * d ∧ w + 2 + (nu - 1) * nu < (nu - 1) * (d + 2) + nu) := by
  dsimp only [hopCheckB] at h
  by_cases h2 : nu = 2
  · rw [if_pos (by simp [h2])] at h; exact Or.inl ⟨h2, by simpa using h⟩
  · rw [if_neg (by simp [h2])] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inr ⟨h.1.1, h.1.2, h.2⟩

/- ### Part 4: Main Proof of Theorem 3.1 (`thm31_main`) -/

set_option maxHeartbeats 1600000 in
theorem thm31_main :
    ∀ k : ℕ, 5 ≤ k →
      ∀ (R B G : SimpleGraph (Fin (8 * k + 1))) (S T : Finset (Fin (8 * k + 1))),
        (∀ u v, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v) →
        (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v)) →
        (∀ u v, ¬ (R.Adj u v ∧ G.Adj u v)) →
        (∀ u v, ¬ (B.Adj u v ∧ G.Adj u v)) →
        Disjoint S T →
        2 * k + 1 < S.card → S.card ≤ 3 * k + 1 →
        2 * k + 1 < T.card → T.card ≤ 3 * k + 1 →
        (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
        (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) →
        (∀ u, u ∉ S ∪ T → ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, G.Adj u x → G.Adj u y → x = y) →
        (8 * k + 1) * (8 * k) ≤ 6 * (S.card * T.card + k * (8 * k + 1 - (S.card + T.card))) →
        ∀ (d : ℕ) (V1 V2 : Finset (Fin (8 * k + 1))),
          ((d ≤ 1 ∧ (T.card ≤ S.card ∨ T.card ≤ 3 * k) ∧
            (k = 5 → S.card = 15 → T.card = 15 →
              ∃ Z : Finset (Fin (8 * k + 1)), 6 ≤ Z.card ∧
                ∀ u ∈ Z, u ∉ S ∪ T ∧ ∀ x ∈ S, ¬ G.Adj u x)) ∨
           (d ≤ 2 ∧ 13 ≤ k ∧ (T.card ≤ S.card ∨ (k = 13 ∧ S.card = 37 ∧ T.card = 39)))) →
          V1 ⊆ S → V2 ⊆ S → Disjoint V1 V2 →
          S.card ≤ V1.card + V2.card + d →
          V1.card ≤ 2 * k → V2.card ≤ 2 * k →
          (∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v) →
          (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v) →
          (∀ u ∈ V1, ∀ v ∈ V2, R.Adj u v) →
          cycleGraph (2 * k + 1) ⊑ R ∨ cycleGraph (2 * k + 1) ⊑ B := by
  intro k hk5 R B G S T hcov hdisjRB hdisjRG hdisjBG hdisjST
    hS_gt hS_le hT_gt hT_le hS_ind hT_ind hG_uniq hDens
    d V1_in V2_in hd_ok hV1_inS hV2_inS hdisj12_in hS_le_d hV1_in_le hV2_in_le
    hV1_inB hV2_inB hV12_inR
  by_contra hno
  have hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R) := fun h => hno (Or.inl h)
  have hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B) := fun h => hno (Or.inr h)
  -- WLOG `V1.card <= V2.card`!
  suffices hmain : ∀ (V1 V2 : Finset (Fin (8 * k + 1))),
      V1 ⊆ S → V2 ⊆ S → Disjoint V1 V2 →
      S.card ≤ V1.card + V2.card + d →
      V1.card ≤ V2.card → V2.card ≤ 2 * k →
      (∀ u ∈ V1, ∀ v ∈ V1, u ≠ v → B.Adj u v) →
      (∀ u ∈ V2, ∀ v ∈ V2, u ≠ v → B.Adj u v) →
      (∀ u ∈ V1, ∀ v ∈ V2, R.Adj u v) → False by
    by_cases hle : V1_in.card ≤ V2_in.card
    · exact hmain V1_in V2_in hV1_inS hV2_inS hdisj12_in hS_le_d hle hV2_in_le hV1_inB hV2_inB hV12_inR
    · exact hmain V2_in V1_in hV2_inS hV1_inS hdisj12_in.symm (by omega) (by omega) hV1_in_le
        hV2_inB hV1_inB (fun u hu v hv => (hV12_inR v hv u hu).symm)
  intro V1 V2 hV1S hV2S hdisj12 hS_d hv12 hv2_le hV1B hV2B hV12R
  let M : Finset (Fin (8 * k + 1)) := Finset.univ \ (S ∪ T)
  have hM_card : M.card = 8 * k + 1 - (S.card + T.card) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisjST]
  have hM_disjST : Disjoint (S ∪ T) M := Finset.disjoint_sdiff
  have hV12_le_S : V1.card + V2.card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint hdisj12]
    exact Finset.card_le_card (Finset.union_subset hV1S hV2S)
  set dact := S.card - (V1.card + V2.card)
  have hdact_le : dact ≤ d := by omega
  have hsum_eq : V1.card + V2.card = S.card - dact := by omega
  have hd_arith : (d ≤ 1 ∧ (T.card ≤ S.card ∨ T.card ≤ 3 * k)) ∨
      (d ≤ 2 ∧ 13 ≤ k ∧ (T.card ≤ S.card ∨ (k = 13 ∧ S.card = 37 ∧ T.card = 39))) := by
    rcases hd_ok with ⟨h1, h2, _⟩ | h; exact Or.inl ⟨h1, h2⟩; exact Or.inr h
  have harith := thm31_arith hk5 hS_gt hS_le hT_gt hT_le hDens hd_arith hdact_le hsum_eq hv12 hv2_le
  -- Every `x ∈ M` has `<= 1` `G`-neighbour in `S ∪ T` (hence in any subset of `S`!)
  have hG_deg1 : ∀ x ∈ M, ∀ A ⊆ S, (A.filter (G.Adj x)).card ≤ 1 := by
    intro x hx A hAS
    by_contra hgt; push Not at hgt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
    exact huv (hG_uniq x (Finset.mem_sdiff.mp hx).2 u (Finset.mem_union_left _ (hAS (Finset.mem_filter.mp hu).1))
      v (Finset.mem_union_left _ (hAS (Finset.mem_filter.mp hv).1))
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
  -- Helper: from `M0 ⊆ M` (`|M0| >= k`) with `0` `R`-edges to `V1` and Red `P_{2k-1}` on `R[M0, V2]`,
  -- extract `TB ⊆ T` (`|TB| >= T.card - 2*k`) with `<= 1` `R`-edge to `M0`!
  have hextract_TB : ∀ (M0 : Finset (Fin (8 * k + 1))), M0 ⊆ M → k ≤ M0.card →
      (∀ x ∈ M0, ∀ y ∈ M0, x ≠ y → ∃ l : List (Fin (8 * k + 1)),
        l.length = 2 * k - 1 ∧ l.Nodup ∧ (∀ v ∈ l, v ∈ M0 ∪ V2) ∧ l.IsChain R.Adj ∧
        ∃ hne : l ≠ [], l.head hne = x ∧ l.getLast hne = y) →
      ∃ TB : Finset (Fin (8 * k + 1)), TB ⊆ T ∧ T.card - 2 * k ≤ TB.card ∧
        ∀ u ∈ TB, (M0.filter (R.Adj u)).card ≤ 1 := by
    intro M0 hM0M hM0k hredP
    let TR := T.filter (fun u => 2 ≤ (M0.filter (R.Adj u)).card)
    let TB := T \ TR
    have hTR_B : ∀ u ∈ TR, ∀ v ∈ TR, u ≠ v → B.Adj u v := by
      intro u hu v hv huv
      have huT := (Finset.mem_filter.mp hu).1
      have hvT := (Finset.mem_filter.mp hv).1
      have huR := (Finset.mem_filter.mp hu).2
      have hvR := (Finset.mem_filter.mp hv).2
      rcases hcov u v huv with hRuv | hBuv | hGuv
      · -- Red edge `u v` in `TR` closes a Red `C_{2k+1}` with `x ∈ N_R(u) ∩ M0`, `y ∈ N_R(v) ∩ M0`!
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (M0.filter (R.Adj u)).card)
        have hxM0 := (Finset.mem_filter.mp hx).1
        have hux := (Finset.mem_filter.mp hx).2
        have her : 0 < ((M0.filter (R.Adj v)).erase x).card := by
          have := Finset.pred_card_le_card_erase (a := x) (s := M0.filter (R.Adj v)); omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp her
        have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
        have hyM0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).1
        have hvy := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2
        obtain ⟨l, hlen, hnd, hsub, hch, hne, hhd, hlast⟩ := hredP x hxM0 y hyM0 hxy
        have hu_not_l : u ∉ l := fun h => by
          rcases Finset.mem_union.mp (hsub u h) with h1 | h2
          · exact (Finset.mem_sdiff.mp (hM0M h1)).2 (Finset.mem_union_right _ huT)
          · exact Finset.disjoint_left.mp hdisjST (hV2S h2) huT
        have hv_not_l : v ∉ l := fun h => by
          rcases Finset.mem_union.mp (hsub v h) with h1 | h2
          · exact (Finset.mem_sdiff.mp (hM0M h1)).2 (Finset.mem_union_right _ hvT)
          · exact Finset.disjoint_left.mp hdisjST (hV2S h2) hvT
        let cyc := [v, u] ++ l
        have hcyc_nd : cyc.Nodup := List.nodup_append.mpr
          ⟨by simp [huv.symm], hnd, fun a ha b hb hab => by
            subst hab; rcases List.mem_cons.mp ha with rfl | h1
            · exact hv_not_l hb
            · rw [List.mem_singleton.mp h1] at hb; exact hu_not_l hb⟩
        have hcyc_ch : cyc.IsChain R.Adj := isChain_append_of_ne_nil
          (List.cons_ne_nil _ _) hne
          (List.IsChain.cons_cons hRuv.symm (List.IsChain.singleton u)) hch
          (by simp [hhd]; exact hux)
        exfalso; apply hnoR
        refine cycle_of_list (by omega) cyc (by simp [cyc, hlen]; omega) hcyc_nd hcyc_ch ?_
        rw [List.getLast_append_of_ne_nil _ hne, hlast, List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
        exact hvy.symm
      · exact hBuv
      · exact False.elim (hT_ind u huT v hvT hGuv)
    have hTR_le : TR.card ≤ 2 * k := clique_card_le (by omega) hnoB hTR_B
    refine ⟨TB, Finset.sdiff_subset, ?_, fun u hu => ?_⟩
    · dsimp only [TB]; rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; dsimp only [TR] at hTR_le; omega
    · have huT := (Finset.mem_sdiff.mp hu).1
      have hunot := (Finset.mem_sdiff.mp hu).2
      by_contra hgt; push Not at hgt
      exact hunot (Finset.mem_filter.mpr ⟨huT, hgt⟩)
  -- Helper: given `M0 ⊆ M` (`k <= |M0|`), `d_r`, and `hopCheckB k V2.card d_r = true` with `d_R(x, V2) >= d_r`,
  -- produce Red `P_{2k-1}` between any distinct `x, y ∈ M0`!
  have hred_paths_of_hop : ∀ (M0 : Finset (Fin (8 * k + 1))) (dr : ℕ), M0 ⊆ M → k ≤ M0.card →
      (∀ x ∈ M0, dr ≤ (V2.filter (R.Adj x)).card) →
      hopCheckB k V2.card dr = true →
      ∀ x ∈ M0, ∀ y ∈ M0, x ≠ y → ∃ l : List (Fin (8 * k + 1)),
        l.length = 2 * k - 1 ∧ l.Nodup ∧ (∀ v ∈ l, v ∈ M0 ∪ V2) ∧ l.IsChain R.Adj ∧
        ∃ hne : l ≠ [], l.head hne = x ∧ l.getLast hne = y := by
    intro M0 dr hM0M hM0k hdeg hhop x hx y hy hxy
    -- Pick a `k`-subset `X ⊆ M0` containing `x` and `y`!
    have hrem : k - 2 ≤ ((M0.erase x).erase y).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩), Finset.card_erase_of_mem hx]; omega
    obtain ⟨lrem, hlr_len, hlr_nd, hlr_sub⟩ := finset_choose_list ((M0.erase x).erase y) hrem
    let X : Finset (Fin (8 * k + 1)) := insert x (insert y lrem.toFinset)
    have hx_notl : x ∉ lrem.toFinset := fun h =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hlr_sub x (List.mem_toFinset.mp h)))).1 rfl
    have hy_notl : y ∉ lrem.toFinset := fun h =>
      (Finset.mem_erase.mp (hlr_sub y (List.mem_toFinset.mp h))).1 rfl
    have hX_card : X.card = k := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hx_notl]),
          Finset.card_insert_of_notMem hy_notl, List.toFinset_card_of_nodup hlr_nd, hlr_len]; omega
    have hX_sub : X ⊆ M0 := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact hx
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact hy
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hlr_sub z (List.mem_toFinset.mp hz2)))
    have hX_disj : Disjoint X V2 := Finset.disjoint_left.mpr (fun z hzX hzV =>
      (Finset.mem_sdiff.mp (hM0M (hX_sub hzX))).2 (Finset.mem_union_left _ (hV2S hzV)))
    obtain ⟨l, hlen, hnd, hsub, hch, hne, hhd, hlast⟩ := hop_path_list hX_disj
      (fun z hz => hdeg z (hX_sub hz)) (hX_card.symm ▸ hop_of_hopCheckB hhop)
      (Finset.mem_insert_self x _) (Finset.mem_insert_of_mem (Finset.mem_insert_self y _)) hxy
    exact ⟨l, by rw [hX_card] at hlen; exact hlen, hnd, fun v hv =>
      (Finset.mem_union.mp (hsub v hv)).elim (fun h => Finset.mem_union_left _ (hX_sub h))
        (fun h => Finset.mem_union_right _ h), hch, hne, hhd, hlast⟩
  -- Split into Case 1a (`k + 2 <= V1.card`), Case 1b (`V1.card = k + 1`), Case 2 (`V1.card <= k`)!
  dsimp only [thm31TupleOkB] at harith
  by_cases hC1a : k + 2 ≤ V1.card
  · -- Case 1a (`k + 2 <= V1.card <= V2.card <= 2*k`)
    rw [if_pos hC1a] at harith
    simp only [Bool.and_eq_true, decide_eq_true_eq] at harith
    -- No vertex `x ∈ M` can have Red neighbours in both `V1` and `V2` (else Red `C_{2k+1}` by `bip_triangle_cycle`)!
    have hno_bothR : ∀ x ∈ M, ¬ ((∃ u ∈ V1, R.Adj x u) ∧ (∃ v ∈ V2, R.Adj x v)) := by
      rintro x hx ⟨⟨u, hu, hxu⟩, ⟨v, hv, hxv⟩⟩
      have hx1 : x ∉ V1 := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ (hV1S h))
      have hx2 : x ∉ V2 := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ (hV2S h))
      exact hnoR (bip_triangle_cycle (by omega) hdisj12 hV12R hx1 hx2 hu hv hxu hxv (by omega) (by omega))
    -- Claim A: `BadB := {x ∈ M : d_B(x, V1) >= 2 ∧ d_B(x, V2) >= 2}` has `|BadB| <= 1`!
    let BadB := M.filter (fun x => 2 ≤ (V1.filter (B.Adj x)).card ∧ 2 ≤ (V2.filter (B.Adj x)).card)
    have hBadB_le : BadB.card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨z1, hz1, z2, hz2, hz12⟩ := exists_two_mem (by omega : 2 ≤ BadB.card)
      have hz1M := (Finset.mem_filter.mp hz1).1
      have hz2M := (Finset.mem_filter.mp hz2).1
      exact hnoB (two_clique_join_two_bridges (by omega) hdisj12 hV1B hV2B hz12
        (fun h => (Finset.mem_sdiff.mp hz1M).2 (Finset.mem_union_left _ (hV1S h)))
        (fun h => (Finset.mem_sdiff.mp hz1M).2 (Finset.mem_union_left _ (hV2S h)))
        (fun h => (Finset.mem_sdiff.mp hz2M).2 (Finset.mem_union_left _ (hV1S h)))
        (fun h => (Finset.mem_sdiff.mp hz2M).2 (Finset.mem_union_left _ (hV2S h)))
        (Finset.mem_filter.mp hz1).2.1 (Finset.mem_filter.mp hz1).2.2
        (Finset.mem_filter.mp hz2).2.1 (Finset.mem_filter.mp hz2).2.2 (by omega))
    -- Every `x ∈ M` has `0` Red edges to `V2` (in `M1`) OR `0` Red edges to `V1` (in `M2`)!
    -- Even better: for Case 1a we don't even need `BadB` (`M` itself splits into `M1 ∪ M2`, and even on `M`
    -- `d_B(x, V2) >= V2.card - 1 >= q2 + 1` for `x ∈ M1`, `d_B(x, V1) >= V1.card - 1 >= q1 + 1` for `x ∈ M2`!!)!
    let M1 := M.filter (fun x => ∀ v ∈ V2, ¬ R.Adj x v)
    let M2 := M.filter (fun x => ∀ u ∈ V1, ¬ R.Adj x u)
    have hM_cov : M ⊆ M1 ∪ M2 := by
      intro x hx
      by_cases h2 : ∀ v ∈ V2, ¬ R.Adj x v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h2⟩)
      · push Not at h2
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, fun u hu hxu => hno_bothR x hx ⟨⟨u, hu, hxu⟩, h2⟩⟩)
    have hM1_lt : M1.card ≤ 2 * k + 1 - V2.card - 1 := by
      by_contra hge; push Not at hge
      apply hnoB
      refine clique_insert_cycle (X := M1) (by omega)
        (Finset.disjoint_left.mpr (fun x hx hv => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 (Finset.mem_union_left _ (hV2S hv))))
        hV2B hv2_le (by omega) (by omega) (fun x hx => ?_)
      have hxM := (Finset.mem_filter.mp hx).1
      have hnoRx := (Finset.mem_filter.mp hx).2
      have hsub : V2 ⊆ V2.filter (B.Adj x) ∪ V2.filter (G.Adj x) := by
        intro v hv
        have hne : x ≠ v := fun h => (Finset.mem_sdiff.mp hxM).2 (Finset.mem_union_left _ (hV2S (h ▸ hv)))
        rcases hcov x v hne with hR | hB | hG
        · exact False.elim (hnoRx v hv hR)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hB⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hG⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := hG_deg1 x hxM V2 hV2S
      omega
    have hM2_lt : M2.card ≤ 2 * k + 1 - V1.card - 1 := by
      by_contra hge; push Not at hge
      apply hnoB
      refine clique_insert_cycle (X := M2) (by omega)
        (Finset.disjoint_left.mpr (fun x hx hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 (Finset.mem_union_left _ (hV1S hu))))
        hV1B (by omega) (by omega) (by omega) (fun x hx => ?_)
      have hxM := (Finset.mem_filter.mp hx).1
      have hnoRx := (Finset.mem_filter.mp hx).2
      have hsub : V1 ⊆ V1.filter (B.Adj x) ∪ V1.filter (G.Adj x) := by
        intro u hu
        have hne : x ≠ u := fun h => (Finset.mem_sdiff.mp hxM).2 (Finset.mem_union_left _ (hV1S (h ▸ hu)))
        rcases hcov x u hne with hR | hB | hG
        · exact False.elim (hnoRx u hu hR)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hB⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hG⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := hG_deg1 x hxM V1 hV1S
      omega
    have hM_le := (Finset.card_le_card hM_cov).trans (Finset.card_union_le _ _)
    rw [hM_card] at hM_le
    omega
  · by_cases hC1b : V1.card = k + 1
    · -- Case 1b (`V1.card = k + 1`)
      rw [if_neg hC1a, if_pos (by simp [hC1b])] at harith
      simp only [Bool.and_eq_true, decide_eq_true_eq] at harith
      have hno_bothR : ∀ x ∈ M, ¬ ((∃ u ∈ V1, R.Adj x u) ∧ (∃ v ∈ V2, R.Adj x v)) := by
        rintro x hx ⟨⟨u, hu, hxu⟩, ⟨v, hv, hxv⟩⟩
        have hx1 : x ∉ V1 := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ (hV1S h))
        have hx2 : x ∉ V2 := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ (hV2S h))
        exact hnoR (bip_triangle_cycle (by omega) hdisj12 hV12R hx1 hx2 hu hv hxu hxv (by omega) (by omega))
      let BadB := M.filter (fun x => 2 ≤ (V1.filter (B.Adj x)).card ∧ 2 ≤ (V2.filter (B.Adj x)).card)
      have hBadB_le : BadB.card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨z1, hz1, z2, hz2, hz12⟩ := exists_two_mem (by omega : 2 ≤ BadB.card)
        have hz1M := (Finset.mem_filter.mp hz1).1
        have hz2M := (Finset.mem_filter.mp hz2).1
        exact hnoB (two_clique_join_two_bridges (by omega) hdisj12 hV1B hV2B hz12
          (fun h => (Finset.mem_sdiff.mp hz1M).2 (Finset.mem_union_left _ (hV1S h)))
          (fun h => (Finset.mem_sdiff.mp hz1M).2 (Finset.mem_union_left _ (hV2S h)))
          (fun h => (Finset.mem_sdiff.mp hz2M).2 (Finset.mem_union_left _ (hV1S h)))
          (fun h => (Finset.mem_sdiff.mp hz2M).2 (Finset.mem_union_left _ (hV2S h)))
          (Finset.mem_filter.mp hz1).2.1 (Finset.mem_filter.mp hz1).2.2
          (Finset.mem_filter.mp hz2).2.1 (Finset.mem_filter.mp hz2).2.2 (by omega))
      let Mclean := M \ BadB
      let M1 := Mclean.filter (fun x => ∀ v ∈ V2, ¬ R.Adj x v)
      let M2 := Mclean.filter (fun x => ∀ u ∈ V1, ¬ R.Adj x u)
      have hM1_lt : M1.card ≤ 2 * k + 1 - V2.card - 1 := by
        by_contra hge; push Not at hge
        apply hnoB
        refine clique_insert_cycle (X := M1) (by omega)
          (Finset.disjoint_left.mpr (fun x hx hv =>
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1).2 (Finset.mem_union_left _ (hV2S hv))))
          hV2B hv2_le (by omega) (by omega) (fun x hx => ?_)
        have hxM := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
        have hnoRx := (Finset.mem_filter.mp hx).2
        have hsub : V2 ⊆ V2.filter (B.Adj x) ∪ V2.filter (G.Adj x) := by
          intro v hv
          have hne : x ≠ v := fun h => (Finset.mem_sdiff.mp hxM).2 (Finset.mem_union_left _ (hV2S (h ▸ hv)))
          rcases hcov x v hne with hR | hB | hG
          · exact False.elim (hnoRx v hv hR)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hB⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hG⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := hG_deg1 x hxM V2 hV2S
        omega
      have hM2_ge : M.card - (2 * k + 1 - V2.card) ≤ M2.card := by
        have hsub : Mclean ⊆ M1 ∪ M2 := by
          intro x hx
          have hxM := (Finset.mem_sdiff.mp hx).1
          by_cases h2 : ∀ v ∈ V2, ¬ R.Adj x v
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h2⟩)
          · push Not at h2
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, fun u hu hxu => hno_bothR x hxM ⟨⟨u, hu, hxu⟩, h2⟩⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 : Mclean.card = M.card - BadB.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
        omega
      have hM2_sub : M2 ⊆ M := (Finset.filter_subset _ _).trans Finset.sdiff_subset
      have hM2_k : k ≤ M2.card := by rw [hM_card] at hM2_ge; omega
      have hM2_Rdeg : ∀ x ∈ M2, V2.card - 2 ≤ (V2.filter (R.Adj x)).card := by
        intro x hx
        have hxcl := (Finset.mem_filter.mp hx).1
        have hxM := (Finset.mem_sdiff.mp hxcl).1
        have hxnotBad := (Finset.mem_sdiff.mp hxcl).2
        have hnoRV1 := (Finset.mem_filter.mp hx).2
        have hBV1 : 2 ≤ (V1.filter (B.Adj x)).card := by
          have hsub : V1 ⊆ V1.filter (B.Adj x) ∪ V1.filter (G.Adj x) := by
            intro u hu
            have hne : x ≠ u := fun h => (Finset.mem_sdiff.mp hxM).2 (Finset.mem_union_left _ (hV1S (h ▸ hu)))
            rcases hcov x u hne with hR | hB | hG
            · exact False.elim (hnoRV1 u hu hR)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hB⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hG⟩)
          have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have h2 := hG_deg1 x hxM V1 hV1S
          omega
        have hBV2 : (V2.filter (B.Adj x)).card ≤ 1 := by
          by_contra hgt; push Not at hgt
          exact hxnotBad (Finset.mem_filter.mpr ⟨hxM, hBV1, hgt⟩)
        have hsub : V2 ⊆ V2.filter (R.Adj x) ∪ V2.filter (B.Adj x) ∪ V2.filter (G.Adj x) := by
          intro v hv
          have hne : x ≠ v := fun h => (Finset.mem_sdiff.mp hxM).2 (Finset.mem_union_left _ (hV2S (h ▸ hv)))
          rcases hcov x v hne with hR | hB | hG
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hR⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hB⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hG⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_union_le (V2.filter (R.Adj x)) (V2.filter (B.Adj x))
        have h3 := hG_deg1 x hxM V2 hV2S
        omega
      obtain ⟨TB, hTBT, hTB_ge, hTB_R1⟩ := hextract_TB M2 hM2_sub hM2_k
        (hred_paths_of_hop M2 (V2.card - 2) hM2_sub hM2_k hM2_Rdeg harith.2)
      exact hnoB (step_2_3_hall hk5 (hdisjST.mono hV1S hTBT)
        (hM_disjST.mono (Finset.union_subset (hV1S.trans Finset.subset_union_left) (hTBT.trans Finset.subset_union_right)) hM2_sub)
        hcov hC1b (by omega) hM2_k hV1B
        (fun v hv x hx hR => (Finset.mem_filter.mp hx).2 v hv hR.symm)
        hTB_R1 (fun x hx u hu v hv => hG_uniq x (Finset.mem_sdiff.mp (hM2_sub hx)).2 u
          ((Finset.union_subset (hV1S.trans Finset.subset_union_left) (hTBT.trans Finset.subset_union_right)) hu)
          v ((Finset.union_subset (hV1S.trans Finset.subset_union_left) (hTBT.trans Finset.subset_union_right)) hv)))
    · -- Case 2 (`V1.card <= k`)
      rw [if_neg hC1a, if_neg (by simp [hC1b])] at harith
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at harith
      have ⟨⟨⟨⟨⟨⟨hV1_ge2, hV2_ge3⟩, hq_le_V2⟩, hmred_ge⟩, hhop_k⟩, hhop_k1⟩, hm1_ok⟩ := harith
      set q := 2 * k + 1 - V2.card
      let Mblue := M.filter (fun x => q + 1 ≤ (V2.filter (B.Adj x)).card)
      let Mred := M \ Mblue
      -- Step 2.1: `Mblue.card <= q - 1` by Sharp Clique-Insertion Lemma (`theta = q + 1`)!
      have hMblue_le : Mblue.card ≤ q - 1 := by
        by_contra hge; push Not at hge
        exact hnoB (clique_insert_cycle (X := Mblue) (by omega)
          (Finset.disjoint_left.mpr (fun x hx hv => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 (Finset.mem_union_left _ (hV2S hv))))
          hV2B hv2_le hV2_ge3 (by omega) (fun x hx => (Finset.mem_filter.mp hx).2))
      have hMred_sub : Mred ⊆ M := Finset.sdiff_subset
      have hMred_ge : M.card - q + 1 ≤ Mred.card := by
        dsimp only [Mred]; rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; dsimp only [Mblue] at hMblue_le; omega
      have hMred_k : k ≤ Mred.card := by rw [hM_card] at hMred_ge; omega
      have hMred_Rdeg : ∀ x ∈ Mred, V2.card - (q + 1) ≤ (V2.filter (R.Adj x)).card := by
        intro x hx
        have hxM := (Finset.mem_sdiff.mp hx).1
        have hB_le : (V2.filter (B.Adj x)).card ≤ q := by
          by_contra hgt; push Not at hgt
          exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxM, hgt⟩)
        have hsub : V2 ⊆ V2.filter (R.Adj x) ∪ V2.filter (B.Adj x) ∪ V2.filter (G.Adj x) := by
          intro v hv
          have hne : x ≠ v := fun h => (Finset.mem_sdiff.mp hxM).2 (Finset.mem_union_left _ (hV2S (h ▸ hv)))
          rcases hcov x v hne with hR | hB | hG
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hR⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hB⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hG⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_union_le (V2.filter (R.Adj x)) (V2.filter (B.Adj x))
        have h3 := hG_deg1 x hxM V2 hV2S
        omega
      -- Step 2.2: No `x0 ∈ Mred` has a Red neighbour `v1 ∈ V1`!
      have hMred_noR_V1 : ∀ v ∈ V1, ∀ x ∈ Mred, ¬ R.Adj v x := by
        intro v1 hv1 x0 hx0 hRv1x0
        -- Choose `(Ypool, dr_pool)` so `Ypool ⊆ Mred.erase x0`, `k - 1 <= Ypool.card`,
        -- and `hopCheckB (k - 1) (V2.card - 2) (dr_pool - 2) = true`!
        have hex_pool : ∃ (Ypool : Finset (Fin (8 * k + 1))) (drp : ℕ),
            Ypool ⊆ Mred.erase x0 ∧ k - 1 ≤ Ypool.card ∧
            (∀ y ∈ Ypool, drp ≤ (V2.filter (R.Adj y)).card) ∧
            hopCheckB (k - 1) (V2.card - 2) (drp - 2) = true := by
          rcases hhop_k1 with hstd | ⟨⟨⟨hk5eq, hS15⟩, hT15⟩, hhop0⟩
          · exact ⟨Mred.erase x0, V2.card - (q + 1), Finset.Subset.refl _,
              by rw [Finset.card_erase_of_mem hx0]; omega,
              fun y hy => hMred_Rdeg y (Finset.mem_of_mem_erase hy), hstd⟩
          · -- Special `k = 5, s = 15, t = 15`: use `Z ∩ Mred` (`>= 6 - (q - 1) = 5` vertices with 0 `G`-edges to `S`!)
            rcases hd_ok with ⟨_, _, hZ_ex⟩ | ⟨_, hk13, _⟩
            · obtain ⟨Z, hZ6, hZprop⟩ := hZ_ex hk5eq hS15 hT15
              have hZM : Z ⊆ M := fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (hZprop z hz).1⟩
              let ZMred := Z ∩ Mred
              have hZM_ge : 5 ≤ ZMred.card := by
                have hsub : Z ⊆ ZMred ∪ Mblue := by
                  intro z hz; by_cases h : z ∈ Mblue
                  · exact Finset.mem_union_right _ h
                  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, Finset.mem_sdiff.mpr ⟨hZM hz, h⟩⟩)
                have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
                have hq_le2 : q ≤ 2 := by omega
                omega
              refine ⟨ZMred.erase x0, V2.card - q,
                Finset.erase_subset_erase x0 Finset.inter_subset_right,
                by have := Finset.pred_card_le_card_erase (a := x0) (s := ZMred); omega,
                fun y hy => ?_, hhop0⟩
              have hyZ := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hy)).1
              have hyMr := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hy)).2
              have hB_le : (V2.filter (B.Adj y)).card ≤ q := by
                by_contra hgt; push Not at hgt
                exact (Finset.mem_sdiff.mp hyMr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hyMr).1, hgt⟩)
              have hsub : V2 ⊆ V2.filter (R.Adj y) ∪ V2.filter (B.Adj y) := by
                intro w hw
                have hne : y ≠ w := fun h => (hZprop y hyZ).1 (Finset.mem_union_left _ (hV2S (h ▸ hw)))
                rcases hcov y w hne with hR | hB | hG
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hR⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hB⟩)
                · exact False.elim ((hZprop y hyZ).2 w (hV2S hw) hG)
              have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              omega
            · omega
        obtain ⟨Ypool, drp, hYp_sub, hYp_ge, hYp_deg, hYp_hop⟩ := hex_pool
        -- Pick `k - 1` vertices `Y ⊆ Ypool`, pick distinct `y1, y2 ∈ Y`!
        obtain ⟨lY, hlY_len, hlY_nd, hlY_sub⟩ := finset_choose_list Ypool hYp_ge
        let Y : Finset (Fin (8 * k + 1)) := lY.toFinset
        have hY_card : Y.card = k - 1 := by rw [List.toFinset_card_of_nodup hlY_nd, hlY_len]
        have hY_sub : Y ⊆ Ypool := fun z hz => hlY_sub z (List.mem_toFinset.mp hz)
        obtain ⟨y1, hy1, y2, hy2, hy12⟩ := exists_two_mem (by omega : 2 ≤ Y.card)
        -- Pick `wk ∈ N_R(x0) ∩ N_R(y2) ∩ V2` (using `2 * dr - V2.card >= 2` from `hhop_k`!)
        have hcommon_k : 2 ≤ (V2.filter (R.Adj x0) ∩ V2.filter (R.Adj y2)).card := by
          have h1 := hMred_Rdeg x0 hx0
          have h2 := hMred_Rdeg y2 (Finset.mem_of_mem_erase (hYp_sub (hY_sub hy2)))
          have hu := Finset.card_union_add_card_inter (V2.filter (R.Adj x0)) (V2.filter (R.Adj y2))
          have hsub : V2.filter (R.Adj x0) ∪ V2.filter (R.Adj y2) ⊆ V2 :=
            Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hle := Finset.card_le_card hsub
          have h2d := hop_of_hopCheckB hhop_k
          rcases h2d with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
        obtain ⟨wk, hwk⟩ := Finset.card_pos.mp (by omega : 0 < (V2.filter (R.Adj x0) ∩ V2.filter (R.Adj y2)).card)
        have hwkV2 : wk ∈ V2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hwk).1).1
        have hR_x0_wk : R.Adj x0 wk := (Finset.mem_filter.mp (Finset.mem_inter.mp hwk).1).2
        have hR_y2_wk : R.Adj y2 wk := (Finset.mem_filter.mp (Finset.mem_inter.mp hwk).2).2
        -- Pick `w1 ∈ (N_R(y1) ∩ V2).erase wk`!
        have hw1_pos : 0 < ((V2.filter (R.Adj y1)).erase wk).card := by
          have h1 := hMred_Rdeg y1 (Finset.mem_of_mem_erase (hYp_sub (hY_sub hy1)))
          have h2 := Finset.pred_card_le_card_erase (a := wk) (s := V2.filter (R.Adj y1))
          have h2d := hop_of_hopCheckB hhop_k
          rcases h2d with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
        obtain ⟨w1, hw1⟩ := Finset.card_pos.mp hw1_pos
        have hw1k : w1 ≠ wk := (Finset.mem_erase.mp hw1).1
        have hw1V2 : w1 ∈ V2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw1)).1
        have hR_y1_w1 : R.Adj y1 w1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw1)).2
        -- Connect `y1` to `y2` in `R[Y, V2 \ {w1, wk}]` by a path of length `2 * (k - 1) - 1`!
        let V2' := (V2.erase wk).erase w1
        have hV2'_card : V2'.card = V2.card - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw1k, hw1V2⟩), Finset.card_erase_of_mem hwkV2]; omega
        have hY_disj : Disjoint Y V2' := Finset.disjoint_left.mpr (fun z hzY hzV =>
          (Finset.mem_sdiff.mp (hMred_sub (Finset.mem_of_mem_erase (hYp_sub (hY_sub hzY))))).2
            (Finset.mem_union_left _ (hV2S (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzV)))))
        have hY_deg' : ∀ y ∈ Y, drp - 2 ≤ (V2'.filter (R.Adj y)).card := by
          intro y hy
          have h1 := hYp_deg y (hY_sub hy)
          have hsub : V2.filter (R.Adj y) ⊆ V2'.filter (R.Adj y) ∪ {w1, wk} := by
            intro w hw
            by_cases h1w : w = w1
            · exact Finset.mem_union_right _ (h1w ▸ Finset.mem_insert_self _ _)
            · by_cases h2w : w = wk
              · exact Finset.mem_union_right _ (h2w ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1w,
                  Finset.mem_erase.mpr ⟨h2w, (Finset.mem_filter.mp hw).1⟩⟩, (Finset.mem_filter.mp hw).2⟩)
          have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have h3 : ({w1, wk} : Finset _).card = 2 := Finset.card_pair hw1k
          omega
        obtain ⟨l, hlen, hnd, hsub, hch, hne, hhd, hlast⟩ := hop_path_list hY_disj hY_deg'
          (by rw [hY_card, hV2'_card]; exact hop_of_hopCheckB hYp_hop) hy1 hy2 hy12
        -- Close `l` with `[wk, x0, v1, w1]` into a Red `C_{2k+1}`!
        let tail := [wk, x0, v1, w1]
        have htail_nd : tail.Nodup := by
          have hx0_V2 : x0 ∉ V2 := fun h => (Finset.mem_sdiff.mp (hMred_sub hx0)).2 (Finset.mem_union_left _ (hV2S h))
          have hx0_V1 : x0 ∉ V1 := fun h => (Finset.mem_sdiff.mp (hMred_sub hx0)).2 (Finset.mem_union_left _ (hV1S h))
          have hv1_V2 : v1 ∉ V2 := fun h => Finset.disjoint_left.mp hdisj12 hv1 h
          simp only [tail, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          exact ⟨⟨fun h => hx0_V2 (h ▸ hwkV2), fun h => hv1_V2 (h ▸ hwkV2), hw1k.symm⟩,
            ⟨fun h => hx0_V1 (h ▸ hv1), fun h => hx0_V2 (h ▸ hw1V2)⟩, fun h => hv1_V2 (h ▸ hw1V2)⟩
        have htail_disj : ∀ a ∈ l, ∀ b ∈ tail, a ≠ b := by
          intro a ha b hb hab; subst hab
          have haYV : a ∈ Y ∪ V2' := hsub a ha
          simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl
          · rcases Finset.mem_union.mp haYV with h1 | h2
            · exact (Finset.mem_sdiff.mp (hMred_sub (Finset.mem_of_mem_erase (hYp_sub (hY_sub h1))))).2
                (Finset.mem_union_left _ (hV2S hwkV2))
            · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h2)).1 rfl
          · rcases Finset.mem_union.mp haYV with h1 | h2
            · exact (Finset.mem_erase.mp (hYp_sub (hY_sub h1))).1 rfl
            · exact (Finset.mem_sdiff.mp (hMred_sub hx0)).2
                (Finset.mem_union_left _ (hV2S (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2))))
          · rcases Finset.mem_union.mp haYV with h1 | h2
            · exact (Finset.mem_sdiff.mp (hMred_sub (Finset.mem_of_mem_erase (hYp_sub (hY_sub h1))))).2
                (Finset.mem_union_left _ (hV1S hv1))
            · exact Finset.disjoint_left.mp hdisj12 hv1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2))
          · rcases Finset.mem_union.mp haYV with h1 | h2
            · exact (Finset.mem_sdiff.mp (hMred_sub (Finset.mem_of_mem_erase (hYp_sub (hY_sub h1))))).2
                (Finset.mem_union_left _ (hV2S hw1V2))
            · exact (Finset.mem_erase.mp h2).1 rfl
        have htail_ch : tail.IsChain R.Adj :=
          List.IsChain.cons_cons hR_x0_wk.symm
            (List.IsChain.cons_cons hRv1x0.symm
              (List.IsChain.cons_cons (hV12R v1 hv1 w1 hw1V2) (List.IsChain.singleton w1)))
        let cyc := l ++ tail
        apply hnoR
        refine cycle_of_list (by omega) cyc (by simp [cyc, hlen, hY_card, tail]; omega)
          (List.nodup_append.mpr ⟨hnd, htail_nd, htail_disj⟩)
          (isChain_append_of_ne_nil hne (List.cons_ne_nil _ _) hch htail_ch (by rw [hlast]; exact hR_y2_wk))
          ?_
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.head_append_of_ne_nil hne, hhd]
        simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
        exact hR_y1_w1.symm
      -- Step 2.3 (Method 1): extract `TB ⊆ T` and apply `step_2_3_method1`!
      obtain ⟨TB, hTBT, hTB_ge, hTB_R1⟩ := hextract_TB Mred hMred_sub hMred_k
        (hred_paths_of_hop Mred (V2.card - (q + 1)) hMred_sub hMred_k hMred_Rdeg hhop_k)
      -- Transfer Method 1 arithmetic from `mred_min = M.card - q + 1, ub_min = T.card - 2*k` to `Mred.card, TB.card`!
      dsimp only [method1CheckB] at hm1_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm1_ok
      have ⟨⟨⟨⟨⟨htot_m, _⟩, _⟩, hsat_m⟩, hns1_m⟩, hns2_m⟩ := hm1_ok
      rw [← hM_card] at hsat_m hns1_m hns2_m
      -- Monotonicity of Method 1 in `m0` (`mred_min <= Mred.card`) and `tot` (`tot_min <= V1.card + TB.card`)!
      -- Wait: if `Mred.card > mred_min`, just shrink `Mred` to an exact subset `M0 ⊆ Mred` of size `mred_min`,
      -- and shrink `TB` to an exact subset `TB0 ⊆ TB` of size `T.card - 2*k`!! ZERO monotonicity algebra needed!!
      obtain ⟨lM0, hlM0_len, hlM0_nd, hlM0_sub⟩ := finset_choose_list Mred hMred_ge
      obtain ⟨lTB0, hlTB0_len, hlTB0_nd, hlTB0_sub⟩ := finset_choose_list TB hTB_ge
      let M0 := lM0.toFinset
      let TB0 := lTB0.toFinset
      have hM0_card : M0.card = M.card - q + 1 := by rw [List.toFinset_card_of_nodup hlM0_nd, hlM0_len]
      have hTB0_card : TB0.card = T.card - 2 * k := by rw [List.toFinset_card_of_nodup hlTB0_nd, hlTB0_len]
      have hM0_sub : M0 ⊆ Mred := fun z hz => hlM0_sub z (List.mem_toFinset.mp hz)
      have hTB0_sub : TB0 ⊆ TB := fun z hz => hlTB0_sub z (List.mem_toFinset.mp hz)
      exact hnoB (step_2_3_method1 hk5 (hdisjST.mono hV1S (hTB0_sub.trans hTBT))
        (hM_disjST.mono (Finset.union_subset (hV1S.trans Finset.subset_union_left)
          ((hTB0_sub.trans hTBT).trans Finset.subset_union_right)) (hM0_sub.trans hMred_sub))
        hcov hV1_ge2 (by omega)
        (by rw [hTB0_card]; omega) (by rw [hM0_card, hM_card]; omega)
        hV1B (fun v hv x hx => hMred_noR_V1 v hv x (hM0_sub hx))
        (fun u hu => (Finset.card_le_card (Finset.filter_subset_filter _ hM0_sub)).trans (hTB_R1 u (hTB0_sub hu)))
        (fun x hx u hu v hv => hG_uniq x (Finset.mem_sdiff.mp (hMred_sub (hM0_sub hx))).2 u
          ((Finset.union_subset (hV1S.trans Finset.subset_union_left) ((hTB0_sub.trans hTBT).trans Finset.subset_union_right)) hu)
          v ((Finset.union_subset (hV1S.trans Finset.subset_union_left) ((hTB0_sub.trans hTBT).trans Finset.subset_union_right)) hv))
        (by rw [hM0_card, hTB0_card]; exact hsat_m)
        (by rw [hM0_card, hTB0_card]; exact hns1_m)
        (by rw [hM0_card, hTB0_card]; exact hns2_m))

end Thm2Thm31

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 :=
  Thm2Thm31.thm31_main
