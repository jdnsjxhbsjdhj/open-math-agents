import OMAStatements.S_mo_510849
import Mathlib

open scoped unitInterval

namespace OMA.P_mo_510849

open OMA.S_mo_510849 MeasureTheory

lemma stabMat_ext {R : Type} [Ring R] {M P : StabMat R}
    (h : ∀ i j, M.entry i j = P.entry i j) : M = P := by
  cases M; cases P; simp only [StabMat.mk.injEq]; ext i j; exact h i j

lemma stabMat_one_entry {R : Type} [Ring R] (i j : ℕ) :
    (1 : StabMat R).entry i j = if i = j then 1 else 0 := rfl

lemma stabMat_mul_eq_sum {R : Type} [Ring R] (M P : StabMat R) (L i j : ℕ)
    (hM : ∀ a b, (L ≤ a ∨ L ≤ b) → M.entry a b = if a = b then 1 else 0) (hi : i < L) :
    (M * P).entry i j = ∑ k ∈ Finset.range L, M.entry i k * P.entry k j := by
  change ∑ᶠ k : ℕ, M.entry i k * P.entry k j = _
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  have hLk : L ≤ k := le_of_not_gt hge
  have hik : i ≠ k := ne_of_lt (lt_of_lt_of_le hi hLk)
  exact hk (by dsimp only; rw [hM i k (Or.inr hLk), if_neg hik, zero_mul])

def embedMat {R : Type} [Ring R] {N : ℕ} (M : Matrix (Fin N) (Fin N) R) : StabMat R where
  entry i j :=
    if h : i < N ∧ j < N then M ⟨i, h.1⟩ ⟨j, h.2⟩
    else if i = j then 1 else 0
  isId_outside := ⟨N, fun i j hij => by
    have hnot : ¬ (i < N ∧ j < N) := by
      rintro ⟨hi, hj⟩; rcases hij with h | h <;> omega
    simp [hnot]⟩

lemma embedMat_one {R : Type} [Ring R] (N : ℕ) :
    embedMat (1 : Matrix (Fin N) (Fin N) R) = 1 := by
  refine stabMat_ext fun i j => ?_
  dsimp only [embedMat, stabMat_one_entry]
  split_ifs with h1 h2
  · subst h2; exact @Matrix.one_apply_eq (Fin N) R _ _ _ ⟨i, h1.1⟩
  · exact if_neg (fun he => h2 (congrArg Fin.val he))
  · rfl
  · rfl

lemma embedMat_mul {R : Type} [Ring R] {N : ℕ} (A B : Matrix (Fin N) (Fin N) R) :
    embedMat (A * B) = embedMat A * embedMat B := by
  refine stabMat_ext fun i j => ?_
  let L := max N (max i j) + 1
  have hNL : N ≤ L := le_trans (le_max_left _ _) (Nat.le_succ _)
  have hiL : i < L := Nat.lt_succ_of_le (le_trans (le_max_left i j) (le_max_right _ _))
  have hjL : j < L := Nat.lt_succ_of_le (le_trans (le_max_right i j) (le_max_right _ _))
  have hAout : ∀ a b, (L ≤ a ∨ L ≤ b) → (embedMat A).entry a b = if a = b then 1 else 0 := by
    intro a b hab; dsimp only [embedMat]
    exact dif_neg (by rintro ⟨_, _⟩; rcases hab with _ | _ <;> omega)
  rw [stabMat_mul_eq_sum _ _ L i j hAout hiL]
  by_cases hij : i < N ∧ j < N
  · have hsp : ∑ k ∈ Finset.range L, (embedMat A).entry i k * (embedMat B).entry k j =
        ∑ k ∈ Finset.range N, (embedMat A).entry i k * (embedMat B).entry k j := by
      refine (Finset.sum_subset (Finset.range_mono hNL) fun k _ hk => ?_).symm
      have hNk : N ≤ k := le_of_not_gt (mt Finset.mem_range.mpr hk)
      have hnot : ¬ (i < N ∧ k < N) := fun h => by omega
      have hik : i ≠ k := by omega
      simp [embedMat, hnot, hik]
    rw [hsp]
    simp only [embedMat, dif_pos hij, Matrix.mul_apply]
    symm
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => (if h : i < N ∧ k < N then A ⟨i, h.1⟩ ⟨k, h.2⟩ else if i = k then 1 else 0) *
        (if h : k < N ∧ j < N then B ⟨k, h.1⟩ ⟨j, h.2⟩ else if k = j then 1 else 0))]
    exact Finset.sum_congr rfl fun k _ => by
      rw [dif_pos ⟨hij.1, k.2⟩, dif_pos ⟨k.2, hij.2⟩]
  · have hnot_ij : N ≤ i ∨ N ≤ j := by
      by_cases hi : i < N
      · exact Or.inr (le_of_not_gt fun hj => hij ⟨hi, hj⟩)
      · exact Or.inl (le_of_not_gt hi)
    simp only [embedMat, dif_neg hij]
    rcases hnot_ij with hi | hj
    · have h1 : ∀ k ∈ Finset.range L,
          (if h : i < N ∧ k < N then A ⟨i, h.1⟩ ⟨k, h.2⟩ else if i = k then 1 else 0) *
          (if h : k < N ∧ j < N then B ⟨k, h.1⟩ ⟨j, h.2⟩ else if k = j then 1 else 0) =
          if i = k then (if h : k < N ∧ j < N then B ⟨k, h.1⟩ ⟨j, h.2⟩
            else if k = j then 1 else 0) else 0 := by
        intro k _; have hni : ¬ (i < N ∧ k < N) := fun h => by omega
        rw [dif_neg hni]; split_ifs <;> simp
      symm; refine (Finset.sum_congr rfl h1).trans ?_
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hiL), dif_neg hij]
    · have h1 : ∀ k ∈ Finset.range L,
          (if h : i < N ∧ k < N then A ⟨i, h.1⟩ ⟨k, h.2⟩ else if i = k then 1 else 0) *
          (if h : k < N ∧ j < N then B ⟨k, h.1⟩ ⟨j, h.2⟩ else if k = j then 1 else 0) =
          if k = j then (if h : i < N ∧ k < N then A ⟨i, h.1⟩ ⟨k, h.2⟩
            else if i = k then 1 else 0) else 0 := by
        intro k _; have hnj : ¬ (k < N ∧ j < N) := fun h => by omega
        rw [dif_neg hnj]; split_ifs <;> simp
      symm; refine (Finset.sum_congr rfl h1).trans ?_
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hjL), dif_neg hij]

def mkStableGL {R : Type} [Ring R] {N : ℕ} (A B : Matrix (Fin N) (Fin N) R)
    (hAB : A * B = 1) (hBA : B * A = 1) : StableGL R where
  val := embedMat A
  inv := embedMat B
  val_inv := by rw [← embedMat_mul, hAB, embedMat_one]
  inv_val := by rw [← embedMat_mul, hBA, embedMat_one]

lemma stableGLMap_embedMat {R S : Type} [Ring R] [Ring S] (f : R →+* S) {N : ℕ}
    (A : Matrix (Fin N) (Fin N) R) :
    stabMatMap f (embedMat A) = embedMat (A.map f) := by
  refine stabMat_ext fun i j => ?_
  change f ((embedMat A).entry i j) = (embedMat (A.map f)).entry i j
  dsimp only [embedMat, Matrix.map_apply]
  split_ifs <;> simp

lemma stableGL_eq_mk {R : Type} [Ring R] (g : StableGL R) :
    ∃ (N : ℕ) (A B : Matrix (Fin N) (Fin N) R) (hAB : A * B = 1) (hBA : B * A = 1),
      g = mkStableGL A B hAB hBA := by
  obtain ⟨N₁, h₁⟩ := g.val.isId_outside
  obtain ⟨N₂, h₂⟩ := g.inv.isId_outside
  let N := max N₁ N₂
  have h1N : ∀ a b, (N ≤ a ∨ N ≤ b) → g.val.entry a b = if a = b then 1 else 0 :=
    fun a b h => h₁ a b (h.imp (le_trans (le_max_left _ _)) (le_trans (le_max_left _ _)))
  have h2N : ∀ a b, (N ≤ a ∨ N ≤ b) → g.inv.entry a b = if a = b then 1 else 0 :=
    fun a b h => h₂ a b (h.imp (le_trans (le_max_right _ _)) (le_trans (le_max_right _ _)))
  let A : Matrix (Fin N) (Fin N) R := fun i j => g.val.entry i.1 j.1
  let B : Matrix (Fin N) (Fin N) R := fun i j => g.inv.entry i.1 j.1
  have hAB : A * B = 1 := by
    ext i j
    have hmul := congrArg (fun M : StabMat R => M.entry i.1 j.1) g.val_inv
    rw [stabMat_mul_eq_sum g.val g.inv N i.1 j.1 h1N i.2, stabMat_one_entry,
      ← Fin.sum_univ_eq_sum_range (fun k => g.val.entry i.1 k * g.inv.entry k j.1)] at hmul
    exact hmul.trans (if_congr Fin.ext_iff.symm rfl rfl)
  have hBA : B * A = 1 := by
    ext i j
    have hmul := congrArg (fun M : StabMat R => M.entry i.1 j.1) g.inv_val
    rw [stabMat_mul_eq_sum g.inv g.val N i.1 j.1 h2N i.2, stabMat_one_entry,
      ← Fin.sum_univ_eq_sum_range (fun k => g.inv.entry i.1 k * g.val.entry k j.1)] at hmul
    exact hmul.trans (if_congr Fin.ext_iff.symm rfl rfl)
  refine ⟨N, A, B, hAB, hBA, Units.ext (stabMat_ext fun i j => ?_)⟩
  change g.val.entry i j = if h : i < N ∧ j < N then A ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0
  by_cases h : i < N ∧ j < N
  · rw [dif_pos h]
  · rw [dif_neg h]
    exact h1N i j (by by_cases hi : i < N; exact Or.inr (by omega); exact Or.inl (by omega))

def transvMat {R : Type} [Ring R] {N : ℕ} (i j : Fin N) (r : R) : Matrix (Fin N) (Fin N) R :=
  1 + Matrix.single i j r

lemma transvMat_mul {R : Type} [Ring R] {N : ℕ} {i j : Fin N} (hij : i ≠ j) (r s : R) :
    transvMat i j r * transvMat i j s = transvMat i j (r + s) := by
  have h0 : (Matrix.single i j r : Matrix (Fin N) (Fin N) R) * Matrix.single i j s = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : j = k
    · rw [← hk, if_neg (fun h : i = j ∧ j = b => hij h.1), mul_zero]
    · rw [if_neg (fun h : i = a ∧ j = k => hk h.2), zero_mul]
  have hadd : (Matrix.single i j r : Matrix (Fin N) (Fin N) R) + Matrix.single i j s =
      Matrix.single i j (r + s) := by
    ext a b; simp only [Matrix.add_apply, Matrix.single_apply]; split_ifs <;> simp
  calc (1 + Matrix.single i j r) * (1 + Matrix.single i j s)
      = 1 + (Matrix.single i j r + Matrix.single i j s) +
          Matrix.single i j r * Matrix.single i j s := by noncomm_ring
    _ = 1 + Matrix.single i j (r + s) := by rw [h0, add_zero, hadd]

lemma transvMat_zero {R : Type} [Ring R] {N : ℕ} (i j : Fin N) :
    transvMat i j (0 : R) = 1 := by simp [transvMat]

def diagSingleMat {R : Type} [Ring R] {N : ℕ} (i : Fin N) (u : R) : Matrix (Fin N) (Fin N) R :=
  Matrix.diagonal fun k => if k = i then u else 1

lemma diagSingleMat_mul {R : Type} [Ring R] {N : ℕ} (i : Fin N) (u v : R) :
    diagSingleMat i u * diagSingleMat i v = diagSingleMat i (u * v) := by
  simp only [diagSingleMat, Matrix.diagonal_mul_diagonal]
  congr 1; ext k; split_ifs <;> simp

lemma diagSingleMat_one {R : Type} [Ring R] {N : ℕ} (i : Fin N) :
    diagSingleMat i (1 : R) = 1 := by simp [diagSingleMat]

inductive GenByElemZ4 : {N : ℕ} → Matrix (Fin N) (Fin N) (ZMod 4) → Prop
  | one {N : ℕ} : GenByElemZ4 (1 : Matrix (Fin N) (Fin N) (ZMod 4))
  | mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) (ZMod 4)} :
      GenByElemZ4 A → GenByElemZ4 B → GenByElemZ4 (A * B)
  | transv {N : ℕ} (i j : Fin N) (hij : i ≠ j) (a : ZMod 4) :
      GenByElemZ4 (transvMat i j a)
  | diag3 {N : ℕ} (i : Fin N) : GenByElemZ4 (diagSingleMat i (3 : ZMod 4))

lemma zmod4_val_eq {x y : ZMod 4} (h : x.val = y.val) : x = y := ZMod.val_injective 4 h

lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have hx : x.val < 4 := x.val_lt
  have hv : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
  rcases hv with h | h | h | h
  · exact Or.inl (zmod4_val_eq h)
  · exact Or.inr (Or.inl (zmod4_val_eq h))
  · exact Or.inr (Or.inr (Or.inl (zmod4_val_eq h)))
  · exact Or.inr (Or.inr (Or.inr (zmod4_val_eq h)))

lemma zmod4_nonunit_add_unit {a u : ZMod 4} (ha : ¬ (a = 1 ∨ a = 3)) (hu : u = 1 ∨ u = 3) :
    a + u = 1 ∨ a + u = 3 := by
  rcases zmod4_cases a with rfl | rfl | rfl | rfl
  · simpa using hu
  · exact False.elim (ha (Or.inl rfl))
  · rcases hu with rfl | rfl
    · exact Or.inr (by norm_num)
    · exact Or.inl (zmod4_val_eq (by rfl))
  · exact False.elim (ha (Or.inr rfl))

lemma genByElemZ4_block {N : ℕ} {M : Matrix (Fin N) (Fin N) (ZMod 4)} (hM : GenByElemZ4 M) :
    GenByElemZ4 (show Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod 4) from fun i j =>
      if hi : i = 0 then (if j = 0 then 1 else 0)
      else if hj : j = 0 then 0
      else M (i.pred hi) (j.pred hj)) := by
  let blk : Matrix (Fin N) (Fin N) (ZMod 4) → Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod 4) :=
    fun P i j =>
      if hi : i = 0 then (if j = 0 then 1 else 0)
      else if hj : j = 0 then 0
      else P (i.pred hi) (j.pred hj)
  induction hM with
  | one =>
    have heq : blk 1 = 1 := by
      ext i j; dsimp [blk]
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi hj; simp
      · subst hi; simp [hj, Matrix.one_apply]; exact fun h => absurd h.symm hj
      · subst hj; simp [hi]
      · simp [hi, hj, Matrix.one_apply, Fin.pred_inj]
    change GenByElemZ4 (blk 1); rw [heq]; exact .one
  | mul _ _ ihA ihB =>
    rename_i P Q _ _
    have heq : blk (P * Q) = blk P * blk Q := by
      ext i j; change blk (P * Q) i j = ∑ k : Fin (N + 1), blk P i k * blk Q k j
      rw [Fin.sum_univ_succ]
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi hj; simp [blk]
      · subst hi; simp [blk, hj]
      · subst hj; simp [blk, hi]
      · simp [blk, hi, hj, Matrix.mul_apply]
    change GenByElemZ4 (blk (P * Q)); rw [heq]; exact .mul ihA ihB
  | transv i j hij a =>
    have heq : blk (transvMat i j a) = transvMat i.succ j.succ a := by
      ext r s
      by_cases hr : r = 0 <;> by_cases hs : s = 0
      · subst hr hs
        change (1 : ZMod 4) = (transvMat i.succ j.succ a) 0 0
        simp only [transvMat, Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.single_apply]
        rw [if_neg (fun h : i.succ = 0 ∧ j.succ = 0 => Fin.succ_ne_zero i h.1), add_zero]
      · subst hr
        have hL : blk (transvMat i j a) 0 s = 0 := by simp [blk, hs]
        rw [hL]; simp only [transvMat, Matrix.add_apply, Matrix.one_apply, if_neg (Ne.symm hs),
          Matrix.single_apply]
        rw [if_neg (fun h : i.succ = 0 ∧ j.succ = s => Fin.succ_ne_zero i h.1), add_zero]
      · subst hs
        have hL : blk (transvMat i j a) r 0 = 0 := by simp [blk, hr]
        rw [hL]; simp only [transvMat, Matrix.add_apply, Matrix.one_apply, if_neg hr,
          Matrix.single_apply]
        rw [if_neg (fun h : i.succ = r ∧ j.succ = 0 => Fin.succ_ne_zero j h.2), add_zero]
      · obtain ⟨r', rfl⟩ := Fin.eq_succ_of_ne_zero hr
        obtain ⟨s', rfl⟩ := Fin.eq_succ_of_ne_zero hs
        simp [blk, transvMat, Matrix.one_apply, Matrix.single_apply, Fin.succ_ne_zero, Fin.succ_inj]
    change GenByElemZ4 (blk (transvMat i j a)); rw [heq]
    exact .transv i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)) a
  | diag3 i =>
    have heq : blk (diagSingleMat i 3) = diagSingleMat i.succ 3 := by
      ext r s
      by_cases hr : r = 0 <;> by_cases hs : s = 0
      · subst hr hs; simp [blk, diagSingleMat, (Fin.succ_ne_zero i).symm]
      · subst hr; simp [blk, hs, Ne.symm hs, diagSingleMat]
      · subst hs; simp [blk, hr, diagSingleMat]
      · obtain ⟨r', rfl⟩ := Fin.eq_succ_of_ne_zero hr
        obtain ⟨s', rfl⟩ := Fin.eq_succ_of_ne_zero hs
        simp [blk, diagSingleMat, Matrix.diagonal_apply, Fin.succ_ne_zero, Fin.succ_inj]
    change GenByElemZ4 (blk (diagSingleMat i 3)); rw [heq]; exact .diag3 i.succ

lemma genByElemZ4_of_inv : ∀ {N : ℕ} (A B : Matrix (Fin N) (Fin N) (ZMod 4)),
    A * B = 1 → B * A = 1 → GenByElemZ4 A
  | 0, A, _, _, _ => by
    have : A = 1 := Matrix.ext fun i => Fin.elim0 i
    rw [this]; exact .one
  | N + 1, A, B, hAB, hBA => by
    have hunit_col : ∃ r : Fin (N + 1), A r 0 = 1 ∨ A r 0 = 3 := by
      by_contra hall; push Not at hall
      have h2 : ∀ r, ∃ c : ZMod 4, A r 0 = 2 * c := fun r => by
        rcases zmod4_cases (A r 0) with h | h | h | h
        · exact ⟨0, by rw [h]; ring⟩
        · exact False.elim ((hall r).1 h)
        · exact ⟨1, by rw [h]; ring⟩
        · exact False.elim ((hall r).2 h)
      have h00 := congrFun (congrFun hBA 0) 0
      simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte] at h00
      have hev : ∑ r : Fin (N + 1), B 0 r * A r 0 =
          2 * ∑ r : Fin (N + 1), B 0 r * (h2 r).choose := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        exact by
          calc B 0 r * A r 0 = B 0 r * (2 * (h2 r).choose) :=
                congrArg (B 0 r * ·) (h2 r).choose_spec
            _ = 2 * (B 0 r * (h2 r).choose) := by ring
      rw [hev] at h00
      obtain ⟨s, hs_eq⟩ : ∃ s : ZMod 4, ∑ r : Fin (N + 1), B 0 r * (h2 r).choose = s := ⟨_, rfl⟩
      rw [hs_eq] at h00
      rcases zmod4_cases s with rfl | rfl | rfl | rfl <;>
        exact nomatch congrArg ZMod.val h00
    obtain ⟨A1, B1, hAB1, hBA1, hu1, hback1⟩ :
        ∃ A1 B1 : Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod 4),
          A1 * B1 = 1 ∧ B1 * A1 = 1 ∧ (A1 0 0 = 1 ∨ A1 0 0 = 3) ∧
          (GenByElemZ4 A1 → GenByElemZ4 A) := by
      by_cases h0 : A 0 0 = 1 ∨ A 0 0 = 3
      · exact ⟨A, B, hAB, hBA, h0, id⟩
      · obtain ⟨r, hr⟩ := hunit_col
        have hr0 : (0 : Fin (N + 1)) ≠ r := fun heq => h0 (heq ▸ hr)
        let E := transvMat (0 : Fin (N + 1)) r (1 : ZMod 4)
        let Ei := transvMat (0 : Fin (N + 1)) r (-1 : ZMod 4)
        have hEEi : E * Ei = 1 := by dsimp [E, Ei]; rw [transvMat_mul hr0]; simp [transvMat_zero]
        have hEiE : Ei * E = 1 := by dsimp [E, Ei]; rw [transvMat_mul hr0]; simp [transvMat_zero]
        refine ⟨E * A, B * Ei,
          by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAB, Matrix.one_mul, hEEi],
          by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ei, hEiE, Matrix.one_mul, hBA], ?_,
          fun h => by
            have : A = Ei * (E * A) := by rw [← Matrix.mul_assoc, hEiE, Matrix.one_mul]
            rw [this]; exact .mul (.transv 0 r hr0 (-1)) h⟩
        have hent : (E * A) 0 0 = A 0 0 + A r 0 := by
          have hEA : E * A = A + Matrix.single (0 : Fin (N + 1)) r (1 : ZMod 4) * A := by
            simp only [E, transvMat, add_mul, one_mul]
          rw [hEA]; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply, true_and]
          congr 1
          have hfn : ∀ k : Fin (N + 1),
              (if r = k then (1 : ZMod 4) else 0) * A k 0 =
                if r = k then A k 0 else 0 := fun k => by split_ifs <;> simp
          simp only [hfn, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hent]; exact zmod4_nonunit_add_unit h0 hr
    obtain ⟨A2, B2, hAB2, hBA2, hu2, hback2⟩ :
        ∃ A2 B2 : Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod 4),
          A2 * B2 = 1 ∧ B2 * A2 = 1 ∧ A2 0 0 = 1 ∧ (GenByElemZ4 A2 → GenByElemZ4 A) := by
      rcases hu1 with h1 | h3
      · exact ⟨A1, B1, hAB1, hBA1, h1, hback1⟩
      · let D := diagSingleMat (0 : Fin (N + 1)) (3 : ZMod 4)
        have hDD : D * D = 1 := by
          rw [diagSingleMat_mul, show (3 : ZMod 4) * 3 = 1 from zmod4_val_eq rfl, diagSingleMat_one]
        refine ⟨D * A1, B1 * D,
          by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A1, hAB1, Matrix.one_mul, hDD],
          by rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hDD, Matrix.one_mul, hBA1], ?_,
          fun h => hback1 (by
            have : A1 = D * (D * A1) := by rw [← Matrix.mul_assoc, hDD, Matrix.one_mul]
            rw [this]; exact .mul (.diag3 0) h)⟩
        simp only [D, diagSingleMat, Matrix.diagonal_mul, ↓reduceIte, h3]; exact zmod4_val_eq rfl
    have hprodL : ∀ k : ℕ, k ≤ N →
        ∃ L Li : Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod 4),
          L * Li = 1 ∧ Li * L = 1 ∧ GenByElemZ4 Li ∧
          (L * A2) 0 0 = 1 ∧ (∀ j, (L * A2) 0 j = A2 0 j) ∧
          (∀ i : Fin N, i.1 < k → (L * A2) i.succ 0 = 0) := by
      intro k hk; induction k with
      | zero => exact ⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1, .one,
          by simp [hu2], by simp, fun _ hi => by omega⟩
      | succ m ih =>
        obtain ⟨L, Li, hLLi, hLiL, hgenLi, h00, hrow0, hclr⟩ := ih (by omega)
        let idx : Fin N := ⟨m, by omega⟩
        let c := (L * A2) idx.succ 0
        let E := transvMat idx.succ 0 (-c)
        let Ei := transvMat idx.succ 0 c
        have hne : idx.succ ≠ (0 : Fin (N + 1)) := Fin.succ_ne_zero idx
        have hEEi : E * Ei = 1 := by dsimp [E, Ei]; rw [transvMat_mul hne]; simp [transvMat_zero]
        have hEiE : Ei * E = 1 := by dsimp [E, Ei]; rw [transvMat_mul hne]; simp [transvMat_zero]
        have hmul_row : ∀ r s, (E * (L * A2)) r s =
            (L * A2) r s + if r = idx.succ then (-c) * (L * A2) 0 s else 0 := by
          intro r s
          have hEM : E * (L * A2) = L * A2 + Matrix.single idx.succ 0 (-c) * (L * A2) := by
            simp only [E, transvMat, add_mul, one_mul]
          rw [hEM]; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
          congr 1; split_ifs with hr
          · subst hr
            refine (Finset.sum_congr rfl fun k _ =>
              (show _ = if (0 : Fin (N + 1)) = k then (-c) * ∑ j, L k j * A2 j s else 0 by
                by_cases hk0 : (0 : Fin (N + 1)) = k <;> simp [hk0])).trans ?_
            rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
          · exact Finset.sum_eq_zero fun k _ => by
              rw [if_neg (fun h : idx.succ = r ∧ (0 : Fin (N + 1)) = k => hr h.1.symm), zero_mul]
        refine ⟨E * L, Li * Ei,
          by rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, hLLi, Matrix.one_mul, hEEi],
          by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ei, hEiE, Matrix.one_mul, hLiL],
          .mul hgenLi (.transv idx.succ 0 hne c),
          by rw [Matrix.mul_assoc, hmul_row, if_neg hne.symm, add_zero, h00],
          fun j => by rw [Matrix.mul_assoc, hmul_row, if_neg hne.symm, add_zero, hrow0],
          fun i hi => ?_⟩
        rw [Matrix.mul_assoc, hmul_row]
        by_cases him : i = idx
        · subst him; simp [h00, c]
        · have hne' : i.succ ≠ idx.succ := fun h => him (Fin.succ_inj.mp h)
          rw [if_neg hne', add_zero]
          exact hclr i (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (Fin.val_ne_of_ne him))
    obtain ⟨L, Li, hLLi, hLiL, hgenLi, hL00, _, hLcol⟩ := hprodL N le_rfl
    let A3 := L * A2
    have hprodR : ∀ k : ℕ, k ≤ N →
        ∃ R Ri : Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod 4),
          R * Ri = 1 ∧ Ri * R = 1 ∧ GenByElemZ4 Ri ∧
          (∀ i, (A3 * R) i 0 = A3 i 0) ∧
          (∀ j : Fin N, j.1 < k → (A3 * R) 0 j.succ = 0) := by
      intro k hk; induction k with
      | zero => exact ⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1, .one,
          by simp, fun _ hj => by omega⟩
      | succ m ih =>
        obtain ⟨R, Ri, hRRi, hRiR, hgenRi, hcol0, hclr⟩ := ih (by omega)
        let idx : Fin N := ⟨m, by omega⟩
        let c := (A3 * R) 0 idx.succ
        let E := transvMat 0 idx.succ (-c)
        let Ei := transvMat 0 idx.succ c
        have hne : (0 : Fin (N + 1)) ≠ idx.succ := (Fin.succ_ne_zero idx).symm
        have hEEi : E * Ei = 1 := by dsimp [E, Ei]; rw [transvMat_mul hne]; simp [transvMat_zero]
        have hEiE : Ei * E = 1 := by dsimp [E, Ei]; rw [transvMat_mul hne]; simp [transvMat_zero]
        have hmul_col : ∀ r s, ((A3 * R) * E) r s =
            (A3 * R) r s + if s = idx.succ then (A3 * R) r 0 * (-c) else 0 := by
          intro r s
          have hME : (A3 * R) * E = A3 * R + (A3 * R) * Matrix.single 0 idx.succ (-c) := by
            simp only [E, transvMat, mul_add, mul_one]
          rw [hME]; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
          congr 1; split_ifs with hs
          · subst hs
            refine (Finset.sum_congr rfl fun k _ =>
              (show _ = if (0 : Fin (N + 1)) = k then (∑ j, A3 r j * R j k) * (-c) else 0 by
                by_cases hk0 : (0 : Fin (N + 1)) = k <;> simp [hk0])).trans ?_
            rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
          · exact Finset.sum_eq_zero fun k _ => by
              rw [if_neg (fun h : (0 : Fin (N + 1)) = k ∧ idx.succ = s => hs h.2.symm), mul_zero]
        refine ⟨R * E, Ei * Ri,
          by rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, hEEi, Matrix.one_mul, hRRi],
          by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ri, hRiR, Matrix.one_mul, hEiE],
          .mul (.transv 0 idx.succ hne c) hgenRi,
          fun i => by rw [← Matrix.mul_assoc, hmul_col, if_neg hne, add_zero, hcol0],
          fun j hj => ?_⟩
        rw [← Matrix.mul_assoc, hmul_col]
        by_cases hjm : j = idx
        · subst hjm; rw [hcol0 0, show A3 0 0 = 1 from hL00]; simp [c]
        · have hne' : j.succ ≠ idx.succ := fun h => hjm (Fin.succ_inj.mp h)
          rw [if_neg hne', add_zero]
          exact hclr j (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (Fin.val_ne_of_ne hjm))
    obtain ⟨R, Ri, hRRi, hRiR, hgenRi, hRcol, hRrow⟩ := hprodR N le_rfl
    let A4 := A3 * R
    let B4 := Ri * B2 * Li
    have hAB4 : A4 * B4 = 1 := by
      calc (L * A2 * R) * (Ri * B2 * Li)
          = L * (A2 * ((R * Ri) * B2)) * Li := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRRi, Matrix.one_mul, hAB2, Matrix.mul_one, hLLi]
    have hBA4 : B4 * A4 = 1 := by
      calc (Ri * B2 * Li) * (L * A2 * R)
          = Ri * (B2 * ((Li * L) * A2)) * R := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hLiL, Matrix.one_mul, hBA2, Matrix.mul_one, hRiR]
    let A_sub : Matrix (Fin N) (Fin N) (ZMod 4) := fun i j => A4 i.succ j.succ
    let B_sub : Matrix (Fin N) (Fin N) (ZMod 4) := fun i j => B4 i.succ j.succ
    have hA4_0 : A4 0 0 = 1 := (hRcol 0).trans hL00
    have hA4_c : ∀ i : Fin N, A4 i.succ 0 = 0 := fun i => (hRcol i.succ).trans (hLcol i i.2)
    have hA4_r : ∀ j : Fin N, A4 0 j.succ = 0 := fun j => hRrow j j.2
    have hsub_AB : A_sub * B_sub = 1 := by
      ext i j
      have h := congrFun (congrFun hAB4 i.succ) j.succ
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, hA4_c i, zero_mul, zero_add,
        Matrix.one_apply, Fin.succ_inj] at h
      exact h
    have hsub_BA : B_sub * A_sub = 1 := by
      ext i j
      have h := congrFun (congrFun hBA4 i.succ) j.succ
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, hA4_r j, mul_zero, zero_add,
        Matrix.one_apply, Fin.succ_inj] at h
      exact h
    have hgen_sub : GenByElemZ4 A_sub := genByElemZ4_of_inv A_sub B_sub hsub_AB hsub_BA
    have hA4_eq : A4 = fun i j =>
        if hi : i = 0 then (if j = 0 then 1 else 0)
        else if hj : j = 0 then 0
        else A_sub (i.pred hi) (j.pred hj) := by
      ext i j
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi hj; simp [hA4_0]
      · subst hi; obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj; simp [Fin.succ_ne_zero, hA4_r]
      · subst hj; obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi; simp [Fin.succ_ne_zero, hA4_c]
      · obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi
        obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj
        simp [Fin.succ_ne_zero, A_sub]
    have hgenA4 : GenByElemZ4 A4 := hA4_eq ▸ genByElemZ4_block hgen_sub
    have hA2_eq : A2 = Li * A4 * Ri := by
      dsimp only [A4, A3]
      calc A2 = (Li * L) * A2 * (R * Ri) := by rw [hLiL, hRRi, Matrix.one_mul, Matrix.mul_one]
        _ = Li * (L * A2 * R) * Ri := by simp only [Matrix.mul_assoc]
    exact hback2 (hA2_eq ▸ .mul (.mul hgenLi hgenA4) hgenRi)

lemma ncCoord_zero_eq_one : ncCoord 0 0 = 1 := by
  have h := RingQuot.mkRingHom_rel (NcSimplexRel.sum_eq_one (p := 0))
  simpa [ncCoord] using h

lemma freeProdInl_zero_bijective (A : Type) [Ring A] :
    Function.Bijective (freeProdInl A (NcSimplexRing 0)) := by
  refine ⟨fun a₁ a₂ h => ?_, ?_⟩
  · let eps0 : NcSimplexRing 0 →+* ℤ :=
      RingQuot.lift ⟨(FreeAlgebra.lift ℤ (fun _ : Fin 1 => (1 : ℤ))).toRingHom,
        fun {_ _} hr => by cases hr; simp⟩
    let ret : RingFreeProd A (NcSimplexRing 0) →+* A :=
      freeProdLift (RingHom.id A) ((Int.castRingHom A).comp eps0)
    have hret : ∀ a : A, ret (freeProdInl A (NcSimplexRing 0) a) = a := fun a => by
      simp [ret, freeProdLift, freeProdInl]
    simpa [hret] using congrArg ret h
  · let S : Subring (RingFreeProd A (NcSimplexRing 0)) :=
      (freeProdInl A (NcSimplexRing 0)).range
    suffices htop : S = ⊤ from fun x => show x ∈ S by rw [htop]; trivial
    have hinr_mem : ∀ b : NcSimplexRing 0, freeProdInr A (NcSimplexRing 0) b ∈ S := by
      intro b; obtain ⟨fb, rfl⟩ := RingQuot.mkRingHom_surjective (NcSimplexRel 0) b
      induction fb using FreeAlgebra.induction with
      | grade0 z =>
        rw [show algebraMap ℤ (FreeAlgebra ℤ (Fin 1)) z = (z : FreeAlgebra ℤ (Fin 1)) from rfl,
          map_intCast, map_intCast]; exact intCast_mem S z
      | grade1 i =>
        fin_cases i
        change freeProdInr A (NcSimplexRing 0) (ncCoord 0 0) ∈ S
        rw [ncCoord_zero_eq_one, map_one]; exact S.one_mem
      | add _ _ ih1 ih2 => rw [map_add, map_add]; exact S.add_mem ih1 ih2
      | mul _ _ ih1 ih2 => rw [map_mul, map_mul]; exact S.mul_mem ih1 ih2
    rw [eq_top_iff]; intro x _
    obtain ⟨fx, rfl⟩ := RingQuot.mkRingHom_surjective (RingFreeProdRel A (NcSimplexRing 0)) x
    let mkF := RingQuot.mkRingHom (RingFreeProdRel A (NcSimplexRing 0))
    exact FreeAlgebra.induction ℤ (A ⊕ NcSimplexRing 0) (motive := fun w => mkF w ∈ S)
      (fun z => by
        change mkF (z : FreeAlgebra ℤ (A ⊕ NcSimplexRing 0)) ∈ S
        rw [map_intCast]; exact intCast_mem S z)
      (fun s => by rcases s with a | b; exact ⟨a, rfl⟩; exact hinr_mem b)
      (fun u v h1 h2 => by rw [map_mul]; exact S.mul_mem h1 h2)
      (fun u v h1 h2 => by rw [map_add]; exact S.add_mem h1 h2) fx

lemma freeProdMapRight_inl (A : Type) [Ring A] {B C : Type} [Ring B] [Ring C]
    (g : B →+* C) (a : A) :
    freeProdMapRight A g (freeProdInl A B a) = freeProdInl A C a := by
  simp [freeProdMapRight, freeProdLift, freeProdInl]

lemma freeProdMapRight_inr (A : Type) [Ring A] {B C : Type} [Ring B] [Ring C]
    (g : B →+* C) (b : B) :
    freeProdMapRight A g (freeProdInr A B b) = freeProdInr A C (g b) := by
  simp [freeProdMapRight, freeProdLift, freeProdInr]

lemma ncFace_zero_one_coord1 : ncFace 0 1 (ncCoord 1 1) = 0 := by
  have h1 : ncFace 0 1 (ncCoord 1 1) = ∑ i ∈ Finset.univ.filter
      (fun i : Fin 1 => (Fin.succAboveOrderEmb (1 : Fin 2)) i = 1), ncCoord 0 i := by
    simp [ncFace, ncSimplexMap, ncCoord]
  rw [h1]
  have hfilt : Finset.univ.filter
      (fun i : Fin 1 => (Fin.succAboveOrderEmb (1 : Fin 2)) i = 1) = ∅ := by
    ext i; fin_cases i; simp [Fin.succAbove]
  rw [hfilt, Finset.sum_empty]

lemma ncFace_zero_zero_coord1 : ncFace 0 0 (ncCoord 1 1) = 1 := by
  have h1 : ncFace 0 0 (ncCoord 1 1) = ∑ i ∈ Finset.univ.filter
      (fun i : Fin 1 => (Fin.succAboveOrderEmb (0 : Fin 2)) i = 1), ncCoord 0 i := by
    simp [ncFace, ncSimplexMap, ncCoord]
  rw [h1]
  have hfilt : Finset.univ.filter
      (fun i : Fin 1 => (Fin.succAboveOrderEmb (0 : Fin 2)) i = 1) = {0} := by
    ext i; fin_cases i; simp [Fin.succAbove]
  rw [hfilt, Finset.sum_singleton, ncCoord_zero_eq_one]

theorem proposedK_zmod4_one_subsingleton : Subsingleton (ProposedK (ZMod 4) 1) := by
  let R0 := RingFreeProd (ZMod 4) (NcSimplexRing 0)
  let R1 := RingFreeProd (ZMod 4) (NcSimplexRing 1)
  let ι0 : ZMod 4 →+* R0 := freeProdInl (ZMod 4) (NcSimplexRing 0)
  let ι1 : ZMod 4 →+* R1 := freeProdInl (ZMod 4) (NcSimplexRing 1)
  let d0 : R1 →+* R0 := freeProdMapRight (ZMod 4) (ncFace 0 0)
  let d1 : R1 →+* R0 := freeProdMapRight (ZMod 4) (ncFace 0 1)
  let K : Subgroup (NcKVGroup (ZMod 4) 0) :=
    Subgroup.map (ncKVFace (ZMod 4) 0 0)
      (⨅ i : Fin 1, (ncKVFace (ZMod 4) 0 i.succ).ker)
  have hmemK : ∀ h : NcKVGroup (ZMod 4) 1,
      ncKVFace (ZMod 4) 0 1 h = 1 → ncKVFace (ZMod 4) 0 0 h ∈ K := fun h hh =>
    ⟨h, Subgroup.mem_iInf.mpr fun i => by fin_cases i; exact hh, rfl⟩
  let t1 : R1 := freeProdInr (ZMod 4) (NcSimplexRing 1) (ncCoord 1 1)
  have hd1_t : d1 t1 = 0 :=
    (freeProdMapRight_inr (ZMod 4) (ncFace 0 1) (ncCoord 1 1)).trans
      (by rw [ncFace_zero_one_coord1, map_zero])
  have hd0_t : d0 t1 = 1 :=
    (freeProdMapRight_inr (ZMod 4) (ncFace 0 0) (ncCoord 1 1)).trans
      (by rw [ncFace_zero_zero_coord1, map_one])
  have hfour : (4 : R1) = 0 := by
    calc (4 : R1) = ι1 (4 : ZMod 4) := (map_ofNat ι1 4).symm
      _ = ι1 0 := by congr 1
      _ = 0 := ι1.map_zero
  let u : R1 := 1 + (t1 + t1)
  have hu_sq : u * u = 1 := by
    have h4t : (t1 + t1) + (t1 + t1) = 0 := by
      calc (t1 + t1) + (t1 + t1) = ((1 : R1) + 1 + (1 + 1)) * t1 := by noncomm_ring
        _ = (4 : R1) * t1 := by norm_num
        _ = 0 := by rw [hfour, zero_mul]
    have h4t2 : (t1 + t1) * (t1 + t1) = 0 := by
      calc (t1 + t1) * (t1 + t1) = ((1 : R1) + 1 + (1 + 1)) * (t1 * t1) := by noncomm_ring
        _ = (4 : R1) * (t1 * t1) := by norm_num
        _ = 0 := by rw [hfour, zero_mul]
    calc u * u = 1 + ((t1 + t1) + (t1 + t1)) + (t1 + t1) * (t1 + t1) := by
          dsimp only [u]; noncomm_ring
      _ = 1 := by rw [h4t, h4t2, add_zero, add_zero]
  have hd1_u : d1 u = 1 := by simp [u, hd1_t]
  have hd0_u : d0 u = ι0 3 := by
    simp only [u, map_add, map_one, hd0_t]
    calc (1 : R0) + (1 + 1) = (3 : R0) := by norm_num
      _ = ι0 3 := (map_ofNat ι0 3).symm
  have hgen_in_K : ∀ {N : ℕ} {M : Matrix (Fin N) (Fin N) (ZMod 4)},
      GenByElemZ4 M → ∃ g : NcKVGroup (ZMod 4) 0, g.val = embedMat (M.map ι0) ∧ g ∈ K := by
    intro N M hM; induction hM with
    | one =>
      refine ⟨1, ?_, K.one_mem⟩
      have : (1 : Matrix (Fin N) (Fin N) (ZMod 4)).map ι0 = 1 := by
        ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
      rw [this, embedMat_one]; rfl
    | mul _ _ ihA ihB =>
      obtain ⟨gA, hgA, hmA⟩ := ihA; obtain ⟨gB, hgB, hmB⟩ := ihB
      refine ⟨gA * gB, ?_, K.mul_mem hmA hmB⟩
      change gA.val * gB.val = _; rw [hgA, hgB, ← embedMat_mul]
      congr 1; ext i j; simp [Matrix.mul_apply]
    | transv i j hij a =>
      let r : R1 := ι1 a * t1
      have h1 : transvMat i j r * transvMat i j (-r) = 1 := by
        rw [transvMat_mul hij, add_neg_cancel, transvMat_zero]
      have h2 : transvMat i j (-r) * transvMat i j r = 1 := by
        rw [transvMat_mul hij, neg_add_cancel, transvMat_zero]
      let h : NcKVGroup (ZMod 4) 1 := mkStableGL _ _ h1 h2
      have hh1 : ncKVFace (ZMod 4) 0 1 h = 1 := by
        apply Units.ext; change stabMatMap d1 (embedMat (transvMat i j r)) = 1
        rw [stableGLMap_embedMat]
        have : (transvMat i j r).map d1 = 1 := by
          have hr1 : d1 r = 0 := by change d1 (ι1 a * t1) = 0; rw [map_mul, hd1_t, mul_zero]
          ext p q
          simp only [Matrix.map_apply, transvMat, Matrix.add_apply, Matrix.one_apply,
            Matrix.single_apply, map_add]
          split_ifs <;> simp [hr1]
        rw [this, embedMat_one]
      refine ⟨ncKVFace (ZMod 4) 0 0 h, ?_, hmemK h hh1⟩
      change stabMatMap d0 (embedMat (transvMat i j r)) = _
      rw [stableGLMap_embedMat]; congr 1
      have hr0 : d0 r = ι0 a := by
        change d0 (ι1 a * t1) = ι0 a
        rw [map_mul, hd0_t, mul_one]; exact freeProdMapRight_inl (ZMod 4) (ncFace 0 0) a
      ext p q
      simp only [Matrix.map_apply, transvMat, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply, map_add]
      split_ifs <;> simp [hr0]
    | diag3 i =>
      have hdu : diagSingleMat i u * diagSingleMat i u = 1 := by
        rw [diagSingleMat_mul, hu_sq, diagSingleMat_one]
      let h : NcKVGroup (ZMod 4) 1 := mkStableGL (diagSingleMat i u) (diagSingleMat i u) hdu hdu
      have hh1 : ncKVFace (ZMod 4) 0 1 h = 1 := by
        apply Units.ext; change stabMatMap d1 (embedMat (diagSingleMat i u)) = 1
        rw [stableGLMap_embedMat]
        have : (diagSingleMat i u).map d1 = 1 := by
          ext p q; simp only [diagSingleMat, Matrix.map_apply, Matrix.diagonal_apply,
            Matrix.one_apply]
          split_ifs <;> simp [hd1_u]
        rw [this, embedMat_one]
      refine ⟨ncKVFace (ZMod 4) 0 0 h, ?_, hmemK h hh1⟩
      change stabMatMap d0 (embedMat (diagSingleMat i u)) = _
      rw [stableGLMap_embedMat]; congr 1; ext p q
      simp only [diagSingleMat, Matrix.map_apply, Matrix.diagonal_apply]
      split_ifs <;> simp [hd0_u]
  let e0 : ZMod 4 ≃+* R0 := RingEquiv.ofBijective ι0 (freeProdInl_zero_bijective (ZMod 4))
  have hK_all : ∀ g : NcKVGroup (ZMod 4) 0, g ∈ K := by
    intro g
    obtain ⟨N, A, B, hAB, hBA, rfl⟩ := stableGL_eq_mk g
    let A' : Matrix (Fin N) (Fin N) (ZMod 4) := A.map e0.symm.toRingHom
    let B' : Matrix (Fin N) (Fin N) (ZMod 4) := B.map e0.symm.toRingHom
    have hAB' : A' * B' = 1 := by
      rw [← Matrix.map_mul, hAB]; ext i j; simp [Matrix.one_apply]
    have hBA' : B' * A' = 1 := by
      rw [← Matrix.map_mul, hBA]; ext i j; simp [Matrix.one_apply]
    obtain ⟨g', hg', hmg'⟩ := hgen_in_K (genByElemZ4_of_inv A' B' hAB' hBA')
    have hmap : A'.map ι0 = A := by ext i j; exact e0.apply_symm_apply (A i j)
    have hgeq : g' = mkStableGL A B hAB hBA := Units.ext (by rw [hg', hmap]; rfl)
    rwa [← hgeq]
  refine ⟨fun x y => ?_⟩
  induction x using QuotientGroup.induction_on with | H x =>
  induction y using QuotientGroup.induction_on with | H y =>
  exact QuotientGroup.eq.mpr (Subgroup.subset_normalClosure (hK_all (x⁻¹ * y).1))

def zmod4UnitToSign (x : ZMod 4) : ℤˣ :=
  if x = 3 then -1 else 1

lemma zmod4UnitToSign_mul {x y : ZMod 4} (hx : IsUnit x) (hy : IsUnit y) :
    zmod4UnitToSign (x * y) = zmod4UnitToSign x * zmod4UnitToSign y := by
  have h13 : ∀ z : ZMod 4, IsUnit z → z = 1 ∨ z = 3 := fun z hz => by
    obtain ⟨u, rfl⟩ := hz
    rcases zmod4_cases u.val with h | h | h | h
    · exfalso; have := u.val_inv; rw [h, zero_mul] at this; exact nomatch congrArg ZMod.val this
    · exact Or.inl h
    · exfalso; have := u.val_inv; rw [h] at this
      rcases zmod4_cases u.inv with hi | hi | hi | hi <;> rw [hi] at this <;>
        exact nomatch congrArg ZMod.val this
    · exact Or.inr h
  have h1n3 : (1 : ZMod 4) ≠ 3 := fun h => nomatch congrArg ZMod.val h
  have h33 : (3 : ZMod 4) * 3 = 1 := zmod4_val_eq rfl
  rcases h13 x hx with rfl | rfl <;> rcases h13 y hy with rfl | rfl
  · simp [zmod4UnitToSign, h1n3]
  · simp [zmod4UnitToSign, h1n3]
  · simp [zmod4UnitToSign, h1n3]
  · rw [h33]; simp [zmod4UnitToSign, h1n3]

lemma stabMat_trunc_det_eq {N M : ℕ} (hNM : N ≤ M) (P : StabMat (ZMod 4))
    (hP : ∀ i j, (N ≤ i ∨ N ≤ j) → P.entry i j = if i = j then 1 else 0) :
    Matrix.det (fun i j : Fin M => P.entry i.1 j.1) =
      Matrix.det (fun i j : Fin N => P.entry i.1 j.1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  induction k with
  | zero => rfl
  | succ m ih =>
    have hsucc : Matrix.det (fun i j : Fin (N + m + 1) => P.entry i.1 j.1) =
        Matrix.det (fun i j : Fin (N + m) => P.entry i.1 j.1) := by
      change Matrix.det (Matrix.of fun i j : Fin (N + m + 1) => P.entry i.1 j.1) = _
      rw [Matrix.det_succ_row (Matrix.of fun i j : Fin (N + m + 1) => P.entry i.1 j.1)
        (Fin.last (N + m))]
      have hterm : ∀ j : Fin (N + m + 1),
          (-1 : ZMod 4) ^ ((Fin.last (N + m)).1 + j.1) * P.entry (N + m) j.1 *
            Matrix.det ((Matrix.of fun a b : Fin (N + m + 1) => P.entry a.1 b.1).submatrix
              (Fin.last (N + m)).succAbove j.succAbove) =
          if j = Fin.last (N + m) then
            Matrix.det (fun a b : Fin (N + m) => P.entry a.1 b.1) else 0 := by
        intro j
        by_cases hj : j = Fin.last (N + m)
        · subst hj
          have hpow : (-1 : ZMod 4) ^ (N + m + (N + m)) = 1 := by
            have hm1sq : (-1 : ZMod 4) ^ 2 = 1 := zmod4_val_eq rfl
            rw [← two_mul, pow_mul, hm1sq, one_pow]
          have hent : P.entry (N + m) (N + m) = 1 := by
            rw [hP _ _ (Or.inl (by omega)), if_pos rfl]
          have hsub : ((Matrix.of fun a b : Fin (N + m + 1) => P.entry a.1 b.1).submatrix
              (Fin.last (N + m)).succAbove (Fin.last (N + m)).succAbove) =
              Matrix.of fun a b : Fin (N + m) => P.entry a.1 b.1 := by
            ext a b; simp [Fin.succAbove_last]
          rw [if_pos rfl, show (Fin.last (N + m)).1 = N + m from rfl, hpow, hent,
            one_mul, one_mul, hsub]; rfl
        · have hne : N + m ≠ j.1 := fun h => hj (Fin.ext h.symm)
          have hent : P.entry (N + m) j.1 = 0 := by
            rw [hP _ _ (Or.inl (by omega)), if_neg hne]
          rw [if_neg hj, hent, mul_zero, zero_mul]
      refine (Finset.sum_congr rfl fun j _ => hterm j).trans ?_
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    exact hsucc.trans (ih (by omega))

noncomputable def stableGLDetZ4 (g : StableGL (ZMod 4)) : ZMod 4 :=
  Matrix.det (fun i j : Fin g.val.isId_outside.choose => g.val.entry i.1 j.1)

lemma stableGLDetZ4_eq (g : StableGL (ZMod 4)) (N : ℕ)
    (hN : ∀ i j, (N ≤ i ∨ N ≤ j) → g.val.entry i j = if i = j then 1 else 0) :
    stableGLDetZ4 g = Matrix.det (fun i j : Fin N => g.val.entry i.1 j.1) := by
  let N₀ := g.val.isId_outside.choose
  have hN₀ := g.val.isId_outside.choose_spec
  exact (stabMat_trunc_det_eq (le_max_left N₀ N) g.val hN₀).symm.trans
    (stabMat_trunc_det_eq (le_max_right N₀ N) g.val hN)

lemma stableGLDetZ4_mul (g₁ g₂ : StableGL (ZMod 4)) :
    stableGLDetZ4 (g₁ * g₂) = stableGLDetZ4 g₁ * stableGLDetZ4 g₂ := by
  obtain ⟨N₁, h₁⟩ := g₁.val.isId_outside
  obtain ⟨N₂, h₂⟩ := g₂.val.isId_outside
  obtain ⟨N₃, h₃⟩ := (g₁ * g₂).val.isId_outside
  let M := max (max N₁ N₂) N₃
  have h1M : ∀ i j, (M ≤ i ∨ M ≤ j) → g₁.val.entry i j = if i = j then 1 else 0 :=
    fun i j h => h₁ i j (h.imp
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)))
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))))
  have h2M : ∀ i j, (M ≤ i ∨ M ≤ j) → g₂.val.entry i j = if i = j then 1 else 0 :=
    fun i j h => h₂ i j (h.imp
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)))
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))))
  have h3M : ∀ i j, (M ≤ i ∨ M ≤ j) → (g₁ * g₂).val.entry i j = if i = j then 1 else 0 :=
    fun i j h => h₃ i j (h.imp (le_trans (le_max_right _ _)) (le_trans (le_max_right _ _)))
  rw [stableGLDetZ4_eq (g₁ * g₂) M h3M, stableGLDetZ4_eq g₁ M h1M, stableGLDetZ4_eq g₂ M h2M]
  symm
  refine (Matrix.det_mul (Matrix.of fun i j : Fin M => g₁.val.entry i.1 j.1)
    (Matrix.of fun i j : Fin M => g₂.val.entry i.1 j.1)).symm.trans ?_
  congr 1; ext i j; symm
  change (g₁.val * g₂.val).entry i.1 j.1 = _
  rw [stabMat_mul_eq_sum g₁.val g₂.val M i.1 j.1 h1M i.2,
    ← Fin.sum_univ_eq_sum_range (fun k => g₁.val.entry i.1 k * g₂.val.entry k j.1)]
  rfl

lemma stableGLDetZ4_one : stableGLDetZ4 1 = 1 := by
  rw [stableGLDetZ4_eq 1 0 (fun _ _ _ => rfl)]
  exact Matrix.det_isEmpty

lemma stableGLDetZ4_isUnit (g : StableGL (ZMod 4)) : IsUnit (stableGLDetZ4 g) :=
  ⟨⟨stableGLDetZ4 g, stableGLDetZ4 g⁻¹,
    by rw [← stableGLDetZ4_mul, mul_inv_cancel, stableGLDetZ4_one],
    by rw [← stableGLDetZ4_mul, inv_mul_cancel, stableGLDetZ4_one]⟩, rfl⟩

noncomputable def signHomZ4 : StableGL (ZMod 4) →* ℤˣ where
  toFun g := zmod4UnitToSign (stableGLDetZ4 g)
  map_one' := by rw [stableGLDetZ4_one]; rfl
  map_mul' g₁ g₂ := by
    rw [stableGLDetZ4_mul]
    exact zmod4UnitToSign_mul (stableGLDetZ4_isUnit g₁) (stableGLDetZ4_isUnit g₂)

lemma signHomZ4_elem (e : ↥(elemSubgroup (ZMod 4))) : signHomZ4 e.1 = 1 := by
  have hle : elemSubgroup (ZMod 4) ≤ signHomZ4.ker := by
    dsimp only [elemSubgroup]
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    change signHomZ4 (a * b * a⁻¹ * b⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (signHomZ4 a) (signHomZ4 b)]
    group
  exact hle e.2

def gNegOne : StableGL (ZMod 4) :=
  mkStableGL (fun _ _ : Fin 1 => (3 : ZMod 4)) (fun _ _ : Fin 1 => (3 : ZMod 4))
    (by ext i j; fin_cases i; fin_cases j; exact zmod4_val_eq rfl)
    (by ext i j; fin_cases i; fin_cases j; exact zmod4_val_eq rfl)

lemma signHomZ4_gNegOne : signHomZ4 gNegOne = -1 := by
  have hdet : stableGLDetZ4 gNegOne = 3 := by
    have hbd : ∀ i j, (1 ≤ i ∨ 1 ≤ j) → gNegOne.val.entry i j = if i = j then 1 else 0 := by
      intro i j hij; dsimp [gNegOne, mkStableGL, embedMat]
      exact dif_neg (by rintro ⟨_, _⟩; rcases hij with _ | _ <;> omega)
    rw [stableGLDetZ4_eq gNegOne 1 hbd]
    exact Matrix.det_fin_one (Matrix.of fun i j : Fin 1 => gNegOne.val.entry i.1 j.1)
  change zmod4UnitToSign (stableGLDetZ4 gNegOne) = -1
  rw [hdet]; rfl

noncomputable abbrev muI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance instIsFiniteMeasureMuI : IsFiniteMeasure muI :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

abbrev LpI : Type := Lp ℝ 2 muI

abbrev SLp : Type := { v : LpI // ‖v‖ = 1 }

inductive AntipodalRel : SLp → SLp → Prop
  | refl (v : SLp) : AntipodalRel v v
  | neg (v : SLp) : AntipodalRel v ⟨-v.1, (norm_neg v.1).trans v.2⟩

def RPLp : Type := Quot AntipodalRel

noncomputable instance instTopRPLp : TopologicalSpace RPLp := instTopologicalSpaceQuot

def rpProj (v : SLp) : RPLp := Quot.mk AntipodalRel v

lemma rpProj_continuous : Continuous rpProj := continuous_quot_mk

lemma rpProj_neg (v : SLp) : rpProj ⟨-v.1, (norm_neg v.1).trans v.2⟩ = rpProj v :=
  (Quot.sound (AntipodalRel.neg v)).symm

lemma rpProj_sign (s : ℤˣ) (v : SLp) :
    rpProj ⟨((s : ℤ) : ℝ) • v.1, by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp [v.2]⟩ = rpProj v := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · congr 1; exact Subtype.ext (by simp)
  · convert rpProj_neg v using 2; simp

lemma rpProj_eq_iff (v w : SLp) : rpProj v = rpProj w ↔ w.1 = v.1 ∨ w.1 = -v.1 := by
  constructor
  · intro h
    have hgen : ∀ a b : SLp, Relation.EqvGen AntipodalRel a b → b.1 = a.1 ∨ b.1 = -a.1 := by
      intro a b hg; induction hg with
      | rel _ _ hr => cases hr; exact Or.inl rfl; exact Or.inr rfl
      | refl _ => exact Or.inl rfl
      | symm _ _ _ ih =>
        exact ih.elim (fun e => Or.inl e.symm) (fun e => Or.inr (by rw [e, neg_neg]))
      | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with e1 | e1 <;> rcases ih2 with e2 | e2
      · exact Or.inl (e2.trans e1)
      · exact Or.inr (e2.trans (congrArg Neg.neg e1))
      · exact Or.inr (e2.trans e1)
      · exact Or.inl (by rw [e2, e1, neg_neg])
    exact hgen v w (Quot.eqvGen_exact h)
  · rintro (heq | hneg)
    · congr 1; exact Subtype.ext heq.symm
    · have hw : w = ⟨-v.1, (norm_neg v.1).trans v.2⟩ := Subtype.ext hneg
      rw [hw, rpProj_neg]

lemma slp_eq_of_rpProj_eq_of_close {v w : SLp} (hp : rpProj v = rpProj w)
    (hd : dist v w < 2) : v = w := by
  rcases (rpProj_eq_iff v w).mp hp with heq | hneg
  · exact Subtype.ext heq.symm
  · exfalso
    have h2 : dist v w = 2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      rw [hneg, sub_neg_eq_add, ← two_smul ℝ v.1, norm_smul, Real.norm_ofNat, v.2, mul_one]
    linarith

lemma isOpen_rpBall (v₀ : SLp) : IsOpen (rpProj '' Metric.ball v₀ (1 / 2 : ℝ)) := by
  change IsOpen (rpProj ⁻¹' (rpProj '' Metric.ball v₀ (1 / 2 : ℝ)))
  have hpre : rpProj ⁻¹' (rpProj '' Metric.ball v₀ (1 / 2 : ℝ)) =
      Metric.ball v₀ (1 / 2 : ℝ) ∪
        Metric.ball (⟨-v₀.1, (norm_neg v₀.1).trans v₀.2⟩ : SLp) (1 / 2 : ℝ) := by
    ext w; simp only [Set.mem_preimage, Set.mem_image, Set.mem_union, Metric.mem_ball]
    constructor
    · rintro ⟨u, hu, hup⟩
      rcases (rpProj_eq_iff u w).mp hup with heq | hneg
      · left; rwa [show w = u from Subtype.ext heq]
      · right; rw [Subtype.dist_eq, dist_eq_norm]
        have hu' : ‖u.1 - v₀.1‖ < 1 / 2 := by rwa [Subtype.dist_eq, dist_eq_norm] at hu
        change ‖w.1 - -v₀.1‖ < 1 / 2
        rwa [hneg, sub_neg_eq_add, show -u.1 + v₀.1 = -(u.1 - v₀.1) by abel, norm_neg]
    · rintro (h1 | h2)
      · exact ⟨w, h1, rfl⟩
      · refine ⟨⟨-w.1, (norm_neg w.1).trans w.2⟩, ?_, rpProj_neg w⟩
        rw [Subtype.dist_eq, dist_eq_norm]
        have h2' : ‖w.1 - -v₀.1‖ < 1 / 2 := by rwa [Subtype.dist_eq, dist_eq_norm] at h2
        change ‖-w.1 - v₀.1‖ < 1 / 2
        rwa [show -w.1 - v₀.1 = -(w.1 - -v₀.1) by abel, norm_neg]
  rw [hpre]; exact Metric.isOpen_ball.union Metric.isOpen_ball

lemma not_both_balls {v₀ a : SLp} (h1 : dist a v₀ < 1 / 2)
    (h2 : dist (⟨-a.1, (norm_neg a.1).trans a.2⟩ : SLp) v₀ < 1 / 2) : False := by
  have htwo : (2 : ℝ) = ‖a.1 + a.1‖ := by
    rw [← two_smul ℝ a.1, norm_smul, Real.norm_ofNat, a.2, mul_one]
  have hlt : ‖a.1 + a.1‖ < 1 := calc
    ‖a.1 + a.1‖ = ‖(a.1 - v₀.1) - (-a.1 - v₀.1)‖ := by congr 1; abel
    _ ≤ ‖a.1 - v₀.1‖ + ‖-a.1 - v₀.1‖ := norm_sub_le _ _
    _ < 1 / 2 + 1 / 2 := add_lt_add
        (by rwa [Subtype.dist_eq, dist_eq_norm] at h1)
        (by rwa [Subtype.dist_eq, dist_eq_norm] at h2)
    _ = 1 := by norm_num
  linarith

/-- Clean local section via `Classical.choose` on the unique representative in `B(v₀, 1/2)`. -/
noncomputable def rpLocSec' (v₀ : SLp)
    (y : ↥(rpProj '' Metric.ball v₀ (1 / 2 : ℝ))) : SLp :=
  y.2.choose

lemma rpLocSec'_spec (v₀ : SLp) (y : ↥(rpProj '' Metric.ball v₀ (1 / 2 : ℝ))) :
    dist (rpLocSec' v₀ y) v₀ < 1 / 2 ∧ rpProj (rpLocSec' v₀ y) = y.1 :=
  y.2.choose_spec

lemma rpLocSec'_eq {v₀ u : SLp} (hu : dist u v₀ < 1 / 2)
    {y : ↥(rpProj '' Metric.ball v₀ (1 / 2 : ℝ))} (hy : rpProj u = y.1) :
    rpLocSec' v₀ y = u := by
  obtain ⟨hd, hp⟩ := rpLocSec'_spec v₀ y
  exact slp_eq_of_rpProj_eq_of_close (hp.trans hy.symm)
    (lt_of_le_of_lt (dist_triangle_right _ _ v₀) (by linarith))

lemma rpLocSec'_continuous (v₀ : SLp) : Continuous (rpLocSec' v₀) := by
  let U : Set RPLp := rpProj '' Metric.ball v₀ (1 / 2 : ℝ)
  have hqp : Topology.IsQuotientMap rpProj := isQuotientMap_quot_mk
  have hq : Topology.IsQuotientMap (U.restrictPreimage rpProj) :=
    hqp.restrictPreimage_isOpen (isOpen_rpBall v₀)
  rw [hq.continuous_iff]
  refine continuous_iff_continuousAt.mpr fun w => ?_
  obtain ⟨u, hu, hup⟩ := w.2
  rcases (rpProj_eq_iff u w.1).mp hup with heq | hneg
  · have hw1 : dist w.1 v₀ < 1 / 2 := by rwa [show w.1 = u from Subtype.ext heq]
    have hev : (fun z : ↥(rpProj ⁻¹' U) => z.1) =ᶠ[nhds w]
        (rpLocSec' v₀ ∘ U.restrictPreimage rpProj) := by
      filter_upwards [(continuous_subtype_val.continuousAt (x := w)).eventually
        (Metric.isOpen_ball.mem_nhds hw1)] with z (hz : dist z.1 v₀ < 1 / 2)
      exact (rpLocSec'_eq hz rfl).symm
    exact (continuous_subtype_val.continuousAt (x := w)).congr hev
  · let negSLp : SLp → SLp := fun z => ⟨-z.1, (norm_neg z.1).trans z.2⟩
    have hneg_c : Continuous negSLp :=
      (continuous_neg.comp continuous_subtype_val).subtype_mk _
    have hw2 : dist (negSLp w.1) v₀ < 1 / 2 := by
      have he : negSLp w.1 = u :=
        Subtype.ext (show -w.1.1 = u.1 by rw [hneg, neg_neg])
      rwa [he]
    have hev : (negSLp ∘ (Subtype.val : ↥(rpProj ⁻¹' U) → SLp)) =ᶠ[nhds w]
        (rpLocSec' v₀ ∘ U.restrictPreimage rpProj) := by
      filter_upwards [((hneg_c.comp continuous_subtype_val).continuousAt (x := w)).eventually
        (Metric.isOpen_ball.mem_nhds hw2)] with z hz
      exact (rpLocSec'_eq (u := negSLp z.1) hz (rpProj_neg z.1)).symm
    exact ((hneg_c.comp continuous_subtype_val).continuousAt (x := w)).congr hev

lemma slp_lift_unique {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z]
    {g₁ g₂ : Z → SLp} (hc₁ : Continuous g₁) (hc₂ : Continuous g₂)
    (hp : ∀ z, rpProj (g₁ z) = rpProj (g₂ z)) {z₀ : Z} (h0 : g₁ z₀ = g₂ z₀) :
    g₁ = g₂ := by
  let S : Set Z := { z | g₁ z = g₂ z }
  have hcl : IsClosed S := isClosed_eq hc₁ hc₂
  have hop : IsOpen S := isOpen_iff_mem_nhds.mpr fun z (hz : g₁ z = g₂ z) => by
    filter_upwards [(hc₁.continuousAt.dist hc₂.continuousAt).eventually
      (Iio_mem_nhds (by simp [hz] : dist (g₁ z) (g₂ z) < 2))] with x hx
    exact slp_eq_of_rpProj_eq_of_close (hp x) hx
  have huniv : S = Set.univ := (isClopen_iff.mp ⟨hcl, hop⟩).resolve_left
    (Set.nonempty_iff_ne_empty.mp ⟨z₀, h0⟩)
  funext z; exact show z ∈ S from huniv ▸ Set.mem_univ z

noncomputable def liftOnBall {Z : Type} [TopologicalSpace Z] {F : Z → RPLp} (hF : Continuous F)
    (v : SLp) (hv : ∀ z, F z ∈ rpProj '' Metric.ball v (1 / 2 : ℝ))
    (z₀ : Z) (w₀ : SLp) (hw₀ : rpProj w₀ = F z₀) :
    { G : Z → SLp // Continuous G ∧ (∀ z, rpProj (G z) = F z) ∧ G z₀ = w₀ } :=
  let G0 : Z → SLp := fun z => rpLocSec' v ⟨F z, hv z⟩
  have hG0c : Continuous G0 := (rpLocSec'_continuous v).comp (hF.subtype_mk hv)
  have hG0p : ∀ z, rpProj (G0 z) = F z := fun z => (rpLocSec'_spec v ⟨F z, hv z⟩).2
  open scoped Classical in
  if heq : G0 z₀ = w₀ then ⟨G0, hG0c, hG0p, heq⟩
  else
    ⟨fun z => ⟨-(G0 z).1, (norm_neg _).trans (G0 z).2⟩,
      (continuous_neg.comp (continuous_subtype_val.comp hG0c)).subtype_mk _,
      fun z => (rpProj_neg (G0 z)).trans (hG0p z),
      by
        rcases (rpProj_eq_iff (G0 z₀) w₀).mp ((hG0p z₀).trans hw₀.symm) with h1 | h2
        · exact False.elim (heq (Subtype.ext h1.symm))
        · exact Subtype.ext h2.symm⟩

lemma contOn_of_sub {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {F : X → Y} {g : ↥S → Y} (hg : Continuous g) (heq : ∀ x : ↥S, F x.1 = g x) :
    ContinuousOn F S :=
  continuousOn_iff_continuous_domRestrict.mpr (hg.congr fun x => (heq x).symm)

lemma continuous_of_le_ge_glue {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : X → ℝ} (hφ : Continuous φ) (c : ℝ) {G : X → Y}
    (h1 : ContinuousOn G { x | φ x ≤ c }) (h2 : ContinuousOn G { x | c ≤ φ x }) :
    Continuous G := by
  have hC1 : IsClosed { x : X | φ x ≤ c } := isClosed_le hφ continuous_const
  have hC2 : IsClosed { x : X | c ≤ φ x } := isClosed_le continuous_const hφ
  refine continuous_iff_continuousAt.mpr fun q => ?_
  rcases lt_trichotomy (φ q) c with hlt | heq | hgt
  · exact (h1 q (le_of_lt hlt)).continuousAt
      (Filter.mem_of_superset (hC2.isOpen_compl.mem_nhds (not_le.mpr hlt))
        fun x (hx : ¬ c ≤ φ x) => le_of_lt (lt_of_not_ge hx))
  · intro U hU
    obtain ⟨V1, hV1, hs1⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      ((h1 q (le_of_eq heq)).preimage_mem_nhdsWithin hU)
    obtain ⟨V2, hV2, hs2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      ((h2 q (le_of_eq heq.symm)).preimage_mem_nhdsWithin hU)
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (Filter.inter_mem hV1 hV2) fun x hx12 => ?_
    obtain ⟨hx1, hx2⟩ := hx12
    rcases le_total (φ x) c with hx | hx
    · exact hs1 ⟨hx1, hx⟩
    · exact hs2 ⟨hx2, hx⟩
  · exact (h2 q (le_of_lt hgt)).continuousAt
      (Filter.mem_of_superset (hC1.isOpen_compl.mem_nhds (not_le.mpr hgt))
        fun x (hx : ¬ φ x ≤ c) => le_of_lt (lt_of_not_ge hx))

lemma unitInterval_seg_preconnected {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    PreconnectedSpace ↥{ t : ↥unitInterval | a ≤ t.1 ∧ t.1 ≤ b } := by
  refine isPreconnected_iff_preconnectedSpace.mp ?_
  have heq : Subtype.val '' { t : ↥unitInterval | a ≤ t.1 ∧ t.1 ≤ b } = Set.Icc a b := by
    ext x; simp only [Set.mem_image, Set.mem_Icc]
    change (∃ t : ↥unitInterval, (a ≤ t.1 ∧ t.1 ≤ b) ∧ t.1 = x) ↔ a ≤ x ∧ x ≤ b
    exact ⟨fun ⟨t, ht, htx⟩ => htx ▸ ht,
      fun hx => ⟨⟨x, le_trans ha hx.1, le_trans hx.2 hb⟩, hx, rfl⟩⟩
  exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp (heq ▸ isPreconnected_Icc)

lemma slp_lift_square {F : ↥unitInterval × ↥unitInterval → RPLp} (hF : Continuous F)
    (w₀ : SLp) (hw₀ : rpProj w₀ = F (0, 0)) :
    ∃ G : ↥unitInterval × ↥unitInterval → SLp,
      Continuous G ∧ (∀ p, rpProj (G p) = F p) ∧ G (0, 0) = w₀ := by
  have hcov : ∀ p : ↥unitInterval × ↥unitInterval, ∃ δ : ℝ, 0 < δ ∧ ∃ v : SLp,
      ∀ q, dist q p < δ → F q ∈ rpProj '' Metric.ball v (1 / 2 : ℝ) := fun p => by
    obtain ⟨v, hv⟩ : ∃ v : SLp, F p = rpProj v := Quot.inductionOn (F p) fun v => ⟨v, rfl⟩
    have hmem : F p ∈ rpProj '' Metric.ball v (1 / 2 : ℝ) :=
      ⟨v, Metric.mem_ball_self (by norm_num), hv.symm⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
      (hF.continuousAt.preimage_mem_nhds ((isOpen_rpBall v).mem_nhds hmem))
    exact ⟨δ, hδ, v, fun q hq => hsub hq⟩
  choose δ hδ vpt hvpt using hcov
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover
    (fun p => Metric.ball p (δ p / 2)) (fun _ => Metric.isOpen_ball)
    (fun p _ => Set.mem_iUnion.mpr ⟨p, Metric.mem_ball_self (half_pos (hδ p))⟩)
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hScov (Set.mem_univ ((0, 0) : ↥unitInterval × ↥unitInterval))
    simp [hemp] at this
  let δ₀ : ℝ := S.inf' hSne fun p => δ p / 2
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hSne).mpr fun p _ => half_pos (hδ p)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ₀)
  have hMpos : 0 < M := Nat.pos_of_ne_zero fun h0 => by
    simp [h0] at hM; linarith [one_div_pos.mpr hδ₀]
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hMstep : (1 : ℝ) / M < δ₀ := by
    rw [div_lt_iff₀ hM0]; have := (div_lt_iff₀ hδ₀).mp hM; rwa [mul_comm]
  let mkI : ∀ k : ℕ, k ≤ M → ↥unitInterval := fun k hk =>
    ⟨(k : ℝ) / M, ⟨by positivity, (div_le_one hM0).mpr (by exact_mod_cast hk)⟩⟩
  have hsub_ball : ∀ a b : ℕ, a < M → b < M → ∃ v : SLp,
      ∀ p : ↥unitInterval × ↥unitInterval,
        (a : ℝ) / M ≤ p.1.1 ∧ p.1.1 ≤ ((a + 1 : ℕ) : ℝ) / M →
        (b : ℝ) / M ≤ p.2.1 ∧ p.2.1 ≤ ((b + 1 : ℕ) : ℝ) / M →
        F p ∈ rpProj '' Metric.ball v (1 / 2 : ℝ) := by
    intro a b ha hb
    let p₀ : ↥unitInterval × ↥unitInterval := (mkI a (le_of_lt ha), mkI b (le_of_lt hb))
    obtain ⟨c, hcS, hcp⟩ := Set.mem_iUnion₂.mp (hScov (Set.mem_univ p₀))
    refine ⟨vpt c, fun p hp1 hp2 => hvpt c p ?_⟩
    have hd1 : |p.1.1 - p₀.1.1| ≤ 1 / M := by
      rw [abs_le]; dsimp [p₀, mkI]; constructor
      · have hpos : (0 : ℝ) < 1 / M := by positivity
        linarith [hp1.1]
      · have h := hp1.2; push_cast at h; rw [add_div] at h; linarith
    have hd2 : |p.2.1 - p₀.2.1| ≤ 1 / M := by
      rw [abs_le]; dsimp [p₀, mkI]; constructor
      · have hpos : (0 : ℝ) < 1 / M := by positivity
        linarith [hp2.1]
      · have h := hp2.2; push_cast at h; rw [add_div] at h; linarith
    have hdp : dist p p₀ < δ₀ := lt_of_le_of_lt (max_le hd1 hd2) hMstep
    have hδc : δ₀ ≤ δ c / 2 := Finset.inf'_le _ hcS
    have hpc : dist p₀ c < δ c / 2 := hcp
    exact lt_of_le_of_lt (dist_triangle p p₀ c) (by linarith)
  have hstep_le : ∀ k : ℕ, (k : ℝ) / M ≤ ((k + 1 : ℕ) : ℝ) / M := fun k =>
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (le_of_lt hM0)
  have hrow : ∀ (a : ℕ) (ha : a < M) (g_left : ↥unitInterval → SLp),
      Continuous g_left → (∀ t, rpProj (g_left t) = F (mkI a (le_of_lt ha), t)) →
      let Ia : Set ↥unitInterval := { s | (a : ℝ) / M ≤ s.1 ∧ s.1 ≤ ((a + 1 : ℕ) : ℝ) / M }
      ∃ G : ↥(Ia ×ˢ (Set.univ : Set ↥unitInterval)) → SLp,
        Continuous G ∧ (∀ q, rpProj (G q) = F q.1) ∧
        ∀ t, G ⟨(mkI a (le_of_lt ha), t), ⟨⟨le_rfl, hstep_le a⟩, trivial⟩⟩ = g_left t := by
    intro a ha g_left hgl_c hgl_p Ia
    have hIa_conn : PreconnectedSpace ↥Ia :=
      unitInterval_seg_preconnected (by positivity) ((div_le_one hM0).mpr (by exact_mod_cast ha))
    have hcell : ∀ (k : ℕ) (hk : k ≤ M),
        let Jk : Set ↥unitInterval := { t | t.1 ≤ (k : ℝ) / M }
        ∃ G : ↥(Ia ×ˢ Jk) → SLp, Continuous G ∧ (∀ q, rpProj (G q) = F q.1) ∧
          ∀ (t : ↥unitInterval) (ht : t ∈ Jk),
            G ⟨(mkI a (le_of_lt ha), t), ⟨⟨le_rfl, hstep_le a⟩, ht⟩⟩ = g_left t := by
      intro k hk; induction k with
      | zero =>
        intro J0
        obtain ⟨v, hv⟩ := hsub_ball a 0 ha hMpos
        have h0mem : (0 : ↥unitInterval) ∈ J0 := by
          change (0 : ℝ) ≤ ((0 : ℕ) : ℝ) / M; simp
        let q0 : ↥(Ia ×ˢ J0) := ⟨(mkI a (le_of_lt ha), 0), ⟨⟨le_rfl, hstep_le a⟩, h0mem⟩⟩
        obtain ⟨G, hGc, hGp, hG0⟩ := liftOnBall (hF.comp continuous_subtype_val) v
          (fun q => hv q.1 q.2.1 ⟨by simpa using q.1.2.2.1,
            le_trans (show q.1.2.1 ≤ ((0 : ℕ) : ℝ) / M from q.2.2)
              (hstep_le 0)⟩)
          q0 (g_left 0) (hgl_p 0)
        refine ⟨G, hGc, hGp, fun t ht => ?_⟩
        have ht' : t.1 ≤ 0 := by have h : t.1 ≤ ((0 : ℕ) : ℝ) / M := ht; simpa using h
        have ht0 : t = 0 := Subtype.ext (le_antisymm ht' t.2.1)
        subst ht0; exact hG0
      | succ b ih =>
        intro Jb1
        obtain ⟨G1, hG1c, hG1p, hG1l⟩ := ih (le_of_lt hk)
        obtain ⟨v, hv⟩ := hsub_ball a b ha hk
        let Jseg : Set ↥unitInterval := { t | (b : ℝ) / M ≤ t.1 ∧ t.1 ≤ ((b + 1 : ℕ) : ℝ) / M }
        have hJseg_conn : PreconnectedSpace ↥Jseg := unitInterval_seg_preconnected
          (by positivity) ((div_le_one hM0).mpr (by exact_mod_cast hk))
        let q0 : ↥(Ia ×ˢ Jseg) :=
          ⟨(mkI a (le_of_lt ha), mkI b (le_of_lt hk)), ⟨⟨le_rfl, hstep_le a⟩, le_rfl, hstep_le b⟩⟩
        obtain ⟨G2, hG2c, hG2p, hG20⟩ := liftOnBall (hF.comp continuous_subtype_val) v
          (fun q => hv q.1 q.2.1 q.2.2) q0 (g_left (mkI b (le_of_lt hk))) (hgl_p _)
        have hG2l : ∀ t : ↥Jseg,
            G2 ⟨(mkI a (le_of_lt ha), t.1), ⟨⟨le_rfl, hstep_le a⟩, t.2⟩⟩ = g_left t.1 :=
          fun t => by
            have : PreconnectedSpace ↥Jseg := hJseg_conn
            exact congrFun (slp_lift_unique
              (g₁ := fun u : ↥Jseg => G2 ⟨(mkI a (le_of_lt ha), u.1), ⟨⟨le_rfl, hstep_le a⟩, u.2⟩⟩)
              (g₂ := fun u : ↥Jseg => g_left u.1)
              (hG2c.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _))
              (hgl_c.comp continuous_subtype_val)
              (fun u => (hG2p _).trans (hgl_p u.1).symm)
              (z₀ := (⟨mkI b (le_of_lt hk), le_rfl, hstep_le b⟩ : ↥Jseg)) hG20) t
        have hover : ∀ s : ↥Ia,
            G1 ⟨(s.1, mkI b (le_of_lt hk)), ⟨s.2, show (b : ℝ) / M ≤ (b : ℝ) / M from le_rfl⟩⟩ =
            G2 ⟨(s.1, mkI b (le_of_lt hk)), ⟨s.2, le_rfl, hstep_le b⟩⟩ :=
          fun s => by
            have : PreconnectedSpace ↥Ia := hIa_conn
            exact congrFun (slp_lift_unique
              (g₁ := fun u : ↥Ia =>
                G1 ⟨(u.1, mkI b (le_of_lt hk)), ⟨u.2, show (b : ℝ) / M ≤ (b : ℝ) / M from le_rfl⟩⟩)
              (g₂ := fun u : ↥Ia =>
                G2 ⟨(u.1, mkI b (le_of_lt hk)), ⟨u.2, le_rfl, hstep_le b⟩⟩)
              (hG1c.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))
              (hG2c.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))
              (fun u => (hG1p ⟨(u.1, mkI b (le_of_lt hk)),
                  ⟨u.2, show (b : ℝ) / M ≤ (b : ℝ) / M from le_rfl⟩⟩).trans
                (hG2p ⟨(u.1, mkI b (le_of_lt hk)), ⟨u.2, le_rfl, hstep_le b⟩⟩).symm)
              (z₀ := (⟨mkI a (le_of_lt ha), le_rfl, hstep_le a⟩ : ↥Ia))
              ((hG1l (mkI b (le_of_lt hk)) (show (b : ℝ) / M ≤ (b : ℝ) / M from le_rfl)).trans
                hG20.symm)) s
        let G : ↥(Ia ×ˢ Jb1) → SLp := fun q =>
          if h : q.1.2.1 ≤ (b : ℝ) / M then G1 ⟨q.1, ⟨q.2.1, h⟩⟩
          else G2 ⟨q.1, ⟨q.2.1, le_of_not_ge h, q.2.2⟩⟩
        have hGc : Continuous G := continuous_of_le_ge_glue
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) ((b : ℝ) / M)
          (by
            let emb1 : ↥{ q : ↥(Ia ×ˢ Jb1) | q.1.2.1 ≤ (b : ℝ) / M } →
                ↥(Ia ×ˢ { t : ↥unitInterval | t.1 ≤ (b : ℝ) / M }) :=
              fun q => ⟨q.1.1, ⟨q.1.2.1, q.2⟩⟩
            have he1 : Continuous emb1 :=
              (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
            exact contOn_of_sub (hG1c.comp he1) fun q => dif_pos q.2)
          (by
            let emb2 : ↥{ q : ↥(Ia ×ˢ Jb1) | (b : ℝ) / M ≤ q.1.2.1 } → ↥(Ia ×ˢ Jseg) :=
              fun q => ⟨q.1.1, ⟨q.1.2.1, q.2, q.1.2.2⟩⟩
            have he2 : Continuous emb2 :=
              (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
            exact contOn_of_sub (hG2c.comp he2) fun ⟨q, hq⟩ => by
              dsimp only [G, emb2, Function.comp_apply]; split_ifs with hle
              · have htb : q.1.2 = mkI b (le_of_lt hk) := Subtype.ext (le_antisymm hle hq)
                have h1e : (⟨q.1, ⟨q.2.1, hle⟩⟩ :
                    ↥(Ia ×ˢ { t : ↥unitInterval | t.1 ≤ (b : ℝ) / M })) =
                    ⟨(q.1.1, mkI b (le_of_lt hk)),
                      ⟨q.2.1, show (b : ℝ) / M ≤ (b : ℝ) / M from le_rfl⟩⟩ :=
                  Subtype.ext (Prod.ext rfl htb)
                have h2e : (⟨q.1, ⟨q.2.1, hq, q.2.2⟩⟩ : ↥(Ia ×ˢ Jseg)) =
                    ⟨(q.1.1, mkI b (le_of_lt hk)), ⟨q.2.1, le_rfl, hstep_le b⟩⟩ :=
                  Subtype.ext (Prod.ext rfl htb)
                rw [h1e, h2e]; exact hover ⟨q.1.1, q.2.1⟩
              · rfl)
        exact ⟨G, hGc, fun q => by dsimp [G]; split_ifs <;> [exact hG1p _; exact hG2p _],
          fun t ht => by
            dsimp only [G]; split_ifs with hle
            · exact hG1l t hle
            · exact hG2l ⟨t, le_of_not_ge hle, ht⟩⟩
    obtain ⟨GM, hGMc, hGMp, hGMl⟩ := hcell M le_rfl
    have hJM : ∀ t : ↥unitInterval, t.1 ≤ (M : ℝ) / M := fun t => by
      rw [div_self (ne_of_gt hM0)]; exact t.2.2
    exact ⟨fun q => GM ⟨q.1, ⟨q.2.1, hJM q.1.2⟩⟩,
      hGMc.comp (continuous_subtype_val.subtype_mk _), fun q => hGMp _, fun t => hGMl t (hJM t)⟩
  have hleft0 : ∃ g0 : ↥unitInterval → SLp,
      Continuous g0 ∧ (∀ t, rpProj (g0 t) = F (0, t)) ∧ g0 0 = w₀ := by
    have hstep : ∀ (k : ℕ) (hk : k ≤ M),
        ∃ g : ↥{ t : ↥unitInterval | t.1 ≤ (k : ℝ) / M } → SLp,
          Continuous g ∧ (∀ t, rpProj (g t) = F (0, t.1)) ∧
            g ⟨0, show (0 : ℝ) ≤ (k : ℝ) / M by positivity⟩ = w₀ := by
      intro k hk; induction k with
      | zero =>
        exact ⟨fun _ => w₀, continuous_const, fun t => by
          have ht : t.1 = 0 := Subtype.ext (le_antisymm (by simpa using t.2) t.1.2.1)
          rw [ht, hw₀], rfl⟩
      | succ b ih =>
        obtain ⟨g1, hg1c, hg1p, hg10⟩ := ih (le_of_lt hk)
        obtain ⟨v, hv⟩ := hsub_ball 0 b hMpos hk
        let J2 : Set ↥unitInterval := { t | (b : ℝ) / M ≤ t.1 ∧ t.1 ≤ ((b + 1 : ℕ) : ℝ) / M }
        let tb : ↥J2 := ⟨mkI b (le_of_lt hk), le_rfl, hstep_le b⟩
        obtain ⟨g2, hg2c, hg2p, hg2b⟩ := liftOnBall
          (hF.comp (continuous_const.prodMk continuous_subtype_val)) v
          (fun t => hv (0, t.1) ⟨by simp, show (0 : ℝ) ≤ ((0 + 1 : ℕ) : ℝ) / M by positivity⟩ t.2)
          tb (g1 ⟨mkI b (le_of_lt hk), show (b : ℝ) / M ≤ (b : ℝ) / M from le_rfl⟩) (hg1p _)
        let g : ↥{ t : ↥unitInterval | t.1 ≤ ((b + 1 : ℕ) : ℝ) / M } → SLp := fun t =>
          if h : t.1.1 ≤ (b : ℝ) / M then g1 ⟨t.1, h⟩ else g2 ⟨t.1, le_of_not_ge h, t.2⟩
        have hgc : Continuous g := continuous_of_le_ge_glue
          (continuous_subtype_val.comp continuous_subtype_val) ((b : ℝ) / M)
          (contOn_of_sub
            (hg1c.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
              fun x => x.2)) fun x => dif_pos x.2)
          (contOn_of_sub
            (hg2c.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
              fun x => ⟨x.2, x.1.2⟩)) fun ⟨x, hx⟩ => by
              dsimp only [g, Function.comp_apply]; split_ifs with hle
              · have htx : x.1 = mkI b (le_of_lt hk) := Subtype.ext (le_antisymm hle hx)
                have he1 : (⟨x.1, hle⟩ : ↥{ t : ↥unitInterval | t.1 ≤ (b : ℝ) / M }) =
                    ⟨mkI b (le_of_lt hk), show (b : ℝ) / M ≤ (b : ℝ) / M from le_rfl⟩ :=
                  Subtype.ext htx
                have he2 : (⟨x.1, hx, x.2⟩ : ↥J2) = tb := Subtype.ext htx
                rw [he1, he2, hg2b]
              · rfl)
        exact ⟨g, hgc, fun t => by dsimp [g]; split_ifs <;> [exact hg1p _; exact hg2p _],
          by dsimp only [g]
             rw [dif_pos (show (0 : ↥unitInterval).1 ≤ (b : ℝ) / M by change (0 : ℝ) ≤ _; positivity)]
             exact hg10⟩
    obtain ⟨gM, hgMc, hgMp, hgM0⟩ := hstep M le_rfl
    have hall : ∀ t : ↥unitInterval, t.1 ≤ (M : ℝ) / M := fun t => by
      rw [div_self (ne_of_gt hM0)]; exact t.2.2
    exact ⟨fun t => gM ⟨t, hall t⟩, hgMc.comp (continuous_id.subtype_mk hall),
      fun t => hgMp _, hgM0⟩
  obtain ⟨g0, hg0c, hg0p, hg00⟩ := hleft0
  have hstrips : ∀ (k : ℕ) (hk : k ≤ M),
      let Sk : Set (↥unitInterval × ↥unitInterval) := { p | p.1.1 ≤ (k : ℝ) / M }
      ∃ G : ↥Sk → SLp, Continuous G ∧ (∀ q, rpProj (G q) = F q.1) ∧
        G ⟨(0, 0), show (0 : ℝ) ≤ (k : ℝ) / M by positivity⟩ = w₀ := by
    intro k hk; induction k with
    | zero =>
      intro S0
      refine ⟨fun q => g0 q.1.2, hg0c.comp (continuous_snd.comp continuous_subtype_val),
        fun q => ?_, hg00⟩
      have hs' : q.1.1.1 ≤ 0 := by have h : q.1.1.1 ≤ ((0 : ℕ) : ℝ) / M := q.2; simpa using h
      have hs0 : q.1.1 = 0 := Subtype.ext (le_antisymm hs' q.1.1.2.1)
      rw [hg0p]; congr 1; exact Prod.ext hs0.symm rfl
    | succ a ih =>
      intro Sa1
      obtain ⟨G1, hG1c, hG1p, hG10⟩ := ih (le_of_lt hk)
      let g_mid : ↥unitInterval → SLp := fun t =>
        G1 ⟨(mkI a (le_of_lt hk), t), show (a : ℝ) / M ≤ (a : ℝ) / M from le_rfl⟩
      obtain ⟨G2, hG2c, hG2p, hG2l⟩ := hrow a hk g_mid
        (hG1c.comp ((continuous_const.prodMk continuous_id).subtype_mk _)) (fun _ => hG1p _)
      let G : ↥Sa1 → SLp := fun q =>
        if h : q.1.1.1 ≤ (a : ℝ) / M then G1 ⟨q.1, h⟩
        else G2 ⟨q.1, ⟨⟨le_of_not_ge h, q.2⟩, trivial⟩⟩
      have hGc : Continuous G := continuous_of_le_ge_glue
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) ((a : ℝ) / M)
          (contOn_of_sub
            (hG1c.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
              fun q => q.2)) fun q => dif_pos q.2)
          (contOn_of_sub
            (hG2c.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
              fun q => ⟨⟨q.2, q.1.2⟩, trivial⟩)) fun ⟨x, hx⟩ => by
            dsimp only [G, Function.comp_apply]; split_ifs with hle
            · have hsx : x.1.1 = mkI a (le_of_lt hk) := Subtype.ext (le_antisymm hle hx)
              have he1 : (⟨x.1, hle⟩ : ↥{ p : ↥unitInterval × ↥unitInterval |
                  p.1.1 ≤ (a : ℝ) / M }) = ⟨(mkI a (le_of_lt hk), x.1.2), show (a : ℝ) / M ≤ (a : ℝ) / M from le_rfl⟩ :=
                Subtype.ext (Prod.ext hsx rfl)
              have he2 : (⟨x.1, ⟨⟨hx, x.2⟩, trivial⟩⟩ : ↥({ s : ↥unitInterval | (a : ℝ) / M ≤ s.1 ∧ s.1 ≤ ((a + 1 : ℕ) : ℝ) / M } ×ˢ Set.univ)) =
                  ⟨(mkI a (le_of_lt hk), x.1.2), ⟨⟨le_rfl, hstep_le a⟩, trivial⟩⟩ :=
                Subtype.ext (Prod.ext hsx rfl)
              rw [he1, he2, hG2l x.1.2]
            · rfl)
      exact ⟨G, hGc, fun q => by dsimp [G]; split_ifs <;> [exact hG1p _; exact hG2p _],
        by dsimp only [G]
           rw [dif_pos (show (0 : ↥unitInterval).1 ≤ (a : ℝ) / M by change (0 : ℝ) ≤ _; positivity)]
           exact hG10⟩
  obtain ⟨GM, hGMc, hGMp, hGM0⟩ := hstrips M le_rfl
  have hall : ∀ p : ↥unitInterval × ↥unitInterval, p.1.1 ≤ (M : ℝ) / M := fun p => by
    rw [div_self (ne_of_gt hM0)]; exact p.1.2.2
  exact ⟨fun p => GM ⟨p, hall p⟩, hGMc.comp (continuous_id.subtype_mk hall),
    fun p => hGMp _, hGM0⟩

lemma slp_lift_sphere2 {β : EucSphere 3 → RPLp} (hβ : Continuous β) :
    ∃ βt : EucSphere 3 → SLp, Continuous βt ∧ ∀ z, rpProj (βt z) = β z := by
  let Φ : ↥unitInterval × ↥unitInterval → EucSphere 3 := fun ⟨s, t⟩ =>
    ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.cos (Real.pi * s.1),
          Real.sin (Real.pi * s.1) * Real.cos (2 * Real.pi * t.1),
          Real.sin (Real.pi * s.1) * Real.sin (2 * Real.pi * t.1)], by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin 3,
          ‖(![Real.cos (Real.pi * s.1),
              Real.sin (Real.pi * s.1) * Real.cos (2 * Real.pi * t.1),
              Real.sin (Real.pi * s.1) * Real.sin (2 * Real.pi * t.1)] : Fin 3 → ℝ) i‖ ^ 2 = 1 := by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Real.norm_eq_abs, sq_abs]
        have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * t.1)
        have h2 := Real.cos_sq_add_sin_sq (Real.pi * s.1)
        calc Real.cos (Real.pi * s.1) ^ 2 +
              (Real.sin (Real.pi * s.1) * Real.cos (2 * Real.pi * t.1)) ^ 2 +
              (Real.sin (Real.pi * s.1) * Real.sin (2 * Real.pi * t.1)) ^ 2
            = Real.cos (Real.pi * s.1) ^ 2 + Real.sin (Real.pi * s.1) ^ 2 *
                (Real.cos (2 * Real.pi * t.1) ^ 2 + Real.sin (2 * Real.pi * t.1) ^ 2) := by ring
          _ = 1 := by rw [h1, mul_one, h2]
      exact Real.sqrt_eq_one.mpr hsq⟩
  have hΦc : Continuous Φ :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i <;> dsimp <;> fun_prop)).subtype_mk _
  have hΦsurj : Function.Surjective Φ := fun z => by
    have hnorm : z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 = 1 := by
      have hz := Metric.mem_sphere.mp z.2
      rw [dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hz
      simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hz
    have hz0 : z.1 0 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by nlinarith [sq_nonneg (z.1 1), sq_nonneg (z.1 2)],
       by nlinarith [sq_nonneg (z.1 1), sq_nonneg (z.1 2)]⟩
    let s : ↥unitInterval := ⟨Real.arccos (z.1 0) / Real.pi,
      ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_nonneg,
       (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩⟩
    have hcs : Real.cos (Real.pi * s.1) = z.1 0 := by
      dsimp [s]; rw [mul_div_cancel₀ _ (ne_of_gt Real.pi_pos), Real.cos_arccos hz0.1 hz0.2]
    have hss : Real.sin (Real.pi * s.1) = Real.sqrt (1 - z.1 0 ^ 2) := by
      dsimp [s]; rw [mul_div_cancel₀ _ (ne_of_gt Real.pi_pos), Real.sin_arccos]
    let r : ℝ := Real.sqrt (1 - z.1 0 ^ 2)
    have hr2 : r ^ 2 = z.1 1 ^ 2 + z.1 2 ^ 2 := by
      dsimp [r]; rw [Real.sq_sqrt (by nlinarith [hz0.1, hz0.2])]; linarith
    by_cases hr0 : r = 0
    · have hz12 : z.1 1 = 0 ∧ z.1 2 = 0 := by
        rw [hr0, zero_pow two_ne_zero] at hr2
        exact ⟨by nlinarith [sq_nonneg (z.1 1), sq_nonneg (z.1 2)],
               by nlinarith [sq_nonneg (z.1 1), sq_nonneg (z.1 2)]⟩
      refine ⟨(s, 0), Subtype.ext ?_⟩; ext i; fin_cases i <;>
        simp [Φ, hcs, hss, show Real.sqrt (1 - z.1 0 ^ 2) = 0 from hr0, hz12.1, hz12.2]
    · let x1 := z.1 1 / r; let x2 := z.1 2 / r
      have hx12 : x1 ^ 2 + x2 ^ 2 = 1 := by
        dsimp [x1, x2]; rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero 2 hr0)]
      have hx1 : x1 ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by nlinarith [sq_nonneg x2], by nlinarith [sq_nonneg x2]⟩
      have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
      let θ := Real.arccos x1 / (2 * Real.pi)
      have hθ0 : 0 ≤ θ := div_nonneg (Real.arccos_nonneg _) (le_of_lt h2p)
      have hθ1 : θ ≤ 1 := (div_le_one h2p).mpr
        (le_trans (Real.arccos_le_pi _) (by linarith [Real.pi_pos]))
      let t : ↥unitInterval := if 0 ≤ x2 then ⟨θ, hθ0, hθ1⟩
        else ⟨1 - θ, sub_nonneg.mpr hθ1, sub_le_self 1 hθ0⟩
      have hct : Real.cos (2 * Real.pi * t.1) = x1 := by
        dsimp [t]; split_ifs
        · dsimp [θ]; rw [mul_div_cancel₀ _ (ne_of_gt h2p), Real.cos_arccos hx1.1 hx1.2]
        · dsimp [θ]; rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt h2p),
            Real.cos_two_pi_sub, Real.cos_arccos hx1.1 hx1.2]
      have hst : Real.sin (2 * Real.pi * t.1) = x2 := by
        have hsin_a : Real.sin (Real.arccos x1) = |x2| := by
          rw [Real.sin_arccos, show 1 - x1 ^ 2 = x2 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
        dsimp [t]; split_ifs with h2
        · dsimp [θ]; rw [mul_div_cancel₀ _ (ne_of_gt h2p), hsin_a, abs_of_nonneg h2]
        · dsimp [θ]; rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt h2p),
            show 2 * Real.pi - Real.arccos x1 = -Real.arccos x1 + 2 * Real.pi by ring,
            Real.sin_add_two_pi, Real.sin_neg, hsin_a, abs_of_neg (lt_of_not_ge h2), neg_neg]
      refine ⟨(s, t), Subtype.ext ?_⟩; ext i; fin_cases i
      · simp [Φ, hcs]
      · simp [Φ, hss, hct]; exact mul_div_cancel₀ (z.1 1) hr0
      · simp [Φ, hss, hst]; exact mul_div_cancel₀ (z.1 2) hr0
  have hΦq : Topology.IsQuotientMap Φ := (hΦc.isClosedMap).isQuotientMap hΦc hΦsurj
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : SLp, rpProj w₀ = β (Φ (0, 0)) :=
    Quot.inductionOn (β (Φ (0, 0))) fun v => ⟨v, rfl⟩
  obtain ⟨G, hGc, hGp, _⟩ := slp_lift_square (hβ.comp hΦc) w₀ hw₀
  have hnorth : ∀ t : ↥unitInterval, G (0, t) = G (0, 0) := fun t => by
    have hΦ0 : ∀ u : ↥unitInterval, Φ (0, u) = Φ (0, 0) := fun u => by
      apply Subtype.ext; ext i; fin_cases i <;> simp [Φ]
    exact congrFun (slp_lift_unique (hGc.comp (continuous_const.prodMk continuous_id))
      continuous_const (fun u => (hGp (0, u)).trans ((congrArg β (hΦ0 u)).trans (hGp (0, 0)).symm))
      (z₀ := 0) rfl) t
  have hsouth : ∀ t : ↥unitInterval, G (1, t) = G (1, 0) := fun t => by
    have hΦ1 : ∀ u : ↥unitInterval, Φ (1, u) = Φ (1, 0) := fun u => by
      apply Subtype.ext; ext i; fin_cases i <;> simp [Φ]
    exact congrFun (slp_lift_unique (hGc.comp (continuous_const.prodMk continuous_id))
      continuous_const (fun u => (hGp (1, u)).trans ((congrArg β (hΦ1 u)).trans (hGp (1, 0)).symm))
      (z₀ := 0) rfl) t
  have hseam : ∀ s : ↥unitInterval, G (s, 1) = G (s, 0) := fun s => by
    have hΦs : ∀ u : ↥unitInterval, Φ (u, 1) = Φ (u, 0) := fun u => by
      apply Subtype.ext; ext i; fin_cases i <;> simp [Φ]
    exact congrFun (slp_lift_unique (hGc.comp (continuous_id.prodMk continuous_const))
      (hGc.comp (continuous_id.prodMk continuous_const))
      (fun u => (hGp (u, 1)).trans ((congrArg β (hΦs u)).trans (hGp (u, 0)).symm))
      (z₀ := 0) (hnorth 1)) s
  have hcompat : ∀ p q : ↥unitInterval × ↥unitInterval, Φ p = Φ q → G p = G q := by
    rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ hpq
    have h0 : Real.cos (Real.pi * s₁.1) = Real.cos (Real.pi * s₂.1) := by
      simpa [Φ] using congrArg (fun z : EucSphere 3 => z.1 0) hpq
    have hs : s₁ = s₂ := by
      have hinj := Real.strictAntiOn_cos.injOn
        ⟨mul_nonneg Real.pi_nonneg s₁.2.1, mul_le_of_le_one_right Real.pi_nonneg s₁.2.2⟩
        ⟨mul_nonneg Real.pi_nonneg s₂.2.1, mul_le_of_le_one_right Real.pi_nonneg s₂.2.2⟩ h0
      exact Subtype.ext (mul_left_cancel₀ (ne_of_gt Real.pi_pos) hinj)
    subst hs
    by_cases hs0 : s₁ = 0
    · subst hs0; exact (hnorth t₁).trans (hnorth t₂).symm
    · by_cases hs1 : s₁ = 1
      · subst hs1; exact (hsouth t₁).trans (hsouth t₂).symm
      · have hsin_pos : 0 < Real.sin (Real.pi * s₁.1) :=
          Real.sin_pos_of_pos_of_lt_pi
            (mul_pos Real.pi_pos (lt_of_le_of_ne s₁.2.1 (fun h => hs0 (Subtype.ext h.symm))))
            ((mul_lt_iff_lt_one_right Real.pi_pos).mpr
              (lt_of_le_of_ne s₁.2.2 (fun h => hs1 (Subtype.ext h))))
        have hc12 : Real.cos (2 * Real.pi * t₁.1) = Real.cos (2 * Real.pi * t₂.1) :=
          mul_left_cancel₀ (ne_of_gt hsin_pos)
            (by simpa [Φ] using congrArg (fun z : EucSphere 3 => z.1 1) hpq)
        have hs12 : Real.sin (2 * Real.pi * t₁.1) = Real.sin (2 * Real.pi * t₂.1) :=
          mul_left_cancel₀ (ne_of_gt hsin_pos)
            (by simpa [Φ] using congrArg (fun z : EucSphere 3 => z.1 2) hpq)
        have hexp : Complex.exp (↑(2 * Real.pi * t₁.1) * Complex.I) =
            Complex.exp (↑(2 * Real.pi * t₂.1) * Complex.I) := by
          rw [Complex.exp_mul_I, Complex.exp_mul_I]
          simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc12, hs12]
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
        have hkr : t₁.1 - t₂.1 = (k : ℝ) := by
          have hkeq : ((2 * Real.pi * t₁.1 : ℝ) : ℂ) * Complex.I =
              ((2 * Real.pi * t₂.1 + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            push_cast; simpa [add_mul, mul_assoc] using hk
          have hre := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hkeq)
          have h2p : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt (by positivity)
          exact mul_left_cancel₀ h2p (by linarith)
        have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
          have h1' : (-1 : ℤ) ≤ k := by exact_mod_cast (by linarith [t₁.2.1, t₂.2.2] : (-1 : ℝ) ≤ k)
          have h2' : k ≤ 1 := by exact_mod_cast (by linarith [t₁.2.2, t₂.2.1] : (k : ℝ) ≤ 1)
          omega
        rcases hk_cases with rfl | rfl | rfl
        · have hkr' : t₁.1 - t₂.1 = -1 := by simpa using hkr
          have ht1 : t₁ = 0 := Subtype.ext (show t₁.1 = 0 by linarith [t₁.2.1, t₂.2.2])
          have ht2 : t₂ = 1 := Subtype.ext (show t₂.1 = 1 by linarith [t₁.2.1, t₂.2.2])
          subst ht1 ht2; exact (hseam s₁).symm
        · have hkr' : t₁.1 - t₂.1 = 0 := by simpa using hkr
          have ht : t₁ = t₂ := Subtype.ext (by linarith)
          subst ht; rfl
        · have hkr' : t₁.1 - t₂.1 = 1 := by simpa using hkr
          have ht1 : t₁ = 1 := Subtype.ext (show t₁.1 = 1 by linarith [t₁.2.2, t₂.2.1])
          have ht2 : t₂ = 0 := Subtype.ext (show t₂.1 = 0 by linarith [t₁.2.2, t₂.2.1])
          subst ht1 ht2; exact hseam s₁
  let βt : EucSphere 3 → SLp := fun z => G (hΦsurj z).choose
  have hβt_eq : βt ∘ Φ = G := funext fun p => hcompat _ p (hΦsurj (Φ p)).choose_spec
  refine ⟨βt, hΦq.continuous_iff.mpr (hβt_eq.symm ▸ hGc), fun z => by
    have hz := (hΦsurj z).choose_spec
    exact (hGp (hΦsurj z).choose).trans (congrArg β hz)⟩

lemma not_nullhomotopic_of_antipodal_lift {γ : ↥unitInterval → SLp} (hγ : Continuous γ)
    (hne : γ 1 ≠ γ 0) (H : ↥unitInterval × ↥unitInterval → RPLp) (hHc : Continuous H)
    (hH0 : ∀ t, H (0, t) = rpProj (γ t)) (hH1 : ∀ t, H (1, t) = rpProj (γ 0))
    (hHl : ∀ s, H (s, 0) = rpProj (γ 0)) (hHr : ∀ s, H (s, 1) = rpProj (γ 0)) : False := by
  obtain ⟨G, hGc, hGp, hG00⟩ := slp_lift_square hHc (γ 0) (hH0 0).symm
  have hbot : ∀ t, G (0, t) = γ t := fun t =>
    congrFun (slp_lift_unique (hGc.comp (continuous_const.prodMk continuous_id)) hγ
      (fun u => (hGp (0, u)).trans (hH0 u)) (z₀ := 0) hG00) t
  have hleft : ∀ s, G (s, 0) = γ 0 := fun s =>
    congrFun (slp_lift_unique (hGc.comp (continuous_id.prodMk continuous_const)) continuous_const
      (fun u => (hGp (u, 0)).trans (hHl u)) (z₀ := 0) hG00) s
  have htop : ∀ t, G (1, t) = γ 0 := fun t =>
    congrFun (slp_lift_unique (hGc.comp (continuous_const.prodMk continuous_id)) continuous_const
      (fun u => (hGp (1, u)).trans (hH1 u)) (z₀ := 0) (hleft 1)) t
  have hright : ∀ s, G (s, 1) = γ 0 := fun s =>
    congrFun (slp_lift_unique (hGc.comp (continuous_id.prodMk continuous_const)) continuous_const
      (fun u => (hGp (u, 1)).trans (hHr u)) (z₀ := 1) (htop 1)) s
  exact hne ((hbot 1).symm.trans (hright 0))

lemma lpI_norm_sq_vec (v : LpI) : ‖v‖ ^ 2 = ∫ t, (v : ℝ → ℝ) t ^ 2 ∂muI := by
  rw [← @real_inner_self_eq_norm_sq LpI _ _ v, MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change (v : ℝ → ℝ) t * (v : ℝ → ℝ) t = (v : ℝ → ℝ) t ^ 2
  ring

lemma lpI_norm_sq {f : ℝ → ℝ} (hf : MemLp f 2 muI) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, f t ^ 2 ∂muI := by
  rw [lpI_norm_sq_vec]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]

lemma constOneMemLp : MemLp (fun _ : ℝ => (1 : ℝ)) 2 muI := memLp_const (1 : ℝ)

noncomputable def slpOne : SLp :=
  ⟨constOneMemLp.toLp _, by
    have hsq : ‖constOneMemLp.toLp (fun _ : ℝ => (1 : ℝ))‖ ^ 2 = 1 := by
      rw [lpI_norm_sq]; simp [muI, Real.volume_real_Icc]
    nlinarith [norm_nonneg (constOneMemLp.toLp (fun _ : ℝ => (1 : ℝ)))]⟩

noncomputable def slpNegOne : SLp := ⟨-slpOne.1, (norm_neg slpOne.1).trans slpOne.2⟩

lemma slpNegOne_ne_slpOne : slpNegOne ≠ slpOne := by
  intro h
  have hn : ‖slpOne.1 - slpNegOne.1‖ = 0 := by rw [h, sub_self, norm_zero]
  have h2 : ‖slpOne.1 - slpNegOne.1‖ = 2 := by
    dsimp [slpNegOne]
    rw [sub_neg_eq_add, ← two_smul ℝ slpOne.1, norm_smul, Real.norm_ofNat, slpOne.2, mul_one]
  linarith

lemma affine_measurePreserving {r : ℝ} (hr1 : r < 1) :
    MeasurePreserving (fun t : ℝ => (t - r) / (1 - r))
      (volume.restrict (Set.Icc r 1)) (ENNReal.ofReal (1 - r) • muI) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hm : Measurable (fun t : ℝ => (t - r) / (1 - r)) := by fun_prop
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hs.preimage hm),
    Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  open Pointwise in
  have hpre : (fun t : ℝ => (t - r) / (1 - r)) ⁻¹' s ∩ Set.Icc r 1 =
      (fun u : ℝ => u + r) '' ((1 - r) • (s ∩ Set.Icc (0 : ℝ) 1)) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_image,
      Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨hts, htr, ht1⟩
      exact ⟨(1 - r) * ((t - r) / (1 - r)),
        ⟨(t - r) / (1 - r), ⟨hts, div_nonneg (by linarith) (le_of_lt h1r),
          (div_le_one h1r).mpr (by linarith)⟩, rfl⟩,
        by field_simp [ne_of_gt h1r]; ring⟩
    · rintro ⟨_, ⟨u, ⟨hus, hu0, hu1⟩, rfl⟩, rfl⟩
      have hsimp : ((1 - r) * u + r - r) / (1 - r) = u := by field_simp [ne_of_gt h1r]; ring
      exact ⟨hsimp.symm ▸ hus, by nlinarith, by nlinarith⟩
  open Pointwise in
  rw [hpre, Set.image_add_right, measure_preimage_add_right,
    Measure.addHaar_smul_of_nonneg volume (le_of_lt h1r) (s ∩ Set.Icc (0 : ℝ) 1),
    Module.finrank_self, pow_one]

lemma affine_qmp {r : ℝ} (hr1 : r < 1) :
    Measure.QuasiMeasurePreserving (fun t : ℝ => (t - r) / (1 - r))
      (volume.restrict (Set.Icc r 1)) muI := by
  have hmp := affine_measurePreserving hr1
  refine ⟨hmp.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  have heq := congrArg (fun ν : Measure ℝ => ν s) hmp.map_eq
  simp only [Measure.smul_apply, h0, smul_zero] at heq
  exact heq

lemma affine_comp_memLp_and_integral {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {g : ℝ → ℝ} (hg : MemLp g 2 muI) :
    let gr : ℝ → ℝ := Set.indicator (Set.Icc r 1) (fun t => g ((t - r) / (1 - r)))
    MemLp gr 2 muI ∧ ∫ t, gr t ^ 2 ∂muI = (1 - r) * ∫ u, g u ^ 2 ∂muI := by
  intro gr
  have hmp := affine_measurePreserving hr1
  have hcomp : MemLp (g ∘ fun t : ℝ => (t - r) / (1 - r)) 2 (volume.restrict (Set.Icc r 1)) :=
    (hg.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hmp
  have hrestr : muI.restrict (Set.Icc r 1) = volume.restrict (Set.Icc r 1) :=
    Measure.restrict_restrict_of_subset (Set.Icc_subset_Icc hr0 le_rfl)
  have hgr : MemLp gr 2 muI :=
    (memLp_indicator_iff_restrict measurableSet_Icc).mpr
      (by change MemLp (g ∘ fun t : ℝ => (t - r) / (1 - r)) 2 _; rwa [hrestr])
  refine ⟨hgr, ?_⟩
  have hsq_ind : (fun t => gr t ^ 2) =
      Set.indicator (Set.Icc r 1) (fun t => g ((t - r) / (1 - r)) ^ 2) := by
    ext t; by_cases ht : t ∈ Set.Icc r 1 <;> simp [gr, ht]
  rw [hsq_ind, integral_indicator measurableSet_Icc, hrestr]
  have haesm : AEStronglyMeasurable (fun u => g u ^ 2)
      (Measure.map (fun t : ℝ => (t - r) / (1 - r)) (volume.restrict (Set.Icc r 1))) := by
    rw [hmp.map_eq]; exact (hg.aestronglyMeasurable.pow 2).smul_measure _
  have heq_int := integral_map hmp.measurable.aemeasurable haesm
  rw [← heq_int, hmp.map_eq, integral_smul_measure,
    ENNReal.toReal_ofReal (le_of_lt (sub_pos.mpr hr1)), smul_eq_mul]

noncomputable def padRaw {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : LpI) : LpI :=
  ((memLp_const (1 : ℝ)).indicator measurableSet_Ico).toLp
    (Set.indicator (Set.Ico 0 r) (fun _ => (1 : ℝ))) +
  (affine_comp_memLp_and_integral hr0 hr1 (Lp.memLp v)).1.toLp _

lemma padRaw_norm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : SLp) :
    ‖padRaw hr0 hr1 v.1‖ = 1 := by
  let f1 : ℝ → ℝ := Set.indicator (Set.Ico 0 r) (fun _ => (1 : ℝ))
  let f2 : ℝ → ℝ := Set.indicator (Set.Icc r 1) (fun t => (v.1 : ℝ → ℝ) ((t - r) / (1 - r)))
  have h1 : MemLp f1 2 muI := (memLp_const (1 : ℝ)).indicator measurableSet_Ico
  obtain ⟨h2, hint2⟩ := affine_comp_memLp_and_integral hr0 hr1 (Lp.memLp v.1)
  have hdisj : ∀ t, (f1 t + f2 t) ^ 2 = f1 t ^ 2 + f2 t ^ 2 := fun t => by
    by_cases ht1 : t ∈ Set.Ico 0 r
    · have ht2 : t ∉ Set.Icc r 1 := fun h => by linarith [ht1.2, h.1]
      simp [f1, f2, ht1, ht2]
    · simp [f1, ht1]
  have hint1 : ∫ t, f1 t ^ 2 ∂muI = r := by
    have hsq1 : (fun t => f1 t ^ 2) = f1 := by
      ext t; by_cases ht : t ∈ Set.Ico 0 r <;> simp [f1, ht]
    rw [hsq1, integral_indicator measurableSet_Ico, Measure.restrict_restrict_of_subset
      (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (le_of_lt hr1)))]
    simp [Real.volume_real_Ico, hr0]
  have hvsq : ∫ u, (v.1 : ℝ → ℝ) u ^ 2 ∂muI = 1 := by
    rw [← lpI_norm_sq_vec v.1, v.2, one_pow]
  have hsq : ‖padRaw hr0 hr1 v.1‖ ^ 2 = 1 := by
    change ‖h1.toLp f1 + h2.toLp f2‖ ^ 2 = 1
    rw [← MemLp.toLp_add h1 h2, lpI_norm_sq (h1.add h2)]
    simp only [Pi.add_apply]
    have hcongr : (fun t => (f1 t + f2 t) ^ 2) = fun t => f1 t ^ 2 + f2 t ^ 2 := funext hdisj
    change ∫ t, (f1 t + f2 t) ^ 2 ∂muI = 1
    rw [hcongr]
    rw [integral_add h1.integrable_sq h2.integrable_sq, hint1, hint2, hvsq, mul_one,
      add_sub_cancel]
  nlinarith [norm_nonneg (padRaw hr0 hr1 v.1)]

lemma padRaw_sub_norm_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v w : LpI) :
    ‖padRaw hr0 hr1 v - padRaw hr0 hr1 w‖ ^ 2 = (1 - r) * ‖v - w‖ ^ 2 := by
  obtain ⟨hv, _⟩ := affine_comp_memLp_and_integral hr0 hr1 (Lp.memLp v)
  obtain ⟨hw, _⟩ := affine_comp_memLp_and_integral hr0 hr1 (Lp.memLp w)
  obtain ⟨hvw, hint⟩ := affine_comp_memLp_and_integral hr0 hr1 ((Lp.memLp v).sub (Lp.memLp w))
  have hsub : padRaw hr0 hr1 v - padRaw hr0 hr1 w = hv.toLp _ - hw.toLp _ := by
    dsimp [padRaw]; abel
  have heq : hv.toLp _ - hw.toLp _ = hvw.toLp _ := by
    rw [← MemLp.toLp_sub hv hw]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Icc r 1 <;> simp [ht]
  rw [hsub, heq, lpI_norm_sq hvw, hint, lpI_norm_sq_vec (v - w)]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub v w] with u hu; rw [hu, Pi.sub_apply]

lemma padRaw_ae_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {g : ℝ → ℝ} (hg : MemLp g 2 muI) :
    let fr : ℝ → ℝ := fun t => if t < r then 1 else g ((t - r) / (1 - r))
    ∃ hfr : MemLp fr 2 muI, padRaw hr0 hr1 (hg.toLp g) = hfr.toLp fr := by
  intro fr
  have h1 : MemLp (Set.indicator (Set.Ico 0 r) (fun _ => (1 : ℝ))) 2 muI :=
    (memLp_const (1 : ℝ)).indicator measurableSet_Ico
  obtain ⟨h2, _⟩ := affine_comp_memLp_and_integral hr0 hr1 (Lp.memLp (hg.toLp g))
  have hae_g := (affine_qmp hr1).ae hg.coeFn_toLp
  have hae : (Set.indicator (Set.Ico 0 r) (fun _ => (1 : ℝ)) +
      Set.indicator (Set.Icc r 1) (fun t => (hg.toLp g : ℝ → ℝ) ((t - r) / (1 - r))))
      =ᵐ[muI] fr := by
    have h0 := ae_iff.mp hae_g
    rw [Measure.restrict_apply' measurableSet_Icc] at h0
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Icc]
    refine measure_mono_null (fun t ⟨hne, htI⟩ => ?_) h0
    by_cases hlt : t < r
    · have hm1 : t ∈ Set.Ico 0 r := ⟨htI.1, hlt⟩
      have hm2 : t ∉ Set.Icc r 1 := fun h => not_lt.mpr h.1 hlt
      exfalso; apply hne; simp [fr, hlt, hm1, hm2]
    · have hm1 : t ∉ Set.Ico 0 r := fun h => hlt h.2
      have hm2 : t ∈ Set.Icc r 1 := ⟨le_of_not_gt hlt, htI.2⟩
      exact ⟨by simpa [fr, hlt, hm1, hm2] using hne, hm2⟩
  exact ⟨(h1.add h2).ae_eq hae, (MemLp.toLp_add h1 h2).symm.trans (MemLp.toLp_congr _ _ hae)⟩

lemma padRaw_dist_one_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : LpI) :
    ‖padRaw hr0 hr1 v - slpOne.1‖ ^ 2 = (1 - r) * ‖v - slpOne.1‖ ^ 2 := by
  have hone : padRaw hr0 hr1 slpOne.1 = slpOne.1 := by
    obtain ⟨hfr, heq⟩ := padRaw_ae_eq hr0 hr1 constOneMemLp
    exact heq.trans (MemLp.toLp_congr hfr constOneMemLp
      (Filter.Eventually.of_forall fun t => by simp))
  rw [← padRaw_sub_norm_sq hr0 hr1 v slpOne.1, hone]

noncomputable def slpContract (v : SLp) (r : ↥unitInterval) : SLp :=
  if hr : r.1 < 1 then ⟨padRaw r.2.1 hr v.1, padRaw_norm r.2.1 hr v⟩ else slpOne

lemma slpContract_zero (v : SLp) : slpContract v 0 = v := by
  apply Subtype.ext; dsimp only [slpContract]
  rw [dif_pos (show (0 : ↥unitInterval).1 < 1 from zero_lt_one)]
  dsimp only [padRaw]
  have h1z : ∀ h : MemLp (Set.indicator (Set.Ico (0 : ℝ) (0 : ↥unitInterval).1)
      (fun _ => (1 : ℝ))) 2 muI,
      h.toLp (Set.indicator (Set.Ico (0 : ℝ) (0 : ↥unitInterval).1) (fun _ => (1 : ℝ))) = 0 :=
    fun h => (MemLp.toLp_congr h (MemLp.zero : MemLp (fun _ : ℝ => (0 : ℝ)) 2 muI)
      (Filter.Eventually.of_forall fun _ => by simp)).trans (MemLp.toLp_zero _)
  rw [h1z, zero_add]
  rw [Lp.ext_iff]
  filter_upwards [MemLp.coeFn_toLp (affine_comp_memLp_and_integral
      (0 : ↥unitInterval).2.1 zero_lt_one (Lp.memLp v.1)).1,
    ae_restrict_mem measurableSet_Icc] with t h1 ht
  rw [h1]; change Set.indicator (Set.Icc (0 : ℝ) 1)
    (fun t => (v.1 : ℝ → ℝ) ((t - 0) / (1 - 0))) t = (v.1 : ℝ → ℝ) t
  simp [ht]

lemma bcfMemLp (g : BoundedContinuousFunction ℝ ℝ) : MemLp g 2 muI :=
  MemLp.of_bound g.continuous.aestronglyMeasurable ‖g‖
    (Filter.Eventually.of_forall fun x => g.norm_coe_le_norm x)

lemma slpContract_continuous : Continuous (fun p : SLp × ↥unitInterval => slpContract p.1 p.2) := by
  have hcont_r : ∀ (g : BoundedContinuousFunction ℝ ℝ) (r₀ : ℝ) (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1)
      (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1), |r - r₀| < δ →
        ‖padRaw hr0 hr1 ((bcfMemLp g).toLp g) -
          padRaw hr₀0 hr₀1 ((bcfMemLp g).toLp g)‖ < ε := by
    intro g r₀ hr₀0 hr₀1 ε hε
    let B : ℝ := max (‖g‖ + 1) 2
    have hB : ∀ u : ℝ, |g u| ≤ B := fun u =>
      le_trans (by simpa using g.norm_coe_le_norm u)
        (le_trans (by linarith) (le_max_left (‖g‖ + 1) 2))
    have hBpos : 0 < B := lt_of_lt_of_le two_pos (le_max_right _ _)
    obtain ⟨η, hη, hucη⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
        g.continuous.continuousOn) (ε / 2) (half_pos hε)
    have h1r0 : 0 < 1 - r₀ := sub_pos.mpr hr₀1
    let δ : ℝ := min ((1 - r₀) / 2) (min (η * ((1 - r₀) / 2)) ((ε / 2) ^ 2 / (4 * B ^ 2)))
    refine ⟨δ, lt_min (half_pos h1r0) (lt_min (by positivity) (by positivity)),
      fun r hr0 hr1 hrr => ?_⟩
    have hr_gap : (1 - r₀) / 2 ≤ 1 - r := by
      have h := lt_of_lt_of_le hrr (min_le_left _ _); rw [abs_lt] at h; linarith
    have hd1 : |r - r₀| < η * ((1 - r₀) / 2) :=
      lt_of_lt_of_le hrr ((min_le_right _ _).trans (min_le_left _ _))
    have hd2 : |r - r₀| < (ε / 2) ^ 2 / (4 * B ^ 2) :=
      lt_of_lt_of_le hrr ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hfr, heqr⟩ := padRaw_ae_eq hr0 hr1 (bcfMemLp g)
    obtain ⟨hfr0, heqr0⟩ := padRaw_ae_eq hr₀0 hr₀1 (bcfMemLp g)
    let fr : ℝ → ℝ := fun t => if t < r then 1 else g ((t - r) / (1 - r))
    let fr0 : ℝ → ℝ := fun t => if t < r₀ then 1 else g ((t - r₀) / (1 - r₀))
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (fr t - fr0 t) ^ 2 ≤
        Set.indicator (Set.Ico (min r r₀) (max r r₀)) (fun _ => (2 * B) ^ 2) t + (ε / 2) ^ 2 := by
      intro t ht
      by_cases h1 : t < min r r₀
      · simp only [fr, fr0, if_pos (lt_of_lt_of_le h1 (min_le_left _ _)),
          if_pos (lt_of_lt_of_le h1 (min_le_right _ _)), sub_self, zero_pow two_ne_zero]
        exact add_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) t) (sq_nonneg _)
      · by_cases h2 : t < max r r₀
        · have hmem : t ∈ Set.Ico (min r r₀) (max r r₀) := ⟨le_of_not_gt h1, h2⟩
          have h2B : (2 : ℝ) ≤ B := le_max_right (‖g‖ + 1) 2
          have hbr : |fr t| ≤ B := by
            dsimp [fr]; split_ifs
            · rw [abs_one]; linarith
            · exact hB _
          have hbr0 : |fr0 t| ≤ B := by
            dsimp [fr0]; split_ifs
            · rw [abs_one]; linarith
            · exact hB _
          have hdiff : |fr t - fr0 t| ≤ 2 * B := le_trans (abs_sub _ _) (by linarith)
          rw [Set.indicator_of_mem hmem]
          have hsqb : (fr t - fr0 t) ^ 2 ≤ (2 * B) ^ 2 := by
            have h2Bp : 0 < 2 * B := mul_pos two_pos hBpos
            rw [← sq_abs (fr t - fr0 t), ← sq_abs (2 * B)]
            exact pow_le_pow_left₀ (abs_nonneg _) (by rwa [abs_of_pos h2Bp]) 2
          linarith [sq_nonneg (ε / 2)]
        · have hger : r ≤ t := le_trans (le_max_left _ _) (le_of_not_gt h2)
          have hger0 : r₀ ≤ t := le_trans (le_max_right _ _) (le_of_not_gt h2)
          have h1r : 0 < 1 - r := sub_pos.mpr hr1
          let u := (t - r) / (1 - r); let u0 := (t - r₀) / (1 - r₀)
          have hu : u ∈ Set.Icc 0 1 :=
            ⟨div_nonneg (by linarith) (le_of_lt h1r), (div_le_one h1r).mpr (by linarith [ht.2])⟩
          have hu0 : u0 ∈ Set.Icc 0 1 :=
            ⟨div_nonneg (by linarith) (le_of_lt h1r0), (div_le_one h1r0).mpr (by linarith [ht.2])⟩
          have hdu : |u - u0| < η := by
            have hid : u - u0 = (1 - t) * (r₀ - r) / ((1 - r) * (1 - r₀)) := by
              dsimp [u, u0]; field_simp [ne_of_gt h1r, ne_of_gt h1r0]; ring
            have h1t : |1 - t| ≤ 1 - r₀ := by
              rw [abs_of_nonneg (by linarith [ht.2])]; linarith
            rw [hid, abs_div, abs_mul, abs_mul, abs_of_pos h1r, abs_of_pos h1r0,
              abs_sub_comm r₀ r, div_lt_iff₀ (mul_pos h1r h1r0)]
            have p1 : |1 - t| * |r - r₀| ≤ (1 - r₀) * |r - r₀| :=
              mul_le_mul_of_nonneg_right h1t (abs_nonneg _)
            have p2 : (1 - r₀) * |r - r₀| < (1 - r₀) * (η * ((1 - r₀) / 2)) :=
              mul_lt_mul_of_pos_left hd1 h1r0
            calc |1 - t| * |r - r₀| ≤ (1 - r₀) * |r - r₀| := p1
              _ < (1 - r₀) * (η * ((1 - r₀) / 2)) := p2
              _ = η * ((1 - r₀) / 2 * (1 - r₀)) := by ring
              _ ≤ η * ((1 - r) * (1 - r₀)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hr_gap (le_of_lt h1r0)) (le_of_lt hη)
          have hgu : |g u - g u0| < ε / 2 := by simpa [Real.dist_eq] using hucη u hu u0 hu0 hdu
          simp only [fr, fr0, if_neg (not_lt.mpr hger), if_neg (not_lt.mpr hger0)]
          have hsqe : (g u - g u0) ^ 2 ≤ (ε / 2) ^ 2 := by
            rw [← sq_abs (g u - g u0)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hgu) 2
          linarith [Set.indicator_nonneg (s := Set.Ico (min r r₀) (max r r₀))
            (fun _ _ => sq_nonneg (2 * B)) t]
    have hnsq : ‖padRaw hr0 hr1 ((bcfMemLp g).toLp g) -
        padRaw hr₀0 hr₀1 ((bcfMemLp g).toLp g)‖ ^ 2 < ε ^ 2 := by
      rw [heqr, heqr0, ← MemLp.toLp_sub hfr hfr0, lpI_norm_sq (hfr.sub hfr0)]
      have hint_ind : Integrable
          (Set.indicator (Set.Ico (min r r₀) (max r r₀)) (fun _ => (2 * B) ^ 2)) muI :=
        (integrable_const _).indicator measurableSet_Ico
      have hle := integral_mono_ae (hfr.sub hfr0).integrable_sq
        (hint_ind.add (integrable_const ((ε / 2) ^ 2)))
        ((ae_restrict_mem measurableSet_Icc).mono hpt)
      have hval : ∫ t, (Set.indicator (Set.Ico (min r r₀) (max r r₀)) (fun _ => (2 * B) ^ 2) t +
          (ε / 2) ^ 2) ∂muI = |r - r₀| * (4 * B ^ 2) + (ε / 2) ^ 2 := by
        rw [integral_add hint_ind (integrable_const _), integral_indicator measurableSet_Ico,
          Measure.restrict_restrict_of_subset (Set.Ico_subset_Icc_self.trans
            (Set.Icc_subset_Icc (le_min hr0 hr₀0) (max_le (le_of_lt hr1) (le_of_lt hr₀1))))]
        have hI1 : muI.real Set.univ = 1 := by
          rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
        have hI2 : (volume.restrict (Set.Ico (min r r₀) (max r r₀))).real Set.univ = |r - r₀| := by
          rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ico,
            ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max), max_sub_min_eq_abs, abs_sub_comm]
        simp only [integral_const, smul_eq_mul, hI1, hI2]; ring
      have h4Bp : 0 < 4 * B ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hBpos)
      have hbd : |r - r₀| * (4 * B ^ 2) < (ε / 2) ^ 2 := (lt_div_iff₀ h4Bp).mp hd2
      have hle' : ∫ t, (fr t - fr0 t) ^ 2 ∂muI ≤ |r - r₀| * (4 * B ^ 2) + (ε / 2) ^ 2 :=
        hle.trans_eq hval
      have hsum : (ε / 2) ^ 2 + (ε / 2) ^ 2 < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]
      change ∫ t, (fr t - fr0 t) ^ 2 ∂muI < ε ^ 2
      linarith
    nlinarith [norm_nonneg (padRaw hr0 hr1 ((bcfMemLp g).toLp g) -
      padRaw hr₀0 hr₀1 ((bcfMemLp g).toLp g))]
  refine continuous_iff_continuousAt.mpr fun ⟨v₀, r₀⟩ => ?_
  rw [Metric.continuousAt_iff]; intro ε hε
  by_cases hr₀1 : r₀.1 < 1
  · have hdense := Lp.boundedContinuousFunction_dense (E := ℝ) (μ := muI) (p := 2)
      ENNReal.ofNat_ne_top v₀.1
    obtain ⟨w, hw, hg_close⟩ := Metric.mem_closure_iff.mp hdense (ε / 4) (by positivity)
    obtain ⟨g, hgw⟩ := hw
    have hwg : w = (bcfMemLp g).toLp g := by
      rw [Lp.ext_iff]
      have h0 : (w : ℝ → ℝ) = ((g.toContinuousMap.toAEEqFun muI : ℝ →ₘ[muI] ℝ) : ℝ → ℝ) :=
        congrArg (fun f : ℝ →ₘ[muI] ℝ => (f : ℝ → ℝ)) hgw.symm
      rw [h0]
      exact (g.toContinuousMap.coeFn_toAEEqFun muI).trans (bcfMemLp g).coeFn_toLp.symm
    have hgv : ‖v₀.1 - (bcfMemLp g).toLp g‖ < ε / 4 := by
      rw [← hwg, ← dist_eq_norm]; exact hg_close
    obtain ⟨δr, hδr, hpad_g⟩ := hcont_r g r₀.1 r₀.2.1 hr₀1 (ε / 4) (by positivity)
    let δ : ℝ := min (ε / 4) (min δr (1 - r₀.1))
    refine ⟨δ, lt_min (by positivity) (lt_min hδr (sub_pos.mpr hr₀1)), fun ⟨v, r⟩ hvr => ?_⟩
    have hdv : ‖v.1 - v₀.1‖ < ε / 4 := by
      have hd : dist v v₀ < ε / 4 :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hvr (min_le_left _ _))
      rwa [Subtype.dist_eq, dist_eq_norm] at hd
    have hdr1 : |r.1 - r₀.1| < δr := lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le hvr ((min_le_right _ _).trans (min_le_left _ _)))
    have hdr2 : |r.1 - r₀.1| < 1 - r₀.1 := lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le hvr ((min_le_right _ _).trans (min_le_right _ _)))
    have hr1 : r.1 < 1 := by rw [abs_lt] at hdr2; linarith
    rw [Subtype.dist_eq, dist_eq_norm]
    simp only [slpContract, dif_pos hr1, dif_pos hr₀1]
    have hlip : ∀ (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (a b : LpI),
        ‖padRaw hs0 hs1 a - padRaw hs0 hs1 b‖ ≤ ‖a - b‖ := fun s hs0 hs1 a b => by
      have hsq := padRaw_sub_norm_sq hs0 hs1 a b
      have hle : (1 - s) * ‖a - b‖ ^ 2 ≤ 1 * ‖a - b‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      nlinarith [norm_nonneg (padRaw hs0 hs1 a - padRaw hs0 hs1 b), norm_nonneg (a - b)]
    have h1 := hlip r.1 r.2.1 hr1 v.1 v₀.1
    have h2 := hlip r.1 r.2.1 hr1 v₀.1 ((bcfMemLp g).toLp g)
    have h3 := hpad_g r.1 r.2.1 hr1 hdr1
    have h4 := hlip r₀.1 r₀.2.1 hr₀1 ((bcfMemLp g).toLp g) v₀.1
    rw [norm_sub_rev ((bcfMemLp g).toLp g) v₀.1] at h4
    have tri : ∀ x y z : LpI, ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := fun x y z => by
      simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)
    have t1 := tri (padRaw r.2.1 hr1 v.1) (padRaw r.2.1 hr1 v₀.1)
      (padRaw r₀.2.1 hr₀1 v₀.1)
    have t2 := tri (padRaw r.2.1 hr1 v₀.1) (padRaw r.2.1 hr1 ((bcfMemLp g).toLp g))
      (padRaw r₀.2.1 hr₀1 v₀.1)
    have t3 := tri (padRaw r.2.1 hr1 ((bcfMemLp g).toLp g))
      (padRaw r₀.2.1 hr₀1 ((bcfMemLp g).toLp g)) (padRaw r₀.2.1 hr₀1 v₀.1)
    linarith
  · have hr₀_eq : r₀.1 = 1 := le_antisymm r₀.2.2 (le_of_not_gt hr₀1)
    let δ : ℝ := (ε / 2) ^ 2 / 2
    refine ⟨δ, by positivity, fun ⟨v, r⟩ hvr => ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm]
    simp only [slpContract, dif_neg hr₀1]
    split_ifs with hr1
    · have h1r : 1 - r.1 < δ := by
        have h : |r.1 - r₀.1| < δ := lt_of_le_of_lt (le_max_right _ _) hvr
        rw [hr₀_eq, abs_lt] at h; linarith
      have hv1 : ‖v.1 - slpOne.1‖ ≤ 2 :=
        le_trans (norm_sub_le _ _) (by rw [v.2, slpOne.2]; norm_num)
      have hsq : ‖padRaw r.2.1 hr1 v.1 - slpOne.1‖ ^ 2 < ε ^ 2 := by
        rw [padRaw_dist_one_sq r.2.1 hr1 v.1]
        have p1 : (1 - r.1) * ‖v.1 - slpOne.1‖ ^ 2 ≤ (1 - r.1) * 4 :=
          mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (v.1 - slpOne.1)]) (by linarith)
        have p2 : δ * 4 = ε ^ 2 / 2 := by dsimp [δ]; ring
        nlinarith [sq_pos_of_pos hε]
      nlinarith [norm_nonneg (padRaw r.2.1 hr1 v.1 - slpOne.1)]
    · rw [sub_self, norm_zero]; exact hε

lemma rpLp_extend_disk3 (β : C(EucSphere 3, RPLp)) :
    ∃ B : C(EucDisk 3, RPLp), ∀ z : EucSphere 3,
      B ⟨z.1, Metric.sphere_subset_closedBall z.2⟩ = β z := by
  obtain ⟨βt, hβtc, hβtp⟩ := slp_lift_sphere2 β.continuous
  have hunit : ∀ {w : EuclideanSpace ℝ (Fin 3)}, w ≠ 0 →
      ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun {w} hw => by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let Bt : EucDisk 3 → SLp := fun x =>
    if hx : x.1 = 0 then slpOne
    else slpContract (βt ⟨‖x.1‖⁻¹ • x.1, hunit hx⟩)
      ⟨1 - ‖x.1‖, sub_nonneg.mpr (by have h := Metric.mem_closedBall.mp x.2; rwa [dist_zero_right] at h),
        sub_le_self 1 (norm_nonneg x.1)⟩
  have hBtc : Continuous Bt := by
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    by_cases hx₀ : x₀.1 = 0
    · rw [Metric.continuousAt_iff]; intro ε hε
      let δ : ℝ := min 1 ((ε / 2) ^ 2 / 2)
      refine ⟨δ, by positivity, fun x hx => ?_⟩
      have hnx : ‖x.1‖ < δ := by
        rw [Subtype.dist_eq, dist_eq_norm, hx₀, sub_zero] at hx; exact hx
      rw [Subtype.dist_eq, dist_eq_norm]
      dsimp only [Bt]; rw [dif_pos hx₀]
      split_ifs with hx0
      · rw [sub_self, norm_zero]; exact hε
      · have hn : 0 < ‖x.1‖ := norm_pos_iff.mpr hx0
        have hr0 : 0 ≤ 1 - ‖x.1‖ := sub_nonneg.mpr
          (by have h := Metric.mem_closedBall.mp x.2; rwa [dist_zero_right] at h)
        have hr1 : 1 - ‖x.1‖ < 1 := sub_lt_self 1 hn
        set w : SLp := βt ⟨‖x.1‖⁻¹ • x.1, hunit hx0⟩
        simp only [slpContract, dif_pos hr1]
        have hsq := padRaw_dist_one_sq hr0 hr1 w.1
        rw [show 1 - (1 - ‖x.1‖) = ‖x.1‖ by ring] at hsq
        have hbd : ‖w.1 - slpOne.1‖ ≤ 2 :=
          le_trans (norm_sub_le _ _) (by rw [w.2, slpOne.2]; norm_num)
        have hδ2 : ‖x.1‖ < (ε / 2) ^ 2 / 2 := lt_of_lt_of_le hnx (min_le_right _ _)
        have hlt : ‖padRaw hr0 hr1 w.1 - slpOne.1‖ ^ 2 < ε ^ 2 := by
          rw [hsq]
          have p1 : ‖x.1‖ * ‖w.1 - slpOne.1‖ ^ 2 ≤ ‖x.1‖ * 4 :=
            mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (w.1 - slpOne.1)]) (le_of_lt hn)
          nlinarith [sq_pos_of_pos hε]
        nlinarith [norm_nonneg (padRaw hr0 hr1 w.1 - slpOne.1)]
    · let U : Set (EucDisk 3) := { x | x.1 ≠ 0 }
      have hU : IsOpen U := isOpen_ne.preimage continuous_subtype_val
      have hnv : Continuous (fun x : ↥U => x.1.1) :=
        continuous_subtype_val.comp continuous_subtype_val
      have h1sub : ∀ x : ↥U, 1 - ‖x.1.1‖ ∈ unitInterval := fun x =>
        ⟨sub_nonneg.mpr (by have h := Metric.mem_closedBall.mp x.1.2; rwa [dist_zero_right] at h),
         sub_le_self 1 (norm_nonneg x.1.1)⟩
      have hCon : ContinuousOn Bt U := contOn_of_sub
        (slpContract_continuous.comp
          ((hβtc.comp (((Continuous.inv₀ hnv.norm fun x => norm_ne_zero_iff.mpr x.2).smul
            hnv).subtype_mk fun x => hunit x.2)).prodMk
            ((continuous_const.sub hnv.norm).subtype_mk h1sub)))
        fun x => by dsimp only [Function.comp_apply, Bt]; exact dif_neg x.2
      exact (hCon x₀ hx₀).continuousAt (hU.mem_nhds hx₀)
  refine ⟨⟨rpProj ∘ Bt, rpProj_continuous.comp hBtc⟩, fun z => ?_⟩
  have hnz : ‖z.1‖ = 1 := by have h := Metric.mem_sphere.mp z.2; rwa [dist_zero_right] at h
  have hne : z.1 ≠ 0 := fun h => by simp [h] at hnz
  change rpProj (Bt ⟨z.1, Metric.sphere_subset_closedBall z.2⟩) = β z
  dsimp only [Bt]; rw [dif_neg hne]
  have h1 : (⟨1 - ‖z.1‖, sub_nonneg.mpr (by rw [hnz]),
      sub_le_self 1 (norm_nonneg z.1)⟩ : ↥unitInterval) = 0 := Subtype.ext (by simp [hnz])
  have h2 : (⟨‖z.1‖⁻¹ • z.1, hunit hne⟩ : EucSphere 3) = z := Subtype.ext (by simp [hnz])
  rw [h1, h2, slpContract_zero, hβtp]

noncomputable def barSign {p : ℕ} (g : Fin p → StableGL (ZMod 4)) (k : Fin (p + 1)) : ℤˣ :=
  ∏ r ∈ Finset.univ.filter (fun r : Fin p => r.1 < k.1), signHomZ4 (g r)

def cutLo {p : ℕ} (u : ↥(stdSimplex ℝ (Fin (p + 1)))) (k : Fin (p + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) => i.1 < k.1), u.1 i

def cutHi {p : ℕ} (u : ↥(stdSimplex ℝ (Fin (p + 1)))) (k : Fin (p + 1)) : ℝ :=
  cutLo u k + u.1 k

noncomputable def stepRaw {p : ℕ} (sg : Fin (p + 1) → ℤˣ)
    (u : ↥(stdSimplex ℝ (Fin (p + 1)))) (t : ℝ) : ℝ :=
  ∑ k : Fin (p + 1), Set.indicator (Set.Ico (cutLo u k) (cutHi u k))
    (fun _ => ((sg k : ℤ) : ℝ)) t

lemma cutLo_zero {p : ℕ} (u : ↥(stdSimplex ℝ (Fin (p + 1)))) : cutLo u 0 = 0 := by simp [cutLo]

lemma cutLo_succ {p : ℕ} (u : ↥(stdSimplex ℝ (Fin (p + 1)))) (k : Fin p) :
    cutLo u k.succ = cutHi u k.castSucc := by
  dsimp [cutLo, cutHi]
  have hfilt : Finset.univ.filter (fun i : Fin (p + 1) => i.1 < k.1 + 1) =
      insert k.castSucc (Finset.univ.filter (fun i : Fin (p + 1) => i.1 < k.1)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.val_castSucc]; omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

lemma cutHi_last {p : ℕ} (u : ↥(stdSimplex ℝ (Fin (p + 1)))) : cutHi u (Fin.last p) = 1 := by
  dsimp [cutHi, cutLo]
  have hfilt : insert (Fin.last p)
      (Finset.univ.filter (fun i : Fin (p + 1) => i.1 < p)) = Finset.univ := by
    ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff, Fin.val_last, iff_true]; exact Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.2)
  rw [add_comm, ← Finset.sum_insert (by simp), hfilt, u.2.2]

lemma cutLo_mono {p : ℕ} (u : ↥(stdSimplex ℝ (Fin (p + 1)))) {a b : Fin (p + 1)} (hab : a ≤ b) :
    cutLo u a ≤ cutLo u b :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hab⟩)
    (fun i _ _ => u.2.1 i)

lemma cutHi_le_cutLo {p : ℕ} (u : ↥(stdSimplex ℝ (Fin (p + 1)))) {a b : Fin (p + 1)}
    (hab : a < b) : cutHi u a ≤ cutLo u b := by
  have ha : a.1 < p := by have := b.2; omega
  let a' : Fin p := ⟨a.1, ha⟩
  have hcs : a'.castSucc = a := Fin.ext rfl
  rw [← hcs, ← cutLo_succ]; exact cutLo_mono u (Nat.succ_le_of_lt hab)

lemma stepRaw_exists_bin {p : ℕ} (u : ↥(stdSimplex ℝ (Fin (p + 1)))) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∃ k : Fin (p + 1), t ∈ Set.Ico (cutLo u k) (cutHi u k) := by
  by_contra hne; have hall : ∀ k, t ∉ Set.Ico (cutLo u k) (cutHi u k) := fun k hk => hne ⟨k, hk⟩
  have hge : ∀ (m : ℕ) (hm : m ≤ p), cutHi u ⟨m, Nat.lt_succ_of_le hm⟩ ≤ t := by
    intro m hm; induction m with
    | zero => exact le_of_not_gt fun hlt => hall 0 ⟨by rw [cutLo_zero]; exact ht.1, hlt⟩
    | succ q ih =>
      have hlo : cutLo u ⟨q + 1, Nat.lt_succ_of_le hm⟩ ≤ t := by
        have hc := cutLo_succ u ⟨q, lt_of_lt_of_le (Nat.lt_succ_self q) hm⟩
        exact hc.symm ▸ ih (le_of_lt hm)
      exact le_of_not_gt fun hlt => hall ⟨q + 1, Nat.lt_succ_of_le hm⟩ ⟨hlo, hlt⟩
  have h1 : cutHi u (Fin.last p) ≤ t := hge p le_rfl
  rw [cutHi_last] at h1; linarith [ht.2]

lemma stepRaw_val_of_mem {p : ℕ} (sg : Fin (p + 1) → ℤˣ) (u : ↥(stdSimplex ℝ (Fin (p + 1))))
    {k : Fin (p + 1)} {t : ℝ} (hk : t ∈ Set.Ico (cutLo u k) (cutHi u k)) :
    stepRaw sg u t = ((sg k : ℤ) : ℝ) := by
  dsimp [stepRaw]
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hk _
  · intro j _ hjk
    refine Set.indicator_of_notMem (fun hj => hjk ?_) _
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · linarith [cutHi_le_cutLo u hlt, hj.2, hk.1]
    · rfl
    · linarith [cutHi_le_cutLo u hgt, hk.2, hj.1]
  · intro hc; exact False.elim (hc (Finset.mem_univ k))

lemma ae_muI_Ico : ∀ᵐ t ∂muI, t ∈ Set.Ico (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have h1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [h1] with t hne ht; exact ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩

lemma stepRaw_memLp {p : ℕ} (sg : Fin (p + 1) → ℤˣ) (u : ↥(stdSimplex ℝ (Fin (p + 1)))) :
    MemLp (stepRaw sg u) 2 muI :=
  memLp_finsetSum Finset.univ fun _ _ => (memLp_const _).indicator measurableSet_Ico

noncomputable def stepSLp {p : ℕ} (sg : Fin (p + 1) → ℤˣ)
    (u : ↥(stdSimplex ℝ (Fin (p + 1)))) : SLp :=
  ⟨(stepRaw_memLp sg u).toLp (stepRaw sg u), by
    have hsq : ‖(stepRaw_memLp sg u).toLp (stepRaw sg u)‖ ^ 2 = 1 := by
      rw [lpI_norm_sq]
      have hae : (fun t => stepRaw sg u t ^ 2) =ᵐ[muI] fun _ => (1 : ℝ) := by
        filter_upwards [ae_muI_Ico] with t ht
        obtain ⟨k, hk⟩ := stepRaw_exists_bin u ht
        rw [stepRaw_val_of_mem sg u hk]
        rcases Int.units_eq_one_or (sg k) with hs | hs <;> simp [hs]
      rw [integral_congr_ae hae]; simp [muI, Real.volume_real_Icc]
    nlinarith [norm_nonneg ((stepRaw_memLp sg u).toLp (stepRaw sg u))]⟩

lemma stepSLp_continuous {p : ℕ} (sg : Fin (p + 1) → ℤˣ) : Continuous (stepSLp sg) := by
  refine continuous_iff_continuousAt.mpr fun u₀ => ?_
  rw [Metric.continuousAt_iff]; intro ε hε
  let C : ℝ := 16 * ((p + 1 : ℕ) : ℝ) ^ 2
  have hC : 0 < C := by positivity
  let δ : ℝ := ε ^ 2 / C
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun u hu => ?_⟩
  have hcoord : ∀ i : Fin (p + 1), |u.1 i - u₀.1 i| ≤ δ := fun i =>
    le_of_lt (lt_of_le_of_lt (norm_le_pi_norm (u.1 - u₀.1) i) hu)
  have hcutLo : ∀ k : Fin (p + 1), |cutLo u k - cutLo u₀ k| ≤ (p + 1 : ℕ) * δ := fun k => by
    dsimp [cutLo]; rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum fun i _ => hcoord i) ?_)
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_trans (Finset.card_le_univ _) (by simp)) (le_of_lt hδ)
  have hcutHi : ∀ k : Fin (p + 1), |cutHi u k - cutHi u₀ k| ≤ (p + 1 : ℕ) * δ := fun k => by
    dsimp [cutHi]
    have hfilt : (Finset.univ.filter (fun i : Fin (p + 1) => i.1 < k.1)).card + 1 ≤ p + 1 := by
      have hle := Finset.card_le_univ (insert k (Finset.univ.filter
        (fun i : Fin (p + 1) => i.1 < k.1)))
      rw [Finset.card_insert_of_notMem (by simp), Fintype.card_fin] at hle; exact hle
    have h1 : |cutLo u k - cutLo u₀ k| ≤
        ((Finset.univ.filter (fun i : Fin (p + 1) => i.1 < k.1)).card : ℝ) * δ := by
      dsimp [cutLo]; rw [← Finset.sum_sub_distrib]
      exact le_trans (Finset.abs_sum_le_sum_abs _ _)
        (le_trans (Finset.sum_le_sum fun i _ => hcoord i) (by simp))
    have h3 : |(cutLo u k + u.1 k) - (cutLo u₀ k + u₀.1 k)| ≤
        |cutLo u k - cutLo u₀ k| + |u.1 k - u₀.1 k| := by
      rw [show cutLo u k + u.1 k - (cutLo u₀ k + u₀.1 k) =
        (cutLo u k - cutLo u₀ k) + (u.1 k - u₀.1 k) by ring]
      exact abs_add_le _ _
    have h4 : (((Finset.univ.filter (fun i : Fin (p + 1) => i.1 < k.1)).card : ℝ) + 1) ≤
        ((p + 1 : ℕ) : ℝ) := by exact_mod_cast hfilt
    nlinarith [hcoord k]
  let bad : Fin (p + 1) → ℝ → ℝ := fun k t =>
    4 * Set.indicator (Set.Ico (min (cutLo u k) (cutLo u₀ k)) (max (cutLo u k) (cutLo u₀ k)))
      (fun _ => (1 : ℝ)) t +
    4 * Set.indicator (Set.Ico (min (cutHi u k) (cutHi u₀ k)) (max (cutHi u k) (cutHi u₀ k)))
      (fun _ => (1 : ℝ)) t
  have hpt : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (stepRaw sg u t - stepRaw sg u₀ t) ^ 2 ≤ ∑ k : Fin (p + 1), bad k t := fun t ht => by
    obtain ⟨k, hk⟩ := stepRaw_exists_bin u ht
    obtain ⟨k₀, hk₀⟩ := stepRaw_exists_bin u₀ ht
    have hnn : ∀ j : Fin (p + 1), 0 ≤ bad j t := fun _ =>
      add_nonneg (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ => zero_le_one) t))
        (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ => zero_le_one) t))
    by_cases hkk : k = k₀
    · subst hkk; rw [stepRaw_val_of_mem sg u hk, stepRaw_val_of_mem sg u₀ hk₀, sub_self,
        zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun j _ => hnn j
    · have hbd4 : (stepRaw sg u t - stepRaw sg u₀ t) ^ 2 ≤ 4 := by
        rw [stepRaw_val_of_mem sg u hk, stepRaw_val_of_mem sg u₀ hk₀]
        rcases Int.units_eq_one_or (sg k) with h1 | h1 <;>
          rcases Int.units_eq_one_or (sg k₀) with h2 | h2 <;> simp [h1, h2] <;> norm_num
      have hbadk : 4 ≤ bad k t := by
        rcases lt_trichotomy k k₀ with hlt | rfl | hgt
        · have hm : t ∈ Set.Ico (min (cutHi u k) (cutHi u₀ k)) (max (cutHi u k) (cutHi u₀ k)) :=
            ⟨le_trans (min_le_right _ _) (le_trans (cutHi_le_cutLo u₀ hlt) hk₀.1),
             lt_of_lt_of_le hk.2 (le_max_left _ _)⟩
          dsimp [bad]; rw [Set.indicator_of_mem hm]
          linarith [Set.indicator_nonneg (s := Set.Ico (min (cutLo u k) (cutLo u₀ k))
            (max (cutLo u k) (cutLo u₀ k))) (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) t]
        · exact False.elim (hkk rfl)
        · have hm : t ∈ Set.Ico (min (cutLo u k) (cutLo u₀ k)) (max (cutLo u k) (cutLo u₀ k)) :=
            ⟨le_trans (min_le_left _ _) hk.1,
             lt_of_lt_of_le hk₀.2 (le_trans (cutHi_le_cutLo u₀ hgt) (le_max_right _ _))⟩
          dsimp [bad]; rw [Set.indicator_of_mem hm]
          linarith [Set.indicator_nonneg (s := Set.Ico (min (cutHi u k) (cutHi u₀ k))
            (max (cutHi u k) (cutHi u₀ k))) (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) t]
      exact le_trans hbd4 (le_trans hbadk
        (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ k)))
  have hcut_in : ∀ (v : ↥(stdSimplex ℝ (Fin (p + 1)))) (k : Fin (p + 1)),
      0 ≤ cutLo v k ∧ cutLo v k ≤ 1 ∧ 0 ≤ cutHi v k ∧ cutHi v k ≤ 1 := fun v k => by
    have h0 : 0 ≤ cutLo v k := Finset.sum_nonneg fun i _ => v.2.1 i
    have hhi1 : cutHi v k ≤ 1 := by
      by_cases hlast : k = Fin.last p
      · rw [hlast, cutHi_last]
      · exact le_trans (cutHi_le_cutLo v (lt_of_le_of_ne (Fin.le_last k) hlast))
          (le_trans (le_add_of_nonneg_right (v.2.1 (Fin.last p))) (le_of_eq (cutHi_last v)))
    exact ⟨h0, le_trans (le_add_of_nonneg_right (v.2.1 k)) hhi1, add_nonneg h0 (v.2.1 k), hhi1⟩
  have hint_Ico : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      ∫ t, Set.indicator (Set.Ico (min a b) (max a b)) (fun _ => (1 : ℝ)) t ∂muI = |a - b| := by
    intro a b ha0 ha1 hb0 hb1
    rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict_of_subset
      (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc (le_min ha0 hb0) (max_le ha1 hb1)))]
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max), max_sub_min_eq_abs, abs_sub_comm]
  have hbad_int : ∀ k : Fin (p + 1), Integrable (bad k) muI := fun _ =>
    (((integrable_const _).indicator measurableSet_Ico).const_mul 4).add
      (((integrable_const _).indicator measurableSet_Ico).const_mul 4)
  have hsq : ‖(stepSLp sg u).1 - (stepSLp sg u₀).1‖ ^ 2 < ε ^ 2 := by
    dsimp [stepSLp]; rw [← MemLp.toLp_sub, lpI_norm_sq]
    have hle := integral_mono_ae ((stepRaw_memLp sg u).sub (stepRaw_memLp sg u₀)).integrable_sq
      (integrable_finsetSum Finset.univ fun k _ => hbad_int k)
      (ae_muI_Ico.mono fun t ht => by simpa only [Finset.sum_apply, Pi.sub_apply] using hpt t ht)
    rw [integral_finsetSum Finset.univ fun k _ => hbad_int k] at hle
    have h1k : ∀ k : Fin (p + 1), ∫ t, bad k t ∂muI ≤ 8 * ((p + 1 : ℕ) : ℝ) * δ := fun k => by
      dsimp [bad]
      rw [integral_add (((integrable_const _).indicator measurableSet_Ico).const_mul 4)
          (((integrable_const _).indicator measurableSet_Ico).const_mul 4),
        integral_const_mul, integral_const_mul,
        hint_Ico _ _ (hcut_in u k).1 (hcut_in u k).2.1 (hcut_in u₀ k).1 (hcut_in u₀ k).2.1,
        hint_Ico _ _ (hcut_in u k).2.2.1 (hcut_in u k).2.2.2
          (hcut_in u₀ k).2.2.1 (hcut_in u₀ k).2.2.2]
      linarith [hcutLo k, hcutHi k]
    have hsum : ∑ k : Fin (p + 1), ∫ t, bad k t ∂muI ≤ ε ^ 2 / 2 := by
      refine le_trans (Finset.sum_le_sum fun k _ => h1k k) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc ((p + 1 : ℕ) : ℝ) * (8 * ((p + 1 : ℕ) : ℝ) * δ)
          = C * δ / 2 := by dsimp [C]; ring
        _ = ε ^ 2 / 2 := by rw [show C * δ = ε ^ 2 from mul_div_cancel₀ _ (ne_of_gt hC)]
        _ ≤ ε ^ 2 / 2 := le_rfl
    nlinarith [sq_pos_of_pos hε]
  rw [Subtype.dist_eq, dist_eq_norm]
  nlinarith [norm_nonneg ((stepSLp sg u).1 - (stepSLp sg u₀).1)]

lemma simplexCoface_apply_self {p : ℕ} (i : Fin (p + 2))
    (u : ↥(stdSimplex ℝ (Fin (p + 1)))) : (simplexCoface i u).1 i = 0 := by
  dsimp [simplexCoface]
  exact Finset.sum_eq_zero fun k hk =>
    False.elim (Fin.succAbove_ne i k (Finset.mem_filter.mp hk).2)

lemma simplexCoface_apply_succAbove {p : ℕ} (i : Fin (p + 2))
    (u : ↥(stdSimplex ℝ (Fin (p + 1)))) (k : Fin (p + 1)) :
    (simplexCoface i u).1 (i.succAbove k) = u.1 k := by
  dsimp [simplexCoface]
  have hfilt : Finset.univ.filter
      (fun k' : Fin (p + 1) => (Fin.succAboveOrderEmb i) k' = i.succAbove k) = {k} := by
    ext k'; simp [(Fin.succAbove_right_injective (p := i)).eq_iff]
  change ∑ k' ∈ Finset.univ.filter
    (fun k' : Fin (p + 1) => (Fin.succAboveOrderEmb i) k' = i.succAbove k), u.1 k' = u.1 k
  rw [hfilt, Finset.sum_singleton]

lemma barSign_coface {p : ℕ} (i : Fin (p + 2)) (g : Fin (p + 1) → StableGL (ZMod 4))
    (k : Fin (p + 1)) :
    barSign g (i.succAbove k) =
      (if i = 0 then signHomZ4 (g 0) else 1) * barSign (barFace i g) k := by
  by_cases hi0 : i = 0
  · subst hi0; rw [if_pos rfl, Fin.zero_succAbove]; dsimp [barSign]
    have hsplit : Finset.univ.filter (fun r : Fin (p + 1) => r.1 < k.1 + 1) =
        insert 0 (Finset.image Fin.succ (Finset.univ.filter (fun r : Fin p => r.1 < k.1))) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image]
      refine ⟨fun hr => ?_, ?_⟩
      · by_cases hr0 : r = 0
        · exact Or.inl hr0
        · obtain ⟨r', rfl⟩ := Fin.eq_succ_of_ne_zero hr0
          exact Or.inr ⟨r', Nat.lt_of_succ_lt_succ hr, rfl⟩
      · rintro (rfl | ⟨_, hr', rfl⟩)
        · exact Nat.succ_pos _
        · exact Nat.succ_lt_succ hr'
    rw [hsplit, Finset.prod_insert (by simp [Fin.succ_ne_zero]),
      Finset.prod_image fun _ _ _ _ h => Fin.succ_inj.mp h]
    congr 1
  · rw [if_neg hi0, one_mul]
    have hipos : 0 < i.1 := Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
    by_cases hki : k.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt i k hki]; dsimp [barSign]; symm
      refine Finset.prod_bij (fun r _ => (⟨r.1, Nat.lt_succ_of_lt r.2⟩ : Fin (p + 1)))
        (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun b hb => ⟨⟨b.1, lt_of_lt_of_le (Finset.mem_filter.mp hb).2 (Nat.le_of_lt_succ k.2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩)
        (fun r hr => by
          have hrk : r.1 < k.1 := (Finset.mem_filter.mp hr).2
          have hki' : k.1 < i.1 := hki
          dsimp [barFace]; rw [if_pos (by omega)])
    · rw [Fin.succAbove_of_le_castSucc i k (le_of_not_gt hki)]
      have hik : i.1 ≤ k.1 := le_of_not_gt hki
      let j : Fin p := ⟨i.1 - 1, by have := k.2; omega⟩
      have hj1 : j.1 + 1 = i.1 := Nat.sub_add_cancel hipos
      let jL : Fin (p + 1) := ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      let jR : Fin (p + 1) := ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
      dsimp [barSign]
      have hsplitR : Finset.univ.filter (fun r : Fin p => r.1 < k.1) =
          insert j ((Finset.univ.filter fun r : Fin p => r.1 < j.1) ∪
            (Finset.univ.filter fun r : Fin p => j.1 < r.1 ∧ r.1 < k.1)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_union, Fin.ext_iff, j]; omega
      have hsplitL : Finset.univ.filter (fun r : Fin (p + 1) => r.1 < k.1 + 1) =
          insert jL (insert jR ((Finset.univ.filter fun r : Fin (p + 1) => r.1 < j.1) ∪
            (Finset.univ.filter fun r : Fin (p + 1) => j.1 + 1 < r.1 ∧ r.1 < k.1 + 1))) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_union, Fin.ext_iff, jL, jR, j]; omega
      rw [hsplitL, hsplitR,
        Finset.prod_insert (by simp [Fin.ext_iff, jL, jR]),
        Finset.prod_insert (by simp [jR]),
        Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2; omega),
        Finset.prod_insert (by simp),
        Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2; omega)]
      have hmid : signHomZ4 (barFace i g j) = signHomZ4 (g jL) * signHomZ4 (g jR) := by
        dsimp [barFace]; rw [if_neg (by omega), if_pos hj1, map_mul]
      have hpre : ∏ r ∈ Finset.univ.filter (fun r : Fin (p + 1) => r.1 < j.1), signHomZ4 (g r) =
          ∏ r ∈ Finset.univ.filter (fun r : Fin p => r.1 < j.1), signHomZ4 (barFace i g r) := by
        symm; refine Finset.prod_bij (fun r _ => (⟨r.1, Nat.lt_succ_of_lt r.2⟩ : Fin (p + 1)))
          (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun b hb => ⟨⟨b.1, lt_trans (Finset.mem_filter.mp hb).2 j.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩)
          (fun r hr => by
            have := (Finset.mem_filter.mp hr).2; dsimp [barFace]; rw [if_pos (by omega)])
      have hpost : ∏ r ∈ Finset.univ.filter
            (fun r : Fin (p + 1) => j.1 + 1 < r.1 ∧ r.1 < k.1 + 1), signHomZ4 (g r) =
          ∏ r ∈ Finset.univ.filter (fun r : Fin p => j.1 < r.1 ∧ r.1 < k.1),
            signHomZ4 (barFace i g r) := by
        symm; refine Finset.prod_bij (fun r _ => (⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : Fin (p + 1)))
          (fun r hr => by
            have h := (Finset.mem_filter.mp hr).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun _ _ _ _ h => Fin.ext (Nat.succ.inj (Fin.mk.inj h)))
          (fun b hb => by
            have h := (Finset.mem_filter.mp hb).2
            exact ⟨⟨b.1 - 1, by omega⟩,
              by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
              Fin.ext (Nat.sub_add_cancel (by omega))⟩)
          (fun r hr => by
            have h := (Finset.mem_filter.mp hr).2
            dsimp [barFace]; rw [if_neg (by omega), if_neg (by omega)])
      rw [hmid, hpre, hpost, mul_assoc]

lemma stepSLp_face {p : ℕ} (i : Fin (p + 2)) (g : Fin (p + 1) → StableGL (ZMod 4))
    (u : ↥(stdSimplex ℝ (Fin (p + 1)))) :
    rpProj (stepSLp (barSign g) (simplexCoface i u)) =
      rpProj (stepSLp (barSign (barFace i g)) u) := by
  have hcut : ∀ k : Fin (p + 1),
      cutLo (simplexCoface i u) (i.succAbove k) = cutLo u k ∧
      cutHi (simplexCoface i u) (i.succAbove k) = cutHi u k := fun k => by
    have hlo : cutLo (simplexCoface i u) (i.succAbove k) = cutLo u k := by
      dsimp [cutLo]
      have hzero : ∑ b ∈ Finset.univ.filter (fun b : Fin (p + 2) => b.1 < (i.succAbove k).1),
            (simplexCoface i u).1 b =
          ∑ b ∈ Finset.univ.filter (fun b : Fin (p + 2) => b.1 < (i.succAbove k).1 ∧ b ≠ i),
            (simplexCoface i u).1 b := by
        refine (Finset.sum_subset (fun b hb => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩)
          fun b hb hnb => ?_).symm
        have hlt := (Finset.mem_filter.mp hb).2
        have hbi : b = i := by_contra fun hne => hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hne⟩)
        rw [hbi, simplexCoface_apply_self]
      rw [hzero]; symm
      refine Finset.sum_bij (fun a _ => i.succAbove a)
        (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Fin.succAboveOrderEmb i).strictMono (Finset.mem_filter.mp ha).2, Fin.succAbove_ne i a⟩)
        (fun _ _ _ _ h => Fin.succAbove_right_injective h)
        (fun b hb => by
          obtain ⟨_, hlt, hne⟩ := Finset.mem_filter.mp hb
          obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Fin.succAboveOrderEmb i).lt_iff_lt.mp hlt⟩, rfl⟩)
        (fun a _ => (simplexCoface_apply_succAbove i u a).symm)
    exact ⟨hlo, by dsimp [cutHi]; rw [hlo, simplexCoface_apply_succAbove]⟩
  let s : ℤˣ := if i = 0 then signHomZ4 (g 0) else 1
  have hlp : (stepSLp (barSign g) (simplexCoface i u)).1 =
      ((s : ℤ) : ℝ) • (stepSLp (barSign (barFace i g)) u).1 := by
    dsimp [stepSLp]; rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_muI_Ico.mono fun t ht => ?_)
    obtain ⟨k, hk⟩ := stepRaw_exists_bin u ht
    have hk' : t ∈ Set.Ico (cutLo (simplexCoface i u) (i.succAbove k))
        (cutHi (simplexCoface i u) (i.succAbove k)) := by rwa [(hcut k).1, (hcut k).2]
    rw [stepRaw_val_of_mem _ _ hk', Pi.smul_apply, stepRaw_val_of_mem _ _ hk,
      smul_eq_mul, barSign_coface i g k]
    change (((s * barSign (barFace i g) k : ℤˣ) : ℤ) : ℝ) = _
    push_cast; rfl
  have hsub : stepSLp (barSign g) (simplexCoface i u) =
      ⟨((s : ℤ) : ℝ) • (stepSLp (barSign (barFace i g)) u).1,
        hlp ▸ (stepSLp (barSign g) (simplexCoface i u)).2⟩ := Subtype.ext hlp
  rw [hsub]; exact rpProj_sign s _

lemma barSign_degen {p : ℕ} (j : Fin (p + 1)) (g : Fin p → StableGL (ZMod 4))
    (k : Fin (p + 2)) :
    barSign (barDegen j g) k = barSign g (Fin.predAbove j k) := by
  dsimp [barSign]
  by_cases hkj : k ≤ j.castSucc
  · have hpred : (Fin.predAbove j k).1 = k.1 := by
      rw [Fin.predAbove_of_le_castSucc j k hkj]; rfl
    symm
    refine Finset.prod_bij (fun r _ => (⟨r.1, Nat.lt_succ_of_lt r.2⟩ : Fin (p + 1)))
      (fun r hr => by have := (Finset.mem_filter.mp hr).2; simp; omega)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun b hb => by
        have hbk : b.1 < k.1 := (Finset.mem_filter.mp hb).2
        have hbj : b.1 < j.1 := lt_of_lt_of_le hbk hkj
        exact ⟨⟨b.1, lt_of_lt_of_le hbj (Nat.le_of_lt_succ j.2)⟩, by simp [hpred, hbk], rfl⟩)
      (fun r hr => by
        have hrk : r.1 < k.1 := hpred ▸ (Finset.mem_filter.mp hr).2
        have hlt : r.1 < j.1 := lt_of_lt_of_le hrk hkj
        dsimp [barDegen]; rw [dif_pos hlt])
  · have hjk : j.castSucc < k := lt_of_not_ge hkj
    have hjk' : j.1 < k.1 := hjk
    have hpred : (Fin.predAbove j k).1 = k.1 - 1 := by
      rw [Fin.predAbove_of_castSucc_lt j k hjk]
      have hk0 : k ≠ 0 := fun h => by rw [h] at hjk'; exact Nat.not_lt_zero _ hjk'
      simp
    have hdrop : ∏ r ∈ Finset.univ.filter (fun r : Fin (p + 1) => r.1 < k.1),
          signHomZ4 (barDegen j g r) =
        ∏ r ∈ Finset.univ.filter (fun r : Fin (p + 1) => r.1 < k.1 ∧ r ≠ j),
          signHomZ4 (barDegen j g r) := by
      refine (Finset.prod_subset (fun r hr => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.1⟩)
        fun r hr hnr => ?_).symm
      have hlt := (Finset.mem_filter.mp hr).2
      have hrj : r = j := by_contra fun hne => hnr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hne⟩)
      subst hrj; dsimp [barDegen]; rw [dif_neg (lt_irrefl _), dif_pos rfl, map_one]
    rw [hdrop]; symm
    refine Finset.prod_bij
      (fun r _ => if r.1 < j.1 then (⟨r.1, Nat.lt_succ_of_lt r.2⟩ : Fin (p + 1))
                  else ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)
      (fun r hr => by
        have hrk : r.1 < k.1 - 1 := hpred ▸ (Finset.mem_filter.mp hr).2
        split_ifs <;> simp [Fin.ext_iff] <;> omega)
      (fun r₁ _ r₂ _ h => by
        by_cases h1 : r₁.1 < j.1 <;> by_cases h2 : r₂.1 < j.1 <;>
          simp only [h1, h2, ↓reduceIte, Fin.ext_iff] at h <;> exact Fin.ext (by omega))
      (fun b hb => by
        obtain ⟨_, hbk, hne⟩ := Finset.mem_filter.mp hb
        have hnev : b.1 ≠ j.1 := Fin.val_ne_of_ne hne
        by_cases hbj : b.1 < j.1
        · exact ⟨⟨b.1, lt_of_lt_of_le hbj (Nat.le_of_lt_succ j.2)⟩,
            by simp [hpred]; omega, by simp [hbj]⟩
        · refine ⟨⟨b.1 - 1, by have := b.2; omega⟩, by simp [hpred]; omega, ?_⟩
          dsimp; rw [if_neg (by omega)]; exact Fin.ext (Nat.sub_add_cancel (by omega)))
      (fun r _ => by
        split_ifs with hrj
        · dsimp [barDegen]; rw [dif_pos hrj]
        · dsimp [barDegen]; rw [dif_neg (by omega), if_neg (by omega)])

lemma stepSLp_degen {p : ℕ} (j : Fin (p + 1)) (g : Fin p → StableGL (ZMod 4))
    (u : ↥(stdSimplex ℝ (Fin (p + 2)))) :
    stepSLp (barSign (barDegen j g)) u = stepSLp (barSign g) (simplexCodegen j u) := by
  have hmono : Monotone (Fin.predAbove j) := Fin.predAbove_right_monotone j
  have hbin : ∀ (k : Fin (p + 2)) {t : ℝ}, t ∈ Set.Ico (cutLo u k) (cutHi u k) →
      t ∈ Set.Ico (cutLo (simplexCodegen j u) (Fin.predAbove j k))
        (cutHi (simplexCodegen j u) (Fin.predAbove j k)) := fun k t ht => by
    let m := Fin.predAbove j k
    have hlo : cutLo (simplexCodegen j u) m ≤ cutLo u k := by
      dsimp [cutLo, simplexCodegen]
      rw [← Finset.sum_biUnion (fun _ _ _ _ hab => Finset.disjoint_left.mpr fun _ h1 h2 =>
        hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun r _ _ => u.2.1 r)
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      obtain ⟨a, ham, hra⟩ := hr
      by_contra hge
      exact not_lt_of_ge (hra ▸ hmono (le_of_not_gt hge)) ham
    have hhi : cutHi u k ≤ cutHi (simplexCodegen j u) m := by
      dsimp [cutHi, cutLo, simplexCodegen]
      have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 2) => i.1 < k.1), u.1 i) + u.1 k =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 2) => i.1 ≤ k.1), u.1 i := by
        have hfilt : Finset.univ.filter (fun i : Fin (p + 2) => i.1 ≤ k.1) =
            insert k (Finset.univ.filter (fun i : Fin (p + 2) => i.1 < k.1)) := by
          ext i; simp [Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp), add_comm]
      have h2 : (∑ a ∈ Finset.univ.filter (fun a : Fin (p + 1) => a.1 < m.1),
            ∑ r ∈ Finset.univ.filter (fun r : Fin (p + 2) => Fin.predAbove j r = a), u.1 r) +
          (∑ r ∈ Finset.univ.filter (fun r : Fin (p + 2) => Fin.predAbove j r = m), u.1 r) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (p + 2) => (Fin.predAbove j r).1 ≤ m.1), u.1 r := by
        have hfilt : Finset.univ.filter (fun a : Fin (p + 1) => a.1 ≤ m.1) =
            insert m (Finset.univ.filter (fun a : Fin (p + 1) => a.1 < m.1)) := by
          ext a; simp [Fin.ext_iff]; omega
        have hins := (Finset.sum_insert (s := Finset.univ.filter (fun a : Fin (p + 1) => a.1 < m.1))
          (a := m) (f := fun a => ∑ r ∈ Finset.univ.filter (fun r : Fin (p + 2) =>
            Fin.predAbove j r = a), u.1 r) (by simp)).symm
        rw [add_comm, hins, ← hfilt,
          ← Finset.sum_biUnion (fun _ _ _ _ hab => Finset.disjoint_left.mpr fun _ h1 h2 =>
            hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        congr 1; ext r; simp
      rw [h1, h2]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono (Finset.mem_filter.mp hr).2⟩)
        (fun r _ _ => u.2.1 r)
    exact ⟨le_trans hlo ht.1, lt_of_lt_of_le ht.2 hhi⟩
  apply Subtype.ext; dsimp [stepSLp]
  refine MemLp.toLp_congr _ _ (ae_muI_Ico.mono fun t ht => ?_)
  obtain ⟨k, hk⟩ := stepRaw_exists_bin u ht
  rw [stepRaw_val_of_mem _ _ hk, stepRaw_val_of_mem _ _ (hbin k hk), barSign_degen]

noncomputable def bglMapZ4 : C(BGL (StableGL (ZMod 4)), RPLp) :=
  let cellFn : BGLCell (StableGL (ZMod 4)) → RPLp :=
    fun ⟨_, g, u⟩ => rpProj (stepSLp (barSign g) u)
  have hcell_c : Continuous cellFn :=
    continuous_sigma fun p => by
      have : DiscreteTopology (DiscType (Fin p → StableGL (ZMod 4))) := ⟨rfl⟩
      exact continuous_prod_of_discrete_left.mpr fun g =>
        rpProj_continuous.comp (stepSLp_continuous (barSign g))
  have hrel : ∀ a b, BGLRel (StableGL (ZMod 4)) a b → cellFn a = cellFn b := by
    rintro _ _ (⟨_, i, g, u⟩ | ⟨_, j, g, u⟩)
    · exact stepSLp_face i g u
    · exact congrArg rpProj (stepSLp_degen j g u)
  ⟨Quot.lift cellFn hrel, continuous_quot_lift hrel hcell_c⟩

lemma bglMapZ4_base : bglMapZ4 (bglBase (StableGL (ZMod 4))) = rpProj slpOne := by
  let pt0 : ↥(stdSimplex ℝ (Fin 1)) :=
    ⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp⟩⟩
  change rpProj (stepSLp (barSign Fin.elim0) pt0) = rpProj slpOne
  congr 1; apply Subtype.ext; dsimp only [stepSLp, slpOne]
  refine MemLp.toLp_congr _ constOneMemLp (ae_muI_Ico.mono fun t ht => ?_)
  have hk : t ∈ Set.Ico (cutLo pt0 0) (cutHi pt0 0) := by
    simp [cutLo, cutHi, pt0, ht.1, ht.2]
  rw [stepRaw_val_of_mem (barSign Fin.elim0) pt0 hk]; simp [barSign]

lemma bglMapZ4_edge_elem (e : ↥(elemSubgroup (ZMod 4))) (s : ↥unitInterval) :
    bglMapZ4 (bglEdgeLoop e.1 s) = rpProj slpOne := by
  have hsg : ∀ k : Fin 2, barSign (fun _ : Fin 1 => e.1) k = 1 := fun k => by
    dsimp [barSign]; exact Finset.prod_eq_one fun r _ => by fin_cases r; exact signHomZ4_elem e
  let us : ↥(stdSimplex ℝ (Fin 2)) :=
    ⟨fun k => if k = 0 then 1 - s.1 else s.1,
      ⟨fun k => by by_cases h : k = 0 <;> simp [h, s.2.1, s.2.2],
       (Fin.sum_univ_two _).trans (sub_add_cancel 1 s.1)⟩⟩
  change rpProj (stepSLp (barSign (fun _ : Fin 1 => e.1)) us) = rpProj slpOne
  congr 1; apply Subtype.ext; dsimp only [stepSLp, slpOne]
  refine MemLp.toLp_congr _ constOneMemLp (ae_muI_Ico.mono fun t ht => ?_)
  obtain ⟨k, hk⟩ := stepRaw_exists_bin us ht
  rw [stepRaw_val_of_mem _ us hk, hsg k]; simp

noncomputable def bgl2MapZ4 : C(BGL2 (ZMod 4), RPLp) :=
  let sumFn : BGL (StableGL (ZMod 4)) ⊕ (DiscType ↥(elemSubgroup (ZMod 4)) × EucDisk 2) → RPLp :=
    Sum.elim bglMapZ4 (fun _ => rpProj slpOne)
  have hrel : ∀ a b, BGL2Rel (ZMod 4) a b → sumFn a = sumFn b := by
    rintro _ _ ⟨e, z⟩; exact bglMapZ4_edge_elem e (circleAngle z)
  ⟨Quot.lift sumFn hrel, continuous_quot_lift hrel (bglMapZ4.continuous.sumElim continuous_const)⟩

noncomputable def bglPlusMapZ4 : C(BGLPlus (ZMod 4), RPLp) :=
  let α := quillenAttach3 (ZMod 4)
  let ext3 : ↥(elemSubgroup (ZMod 4)) → C(EucDisk 3, RPLp) :=
    fun e => (rpLp_extend_disk3 (bgl2MapZ4.comp (α e))).choose
  let sumFn : BGL2 (ZMod 4) ⊕ (DiscType ↥(elemSubgroup (ZMod 4)) × EucDisk 3) → RPLp :=
    Sum.elim bgl2MapZ4 (fun ⟨e, x⟩ => ext3 e x)
  have hsc : Continuous sumFn := bgl2MapZ4.continuous.sumElim (by
    have : DiscreteTopology (DiscType ↥(elemSubgroup (ZMod 4))) := ⟨rfl⟩
    exact continuous_prod_of_discrete_left.mpr fun e => (ext3 e).continuous)
  have hrel : ∀ a b, BGL3Rel (ZMod 4) α a b → sumFn a = sumFn b := by
    rintro _ _ ⟨e, z⟩
    exact ((rpLp_extend_disk3 (bgl2MapZ4.comp (α e))).choose_spec z).symm
  ⟨Quot.lift sumFn hrel, continuous_quot_lift hrel hsc⟩

theorem quillenK_zmod4_one_nontrivial : Nontrivial (QuillenK (ZMod 4) 1) := by
  let pt0 : ↥(stdSimplex ℝ (Fin 1)) :=
    ⟨fun _ => 1, ⟨fun _ => zero_le_one, (Finset.sum_const (1 : ℝ)).trans (one_smul ℕ 1)⟩⟩
  let uSimp : ↥unitInterval → ↥(stdSimplex ℝ (Fin 2)) := fun s =>
    ⟨fun k => if k = 0 then 1 - s.1 else s.1,
      ⟨fun k => by by_cases h : k = 0 <;> simp [h, s.2.1, s.2.2],
        (Fin.sum_univ_two _).trans (sub_add_cancel 1 s.1)⟩⟩
  have huSimp_c : Continuous uSimp :=
    (continuous_pi fun k => by
      by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte] <;> fun_prop).subtype_mk _
  let loopBGL : ↥unitInterval → BGL (StableGL (ZMod 4)) := bglEdgeLoop gNegOne
  have hloopBGL_c : Continuous loopBGL :=
    have hsm : Continuous (Sigma.mk (β := fun p : ℕ =>
        DiscType (Fin p → StableGL (ZMod 4)) × ↥(stdSimplex ℝ (Fin (p + 1)))) 1) :=
      continuous_sigmaMk
    continuous_quot_mk.comp (hsm.comp (continuous_const.prodMk huSimp_c))
  have hloop0 : loopBGL 0 = bglBase (StableGL (ZMod 4)) := by
    have hcf : uSimp 0 = simplexCoface (1 : Fin 2) pt0 := by
      apply Subtype.ext; ext k; fin_cases k
      · have h := simplexCoface_apply_succAbove (1 : Fin 2) pt0 0
        simpa [uSimp, pt0, Fin.succAbove] using h.symm
      · exact (simplexCoface_apply_self (1 : Fin 2) pt0).symm.trans (by simp)
    have hbf : barFace (1 : Fin 2) (fun _ : Fin 1 => gNegOne) = Fin.elim0 := by
      ext k; exact Fin.elim0 k
    have hcell : (⟨1, fun _ : Fin 1 => gNegOne, uSimp 0⟩ : BGLCell (StableGL (ZMod 4))) =
        ⟨1, fun _ : Fin 1 => gNegOne, simplexCoface (1 : Fin 2) pt0⟩ := by rw [hcf]
    have hbase : (⟨0, barFace (1 : Fin 2) (fun _ : Fin 1 => gNegOne), pt0⟩ :
        BGLCell (StableGL (ZMod 4))) = ⟨0, Fin.elim0, pt0⟩ := by rw [hbf]
    exact (congrArg (Quot.mk _) hcell).trans
      ((Quot.sound (BGLRel.face 0 1 (fun _ : Fin 1 => gNegOne) pt0)).trans
        (congrArg (Quot.mk _) hbase))
  have hloop1 : loopBGL 1 = bglBase (StableGL (ZMod 4)) := by
    have hcf : uSimp 1 = simplexCoface (0 : Fin 2) pt0 := by
      apply Subtype.ext; ext k; fin_cases k
      · simpa [uSimp] using (simplexCoface_apply_self (0 : Fin 2) pt0).symm
      · have h := simplexCoface_apply_succAbove (0 : Fin 2) pt0 0
        simpa [uSimp, pt0, Fin.succAbove] using h.symm
    have hbf : barFace (0 : Fin 2) (fun _ : Fin 1 => gNegOne) = Fin.elim0 := by
      ext k; exact Fin.elim0 k
    have hcell : (⟨1, fun _ : Fin 1 => gNegOne, uSimp 1⟩ : BGLCell (StableGL (ZMod 4))) =
        ⟨1, fun _ : Fin 1 => gNegOne, simplexCoface (0 : Fin 2) pt0⟩ := by rw [hcf]
    have hbase : (⟨0, barFace (0 : Fin 2) (fun _ : Fin 1 => gNegOne), pt0⟩ :
        BGLCell (StableGL (ZMod 4))) = ⟨0, Fin.elim0, pt0⟩ := by rw [hbf]
    exact (congrArg (Quot.mk _) hcell).trans
      ((Quot.sound (BGLRel.face 0 0 (fun _ : Fin 1 => gNegOne) pt0)).trans
        (congrArg (Quot.mk _) hbase))
  let ι : BGL (StableGL (ZMod 4)) → BGLPlus (ZMod 4) :=
    bglToBgl3 (ZMod 4) (quillenAttach3 (ZMod 4))
  have hιc : Continuous ι := continuous_quot_mk.comp
    (continuous_inl.comp (continuous_quot_mk.comp continuous_inl))
  let gl : GenLoop (Fin 1) (BGLPlus (ZMod 4)) (bglPlusBase (ZMod 4)) :=
    ⟨⟨fun v => ι (loopBGL (v 0)), hιc.comp (hloopBGL_c.comp (continuous_apply 0))⟩,
      fun v hv => by
        obtain ⟨i, hi | hi⟩ := hv
        · fin_cases i; have h0 : v 0 = 0 := hi; change ι (loopBGL (v 0)) = _; rw [h0, hloop0]; rfl
        · fin_cases i; have h1 : v 0 = 1 := hi; change ι (loopBGL (v 0)) = _; rw [h1, hloop1]; rfl⟩
  refine ⟨⟨Quotient.mk _ gl, Quotient.mk _ GenLoop.const, fun heq => ?_⟩⟩
  obtain ⟨H⟩ := Quotient.exact heq
  let γ : ↥unitInterval → SLp := fun s =>
    stepSLp (barSign (fun _ : Fin 1 => gNegOne)) (uSimp s)
  have hγc : Continuous γ := (stepSLp_continuous _).comp huSimp_c
  have hγ0 : γ 0 = slpOne := by
    apply Subtype.ext; dsimp only [γ, stepSLp, slpOne]
    refine MemLp.toLp_congr _ constOneMemLp (ae_muI_Ico.mono fun t ht => ?_)
    have hk : t ∈ Set.Ico (cutLo (uSimp 0) 0) (cutHi (uSimp 0) 0) := by
      simp [cutLo, cutHi, uSimp, ht.1, ht.2]
    rw [stepRaw_val_of_mem _ _ hk]; simp [barSign]
  have hγ1 : γ 1 = slpNegOne := by
    apply Subtype.ext; dsimp only [γ, stepSLp, slpNegOne, slpOne]
    rw [← MemLp.toLp_neg constOneMemLp]
    refine MemLp.toLp_congr _ constOneMemLp.neg (ae_muI_Ico.mono fun t ht => ?_)
    have hlo : cutLo (uSimp 1) 1 = 0 := by
      dsimp [cutLo]; exact Finset.sum_eq_zero fun k hk => by
        have hk0 : k = 0 := Fin.ext (by have := (Finset.mem_filter.mp hk).2; omega)
        simp [hk0, uSimp]
    have hu1 : (uSimp 1).1 1 = 1 := by simp [uSimp]
    have hk : t ∈ Set.Ico (cutLo (uSimp 1) 1) (cutHi (uSimp 1) 1) :=
      ⟨by rw [hlo]; exact ht.1, by rw [cutHi, hlo, hu1, zero_add]; exact ht.2⟩
    rw [stepRaw_val_of_mem _ _ hk]
    have hσ1 : barSign (fun _ : Fin 1 => gNegOne) 1 = -1 := by
      simp [barSign, signHomZ4_gNegOne]
    simp [hσ1]
  let F : ↥unitInterval × ↥unitInterval → RPLp := fun ⟨s, t⟩ => bglPlusMapZ4 (H (s, fun _ => t))
  have hFc : Continuous F := bglPlusMapZ4.continuous.comp
    (H.continuous.comp (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd)))
  have hbase_rp : bglPlusMapZ4 (bglPlusBase (ZMod 4)) = rpProj (γ 0) := by
    rw [hγ0]; exact bglMapZ4_base
  exact not_nullhomotopic_of_antipodal_lift hγc (by rw [hγ1, hγ0]; exact slpNegOne_ne_slpOne) F hFc
    (fun t => by dsimp [F]; rw [H.apply_zero]; rfl)
    (fun t => by dsimp [F]; rw [H.apply_one]; exact hbase_rp)
    (fun s => by
      have hp : H (s, fun _ => (0 : ↥unitInterval)) = bglPlusBase (ZMod 4) :=
        (H.prop' s (fun _ => 0) ⟨0, Or.inl rfl⟩).trans
          (by change ι (loopBGL 0) = _; rw [hloop0]; rfl)
      dsimp only [F]; rw [hp]; exact hbase_rp)
    (fun s => by
      have hp : H (s, fun _ => (1 : ↥unitInterval)) = bglPlusBase (ZMod 4) :=
        (H.prop' s (fun _ => 1) ⟨0, Or.inr rfl⟩).trans
          (by change ι (loopBGL 1) = _; rw [hloop1]; rfl)
      dsimp only [F]; rw [hp]; exact hbase_rp)

theorem disproof_main :
    ¬ (∀ (A : Type) [Ring A] (k : ℕ),
      Nonempty (ProposedK A (k + 1) ≃* QuillenK A (k + 1))) := by
  intro hall
  obtain ⟨e⟩ := hall (ZMod 4) 0
  have : Subsingleton (ProposedK (ZMod 4) 1) := proposedK_zmod4_one_subsingleton
  obtain ⟨x, y, hxy⟩ := quillenK_zmod4_one_nontrivial
  exact hxy (e.symm.injective (Subsingleton.elim (e.symm x) (e.symm y)))

end OMA.P_mo_510849

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510849.main) :=
  OMA.P_mo_510849.disproof_main
