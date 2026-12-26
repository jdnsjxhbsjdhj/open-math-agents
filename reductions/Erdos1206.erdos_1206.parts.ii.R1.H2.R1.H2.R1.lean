import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1

namespace OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1_H2_R1

open Filter

/-- Coordinatewise stabilization for triangular arrays with finite alphabets. -/
def H1 : Prop :=
  ∀ (b : ℕ → ℕ) (a : ℕ → (i : ℕ) → Fin (b i + 1)),
    ∃ (f : (i : ℕ) → Fin (b i + 1)) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i : ℕ, ∀ᶠ n in atTop, a (φ n) i = f i

theorem stabilization : H1 := by
  intro b a
  obtain ⟨f, φ, hφ, h⟩ := CompactSpace.tendsto_subseq a
  refine ⟨f, φ, hφ, fun i => ?_⟩
  have hi := tendsto_pi_nhds.mp h i
  rw [nhds_discrete] at hi
  exact tendsto_pure.mp hi

/-- In each consecutive pair of a finite increasing list, at least one index
cannot close a collision with earlier entries. The growth constant is uniform
in the list length. No compatibility between lists is required. -/
def H2 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ, ∃ g : Fin (2 * N) → ℕ, StrictMono g ∧
    ∀ r : Fin N, ∃ t : Fin (2 * N), 2 * r.val ≤ t.val ∧ t.val < 2 * r.val + 2 ∧
      g t ≤ K * (r.val + 1) ∧
      ∀ x y z : Fin (2 * N), x < y → y ≤ z → z < t →
        (g t - g z) * (g t ^ 2 + g t * g z + g z ^ 2) ≠
        (g y - g x) * (g y ^ 2 + g y * g x + g x ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1.H2 := by
  intro compact h
  obtain ⟨K, hK, h⟩ := h
  let b := fun i : ℕ => K * (i + 1)
  have rows : ∀ N : ℕ, ∃ a : (i : ℕ) → Fin (b i + 1),
      (∀ i j : ℕ, i < j → j < N → (a i).val < (a j).val) ∧
      ∀ i j k l : ℕ, i < k → k ≤ l → l < j → j < N →
        (a i).val ^ 3 + (a j).val ^ 3 ≠ (a k).val ^ 3 + (a l).val ^ 3 := by
    intro N
    obtain ⟨g, hg, hs⟩ := h N
    choose t ht hu hb hc using hs
    have mono : StrictMono t := by
      intro i j hij
      have := hu i
      have := ht j
      omega
    let a : (i : ℕ) → Fin (b i + 1) := fun i =>
      if hi : i < N then ⟨g (t ⟨i, hi⟩), Nat.lt_succ_of_le (hb ⟨i, hi⟩)⟩ else 0
    refine ⟨a, ?_, ?_⟩
    · intro i j hij hj
      simp only [a, dif_pos hj, dif_pos (hij.trans hj)]
      exact hg (mono (Fin.mk_lt_mk.mpr hij))
    · intro i j k l hik hkl hlj hj
      have hl := hlj.trans hj
      have hk := hkl.trans_lt hl
      have hi := hik.trans hk
      simp only [a, dif_pos hi, dif_pos hj, dif_pos hk, dif_pos hl]
      intro he
      have hxy := mono (show (⟨i, hi⟩ : Fin N) < ⟨k, hk⟩ from hik)
      have hyz := mono.monotone (show (⟨k, hk⟩ : Fin N) ≤ ⟨l, hl⟩ from hkl)
      have hzt := mono (show (⟨l, hl⟩ : Fin N) < ⟨j, hj⟩ from hlj)
      apply hc ⟨j, hj⟩ _ _ _ hxy hyz hzt
      have gap : ∀ u v : ℕ, v ≤ u →
          (u - v) * (u ^ 2 + u * v + v ^ 2) + v ^ 3 = u ^ 3 := by
        intro u v hv
        obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hv
        rw [Nat.add_sub_cancel_left]
        ring
      have := gap _ _ (hg hzt).le
      have := gap _ _ (hg hxy).le
      omega
  choose a ha hc using rows
  obtain ⟨f, φ, hφ, hf⟩ := compact b a
  refine ⟨fun i => (f i).val, ?_, ?_, 2 * K, 1, by omega, ?_⟩
  · intro i j hij
    obtain ⟨n, hi, hj, hn⟩ := ((hf i).and ((hf j).and (eventually_gt_atTop j))).exists
    dsimp only
    rw [← hi, ← hj]
    exact ha _ i j hij (hn.trans_le (hφ.id_le n))
  · intro i j k l hik hkl hlj
    obtain ⟨n, hi, hj, hk, hl, hn⟩ :=
      ((hf i).and ((hf j).and ((hf k).and ((hf l).and (eventually_gt_atTop j))))).exists
    dsimp only
    rw [← hi, ← hj, ← hk, ← hl]
    exact hc _ i j k l hik hkl hlj (hn.trans_le (hφ.id_le n))
  · intro i hi
    calc
      _ ≤ K * (i + 1) := Nat.le_of_lt_succ (f i).isLt
      _ ≤ K * (i + i) := Nat.mul_le_mul_left K (by omega)
      _ = _ := by ring

end OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1_H2_R1
