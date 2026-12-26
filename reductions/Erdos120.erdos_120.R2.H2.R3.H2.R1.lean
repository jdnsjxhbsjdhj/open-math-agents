import OMAReductions.R_Erdos120_erdos_120_R2_H2_R3

namespace OMA.R_Erdos120_erdos_120_R2_H2_R3_H2_R1

open Filter Topology

/-- A small exceptional set can be avoided by one common cyclic shift.
The forbidden shifts are contained in the image of E × E under subtraction. -/
def H1 : Prop :=
  ∀ (M : ℕ) (E : Finset ℕ), E.card * E.card < M →
    ∃ t : ℕ, t < M ∧ ∀ x : ℕ, x < M → x ∈ E →
      ∃ y : ℕ, y < M ∧ y ∉ E ∧ (y + t) % M = x

/-- Almost everywhere hitting with unrestricted witness indices. The exceptional
columns may contain arbitrarily many missed scales. -/
def H2 : Prop :=
  ∀ b : ℕ → ℝ, StrictAnti b → (∀ n, 0 < b n) → b 0 = 1 →
    (∀ n, b (n + 1) ≤ (1 / 2) * b n) →
    Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 0) →
    ∀ s δ : ℝ, 0 < s → 0 < δ →
      ∃ (M Q : ℕ) (A E : Finset ℕ), 1 ≤ Q ∧ (M : ℝ) * s ≤ Q ∧
        (A.card : ℝ) ≤ δ * M ∧ E.card * E.card < M ∧
        ∀ x : ℕ, x < M → x ∉ E → ∀ j : ℕ, j < Q → ∃ n : ℕ,
          (x + Nat.floor ((M : ℝ) * (1 + (j : ℝ) / Q) * s * b n)) % M ∈ A

theorem shift_exists : H1 := by
  intro M E h
  let d : ℕ × ℕ → ℕ := fun p =>
    if p.2 ≤ p.1 then p.1 - p.2 else p.1 + M - p.2
  let D := (E ×ˢ E).image d
  have small : D.card < M := by
    apply lt_of_le_of_lt Finset.card_image_le
    simpa using h
  have missing : ∃ t ∈ Finset.range M, t ∉ D := by
    by_contra! bad
    have sub : Finset.range M ⊆ D := fun t ht => bad t ht
    have := Finset.card_le_card sub
    rw [Finset.card_range] at this
    omega
  obtain ⟨t, ht, hmiss⟩ := missing
  rw [Finset.mem_range] at ht
  refine ⟨t, ht, ?_⟩
  intro x hx hex
  let y := if t ≤ x then x - t else x + M - t
  have hy : y < M := by unfold y; split <;> omega
  refine ⟨y, hy, ?_, ?_⟩
  · intro hey
    apply hmiss
    refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hex, hey⟩, ?_⟩
    simp only [d, y]
    split_ifs <;> omega
  · by_cases le : t ≤ x
    · rw [show y + t = x by simp [y, le], Nat.mod_eq_of_lt hx]
    · rw [show y + t = x + M by unfold y; split <;> omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R2_H2_R3.H2 := by
  intro shift sparse b ha hp hz hh hr s ε hs hε
  obtain ⟨M, Q, A, E, hQ, hscale, hA, hE, hit⟩ :=
    sparse b ha hp hz hh hr s (ε / 32) hs (by positivity)
  obtain ⟨t, ht, avoid⟩ := shift M E hE
  let H := A ∪ A.image (fun z => (z + t) % M)
  have cover : ∀ x : Fin M, ∀ j : Fin Q, ∃ n : ℕ,
      (x.val + Nat.floor ((M : ℝ) * (1 + (j.val : ℝ) / Q) * s * b n)) % M ∈ H := by
    intro x j
    by_cases hx : x.val ∈ E
    · obtain ⟨y, hy, hgood, heq⟩ := avoid x.val x.isLt hx
      obtain ⟨n, hn⟩ := hit y hy hgood j.val j.isLt
      refine ⟨n, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hn, ?_⟩)⟩
      rw [Nat.mod_add_mod, Nat.add_right_comm y, ← heq, Nat.mod_add_mod]
    · obtain ⟨n, hn⟩ := hit x.val x.isLt hx j.val j.isLt
      exact ⟨n, Finset.mem_union_left _ hn⟩
  choose f hf using cover
  let N := Finset.univ.sup (fun x : Fin M => Finset.univ.sup (f x)) + 1
  have hcard : H.card ≤ A.card + A.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hreal : (H.card : ℝ) ≤ (A.card : ℝ) + A.card := by exact_mod_cast hcard
  have hbound : (H.card : ℝ) ≤ ε / 16 * M := by linarith
  have hnon : H.Nonempty := ⟨_, hf ⟨0, by omega⟩ ⟨0, hQ⟩⟩
  have hone : (1 : ℝ) ≤ H.card := by exact_mod_cast Finset.card_pos.mpr hnon
  refine ⟨N, M, Q, Nat.succ_pos _, by omega, hQ, by linarith, hscale, H, hbound, ?_⟩
  intro x hx j hj
  refine ⟨f ⟨x, hx⟩ ⟨j, hj⟩, Nat.lt_succ_of_le ?_, hf ⟨x, hx⟩ ⟨j, hj⟩⟩
  exact (Finset.le_sup (f := f ⟨x, hx⟩) (Finset.mem_univ (⟨j, hj⟩ : Fin Q))).trans
    (Finset.le_sup (f := fun i : Fin M => Finset.univ.sup (f i)) (Finset.mem_univ (⟨x, hx⟩ : Fin M)))

end OMA.R_Erdos120_erdos_120_R2_H2_R3_H2_R1
