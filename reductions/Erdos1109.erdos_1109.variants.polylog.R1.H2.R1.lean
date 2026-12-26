import OMAReductions.R_Erdos1109_erdos_1109_variants_polylog_R1

namespace OMA.R_Erdos1109_erdos_1109_variants_polylog_R1_H2_R1

/-- A maximal Sidon subset covers the ambient set by three-term expressions
and midpoints. This step is independent of the prime square sieve. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, ∃ B ⊆ A, (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ e ∈ B, a + b = c + e → a = c ∨ a = e) ∧ A.card ≤ B.card ^ 3 + B.card ^ 2

/-- Find a prime square obstruction in a large Sidon set. -/
def H2 : Prop :=
  ∃ d K : ℕ, 1 ≤ d ∧ 1 ≤ K ∧ ∀ N : ℕ, 4 ≤ N → ∀ B : Finset ℕ,
    B ⊆ Finset.Icc 1 N →
    ((∀ a ∈ B, a % 4 = 1) ∨ (∀ a ∈ B, a % 4 = 3)) →
    (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ e ∈ B, a + b = c + e → a = c ∨ a = e) → K * (Nat.log 2 N) ^ d < B.card →
    ∃ a ∈ B, ∃ b ∈ B, ∃ p : ℕ, Nat.Prime p ∧ p ^ 2 ∣ a + b

theorem extraction : H1 := by
  classical
  intro A
  let Sidon := fun B : Finset ℕ => ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ e ∈ B, a + b = c + e → a = c ∨ a = e
  have hn : (A.powerset.filter Sidon).Nonempty :=
    ⟨∅, by simp [Sidon]⟩
  obtain ⟨B, hb, hm⟩ := Finset.exists_max_image _ Finset.card hn
  rw [Finset.mem_filter, Finset.mem_powerset] at hb
  refine ⟨B, hb.1, hb.2, ?_⟩
  let T := (B ×ˢ B ×ˢ B).image (fun t => t.1 + t.2.1 - t.2.2)
  let M := (B ×ˢ B).image (fun t => (t.1 + t.2) / 2)
  have cover : A ⊆ T ∪ M := by
    intro x hx
    have triple (a b c : ℕ) (ha : a ∈ B) (hb' : b ∈ B) (hc : c ∈ B)
        (he : x + c = a + b) : x ∈ T ∪ M :=
      Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(a,b,c), by simp [ha,hb',hc], show a + b - c = x by omega⟩)
    have mid (a b : ℕ) (ha : a ∈ B) (hb' : b ∈ B)
        (he : x + x = a + b) : x ∈ T ∪ M :=
      Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(a,b), by simp [ha,hb'], show (a + b) / 2 = x by omega⟩)
    by_contra h
    have hxb : x ∉ B := fun hx' => h (mid x x hx' hx' rfl)
    have hs : Sidon (insert x B) := by
      intro a ha b hbb c hc e he eq
      simp only [Finset.mem_insert] at ha hbb hc he
      rcases ha with rfl | ha <;> rcases hbb with rfl | hbb <;>
        rcases hc with rfl | hc <;> rcases he with rfl | he
      all_goals first
        | omega
        | exact hb.2 _ ha _ hbb _ hc _ he eq
        | exact (h (mid _ _ hc he (by omega))).elim
        | exact (h (mid _ _ ha hbb (by omega))).elim
        | exact (h (triple _ _ _ hc he ha (by omega))).elim
        | exact (h (triple _ _ _ hc he hbb (by omega))).elim
        | exact (h (triple _ _ _ ha hbb hc (by omega))).elim
        | exact (h (triple _ _ _ ha hbb he (by omega))).elim
    have hl := hm (insert x B) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hb.1), hs⟩)
    simp [Finset.card_insert_of_notMem hxb] at hl
  refine (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans ?_)
  apply Nat.add_le_add
  · exact Finset.card_image_le.trans (by simp [pow_succ, mul_assoc])
  · exact Finset.card_image_le.trans (by simp [pow_two])

theorem main : H1 → H2 → OMA.R_Erdos1109_erdos_1109_variants_polylog_R1.H2 := by
  intro extract sieve
  obtain ⟨d,K,hd,hK,s⟩ := sieve
  refine ⟨d * 3, K ^ 3 + K ^ 3, by omega, by exact Nat.add_pos_left (pow_pos hK _) _, ?_⟩
  intro N hN A hA hr hp
  obtain ⟨B,hB,hs,hc⟩ := extract A
  have bound : B.card ≤ K * Nat.log 2 N ^ d := by
    by_contra! h
    obtain ⟨a,ha,b,hb,p,hp',hdiv⟩ := s N hN B (hB.trans hA)
      (hr.imp (fun r x hx => r x (hB hx)) (fun r x hx => r x (hB hx))) hs h
    rcases le_total a b with hle | hle
    · exact hp a (hB ha) b (hB hb) hle p hp' hdiv
    · exact hp b (hB hb) a (hB ha) hle p hp' (by rwa [add_comm])
  rw [pow_mul, add_mul, ← mul_pow]
  have h3 := Nat.pow_le_pow_left bound 3
  apply hc.trans
  apply Nat.add_le_add h3
  by_cases hz : B.card = 0
  · simp [hz]
  exact (Nat.pow_le_pow_right (by omega : 0 < B.card) (by decide : 2 ≤ 3)).trans h3

end OMA.R_Erdos1109_erdos_1109_variants_polylog_R1_H2_R1
