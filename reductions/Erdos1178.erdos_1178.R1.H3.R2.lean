import OMAReductions.R_Erdos1178_erdos_1178_R1

namespace OMA.R_Erdos1178_erdos_1178_R1_H3_R2

open Filter Asymptotics Finset

private theorem cover {n v e d : ℕ} {H : Finset (Finset (Fin n))}
    (hn : v ≤ n) (S : Finset (Fin n)) (F : Finset (Finset (Fin n)))
    (hf : F ⊆ H) (he : F.card = e) (hd : ∀ A ∈ F, (A \ S).card ≤ d)
    (hv : S.card + e * d ≤ v) : H.ContainsSubgraph v e := by
  let W := F.biUnion (fun A => A \ S)
  have hw : W.card ≤ e * d := by
    refine card_biUnion_le.trans ((sum_le_sum hd).trans ?_)
    simp [he]
  obtain ⟨V, hV, _, hc⟩ := exists_subsuperset_card_eq
    (subset_univ (S ∪ W)) ((card_union_le S W).trans
      ((Nat.add_le_add_left hw _).trans hv)) (by simpa using hn)
  refine ⟨V, hc, ?_⟩
  rw [← he]
  apply card_le_card
  intro A ha
  refine mem_filter.mpr ⟨hf ha, fun x hx => hV (mem_union.mpr ?_)⟩
  by_cases h : x ∈ S
  · exact Or.inl h
  · exact Or.inr (mem_biUnion.mpr ⟨A, ha, mem_sdiff.mpr ⟨hx, h⟩⟩)

/-- Greedy packing under bounded pair degrees. Pick a triple from a remaining
edge and discard all edges containing one of its three pairs. Each round
costs at most 3e edges. Record the original edge as the lift of the triple. -/
def H1 : Prop :=
  ∀ (n r e : ℕ), 3 ≤ r → 4 ≤ e → ∀ H : Finset (Finset (Fin n)),
    (∀ A ∈ H, A.card = r) →
    (∀ P : Finset (Fin n), P.card = 2 → (H.filter (P ⊆ ·)).card < e) →
    ∃ (T : Finset (Finset (Fin n))) (f : Finset (Fin n) → Finset (Fin n)),
      H.card ≤ 3 * e * T.card ∧
      (∀ A ∈ T, A.card = 3) ∧
      (∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1) ∧
      Set.InjOn f ↑T ∧ ∀ A ∈ T, f A ∈ H ∧ A ⊆ f A

/-- The remaining density problem only concerns linear triple systems. -/
def H2 : Prop :=
  ∀ e : ℕ, 4 ≤ e → ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ T : Finset (Finset (Fin n)), (∀ A ∈ T, A.card = 3) →
      (∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1) →
      n ^ 2 < k * T.card →
      ∃ U ⊆ T, U.card = e ∧ (U.biUnion id).card ≤ e + 3

theorem main : H1 → H2 → OMA.R_Erdos1178_erdos_1178_R1.H3 := by
  classical
  intro pack dense r e hr he
  apply isLittleO_iff_nat_mul_le.mpr
  intro k
  filter_upwards [dense e he (k * (3 * e)), eventually_ge_atTop ((r - 2) * e + 3)]
    with n hT hn
  simp only [norm_pow, Real.norm_natCast]
  norm_cast
  unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  by_cases hk : k = 0
  · simp [hk]
  have hkpos := Nat.pos_of_ne_zero hk
  rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le hkpos]
  apply Finset.sup_le
  intro H hH
  obtain ⟨hu, hfree⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hH
  have uniform : ∀ A ∈ H, A.card = r :=
    fun A ha => (mem_powersetCard.mp (mem_powerset.mp hu ha)).2
  have bounded : ∀ P : Finset (Fin n), P.card = 2 → (H.filter (P ⊆ ·)).card < e := by
    intro P hp
    by_contra! h
    obtain ⟨F, hf, hc⟩ := exists_subset_card_eq h
    apply hfree
    refine cover (d := r - 2) hn P F (hf.trans (filter_subset _ _)) hc ?_ ?_
    · intro A ha
      obtain ⟨hm, hs⟩ := mem_filter.mp (hf ha)
      rw [card_sdiff_of_subset hs, uniform A hm, hp]
    · rw [hp, Nat.mul_comm e]
      omega
  obtain ⟨T, f, hsize, ht, hl, hi, hLift⟩ := pack n r e hr he H uniform bounded
  rw [Nat.le_div_iff_mul_le hkpos, Nat.mul_comm]
  by_contra! h
  have hd : n ^ 2 < k * (3 * e) * T.card := by
    rw [Nat.mul_assoc]
    exact lt_of_lt_of_le h (Nat.mul_le_mul_left k hsize)
  obtain ⟨U, huT, hc, hs⟩ := hT T ht hl hd
  apply hfree
  refine cover (d := r - 3) hn (U.biUnion id) (U.image f) ?_ ?_ ?_ ?_
  · intro B hb
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hb
    exact (hLift A (huT ha)).1
  · exact (card_image_of_injOn (hi.mono (Finset.coe_subset.mpr huT))).trans hc
  · intro B hb
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨hm, hsub⟩ := hLift A (huT ha)
    have hA : A ⊆ U.biUnion id := fun x hx => mem_biUnion.mpr ⟨A, ha, hx⟩
    apply le_trans (card_le_card (sdiff_subset_sdiff (Subset.refl (f A)) hA))
    rw [card_sdiff_of_subset hsub, uniform _ hm, ht _ (huT ha)]
  · rw [show r - 2 = r - 3 + 1 by omega, Nat.add_mul, one_mul, Nat.mul_comm e]
    omega

end OMA.R_Erdos1178_erdos_1178_R1_H3_R2
