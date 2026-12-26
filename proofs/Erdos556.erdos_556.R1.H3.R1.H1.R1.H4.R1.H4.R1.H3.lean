import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H3` (`Top2CoreEngine`)

Self-contained Lean 4 formalization of the Top-2 Weighted 3-Connected Core Engine:
1. **Top-2 Weighted 3-Connected Core Existence**: Any bipartite graph on `a + b >= 3` vertices
   with weights `u v >= u_min >= 2 * D` (`D >= 1`) satisfying `phi2(V, u) < D * e(G)` contains a
   minimal-order core `K` with `|K| >= 4`, `G[K]` 3-connected (connected after removing any `0, 1, 2`
   vertices), `phi2(K, u) < D * e(G[K])`, and `u_min < D * d_K(v)` for all `v in K`.
2. **Exact Top-2 Cancellation**: If `E subseteq K` has `|K \ E| >= 3` and every `v in K` has at most
   `1` neighbor in `E`, then `phi2(K \ E, u - D) < D * e(G[K \ E])`.
-/

namespace Erdos556EvenH4H4H3

open SimpleGraph Finset
open scoped Classical

private def top2 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0

private def phi2 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - top2 S u

private noncomputable def bipEdgesIn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card

private lemma add_le_top2 {a b : ℕ} {S : Finset (Fin a ⊕ Fin b)} {u : Fin a ⊕ Fin b → ℕ}
    {x y : Fin a ⊕ Fin b} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    u x + u y ≤ top2 S u := by
  have hmem : u x + u y ∈ S.offDiag.image (fun p => u p.1 + u p.2) :=
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
  have hle := Finset.le_max hmem
  unfold top2
  cases hm : (S.offDiag.image (fun p => u p.1 + u p.2)).max with
  | bot => rw [hm] at hle; exact absurd hle (by simp)
  | coe m => rw [hm] at hle; exact WithBot.coe_le_coe.mp hle

private lemma exists_top2_eq {a b : ℕ} {S : Finset (Fin a ⊕ Fin b)} {u : Fin a ⊕ Fin b → ℕ}
    (hS : 2 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ top2 S u = u x + u y := by
  obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hne : (S.offDiag.image (fun p => u p.1 + u p.2)).Nonempty :=
    ⟨u x0 + u y0, Finset.mem_image.mpr ⟨(x0, y0), Finset.mem_offDiag.mpr ⟨hx0, hy0, hxy0⟩, rfl⟩⟩
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty hne
  have hm_mem : m ∈ S.offDiag.image (fun p => u p.1 + u p.2) := Finset.mem_of_max hm
  obtain ⟨⟨x, y⟩, hxy_mem, hxy_eq⟩ := Finset.mem_image.mp hm_mem
  obtain ⟨hx, hy, hne'⟩ := Finset.mem_offDiag.mp hxy_mem
  refine ⟨x, hx, y, hy, hne', ?_⟩
  unfold top2; rw [hm]; exact hxy_eq.symm

private lemma top2_le_sum {a b : ℕ} {S : Finset (Fin a ⊕ Fin b)} {u : Fin a ⊕ Fin b → ℕ} :
    top2 S u ≤ ∑ v ∈ S, u v := by
  by_cases h2 : 2 ≤ S.card
  · obtain ⟨x, hx, y, hy, hxy, heq⟩ := exists_top2_eq (u := u) h2
    rw [heq]
    have hsub : ({x, y} : Finset (Fin a ⊕ Fin b)) ⊆ S := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    calc u x + u y = ∑ v ∈ ({x, y} : Finset (Fin a ⊕ Fin b)), u v := by
            rw [Finset.sum_pair hxy]
      _ ≤ ∑ v ∈ S, u v := Finset.sum_le_sum_of_subset hsub
  · have hemp : S.offDiag = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨h1, h2', hne⟩ := Finset.mem_offDiag.mp hp
      have := Finset.one_lt_card.mpr ⟨p.1, h1, p.2, h2', hne⟩
      omega
    unfold top2; rw [hemp]; change 0 ≤ _; exact Nat.zero_le _

private lemma top2_mono {a b : ℕ} {S T : Finset (Fin a ⊕ Fin b)} {u : Fin a ⊕ Fin b → ℕ}
    (hST : S ⊆ T) : top2 S u ≤ top2 T u := by
  by_cases h2 : 2 ≤ S.card
  · obtain ⟨x, hx, y, hy, hxy, heq⟩ := exists_top2_eq (u := u) h2
    rw [heq]; exact add_le_top2 (hST hx) (hST hy) hxy
  · have hemp : S.offDiag = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨h1, h2', hne⟩ := Finset.mem_offDiag.mp hp
      have := Finset.one_lt_card.mpr ⟨p.1, h1, p.2, h2', hne⟩
      omega
    unfold top2; rw [hemp]; change 0 ≤ _; exact Nat.zero_le _

private lemma bipEdgesIn_le_two_of_card_three {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) (hcard : S.card = 3) :
    bipEdgesIn G S ≤ 2 := by
  let SL := Finset.univ.filter (fun x : Fin a => Sum.inl x ∈ S)
  let SR := Finset.univ.filter (fun y : Fin b => Sum.inr y ∈ S)
  have hsum : SL.card + SR.card = S.card := by
    have hdisj : Disjoint (SL.image Sum.inl) (SR.image Sum.inr) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨y, _, h⟩ := Finset.mem_image.mp hz2; cases h
    have hun : SL.image Sum.inl ∪ SR.image Sum.inr = S := by
      ext z; simp only [Finset.mem_union, Finset.mem_image, SL, SR, Finset.mem_filter, Finset.mem_univ, true_and]
      cases z with
      | inl x => constructor
                 · rintro (⟨x', hx', h⟩ | ⟨y', _, h⟩)
                   · injection h with h; rw [← h]; exact hx'
                   · cases h
                 · intro hx; left; exact ⟨x, hx, rfl⟩
      | inr y => constructor
                 · rintro (⟨x', _, h⟩ | ⟨y', hy', h⟩)
                   · cases h
                   · injection h with h; rw [← h]; exact hy'
                 · intro hy; right; exact ⟨y, hy, rfl⟩
    rw [← hun, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have hsub : (Finset.univ.filter fun p : Fin a × Fin b =>
      Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)) ⊆ SL ×ˢ SR := by
    intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩⟩
  have hle : bipEdgesIn G S ≤ SL.card * SR.card := by
    calc bipEdgesIn G S ≤ (SL ×ˢ SR).card := Finset.card_le_card hsub
      _ = SL.card * SR.card := Finset.card_product SL SR
  have hmul : SL.card * SR.card ≤ 2 := by
    have : SL.card = 0 ∨ SL.card = 1 ∨ SL.card = 2 ∨ SL.card = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] at hsum ⊢ <;> omega
  omega

private lemma bipEdgesIn_erase {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin a ⊕ Fin b)) (v : Fin a ⊕ Fin b) (hv : v ∈ K) :
    bipEdgesIn G K = bipEdgesIn G (K.erase v) + (K.filter (G.Adj v)).card := by
  let EK := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ K ∧ Sum.inr p.2 ∈ K ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let EK' := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ K.erase v ∧ Sum.inr p.2 ∈ K.erase v ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let Einc := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ K ∧ Sum.inr p.2 ∈ K ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2) ∧
      (Sum.inl p.1 = v ∨ Sum.inr p.2 = v)
  have hun : EK = EK' ∪ Einc := by
    ext p; simp only [EK, EK', Einc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    tauto
  have hdisj : Disjoint EK' Einc := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [EK', Einc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hp1 hp2
    rcases hp2.2.2.2 with h | h
    · exact hp1.1.1 h
    · exact hp1.2.1.1 h
  have hinc_eq : Einc.card = (K.filter (G.Adj v)).card := by
    cases v with
    | inl x =>
      refine Finset.card_bij (fun p _ => Sum.inr p.2) ?_ ?_ ?_
      · intro p hp; simp only [Einc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp.2.2.2 with h | h
        · injection h with hx; subst hx; exact Finset.mem_filter.mpr ⟨hp.2.1, hp.2.2.1⟩
        · cases h
      · intro p1 hp1 p2 hp2 h
        simp only [Einc, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hx1 : p1.1 = x := by rcases hp1.2.2.2 with h1 | h1; exact Sum.inl.inj h1; cases h1
        have hx2 : p2.1 = x := by rcases hp2.2.2.2 with h2 | h2; exact Sum.inl.inj h2; cases h2
        exact Prod.ext (hx1.trans hx2.symm) (Sum.inr.inj h)
      · intro w hw; rw [Finset.mem_filter] at hw
        have hlr := hbip _ _ hw.2
        cases w with
        | inl x' => simp at hlr
        | inr y =>
          refine ⟨(x, y), ?_, rfl⟩
          simp only [Einc, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hv, hw.1, hw.2, Or.inl trivial⟩
    | inr y =>
      refine Finset.card_bij (fun p _ => Sum.inl p.1) ?_ ?_ ?_
      · intro p hp; simp only [Einc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp.2.2.2 with h | h
        · cases h
        · injection h with hy; subst hy; exact Finset.mem_filter.mpr ⟨hp.1, hp.2.2.1.symm⟩
      · intro p1 hp1 p2 hp2 h
        simp only [Einc, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hy1 : p1.2 = y := by rcases hp1.2.2.2 with h1 | h1; cases h1; exact Sum.inr.inj h1
        have hy2 : p2.2 = y := by rcases hp2.2.2.2 with h2 | h2; cases h2; exact Sum.inr.inj h2
        exact Prod.ext (Sum.inl.inj h) (hy1.trans hy2.symm)
      · intro w hw; rw [Finset.mem_filter] at hw
        have hlr := hbip _ _ hw.2
        cases w with
        | inr y' => simp at hlr
        | inl x =>
          refine ⟨(x, y), ?_, rfl⟩
          simp only [Einc, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hw.1, hv, hw.2.symm, Or.inr trivial⟩
  change EK.card = EK'.card + (K.filter (G.Adj v)).card
  rw [hun, Finset.card_union_of_disjoint hdisj, hinc_eq]

private lemma phi2_sdiff_add_le {a b : ℕ} {K E : Finset (Fin a ⊕ Fin b)} {u : Fin a ⊕ Fin b → ℕ}
    {u_min : ℕ} (hEK : E ⊆ K) (hK' : 2 ≤ (K \ E).card) (humin : ∀ v ∈ K, u_min ≤ u v) :
    phi2 (K \ E) u + E.card * u_min ≤ phi2 K u := by
  have hK2 : 2 ≤ K.card := le_trans hK' (Finset.card_le_card Finset.sdiff_subset)
  obtain ⟨p, hp, q, hq, hpq, htopK⟩ := exists_top2_eq (u := u) hK2
  have hsum_split : ∑ v ∈ K, u v = (∑ v ∈ K \ E, u v) + ∑ v ∈ E, u v := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hEK]
  have htopK_le : top2 K u ≤ ∑ v ∈ K, u v := top2_le_sum
  have htopK'_le : top2 (K \ E) u ≤ ∑ v ∈ K \ E, u v := top2_le_sum
  have hsub_u : ∀ S : Finset (Fin a ⊕ Fin b), S ⊆ K → S.card * u_min ≤ ∑ v ∈ S, u v := fun S hSK => by
    calc S.card * u_min = ∑ _v ∈ S, u_min := by simp
      _ ≤ ∑ v ∈ S, u v := Finset.sum_le_sum (fun v hv => humin v (hSK hv))
  unfold phi2
  by_cases hpE : p ∈ E
  · by_cases hqE : q ∈ E
    · -- Both `p, q in E`
      obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ E).card)
      have htop' : u z1 + u z2 ≤ top2 (K \ E) u := add_le_top2 hz1 hz2 hz12
      have hz1m : u_min ≤ u z1 := humin z1 (Finset.sdiff_subset hz1)
      have hz2m : u_min ≤ u z2 := humin z2 (Finset.sdiff_subset hz2)
      have hE2 : ({p, q} : Finset (Fin a ⊕ Fin b)) ⊆ E := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsumE : ∑ v ∈ E, u v = (∑ v ∈ E \ {p, q}, u v) + (u p + u q) := by
        rw [← Finset.sum_pair hpq, ← Finset.sum_union Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset hE2]
      have hcardE : (E \ {p, q}).card = E.card - 2 := by
        rw [Finset.card_sdiff_of_subset hE2, Finset.card_pair hpq]
      have h2leE : 2 ≤ E.card := by
        have := Finset.card_le_card hE2; rw [Finset.card_pair hpq] at this; exact this
      have hrest := hsub_u (E \ {p, q}) (Finset.Subset.trans Finset.sdiff_subset hEK)
      rw [hcardE] at hrest
      have hmul_eq : (E.card - 2) * u_min + 2 * u_min = E.card * u_min := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h2leE]
      omega
    · -- `p in E`, `q in K \ E`
      have hqK' : q ∈ K \ E := Finset.mem_sdiff.mpr ⟨hq, hqE⟩
      have hexz : ∃ z ∈ K \ E, z ≠ q := by
        obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ E).card)
        by_cases h : x1 = q
        · exact ⟨x2, hx2, fun h2 => hne (h.trans h2.symm)⟩
        · exact ⟨x1, hx1, h⟩
      obtain ⟨z, hz, hzq⟩ := hexz
      have htop' : u q + u z ≤ top2 (K \ E) u := add_le_top2 hqK' hz hzq.symm
      have hzm : u_min ≤ u z := humin z (Finset.sdiff_subset hz)
      have hsumE : ∑ v ∈ E, u v = (∑ v ∈ E.erase p, u v) + u p := by
        rw [add_comm, Finset.add_sum_erase _ _ hpE]
      have hcardE : (E.erase p).card = E.card - 1 := Finset.card_erase_of_mem hpE
      have h1leE : 1 ≤ E.card := Finset.card_pos.mpr ⟨p, hpE⟩
      have hrest := hsub_u (E.erase p) (Finset.Subset.trans (Finset.erase_subset _ _) hEK)
      rw [hcardE] at hrest
      have hmul_eq : (E.card - 1) * u_min + u_min = E.card * u_min := by
        calc (E.card - 1) * u_min + u_min = (E.card - 1) * u_min + 1 * u_min := by simp
          _ = (E.card - 1 + 1) * u_min := (Nat.add_mul _ _ _).symm
          _ = E.card * u_min := by rw [Nat.sub_add_cancel h1leE]
      omega
  · by_cases hqE : q ∈ E
    · -- `p in K \ E`, `q in E`
      have hpK' : p ∈ K \ E := Finset.mem_sdiff.mpr ⟨hp, hpE⟩
      have hexz : ∃ z ∈ K \ E, z ≠ p := by
        obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ E).card)
        by_cases h : x1 = p
        · exact ⟨x2, hx2, fun h2 => hne (h.trans h2.symm)⟩
        · exact ⟨x1, hx1, h⟩
      obtain ⟨z, hz, hzp⟩ := hexz
      have htop' : u p + u z ≤ top2 (K \ E) u := add_le_top2 hpK' hz hzp.symm
      have hzm : u_min ≤ u z := humin z (Finset.sdiff_subset hz)
      have hsumE : ∑ v ∈ E, u v = (∑ v ∈ E.erase q, u v) + u q := by
        rw [add_comm, Finset.add_sum_erase _ _ hqE]
      have hcardE : (E.erase q).card = E.card - 1 := Finset.card_erase_of_mem hqE
      have h1leE : 1 ≤ E.card := Finset.card_pos.mpr ⟨q, hqE⟩
      have hrest := hsub_u (E.erase q) (Finset.Subset.trans (Finset.erase_subset _ _) hEK)
      rw [hcardE] at hrest
      have hmul_eq : (E.card - 1) * u_min + u_min = E.card * u_min := by
        calc (E.card - 1) * u_min + u_min = (E.card - 1) * u_min + 1 * u_min := by simp
          _ = (E.card - 1 + 1) * u_min := (Nat.add_mul _ _ _).symm
          _ = E.card * u_min := by rw [Nat.sub_add_cancel h1leE]
      omega
    · -- Both `p, q in K \ E`
      have htop' : top2 K u ≤ top2 (K \ E) u := by
        rw [htopK]; exact add_le_top2 (Finset.mem_sdiff.mpr ⟨hp, hpE⟩) (Finset.mem_sdiff.mpr ⟨hq, hqE⟩) hpq
      have hrest := hsub_u E hEK
      omega

private lemma phi2_cut_superadd {a b : ℕ} {K A B S : Finset (Fin a ⊕ Fin b)}
    {u : Fin a ⊕ Fin b → ℕ}
    (hS : S.card ≤ 2) (hdisjAB : Disjoint A B) (hdisjAS : Disjoint A S) (hdisjBS : Disjoint B S)
    (hun : A ∪ B ∪ S = K) (hA : A.Nonempty) (hB : B.Nonempty)
    (hK1 : 2 ≤ (A ∪ S).card) (hK2 : 2 ≤ (B ∪ S).card) :
    phi2 (A ∪ S) u + phi2 (B ∪ S) u ≤ phi2 K u := by
  let K1 := A ∪ S
  let K2 := B ∪ S
  have hK1sub : K1 ⊆ K := by rw [← hun]; intro x hx; simp only [K1, Finset.mem_union] at hx ⊢; tauto
  have hK2sub : K2 ⊆ K := by rw [← hun]; intro x hx; simp only [K2, Finset.mem_union] at hx ⊢; tauto
  have hsum_eq : (∑ v ∈ K1, u v) + (∑ v ∈ K2, u v) = (∑ v ∈ K, u v) + ∑ v ∈ S, u v := by
    rw [Finset.sum_union hdisjAS, Finset.sum_union hdisjBS]
    have hK_sum : ∑ v ∈ K, u v = (∑ v ∈ A, u v) + (∑ v ∈ B, u v) + ∑ v ∈ S, u v := by
      rw [← hun, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisjAS, hdisjBS⟩),
        Finset.sum_union hdisjAB]
    omega
  have hK2c : 2 ≤ K.card := le_trans hK1 (Finset.card_le_card hK1sub)
  obtain ⟨p, hp, q, hq, hpq, htopK⟩ := exists_top2_eq (u := u) hK2c
  have htop_ineq : (∑ v ∈ S, u v) + top2 K u ≤ top2 K1 u + top2 K2 u := by
    rw [htopK]
    -- Check `S.card = 0, 1, 2`
    have hSc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hSc with hS0 | hS1 | hS2
    · -- `S = ∅`
      rw [Finset.card_eq_zero.mp hS0, Finset.sum_empty, zero_add]
      by_cases hp1 : p ∈ K1
      · by_cases hq1 : q ∈ K1
        · exact le_trans (add_le_top2 hp1 hq1 hpq) (Nat.le_add_right _ _)
        · have hq2 : q ∈ K2 := by
            rw [← hun] at hq; simp only [K1, K2, Finset.mem_union] at hq hq1 ⊢; tauto
          obtain ⟨p', hp', hpp'⟩ : ∃ p' ∈ K1, p' ≠ p := by
            obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by dsimp only [K1]; omega : 1 < K1.card)
            by_cases h : x1 = p
            · exact ⟨x2, hx2, fun h2 => hne (h.trans h2.symm)⟩
            · exact ⟨x1, hx1, h⟩
          obtain ⟨q', hq', hqq'⟩ : ∃ q' ∈ K2, q' ≠ q := by
            obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by dsimp only [K2]; omega : 1 < K2.card)
            by_cases h : x1 = q
            · exact ⟨x2, hx2, fun h2 => hne (h.trans h2.symm)⟩
            · exact ⟨x1, hx1, h⟩
          have h1 := add_le_top2 (u := u) hp1 hp' hpp'.symm
          have h2 := add_le_top2 (u := u) hq2 hq' hqq'.symm
          omega
      · have hp2 : p ∈ K2 := by
          rw [← hun] at hp; simp only [K1, K2, Finset.mem_union] at hp hp1 ⊢; tauto
        by_cases hq2 : q ∈ K2
        · exact le_trans (add_le_top2 (u := u) hp2 hq2 hpq) (Nat.le_add_left _ _)
        · have hq1 : q ∈ K1 := by
            rw [← hun] at hq; simp only [K1, K2, Finset.mem_union] at hq hq2 ⊢; tauto
          obtain ⟨p', hp', hpp'⟩ : ∃ p' ∈ K2, p' ≠ p := by
            obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by dsimp only [K2]; omega : 1 < K2.card)
            by_cases h : x1 = p
            · exact ⟨x2, hx2, fun h2 => hne (h.trans h2.symm)⟩
            · exact ⟨x1, hx1, h⟩
          obtain ⟨q', hq', hqq'⟩ : ∃ q' ∈ K1, q' ≠ q := by
            obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by dsimp only [K1]; omega : 1 < K1.card)
            by_cases h : x1 = q
            · exact ⟨x2, hx2, fun h2 => hne (h.trans h2.symm)⟩
            · exact ⟨x1, hx1, h⟩
          have h1 := add_le_top2 (u := u) hp2 hp' hpp'.symm
          have h2 := add_le_top2 (u := u) hq1 hq' hqq'.symm
          omega
    · -- `S = {s}`
      obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hS1
      dsimp only [K1, K2] at *
      rw [Finset.sum_singleton]
      have hs1 : s ∈ A ∪ {s} := Finset.mem_union_right _ (Finset.mem_singleton_self s)
      have hs2 : s ∈ B ∪ {s} := Finset.mem_union_right _ (Finset.mem_singleton_self s)
      obtain ⟨a0, ha0⟩ := hA; obtain ⟨b0, hb0⟩ := hB
      have ha0s : a0 ≠ s := fun h => Finset.disjoint_left.mp hdisjAS ha0 (h ▸ Finset.mem_singleton_self s)
      have hb0s : b0 ≠ s := fun h => Finset.disjoint_left.mp hdisjBS hb0 (h ▸ Finset.mem_singleton_self s)
      by_cases hp1 : p ∈ A ∪ {s}
      · by_cases hq1 : q ∈ A ∪ {s}
        · have h1 := add_le_top2 (u := u) hp1 hq1 hpq
          have h2 := add_le_top2 (u := u) hs2 (Finset.mem_union_left _ hb0) hb0s.symm
          omega
        · have hqB : q ∈ B := by
            rw [← hun] at hq; simp only [Finset.mem_union] at hq hq1; tauto
          have hqs : q ≠ s := fun h => Finset.disjoint_left.mp hdisjBS hqB (h ▸ Finset.mem_singleton_self s)
          by_cases hps : p = s
          · subst hps
            have h1 := add_le_top2 (u := u) (Finset.mem_union_left _ ha0) hs1 ha0s
            have h2 := add_le_top2 (u := u) hs2 (Finset.mem_union_left _ hqB) hqs.symm
            omega
          · have h1 := add_le_top2 (u := u) hp1 hs1 hps
            have h2 := add_le_top2 (u := u) (Finset.mem_union_left _ hqB) hs2 hqs
            omega
      · have hpB : p ∈ B := by
          rw [← hun] at hp; simp only [Finset.mem_union] at hp hp1; tauto
        have hps : p ≠ s := fun h => Finset.disjoint_left.mp hdisjBS hpB (h ▸ Finset.mem_singleton_self s)
        by_cases hq2 : q ∈ B ∪ {s}
        · have h1 := add_le_top2 (u := u) (Finset.mem_union_left _ ha0) hs1 ha0s
          have h2 := add_le_top2 (u := u) (Finset.mem_union_left _ hpB) hq2 hpq
          omega
        · have hqA : q ∈ A := by
            rw [← hun] at hq; simp only [Finset.mem_union] at hq hq2; tauto
          have hqs : q ≠ s := fun h => Finset.disjoint_left.mp hdisjAS hqA (h ▸ Finset.mem_singleton_self s)
          have h1 := add_le_top2 (u := u) (Finset.mem_union_left _ hqA) hs1 hqs
          have h2 := add_le_top2 (u := u) (Finset.mem_union_left _ hpB) hs2 hps
          omega
    · -- `S = {s1, s2}`
      obtain ⟨s1, s2, hs12, rfl⟩ := Finset.card_eq_two.mp hS2
      dsimp only [K1, K2] at *
      rw [Finset.sum_pair hs12]
      have hs1_1 : s1 ∈ A ∪ {s1, s2} := Finset.mem_union_right _ (Finset.mem_insert_self s1 _)
      have hs2_1 : s2 ∈ A ∪ {s1, s2} := Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self s2))
      have hs1_2 : s1 ∈ B ∪ {s1, s2} := Finset.mem_union_right _ (Finset.mem_insert_self s1 _)
      have hs2_2 : s2 ∈ B ∪ {s1, s2} := Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self s2))
      by_cases hp1 : p ∈ A ∪ {s1, s2}
      · by_cases hq1 : q ∈ A ∪ {s1, s2}
        · have h1 := add_le_top2 (u := u) hp1 hq1 hpq
          have h2 := add_le_top2 (u := u) hs1_2 hs2_2 hs12
          omega
        · have hqB : q ∈ B := by
            rw [← hun] at hq; simp only [Finset.mem_union] at hq hq1; tauto
          have hqs2 : q ≠ s2 := fun h => Finset.disjoint_left.mp hdisjBS hqB
            (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s2))
          have hqs1 : q ≠ s1 := fun h => Finset.disjoint_left.mp hdisjBS hqB
            (by rw [h]; exact Finset.mem_insert_self s1 _)
          by_cases hps1 : p = s1
          · subst hps1
            have h1 := add_le_top2 (u := u) hs1_1 hs2_1 hs12
            have h2 := add_le_top2 (u := u) hs1_2 (Finset.mem_union_left _ hqB) hqs1.symm
            omega
          · have h1 := add_le_top2 (u := u) hp1 hs1_1 hps1
            have h2 := add_le_top2 (u := u) (Finset.mem_union_left _ hqB) hs2_2 hqs2
            omega
      · have hpB : p ∈ B := by
          rw [← hun] at hp; simp only [Finset.mem_union] at hp hp1; tauto
        have hps2 : p ≠ s2 := fun h => Finset.disjoint_left.mp hdisjBS hpB
          (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s2))
        by_cases hq2 : q ∈ B ∪ {s1, s2}
        · have h1 := add_le_top2 (u := u) hs1_1 hs2_1 hs12
          have h2 := add_le_top2 (u := u) (Finset.mem_union_left _ hpB) hq2 hpq
          omega
        · have hqA : q ∈ A := by
            rw [← hun] at hq; simp only [Finset.mem_union] at hq hq2; tauto
          have hqs1 : q ≠ s1 := fun h => Finset.disjoint_left.mp hdisjAS hqA
            (by rw [h]; exact Finset.mem_insert_self s1 _)
          have h1 := add_le_top2 (u := u) (Finset.mem_union_left _ hqA) hs1_1 hqs1
          have h2 := add_le_top2 (u := u) (Finset.mem_union_left _ hpB) hs2_2 hps2
          omega
  have h1 := top2_le_sum (S := K1) (u := u)
  have h2 := top2_le_sum (S := K2) (u := u)
  have h3 := top2_le_sum (S := K) (u := u)
  unfold phi2; dsimp only [K1, K2] at *; omega

/-- If `G.induce (K \ S)` is not connected (for `S subseteq K` with `(K \ S).card >= 1`),
then `K \ S` partitions into two nonempty disjoint sets `A, B` with no `G`-edges between them. -/
private lemma split_of_not_connected {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (K S : Finset (Fin a ⊕ Fin b)) (hSK : S ⊆ K) (hne : (K \ S).Nonempty)
    (hnc : ¬ (G.induce ((K \ S : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b))).Connected) :
    ∃ A B : Finset (Fin a ⊕ Fin b),
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧
      A ∪ B ∪ S = K ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
  let H := G.induce ((K \ S : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b))
  obtain ⟨v0, hv0⟩ := hne
  let r0 : ((K \ S : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b)) := ⟨v0, hv0⟩
  let A : Finset (Fin a ⊕ Fin b) := (K \ S).filter (fun w => ∃ hw : w ∈ K \ S, H.Reachable r0 ⟨w, hw⟩)
  let B : Finset (Fin a ⊕ Fin b) := (K \ S) \ A
  have hA_sub : A ⊆ K \ S := Finset.filter_subset _ _
  have hB_sub : B ⊆ K \ S := Finset.sdiff_subset
  have hA_ne : A.Nonempty := ⟨v0, Finset.mem_filter.mpr ⟨hv0, hv0, SimpleGraph.Reachable.refl r0⟩⟩
  have hB_ne : B.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnc
    haveI : Nonempty ((K \ S : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b)) := ⟨r0⟩
    refine ⟨fun x y => ?_⟩
    have hxA : x.val ∈ A := by
      by_contra hnot; have : x.val ∈ B := Finset.mem_sdiff.mpr ⟨x.property, hnot⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have hyA : y.val ∈ A := by
      by_contra hnot; have : y.val ∈ B := Finset.mem_sdiff.mpr ⟨y.property, hnot⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    obtain ⟨_, _, hrx⟩ := Finset.mem_filter.mp hxA
    obtain ⟨_, _, hry⟩ := Finset.mem_filter.mp hyA
    exact hrx.symm.trans hry
  have hdisjAB : Disjoint A B := Finset.disjoint_sdiff
  have hdisjAS : Disjoint A S := Finset.disjoint_of_subset_left hA_sub Finset.sdiff_disjoint
  have hdisjBS : Disjoint B S := Finset.disjoint_of_subset_left hB_sub Finset.sdiff_disjoint
  have hun : A ∪ B ∪ S = K := by
    rw [Finset.union_sdiff_of_subset hA_sub, Finset.sdiff_union_of_subset hSK]
  refine ⟨A, B, hA_ne, hB_ne, hdisjAB, hdisjAS, hdisjBS, hun, ?_⟩
  intro x hx y hy hadj
  obtain ⟨hxKS, hxKS', hrx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyKS, hyNotA⟩ := Finset.mem_sdiff.mp hy
  apply hyNotA
  refine Finset.mem_filter.mpr ⟨hyKS, hyKS, hrx.trans (SimpleGraph.Adj.reachable ?_)⟩
  exact hadj

/-- Part (a): Top-2 Weighted 3-Connected Core Existence. -/
theorem top2_core_exists (D a b u_min : ℕ) (hD : 1 ≤ D) (huminD : 2 * D ≤ u_min) (hab : 3 ≤ a + b)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (u : Fin a ⊕ Fin b → ℕ) (humin : ∀ v, u_min ≤ u v)
    (hlt : phi2 (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G Finset.univ) :
    ∃ K : Finset (Fin a ⊕ Fin b), 4 ≤ K.card ∧
      (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
      (∀ x : (K : Set (Fin a ⊕ Fin b)),
        ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K : Set (Fin a ⊕ Fin b)), x ≠ y →
        ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      phi2 K u < D * bipEdgesIn G K ∧
      ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card := by
  let P : ℕ → Prop := fun n => ∃ K : Finset (Fin a ⊕ Fin b),
    K.card = n ∧ 3 ≤ K.card ∧ phi2 K u < D * bipEdgesIn G K
  have hexP : ∃ n, P n := ⟨a + b, Finset.univ, by simp, by simp [hab], hlt⟩
  let n0 := Nat.find hexP
  obtain ⟨K, hKcard, hK3, hKlt⟩ := Nat.find_spec hexP
  have hmin : ∀ K' : Finset (Fin a ⊕ Fin b), 3 ≤ K'.card → K'.card < K.card →
      D * bipEdgesIn G K' ≤ phi2 K' u := by
    intro K' h3 hlt'
    by_contra hbad; push Not at hbad
    have hge := Nat.find_min' hexP ⟨K', rfl, h3, hbad⟩
    omega
  -- `4 <= K.card`
  have hK4 : 4 ≤ K.card := by
    by_contra hlt4
    have hKeq3 : K.card = 3 := by omega
    have hed := bipEdgesIn_le_two_of_card_three G K hKeq3
    obtain ⟨p, hp, q, hq, hpq, htopK⟩ := exists_top2_eq (u := u) (by omega : 2 ≤ K.card)
    have hsub : ({p, q} : Finset (Fin a ⊕ Fin b)) ⊆ K := by
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    have hrest_ne : (K \ {p, q}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hcard := Finset.card_sdiff_of_subset hsub
      rw [hemp, Finset.card_empty, Finset.card_pair hpq] at hcard; omega
    obtain ⟨z, hz⟩ := hrest_ne
    have hsumK : ∑ v ∈ K, u v = (∑ v ∈ K \ {p, q}, u v) + (u p + u q) := by
      rw [← Finset.sum_pair hpq, ← Finset.sum_union Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hsub]
    have hz_le : u z ≤ ∑ v ∈ K \ {p, q}, u v := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz
    have hzm : u_min ≤ u z := humin z
    have hphi_ge : u_min ≤ phi2 K u := by unfold phi2; rw [hsumK, htopK]; omega
    have hD2 : D * bipEdgesIn G K ≤ 2 * D := by
      calc D * bipEdgesIn G K ≤ D * 2 := Nat.mul_le_mul_left D hed
        _ = 2 * D := Nat.mul_comm _ _
    omega
  -- `∀ v ∈ K, u_min < D * d_K(v)`
  have hdeg : ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card := by
    intro v hv
    have hK'eq : K \ {v} = K.erase v := by
      ext z; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
    have hK'card : (K \ {v}).card = K.card - 1 := by
      rw [hK'eq]; exact Finset.card_erase_of_mem hv
    have hmin' := hmin (K \ {v}) (by omega) (by omega)
    have hphi' := phi2_sdiff_add_le (K := K) (E := {v}) (u := u) (u_min := u_min)
      (Finset.singleton_subset_iff.mpr hv) (by omega) (fun w _ => humin w)
    rw [Finset.card_singleton, one_mul] at hphi'
    have hed := bipEdgesIn_erase G hbip K v hv
    rw [← hK'eq] at hed
    rw [hed, Nat.mul_add] at hKlt
    omega
  -- No separating cut `S subseteq K` of size `<= 2`
  have hno_cut : ∀ S : Finset (Fin a ⊕ Fin b), S ⊆ K → S.card ≤ 2 →
      (G.induce ((K \ S : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b))).Connected := by
    intro S hSK hSc
    by_contra hnc
    have hKS_ne : (K \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSK]; omega
    obtain ⟨A, B, hAne, hBne, hdisjAB, hdisjAS, hdisjBS, hun, hnoEdge⟩ :=
      split_of_not_connected G K S hSK hKS_ne hnc
    let K1 := A ∪ S
    let K2 := B ∪ S
    have hK1_3 : 3 ≤ K1.card := by
      obtain ⟨v, hv⟩ := hAne
      have hvK : v ∈ K := by rw [← hun]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
      have hdv := hdeg v hvK
      have hd3 : 3 ≤ (K.filter (G.Adj v)).card := by
        by_contra hlt3
        have : D * (K.filter (G.Adj v)).card ≤ 2 * D := by
          calc D * (K.filter (G.Adj v)).card ≤ D * 2 := Nat.mul_le_mul_left D (by omega)
            _ = 2 * D := Nat.mul_comm _ _
        omega
      have hsubN : K.filter (G.Adj v) ⊆ K1 := by
        intro w hw; rw [Finset.mem_filter] at hw
        have hw' := hw.1; rw [← hun] at hw'
        simp only [K1, Finset.mem_union] at hw' ⊢
        rcases hw' with (hwA | hwB) | hwS
        · left; exact hwA
        · exact absurd hw.2 (hnoEdge v hv w hwB)
        · right; exact hwS
      exact le_trans hd3 (Finset.card_le_card hsubN)
    have hK2_3 : 3 ≤ K2.card := by
      obtain ⟨v, hv⟩ := hBne
      have hvK : v ∈ K := by rw [← hun]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
      have hdv := hdeg v hvK
      have hd3 : 3 ≤ (K.filter (G.Adj v)).card := by
        by_contra hlt3
        have : D * (K.filter (G.Adj v)).card ≤ 2 * D := by
          calc D * (K.filter (G.Adj v)).card ≤ D * 2 := Nat.mul_le_mul_left D (by omega)
            _ = 2 * D := Nat.mul_comm _ _
        omega
      have hsubN : K.filter (G.Adj v) ⊆ K2 := by
        intro w hw; rw [Finset.mem_filter] at hw
        have hw' := hw.1; rw [← hun] at hw'
        simp only [K2, Finset.mem_union] at hw' ⊢
        rcases hw' with (hwA | hwB) | hwS
        · exact absurd hw.2.symm (hnoEdge w hwA v hv)
        · left; exact hwB
        · right; exact hwS
      exact le_trans hd3 (Finset.card_le_card hsubN)
    have hKcard_sum : K.card = A.card + B.card + S.card := by
      rw [← hun, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjAS, hdisjBS⟩),
        Finset.card_union_of_disjoint hdisjAB]
    have hK1_lt : K1.card < K.card := by
      rw [Finset.card_union_of_disjoint hdisjAS]; have := hBne.card_pos; omega
    have hK2_lt : K2.card < K.card := by
      rw [Finset.card_union_of_disjoint hdisjBS]; have := hAne.card_pos; omega
    have hmin1 := hmin K1 hK1_3 hK1_lt
    have hmin2 := hmin K2 hK2_3 hK2_lt
    have hsup := phi2_cut_superadd (u := u) hSc hdisjAB hdisjAS hdisjBS hun hAne hBne
      (by dsimp only [K1] at hK1_3; omega) (by dsimp only [K2] at hK2_3; omega)
    have hed_le : bipEdgesIn G K ≤ bipEdgesIn G K1 + bipEdgesIn G K2 := by
      let EK := Finset.univ.filter fun p : Fin a × Fin b =>
        Sum.inl p.1 ∈ K ∧ Sum.inr p.2 ∈ K ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
      let E1 := Finset.univ.filter fun p : Fin a × Fin b =>
        Sum.inl p.1 ∈ K1 ∧ Sum.inr p.2 ∈ K1 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
      let E2 := Finset.univ.filter fun p : Fin a × Fin b =>
        Sum.inl p.1 ∈ K2 ∧ Sum.inr p.2 ∈ K2 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
      have hsubE : EK ⊆ E1 ∪ E2 := by
        intro p hp; simp only [EK, E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have h1 := hp.1; have h2 := hp.2.1; rw [← hun] at h1 h2
        simp only [K1, K2, Finset.mem_union] at h1 h2 ⊢
        rcases h1 with (h1A | h1B) | h1S <;> rcases h2 with (h2A | h2B) | h2S
        · left; exact ⟨Or.inl h1A, Or.inl h2A, hp.2.2⟩
        · exact absurd hp.2.2 (hnoEdge _ h1A _ h2B)
        · left; exact ⟨Or.inl h1A, Or.inr h2S, hp.2.2⟩
        · exact absurd hp.2.2.symm (hnoEdge _ h2A _ h1B)
        · right; exact ⟨Or.inl h1B, Or.inl h2B, hp.2.2⟩
        · right; exact ⟨Or.inl h1B, Or.inr h2S, hp.2.2⟩
        · left; exact ⟨Or.inr h1S, Or.inl h2A, hp.2.2⟩
        · right; exact ⟨Or.inr h1S, Or.inl h2B, hp.2.2⟩
        · left; exact ⟨Or.inr h1S, Or.inr h2S, hp.2.2⟩
      exact le_trans (Finset.card_le_card hsubE) (Finset.card_union_le E1 E2)
    have hD_le : D * bipEdgesIn G K ≤ D * bipEdgesIn G K1 + D * bipEdgesIn G K2 := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left D hed_le
    change phi2 K1 u + phi2 K2 u ≤ phi2 K u at hsup
    omega
  -- Translate `hno_cut` into the three connectivity statements!
  refine ⟨K, hK4, ?_, ?_, ?_, hKlt, hdeg⟩
  · -- 0-cut: `(G.induce K).Connected`
    have hc0 := hno_cut ∅ (Finset.empty_subset K) (by simp)
    have hset : ((K \ ∅ : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b)) = (K : Set (Fin a ⊕ Fin b)) := by simp
    rwa [hset] at hc0
  · -- 1-cut
    intro x
    have hc1 := hno_cut {x.val} (Finset.singleton_subset_iff.mpr x.property) (by simp)
    have hne1 : Nonempty {z : (K : Set (Fin a ⊕ Fin b)) | z ≠ x} := by
      have hpos : 0 < (K \ {x.val}).card := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr x.property), Finset.card_singleton]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
      exact ⟨⟨⟨w, hw.1⟩, fun h => hw.2 (congrArg Subtype.val h)⟩⟩
    refine ⟨fun u1 u2 => ?_⟩
    have hu1 : u1.val.val ∈ K \ {x.val} :=
      Finset.mem_sdiff.mpr ⟨u1.val.property, fun h => u1.property (Subtype.ext (Finset.mem_singleton.mp h))⟩
    have hu2 : u2.val.val ∈ K \ {x.val} :=
      Finset.mem_sdiff.mpr ⟨u2.val.property, fun h => u2.property (Subtype.ext (Finset.mem_singleton.mp h))⟩
    obtain ⟨w⟩ := hc1.preconnected ⟨u1.val.val, hu1⟩ ⟨u2.val.val, hu2⟩
    let liftHom : (G.induce ((K \ {x.val} : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b))) →g
        ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}) :=
      { toFun := fun v => ⟨⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩,
          fun h => (Finset.mem_sdiff.mp v.property).2 (Finset.mem_singleton.mpr (congrArg Subtype.val h))⟩
        map_rel' := fun h => h }
    exact ⟨w.map liftHom⟩
  · -- 2-cut
    intro x y _hxy
    have hc2 := hno_cut {x.val, y.val}
      (by intro z hz; simp at hz; rcases hz with rfl | rfl; exact x.property; exact y.property)
      (le_trans (Finset.card_insert_le _ _) (by simp))
    have hne2 : Nonempty {z : (K : Set (Fin a ⊕ Fin b)) | z ≠ x ∧ z ≠ y} := by
      have hsub2 : ({x.val, y.val} : Finset (Fin a ⊕ Fin b)) ⊆ K := by
        intro z hz; simp at hz; rcases hz with rfl | rfl; exact x.property; exact y.property
      have hle2 : ({x.val, y.val} : Finset (Fin a ⊕ Fin b)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (by simp)
      have hpos : 0 < (K \ {x.val, y.val}).card := by rw [Finset.card_sdiff_of_subset hsub2]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
      exact ⟨⟨⟨w, hw.1⟩, ⟨fun h => hw.2 (Or.inl (congrArg Subtype.val h)),
        fun h => hw.2 (Or.inr (congrArg Subtype.val h))⟩⟩⟩
    refine ⟨fun u1 u2 => ?_⟩
    have hu1 : u1.val.val ∈ K \ {x.val, y.val} :=
      Finset.mem_sdiff.mpr ⟨u1.val.property, fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h1 | h2
        · exact u1.property.1 (Subtype.ext h1)
        · exact u1.property.2 (Subtype.ext h2)⟩
    have hu2 : u2.val.val ∈ K \ {x.val, y.val} :=
      Finset.mem_sdiff.mpr ⟨u2.val.property, fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h1 | h2
        · exact u2.property.1 (Subtype.ext h1)
        · exact u2.property.2 (Subtype.ext h2)⟩
    obtain ⟨w⟩ := hc2.preconnected ⟨u1.val.val, hu1⟩ ⟨u2.val.val, hu2⟩
    let liftHom : (G.induce ((K \ {x.val, y.val} : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b))) →g
        ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x ∧ z ≠ y}) :=
      { toFun := fun v => ⟨⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩,
          ⟨fun h => (Finset.mem_sdiff.mp v.property).2 (by rw [congrArg Subtype.val h]; exact Finset.mem_insert_self _ _),
           fun h => (Finset.mem_sdiff.mp v.property).2 (by rw [congrArg Subtype.val h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩⟩
        map_rel' := fun h => h }
    exact ⟨w.map liftHom⟩

/-- Part (b): Exact Top-2 Cancellation under single-cycle exception deletion (`<= 1` neighbor in `E`). -/
theorem top2_exact_cancel (D a b u_min : ℕ) (hD : 1 ≤ D) (huminD : 2 * D ≤ u_min)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (u : Fin a ⊕ Fin b → ℕ) (K E : Finset (Fin a ⊕ Fin b))
    (hEK : E ⊆ K) (hK'3 : 3 ≤ (K \ E).card) (humin : ∀ v ∈ K, u_min ≤ u v)
    (heps1 : ∀ v ∈ K, (E.filter (G.Adj v)).card ≤ 1)
    (hKlt : phi2 K u < D * bipEdgesIn G K) :
    phi2 (K \ E) (fun v => u v - D) < D * bipEdgesIn G (K \ E) := by
  let K' := K \ E
  let n1 := K'.card
  have hn1_3 : 3 ≤ n1 := hK'3
  let e := E.card
  -- Relation `phi2 K' (u - D) + (n1 - 2) * D = phi2 K' u`
  have hphi_shift : phi2 K' (fun v => u v - D) + (n1 - 2) * D = phi2 K' u := by
    have huD : ∀ v ∈ K', D ≤ u v := fun v hv => le_trans (by omega) (humin v (Finset.sdiff_subset hv))
    have hsum_sub : (∑ v ∈ K', (u v - D)) + n1 * D = ∑ v ∈ K', u v := by
      calc (∑ v ∈ K', (u v - D)) + n1 * D
          = (∑ v ∈ K', (u v - D)) + ∑ _v ∈ K', D := by simp [n1]
        _ = ∑ v ∈ K', (u v - D + D) := (Finset.sum_add_distrib).symm
        _ = ∑ v ∈ K', u v := Finset.sum_congr rfl (fun v hv => Nat.sub_add_cancel (huD v hv))
    have htop_sub : top2 K' (fun v => u v - D) + 2 * D = top2 K' u := by
      obtain ⟨x1, hx1, y1, hy1, hxy1, h1⟩ := exists_top2_eq (S := K') (u := fun v => u v - D) (by omega)
      obtain ⟨x2, hx2, y2, hy2, hxy2, h2⟩ := exists_top2_eq (S := K') (u := u) (by omega)
      have hle1 : u x1 - D + (u y1 - D) + 2 * D ≤ top2 K' u := by
        have hx := huD x1 hx1; have hy := huD y1 hy1
        have := add_le_top2 (u := u) hx1 hy1 hxy1; omega
      have hle2 : u x2 - D + (u y2 - D) ≤ top2 K' (fun v => u v - D) :=
        add_le_top2 (u := fun v => u v - D) hx2 hy2 hxy2
      have hx := huD x2 hx2; have hy := huD y2 hy2
      omega
    have htop1 := top2_le_sum (S := K') (u := fun v => u v - D)
    have htop2 := top2_le_sum (S := K') (u := u)
    have hmul : (n1 - 2) * D + 2 * D = n1 * D := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    unfold phi2; dsimp only at *; omega
  -- Edge decomposition `bipEdgesIn G K = bipEdgesIn G K' + e_EE + e_EK'`
  let EK := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ K ∧ Sum.inr p.2 ∈ K ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let EK' := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ K' ∧ Sum.inr p.2 ∈ K' ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let EEE := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ E ∧ Sum.inr p.2 ∈ E ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E12 := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ E ∧ Sum.inr p.2 ∈ K' ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E21 := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ K' ∧ Sum.inr p.2 ∈ E ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hsubE : EK ⊆ EK' ∪ EEE ∪ E12 ∪ E21 := by
    intro p hp; simp only [EK, EK', EEE, E12, E21, K', Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff] at hp ⊢
    by_cases h1 : Sum.inl p.1 ∈ E <;> by_cases h2 : Sum.inr p.2 ∈ E
    · left; left; right; exact ⟨h1, h2, hp.2.2⟩
    · left; right; exact ⟨h1, ⟨hp.2.1, h2⟩, hp.2.2⟩
    · right; exact ⟨⟨hp.1, h1⟩, h2, hp.2.2⟩
    · left; left; left; exact ⟨⟨hp.1, h1⟩, ⟨hp.2.1, h2⟩, hp.2.2⟩
  have hed_split : bipEdgesIn G K ≤ bipEdgesIn G K' + EEE.card + (E12.card + E21.card) := by
    have h1 := Finset.card_le_card hsubE
    have h2 := Finset.card_union_le (EK' ∪ EEE ∪ E12) E21
    have h3 := Finset.card_union_le (EK' ∪ EEE) E12
    have h4 := Finset.card_union_le EK' EEE
    change EK.card ≤ EK'.card + EEE.card + (E12.card + E21.card)
    omega
  -- Bound `E12.card + E21.card <= n1`
  have hE12_21 : E12.card + E21.card ≤ n1 := by
    let Ecross := E12 ∪ E21
    have hdisj12 : Disjoint E12 E21 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [E12, E21, K', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hp1 hp2
      exact hp2.1.2 hp1.1
    have hcard_eq : Ecross.card = E12.card + E21.card := Finset.card_union_of_disjoint hdisj12
    rw [← hcard_eq]
    -- Map each `(x, y) in E12 ∪ E21` to its unique endpoint in `K'` (injective by `heps1`!)
    refine Finset.card_le_card_of_injOn
      (fun p : Fin a × Fin b => if Sum.inl p.1 ∈ K' then Sum.inl p.1 else Sum.inr p.2) ?_ ?_
    · intro p hp; dsimp only; rw [Finset.mem_coe, Finset.mem_union] at hp
      rcases hp with h12 | h21
      · simp only [E12, K', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at h12
        rw [if_neg (fun hc => (Finset.mem_sdiff.mp hc).2 h12.1)]
        exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr h12.2.1)
      · simp only [E21, Finset.mem_filter, Finset.mem_univ, true_and] at h21
        rw [if_pos h21.1]; exact Finset.mem_coe.mpr h21.1
    · intro p1 hp1 p2 hp2 heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_union] at hp1 hp2
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · simp only [E12, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hn1 : Sum.inl p1.1 ∉ K' := fun hc => (Finset.mem_sdiff.mp hc).2 h1.1
        have hn2 : Sum.inl p2.1 ∉ K' := fun hc => (Finset.mem_sdiff.mp hc).2 h2.1
        rw [if_neg hn1, if_neg hn2] at heq
        have hy : p1.2 = p2.2 := Sum.inr.inj heq
        have hle1 := heps1 (Sum.inr p1.2) (Finset.sdiff_subset h1.2.1)
        have hm1 : Sum.inl p1.1 ∈ E.filter (G.Adj (Sum.inr p1.2)) :=
          Finset.mem_filter.mpr ⟨h1.1, h1.2.2.symm⟩
        have hm2 : Sum.inl p2.1 ∈ E.filter (G.Adj (Sum.inr p1.2)) :=
          Finset.mem_filter.mpr ⟨h2.1, hy ▸ h2.2.2.symm⟩
        have hxeq : Sum.inl p1.1 = Sum.inl p2.1 :=
          Finset.card_le_one.mp hle1 _ hm1 _ hm2
        exact Prod.ext (Sum.inl.inj hxeq) hy
      · simp only [E12, E21, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hn1 : Sum.inl p1.1 ∉ K' := fun hc => (Finset.mem_sdiff.mp hc).2 h1.1
        rw [if_neg hn1, if_pos h2.1] at heq; cases heq
      · simp only [E12, E21, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hn2 : Sum.inl p2.1 ∉ K' := fun hc => (Finset.mem_sdiff.mp hc).2 h2.1
        rw [if_pos h1.1, if_neg hn2] at heq; cases heq
      · simp only [E21, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [if_pos h1.1, if_pos h2.1] at heq
        have hx : p1.1 = p2.1 := Sum.inl.inj heq
        have hle1 := heps1 (Sum.inl p1.1) (Finset.sdiff_subset h1.1)
        have hm1 : Sum.inr p1.2 ∈ E.filter (G.Adj (Sum.inl p1.1)) :=
          Finset.mem_filter.mpr ⟨h1.2.1, h1.2.2⟩
        have hm2 : Sum.inr p2.2 ∈ E.filter (G.Adj (Sum.inl p1.1)) :=
          Finset.mem_filter.mpr ⟨h2.2.1, hx ▸ h2.2.2⟩
        have hyeq : Sum.inr p1.2 = Sum.inr p2.2 :=
          Finset.card_le_one.mp hle1 _ hm1 _ hm2
        exact Prod.ext hx (Sum.inr.inj hyeq)
  -- Bound `2 * EEE.card <= e`
  have hEEE : 2 * EEE.card ≤ e := by
    have hL : EEE.card ≤ (E.filter (fun v => v.isLeft)).card := by
      refine Finset.card_le_card_of_injOn (fun p : Fin a × Fin b => Sum.inl p.1) ?_ ?_
      · intro p hp; simp only [EEE, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1, rfl⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [EEE, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hx : p1.1 = p2.1 := Sum.inl.inj heq
        have hle1 := heps1 (Sum.inl p1.1) (hEK hp1.1)
        have hm1 : Sum.inr p1.2 ∈ E.filter (G.Adj (Sum.inl p1.1)) :=
          Finset.mem_filter.mpr ⟨hp1.2.1, hp1.2.2⟩
        have hm2 : Sum.inr p2.2 ∈ E.filter (G.Adj (Sum.inl p1.1)) :=
          Finset.mem_filter.mpr ⟨hp2.2.1, hx ▸ hp2.2.2⟩
        exact Prod.ext hx (Sum.inr.inj (Finset.card_le_one.mp hle1 _ hm1 _ hm2))
    have hR : EEE.card ≤ (E.filter (fun v => !v.isLeft)).card := by
      refine Finset.card_le_card_of_injOn (fun p : Fin a × Fin b => Sum.inr p.2) ?_ ?_
      · intro p hp; simp only [EEE, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.2.1, rfl⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [EEE, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hy : p1.2 = p2.2 := Sum.inr.inj heq
        have hle1 := heps1 (Sum.inr p1.2) (hEK hp1.2.1)
        have hm1 : Sum.inl p1.1 ∈ E.filter (G.Adj (Sum.inr p1.2)) :=
          Finset.mem_filter.mpr ⟨hp1.1, hp1.2.2.symm⟩
        have hm2 : Sum.inl p2.1 ∈ E.filter (G.Adj (Sum.inr p1.2)) :=
          Finset.mem_filter.mpr ⟨hp2.1, hy ▸ hp2.2.2.symm⟩
        exact Prod.ext (Sum.inl.inj (Finset.card_le_one.mp hle1 _ hm1 _ hm2)) hy
    have hpart : (E.filter (fun v => v.isLeft)).card + (E.filter (fun v => !v.isLeft)).card = e := by
      have hdisj : Disjoint (E.filter (fun v => v.isLeft)) (E.filter (fun v => !v.isLeft)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; simp at h2
      have hun : E.filter (fun v => v.isLeft) ∪ E.filter (fun v => !v.isLeft) = E := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter]
        cases hv : v.isLeft <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    omega
  -- Combine with `phi2 K' u + e * u_min <= phi2 K u`!
  have hphi_drop : phi2 K' u + e * u_min ≤ phi2 K u :=
    phi2_sdiff_add_le (K := K) (E := E) (u := u) (u_min := u_min) hEK (by omega) humin
  have he_cases : e = 0 ∨ e = 1 ∨ 2 ≤ e := by omega
  rcases he_cases with he0 | he1 | he2
  · -- `e = 0`: `EEE.card = 0`, `E12.card + E21.card = 0`!
    have hEemp : E = ∅ := Finset.card_eq_zero.mp he0
    have hK'eq : K' = K := by simp [K', hEemp]
    change phi2 K' (fun v => u v - D) < D * bipEdgesIn G K'
    rw [hK'eq] at hphi_shift ⊢; omega
  · -- `e = 1`: `EEE.card = 0`, `E12.card + E21.card <= n1`!
    have hEEE0 : EEE.card = 0 := by omega
    have hed1 : bipEdgesIn G K ≤ bipEdgesIn G K' + n1 := by omega
    have hD1 : D * bipEdgesIn G K ≤ D * bipEdgesIn G K' + D * n1 := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left D hed1
    have hmul : (n1 - 2) * D + 2 * D = n1 * D := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hcomm : D * n1 = n1 * D := Nat.mul_comm _ _
    rw [he1, one_mul] at hphi_drop
    change phi2 K' (fun v => u v - D) < D * bipEdgesIn G K'
    omega
  · -- `e >= 2`: `2 * D * (EEE.card + E12.card + E21.card) <= e * D + 2 * n1 * D`
    have hed2 : 2 * bipEdgesIn G K ≤ 2 * bipEdgesIn G K' + e + 2 * n1 := by omega
    have hD2 : D * (2 * bipEdgesIn G K) ≤ D * (2 * bipEdgesIn G K' + e + 2 * n1) :=
      Nat.mul_le_mul_left D hed2
    have hmul1 : (n1 - 2) * D + 2 * D = n1 * D := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hmul2 : e * (2 * D) ≤ e * u_min := Nat.mul_le_mul_left e huminD
    have hmul3 : 2 * (2 * D) ≤ e * (2 * D) := Nat.mul_le_mul_right (2 * D) he2
    have hring1 : D * (2 * bipEdgesIn G K) = 2 * (D * bipEdgesIn G K) := by ring
    have hring2 : D * (2 * bipEdgesIn G K' + e + 2 * n1) =
        2 * (D * bipEdgesIn G K') + e * D + 2 * (n1 * D) := by ring
    have hring3 : e * (2 * D) = 2 * (e * D) := by ring
    rw [hring1, hring2] at hD2
    rw [hring3] at hmul2 hmul3
    change phi2 K' (fun v => u v - D) < D * bipEdgesIn G K'
    omega


/-! ### Part 3: Top-1 Weighted 2-Connected Core Engine (`F1-Exact`) -/

private def top1 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (S.image u).max.getD 0

private def phi1 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - top1 S u

private lemma le_top1 {a b : ℕ} {S : Finset (Fin a ⊕ Fin b)} {u : Fin a ⊕ Fin b → ℕ}
    {x : Fin a ⊕ Fin b} (hx : x ∈ S) : u x ≤ top1 S u := by
  have hmem : u x ∈ S.image u := Finset.mem_image_of_mem u hx
  have hle := Finset.le_max hmem
  unfold top1
  cases hm : (S.image u).max with
  | bot => rw [hm] at hle; exact absurd hle (by simp)
  | coe m => rw [hm] at hle; exact WithBot.coe_le_coe.mp hle

private lemma exists_top1_eq {a b : ℕ} {S : Finset (Fin a ⊕ Fin b)} {u : Fin a ⊕ Fin b → ℕ}
    (hS : S.Nonempty) : ∃ x ∈ S, top1 S u = u x := by
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty (hS.image u)
  have hm_mem : m ∈ S.image u := Finset.mem_of_max hm
  obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hm_mem
  refine ⟨x, hx, ?_⟩
  unfold top1; rw [hm]; exact hxeq.symm

private lemma top1_le_sum {a b : ℕ} {S : Finset (Fin a ⊕ Fin b)} {u : Fin a ⊕ Fin b → ℕ} :
    top1 S u ≤ ∑ v ∈ S, u v := by
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx, heq⟩ := exists_top1_eq (u := u) hne
    rw [heq]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    unfold top1; rw [hne]; change 0 ≤ _; exact Nat.zero_le _

private lemma bipEdgesIn_le_one_of_card_two {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) (hcard : S.card = 2) :
    bipEdgesIn G S ≤ 1 := by
  let SL := Finset.univ.filter (fun x : Fin a => Sum.inl x ∈ S)
  let SR := Finset.univ.filter (fun y : Fin b => Sum.inr y ∈ S)
  have hsum : SL.card + SR.card = S.card := by
    have hdisj : Disjoint (SL.image Sum.inl) (SR.image Sum.inr) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨y, _, h⟩ := Finset.mem_image.mp hz2; cases h
    have hun : SL.image Sum.inl ∪ SR.image Sum.inr = S := by
      ext z; simp only [Finset.mem_union, Finset.mem_image, SL, SR, Finset.mem_filter, Finset.mem_univ, true_and]
      cases z with
      | inl x => constructor
                 · rintro (⟨x', hx', h⟩ | ⟨y', _, h⟩)
                   · injection h with h; rw [← h]; exact hx'
                   · cases h
                 · intro hx; left; exact ⟨x, hx, rfl⟩
      | inr y => constructor
                 · rintro (⟨x', _, h⟩ | ⟨y', hy', h⟩)
                   · cases h
                   · injection h with h; rw [← h]; exact hy'
                 · intro hy; right; exact ⟨y, hy, rfl⟩
    rw [← hun, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have hsub : (Finset.univ.filter fun p : Fin a × Fin b =>
      Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)) ⊆ SL ×ˢ SR := by
    intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩⟩
  have hle : bipEdgesIn G S ≤ SL.card * SR.card := by
    calc bipEdgesIn G S ≤ (SL ×ˢ SR).card := Finset.card_le_card hsub
      _ = SL.card * SR.card := Finset.card_product SL SR
  have hmul : SL.card * SR.card ≤ 1 := by
    have : SL.card = 0 ∨ SL.card = 1 ∨ SL.card = 2 := by omega
    rcases this with h | h | h <;> rw [h] at hsum ⊢ <;> omega
  omega

private lemma phi1_erase_add_le {a b : ℕ} {K : Finset (Fin a ⊕ Fin b)} {u : Fin a ⊕ Fin b → ℕ}
    {u_min : ℕ} {v : Fin a ⊕ Fin b} (hv : v ∈ K) (hK2 : 2 ≤ K.card) (humin : ∀ w ∈ K, u_min ≤ u w) :
    phi1 (K.erase v) u + u_min ≤ phi1 K u := by
  have hK'ne : (K.erase v).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv]; omega)
  obtain ⟨p, hp, htopK⟩ := exists_top1_eq (u := u) ⟨v, hv⟩
  have hsum : ∑ w ∈ K, u w = u v + ∑ w ∈ K.erase v, u w := (Finset.add_sum_erase K u hv).symm
  have htopK_le : top1 K u ≤ ∑ w ∈ K, u w := top1_le_sum
  have htopK'_le : top1 (K.erase v) u ≤ ∑ w ∈ K.erase v, u w := top1_le_sum
  unfold phi1
  by_cases hpv : p = v
  · subst hpv
    obtain ⟨q, hq⟩ := hK'ne
    have hq_le : u q ≤ top1 (K.erase p) u := le_top1 hq
    have hqm : u_min ≤ u q := humin q (Finset.mem_of_mem_erase hq)
    omega
  · have hp' : p ∈ K.erase v := Finset.mem_erase.mpr ⟨hpv, hp⟩
    have htop' : u p ≤ top1 (K.erase v) u := le_top1 hp'
    have hvm : u_min ≤ u v := humin v hv
    omega

private lemma phi1_cut_superadd {a b : ℕ} {K A B S : Finset (Fin a ⊕ Fin b)}
    {u : Fin a ⊕ Fin b → ℕ}
    (hS : S.card ≤ 1) (hdisjAB : Disjoint A B) (hdisjAS : Disjoint A S) (hdisjBS : Disjoint B S)
    (hun : A ∪ B ∪ S = K) (hA : A.Nonempty) (hB : B.Nonempty) :
    phi1 (A ∪ S) u + phi1 (B ∪ S) u ≤ phi1 K u := by
  let K1 := A ∪ S
  let K2 := B ∪ S
  have hsumK : ∑ v ∈ K, u v = (∑ v ∈ A, u v) + (∑ v ∈ B, u v) + (∑ v ∈ S, u v) := by
    rw [← hun, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisjAS, hdisjBS⟩),
      Finset.sum_union hdisjAB]
  have hsum1 : ∑ v ∈ K1, u v = (∑ v ∈ A, u v) + (∑ v ∈ S, u v) := Finset.sum_union hdisjAS
  have hsum2 : ∑ v ∈ K2, u v = (∑ v ∈ B, u v) + (∑ v ∈ S, u v) := Finset.sum_union hdisjBS
  have hKne : K.Nonempty := ⟨hA.choose, by rw [← hun]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hA.choose_spec)⟩
  obtain ⟨p, hp, htopK⟩ := exists_top1_eq (u := u) hKne
  have htop1_le : top1 K1 u ≤ ∑ v ∈ K1, u v := top1_le_sum
  have htop2_le : top1 K2 u ≤ ∑ v ∈ K2, u v := top1_le_sum
  have htopK_le : top1 K u ≤ ∑ v ∈ K, u v := top1_le_sum
  have hK1_ne : K1.Nonempty := hA.mono Finset.subset_union_left
  have hK2_ne : K2.Nonempty := hB.mono Finset.subset_union_left
  have hS_bound : ∑ v ∈ S, u v + top1 K u ≤ top1 K1 u + top1 K2 u := by
    by_cases hS0 : S.card = 0
    · have hSemp : S = ∅ := Finset.card_eq_zero.mp hS0
      rw [hSemp, Finset.sum_empty, zero_add]
      have hp' := hp; rw [← hun, hSemp, Finset.union_empty] at hp'
      rcases Finset.mem_union.mp hp' with hpA | hpB
      · have h1 : u p ≤ top1 K1 u := le_top1 (Finset.mem_union_left _ hpA)
        rw [htopK]; omega
      · have h2 : u p ≤ top1 K2 u := le_top1 (Finset.mem_union_left _ hpB)
        rw [htopK]; omega
    · have hS1 : S.card = 1 := by omega
      obtain ⟨x, hxS⟩ := Finset.card_eq_one.mp hS1
      rw [hxS, Finset.sum_singleton]
      have hx1 : u x ≤ top1 K1 u := le_top1 (Finset.mem_union_right _ (by rw [hxS]; simp))
      have hx2 : u x ≤ top1 K2 u := le_top1 (Finset.mem_union_right _ (by rw [hxS]; simp))
      have hp' := hp; rw [← hun] at hp'
      rcases Finset.mem_union.mp hp' with hpAB | hpS
      · rcases Finset.mem_union.mp hpAB with hpA | hpB
        · have h1 : u p ≤ top1 K1 u := le_top1 (Finset.mem_union_left _ hpA)
          rw [htopK]; omega
        · have h2 : u p ≤ top1 K2 u := le_top1 (Finset.mem_union_left _ hpB)
          rw [htopK]; omega
      · rw [hxS, Finset.mem_singleton] at hpS; subst hpS
        rw [htopK]; omega
  change phi1 K1 u + phi1 K2 u ≤ phi1 K u
  unfold phi1
  omega

theorem top1_core_exists (D a b u_min : ℕ) (hD : 1 ≤ D) (huminD : D ≤ u_min) (hab : 2 ≤ a + b)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (u : Fin a ⊕ Fin b → ℕ) (humin : ∀ v, u_min ≤ u v)
    (hlt : phi1 (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G Finset.univ) :
    ∃ K : Finset (Fin a ⊕ Fin b), 3 ≤ K.card ∧
      (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
      (∀ x : (K : Set (Fin a ⊕ Fin b)),
        ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
      phi1 K u < D * bipEdgesIn G K ∧
      ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card := by
  let P : ℕ → Prop := fun n =>
    ∃ K : Finset (Fin a ⊕ Fin b), K.card = n ∧ 2 ≤ K.card ∧ phi1 K u < D * bipEdgesIn G K
  have hPex : ∃ n, P n := ⟨a + b, Finset.univ, by simp, by simp; exact hab, hlt⟩
  let n0 := Nat.find hPex
  obtain ⟨K, hKcard, hK2, hKlt⟩ := Nat.find_spec hPex
  have hmin : ∀ K' : Finset (Fin a ⊕ Fin b), 2 ≤ K'.card → K'.card < K.card →
      D * bipEdgesIn G K' ≤ phi1 K' u := by
    intro K' hK'2 hltK
    by_contra hlt'
    exact Nat.find_min hPex (hKcard ▸ hltK) ⟨K', rfl, hK'2, by omega⟩
  have hK3 : 3 ≤ K.card := by
    by_contra hlt3
    have hKeq2 : K.card = 2 := by omega
    have hed := bipEdgesIn_le_one_of_card_two G K hKeq2
    have hKpos : 0 < K.card := by omega
    obtain ⟨p, hp, htopK⟩ := exists_top1_eq (u := u) (Finset.card_pos.mp hKpos)
    have hrest_ne : (K.erase p).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp]; omega)
    obtain ⟨q, hq⟩ := hrest_ne
    have hsumK : ∑ v ∈ K, u v = u p + ∑ v ∈ K.erase p, u v := (Finset.add_sum_erase K u hp).symm
    have hq_le : u q ≤ ∑ v ∈ K.erase p, u v := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq
    have hqm : u_min ≤ u q := humin q
    have hphi_ge : u_min ≤ phi1 K u := by unfold phi1; rw [hsumK, htopK]; omega
    have hD1 : D * bipEdgesIn G K ≤ D := by
      calc D * bipEdgesIn G K ≤ D * 1 := Nat.mul_le_mul_left D hed
        _ = D := mul_one D
    omega
  have hdeg : ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card := by
    intro v hv
    have hK'card : (K.erase v).card = K.card - 1 := Finset.card_erase_of_mem hv
    have hmin' := hmin (K.erase v) (by omega) (by omega)
    have hphi' := phi1_erase_add_le hv (by omega) (fun w _ => humin w)
    have hed := bipEdgesIn_erase G hbip K v hv
    rw [hed, Nat.mul_add] at hKlt
    omega
  have hno_cut : ∀ S : Finset (Fin a ⊕ Fin b), S ⊆ K → S.card ≤ 1 →
      (G.induce ((K \ S : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b))).Connected := by
    intro S hSK hSc
    by_contra hnc
    have hKS_ne : (K \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSK]; omega
    obtain ⟨A, B, hAne, hBne, hdisjAB, hdisjAS, hdisjBS, hun, hnoEdge⟩ :=
      split_of_not_connected G K S hSK hKS_ne hnc
    let K1 := A ∪ S
    let K2 := B ∪ S
    have hK1_2 : 2 ≤ K1.card := by
      obtain ⟨v, hv⟩ := hAne
      have hvK : v ∈ K := by rw [← hun]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
      have hdv := hdeg v hvK
      have hd2 : 2 ≤ (K.filter (G.Adj v)).card := by
        by_contra hlt2
        have : D * (K.filter (G.Adj v)).card ≤ D := by
          calc D * (K.filter (G.Adj v)).card ≤ D * 1 := Nat.mul_le_mul_left D (by omega)
            _ = D := mul_one D
        omega
      have hsubN : K.filter (G.Adj v) ⊆ K1 := by
        intro w hw; rw [Finset.mem_filter] at hw
        have hw' := hw.1; rw [← hun] at hw'
        simp only [K1, Finset.mem_union] at hw' ⊢
        rcases hw' with (hwA | hwB) | hwS
        · left; exact hwA
        · exact absurd hw.2 (hnoEdge v hv w hwB)
        · right; exact hwS
      exact le_trans hd2 (Finset.card_le_card hsubN)
    have hK2_2 : 2 ≤ K2.card := by
      obtain ⟨v, hv⟩ := hBne
      have hvK : v ∈ K := by rw [← hun]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
      have hdv := hdeg v hvK
      have hd2 : 2 ≤ (K.filter (G.Adj v)).card := by
        by_contra hlt2
        have : D * (K.filter (G.Adj v)).card ≤ D := by
          calc D * (K.filter (G.Adj v)).card ≤ D * 1 := Nat.mul_le_mul_left D (by omega)
            _ = D := mul_one D
        omega
      have hsubN : K.filter (G.Adj v) ⊆ K2 := by
        intro w hw; rw [Finset.mem_filter] at hw
        have hw' := hw.1; rw [← hun] at hw'
        simp only [K2, Finset.mem_union] at hw' ⊢
        rcases hw' with (hwA | hwB) | hwS
        · exact absurd hw.2.symm (hnoEdge w hwA v hv)
        · left; exact hwB
        · right; exact hwS
      exact le_trans hd2 (Finset.card_le_card hsubN)
    have hKcard_sum : K.card = A.card + B.card + S.card := by
      rw [← hun, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjAS, hdisjBS⟩),
        Finset.card_union_of_disjoint hdisjAB]
    have hK1_lt : K1.card < K.card := by
      rw [Finset.card_union_of_disjoint hdisjAS]; have := hBne.card_pos; omega
    have hK2_lt : K2.card < K.card := by
      rw [Finset.card_union_of_disjoint hdisjBS]; have := hAne.card_pos; omega
    have hmin1 := hmin K1 hK1_2 hK1_lt
    have hmin2 := hmin K2 hK2_2 hK2_lt
    have hsup := phi1_cut_superadd (u := u) hSc hdisjAB hdisjAS hdisjBS hun hAne hBne
    have hed_le : bipEdgesIn G K ≤ bipEdgesIn G K1 + bipEdgesIn G K2 := by
      let EK := Finset.univ.filter fun p : Fin a × Fin b =>
        Sum.inl p.1 ∈ K ∧ Sum.inr p.2 ∈ K ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
      let E1 := Finset.univ.filter fun p : Fin a × Fin b =>
        Sum.inl p.1 ∈ K1 ∧ Sum.inr p.2 ∈ K1 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
      let E2 := Finset.univ.filter fun p : Fin a × Fin b =>
        Sum.inl p.1 ∈ K2 ∧ Sum.inr p.2 ∈ K2 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
      have hsubE : EK ⊆ E1 ∪ E2 := by
        intro p hp; simp only [EK, E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have h1 := hp.1; have h2 := hp.2.1; rw [← hun] at h1 h2
        simp only [K1, K2, Finset.mem_union] at h1 h2 ⊢
        rcases h1 with (h1A | h1B) | h1S <;> rcases h2 with (h2A | h2B) | h2S
        · left; exact ⟨Or.inl h1A, Or.inl h2A, hp.2.2⟩
        · exact absurd hp.2.2 (hnoEdge _ h1A _ h2B)
        · left; exact ⟨Or.inl h1A, Or.inr h2S, hp.2.2⟩
        · exact absurd hp.2.2.symm (hnoEdge _ h2A _ h1B)
        · right; exact ⟨Or.inl h1B, Or.inl h2B, hp.2.2⟩
        · right; exact ⟨Or.inl h1B, Or.inr h2S, hp.2.2⟩
        · left; exact ⟨Or.inr h1S, Or.inl h2A, hp.2.2⟩
        · right; exact ⟨Or.inr h1S, Or.inl h2B, hp.2.2⟩
        · left; exact ⟨Or.inr h1S, Or.inr h2S, hp.2.2⟩
      exact le_trans (Finset.card_le_card hsubE) (Finset.card_union_le E1 E2)
    have hD_le : D * bipEdgesIn G K ≤ D * bipEdgesIn G K1 + D * bipEdgesIn G K2 := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left D hed_le
    change phi1 K1 u + phi1 K2 u ≤ phi1 K u at hsup
    omega
  refine ⟨K, hK3, ?_, ?_, hKlt, hdeg⟩
  · have hc0 := hno_cut ∅ (Finset.empty_subset K) (by simp)
    have hset : ((K \ ∅ : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b)) = (K : Set (Fin a ⊕ Fin b)) := by simp
    rwa [hset] at hc0
  · intro x
    have hc1 := hno_cut {x.val} (Finset.singleton_subset_iff.mpr x.property) (by simp)
    have hne1 : Nonempty {z : (K : Set (Fin a ⊕ Fin b)) | z ≠ x} := by
      have hpos : 0 < (K \ {x.val}).card := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr x.property), Finset.card_singleton]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
      exact ⟨⟨⟨w, hw.1⟩, fun h => hw.2 (congrArg Subtype.val h)⟩⟩
    refine ⟨fun u1 u2 => ?_⟩
    have hu1 : u1.val.val ∈ K \ {x.val} :=
      Finset.mem_sdiff.mpr ⟨u1.val.property, fun h => u1.property (Subtype.ext (Finset.mem_singleton.mp h))⟩
    have hu2 : u2.val.val ∈ K \ {x.val} :=
      Finset.mem_sdiff.mpr ⟨u2.val.property, fun h => u2.property (Subtype.ext (Finset.mem_singleton.mp h))⟩
    obtain ⟨w⟩ := hc1.preconnected ⟨u1.val.val, hu1⟩ ⟨u2.val.val, hu2⟩
    let liftHom : (G.induce ((K \ {x.val} : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b))) →g
        ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}) :=
      { toFun := fun v => ⟨⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩,
          fun h => (Finset.mem_sdiff.mp v.property).2 (Finset.mem_singleton.mpr (congrArg Subtype.val h))⟩
        map_rel' := fun h => h }
    exact ⟨w.map liftHom⟩

end Erdos556EvenH4H4H3

namespace Erdos556FiniteEngines

open SimpleGraph Finset
open scoped Classical

/-! ### Part 1: Theorem H3-3 (Double-`{2..d+1}`-Free Sumset & 2-Path Bounds on `ZMod L`) -/

private lemma card_le_two_of_forb_span {d a : ℕ} (hd : 1 ≤ d) (A : Finset ℕ)
    (hsub : ∀ x ∈ A, a ≤ x ∧ x < a + (d + 3))
    (hforb : ∀ x ∈ A, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + t ∉ A) :
    A.card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ A.card := by omega
  have hne1 : A.Nonempty := Finset.card_pos.mp (by omega)
  let x1 := A.min' hne1
  have hx1 : x1 ∈ A := Finset.min'_mem A hne1
  let A1 := A.erase x1
  have hne2 : A1.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx1]; omega)
  let x2 := A1.min' hne2
  have hx2A1 : x2 ∈ A1 := Finset.min'_mem A1 hne2
  have hx2 : x2 ∈ A := Finset.mem_of_mem_erase hx2A1
  have hx12 : x1 < x2 := lt_of_le_of_ne (Finset.min'_le A x2 hx2) (Ne.symm (Finset.mem_erase.mp hx2A1).1)
  let A2 := A1.erase x2
  have hne3 : A2.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx2A1, Finset.card_erase_of_mem hx1]; omega)
  let x3 := A2.min' hne3
  have hx3A2 : x3 ∈ A2 := Finset.min'_mem A2 hne3
  have hx3A1 : x3 ∈ A1 := Finset.mem_of_mem_erase hx3A2
  have hx3 : x3 ∈ A := Finset.mem_of_mem_erase hx3A1
  have hx23 : x2 < x3 := lt_of_le_of_ne (Finset.min'_le A1 x3 hx3A1) (Ne.symm (Finset.mem_erase.mp hx3A2).1)
  have hb1 := hsub x1 hx1
  have hb3 := hsub x3 hx3
  by_cases h13 : x3 - x1 ≤ d + 1
  · have hmem : x1 + (x3 - x1) ∈ A := by rwa [Nat.add_sub_of_le (by omega)]
    exact hforb x1 hx1 (x3 - x1) (by omega) h13 hmem
  · have hx3eq : x3 - x1 = d + 2 := by omega
    by_cases h12 : 2 ≤ x2 - x1
    · have hmem : x1 + (x2 - x1) ∈ A := by rwa [Nat.add_sub_of_le (by omega)]
      exact hforb x1 hx1 (x2 - x1) h12 (by omega) hmem
    · have hmem : x2 + (x3 - x2) ∈ A := by rwa [Nat.add_sub_of_le (by omega)]
      exact hforb x2 hx2 (x3 - x2) (by omega) (by omega) hmem

private lemma linear_forb_interval_card (d : ℕ) (hd : 1 ≤ d) :
    ∀ (len a : ℕ) (A : Finset ℕ),
      (∀ x ∈ A, a ≤ x ∧ x < a + len) →
      (∀ x ∈ A, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + t ∉ A) →
      (d + 3) * A.card ≤ 2 * (len + d + 1) := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro a A hsub hforb
    by_cases h0 : len = 0
    · have hA : A = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; have := hsub x hx; omega
      rw [hA, Finset.card_empty]; omega
    · by_cases h1 : len = 1
      · have hA : A ⊆ {a} := by
          intro x hx; have := hsub x hx; simp only [Finset.mem_singleton]; omega
        have hc : A.card ≤ 1 := le_trans (Finset.card_le_card hA) (by simp)
        nlinarith
      · by_cases hle : len ≤ d + 3
        · have hc : A.card ≤ 2 := card_le_two_of_forb_span hd A
            (fun x hx => ⟨(hsub x hx).1, by have := (hsub x hx).2; omega⟩) hforb
          have hlen2 : 2 ≤ len := by omega
          nlinarith
        · let A1 := A.filter (fun x => x < a + (d + 3))
          let A2 := A.filter (fun x => a + (d + 3) ≤ x)
          have hcard : A.card = A1.card + A2.card := by
            have hdisj : Disjoint A1 A2 := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              simp only [A1, A2, Finset.mem_filter] at hx1 hx2; omega
            have hun : A1 ∪ A2 = A := by
              ext x; simp only [A1, A2, Finset.mem_union, Finset.mem_filter]
              by_cases hx : x < a + (d + 3) <;> constructor <;> intro h <;> first | exact h.1 | (rcases h with h | h <;> exact h.1) | (left; exact ⟨h, hx⟩) | (right; exact ⟨h, by omega⟩)
            rw [← hun, Finset.card_union_of_disjoint hdisj]
          have hc1 : A1.card ≤ 2 := card_le_two_of_forb_span hd A1
            (fun x hx => by
              have hm := (Finset.mem_filter.mp hx).1
              have hlt := (Finset.mem_filter.mp hx).2
              exact ⟨(hsub x hm).1, hlt⟩)
            (fun x hx t ht1 ht2 hm => hforb x (Finset.mem_filter.mp hx).1 t ht1 ht2 (Finset.mem_filter.mp hm).1)
          have hc2 := ih (len - (d + 3)) (by omega) (a + (d + 3)) A2
            (fun x hx => by
              have hm := (Finset.mem_filter.mp hx).1
              have hge := (Finset.mem_filter.mp hx).2
              have := hsub x hm; omega)
            (fun x hx t ht1 ht2 hm => hforb x (Finset.mem_filter.mp hx).1 t ht1 ht2 (Finset.mem_filter.mp hm).1)
          rw [hcard, mul_add]
          have h1' : (d + 3) * A1.card ≤ 2 * (d + 3) := by nlinarith
          omega

private lemma linear_h33 (d k : ℕ) (hd : 1 ≤ d) (hk : d + 2 ≤ k) :
    ∀ (N : ℕ) (S T : Finset ℕ),
      S.Nonempty →
      (∀ x ∈ S, x + k ≤ N) →
      (∀ y ∈ T, y < N) →
      (∀ x ∈ S, ∀ y ∈ T, ¬ (x ≤ y ∧ y < x + k)) →
      (∃ x ∈ S, x + k = N) →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + t ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + t ∉ T) →
      (2 * d + 3 ≤ k → (d + 3) * (S.card + T.card) ≤ 2 * (N + 2 * d + 3 - k)) ∧
      (k ≤ 2 * d + 2 → (k - d) * S.card + (d + 3) * T.card ≤ 2 * N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro S T hS hS_le hT_lt hdisj hN_hit hS_forb hT_forb
    let Gaps := S.filter (fun x => ∀ x' ∈ S, x < x' → x + k ≤ x')
    have hGaps : Gaps.Nonempty := by
      refine ⟨S.max' hS, Finset.mem_filter.mpr ⟨Finset.max'_mem S hS, ?_⟩⟩
      intro x' hx' hlt; exact absurd (Finset.le_max' S x' hx') (not_le_of_gt hlt)
    let x_end := Gaps.min' hGaps
    have hx_end_mem : x_end ∈ Gaps := Finset.min'_mem Gaps hGaps
    have hx_end_S : x_end ∈ S := (Finset.mem_filter.mp hx_end_mem).1
    have hx_end_gap : ∀ x' ∈ S, x_end < x' → x_end + k ≤ x' := (Finset.mem_filter.mp hx_end_mem).2
    let x0 := S.min' hS
    have hx0_S : x0 ∈ S := Finset.min'_mem S hS
    have hx0_le : x0 ≤ x_end := Finset.min'_le S x_end hx_end_S
    have hx_end_N : x_end + k ≤ N := hS_le x_end hx_end_S
    -- No `y ∈ T` lies in `[x0, x_end + k)`!
    have hT_no_mid : ∀ y ∈ T, y < x0 ∨ x_end + k ≤ y := by
      intro y hy
      by_contra hmid
      push_neg at hmid
      obtain ⟨hx0y, hyend⟩ := hmid
      let Sle := S.filter (fun x => x ≤ y)
      have hSle : Sle.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨hx0_S, hx0y⟩⟩
      let xs := Sle.max' hSle
      have hxs_mem : xs ∈ Sle := Finset.max'_mem Sle hSle
      have hxs_S : xs ∈ S := (Finset.mem_filter.mp hxs_mem).1
      have hxs_le : xs ≤ y := (Finset.mem_filter.mp hxs_mem).2
      have hxs_k : xs + k ≤ y := by
        by_contra hlt; exact hdisj xs hxs_S y hy ⟨hxs_le, by omega⟩
      have hxs_lt : xs < x_end := by omega
      have hxs_gap : xs ∈ Gaps := by
        refine Finset.mem_filter.mpr ⟨hxs_S, fun x' hx' hlt' => ?_⟩
        by_contra hlt2
        have hx'le : x' ≤ y := by omega
        have hx'mem : x' ∈ Sle := Finset.mem_filter.mpr ⟨hx', hx'le⟩
        exact absurd (Finset.le_max' Sle x' hx'mem) (not_le_of_gt hlt')
      exact absurd (Finset.min'_le Gaps xs hxs_gap) (not_le_of_gt hxs_lt)
    let S1 := S.filter (fun x => x ≤ x_end)
    let S2 := S.filter (fun x => x_end < x)
    let T1 := T.filter (fun y => y < x0)
    let T2 := T.filter (fun y => x_end + k ≤ y)
    have hS_card : S.card = S1.card + S2.card := by
      have hdj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
      have hun : S1 ∪ S2 = S := by
        ext x; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
        by_cases hx : x ≤ x_end <;> constructor <;> intro h <;> first | exact h.1 | (rcases h with h | h <;> exact h.1) | (left; exact ⟨h, hx⟩) | (right; exact ⟨h, by omega⟩)
      rw [← hun, Finset.card_union_of_disjoint hdj]
    have hT_card : T.card = T1.card + T2.card := by
      have hdj : Disjoint T1 T2 := by
        rw [Finset.disjoint_left]; intro y h1 h2
        simp only [T1, T2, Finset.mem_filter] at h1 h2; omega
      have hun : T1 ∪ T2 = T := by
        ext y; simp only [T1, T2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hy; rcases hT_no_mid y hy with h1 | h2
          · exact Or.inl ⟨hy, h1⟩
          · exact Or.inr ⟨hy, h2⟩
      rw [← hun, Finset.card_union_of_disjoint hdj]
    have hS1_ne : S1.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨hx0_S, hx0_le⟩⟩
    have hS1_b := linear_forb_interval_card d hd (x_end - x0 + 1) x0 S1
      (fun x hx => by
        have hm := (Finset.mem_filter.mp hx).1
        have hle := (Finset.mem_filter.mp hx).2
        have hge := Finset.min'_le S x hm
        omega)
      (fun x hx t ht1 ht2 hm => hS_forb x (Finset.mem_filter.mp hx).1 t ht1 ht2 (Finset.mem_filter.mp hm).1)
    have hT1_b := linear_forb_interval_card d hd x0 0 T1
      (fun y hy => by have hlt := (Finset.mem_filter.mp hy).2; omega)
      (fun y hy t ht1 ht2 hm => hT_forb y (Finset.mem_filter.mp hy).1 t ht1 ht2 (Finset.mem_filter.mp hm).1)
    -- Head inequalities for `(S1, T1)` inside `[0, x_end + k)`:
    have hhead_hi : 2 * d + 3 ≤ k →
        (d + 3) * (S1.card + T1.card) + (2 * k - 4 * d - 6) ≤ 2 * (x_end + k) := by
      intro hkhi; rw [mul_add]; omega
    have hhead_lo : k ≤ 2 * d + 2 →
        (k - d) * S1.card + (d + 3) * T1.card ≤ 2 * (x_end + k) := by
      intro hklo
      have hS1_pos : 1 ≤ S1.card := Finset.card_pos.mpr hS1_ne
      by_cases hS1_1 : S1.card = 1
      · rw [hS1_1, mul_one]; omega
      · have hS1_2 : 2 ≤ S1.card := by omega
        have hdiff : (k - d) * S1.card + (2 * d + 3 - k) * 2 ≤ (d + 3) * S1.card := by
          have h1 : (2 * d + 3 - k) * 2 ≤ (2 * d + 3 - k) * S1.card := Nat.mul_le_mul_left _ hS1_2
          have h2 : (k - d) + (2 * d + 3 - k) = d + 3 := by omega
          nlinarith
        omega
    by_cases hS2_ne : S2.Nonempty
    · -- Shift `S2, T2` down by `x_end + k` into `[0, N - (x_end + k))` and apply IH!
      let off := x_end + k
      have hoff_pos : 0 < off := by omega
      have hN' : N - off < N := by omega
      let S2' := S2.image (fun x => x - off)
      let T2' := T2.image (fun y => y - off)
      have hS2'_card : S2'.card = S2.card := Finset.card_image_of_injOn fun x1 hx1 x2 hx2 heq => by
        have h1 := hx_end_gap x1 (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx1).2
        have h2 := hx_end_gap x2 (Finset.mem_filter.mp hx2).1 (Finset.mem_filter.mp hx2).2
        omega
      have hT2'_card : T2'.card = T2.card := Finset.card_image_of_injOn fun y1 hy1 y2 hy2 heq => by
        have h1 := (Finset.mem_filter.mp hy1).2
        have h2 := (Finset.mem_filter.mp hy2).2
        omega
      have hS2'_ne : S2'.Nonempty := hS2_ne.image _
      have hS2'_le : ∀ x ∈ S2', x + k ≤ N - off := by
        intro x hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
        have hzS := (Finset.mem_filter.mp hz).1
        have hzg := hx_end_gap z hzS (Finset.mem_filter.mp hz).2
        have hzl := hS_le z hzS; omega
      have hT2'_lt : ∀ y ∈ T2', y < N - off := by
        intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        have hzT := (Finset.mem_filter.mp hz).1
        have hzg := (Finset.mem_filter.mp hz).2
        have hzl := hT_lt z hzT; omega
      have hdisj2 : ∀ x ∈ S2', ∀ y ∈ T2', ¬ (x ≤ y ∧ y < x + k) := by
        intro x hx y hy hxy
        obtain ⟨zx, hzx, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨zy, hzy, rfl⟩ := Finset.mem_image.mp hy
        have hgx := hx_end_gap zx (Finset.mem_filter.mp hzx).1 (Finset.mem_filter.mp hzx).2
        have hgy := (Finset.mem_filter.mp hzy).2
        exact hdisj zx (Finset.mem_filter.mp hzx).1 zy (Finset.mem_filter.mp hzy).1 ⟨by omega, by omega⟩
      have hhit2 : ∃ x ∈ S2', x + k = N - off := by
        obtain ⟨z, hzS, hzeq⟩ := hN_hit
        have hz_gt : x_end < z := by
          obtain ⟨w, hw⟩ := hS2_ne
          have hwg := hx_end_gap w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2
          have hwl := hS_le w (Finset.mem_filter.mp hw).1
          omega
        have hzg := hx_end_gap z hzS hz_gt
        exact ⟨z - off, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hzS, hz_gt⟩), by omega⟩
      have hS2'_forb : ∀ x ∈ S2', ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + t ∉ S2' := by
        intro x hx t ht1 ht2 hmem
        obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨z2, hz2, hz2eq⟩ := Finset.mem_image.mp hmem
        have hg1 := hx_end_gap z1 (Finset.mem_filter.mp hz1).1 (Finset.mem_filter.mp hz1).2
        have hg2 := hx_end_gap z2 (Finset.mem_filter.mp hz2).1 (Finset.mem_filter.mp hz2).2
        have heq : z1 + t = z2 := by omega
        exact hS_forb z1 (Finset.mem_filter.mp hz1).1 t ht1 ht2 (heq ▸ (Finset.mem_filter.mp hz2).1)
      have hT2'_forb : ∀ y ∈ T2', ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + t ∉ T2' := by
        intro y hy t ht1 ht2 hmem
        obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨z2, hz2, hz2eq⟩ := Finset.mem_image.mp hmem
        have hg1 := (Finset.mem_filter.mp hz1).2
        have hg2 := (Finset.mem_filter.mp hz2).2
        have heq : z1 + t = z2 := by omega
        exact hT_forb z1 (Finset.mem_filter.mp hz1).1 t ht1 ht2 (heq ▸ (Finset.mem_filter.mp hz2).1)
      have hih := ih (N - off) hN' S2' T2' hS2'_ne hS2'_le hT2'_lt hdisj2 hhit2 hS2'_forb hT2'_forb
      rw [hS2'_card, hT2'_card] at hih
      constructor
      · intro hkhi
        have h1 := hhead_hi hkhi
        have h2 := hih.1 hkhi
        have hoff_le : off ≤ N := hx_end_N
        have hN_ge_k : k ≤ N - off := by
          obtain ⟨z, _, hz⟩ := hhit2; omega
        rw [hS_card, hT_card, show (S1.card + S2.card) + (T1.card + T2.card) = (S1.card + T1.card) + (S2.card + T2.card) by omega, mul_add]
        dsimp only [off] at h2 hoff_le hN_ge_k ⊢; omega
      · intro hklo
        have h1 := hhead_lo hklo
        have h2 := hih.2 hklo
        have hoff_le : off ≤ N := hx_end_N
        rw [hS_card, hT_card, mul_add, mul_add]
        dsimp only [off] at h2 hoff_le ⊢; omega
    · -- `S2 = ∅`: `x_end = S.max'`, so `x_end + k = N` and `T2 = ∅`!
      rw [Finset.not_nonempty_iff_eq_empty] at hS2_ne
      have hS2_0 : S2.card = 0 := by rw [hS2_ne, Finset.card_empty]
      have hx_end_N_eq : x_end + k = N := by
        obtain ⟨z, hzS, hzeq⟩ := hN_hit
        have hz_le : z ≤ x_end := by
          by_contra hgt
          have : z ∈ S2 := Finset.mem_filter.mpr ⟨hzS, by omega⟩
          rw [hS2_ne] at this; simp at this
        omega
      have hT2_0 : T2.card = 0 := by
        have hT2_emp : T2 = ∅ := by
          ext y; simp only [T2, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hyT, hge⟩; have := hT_lt y hyT; omega
        rw [hT2_emp, Finset.card_empty]
      constructor
      · intro hkhi; have h1 := hhead_hi hkhi; rw [hS_card, hT_card, hS2_0, hT2_0, add_zero, add_zero]; omega
      · intro hklo; have h1 := hhead_lo hklo; rw [hS_card, hT_card, hS2_0, hT2_0, add_zero, add_zero]; omega

private lemma h33_zmod_parts {L d : ℕ} [NeZero L] (hL : 6 ≤ L) (hd : 1 ≤ d)
    (S T : Finset (ZMod L)) (hS : S.Nonempty) (hT : T.Nonempty)
    (hSf : ∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S)
    (hTf : ∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T)
    (k : ℕ) (hk_lo : d + 2 ≤ k) (hk_lt : k < L) (a : ZMod L)
    (ha : ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)) :
    (2 * d + 3 ≤ k → (d + 3) * (S.card + T.card) ≤ 2 * (L + 2 * d + 3 - k)) ∧
    (k ≤ 2 * d + 2 → (k - d) * S.card + (d + 3) * T.card ≤ 2 * L) := by
  -- Negate and shift: `S' = -S`, `T' = -T - a`, so `(S' + [0..k-1]) ∩ T' = ∅`!
  let S' : Finset (ZMod L) := S.image (fun x => -x)
  let T' : Finset (ZMod L) := T.image (fun y => -y - a)
  have hS'_card : S'.card = S.card := Finset.card_image_of_injective _ neg_injective
  have hT'_card : T'.card = T.card := Finset.card_image_of_injective _ (fun y1 y2 h =>
    neg_injective (sub_left_inj.mp h))
  have hS'_ne : S'.Nonempty := hS.image _
  have hT'_ne : T'.Nonempty := hT.image _
  have hS'_forb : ∀ x ∈ S', ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S' := by
    intro x hx t ht1 ht2 hmem
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨x2, hx2, hx2eq⟩ := Finset.mem_image.mp hmem
    have heq : x2 + (t : ZMod L) = x1 := by linear_combination -hx2eq
    exact hSf x2 hx2 t ht1 ht2 (heq ▸ hx1)
  have hT'_forb : ∀ y ∈ T', ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T' := by
    intro y hy t ht1 ht2 hmem
    obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨y2, hy2, hy2eq⟩ := Finset.mem_image.mp hmem
    have heq : y2 + (t : ZMod L) = y1 := by linear_combination -hy2eq
    exact hTf y2 hy2 t ht1 ht2 (heq ▸ hy1)
  have hdisj' : ∀ x ∈ S', ∀ y ∈ T', ∀ t : ℕ, t < k → x + (t : ZMod L) ≠ y := by
    intro x hx y hy t ht heq
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.mp hy
    have hdiff : x1 - y1 = a + (t : ZMod L) := by linear_combination -heq
    exact ha t ht (Finset.mem_image.mpr ⟨(x1, y1), Finset.mem_product.mpr ⟨hx1, hy1⟩, hdiff⟩)
  let C : Finset (ZMod L) := S'.biUnion (fun x => (Finset.range k).image (fun t : ℕ => x + (t : ZMod L)))
  have hC_ne : C.Nonempty := by
    obtain ⟨x, hx⟩ := hS'_ne
    exact ⟨x + ((0 : ℕ) : ZMod L), Finset.mem_biUnion.mpr ⟨x, hx,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩⟩
  have hT'_notC : ∀ y ∈ T', y ∉ C := by
    intro y hy hyC
    obtain ⟨x, hx, hxt⟩ := Finset.mem_biUnion.mp hyC
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hxt
    exact hdisj' x hx y hy t (Finset.mem_range.mp ht) heq
  -- Find `u0 ∉ C` with `u0 - 1 ∈ C`!
  have hex_u0 : ∃ u0 : ZMod L, u0 ∉ C ∧ u0 - 1 ∈ C := by
    obtain ⟨c0, hc0⟩ := hC_ne
    obtain ⟨y0, hy0⟩ := hT'_ne
    have hy0_notC : y0 ∉ C := hT'_notC y0 hy0
    let R : Finset ℕ := (Finset.range L).filter (fun r : ℕ => c0 + (r : ZMod L) ∉ C)
    have hR_ne : R.Nonempty := by
      refine ⟨(y0 - c0).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩⟩
      rw [ZMod.natCast_zmod_val, add_sub_cancel]; exact hy0_notC
    let r0 := R.min' hR_ne
    have hr0_mem : r0 ∈ R := Finset.min'_mem R hR_ne
    have hr0_notC : c0 + (r0 : ZMod L) ∉ C := (Finset.mem_filter.mp hr0_mem).2
    have hr0_pos : 0 < r0 := by
      by_contra h0; have : r0 = 0 := by omega
      rw [this, Nat.cast_zero, add_zero] at hr0_notC; exact hr0_notC hc0
    have hprev_inC : c0 + ((r0 - 1 : ℕ) : ZMod L) ∈ C := by
      by_contra hnot
      have hm : r0 - 1 ∈ R := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hr0_mem).1; omega), hnot⟩
      exact absurd (Finset.min'_le R (r0 - 1) hm) (by omega)
    refine ⟨c0 + (r0 : ZMod L), hr0_notC, ?_⟩
    have heq : c0 + (r0 : ZMod L) - 1 = c0 + ((r0 - 1 : ℕ) : ZMod L) := by
      rw [Nat.cast_sub hr0_pos, Nat.cast_one]; ring
    rwa [heq]
  obtain ⟨u0, hu0_notC, hu0_prev⟩ := hex_u0
  -- Shift by `-u0` and lift to `ℕ` via `ZMod.val`!
  let S0 : Finset ℕ := S'.image (fun x => (x - u0).val)
  let T0 : Finset ℕ := T'.image (fun y => (y - u0).val)
  have hS0_card : S0.card = S.card := by
    rw [← hS'_card]; exact Finset.card_image_of_injective _ (fun x1 x2 h => by
      have := ZMod.val_injective L h; exact sub_left_inj.mp this)
  have hT0_card : T0.card = T.card := by
    rw [← hT'_card]; exact Finset.card_image_of_injective _ (fun y1 y2 h => by
      have := ZMod.val_injective L h; exact sub_left_inj.mp this)
  have hS0_ne : S0.Nonempty := hS'_ne.image _
  have hS0_le : ∀ x ∈ S0, x + k ≤ L := by
    intro x hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    by_contra hgt
    have hzlt : (z - u0).val < L := ZMod.val_lt _
    let t := L - (z - u0).val
    have ht_lt : t < k := by omega
    have hu0_in : u0 ∈ C := by
      refine Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht_lt, ?_⟩⟩
      have hcast : ((z - u0).val + t : ℕ) = L := by omega
      have h0 : (z - u0) + (t : ZMod L) = 0 := by
        rw [← ZMod.natCast_zmod_val (z - u0), ← Nat.cast_add, hcast, ZMod.natCast_self]
      linear_combination h0
    exact hu0_notC hu0_in
  have hT0_lt : ∀ y ∈ T0, y < L := by
    intro y hy; obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy; exact ZMod.val_lt _
  have hdisj0 : ∀ x ∈ S0, ∀ y ∈ T0, ¬ (x ≤ y ∧ y < x + k) := by
    intro x hx y hy ⟨hle, hlt⟩
    obtain ⟨zx, hzx, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨zy, hzy, rfl⟩ := Finset.mem_image.mp hy
    let t := (zy - u0).val - (zx - u0).val
    have ht_lt : t < k := by omega
    have heq : zx + (t : ZMod L) = zy := by
      have h1 : (zx - u0) + (t : ZMod L) = zy - u0 := by
        rw [← ZMod.natCast_zmod_val (zx - u0), ← ZMod.natCast_zmod_val (zy - u0), ← Nat.cast_add]
        congr 1; omega
      linear_combination h1
    exact hdisj' zx hzx zy hzy t ht_lt heq
  have hhit0 : ∃ x ∈ S0, x + k = L := by
    obtain ⟨z, hz, hzt⟩ := Finset.mem_biUnion.mp hu0_prev
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hzt
    have ht_lt : t < k := Finset.mem_range.mp ht
    have hle : (z - u0).val + k ≤ L := hS0_le _ (Finset.mem_image_of_mem _ hz)
    have hval_eq : (z - u0) + (t : ZMod L) = -(1 : ZMod L) := by linear_combination heq
    have hadd_eq : ((z - u0).val + t) % L = L - 1 := by
      have h1 : (((z - u0).val + t : ℕ) : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, hval_eq, Nat.cast_sub (by omega : 1 ≤ L),
          ZMod.natCast_self, zero_sub, Nat.cast_one]
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at h2
      exact h2
    have hmod_lt : (z - u0).val + t < L := by omega
    rw [Nat.mod_eq_of_lt hmod_lt] at hadd_eq
    exact ⟨(z - u0).val, Finset.mem_image_of_mem _ hz, by omega⟩
  have hS0_forb : ∀ x ∈ S0, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + t ∉ S0 := by
    intro x hx t ht1 ht2 hm
    obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z2, hz2, hz2eq⟩ := Finset.mem_image.mp hm
    have hle1 := hS0_le _ (Finset.mem_image_of_mem _ hz1)
    have hlt2 := ZMod.val_lt (z2 - u0)
    have hcast : z1 + (t : ZMod L) = z2 := by
      have h1 : (z1 - u0) + (t : ZMod L) = z2 - u0 := by
        rw [← ZMod.natCast_zmod_val (z1 - u0), ← ZMod.natCast_zmod_val (z2 - u0), ← Nat.cast_add]
        congr 1; omega
      linear_combination h1
    exact hS'_forb z1 hz1 t ht1 ht2 (hcast ▸ hz2)
  have hT0_forb : ∀ y ∈ T0, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + t ∉ T0 := by
    intro y hy t ht1 ht2 hm
    obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z2, hz2, hz2eq⟩ := Finset.mem_image.mp hm
    have hcast : z1 + (t : ZMod L) = z2 := by
      have h1 : (z1 - u0) + (t : ZMod L) = z2 - u0 := by
        rw [← ZMod.natCast_zmod_val (z1 - u0), ← ZMod.natCast_zmod_val (z2 - u0), ← Nat.cast_add]
        congr 1; omega
      linear_combination h1
    exact hT'_forb z1 hz1 t ht1 ht2 (hcast ▸ hz2)
  have hres := linear_h33 d k hd hk_lo L S0 T0 hS0_ne hS0_le hT0_lt hdisj0 hhit0 hS0_forb hT0_forb
  rwa [hS0_card, hT0_card] at hres

private lemma win5_bound (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool)
    (ha02 : (a0 && a2) = false) (ha13 : (a1 && a3) = false) (ha24 : (a2 && a4) = false)
    (hb02 : (b0 && b2) = false) (hb13 : (b1 && b3) = false) (hb24 : (b2 && b4) = false)
    (hc03 : (a0 && b3) = false) (hc14 : (a1 && b4) = false) (hd03 : (b0 && a3) = false) (hd14 : (b1 && a4) = false) :
    a0.toNat + a1.toNat + a2.toNat + a3.toNat + a4.toNat +
    b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat ≤ 4 := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
  simp_all

private lemma win6_bound (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Bool)
    (ha02 : (a0 && a2) = false) (ha13 : (a1 && a3) = false) (ha24 : (a2 && a4) = false) (ha35 : (a3 && a5) = false)
    (ha03 : (a0 && a3) = false) (ha14 : (a1 && a4) = false) (ha25 : (a2 && a5) = false)
    (hb02 : (b0 && b2) = false) (hb13 : (b1 && b3) = false) (hb24 : (b2 && b4) = false) (hb35 : (b3 && b5) = false)
    (hb03 : (b0 && b3) = false) (hb14 : (b1 && b4) = false) (hb25 : (b2 && b5) = false)
    (hc03 : (a0 && b3) = false) (hc14 : (a1 && b4) = false) (hc25 : (a2 && b5) = false)
    (hd03 : (b0 && a3) = false) (hd14 : (b1 && a4) = false) (hd25 : (b2 && a5) = false)
    (he04 : (a0 && b4) = false) (he15 : (a1 && b5) = false)
    (hf04 : (b0 && a4) = false) (hf15 : (b1 && a5) = false) :
    a0.toNat + a1.toNat + a2.toNat + a3.toNat + a4.toNat + a5.toNat +
    b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat ≤ 4 := by
  have hpair : ∀ x y : Bool, (x && y) = false → x.toNat + y.toNat ≤ 1 := by
    intro x y h; cases x <;> cases y <;> simp_all
  have := hpair a0 a2 ha02; have := hpair a1 a3 ha13; have := hpair a2 a4 ha24; have := hpair a3 a5 ha35
  have := hpair a0 a3 ha03; have := hpair a1 a4 ha14; have := hpair a2 a5 ha25
  have := hpair b0 b2 hb02; have := hpair b1 b3 hb13; have := hpair b2 b4 hb24; have := hpair b3 b5 hb35
  have := hpair b0 b3 hb03; have := hpair b1 b4 hb14; have := hpair b2 b5 hb25
  have := hpair a0 b3 hc03; have := hpair a1 b4 hc14; have := hpair a2 b5 hc25
  have := hpair b0 a3 hd03; have := hpair b1 a4 hd14; have := hpair b2 a5 hd25
  have := hpair a0 b4 he04; have := hpair a1 b5 he15
  have := hpair b0 a4 hf04; have := hpair b1 a5 hf15
  omega

private lemma sum_indicator_shift {L : ℕ} [NeZero L] (A : Finset (ZMod L)) (k : ZMod L) :
    (∑ x : ZMod L, (decide (x + k ∈ A)).toNat) = A.card := by
  have h1 : (∑ x : ZMod L, (decide (x + k ∈ A)).toNat) =
      (Finset.univ.filter (fun x : ZMod L => x + k ∈ A)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x + k ∈ A <;> simp [h]
  rw [h1]
  refine Finset.card_bij (fun x _ => x + k)
    (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun x1 _ x2 _ heq => add_right_cancel heq)
    (fun y hy => ⟨y - k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩, by ring⟩)

private lemma two_path_d1 {L : ℕ} [NeZero L] (S T : Finset (ZMod L))
    (hSf : ∀ x ∈ S, x + (2 : ZMod L) ∉ S)
    (hTf : ∀ y ∈ T, y + (2 : ZMod L) ∉ T)
    (h3 : (3 : ZMod L) ∉ (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2))
    (hm3 : (-(3 : ZMod L)) ∉ (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)) :
    5 * (S.card + T.card) ≤ 4 * L := by
  have hcross1 : ∀ x : ZMod L, x ∈ S → x + 3 ∉ T := by
    intro x hx hy
    exact hm3 (Finset.mem_image.mpr ⟨(x, x + 3), Finset.mem_product.mpr ⟨hx, hy⟩, by ring⟩)
  have hcross2 : ∀ x : ZMod L, x ∈ T → x + 3 ∉ S := by
    intro x hx hy
    exact h3 (Finset.mem_image.mpr ⟨(x + 3, x), Finset.mem_product.mpr ⟨hy, hx⟩, by ring⟩)
  have hpt : ∀ x : ZMod L,
      (decide (x + 0 ∈ S)).toNat + (decide (x + 1 ∈ S)).toNat + (decide (x + 2 ∈ S)).toNat +
      (decide (x + 3 ∈ S)).toNat + (decide (x + 4 ∈ S)).toNat +
      (decide (x + 0 ∈ T)).toNat + (decide (x + 1 ∈ T)).toNat + (decide (x + 2 ∈ T)).toNat +
      (decide (x + 3 ∈ T)).toNat + (decide (x + 4 ∈ T)).toNat ≤ 4 := by
    intro x
    have hnot : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P → ¬ Q) → (decide P && decide Q) = false := by
      intro P Q _ _ h; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      exact h hP hQ
    refine win5_bound
      (decide (x + 0 ∈ S)) (decide (x + 1 ∈ S)) (decide (x + 2 ∈ S)) (decide (x + 3 ∈ S)) (decide (x + 4 ∈ S))
      (decide (x + 0 ∈ T)) (decide (x + 1 ∈ T)) (decide (x + 2 ∈ T)) (decide (x + 3 ∈ T)) (decide (x + 4 ∈ T))
      (hnot _ _ (fun h1 h2 => hSf _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hSf _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hSf _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hTf _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hTf _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hTf _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hcross1 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hcross1 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hcross2 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hcross2 _ h1 (by convert h2 using 1; ring)))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod L))) (fun x _ => hpt x)
  simp only [Finset.sum_add_distrib, sum_indicator_shift, Finset.sum_const, Finset.card_univ,
    ZMod.card, smul_eq_mul] at hsum
  omega

private lemma two_path_d2 {L : ℕ} [NeZero L] (S T : Finset (ZMod L))
    (hSf2 : ∀ x ∈ S, x + (2 : ZMod L) ∉ S) (hSf3 : ∀ x ∈ S, x + (3 : ZMod L) ∉ S)
    (hTf2 : ∀ y ∈ T, y + (2 : ZMod L) ∉ T) (hTf3 : ∀ y ∈ T, y + (3 : ZMod L) ∉ T)
    (h3 : (3 : ZMod L) ∉ (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2))
    (h4 : (4 : ZMod L) ∉ (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2))
    (hm3 : (-(3 : ZMod L)) ∉ (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2))
    (hm4 : (-(4 : ZMod L)) ∉ (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)) :
    3 * (S.card + T.card) ≤ 2 * L := by
  have hc1_3 : ∀ x : ZMod L, x ∈ S → x + 3 ∉ T := fun x hx hy =>
    hm3 (Finset.mem_image.mpr ⟨(x, x + 3), Finset.mem_product.mpr ⟨hx, hy⟩, by ring⟩)
  have hc2_3 : ∀ x : ZMod L, x ∈ T → x + 3 ∉ S := fun x hx hy =>
    h3 (Finset.mem_image.mpr ⟨(x + 3, x), Finset.mem_product.mpr ⟨hy, hx⟩, by ring⟩)
  have hc1_4 : ∀ x : ZMod L, x ∈ S → x + 4 ∉ T := fun x hx hy =>
    hm4 (Finset.mem_image.mpr ⟨(x, x + 4), Finset.mem_product.mpr ⟨hx, hy⟩, by ring⟩)
  have hc2_4 : ∀ x : ZMod L, x ∈ T → x + 4 ∉ S := fun x hx hy =>
    h4 (Finset.mem_image.mpr ⟨(x + 4, x), Finset.mem_product.mpr ⟨hy, hx⟩, by ring⟩)
  have hpt : ∀ x : ZMod L,
      (decide (x + 0 ∈ S)).toNat + (decide (x + 1 ∈ S)).toNat + (decide (x + 2 ∈ S)).toNat +
      (decide (x + 3 ∈ S)).toNat + (decide (x + 4 ∈ S)).toNat + (decide (x + 5 ∈ S)).toNat +
      (decide (x + 0 ∈ T)).toNat + (decide (x + 1 ∈ T)).toNat + (decide (x + 2 ∈ T)).toNat +
      (decide (x + 3 ∈ T)).toNat + (decide (x + 4 ∈ T)).toNat + (decide (x + 5 ∈ T)).toNat ≤ 4 := by
    intro x
    have hnot : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P → ¬ Q) → (decide P && decide Q) = false := by
      intro P Q _ _ h; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      exact h hP hQ
    refine win6_bound
      (decide (x + 0 ∈ S)) (decide (x + 1 ∈ S)) (decide (x + 2 ∈ S)) (decide (x + 3 ∈ S)) (decide (x + 4 ∈ S)) (decide (x + 5 ∈ S))
      (decide (x + 0 ∈ T)) (decide (x + 1 ∈ T)) (decide (x + 2 ∈ T)) (decide (x + 3 ∈ T)) (decide (x + 4 ∈ T)) (decide (x + 5 ∈ T))
      (hnot _ _ (fun h1 h2 => hSf2 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hSf2 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hSf2 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hSf2 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hSf3 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hSf3 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hSf3 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hTf2 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hTf2 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hTf2 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hTf2 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hTf3 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hTf3 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hTf3 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hc1_3 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hc1_3 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hc1_3 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hc2_3 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hc2_3 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hc2_3 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hc1_4 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hc1_4 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hc2_4 _ h1 (by convert h2 using 1; ring)))
      (hnot _ _ (fun h1 h2 => hc2_4 _ h1 (by convert h2 using 1; ring)))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod L))) (fun x _ => hpt x)
  simp only [Finset.sum_add_distrib, sum_indicator_shift, Finset.sum_const, Finset.card_univ,
    ZMod.card, smul_eq_mul] at hsum
  omega

/-! ### Part 2: Theorem H3-1 (Equal-Length `d1 = d2 = 1` Diagonal Cross-Cycle Bound) -/

private lemma cycle_of_alt_fe {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (u v : Fin k → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (hdisj : ∀ i j : Fin k, u i ≠ v j)
    (h1 : ∀ i : Fin k, G.Adj (u i) (v i))
    (h2 : ∀ i : Fin k, G.Adj (v i) (u ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (2 * k) ⊑ G := by
  haveI : NeZero (2 * k) := ⟨by omega⟩
  let f : Fin (2 * k) → V := fun t =>
    if t.val % 2 = 0 then u ⟨t.val / 2, by omega⟩ else v ⟨t.val / 2, by omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · rw [if_pos ha, if_pos hb] at hab
      have := Fin.mk.inj (hu hab); exact Fin.ext (by omega)
    · rw [if_pos ha, if_neg hb] at hab; exact absurd hab (hdisj _ _)
    · rw [if_neg ha, if_pos hb] at hab; exact absurd hab.symm (hdisj _ _)
    · rw [if_neg ha, if_neg hb] at hab
      have := Fin.mk.inj (hv hab); exact Fin.ext (by omega)
  have hadj_succ : ∀ t : Fin (2 * k),
      G.Adj (f t) (f ⟨(t.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
    intro t
    dsimp only [f]
    by_cases ht : t.val % 2 = 0
    · have hlt : t.val + 1 < 2 * k := by omega
      have hmod : (t.val + 1) % (2 * k) = t.val + 1 := Nat.mod_eq_of_lt hlt
      have hodd : (t.val + 1) % (2 * k) % 2 ≠ 0 := by omega
      rw [if_pos ht, if_neg hodd]
      have hdiv : (t.val + 1) % (2 * k) / 2 = t.val / 2 := by omega
      simpa [hdiv] using h1 ⟨t.val / 2, by omega⟩
    · have ht_lt := t.isLt
      have hev : (t.val + 1) % (2 * k) % 2 = 0 := by
        by_cases hlast : t.val + 1 = 2 * k
        · rw [hlast, Nat.mod_self]
        · have hm1 : (t.val + 1) % (2 * k) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1]; omega
      rw [if_neg ht, if_pos hev]
      have hdiv : (t.val + 1) % (2 * k) / 2 = (t.val / 2 + 1) % k := by
        by_cases hlast : t.val + 1 = 2 * k
        · rw [hlast, Nat.mod_self]; have : t.val / 2 + 1 = k := by omega
          rw [this, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      simpa [hdiv] using h2 ⟨t.val / 2, by omega⟩
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hab
  rw [SimpleGraph.cycleGraph_adj'] at hab
  rcases hab with h | h
  · have ha : a = ⟨(b.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
      have hsub : (a - b).val = 1 := h
      rw [Fin.val_sub] at hsub
      have ha_lt := a.isLt; have hb_lt := b.isLt
      by_cases hle : b.val ≤ a.val
      · have hmod : (2 * k - b.val + a.val) % (2 * k) = a.val - b.val := by
          rw [show 2 * k - b.val + a.val = (a.val - b.val) + 2 * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hsub
        have hbmod : (b.val + 1) % (2 * k) = b.val + 1 := Nat.mod_eq_of_lt (by omega)
        exact Fin.ext (by dsimp only; omega)
      · have hmod : (2 * k - b.val + a.val) % (2 * k) = 2 * k - b.val + a.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hsub
        have hbmod : (b.val + 1) % (2 * k) = 0 := by
          have : b.val + 1 = 2 * k := by omega
          rw [this, Nat.mod_self]
        exact Fin.ext (by dsimp only; omega)
    rw [ha]; exact (hadj_succ b).symm
  · have hb : b = ⟨(a.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
      have hsub : (b - a).val = 1 := h
      rw [Fin.val_sub] at hsub
      have ha_lt := a.isLt; have hb_lt := b.isLt
      by_cases hle : a.val ≤ b.val
      · have hmod : (2 * k - a.val + b.val) % (2 * k) = b.val - a.val := by
          rw [show 2 * k - a.val + b.val = (b.val - a.val) + 2 * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hsub
        have hamod : (a.val + 1) % (2 * k) = a.val + 1 := Nat.mod_eq_of_lt (by omega)
        exact Fin.ext (by dsimp only; omega)
      · have hmod : (2 * k - a.val + b.val) % (2 * k) = 2 * k - a.val + b.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hsub
        have hamod : (a.val + 1) % (2 * k) = 0 := by
          have : a.val + 1 = 2 * k := by omega
          rw [this, Nat.mod_self]
        exact Fin.ext (by dsimp only; omega)
    rw [hb]; exact hadj_succ a

-- Helper: on `C_{2L}` (`L = m + 1 >= 7`), two disjoint cycles and no `C_{2m}` forbid
-- any edge in `D_{s±2}` when `|D_s| >= 2`, and symmetrically on `t = x - y`.
private lemma two_edge_forb_s {m : ℕ} (hm : 6 ≤ m)
    (G : SimpleGraph (Fin ((m + 1) + (m + 1)) ⊕ Fin ((m + 1) + (m + 1))))
    (hC1a : ∀ i : Fin (m + 1), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hC1b : ∀ i : Fin (m + 1), G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % (m + 1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + 1); omega⟩))
    (hC2a : ∀ i : Fin (m + 1), G.Adj (Sum.inl ⟨(m + 1) + i.val, by omega⟩) (Sum.inr ⟨(m + 1) + i.val, by omega⟩))
    (hC2b : ∀ i : Fin (m + 1), G.Adj (Sum.inr ⟨(m + 1) + i.val, by omega⟩)
      (Sum.inl ⟨(m + 1) + (i.val + 1) % (m + 1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + 1); omega⟩))
    (hno2m : ¬ (cycleGraph (2 * m) ⊑ G)) :
    letI : NeZero (m + 1) := ⟨by omega⟩
    let L := m + 1
    ∀ (x1 y1 x2 y2 : ZMod L),
      G.Adj (Sum.inl ⟨L + x1.val, by have := ZMod.val_lt x1; omega⟩)
            (Sum.inr ⟨y1.val, by have := ZMod.val_lt y1; omega⟩) →
      G.Adj (Sum.inl ⟨L + x2.val, by have := ZMod.val_lt x2; omega⟩)
            (Sum.inr ⟨y2.val, by have := ZMod.val_lt y2; omega⟩) →
      (x2 + y2) - (x1 + y1) = -(2 : ZMod L) →
      x2 = x1 - 1 ∧ y2 = y1 - 1 := by
  letI : NeZero (m + 1) := ⟨by omega⟩
  intro L x1 y1 x2 y2 he1 he2 hsum
  let a := (x2 - x1).val
  let b := (y2 - y1).val
  have ha_lt : a < L := ZMod.val_lt _
  have hb_lt : b < L := ZMod.val_lt _
  have hab_mod : (a + b) % L = L - 2 := by
    have h1 : ((a + b : ℕ) : ZMod L) = ((L - 2 : ℕ) : ZMod L) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        Nat.cast_sub (by omega : 2 ≤ L), ZMod.natCast_self, zero_sub, Nat.cast_ofNat]
      linear_combination hsum
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by dsimp only [L]; omega)] at h2
    exact h2
  have hab_cases : a + b = L - 2 ∨ (a = L - 1 ∧ b = L - 1) := by
    by_cases hlt : a + b < L
    · rw [Nat.mod_eq_of_lt hlt] at hab_mod; exact Or.inl hab_mod
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hab_mod
      exact Or.inr ⟨by omega, by omega⟩
  rcases hab_cases with hcyc | ⟨ha_eq, hb_eq⟩
  · -- Construct an explicit `C_{2m}`!
    exfalso; apply hno2m
    by_cases ha0 : a = 0
    · -- `x2 = x1`, `b = L - 2 = m - 1`: single vertex `u_{x1}` attaches to `y_{y1}` and `y_{y1 + m - 1}` on `C1`!
      have hx21 : x2 = x1 := sub_eq_zero.mp (ZMod.val_injective L (by
        change (x2 - x1).val = (0 : ZMod L).val; rw [ZMod.val_zero]; exact ha0))
      subst x2
      let u : Fin m → Fin (L + L) ⊕ Fin (L + L) := fun i =>
        if i.val = 0 then Sum.inl ⟨L + x1.val, by have := ZMod.val_lt x1; omega⟩
        else Sum.inl ⟨(y1.val + i.val) % L, by have := Nat.mod_lt (y1.val + i.val) (by omega : 0 < L); omega⟩
      let v : Fin m → Fin (L + L) ⊕ Fin (L + L) := fun i =>
        Sum.inr ⟨(y1.val + i.val) % L, by have := Nat.mod_lt (y1.val + i.val) (by omega : 0 < L); omega⟩
      have hu : Function.Injective u := by
        intro i j hij; dsimp only [u] at hij
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · exact Fin.ext (by omega)
        · rw [if_pos hi, if_neg hj] at hij
          have := Fin.mk.inj (Sum.inl.inj hij)
          have := Nat.mod_lt (y1.val + j.val) (by omega : 0 < L); omega
        · rw [if_neg hi, if_pos hj] at hij
          have := Fin.mk.inj (Sum.inl.inj hij)
          have := Nat.mod_lt (y1.val + i.val) (by omega : 0 < L); omega
        · rw [if_neg hi, if_neg hj] at hij
          have h1 := Fin.mk.inj (Sum.inl.inj hij)
          have h2 : (y1.val + i.val) % L = (y1.val + j.val) % L := h1
          have hi_lt := i.isLt; have hj_lt := j.isLt
          have h3 : ((y1.val + i.val : ℕ) : ZMod L) = ((y1.val + j.val : ℕ) : ZMod L) := by
            apply ZMod.val_injective; rwa [ZMod.val_natCast, ZMod.val_natCast]
          have h4 : (i.val : ZMod L) = (j.val : ZMod L) := by
            push_cast at h3; exact add_left_cancel h3
          have h5 := congrArg ZMod.val h4
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h5
          exact Fin.ext h5
      have hv : Function.Injective v := by
        intro i j hij; dsimp only [v] at hij
        have h1 := Fin.mk.inj (Sum.inr.inj hij)
        have h3 : ((y1.val + i.val : ℕ) : ZMod L) = ((y1.val + j.val : ℕ) : ZMod L) := by
          apply ZMod.val_injective; rwa [ZMod.val_natCast, ZMod.val_natCast]
        have h4 : (i.val : ZMod L) = (j.val : ZMod L) := by push_cast at h3; exact add_left_cancel h3
        have h5 := congrArg ZMod.val h4
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h5
        exact Fin.ext h5
      have hdisj : ∀ i j : Fin m, u i ≠ v j := by
        intro i j; dsimp only [u, v]; split_ifs <;> simp
      have h1 : ∀ i : Fin m, G.Adj (u i) (v i) := by
        intro i; dsimp only [u, v]
        by_cases hi : i.val = 0
        · rw [if_pos hi]
          have hf1 : (⟨(y1.val + i.val) % L, by have := Nat.mod_lt (y1.val + i.val) (by omega : 0 < L); omega⟩ : Fin (L + L)) =
              ⟨y1.val, by have := ZMod.val_lt y1; omega⟩ :=
            Fin.ext (by dsimp only; rw [hi, add_zero, Nat.mod_eq_of_lt (ZMod.val_lt y1)])
          rw [hf1]; exact he1
        · rw [if_neg hi]
          exact hC1a ⟨(y1.val + i.val) % L, Nat.mod_lt _ (by omega)⟩
      have h2 : ∀ i : Fin m, G.Adj (v i) (u ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
        intro i; dsimp only [u, v]
        by_cases hlast : i.val + 1 = m
        · have hmod0 : (i.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
          rw [if_pos hmod0]
          have hy2_val : (y1.val + i.val) % L = y2.val := by
            have h1 : ((y1.val + i.val : ℕ) : ZMod L) = y2 := by
              have hb' : i.val = b := by omega
              rw [hb', Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
            have h2 := congrArg ZMod.val h1
            rwa [ZMod.val_natCast] at h2
          have hf1 : (⟨(y1.val + i.val) % L, by have := Nat.mod_lt (y1.val + i.val) (by omega : 0 < L); omega⟩ : Fin (L + L)) =
              ⟨y2.val, by have := ZMod.val_lt y2; omega⟩ := Fin.ext (by dsimp only; exact hy2_val)
          rw [hf1]; exact he2.symm
        · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [if_neg (by omega)]
          have hstep := hC1b ⟨(y1.val + i.val) % L, Nat.mod_lt _ (by omega)⟩
          have hf1 : (⟨((y1.val + i.val) % L + 1) % L, by have := Nat.mod_lt ((y1.val + i.val) % L + 1) (by omega : 0 < L); omega⟩ : Fin (L + L)) =
              ⟨(y1.val + (i.val + 1) % m) % L, by have := Nat.mod_lt (y1.val + (i.val + 1) % m) (by omega : 0 < L); omega⟩ :=
            Fin.ext (by dsimp only; rw [hmod, Nat.mod_add_mod, add_assoc])
          rwa [hf1] at hstep
      exact cycle_of_alt_fe (by omega) u v hu hv hdisj h1 h2
    · by_cases hb0 : b = 0
      · -- `y2 = y1`, `a = L - 2 = m - 1`: single vertex `y_{y1}` attaches to `u_{x1}` and `u_{x1 + m - 1}` on `C2`!
        have hy21 : y2 = y1 := sub_eq_zero.mp (ZMod.val_injective L (by
          change (y2 - y1).val = (0 : ZMod L).val; rw [ZMod.val_zero]; exact hb0))
        subst y2
        let u : Fin m → Fin (L + L) ⊕ Fin (L + L) := fun i =>
          Sum.inl ⟨L + (x1.val + i.val) % L, by have := Nat.mod_lt (x1.val + i.val) (by omega : 0 < L); omega⟩
        let v : Fin m → Fin (L + L) ⊕ Fin (L + L) := fun i =>
          if i.val = m - 1 then Sum.inr ⟨y1.val, by have := ZMod.val_lt y1; omega⟩
          else Sum.inr ⟨L + (x1.val + i.val) % L, by have := Nat.mod_lt (x1.val + i.val) (by omega : 0 < L); omega⟩
        have hu : Function.Injective u := by
          intro i j hij; dsimp only [u] at hij
          have h1 := Fin.mk.inj (Sum.inl.inj hij)
          have h2 : (x1.val + i.val) % L = (x1.val + j.val) % L := by omega
          have h3 : ((x1.val + i.val : ℕ) : ZMod L) = ((x1.val + j.val : ℕ) : ZMod L) := by
            apply ZMod.val_injective; rwa [ZMod.val_natCast, ZMod.val_natCast]
          have h4 : (i.val : ZMod L) = (j.val : ZMod L) := by push_cast at h3; exact add_left_cancel h3
          have h5 := congrArg ZMod.val h4
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h5
          exact Fin.ext h5
        have hv : Function.Injective v := by
          intro i j hij; dsimp only [v] at hij
          by_cases hi : i.val = m - 1 <;> by_cases hj : j.val = m - 1
          · exact Fin.ext (by omega)
          · rw [if_pos hi, if_neg hj] at hij
            have := Fin.mk.inj (Sum.inr.inj hij); have := ZMod.val_lt y1; omega
          · rw [if_neg hi, if_pos hj] at hij
            have := Fin.mk.inj (Sum.inr.inj hij); have := ZMod.val_lt y1; omega
          · rw [if_neg hi, if_neg hj] at hij
            have h1 := Fin.mk.inj (Sum.inr.inj hij)
            have h2 : (x1.val + i.val) % L = (x1.val + j.val) % L := by omega
            have h3 : ((x1.val + i.val : ℕ) : ZMod L) = ((x1.val + j.val : ℕ) : ZMod L) := by
              apply ZMod.val_injective; rwa [ZMod.val_natCast, ZMod.val_natCast]
            have h4 : (i.val : ZMod L) = (j.val : ZMod L) := by push_cast at h3; exact add_left_cancel h3
            have h5 := congrArg ZMod.val h4
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h5
            exact Fin.ext h5
        have hdisj : ∀ i j : Fin m, u i ≠ v j := by intro i j; dsimp only [u, v]; split_ifs <;> simp
        have h1 : ∀ i : Fin m, G.Adj (u i) (v i) := by
          intro i; dsimp only [u, v]
          by_cases hi : i.val = m - 1
          · rw [if_pos hi]
            have hx2_val : (x1.val + i.val) % L = x2.val := by
              have h1 : ((x1.val + i.val : ℕ) : ZMod L) = x2 := by
                have ha' : i.val = a := by omega
                rw [ha', Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
              have h2 := congrArg ZMod.val h1; rwa [ZMod.val_natCast] at h2
            simpa [hx2_val] using he2
          · rw [if_neg hi]; exact hC2a ⟨(x1.val + i.val) % L, Nat.mod_lt _ (by omega)⟩
        have h2 : ∀ i : Fin m, G.Adj (v i) (u ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
          intro i; dsimp only [u, v]
          by_cases hi : i.val = m - 1
          · rw [if_pos hi]
            have hmod0 : (i.val + 1) % m = 0 := by
              have : i.val + 1 = m := by omega
              rw [this, Nat.mod_self]
            simpa [hmod0, Nat.mod_eq_of_lt (ZMod.val_lt x1)] using he1.symm
          · rw [if_neg hi]
            have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hstep := hC2b ⟨(x1.val + i.val) % L, Nat.mod_lt _ (by omega)⟩
            have hf1 : (⟨L + ((x1.val + i.val) % L + 1) % L, by have := Nat.mod_lt ((x1.val + i.val) % L + 1) (by omega : 0 < L); omega⟩ : Fin (L + L)) =
                ⟨L + (x1.val + (i.val + 1) % m) % L, by have := Nat.mod_lt (x1.val + (i.val + 1) % m) (by omega : 0 < L); omega⟩ :=
              Fin.ext (by dsimp only; congr 1; rw [hmod, Nat.mod_add_mod, add_assoc])
            rwa [hf1] at hstep
        exact cycle_of_alt_fe (by omega) u v hu hv hdisj h1 h2
      · -- General case `a >= 1`, `b >= 1`, `a + b = L - 2 = m - 1`!
        -- `u_0..u_a` on `C2` (`x1..x1+a=x2`), `v_0..v_{a-1}` on `C2` (`x1..x1+a-1`),
        -- `v_a` = `y_{y2}` (`y1+b`), then walk BACKWARD on `C1`: `y_{y1+b} - x_{y1+b} - y_{y1+b-1} - ... - y_{y1}` -> `u_0`!
        -- Wait: walk FORWARD on `C1` from `y_{y1}` to `y_{y2}` (`b` steps) and BACKWARD on `C2`?
        -- Even cleaner: walk FORWARD on `C2` (`a` steps: `u_0 - v_0 - u_1 - ... - v_{a-1} - u_a`),
        -- jump `u_a -> y_{y2}` (`he2`), wait we need to go `y_{y2} -> ... -> y_{y1}` (which is BACKWARD on `C1`!
        -- Backward on `C1`: `y_j -> x_j -> y_{j-1}` via `(hC1a j).symm` and `(hC1b (j-1)).symm`!!).
        -- Check indices for `i : Fin m`:
        --   `i ≤ a`: `u i = inl (L + (x1 + i) % L)`
        --   `i > a` (`a + 1 ≤ i ≤ m - 1 = a + b`, let `r = i - (a + 1) ∈ [0, b - 1]`):
        --     `u i = inl ((y2 - r) % L)` (which for `r = 0` is `x_{y2}`, for `r = b - 1` is `x_{y1 + 1}`!)
        --   `i < a`: `v i = inr (L + (x1 + i) % L)`
        --   `i ≥ a` (`a ≤ i ≤ a + b = m - 1`, let `r = i - a ∈ [0, b]`):
        --     `v i = inr ((y2 - r) % L)` (for `r = 0` is `y_{y2}`, for `r = b` is `y_{y1}`!)
        -- Check ALL edges `u i - v i` and `v i - u (i + 1)`:
        --   `i < a`: `u i = u_{x1+i} ~ v_{x1+i} = v i` (`hC2a`), `v i = v_{x1+i} ~ u_{x1+i+1} = u (i+1)` (`hC2b`)!
        --   `i = a`: `u a = u_{x2} ~ y_{y2} = v a` (`he2`), `v a = y_{y2} ~ x_{y2} = u (a+1)` (`hC1a.symm`)!
        --   `a < i < m`: `r = i - a ∈ [1, b]`: `u i = x_{y2-(r-1)} ~ y_{y2-r} = v i` (`hC1b.symm` since `(y2-r)+1 = y2-(r-1)`!),
        --     and if `i < m - 1`: `v i = y_{y2-r} ~ x_{y2-r} = u (i+1)` (`hC1a.symm`)!
        --     and if `i = m - 1` (`r = b`): `v (m-1) = y_{y1} ~ u_{x1} = u 0` (`he1.symm`)!!
        -- EVERY SINGLE EDGE MATCHES!!
        have hy2_sub : ∀ r : ℕ, r ≤ b → ((y2 - (r : ZMod L)).val) = (y1.val + (b - r)) % L := by
          intro r hr
          have h1 : y2 - (r : ZMod L) = ((y1.val + (b - r) : ℕ) : ZMod L) := by
            rw [Nat.cast_add, Nat.cast_sub hr, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
          rw [h1, ZMod.val_natCast]
        let u : Fin m → Fin (L + L) ⊕ Fin (L + L) := fun i =>
          if i.val ≤ a then
            Sum.inl ⟨L + (x1.val + i.val) % L, by have := Nat.mod_lt (x1.val + i.val) (by omega : 0 < L); omega⟩
          else
            Sum.inl ⟨(y1.val + (m - i.val)) % L, by have := Nat.mod_lt (y1.val + (m - i.val)) (by omega : 0 < L); omega⟩
        let v : Fin m → Fin (L + L) ⊕ Fin (L + L) := fun i =>
          if i.val < a then
            Sum.inr ⟨L + (x1.val + i.val) % L, by have := Nat.mod_lt (x1.val + i.val) (by omega : 0 < L); omega⟩
          else
            Sum.inr ⟨(y1.val + (m - 1 - i.val)) % L, by have := Nat.mod_lt (y1.val + (m - 1 - i.val)) (by omega : 0 < L); omega⟩
        have hmod_inj : ∀ base p q : ℕ, p < L → q < L → (base + p) % L = (base + q) % L → p = q := by
          intro base p q hp hq heq
          have h1 : ((base + p : ℕ) : ZMod L) = ((base + q : ℕ) : ZMod L) := by
            apply ZMod.val_injective; rwa [ZMod.val_natCast, ZMod.val_natCast]
          have h2 : (p : ZMod L) = (q : ZMod L) := by push_cast at h1; exact add_left_cancel h1
          have h3 := congrArg ZMod.val h2
          rwa [ZMod.val_natCast_of_lt hp, ZMod.val_natCast_of_lt hq] at h3
        have hu : Function.Injective u := by
          intro i j hij; dsimp only [u] at hij
          by_cases hi : i.val ≤ a <;> by_cases hj : j.val ≤ a
          · rw [if_pos hi, if_pos hj] at hij
            have h1 := Fin.mk.inj (Sum.inl.inj hij)
            exact Fin.ext (hmod_inj x1.val i.val j.val (by omega) (by omega) (by omega))
          · rw [if_pos hi, if_neg hj] at hij
            have := Fin.mk.inj (Sum.inl.inj hij)
            have := Nat.mod_lt (y1.val + (m - j.val)) (by omega : 0 < L); omega
          · rw [if_neg hi, if_pos hj] at hij
            have := Fin.mk.inj (Sum.inl.inj hij)
            have := Nat.mod_lt (y1.val + (m - i.val)) (by omega : 0 < L); omega
          · rw [if_neg hi, if_neg hj] at hij
            have h1 := Fin.mk.inj (Sum.inl.inj hij)
            have h2 := hmod_inj y1.val (m - i.val) (m - j.val) (by omega) (by omega) h1
            exact Fin.ext (by omega)
        have hv : Function.Injective v := by
          intro i j hij; dsimp only [v] at hij
          by_cases hi : i.val < a <;> by_cases hj : j.val < a
          · rw [if_pos hi, if_pos hj] at hij
            have h1 := Fin.mk.inj (Sum.inr.inj hij)
            exact Fin.ext (hmod_inj x1.val i.val j.val (by omega) (by omega) (by omega))
          · rw [if_pos hi, if_neg hj] at hij
            have := Fin.mk.inj (Sum.inr.inj hij)
            have := Nat.mod_lt (y1.val + (m - 1 - j.val)) (by omega : 0 < L); omega
          · rw [if_neg hi, if_pos hj] at hij
            have := Fin.mk.inj (Sum.inr.inj hij)
            have := Nat.mod_lt (y1.val + (m - 1 - i.val)) (by omega : 0 < L); omega
          · rw [if_neg hi, if_neg hj] at hij
            have h1 := Fin.mk.inj (Sum.inr.inj hij)
            have h2 := hmod_inj y1.val (m - 1 - i.val) (m - 1 - j.val) (by omega) (by omega) h1
            exact Fin.ext (by omega)
        have hdisj : ∀ i j : Fin m, u i ≠ v j := by intro i j; dsimp only [u, v]; split_ifs <;> simp
        have h1 : ∀ i : Fin m, G.Adj (u i) (v i) := by
          intro i; dsimp only [u, v]
          by_cases hlt : i.val < a
          · rw [if_pos (by omega), if_pos hlt]
            exact hC2a ⟨(x1.val + i.val) % L, Nat.mod_lt _ (by omega)⟩
          · by_cases heqa : i.val = a
            · rw [if_pos (by omega), if_neg hlt]
              have hx2v : (x1.val + i.val) % L = x2.val := by
                have h1 : ((x1.val + i.val : ℕ) : ZMod L) = x2 := by
                  rw [heqa, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
                have h2 := congrArg ZMod.val h1; rwa [ZMod.val_natCast] at h2
              have hy2v : (y1.val + (m - 1 - i.val)) % L = y2.val := by
                have h1 : ((y1.val + (m - 1 - i.val) : ℕ) : ZMod L) = y2 := by
                  have : m - 1 - i.val = b := by omega
                  rw [this, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
                have h2 := congrArg ZMod.val h1; rwa [ZMod.val_natCast] at h2
              simpa [hx2v, hy2v] using he2
            · rw [if_neg (by omega), if_neg hlt]
              have hstep := (hC1b ⟨(y1.val + (m - 1 - i.val)) % L, Nat.mod_lt _ (by omega)⟩).symm
              have hf1 : (⟨((y1.val + (m - 1 - i.val)) % L + 1) % L, by have := Nat.mod_lt ((y1.val + (m - 1 - i.val)) % L + 1) (by omega : 0 < L); omega⟩ : Fin (L + L)) =
                  ⟨(y1.val + (m - i.val)) % L, by have := Nat.mod_lt (y1.val + (m - i.val)) (by omega : 0 < L); omega⟩ :=
                Fin.ext (by dsimp only; rw [Nat.mod_add_mod, add_assoc]; congr 1; congr 1; omega)
              rwa [hf1] at hstep
        have h2 : ∀ i : Fin m, G.Adj (v i) (u ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
          intro i; dsimp only [u, v]
          by_cases hlt : i.val < a
          · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [if_pos hlt, if_pos (by omega)]
            have hstep := hC2b ⟨(x1.val + i.val) % L, Nat.mod_lt _ (by omega)⟩
            have hf1 : (⟨L + ((x1.val + i.val) % L + 1) % L, by have := Nat.mod_lt ((x1.val + i.val) % L + 1) (by omega : 0 < L); omega⟩ : Fin (L + L)) =
                ⟨L + (x1.val + (i.val + 1) % m) % L, by have := Nat.mod_lt (x1.val + (i.val + 1) % m) (by omega : 0 < L); omega⟩ :=
              Fin.ext (by dsimp only; congr 1; rw [hmod, Nat.mod_add_mod, add_assoc])
            rwa [hf1] at hstep
          · by_cases hlast : i.val + 1 = m
            · have hmod0 : (i.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
              rw [if_neg hlt, if_pos (by omega)]
              have hz : m - 1 - i.val = 0 := by omega
              simpa [hmod0, hz, Nat.mod_eq_of_lt (ZMod.val_lt x1), Nat.mod_eq_of_lt (ZMod.val_lt y1)] using he1.symm
            · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              rw [if_neg hlt, if_neg (by omega)]
              have hidx : m - (i.val + 1) % m = m - 1 - i.val := by rw [hmod]; omega
              simpa [hidx] using (hC1a ⟨(y1.val + (m - 1 - i.val)) % L, Nat.mod_lt _ (by omega)⟩).symm
        exact cycle_of_alt_fe (by omega) u v hu hv hdisj h1 h2
  · -- `a = L - 1` and `b = L - 1` => `x2 = x1 - 1` and `y2 = y1 - 1`!
    constructor
    · have ha_eq' : (x2 - x1).val = L - 1 := ha_eq
      have h1 : x2 - x1 = -(1 : ZMod L) := by
        rw [← ZMod.natCast_zmod_val (x2 - x1), ha_eq', Nat.cast_sub (by omega : 1 ≤ L),
          ZMod.natCast_self, zero_sub, Nat.cast_one]
      linear_combination h1
    · have hb_eq' : (y2 - y1).val = L - 1 := hb_eq
      have h2 : y2 - y1 = -(1 : ZMod L) := by
        rw [← ZMod.natCast_zmod_val (y2 - y1), hb_eq', Nat.cast_sub (by omega : 1 ≤ L),
          ZMod.natCast_self, zero_sub, Nat.cast_one]
      linear_combination h2

private lemma two_edge_forb_t {m : ℕ} (hm : 6 ≤ m)
    (G : SimpleGraph (Fin ((m + 1) + (m + 1)) ⊕ Fin ((m + 1) + (m + 1))))
    (hC1a : ∀ i : Fin (m + 1), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hC1b : ∀ i : Fin (m + 1), G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % (m + 1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + 1); omega⟩))
    (hC2a : ∀ i : Fin (m + 1), G.Adj (Sum.inl ⟨(m + 1) + i.val, by omega⟩) (Sum.inr ⟨(m + 1) + i.val, by omega⟩))
    (hC2b : ∀ i : Fin (m + 1), G.Adj (Sum.inr ⟨(m + 1) + i.val, by omega⟩)
      (Sum.inl ⟨(m + 1) + (i.val + 1) % (m + 1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + 1); omega⟩))
    (hno2m : ¬ (cycleGraph (2 * m) ⊑ G)) :
    letI : NeZero (m + 1) := ⟨by omega⟩
    let L := m + 1
    ∀ (x1 y1 x2 y2 : ZMod L),
      G.Adj (Sum.inl ⟨L + x1.val, by have := ZMod.val_lt x1; omega⟩)
            (Sum.inr ⟨y1.val, by have := ZMod.val_lt y1; omega⟩) →
      G.Adj (Sum.inl ⟨L + x2.val, by have := ZMod.val_lt x2; omega⟩)
            (Sum.inr ⟨y2.val, by have := ZMod.val_lt y2; omega⟩) →
      (x2 - y2) - (x1 - y1) = -(2 : ZMod L) →
      x2 = x1 - 1 ∧ y2 = y1 + 1 := by
  letI : NeZero (m + 1) := ⟨by omega⟩
  intro L x1 y1 x2 y2 he1 he2 hdiff
  -- Reverse `C1`: `inl i ↦ inl ((L - i) % L)`, `inr j ↦ inr (L - 1 - j)` on `Fin L`, identity on `[L, 2L)`.
  let fL : Fin (L + L) → Fin (L + L) := fun i =>
    if h : i.val < L then ⟨(L - i.val) % L, by have := Nat.mod_lt (L - i.val) (by omega : 0 < L); omega⟩ else i
  let fR : Fin (L + L) → Fin (L + L) := fun j =>
    if h : j.val < L then ⟨L - 1 - j.val, by omega⟩ else j
  have hfL_inj : Function.Injective fL := by
    intro a b hab; dsimp only [fL] at hab
    by_cases ha : a.val < L <;> by_cases hb : b.val < L
    · rw [dif_pos ha, dif_pos hb] at hab
      have h1 := Fin.mk.inj hab
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact Fin.ext (by omega)
    · rw [dif_pos ha, dif_neg hb] at hab
      have := Fin.mk.inj hab; have := Nat.mod_lt (L - a.val) (by omega : 0 < L); omega
    · rw [dif_neg ha, dif_pos hb] at hab
      have := Fin.mk.inj hab; have := Nat.mod_lt (L - b.val) (by omega : 0 < L); omega
    · rw [dif_neg ha, dif_neg hb] at hab; exact hab
  have hfR_inj : Function.Injective fR := by
    intro a b hab; dsimp only [fR] at hab
    by_cases ha : a.val < L <;> by_cases hb : b.val < L
    · rw [dif_pos ha, dif_pos hb] at hab; have := Fin.mk.inj hab; exact Fin.ext (by omega)
    · rw [dif_pos ha, dif_neg hb] at hab; have := Fin.mk.inj hab; omega
    · rw [dif_neg ha, dif_pos hb] at hab; have := Fin.mk.inj hab; omega
    · rw [dif_neg ha, dif_neg hb] at hab; exact hab
  let toG : Fin (L + L) ⊕ Fin (L + L) → Fin (L + L) ⊕ Fin (L + L) := fun
    | Sum.inl i => Sum.inl (fL i)
    | Sum.inr j => Sum.inr (fR j)
  have htoG_inj : Function.Injective toG := by
    intro u v huv; cases u <;> cases v <;> simp only [toG] at huv
    · exact congrArg Sum.inl (hfL_inj (Sum.inl.inj huv))
    · cases huv
    · cases huv
    · exact congrArg Sum.inr (hfR_inj (Sum.inr.inj huv))
  let G' : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)) :=
    { Adj := fun u v => G.Adj (toG u) (toG v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hno2m' : ¬ (cycleGraph (2 * m) ⊑ G') :=
    fun h => hno2m (h.trans ⟨⟨⟨toG, fun h1 => h1⟩, htoG_inj⟩⟩)
  have hC1a' : ∀ i : Fin L, G'.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩) := by
    intro i; show G.Adj (Sum.inl (fL _)) (Sum.inr (fR _))
    dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos i.isLt]
    have hstep := (hC1b ⟨L - 1 - i.val, by omega⟩).symm
    have hf1 : (⟨(L - 1 - i.val + 1) % L, by have := Nat.mod_lt (L - 1 - i.val + 1) (by omega : 0 < L); omega⟩ : Fin (L + L)) =
        ⟨(L - i.val) % L, by have := Nat.mod_lt (L - i.val) (by omega : 0 < L); omega⟩ :=
      Fin.ext (by dsimp only; congr 1; omega)
    rwa [hf1] at hstep
  have hC1b' : ∀ i : Fin L, G'.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩) := by
    intro i; show G.Adj (Sum.inr (fR _)) (Sum.inl (fL _))
    dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos (Nat.mod_lt _ (by omega))]
    have hstep := (hC1a ⟨L - 1 - i.val, by omega⟩).symm
    have hi_lt := i.isLt
    have hidx : (L - (i.val + 1) % L) % L = L - 1 - i.val := by
      by_cases hlast : i.val + 1 = L
      · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
      · have hm1 : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1, Nat.mod_eq_of_lt (by omega)]; omega
    have hf1 : (⟨(L - (i.val + 1) % L) % L, by have := Nat.mod_lt (L - (i.val + 1) % L) (by omega : 0 < L); omega⟩ : Fin (L + L)) =
        ⟨L - 1 - i.val, by omega⟩ := Fin.ext (by dsimp only; exact hidx)
    rw [hf1]; exact hstep
  have hC2a' : ∀ i : Fin L, G'.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩) := by
    intro i; show G.Adj (Sum.inl (fL _)) (Sum.inr (fR _))
    dsimp only [fL, fR]; rw [dif_neg (by omega), dif_neg (by omega)]; exact hC2a i
  have hC2b' : ∀ i : Fin L, G'.Adj (Sum.inr ⟨L + i.val, by omega⟩)
      (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩) := by
    intro i; show G.Adj (Sum.inr (fR _)) (Sum.inl (fL _))
    dsimp only [fL, fR]; rw [dif_neg (by omega), dif_neg (by omega)]; exact hC2b i
  let y1' : ZMod L := -(1 : ZMod L) - y1
  let y2' : ZMod L := -(1 : ZMod L) - y2
  have hy_val : ∀ y : ZMod L, (-(1 : ZMod L) - y).val = L - 1 - y.val := by
    intro y
    have h1 : -(1 : ZMod L) - y = ((L - 1 - y.val : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (by have := ZMod.val_lt y; omega), Nat.cast_sub (by omega : 1 ≤ L),
        ZMod.natCast_self, ZMod.natCast_zmod_val, Nat.cast_one]; ring
    rw [h1, ZMod.val_natCast_of_lt (by have := ZMod.val_lt y; omega)]
  have he1' : G'.Adj (Sum.inl ⟨L + x1.val, by have := ZMod.val_lt x1; omega⟩)
      (Sum.inr ⟨y1'.val, by have := ZMod.val_lt y1'; omega⟩) := by
    show G.Adj (Sum.inl (fL _)) (Sum.inr (fR _))
    dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos (ZMod.val_lt y1')]
    have h1 : L - 1 - y1'.val = y1.val := by rw [hy_val y1]; have := ZMod.val_lt y1; omega
    simpa [h1] using he1
  have he2' : G'.Adj (Sum.inl ⟨L + x2.val, by have := ZMod.val_lt x2; omega⟩)
      (Sum.inr ⟨y2'.val, by have := ZMod.val_lt y2'; omega⟩) := by
    show G.Adj (Sum.inl (fL _)) (Sum.inr (fR _))
    dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos (ZMod.val_lt y2')]
    have h1 : L - 1 - y2'.val = y2.val := by rw [hy_val y2]; have := ZMod.val_lt y2; omega
    simpa [h1] using he2
  have hsum' : (x2 + y2') - (x1 + y1') = -(2 : ZMod L) := by dsimp only [y1', y2']; linear_combination hdiff
  obtain ⟨hx, hy⟩ := two_edge_forb_s hm G' hC1a' hC1b' hC2a' hC2b' hno2m' x1 y1' x2 y2' he1' he2' hsum'
  exact ⟨hx, by dsimp only [y1', y2'] at hy; linear_combination -hy⟩

-- Helper: on odd `M >= 3`, any nonempty `+1`-free subset `A ⊆ ZMod M` has `|N_±1(A)| >= |A| + 1`.
private lemma odd_cycle_nbr_card {M : ℕ} [NeZero M] (hM_odd : M % 2 = 1) (hM3 : 3 ≤ M)
    (A : Finset (ZMod M)) (hA : A.Nonempty) (hforb : ∀ x ∈ A, x + 1 ∉ A) :
    A.card + 1 ≤ (A.image (· + 1) ∪ A.image (· - 1)).card := by
  have hc1 : (A.image (· + 1)).card = A.card := Finset.card_image_of_injective _ (add_left_injective 1)
  have hne : A.image (· + 1) ≠ A.image (· - 1) := by
    intro heq
    have hstep : ∀ x ∈ A, x + 2 ∈ A := by
      intro x hx
      have hm : x + 1 ∈ A.image (· - 1) := by rw [← heq]; exact Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hyq⟩ := Finset.mem_image.mp hm
      have : y = x + 2 := by linear_combination hyq
      rwa [← this]
    obtain ⟨x0, hx0⟩ := hA
    have hall : ∀ n : ℕ, x0 + (2 * n : ℕ) ∈ A := by
      intro n; induction n with
      | zero => simpa using hx0
      | succ k ih =>
        have h1 := hstep _ ih
        convert h1 using 1; push_cast; ring
    have hhit : x0 + 1 ∈ A := by
      have h1 := hall ((M + 1) / 2)
      have h2 : ((2 * ((M + 1) / 2) : ℕ) : ZMod M) = 1 := by
        have hmul : 2 * ((M + 1) / 2) = M + 1 := by omega
        rw [hmul, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
      rwa [h2] at h1
    exact hforb x0 hx0 hhit
  have hsub : ¬ (A.image (· - 1) ⊆ A.image (· + 1)) := by
    intro hsub
    have hc2 : (A.image (· - 1)).card = A.card := Finset.card_image_of_injective _ (fun a b h => by linear_combination h)
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hc1, hc2])).symm
  obtain ⟨y, hy1, hy2⟩ := Finset.not_subset.mp hsub
  have hlt : (A.image (· + 1)).card < (A.image (· + 1) ∪ A.image (· - 1)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_union_left, fun h => hy2 (h ▸ Finset.mem_union_right _ hy1)⟩)
  omega

-- Generic diagonal-forbidding bound on `E ⊆ ZMod L × ZMod L` for `L >= 7`.
set_option maxHeartbeats 800000 in
private lemma diag_forb_card_le {L : ℕ} [NeZero L] (hL : 7 ≤ L) (E : Finset (ZMod L × ZMod L))
    (hs_forb : ∀ s : ZMod L, 2 ≤ (E.filter (fun p => p.1 + p.2 = s)).card →
      (E.filter (fun p => p.1 + p.2 = s + 2)).card = 0 ∧
      (E.filter (fun p => p.1 + p.2 = s - 2)).card = 0)
    (ht_forb : ∀ t : ZMod L, 2 ≤ (E.filter (fun p => p.1 - p.2 = t)).card →
      (E.filter (fun p => p.1 - p.2 = t + 2)).card = 0 ∧
      (E.filter (fun p => p.1 - p.2 = t - 2)).card = 0) :
    4 * E.card ≤ if L % 4 = 0 then L * L else if L % 2 = 1 then (L - 1) * (L - 1) else (L - 2) * (L - 2) := by
  let Ss := (Finset.univ : Finset (ZMod L)).filter (fun s => 2 ≤ (E.filter (fun p => p.1 + p.2 = s)).card)
  let Tt := (Finset.univ : Finset (ZMod L)).filter (fun t => 2 ≤ (E.filter (fun p => p.1 - p.2 = t)).card)
  let Zs := (Finset.univ : Finset (ZMod L)).filter (fun s => (E.filter (fun p => p.1 + p.2 = s)).card = 0)
  let Zt := (Finset.univ : Finset (ZMod L)).filter (fun t => (E.filter (fun p => p.1 - p.2 = t)).card = 0)
  let Rs := (Finset.univ : Finset (ZMod L)).filter (fun s => (E.filter (fun p => p.1 + p.2 = s)).card = 1)
  let Rt := (Finset.univ : Finset (ZMod L)).filter (fun t => (E.filter (fun p => p.1 - p.2 = t)).card = 1)
  by_cases hL_odd : L % 2 = 1
  · -- Odd `L >= 7`: `2` is a unit in `ZMod L`, so `s ↦ s/2` maps `+2`-step to `+1`-step and `(s, t)` determines `(x, y)` uniquely!
    have hL4 : L % 4 ≠ 0 := by omega
    simp only [hL4, hL_odd, ↓reduceIte]
    have hcop : Nat.Coprime 2 L := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hL_odd)
    let inv2 : ZMod L := ((L + 1) / 2 : ℕ)
    have h2inv : (2 : ZMod L) * inv2 = 1 := by
      have h1 : 2 * ((L + 1) / 2) = L + 1 := by omega
      change ((2 : ℕ) : ZMod L) * (((L + 1) / 2 : ℕ) : ZMod L) = 1
      rw [← Nat.cast_mul, h1, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    have h2inj : ∀ a b : ZMod L, 2 * a = 2 * b → a = b := by
      intro a b h
      have := congrArg (· * inv2) h
      calc a = 2 * a * inv2 := by linear_combination -a * h2inv
        _ = 2 * b * inv2 := this
        _ = b := by linear_combination b * h2inv
    -- Bound `|E|`:
    have hE_if_Ss0 : Ss.card = 0 → E.card ≤ L := by
      intro h0
      have hall : ∀ s : ZMod L, (E.filter (fun p => p.1 + p.2 = s)).card ≤ 1 := by
        intro s; by_contra hgt
        have hm : s ∈ Ss := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        exact absurd (Finset.card_pos.mpr ⟨s, hm⟩) (by omega)
      have hpart : E.card = ∑ s : ZMod L, (E.filter (fun p => p.1 + p.2 = s)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro s1 _ s2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      calc E.card = ∑ s : ZMod L, (E.filter (fun p => p.1 + p.2 = s)).card := hpart
        _ ≤ ∑ _ : ZMod L, 1 := Finset.sum_le_sum fun s _ => hall s
        _ = L := by simp
    have hE_if_Tt0 : Tt.card = 0 → E.card ≤ L := by
      intro h0
      have hall : ∀ t : ZMod L, (E.filter (fun p => p.1 - p.2 = t)).card ≤ 1 := by
        intro t; by_contra hgt
        have hm : t ∈ Tt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        exact absurd (Finset.card_pos.mpr ⟨t, hm⟩) (by omega)
      have hpart : E.card = ∑ t : ZMod L, (E.filter (fun p => p.1 - p.2 = t)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro t1 _ t2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      calc E.card = ∑ t : ZMod L, (E.filter (fun p => p.1 - p.2 = t)).card := hpart
        _ ≤ ∑ _ : ZMod L, 1 := Finset.sum_le_sum fun t _ => hall t
        _ = L := by simp
    by_cases hSs0 : Ss.card = 0
    · have hE0 := hE_if_Ss0 hSs0
      zify [show 1 ≤ L by omega] at hE0 hL ⊢; nlinarith
    · by_cases hTt0 : Tt.card = 0
      · have hE0 := hE_if_Tt0 hTt0
        zify [show 1 ≤ L by omega] at hE0 hL ⊢; nlinarith
      · have hSs_ne : Ss.Nonempty := Finset.card_pos.mp (by omega)
        have hTt_ne : Tt.Nonempty := Finset.card_pos.mp (by omega)
        -- Every `p ∈ E` is either in `Ss × Tt` (unique `(x, y)` per `(s, t)`!) OR in `Rs` OR in `Rt`!
        let E_st := E.filter (fun p => p.1 + p.2 ∈ Ss ∧ p.1 - p.2 ∈ Tt)
        let E_rs := E.filter (fun p => p.1 + p.2 ∈ Rs)
        let E_rt := E.filter (fun p => p.1 - p.2 ∈ Rt)
        have hE_cov : E ⊆ E_st ∪ E_rs ∪ E_rt := by
          intro p hp
          have hc_s : 1 ≤ (E.filter (fun q => q.1 + q.2 = p.1 + p.2)).card :=
            Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
          have hc_t : 1 ≤ (E.filter (fun q => q.1 - q.2 = p.1 - p.2)).card :=
            Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
          by_cases hs2 : 2 ≤ (E.filter (fun q => q.1 + q.2 = p.1 + p.2)).card
          · by_cases ht2 : 2 ≤ (E.filter (fun q => q.1 - q.2 = p.1 - p.2)).card
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2⟩⟩))
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩))
        have hE_st_card : E_st.card ≤ Ss.card * Tt.card := by
          rw [← Finset.card_product]
          refine Finset.card_le_card_of_injOn (fun p => (p.1 + p.2, p.1 - p.2)) ?_ ?_
          · intro p hp; simp only [E_st, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact hp.2
          · intro p1 _ p2 _ heq
            have h1 : p1.1 + p1.2 = p2.1 + p2.2 := congrArg Prod.fst heq
            have h2 : p1.1 - p1.2 = p2.1 - p2.2 := congrArg Prod.snd heq
            have hx : p1.1 = p2.1 := h2inj _ _ (by linear_combination h1 + h2)
            have hy : p1.2 = p2.2 := h2inj _ _ (by linear_combination h1 - h2)
            exact Prod.ext hx hy
        have hE_rs_card : E_rs.card ≤ Rs.card := by
          refine Finset.card_le_card_of_injOn (fun p => p.1 + p.2)
            (fun p hp => (Finset.mem_filter.mp hp).2) ?_
          intro p1 hp1 p2 hp2 heq
          have h1 := (Finset.mem_filter.mp hp1).1
          have h2 := (Finset.mem_filter.mp hp2).1
          have hc1 : (E.filter (fun q => q.1 + q.2 = p1.1 + p1.2)).card = 1 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).2).2
          exact Finset.card_le_one.mp (by omega : (E.filter (fun q => q.1 + q.2 = p1.1 + p1.2)).card ≤ 1)
            p1 (Finset.mem_filter.mpr ⟨h1, rfl⟩) p2 (Finset.mem_filter.mpr ⟨h2, heq.symm⟩)
        have hE_rt_card : E_rt.card ≤ Rt.card := by
          refine Finset.card_le_card_of_injOn (fun p => p.1 - p.2)
            (fun p hp => (Finset.mem_filter.mp hp).2) ?_
          intro p1 hp1 p2 hp2 heq
          have h1 := (Finset.mem_filter.mp hp1).1
          have h2 := (Finset.mem_filter.mp hp2).1
          have hc1 : (E.filter (fun q => q.1 - q.2 = p1.1 - p1.2)).card = 1 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).2).2
          exact Finset.card_le_one.mp (by omega : (E.filter (fun q => q.1 - q.2 = p1.1 - p1.2)).card ≤ 1)
            p1 (Finset.mem_filter.mpr ⟨h1, rfl⟩) p2 (Finset.mem_filter.mpr ⟨h2, heq.symm⟩)
        have hE_le : E.card ≤ Ss.card * Tt.card + Rs.card + Rt.card := by
          have h1 := Finset.card_le_card hE_cov
          have h2 := Finset.card_union_le (E_st ∪ E_rs) E_rt
          have h3 := Finset.card_union_le E_st E_rs
          omega
        -- Partition `univ = Ss ⊔ Zs ⊔ Rs` and `Zs >= Ss + 1` (and same for `t`)!
        have hpart_s : Ss.card + Zs.card + Rs.card = L := by
          have hd1 : Disjoint Ss Zs := by
            rw [Finset.disjoint_left]; intro s h1 h2
            simp only [Ss, Zs, Finset.mem_filter] at h1 h2; omega
          have hd2 : Disjoint (Ss ∪ Zs) Rs := by
            rw [Finset.disjoint_left]; intro s h1 h2
            simp only [Ss, Zs, Rs, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
          have hun : (Ss ∪ Zs) ∪ Rs = Finset.univ := by
            ext s; simp only [Ss, Zs, Rs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
          have := congrArg Finset.card hun
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_univ, ZMod.card] at this
          exact this
        have hpart_t : Tt.card + Zt.card + Rt.card = L := by
          have hd1 : Disjoint Tt Zt := by
            rw [Finset.disjoint_left]; intro t h1 h2
            simp only [Tt, Zt, Finset.mem_filter] at h1 h2; omega
          have hd2 : Disjoint (Tt ∪ Zt) Rt := by
            rw [Finset.disjoint_left]; intro t h1 h2
            simp only [Tt, Zt, Rt, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
          have hun : (Tt ∪ Zt) ∪ Rt = Finset.univ := by
            ext t; simp only [Tt, Zt, Rt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
          have := congrArg Finset.card hun
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_univ, ZMod.card] at this
          exact this
        -- Pull back `Ss` via `· * inv2` to get `+1`-free subset of `ZMod L`, apply `odd_cycle_nbr_card`!
        have hZs_ge : Ss.card + 1 ≤ Zs.card := by
          let A := Ss.image (· * inv2)
          have hA_card : A.card = Ss.card := Finset.card_image_of_injective _ fun a b h => by
            have := congrArg (2 * ·) h
            calc a = 2 * (a * inv2) := by linear_combination -a * h2inv
              _ = 2 * (b * inv2) := this
              _ = b := by linear_combination b * h2inv
          have hA_forb : ∀ x ∈ A, x + 1 ∉ A := by
            intro x hx hx1
            obtain ⟨s1, hs1, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨s2, hs2, hs2eq⟩ := Finset.mem_image.mp hx1
            have hs_eq : s2 = s1 + 2 := by
              have h1 := congrArg (2 * ·) hs2eq
              calc s2 = 2 * (s2 * inv2) := by linear_combination -s2 * h2inv
                _ = 2 * (s1 * inv2 + 1) := h1
                _ = s1 + 2 := by linear_combination s1 * h2inv
            have h0 := (hs_forb s1 (Finset.mem_filter.mp hs1).2).1
            have h2 := (Finset.mem_filter.mp hs2).2
            rw [hs_eq] at h2; omega
          have hnbr := odd_cycle_nbr_card hL_odd (by omega) A (hSs_ne.image _) hA_forb
          have hsub : (A.image (· + 1) ∪ A.image (· - 1)).image (2 * ·) ⊆ Zs := by
            intro z hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_union.mp hy with h1 | h1
            · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
              have heq : 2 * (s * inv2 + 1) = s + 2 := by linear_combination s * h2inv
              rw [heq]; exact (hs_forb s (Finset.mem_filter.mp hs).2).1
            · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
              have heq : 2 * (s * inv2 - 1) = s - 2 := by linear_combination s * h2inv
              rw [heq]; exact (hs_forb s (Finset.mem_filter.mp hs).2).2
          have hc_im : ((A.image (· + 1) ∪ A.image (· - 1)).image (2 * ·)).card =
              (A.image (· + 1) ∪ A.image (· - 1)).card := Finset.card_image_of_injective _ h2inj
          have hle := Finset.card_le_card hsub
          omega
        have hZt_ge : Tt.card + 1 ≤ Zt.card := by
          let A := Tt.image (· * inv2)
          have hA_card : A.card = Tt.card := Finset.card_image_of_injective _ fun a b h => by
            have := congrArg (2 * ·) h
            calc a = 2 * (a * inv2) := by linear_combination -a * h2inv
              _ = 2 * (b * inv2) := this
              _ = b := by linear_combination b * h2inv
          have hA_forb : ∀ x ∈ A, x + 1 ∉ A := by
            intro x hx hx1
            obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨t2, ht2, ht2eq⟩ := Finset.mem_image.mp hx1
            have ht_eq : t2 = t1 + 2 := by
              have h1 := congrArg (2 * ·) ht2eq
              calc t2 = 2 * (t2 * inv2) := by linear_combination -t2 * h2inv
                _ = 2 * (t1 * inv2 + 1) := h1
                _ = t1 + 2 := by linear_combination t1 * h2inv
            have h0 := (ht_forb t1 (Finset.mem_filter.mp ht1).2).1
            have h2 := (Finset.mem_filter.mp ht2).2
            rw [ht_eq] at h2; omega
          have hnbr := odd_cycle_nbr_card hL_odd (by omega) A (hTt_ne.image _) hA_forb
          have hsub : (A.image (· + 1) ∪ A.image (· - 1)).image (2 * ·) ⊆ Zt := by
            intro z hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_union.mp hy with h1 | h1
            · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
              have heq : 2 * (t * inv2 + 1) = t + 2 := by linear_combination t * h2inv
              rw [heq]; exact (ht_forb t (Finset.mem_filter.mp ht).2).1
            · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
              have heq : 2 * (t * inv2 - 1) = t - 2 := by linear_combination t * h2inv
              rw [heq]; exact (ht_forb t (Finset.mem_filter.mp ht).2).2
          have hc_im : ((A.image (· + 1) ∪ A.image (· - 1)).image (2 * ·)).card =
              (A.image (· + 1) ∪ A.image (· - 1)).card := Finset.card_image_of_injective _ h2inj
          have hle := Finset.card_le_card hsub
          omega
        -- Now `Rs <= L - 2*Ss - 1`, `Rt <= L - 2*Tt - 1`, `Ss, Tt <= (L-1)/2`, `1 <= Ss, Tt` -> `4*(Ss*Tt + Rs + Rt) <= (L-1)^2`!
        have hSs_pos : 1 ≤ Ss.card := by omega
        have hTt_pos : 1 ≤ Tt.card := by omega
        have h1 : 2 * Ss.card + 1 + Rs.card ≤ L := by omega
        have h2 : 2 * Tt.card + 1 + Rt.card ≤ L := by omega
        have hprod : ((L - 1) - 2 * Ss.card) * ((L - 1) - 2 * Tt.card) ≥ 0 := Nat.zero_le _
        -- `4*(Ss*Tt + (L - 1 - 2*Ss) + (L - 1 - 2*Tt)) = (L - 1)^2 - ((L-1) - 2*Ss - 4)*((L-1) - 2*Tt - 4) + ...`
        -- Actually check directly in `ℤ`: `4*(ns*nt + (L-1-2*ns) + (L-1-2*nt)) <= (L-1)^2`
        -- `iff (L - 1 - 2*ns)*(L - 1 - 2*nt) - 2*(L - 1 - 2*ns) - 2*(L - 1 - 2*nt) + ...`:
        -- Write `a = L - 1 - 2*ns >= 0`, `b = L - 1 - 2*nt >= 0` (`a, b` even, `a <= L - 3`, `b <= L - 3`):
        -- `(L-1)^2 - 4*(ns*nt + a + b) = (L-1)^2 - ((L-1-a)*(L-1-b) + 4*a + 4*b) = (a + b)*(L - 5) - a*b`!
        -- Since `a <= L - 3` and `b <= L - 3`, `(a + b)*(L - 5) - a*b`:
        -- Wait: at `L = 7`, `a <= 4, b <= 4`: if `a = 4, b = 4`, `(8)*(2) - 16 = 0`!! EXACT!!
        -- Check `a * b <= (a + b) * (L - 5)` for `0 <= a, b <= L - 3`:
        -- If `a = 0` or `b = 0`: `0 <= (a+b)*(L-5)` (`L >= 7`).
        -- Wait: `a = L - 1 - 2*ns <= L - 3` (since `ns >= 1`), `b <= L - 3`.
        -- Wait: for `L = 7, ns = 1, nt = 1`: `a = 4, b = 4`, `4*(1 + 4 + 4) = 36 = 6^2 = (L-1)^2`!
        -- In general: `(L - 5) * (a + b) - a * b = (L - 5 - a) * b + (L - 5) * a` — wait if `a = L - 3`, `L - 5 - a = -2`!
        -- Better identity: `2 * ((L - 5) * (a + b) - a * b) = (L - 3 - a) * b + (L - 3 - b) * a + (L - 7) * (a + b) >= 0`!!
        -- OH!! CHECK THAT IDENTITY!!
        -- `(L - 3 - a)*b + (L - 3 - b)*a + (L - 7)*(a + b) = (2*L - 10)*(a + b) - 2*a*b = 2*((L - 5)*(a + b) - a*b)`!!
        -- EVERY SINGLE TERM IS `>= 0` FOR `L >= 7` AND `a, b <= L - 3`!!
        have ha_le : L - 1 - 2 * Ss.card ≤ L - 3 := by omega
        have hb_le : L - 1 - 2 * Tt.card ≤ L - 3 := by omega
        have h1L : 1 ≤ L := by omega
        have h3L : 3 ≤ L := by omega
        have h7L : 7 ≤ L := hL
        have h2Ss : 2 * Ss.card ≤ L - 1 := by omega
        have h2Tt : 2 * Tt.card ≤ L - 1 := by omega
        zify [h1L, h3L, h2Ss, h2Tt] at hE_le h1 h2 hSs_pos hTt_pos ha_le hb_le h7L ⊢
        set aZ : ℤ := (L : ℤ) - 1 - 2 * Ss.card
        set bZ : ℤ := (L : ℤ) - 1 - 2 * Tt.card
        have haZ0 : 0 ≤ aZ := by omega
        have hbZ0 : 0 ≤ bZ := by omega
        have haZ3 : 0 ≤ (L : ℤ) - 3 - aZ := by omega
        have hbZ3 : 0 ≤ (L : ℤ) - 3 - bZ := by omega
        have hL7 : 0 ≤ (L : ℤ) - 7 := by omega
        have hpos1 : 0 ≤ ((L : ℤ) - 3 - aZ) * bZ := mul_nonneg haZ3 hbZ0
        have hpos2 : 0 ≤ ((L : ℤ) - 3 - bZ) * aZ := mul_nonneg hbZ3 haZ0
        have hpos3 : 0 ≤ ((L : ℤ) - 7) * (aZ + bZ) := mul_nonneg hL7 (by omega)
        nlinarith
  · -- Even `L = 2 * M` (`L >= 8`, so `M >= 4`): split `E` by parity `r ∈ {0, 1}` of `(p.1 + p.2).val % 2`!
    have hL_ev : L % 2 = 0 := by omega
    let M := L / 2
    have hLM : L = 2 * M := by omega
    have hM4 : 4 ≤ M := by omega
    haveI : NeZero M := ⟨by omega⟩
    -- Notice: for even `L`, `(p.1 + p.2).val % 2 = (p.1 - p.2).val % 2`!
    have hpar_eq : ∀ p : ZMod L × ZMod L, (p.1 + p.2).val % 2 = (p.1 - p.2).val % 2 := by
      intro ⟨x, y⟩
      have h1 : (x + y).val = (x.val + y.val) % L := ZMod.val_add x y
      have h2 : (x - y).val = (x.val + (L - y.val) % L) % L := by
        rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val']
      have hmod2 : ∀ n : ℕ, (n % L) % 2 = n % 2 := fun n => Nat.mod_mod_of_dvd n ⟨M, hLM⟩
      rw [h1, h2, hmod2, hmod2]
      have hy : y.val < L := ZMod.val_lt y
      by_cases hy0 : y.val = 0
      · rw [hy0, Nat.sub_zero, Nat.mod_self]
      · have hm1 : (L - y.val) % L = L - y.val := Nat.mod_eq_of_lt (by omega)
        rw [hm1]; omega
    -- Helper bound on ONE parity class `r ∈ {0, 1}` of `E`:
    have hpar_bound : ∀ r : ℕ, r < 2 →
        let Er := E.filter (fun p => (p.1 + p.2).val % 2 = r)
        2 * Er.card ≤ if M % 2 = 0 then M * M else (M - 1) * (M - 1) := by
      intro r hr Er
      let Ur : Finset (ZMod L) := Finset.univ.filter (fun z => z.val % 2 = r)
      have hUr_card : Ur.card = M := by
        have hMcard : M = (Finset.univ : Finset (Fin M)).card := by simp
        rw [hMcard]
        refine Finset.card_bij (fun z _ => (⟨z.val / 2, by have := ZMod.val_lt z; omega⟩ : Fin M)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro z1 hz1 z2 hz2 heq
          have h1 := (Finset.mem_filter.mp hz1).2
          have h2 := (Finset.mem_filter.mp hz2).2
          have hd := Fin.mk.inj heq
          exact ZMod.val_injective L (by omega)
        · intro i _
          refine ⟨((2 * i.val + r : ℕ) : ZMod L), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [ZMod.val_natCast_of_lt (by have := i.isLt; omega)]; omega
          · apply Fin.ext; dsimp only
            rw [ZMod.val_natCast_of_lt (by have := i.isLt; omega)]; omega
      let Ssr := Ss.filter (fun z => z.val % 2 = r)
      let Ttr := Tt.filter (fun z => z.val % 2 = r)
      let Zsr := Zs.filter (fun z => z.val % 2 = r)
      let Ztr := Zt.filter (fun z => z.val % 2 = r)
      let Rsr := Rs.filter (fun z => z.val % 2 = r)
      let Rtr := Rt.filter (fun z => z.val % 2 = r)
      -- `Er` bound if `Ssr = ∅` or `Ttr = ∅`:
      have hEr_S0 : Ssr.card = 0 → Er.card ≤ M := by
        intro h0
        have hpart : Er.card = ∑ s ∈ Ur, (Er.filter (fun p => p.1 + p.2 = s)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, Ur, Er, Finset.mem_univ, true_and]
            constructor
            · intro ⟨hp, hpr⟩; exact ⟨p.1 + p.2, hpr, ⟨hp, hpr⟩, rfl⟩
            · rintro ⟨_, _, ⟨hp, hpr⟩, _⟩; exact ⟨hp, hpr⟩
          · intro s1 _ s2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hle1 : ∀ s ∈ Ur, (Er.filter (fun p => p.1 + p.2 = s)).card ≤ 1 := by
          intro s hs; by_contra hgt
          have hsub : Er.filter (fun p => p.1 + p.2 = s) ⊆ E.filter (fun p => p.1 + p.2 = s) :=
            fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
          have hc := Finset.card_le_card hsub
          have hm : s ∈ Ssr := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, (Finset.mem_filter.mp hs).2⟩
          exact absurd (Finset.card_pos.mpr ⟨s, hm⟩) (by omega)
        calc Er.card = ∑ s ∈ Ur, (Er.filter (fun p => p.1 + p.2 = s)).card := hpart
          _ ≤ ∑ _ ∈ Ur, 1 := Finset.sum_le_sum hle1
          _ = M := by rw [Finset.sum_const, smul_eq_mul, mul_one, hUr_card]
      have hEr_T0 : Ttr.card = 0 → Er.card ≤ M := by
        intro h0
        have hpart : Er.card = ∑ t ∈ Ur, (Er.filter (fun p => p.1 - p.2 = t)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, Ur, Er, Finset.mem_univ, true_and]
            constructor
            · intro ⟨hp, hpr⟩; exact ⟨p.1 - p.2, (hpar_eq p) ▸ hpr, ⟨hp, hpr⟩, rfl⟩
            · rintro ⟨_, _, ⟨hp, hpr⟩, _⟩; exact ⟨hp, hpr⟩
          · intro t1 _ t2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hle1 : ∀ t ∈ Ur, (Er.filter (fun p => p.1 - p.2 = t)).card ≤ 1 := by
          intro t ht; by_contra hgt
          have hsub : Er.filter (fun p => p.1 - p.2 = t) ⊆ E.filter (fun p => p.1 - p.2 = t) :=
            fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
          have hc := Finset.card_le_card hsub
          have hm : t ∈ Ttr := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, (Finset.mem_filter.mp ht).2⟩
          exact absurd (Finset.card_pos.mpr ⟨t, hm⟩) (by omega)
        calc Er.card = ∑ t ∈ Ur, (Er.filter (fun p => p.1 - p.2 = t)).card := hpart
          _ ≤ ∑ _ ∈ Ur, 1 := Finset.sum_le_sum hle1
          _ = M := by rw [Finset.sum_const, smul_eq_mul, mul_one, hUr_card]
      by_cases hS0 : Ssr.card = 0
      · have h1 := hEr_S0 hS0
        by_cases hMev : M % 2 = 0
        · simp only [hMev, ↓reduceIte]; nlinarith
        · simp only [hMev, ↓reduceIte]; have hM5 : 5 ≤ M := by omega
          zify [show 1 ≤ M by omega] at h1 hM5 ⊢; nlinarith
      · by_cases hT0 : Ttr.card = 0
        · have h1 := hEr_T0 hT0
          by_cases hMev : M % 2 = 0
          · simp only [hMev, ↓reduceIte]; nlinarith
          · simp only [hMev, ↓reduceIte]; have hM5 : 5 ≤ M := by omega
            zify [show 1 ≤ M by omega] at h1 hM5 ⊢; nlinarith
        · -- Both `Ssr, Ttr` nonempty!
          -- For each `(s, t) ∈ Ssr × Ttr`, at most 2 pairs `(x, y)` satisfy `x + y = s, x - y = t`!
          let Er_st := Er.filter (fun p => p.1 + p.2 ∈ Ssr ∧ p.1 - p.2 ∈ Ttr)
          let Er_rs := Er.filter (fun p => p.1 + p.2 ∈ Rsr)
          let Er_rt := Er.filter (fun p => p.1 - p.2 ∈ Rtr)
          have hcov : Er ⊆ Er_st ∪ Er_rs ∪ Er_rt := by
            intro p hp
            have hpE := (Finset.mem_filter.mp hp).1
            have hpr := (Finset.mem_filter.mp hp).2
            have hprt : (p.1 - p.2).val % 2 = r := (hpar_eq p) ▸ hpr
            have hc_s : 1 ≤ (E.filter (fun q => q.1 + q.2 = p.1 + p.2)).card :=
              Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpE, rfl⟩⟩
            have hc_t : 1 ≤ (E.filter (fun q => q.1 - q.2 = p.1 - p.2)).card :=
              Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpE, rfl⟩⟩
            by_cases hs2 : 2 ≤ (E.filter (fun q => q.1 + q.2 = p.1 + p.2)).card
            · by_cases ht2 : 2 ≤ (E.filter (fun q => q.1 - q.2 = p.1 - p.2)).card
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2⟩, hpr⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2⟩, hprt⟩⟩))
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hprt⟩⟩)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hpr⟩⟩))
          -- `Er_st.card ≤ 2 * (Ssr.card * Ttr.card)`: map `p ↦ ((p.1 + p.2, p.1 - p.2), p.1.val < M)`!
          have hst_card : Er_st.card ≤ 2 * (Ssr.card * Ttr.card) := by
            have h1 : Er_st.card ≤ ((Ssr ×ˢ Ttr) ×ˢ (Finset.univ : Finset Bool)).card := by
              refine Finset.card_le_card_of_injOn (fun p => ((p.1 + p.2, p.1 - p.2), decide (p.1.val < M))) ?_ ?_
              · intro p hp; simp only [Er_st, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
                exact hp.2
              · intro p1 _ p2 _ heq
                have hs : p1.1 + p1.2 = p2.1 + p2.2 := congrArg (fun z => z.1.1) heq
                have ht : p1.1 - p1.2 = p2.1 - p2.2 := congrArg (fun z => z.1.2) heq
                have hb : decide (p1.1.val < M) = decide (p2.1.val < M) := congrArg Prod.snd heq
                have h2x : (2 : ZMod L) * p1.1 = (2 : ZMod L) * p2.1 := by linear_combination hs + ht
                have hv2 := congrArg ZMod.val h2x
                have hmod_x : (2 * p1.1.val) % L = (2 * p2.1.val) % L := by
                  have h1 : ((2 * p1.1.val : ℕ) : ZMod L) = (2 : ZMod L) * p1.1 := by
                    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
                  have h2 : ((2 * p2.1.val : ℕ) : ZMod L) = (2 : ZMod L) * p2.1 := by
                    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
                  rw [← h1, ← h2] at hv2; rw [ZMod.val_natCast, ZMod.val_natCast] at hv2; exact hv2
                have hx1lt := ZMod.val_lt p1.1; have hx2lt := ZMod.val_lt p2.1
                have hx_val : p1.1.val = p2.1.val := by
                  by_cases h1 : p1.1.val < M
                  · have h2 : p2.1.val < M := by simpa [h1] using hb.symm
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_x; omega
                  · have h2 : ¬ (p2.1.val < M) := by simpa [h1] using hb.symm
                    have hm1 : (2 * p1.1.val) % L = 2 * p1.1.val - L := by
                      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                    have hm2 : (2 * p2.1.val) % L = 2 * p2.1.val - L := by
                      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                    omega
                have hx : p1.1 = p2.1 := ZMod.val_injective L hx_val
                have hy : p1.2 = p2.2 := by linear_combination hs - hx
                exact Prod.ext hx hy
            simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h1; omega
          have hrs_card : Er_rs.card ≤ Rsr.card := by
            refine Finset.card_le_card_of_injOn (fun p => p.1 + p.2)
              (fun p hp => (Finset.mem_filter.mp hp).2) ?_
            intro p1 hp1 p2 hp2 heq
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1
            have hc1 : (E.filter (fun q => q.1 + q.2 = p1.1 + p1.2)).card = 1 :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).2).1).2
            exact Finset.card_le_one.mp (by omega : (E.filter (fun q => q.1 + q.2 = p1.1 + p1.2)).card ≤ 1)
              p1 (Finset.mem_filter.mpr ⟨h1, rfl⟩) p2 (Finset.mem_filter.mpr ⟨h2, heq.symm⟩)
          have hrt_card : Er_rt.card ≤ Rtr.card := by
            refine Finset.card_le_card_of_injOn (fun p => p.1 - p.2)
              (fun p hp => (Finset.mem_filter.mp hp).2) ?_
            intro p1 hp1 p2 hp2 heq
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1
            have hc1 : (E.filter (fun q => q.1 - q.2 = p1.1 - p1.2)).card = 1 :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).2).1).2
            exact Finset.card_le_one.mp (by omega : (E.filter (fun q => q.1 - q.2 = p1.1 - p1.2)).card ≤ 1)
              p1 (Finset.mem_filter.mpr ⟨h1, rfl⟩) p2 (Finset.mem_filter.mpr ⟨h2, heq.symm⟩)
          have hEr_le : Er.card ≤ 2 * (Ssr.card * Ttr.card) + Rsr.card + Rtr.card := by
            have h1 := Finset.card_le_card hcov
            have h2 := Finset.card_union_le (Er_st ∪ Er_rs) Er_rt
            have h3 := Finset.card_union_le Er_st Er_rs
            omega
          have hpart_sr : Ssr.card + Zsr.card + Rsr.card = M := by
            have hd1 : Disjoint Ssr Zsr := by
              rw [Finset.disjoint_left]; intro z h1 h2
              simp only [Ssr, Zsr, Ss, Zs, Finset.mem_filter] at h1 h2; omega
            have hd2 : Disjoint (Ssr ∪ Zsr) Rsr := by
              rw [Finset.disjoint_left]; intro z h1 h2
              simp only [Ssr, Zsr, Rsr, Ss, Zs, Rs, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
            have hun : (Ssr ∪ Zsr) ∪ Rsr = Ur := by
              ext z; simp only [Ssr, Zsr, Rsr, Ss, Zs, Rs, Ur, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
              · intro hz; by_cases h2 : 2 ≤ (E.filter (fun p => p.1 + p.2 = z)).card
                · exact Or.inl (Or.inl ⟨h2, hz⟩)
                · by_cases h0 : (E.filter (fun p => p.1 + p.2 = z)).card = 0
                  · exact Or.inl (Or.inr ⟨h0, hz⟩)
                  · exact Or.inr ⟨by omega, hz⟩
            have := congrArg Finset.card hun
            rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hUr_card] at this
            exact this
          have hpart_tr : Ttr.card + Ztr.card + Rtr.card = M := by
            have hd1 : Disjoint Ttr Ztr := by
              rw [Finset.disjoint_left]; intro z h1 h2
              simp only [Ttr, Ztr, Tt, Zt, Finset.mem_filter] at h1 h2; omega
            have hd2 : Disjoint (Ttr ∪ Ztr) Rtr := by
              rw [Finset.disjoint_left]; intro z h1 h2
              simp only [Ttr, Ztr, Rtr, Tt, Zt, Rt, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
            have hun : (Ttr ∪ Ztr) ∪ Rtr = Ur := by
              ext z; simp only [Ttr, Ztr, Rtr, Tt, Zt, Rt, Ur, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
              · intro hz; by_cases h2 : 2 ≤ (E.filter (fun p => p.1 - p.2 = z)).card
                · exact Or.inl (Or.inl ⟨h2, hz⟩)
                · by_cases h0 : (E.filter (fun p => p.1 - p.2 = z)).card = 0
                  · exact Or.inl (Or.inr ⟨h0, hz⟩)
                  · exact Or.inr ⟨by omega, hz⟩
            have := congrArg Finset.card hun
            rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hUr_card] at this
            exact this
          -- `+2` preserves parity mod `L = 2*M`!
          have hpar_add2 : ∀ z : ZMod L, (z + 2).val % 2 = z.val % 2 := by
            intro z
            have h1 : (z + 2).val = (z.val + 2) % L := by
              have h2v : (2 : ZMod L).val = 2 := by
                change ((2 : ℕ) : ZMod L).val = 2; exact ZMod.val_natCast_of_lt (by omega)
              rw [ZMod.val_add, h2v]
            rw [h1, Nat.mod_mod_of_dvd _ ⟨M, hLM⟩]; omega
          have hpar_sub2 : ∀ z : ZMod L, (z - 2).val % 2 = z.val % 2 := by
            intro z; have := hpar_add2 (z - 2); simpa using this.symm
          -- Map `Ur → ZMod M` via `z ↦ ((z.val / 2) : ZMod M)`!
          let toM : ZMod L → ZMod M := fun z => ((z.val / 2 : ℕ) : ZMod M)
          have htoM_inj : Set.InjOn toM (Ur : Set (ZMod L)) := by
            intro z1 hz1 z2 hz2 heq
            have h1 := (Finset.mem_filter.mp hz1).2
            have h2 := (Finset.mem_filter.mp hz2).2
            have hv := congrArg ZMod.val heq
            dsimp only [toM] at hv
            rw [ZMod.val_natCast_of_lt (by have := ZMod.val_lt z1; omega),
                ZMod.val_natCast_of_lt (by have := ZMod.val_lt z2; omega)] at hv
            exact ZMod.val_injective L (by omega)
          have htoM_add2 : ∀ z ∈ Ur, toM (z + 2) = toM z + 1 := by
            intro z hz
            have hzr := (Finset.mem_filter.mp hz).2
            have h1 : (z + 2).val = (z.val + 2) % L := by
              have h2v : (2 : ZMod L).val = 2 := by
                change ((2 : ℕ) : ZMod L).val = 2; exact ZMod.val_natCast_of_lt (by omega)
              rw [ZMod.val_add, h2v]
            dsimp only [toM]; rw [h1]
            by_cases hwrap : z.val + 2 < L
            · rw [Nat.mod_eq_of_lt hwrap]; have : (z.val + 2) / 2 = z.val / 2 + 1 := by omega
              rw [this, Nat.cast_add, Nat.cast_one]
            · have hzval : z.val = L - 2 + r := by have := ZMod.val_lt z; omega
              have hmod : (z.val + 2) % L = r := by
                rw [hzval, show L - 2 + r + 2 = L + r by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hmod, show r / 2 = 0 by omega, Nat.cast_zero]
              have hdiv : z.val / 2 = M - 1 := by omega
              rw [hdiv, Nat.cast_sub (by omega : 1 ≤ M), ZMod.natCast_self, Nat.cast_one]; ring
          have htoM_sub2 : ∀ z ∈ Ur, toM (z - 2) = toM z - 1 := by
            intro z hz
            have hz' : z - 2 ∈ Ur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpar_sub2]; exact (Finset.mem_filter.mp hz).2⟩
            have h1 := htoM_add2 (z - 2) hz'
            rw [sub_add_cancel] at h1; linear_combination -h1
          by_cases hM_ev : M % 2 = 0
          · simp only [hM_ev, ↓reduceIte]
            have hZsr_ge : Ssr.card ≤ Zsr.card := by
              have hsub : Ssr.image (· + 2) ⊆ Zsr := by
                intro z hz; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
                have hsS := (Finset.mem_filter.mp hs).1
                have hsr := (Finset.mem_filter.mp hs).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (hs_forb s (Finset.mem_filter.mp hsS).2).1⟩, by rw [hpar_add2]; exact hsr⟩
              have hc := Finset.card_image_of_injective Ssr (add_left_injective (2 : ZMod L))
              exact hc ▸ Finset.card_le_card hsub
            have hZtr_ge : Ttr.card ≤ Ztr.card := by
              have hsub : Ttr.image (· + 2) ⊆ Ztr := by
                intro z hz; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
                have htT := (Finset.mem_filter.mp ht).1
                have htr := (Finset.mem_filter.mp ht).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (ht_forb t (Finset.mem_filter.mp htT).2).1⟩, by rw [hpar_add2]; exact htr⟩
              have hc := Finset.card_image_of_injective Ttr (add_left_injective (2 : ZMod L))
              exact hc ▸ Finset.card_le_card hsub
            have h1 : 2 * Ssr.card + Rsr.card ≤ M := by omega
            have h2 : 2 * Ttr.card + Rtr.card ≤ M := by omega
            have hS1 : 1 ≤ Ssr.card := by omega
            have hT1 : 1 ≤ Ttr.card := by omega
            have h2S : 2 * Ssr.card ≤ M := by omega
            have h2T : 2 * Ttr.card ≤ M := by omega
            zify [h2S, h2T] at hEr_le h1 h2 hS1 hT1 hM4 ⊢
            set aZ : ℤ := (M : ℤ) - 2 * Ssr.card
            set bZ : ℤ := (M : ℤ) - 2 * Ttr.card
            have ha0 : 0 ≤ aZ := by omega
            have hb0 : 0 ≤ bZ := by omega
            have ha2 : 0 ≤ (M : ℤ) - 2 - aZ := by omega
            have hb2 : 0 ≤ (M : ℤ) - 2 - bZ := by omega
            have hpos1 : 0 ≤ ((M : ℤ) - 2 - aZ) * bZ := mul_nonneg ha2 hb0
            have hpos2 : 0 ≤ ((M : ℤ) - 2 - bZ) * aZ := mul_nonneg hb2 ha0
            have hpos3 : 0 ≤ ((M : ℤ) - 4) * (aZ + bZ) := mul_nonneg (by omega) (by omega)
            nlinarith
          · -- `M` odd (`M >= 5`, since `M >= 4` and `M % 2 = 1`)!
            have hM_odd : M % 2 = 1 := by omega
            have hM5 : 5 ≤ M := by omega
            simp only [hM_ev, ↓reduceIte]
            have hZsr_ge : Ssr.card + 1 ≤ Zsr.card := by
              let As := Ssr.image toM
              have hAs_card : As.card = Ssr.card := Finset.card_image_of_injOn (fun z1 hz1 z2 hz2 h =>
                htoM_inj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz1).2⟩)
                         (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz2).2⟩) h)
              have hAs_forb : ∀ x ∈ As, x + 1 ∉ As := by
                intro x hx hx1
                obtain ⟨s1, hs1, rfl⟩ := Finset.mem_image.mp hx
                obtain ⟨s2, hs2, hs2eq⟩ := Finset.mem_image.mp hx1
                have hs1U : s1 ∈ Ur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs1).2⟩
                have hs2U : s2 ∈ Ur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs2).2⟩
                have hs1pU : s1 + 2 ∈ Ur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpar_add2]; exact (Finset.mem_filter.mp hs1).2⟩
                have heqM : toM s2 = toM (s1 + 2) := by rw [htoM_add2 s1 hs1U]; exact hs2eq
                have heqL : s2 = s1 + 2 := htoM_inj hs2U hs1pU heqM
                have h0 := (hs_forb s1 (Finset.mem_filter.mp (Finset.mem_filter.mp hs1).1).2).1
                have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs2).1).2
                rw [heqL] at h2; omega
              have hnbr := odd_cycle_nbr_card hM_odd (by omega) As ((Finset.card_pos.mp (by omega)).image _) hAs_forb
              have hsub : As.image (· + 1) ∪ As.image (· - 1) ⊆ Zsr.image toM := by
                intro y hy; rcases Finset.mem_union.mp hy with h1 | h1
                · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
                  have hsU : s ∈ Ur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
                  refine Finset.mem_image.mpr ⟨s + 2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, (hs_forb s (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2).1⟩,
                    by rw [hpar_add2]; exact (Finset.mem_filter.mp hs).2⟩, htoM_add2 s hsU⟩
                · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
                  have hsU : s ∈ Ur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
                  refine Finset.mem_image.mpr ⟨s - 2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, (hs_forb s (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2).2⟩,
                    by rw [hpar_sub2]; exact (Finset.mem_filter.mp hs).2⟩, htoM_sub2 s hsU⟩
              have hle := le_trans (Finset.card_le_card hsub) Finset.card_image_le
              omega
            have hZtr_ge : Ttr.card + 1 ≤ Ztr.card := by
              let At := Ttr.image toM
              have hAt_card : At.card = Ttr.card := Finset.card_image_of_injOn (fun z1 hz1 z2 hz2 h =>
                htoM_inj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz1).2⟩)
                         (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz2).2⟩) h)
              have hAt_forb : ∀ x ∈ At, x + 1 ∉ At := by
                intro x hx hx1
                obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.mp hx
                obtain ⟨t2, ht2, ht2eq⟩ := Finset.mem_image.mp hx1
                have ht1U : t1 ∈ Ur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht1).2⟩
                have ht2U : t2 ∈ Ur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht2).2⟩
                have ht1pU : t1 + 2 ∈ Ur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpar_add2]; exact (Finset.mem_filter.mp ht1).2⟩
                have heqM : toM t2 = toM (t1 + 2) := by rw [htoM_add2 t1 ht1U]; exact ht2eq
                have heqL : t2 = t1 + 2 := htoM_inj ht2U ht1pU heqM
                have h0 := (ht_forb t1 (Finset.mem_filter.mp (Finset.mem_filter.mp ht1).1).2).1
                have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht2).1).2
                rw [heqL] at h2; omega
              have hnbr := odd_cycle_nbr_card hM_odd (by omega) At ((Finset.card_pos.mp (by omega)).image _) hAt_forb
              have hsub : At.image (· + 1) ∪ At.image (· - 1) ⊆ Ztr.image toM := by
                intro y hy; rcases Finset.mem_union.mp hy with h1 | h1
                · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
                  have htU : t ∈ Ur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
                  refine Finset.mem_image.mpr ⟨t + 2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, (ht_forb t (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2).1⟩,
                    by rw [hpar_add2]; exact (Finset.mem_filter.mp ht).2⟩, htoM_add2 t htU⟩
                · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
                  have htU : t ∈ Ur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
                  refine Finset.mem_image.mpr ⟨t - 2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, (ht_forb t (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2).2⟩,
                    by rw [hpar_sub2]; exact (Finset.mem_filter.mp ht).2⟩, htoM_sub2 t htU⟩
              have hle := le_trans (Finset.card_le_card hsub) Finset.card_image_le
              omega
            have h1 : 2 * Ssr.card + 1 + Rsr.card ≤ M := by omega
            have h2 : 2 * Ttr.card + 1 + Rtr.card ≤ M := by omega
            have hS1 : 1 ≤ Ssr.card := by omega
            have hT1 : 1 ≤ Ttr.card := by omega
            have h2S : 2 * Ssr.card ≤ M - 1 := by omega
            have h2T : 2 * Ttr.card ≤ M - 1 := by omega
            have h1M : 1 ≤ M := by omega
            zify [h1M, h2S, h2T] at hEr_le h1 h2 hS1 hT1 hM5 ⊢
            set aZ : ℤ := (M : ℤ) - 1 - 2 * Ssr.card
            set bZ : ℤ := (M : ℤ) - 1 - 2 * Ttr.card
            have ha0 : 0 ≤ aZ := by omega
            have hb0 : 0 ≤ bZ := by omega
            have ha3 : 0 ≤ (M : ℤ) - 3 - aZ := by omega
            have hb3 : 0 ≤ (M : ℤ) - 3 - bZ := by omega
            have hpos1 : 0 ≤ ((M : ℤ) - 3 - aZ) * bZ := mul_nonneg ha3 hb0
            have hpos2 : 0 ≤ ((M : ℤ) - 3 - bZ) * aZ := mul_nonneg hb3 ha0
            have hpos3 : 0 ≤ ((M : ℤ) - 5) * (aZ + bZ) := mul_nonneg (by omega) (by omega)
            nlinarith
    have hE0 := hpar_bound 0 (by omega)
    have hE1 := hpar_bound 1 (by omega)
    have hEpart : E.card = (E.filter (fun p => (p.1 + p.2).val % 2 = 0)).card +
        (E.filter (fun p => (p.1 + p.2).val % 2 = 1)).card := by
      have hdj : Disjoint (E.filter (fun p => (p.1 + p.2).val % 2 = 0))
          (E.filter (fun p => (p.1 + p.2).val % 2 = 1)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
      have hun : E.filter (fun p => (p.1 + p.2).val % 2 = 0) ∪
          E.filter (fun p => (p.1 + p.2).val % 2 = 1) = E := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hp; by_cases h0 : (p.1 + p.2).val % 2 = 0
          · exact Or.inl ⟨hp, h0⟩
          · exact Or.inr ⟨hp, by omega⟩
      calc E.card = (E.filter (fun p => (p.1 + p.2).val % 2 = 0) ∪
              E.filter (fun p => (p.1 + p.2).val % 2 = 1)).card := by rw [hun]
        _ = _ := Finset.card_union_of_disjoint hdj
    by_cases hL4 : L % 4 = 0
    · have hM2 : M % 2 = 0 := by omega
      simp only [hL4, ↓reduceIte]; simp only [hM2, ↓reduceIte] at hE0 hE1
      nlinarith
    · have hM2 : M % 2 ≠ 0 := by omega
      simp only [hL4, hL_odd, ↓reduceIte]; simp only [hM2, ↓reduceIte] at hE0 hE1
      have hL2 : L - 2 = 2 * (M - 1) := by omega
      rw [hL2]; nlinarith

private lemma equal_cycle_cross_bound (m : ℕ) (hm : 6 ≤ m) :
    let L := m + 1
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      2 * (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if L % 4 = 0 then L * L else if L % 2 = 1 then (L - 1) * (L - 1) else (L - 2) * (L - 2) := by
  intro L G hbip hC1a hC1b hC2a hC2b hno2m
  letI : NeZero L := ⟨by omega⟩
  -- Helper: bound `E_21 := {(x, y) ∈ ZMod L × ZMod L | G.Adj (inl (L + x)) (inr y)}` for ANY such `G`!
  have hhalf : ∀ G0 : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ i : Fin L, G0.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G0.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G0.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G0.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G0) →
      4 * (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        L ≤ p.1.val ∧ p.2.val < L ∧ G0.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if L % 4 = 0 then L * L else if L % 2 = 1 then (L - 1) * (L - 1) else (L - 2) * (L - 2) := by
    intro G0 h1a h1b h2a h2b hno
    let E : Finset (ZMod L × ZMod L) := Finset.univ.filter fun p =>
      G0.Adj (Sum.inl ⟨L + p.1.val, by have := ZMod.val_lt p.1; omega⟩)
             (Sum.inr ⟨p.2.val, by have := ZMod.val_lt p.2; omega⟩)
    have hcard : (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        L ≤ p.1.val ∧ p.2.val < L ∧ G0.Adj (Sum.inl p.1) (Sum.inr p.2)).card = E.card := by
      symm
      refine Finset.card_bij (fun p _ => (⟨L + p.1.val, by have := ZMod.val_lt p.1; omega⟩,
        ⟨p.2.val, by have := ZMod.val_lt p.2; omega⟩)) ?_ ?_ ?_
      · intro p hp; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨by omega, ZMod.val_lt p.2, hp⟩
      · intro p1 _ p2 _ heq
        have h1 : L + p1.1.val = L + p2.1.val := Fin.mk.inj (Prod.mk.inj heq).1
        have h2 : p1.2.val = p2.2.val := Fin.mk.inj (Prod.mk.inj heq).2
        exact Prod.ext (ZMod.val_injective L (by omega)) (ZMod.val_injective L h2)
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(((q.1.val - L : ℕ) : ZMod L), ((q.2.val : ℕ) : ZMod L)), ?_, ?_⟩
        · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : (((q.1.val - L : ℕ) : ZMod L).val) = q.1.val - L :=
            ZMod.val_natCast_of_lt (by have := q.1.isLt; omega)
          have h2 : (((q.2.val : ℕ) : ZMod L).val) = q.2.val := ZMod.val_natCast_of_lt hq.2.1
          have h1' : (⟨L + ((q.1.val - L : ℕ) : ZMod L).val, by have := ZMod.val_lt ((q.1.val - L : ℕ) : ZMod L); omega⟩ : Fin (L + L)) = q.1 :=
            Fin.ext (by dsimp only; rw [h1]; omega)
          have h2' : (⟨((q.2.val : ℕ) : ZMod L).val, by have := ZMod.val_lt ((q.2.val : ℕ) : ZMod L); omega⟩ : Fin (L + L)) = q.2 :=
            Fin.ext (by dsimp only; rw [h2])
          rw [h1', h2']; exact hq.2.2
        · apply Prod.ext <;> apply Fin.ext <;> dsimp only
          · rw [ZMod.val_natCast_of_lt (by have := q.1.isLt; omega)]; omega
          · rw [ZMod.val_natCast_of_lt hq.2.1]
    rw [hcard]
    refine diag_forb_card_le (by omega) E ?_ ?_
    · intro s hs2
      obtain ⟨p1, hp1, p2, hp2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (E.filter (fun p => p.1 + p.2 = s)).card)
      have hp1E := (Finset.mem_filter.mp hp1).1; have hp1s := (Finset.mem_filter.mp hp1).2
      have hp2E := (Finset.mem_filter.mp hp2).1; have hp2s := (Finset.mem_filter.mp hp2).2
      have he1 := (Finset.mem_filter.mp hp1E).2; have he2 := (Finset.mem_filter.mp hp2E).2
      constructor
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hq
        have hqE := (Finset.mem_filter.mp hq).1; have hqs := (Finset.mem_filter.mp hq).2
        have hqe := (Finset.mem_filter.mp hqE).2
        have h1 := two_edge_forb_s hm G0 h1a h1b h2a h2b hno q.1 q.2 p1.1 p1.2 hqe he1 (by rw [hp1s, hqs]; ring)
        have h2 := two_edge_forb_s hm G0 h1a h1b h2a h2b hno q.1 q.2 p2.1 p2.2 hqe he2 (by rw [hp2s, hqs]; ring)
        exact hne (Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm))
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hq
        have hqE := (Finset.mem_filter.mp hq).1; have hqs := (Finset.mem_filter.mp hq).2
        have hqe := (Finset.mem_filter.mp hqE).2
        have h1 := two_edge_forb_s hm G0 h1a h1b h2a h2b hno p1.1 p1.2 q.1 q.2 he1 hqe (by rw [hp1s, hqs]; ring)
        have h2 := two_edge_forb_s hm G0 h1a h1b h2a h2b hno p2.1 p2.2 q.1 q.2 he2 hqe (by rw [hp2s, hqs]; ring)
        exact hne (Prod.ext (by linear_combination h2.1 - h1.1) (by linear_combination h2.2 - h1.2))
    · intro t ht2
      obtain ⟨p1, hp1, p2, hp2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (E.filter (fun p => p.1 - p.2 = t)).card)
      have hp1E := (Finset.mem_filter.mp hp1).1; have hp1t := (Finset.mem_filter.mp hp1).2
      have hp2E := (Finset.mem_filter.mp hp2).1; have hp2t := (Finset.mem_filter.mp hp2).2
      have he1 := (Finset.mem_filter.mp hp1E).2; have he2 := (Finset.mem_filter.mp hp2E).2
      constructor
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hq
        have hqE := (Finset.mem_filter.mp hq).1; have hqt := (Finset.mem_filter.mp hq).2
        have hqe := (Finset.mem_filter.mp hqE).2
        have h1 := two_edge_forb_t hm G0 h1a h1b h2a h2b hno q.1 q.2 p1.1 p1.2 hqe he1 (by rw [hp1t, hqt]; ring)
        have h2 := two_edge_forb_t hm G0 h1a h1b h2a h2b hno q.1 q.2 p2.1 p2.2 hqe he2 (by rw [hp2t, hqt]; ring)
        exact hne (Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm))
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hq
        have hqE := (Finset.mem_filter.mp hq).1; have hqt := (Finset.mem_filter.mp hq).2
        have hqe := (Finset.mem_filter.mp hqE).2
        have h1 := two_edge_forb_t hm G0 h1a h1b h2a h2b hno p1.1 p1.2 q.1 q.2 he1 hqe (by rw [hp1t, hqt]; ring)
        have h2 := two_edge_forb_t hm G0 h1a h1b h2a h2b hno p2.1 p2.2 q.1 q.2 he2 hqe (by rw [hp2t, hqt]; ring)
        exact hne (Prod.ext (by linear_combination h2.1 - h1.1) (by linear_combination h2.2 - h1.2))
  -- Apply `hhalf` directly to `G` and to `G_swap` (swapping the two cycles `0..L-1 ↔ L..2L-1`)!
  have hE21 := hhalf G hC1a hC1b hC2a hC2b hno2m
  let sw : Fin (L + L) → Fin (L + L) := fun i =>
    if h : i.val < L then ⟨L + i.val, by omega⟩ else ⟨i.val - L, by have := i.isLt; omega⟩
  have hsw_inv : ∀ i, sw (sw i) = i := fun i => by
    dsimp only [sw]
    by_cases hi : i.val < L
    · rw [dif_pos hi]; dsimp only; rw [dif_neg (by omega)]; apply Fin.ext; dsimp only; omega
    · rw [dif_neg hi]; dsimp only; rw [dif_pos (by have := i.isLt; omega)]; apply Fin.ext; dsimp only; omega
  let swV : Fin (L + L) ⊕ Fin (L + L) → Fin (L + L) ⊕ Fin (L + L) := fun
    | Sum.inl i => Sum.inl (sw i)
    | Sum.inr j => Sum.inr (sw j)
  have hswV_inj : Function.Injective swV := fun u v h => by
    cases u <;> cases v <;> simp only [swV] at h
    · exact congrArg Sum.inl (by have := congrArg sw (Sum.inl.inj h); rwa [hsw_inv, hsw_inv] at this)
    · cases h
    · cases h
    · exact congrArg Sum.inr (by have := congrArg sw (Sum.inr.inj h); rwa [hsw_inv, hsw_inv] at this)
  let Gsw : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)) :=
    { Adj := fun u v => G.Adj (swV u) (swV v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hE12_sw := hhalf Gsw
    (fun i => by
      show G.Adj (Sum.inl (sw _)) (Sum.inr (sw _))
      have h1 : sw ⟨i.val, by omega⟩ = ⟨L + i.val, by omega⟩ := by dsimp only [sw]; rw [dif_pos i.isLt]
      rw [h1]; exact hC2a i)
    (fun i => by
      show G.Adj (Sum.inr (sw _)) (Sum.inl (sw _))
      have h1 : sw ⟨i.val, by omega⟩ = ⟨L + i.val, by omega⟩ := by dsimp only [sw]; rw [dif_pos i.isLt]
      have h2 : sw ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩ =
          ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩ := by
        dsimp only [sw]; rw [dif_pos (Nat.mod_lt _ (by omega))]
      rw [h1, h2]; exact hC2b i)
    (fun i => by
      show G.Adj (Sum.inl (sw _)) (Sum.inr (sw _))
      have h1 : sw ⟨L + i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
        dsimp only [sw]; rw [dif_neg (by omega)]; exact Fin.ext (by dsimp only; omega)
      rw [h1]; exact hC1a i)
    (fun i => by
      show G.Adj (Sum.inr (sw _)) (Sum.inl (sw _))
      have h1 : sw ⟨L + i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
        dsimp only [sw]; rw [dif_neg (by omega)]; exact Fin.ext (by dsimp only; omega)
      have h2 : sw ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩ =
          ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩ := by
        dsimp only [sw]; rw [dif_neg (by omega)]; exact Fin.ext (by dsimp only; omega)
      rw [h1, h2]; exact hC1b i)
    (fun h => hno2m (h.trans ⟨⟨⟨swV, fun h1 => h1⟩, hswV_inj⟩⟩))
  have hE12_eq : (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
      p.1.val < L ∧ L ≤ p.2.val ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        L ≤ p.1.val ∧ p.2.val < L ∧ Gsw.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    refine Finset.card_bij (fun p _ => (sw p.1, sw p.2)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨?_, ?_, ?_⟩
      · change L ≤ (sw p.1).val; dsimp only [sw]; rw [dif_pos hp.1]; dsimp only; omega
      · change (sw p.2).val < L; dsimp only [sw]; rw [dif_neg (by omega)]; dsimp only; have := p.2.isLt; omega
      · show G.Adj (Sum.inl (sw (sw p.1))) (Sum.inr (sw (sw p.2))); rw [hsw_inv, hsw_inv]; exact hp.2.2
    · intro p1 _ p2 _ heq
      have h1 := congrArg sw (congrArg Prod.fst heq); rw [hsw_inv, hsw_inv] at h1
      have h2 := congrArg sw (congrArg Prod.snd heq); rw [hsw_inv, hsw_inv] at h2
      exact Prod.ext h1 h2
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(sw q.1, sw q.2), ?_, Prod.ext (hsw_inv q.1) (hsw_inv q.2)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, hq.2.2⟩
      · change (sw q.1).val < L; dsimp only [sw]; rw [dif_neg (by omega)]; dsimp only; have := q.1.isLt; omega
      · change L ≤ (sw q.2).val; dsimp only [sw]; rw [dif_pos hq.2.1]; dsimp only; omega
  have hpart : (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
      ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        p.1.val < L ∧ L ≤ p.2.val ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        L ≤ p.1.val ∧ p.2.val < L ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  omega

end Erdos556FiniteEngines


theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 :=
  ⟨⟨fun D a b u_min hD huminD hab G hbip u humin hlt =>
      Erdos556EvenH4H4H3.top2_core_exists D a b u_min hD huminD hab G hbip u humin hlt,
    fun D a b u_min hD huminD G hbip u K E hEK hK'3 humin heps1 hKlt =>
      Erdos556EvenH4H4H3.top2_exact_cancel D a b u_min hD huminD G hbip u K E hEK hK'3 humin heps1 hKlt⟩,
   ⟨fun L d _ hL hd S T hS hT hSf hTf =>
      ⟨fun k hk_hi hk_lt ⟨a, ha⟩ =>
        (Erdos556FiniteEngines.h33_zmod_parts hL hd S T hS hT hSf hTf k (by omega) hk_lt a ha).1 hk_hi,
       fun k hk_lo hk_hi hk_lt ⟨a, ha⟩ =>
        (Erdos556FiniteEngines.h33_zmod_parts hL hd S T hS hT hSf hTf k hk_lo hk_lt a ha).2 hk_hi,
       fun hd1 h3 hm3 =>
        Erdos556FiniteEngines.two_path_d1 S T
          (fun x hx => by simpa using hSf x hx 2 (by omega) (by omega))
          (fun y hy => by simpa using hTf y hy 2 (by omega) (by omega)) h3 hm3,
       fun hd2 h3 h4 hm3 hm4 =>
        Erdos556FiniteEngines.two_path_d2 S T
          (fun x hx => by simpa using hSf x hx 2 (by omega) (by omega))
          (fun x hx => by simpa using hSf x hx 3 (by omega) (by omega))
          (fun y hy => by simpa using hTf y hy 2 (by omega) (by omega))
          (fun y hy => by simpa using hTf y hy 3 (by omega) (by omega)) h3 h4 hm3 hm4⟩,
    fun m hm => Erdos556FiniteEngines.equal_cycle_cross_bound m hm,
    fun D a b u_min hD huminD hab G hbip u humin hlt =>
      Erdos556EvenH4H4H3.top1_core_exists D a b u_min hD huminD hab G hbip u humin hlt⟩⟩
