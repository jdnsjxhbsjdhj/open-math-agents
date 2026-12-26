import OMAStatements.S_minimum_wiener_cubic_diameter_plus_one
import Mathlib

/-!
Reduction of `minimum-wiener-cubic-diameter-plus-one` by solving `n = 4`
directly (`K₄`), constructing the prism graph `C_{n/2} □ K₂` to prove that
connected cubic graphs exist for every even `n ≥ 6`, establishing the Moore
bound `n ≥ 12 → 3 ≤ D n`, and splitting the remaining orders into:
* `H1`: the finite diameter-two range `6 ≤ n ≤ 10` (`Even n`);
* `H2`: orders `n ≥ 12` (`Even n`), where `3 ≤ D n` is proved.
-/

namespace OMA.R_minimum_wiener_cubic_diameter_plus_one_R1

open OMA.S_minimum_wiener_cubic_diameter_plus_one
open Classical

private lemma connCubic_four : ConnCubic (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨SimpleGraph.connected_top, fun v => ?_⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hN : @SimpleGraph.neighborFinset _ (⊤ : SimpleGraph (Fin 4)) v _ = Finset.univ.erase v := by
    ext w; simp [ne_comm]
  convert (show (Finset.univ.erase v).card = 3 by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]) using 2
  ext w; simp [ne_comm]

private lemma case_four : ∃ G : SimpleGraph (Fin 4), ConnCubic G ∧
    (∀ H : SimpleGraph (Fin 4), ConnCubic H → wiener G ≤ wiener H) ∧ G.diam ≤ D 4 + 1 := by
  refine ⟨⊤, connCubic_four, ?_, ?_⟩
  · intro H hH
    have heq : H = ⊤ := by
      ext u v
      simp only [SimpleGraph.top_adj]
      constructor
      · exact H.ne_of_adj
      · intro huv
        have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := fun w hw =>
          Finset.mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset u w).mp hw)).symm, Finset.mem_univ w⟩
        have hcard : (H.neighborFinset u).card = (Finset.univ.erase u).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hH.2 u, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, Fintype.card_fin]
        have heq_set : H.neighborFinset u = Finset.univ.erase u :=
          Finset.eq_of_subset_of_card_le hsub hcard.ge
        have hvmem : v ∈ H.neighborFinset u := by
          rw [heq_set]
          exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        exact (H.mem_neighborFinset u v).mp hvmem
    rw [heq]
  · have hdiam_eq : ∀ H : SimpleGraph (Fin 4), ConnCubic H → H.diam = (⊤ : SimpleGraph (Fin 4)).diam := by
      intro H hH
      have heq : H = ⊤ := by
        ext u v
        simp only [SimpleGraph.top_adj]
        constructor
        · exact H.ne_of_adj
        · intro huv
          have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := fun w hw =>
            Finset.mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset u w).mp hw)).symm, Finset.mem_univ w⟩
          have hcard : (H.neighborFinset u).card = (Finset.univ.erase u).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hH.2 u, Finset.card_erase_of_mem (Finset.mem_univ u),
              Finset.card_univ, Fintype.card_fin]
          have heq_set : H.neighborFinset u = Finset.univ.erase u :=
            Finset.eq_of_subset_of_card_le hsub hcard.ge
          have hvmem : v ∈ H.neighborFinset u := by
            rw [heq_set]
            exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          exact (H.mem_neighborFinset u v).mp hvmem
      rw [heq]
    have hD : D 4 = (⊤ : SimpleGraph (Fin 4)).diam := by
      apply le_antisymm
      · exact Nat.sInf_le ⟨⊤, connCubic_four, rfl⟩
      · refine le_csInf ⟨_, ⊤, connCubic_four, rfl⟩ ?_
        rintro d ⟨H, hH, rfl⟩
        exact (hdiam_eq H hH).ge
    omega

/-- The prism graph `C_m □ K₂` on `Fin (2 * m)`, with vertex `i < m` on the first cycle and
vertex `i + m` on the second cycle. -/
private def prismAdj (m : ℕ) (u v : Fin (2 * m)) : Prop :=
  (u.val < m ∧ v.val < m ∧ ((u.val + 1) % m = v.val ∨ (v.val + 1) % m = u.val)) ∨
  (m ≤ u.val ∧ m ≤ v.val ∧ (((u.val - m + 1) % m = v.val - m) ∨ ((v.val - m + 1) % m = u.val - m))) ∨
  (u.val < m ∧ v.val = u.val + m) ∨
  (v.val < m ∧ u.val = v.val + m)

private def prism (m : ℕ) (hm : 3 ≤ m) : SimpleGraph (Fin (2 * m)) where
  Adj := prismAdj m
  symm := ⟨by
    intro u v h
    rcases h with ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact .inl ⟨hv, hu, h.symm⟩
    · exact .inr (.inl ⟨hv, hu, h.symm⟩)
    · exact .inr (.inr (.inr ⟨hu, hv⟩))
    · exact .inr (.inr (.inl ⟨hv, hu⟩))⟩
  loopless := ⟨by
    intro u h
    have mod_ne : ∀ a : ℕ, a < m → (a + 1) % m ≠ a := by
      intro a ha
      by_cases hlt : a + 1 < m
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have heq : a + 1 = m := by omega
        rw [heq, Nat.mod_self]; omega
    rcases h with ⟨hu, _, h | h⟩ | ⟨hu, _, h | h⟩ | ⟨hu, h⟩ | ⟨hu, h⟩
    · exact mod_ne u.val hu h
    · exact mod_ne u.val hu h
    · exact mod_ne (u.val - m) (by omega) h
    · exact mod_ne (u.val - m) (by omega) h
    · omega
    · omega⟩

private lemma prism_connCubic (m : ℕ) (hm : 3 ≤ m) : ConnCubic (prism m hm) := by
  let G := prism m hm
  have add1_ne_sub1 : ∀ a : ℕ, a < m → (a + 1) % m ≠ (a + m - 1) % m := by
    intro a ha heq
    have h1 : (a + 1) % m = if a + 1 < m then a + 1 else 0 := by
      by_cases h : a + 1 < m
      · rw [if_pos h, Nat.mod_eq_of_lt h]
      · rw [if_neg h, show a + 1 = m by omega, Nat.mod_self]
    have h2 : (a + m - 1) % m = if a = 0 then m - 1 else a - 1 := by
      by_cases h : a = 0
      · rw [if_pos h, h]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
      · rw [if_neg h, show a + m - 1 = (a - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at heq
    split_ifs at heq <;> omega
  have succ_eq_iff : ∀ a b : ℕ, a < m → b < m → ((b + 1) % m = a ↔ b = (a + m - 1) % m) := by
    intro a b ha hb
    have h1 : (b + 1) % m = if b + 1 < m then b + 1 else 0 := by
      by_cases h : b + 1 < m
      · rw [if_pos h, Nat.mod_eq_of_lt h]
      · rw [if_neg h, show b + 1 = m by omega, Nat.mod_self]
    have h2 : (a + m - 1) % m = if a = 0 then m - 1 else a - 1 := by
      by_cases h : a = 0
      · rw [if_pos h, h]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
      · rw [if_neg h, show a + m - 1 = (a - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    split_ifs <;> omega
  have hreach_cycle : ∀ k : ℕ, (hk : k < m) → G.Reachable ⟨0, by omega⟩ ⟨k, Nat.lt_of_lt_of_le hk (by omega)⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      left
      refine ⟨show k < m by omega, hk, .inl ?_⟩
      change (k + 1) % m = k + 1
      exact Nat.mod_eq_of_lt hk
  have hreach0 : ∀ v : Fin (2 * m), G.Reachable ⟨0, by omega⟩ v := by
    intro v
    by_cases hv : v.val < m
    · exact hreach_cycle v.val hv
    · have hsub : v.val - m < m := by omega
      refine (hreach_cycle (v.val - m) hsub).trans (SimpleGraph.Adj.reachable ?_)
      right; right; left
      exact ⟨hsub, show v.val = v.val - m + m by omega⟩
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have hconn : G.Connected := ⟨fun u v => (hreach0 u).symm.trans (hreach0 v)⟩
  refine ⟨hconn, fun u => ?_⟩
  by_cases hu : u.val < m
  · have hlt1 : (u.val + 1) % m < m := Nat.mod_lt _ (by omega)
    have hlt2 : (u.val + m - 1) % m < m := Nat.mod_lt _ (by omega)
    let a : Fin (2 * m) := ⟨(u.val + 1) % m, by omega⟩
    let b : Fin (2 * m) := ⟨(u.val + m - 1) % m, by omega⟩
    let c : Fin (2 * m) := ⟨u.val + m, by omega⟩
    have hab : a ≠ b := by
      intro h; exact add1_ne_sub1 u.val hu (congrArg Fin.val h)
    have hac : a ≠ c := by
      intro h; have hv : (u.val + 1) % m = u.val + m := congrArg Fin.val h; omega
    have hbc : b ≠ c := by
      intro h; have hv : (u.val + m - 1) % m = u.val + m := congrArg Fin.val h; omega
    have hN : G.neighborFinset u = {a, b, c} := by
      ext v
      rw [G.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, G, prism, prismAdj]
      constructor
      · rintro (⟨_, hv, h1 | h2⟩ | ⟨hmu, _, _⟩ | ⟨_, hv⟩ | ⟨hv, huv⟩)
        · left; exact h1.symm
        · right; left; exact (succ_eq_iff u.val v.val hu hv).mp h2
        · omega
        · right; right; exact hv
        · omega
      · rintro (hv | hv | hv)
        · left
          have hv' : v.val = (u.val + 1) % m := hv
          exact ⟨hu, by omega, .inl hv'.symm⟩
        · left
          have hv' : v.val = (u.val + m - 1) % m := hv
          exact ⟨hu, by omega, .inr ((succ_eq_iff u.val v.val hu (by omega)).mpr hv')⟩
        · right; right; left
          exact ⟨hu, hv⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hN]
    simp [hab, hac, hbc]
  · let u0 : ℕ := u.val - m
    have hu0 : u0 < m := by omega
    have hlt1 : (u0 + 1) % m < m := Nat.mod_lt _ (by omega)
    have hlt2 : (u0 + m - 1) % m < m := Nat.mod_lt _ (by omega)
    let a : Fin (2 * m) := ⟨m + (u0 + 1) % m, by omega⟩
    let b : Fin (2 * m) := ⟨m + (u0 + m - 1) % m, by omega⟩
    let c : Fin (2 * m) := ⟨u0, by omega⟩
    have hab : a ≠ b := by
      intro h
      have hv : m + (u0 + 1) % m = m + (u0 + m - 1) % m := congrArg Fin.val h
      exact add1_ne_sub1 u0 hu0 (by omega)
    have hac : a ≠ c := by
      intro h; have hv : m + (u0 + 1) % m = u0 := congrArg Fin.val h; omega
    have hbc : b ≠ c := by
      intro h; have hv : m + (u0 + m - 1) % m = u0 := congrArg Fin.val h; omega
    have hN : G.neighborFinset u = {a, b, c} := by
      ext v
      rw [G.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, G, prism, prismAdj]
      constructor
      · rintro (⟨h1, _, _⟩ | ⟨_, hv, h1 | h2⟩ | ⟨h1, _⟩ | ⟨hv, huv⟩)
        · omega
        · left; dsimp only [a, u0]; omega
        · right; left
          have hbe := (succ_eq_iff u0 (v.val - m) hu0 (by omega)).mp h2
          dsimp only [b]; omega
        · omega
        · right; right; dsimp only [c, u0]; omega
      · rintro (hv | hv | hv)
        · right; left
          have hv' : v.val = m + (u0 + 1) % m := hv
          exact ⟨by omega, by omega, .inl (by change (u0 + 1) % m = v.val - m; omega)⟩
        · right; left
          have hv' : v.val = m + (u0 + m - 1) % m := hv
          refine ⟨by omega, by omega, .inr ?_⟩
          exact (succ_eq_iff u0 (v.val - m) hu0 (by omega)).mpr (by omega)
        · right; right; right
          have hv' : v.val = u0 := hv
          exact ⟨by omega, by omega⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hN]
    simp [hab, hac, hbc]

private lemma moore_bound_two {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (hG : ConnCubic G) (hdiam : G.diam ≤ 2) : n ≤ 10 := by
  let v0 : Fin n := ⟨0, by omega⟩
  let N1 : Finset (Fin n) := G.neighborFinset v0
  let N2 : Finset (Fin n) := N1.biUnion fun u => (G.neighborFinset u).erase v0
  have hcover : (Finset.univ : Finset (Fin n)) ⊆ insert v0 (N1 ∪ N2) := by
    intro w _
    have hd : G.dist v0 w ≤ 2 := by
      have hfin : G.ediam ≠ ⊤ := by
        have hsup : G.ediam < ⊤ := by
          unfold SimpleGraph.ediam
          refine iSup_lt_iff.mpr ⟨(n : ENat), ENat.natCast_lt_top n, fun x => iSup_le fun y => ?_⟩
          obtain ⟨p⟩ := hG.1.preconnected x y
          let q := p.toPath
          have hnd : q.1.support.length ≤ n := by
            have := q.2.support_nodup.length_le_card
            rwa [Fintype.card_fin] at this
          have hsupp : q.1.support.length = q.1.length + 1 := SimpleGraph.Walk.length_support q.1
          calc G.edist x y ≤ (q.1.length : ENat) := SimpleGraph.edist_le q.1
            _ ≤ (n : ENat) := by exact_mod_cast (by omega : q.1.length ≤ n)
        exact hsup.ne
      calc G.dist v0 w ≤ G.ediam.toNat := by
            have hle : G.edist v0 w ≤ G.ediam := SimpleGraph.edist_le_ediam
            have := ENat.toNat_le_toNat hle hfin
            simpa [SimpleGraph.dist] using this
        _ = G.diam := rfl
        _ ≤ 2 := hdiam
    obtain ⟨p, hp⟩ := hG.1.exists_walk_length_eq_dist v0 w
    have hlen : p.length ≤ 2 := by omega
    cases p with
    | nil => exact Finset.mem_insert_self _ _
    | cons h1 rest =>
      cases rest with
      | nil =>
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ((G.mem_neighborFinset v0 _).mpr h1))
      | cons h2 rest2 =>
        cases rest2 with
        | nil =>
          by_cases hw : w = v0
          · rw [hw]; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
            refine Finset.mem_biUnion.mpr ⟨_, (G.mem_neighborFinset v0 _).mpr h1, ?_⟩
            exact Finset.mem_erase.mpr ⟨hw, (G.mem_neighborFinset _ _).mpr h2⟩
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hlen
          omega
  have hN1 : N1.card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hG.2 v0]
  have hN2 : N2.card ≤ 6 := by
    calc N2.card ≤ ∑ u ∈ N1, ((G.neighborFinset u).erase v0).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ N1, 2 := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hmem : v0 ∈ G.neighborFinset u :=
          (G.mem_neighborFinset u v0).mpr ((G.mem_neighborFinset v0 u).mp hu).symm
        rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree, hG.2 u]
      _ = 6 := by simp [hN1]
  have htot := Finset.card_le_card hcover
  rw [Finset.card_univ, Fintype.card_fin] at htot
  have h1 := Finset.card_insert_le v0 (N1 ∪ N2)
  have h2 := Finset.card_union_le N1 N2
  omega

private lemma three_le_D {n : ℕ} (heven : Even n) (hn : 12 ≤ n) : 3 ≤ D n := by
  obtain ⟨m, hm⟩ := heven
  have hm3 : 3 ≤ m := by omega
  have hnm : 2 * m = n := by omega
  let P : SimpleGraph (Fin n) := (prism m hm3).comap (finCongr hnm.symm)
  have hP : ConnCubic P := by
    let e : P ≃g prism m hm3 := {
      toEquiv := finCongr hnm.symm
      map_rel_iff' := Iff.rfl
    }
    refine ⟨e.connected_iff.mpr (prism_connCubic m hm3).1, fun v => ?_⟩
    have hcard : (P.neighborFinset v).card = ((prism m hm3).neighborFinset (e v)).card := by
      refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
      · intro w hw
        exact ((prism m hm3).mem_neighborFinset (e v) (e w)).mpr
          (e.map_rel_iff.mpr ((P.mem_neighborFinset v w).mp hw))
      · intro w1 _ w2 _ h; exact e.injective h
      · intro w hw
        refine ⟨e.symm w, (P.mem_neighborFinset v (e.symm w)).mpr
          (e.map_rel_iff.mp (by simpa using ((prism m hm3).mem_neighborFinset (e v) w).mp hw)),
          e.apply_symm_apply w⟩
    have hdegP : P.degree v = ((prism m hm3).degree (e v)) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact hcard
    convert hdegP.trans ((prism_connCubic m hm3).2 (e v))
  refine le_csInf ⟨P.diam, P, hP, rfl⟩ ?_
  rintro d ⟨G, hG, rfl⟩
  by_contra hlt
  have h10 := moore_bound_two (by omega) G hG (by omega)
  omega

/-- Finite diameter-two orders `6 ≤ n ≤ 10` (`Even n`). -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 6 ≤ n → n ≤ 10 → ∃ G : SimpleGraph (Fin n), ConnCubic G ∧
    (∀ H : SimpleGraph (Fin n), ConnCubic H → wiener G ≤ wiener H) ∧ G.diam ≤ D n + 1

/-- Orders `n ≥ 12` (`Even n`), where `3 ≤ D n` by the Moore bound. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 12 ≤ n → 3 ≤ D n → ∃ G : SimpleGraph (Fin n), ConnCubic G ∧
    (∀ H : SimpleGraph (Fin n), ConnCubic H → wiener G ≤ wiener H) ∧ G.diam ≤ D n + 1

theorem main : H1 → H2 → type_of% @OMA.S_minimum_wiener_cubic_diameter_plus_one.main := by
  intro h1 h2 n heven hn
  by_cases h4 : n = 4
  · subst h4; exact case_four
  · have h6 : 6 ≤ n := by
      rcases heven with ⟨k, hk⟩
      omega
    by_cases h10 : n ≤ 10
    · exact h1 n heven h6 h10
    · have h12 : 12 ≤ n := by
        rcases heven with ⟨k, hk⟩
        omega
      exact h2 n heven h12 (three_le_D heven h12)

end OMA.R_minimum_wiener_cubic_diameter_plus_one_R1
