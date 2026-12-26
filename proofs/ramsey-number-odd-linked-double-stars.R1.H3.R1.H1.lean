import OMAReductions.R_ramsey_number_odd_linked_double_stars_R1_H3_R1
import Mathlib

namespace OMA.P_ramsey_number_odd_linked_double_stars_R1_H3_R1_H1

open SimpleGraph Finset
open scoped Classical

private def HasCycleWithLeaves {V : Type*} (G : SimpleGraph V) (k l : ℕ) : Prop :=
  ∃ f : Fin (2 * k) ↪ V,
    (∀ i j : Fin (2 * k), j.val = (i.val + 1) % (2 * k) → G.Adj (f i) (f j)) ∧
    ∃ L : Finset V,
      l ≤ L.card ∧ ∀ u ∈ L, (∀ i : Fin (2 * k), f i ≠ u) ∧
        ∀ z : Fin (2 * k), z.val = 0 → G.Adj (f z) u

private def IsPath {V : Type*} (G : SimpleGraph V) (P : List V) : Prop :=
  P.Nodup ∧ ∀ (i : ℕ) (hi : i + 1 < P.length), G.Adj P[i] P[i + 1]

private def IsCycle {V : Type*} (G : SimpleGraph V) (C : List V) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧
    ∀ (i : ℕ) (hi : i < C.length), G.Adj C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))

private noncomputable def degIn {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

private lemma degIn_congr_set {V : Type*} {G : SimpleGraph V} {S T : Finset V} {v : V}
    (h : S = T) : degIn G S v = degIn G T v := by
  subst h; rfl

private lemma degIn_le_card {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    degIn G S v ≤ S.card :=
  Finset.card_filter_le S _

private lemma degIn_le_card_sub_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) {v : V} (hv : v ∈ S) : degIn G S v ≤ S.card - 1 := by
  have hsub : S.filter (G.Adj v) ⊆ S.erase v := by
    intro u hu
    rw [Finset.mem_filter] at hu
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, hu.1⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem hv] at this

private lemma degIn_eq_zero_of_forall_not_adj {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {v : V} (h : ∀ u ∈ S, ¬ G.Adj v u) : degIn G S v = 0 := by
  unfold degIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact h

private lemma cycle_to_HasCycleWithLeaves {V : Type*} {G : SimpleGraph V} {k l : ℕ}
    (hk : 2 ≤ k) {C : List V} (hC : IsCycle G C) (hLen : C.length = 2 * k)
    {L : Finset V} (hLcard : l ≤ L.card)
    (hL : ∀ u ∈ L, u ∉ C ∧ G.Adj (C[0]'(by omega)) u) :
    HasCycleWithLeaves G k l := by
  refine ⟨⟨fun i => C[i.val]'(by omega), ?_⟩, ?_, L, hLcard, ?_⟩
  · intro i j hij
    have := List.Nodup.getElem_inj_iff hC.2.1 |>.mp hij
    exact Fin.ext this
  · intro i j hij
    have h := hC.2.2 i.val (by omega)
    have hidx : (i.val + 1) % C.length = j.val := by rw [hLen]; exact hij.symm
    change G.Adj (C[i.val]'(by omega)) (C[j.val]'(by omega))
    simpa [hidx] using h
  · intro u hu
    obtain ⟨hnmem, hadj⟩ := hL u hu
    refine ⟨?_, ?_⟩
    · intro i heq
      apply hnmem
      rw [← heq]
      exact List.getElem_mem _
    · intro z hz
      change G.Adj (C[z.val]'(by omega)) u
      have h0 : C[z.val]'(by omega) = C[0]'(by omega) := by congr 1
      simpa [h0] using hadj

private lemma IsPath.nil {V : Type*} {G : SimpleGraph V} : IsPath G [] :=
  ⟨List.nodup_nil, fun _ h => by simp at h⟩

private lemma IsPath.singleton {V : Type*} {G : SimpleGraph V} (v : V) : IsPath G [v] :=
  ⟨List.nodup_singleton v, fun _ h => by simp at h⟩

private lemma IsPath.take {V : Type*} {G : SimpleGraph V} {P : List V}
    (hP : IsPath G P) (n : ℕ) : IsPath G (P.take n) := by
  refine ⟨hP.1.sublist (List.take_sublist n P), fun i hi => ?_⟩
  rw [List.length_take] at hi
  rw [List.getElem_take, List.getElem_take]
  exact hP.2 i (by omega)

private lemma IsPath.drop {V : Type*} {G : SimpleGraph V} {P : List V}
    (hP : IsPath G P) (n : ℕ) : IsPath G (P.drop n) := by
  refine ⟨hP.1.sublist (List.drop_sublist n P), fun i hi => ?_⟩
  rw [List.length_drop] at hi
  rw [List.getElem_drop, List.getElem_drop]
  simpa [Nat.add_assoc] using hP.2 (n + i) (by omega)

private lemma IsPath.reverse {V : Type*} {G : SimpleGraph V} {P : List V}
    (hP : IsPath G P) : IsPath G P.reverse := by
  refine ⟨List.nodup_reverse.mpr hP.1, fun i hi => ?_⟩
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hlt : P.length - 1 - (i + 1) + 1 < P.length := by omega
  have h := hP.2 (P.length - 1 - (i + 1)) hlt
  have heq : P[P.length - 1 - (i + 1) + 1]'hlt = P[P.length - 1 - i]'(by omega) := by
    congr 1; omega
  rw [heq] at h
  exact h.symm

private lemma IsPath.append {V : Type*} {G : SimpleGraph V} {P Q : List V}
    (hP : IsPath G P) (hQ : IsPath G Q) (hPne : 0 < P.length) (hQne : 0 < Q.length)
    (hdisj : ∀ v ∈ P, v ∉ Q)
    (hadj : G.Adj (P[P.length - 1]'(by omega)) (Q[0]'hQne)) :
    IsPath G (P ++ Q) := by
  refine ⟨List.nodup_append.mpr ⟨hP.1, hQ.1, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩, ?_⟩
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < P.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact hP.2 i h1
  · by_cases h2 : i < P.length
    · have hi_eq : i = P.length - 1 := by omega
      rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      have h0 : Q[i + 1 - P.length]'(by omega) = Q[0]'hQne := by congr 1; omega
      rw [h0]
      simpa [hi_eq] using hadj
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have h := hQ.2 (i - P.length) (by omega)
      have hidx : i + 1 - P.length = i - P.length + 1 := by omega
      simpa [hidx] using h

private lemma IsPath.cons {V : Type*} {G : SimpleGraph V} {a : V} {P : List V}
    (hP : IsPath G P) (hPne : 0 < P.length) (hnmem : a ∉ P)
    (hadj : G.Adj a (P[0]'hPne)) : IsPath G (a :: P) := by
  simpa using IsPath.append (IsPath.singleton a) hP (by simp) hPne
    (fun v hv => by simp at hv; rwa [hv]) hadj

private lemma adj_congr {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (h : G.Adj a b) : G.Adj a' b' :=
  ha ▸ hb ▸ h

private lemma list_head_congr {α : Type*} {L₁ L₂ : List α} (hL : L₁ = L₂)
    (h1 : 0 < L₁.length) (h2 : 0 < L₂.length) : L₁[0]'h1 = L₂[0]'h2 := by
  subst hL; rfl

private lemma list_last_congr {α : Type*} {L₁ L₂ : List α} (hL : L₁ = L₂)
    (h1 : 0 < L₁.length) (h2 : 0 < L₂.length) :
    L₁[L₁.length - 1]'(by omega) = L₂[L₂.length - 1]'(by omega) := by
  subst hL; rfl

private lemma list_last_drop_one {α : Type*} {L : List α} (hL : 2 ≤ L.length) :
    (L.drop 1)[(L.drop 1).length - 1]'(by simp only [List.length_drop]; omega) =
    L[L.length - 1]'(by omega) := by
  simp only [List.getElem_drop, List.length_drop]; congr 1; omega

private lemma list_sum_map_length_eq_card {V : Type*} [DecidableEq V] (Qs : List (List V))
    (hnd : ∀ Q ∈ Qs, Q.Nodup)
    (hdisj : Qs.Pairwise (fun P Q => ∀ v, v ∈ P → v ∉ Q)) :
    (Qs.map List.length).sum = Qs.flatten.toFinset.card := by
  have hflat : Qs.flatten.Nodup := by
    induction Qs with
    | nil => simp
    | cons Q rest ih =>
      rw [List.pairwise_cons] at hdisj
      rw [List.flatten_cons, List.nodup_append]
      refine ⟨hnd Q (by simp), ih (fun R hR => hnd R (by simp [hR])) hdisj.2, ?_⟩
      intro a ha b hb hab
      subst hab
      rw [List.mem_flatten] at hb
      obtain ⟨R, hR, haR⟩ := hb
      exact hdisj.1 R hR a ha haR
  rw [List.toFinset_card_of_nodup hflat, List.length_flatten]

private lemma card_filter_flatten_eq_sum {V : Type*} [DecidableEq V] (Qs : List (List V))
    (p : V → Prop) (hdisj : Qs.Pairwise (fun P Q => ∀ v, v ∈ P → v ∉ Q)) :
    (Qs.flatten.toFinset.filter p).card = (Qs.map (fun Q => (Q.toFinset.filter p).card)).sum := by
  induction Qs with
  | nil => simp
  | cons Q rest ih =>
    rw [List.pairwise_cons] at hdisj
    rw [List.flatten_cons, List.toFinset_append, Finset.filter_union, List.map_cons, List.sum_cons]
    have hd : Disjoint (Q.toFinset.filter p) (rest.flatten.toFinset.filter p) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_filter, List.mem_toFinset] at hv1 hv2
      rw [List.mem_flatten] at hv2
      obtain ⟨R, hR, hvR⟩ := hv2.1
      exact hdisj.1 R hR v hv1.1 hvR
    rw [Finset.card_union_of_disjoint hd, ih hdisj.2]

private lemma reg_card {k l : ℕ} {G : SimpleGraph (Fin (2 * k + 2 * l - 1))}
    (hReg : ∀ v : Fin (2 * k + 2 * l - 1),
      ∃ S : Finset (Fin (2 * k + 2 * l - 1)),
        S.card = k + l - 1 ∧ ∀ u, u ∈ S ↔ G.Adj v u)
    (v : Fin (2 * k + 2 * l - 1)) :
    (Finset.univ.filter (G.Adj v)).card = k + l - 1 := by
  obtain ⟨S, hSc, hSm⟩ := hReg v
  have heq : Finset.univ.filter (G.Adj v) = S := by
    ext u
    simp [hSm]
  rw [heq, hSc]

private lemma reg_compl {k l : ℕ} (hk : 3 ≤ k) (_hl : k ≤ l)
    {G : SimpleGraph (Fin (2 * k + 2 * l - 1))}
    (hReg : ∀ v : Fin (2 * k + 2 * l - 1),
      ∃ S : Finset (Fin (2 * k + 2 * l - 1)),
        S.card = k + l - 1 ∧ ∀ u, u ∈ S ↔ G.Adj v u) :
    ∀ v : Fin (2 * k + 2 * l - 1),
      ∃ S : Finset (Fin (2 * k + 2 * l - 1)),
        S.card = k + l - 1 ∧ ∀ u, u ∈ S ↔ Gᶜ.Adj v u := by
  intro v
  let A := Finset.univ.filter (G.Adj v)
  let S := (Finset.univ.erase v) \ A
  refine ⟨S, ?_, ?_⟩
  · have hsub : A ⊆ Finset.univ.erase v := by
      intro u hu
      rw [Finset.mem_filter] at hu
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, Finset.mem_univ u⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin, reg_card hReg v]
    omega
  · intro u
    simp only [S, A, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and, SimpleGraph.compl_adj]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩

section Partition

variable {k l : ℕ} {G : SimpleGraph (Fin (2 * k + 2 * l - 1))}

private lemma partition_props (hk : 3 ≤ k) (hl : k ≤ l)
    (hReg : ∀ v : Fin (2 * k + 2 * l - 1),
      ∃ S : Finset (Fin (2 * k + 2 * l - 1)),
        S.card = k + l - 1 ∧ ∀ u, u ∈ S ↔ G.Adj v u)
    (x : Fin (2 * k + 2 * l - 1)) :
    let A := Finset.univ.filter (G.Adj x)
    let B := (Finset.univ.erase x) \ A
    A.card = k + l - 1 ∧
    B.card = k + l - 1 ∧
    x ∉ A ∧ x ∉ B ∧
    Disjoint A B ∧
    A ∪ B = Finset.univ.erase x ∧
    (∀ b ∈ B, degIn G A b + degIn G B b = k + l - 1) ∧
    (∀ b ∈ B, 1 ≤ degIn G A b) ∧
    (∀ a ∈ A, degIn G A a + degIn G B a = k + l - 2) ∧
    (∀ a ∈ A, degIn G B a ≤ k + l - 2) ∧
    (∑ b ∈ B, degIn G B b = (∑ a ∈ A, degIn G A a) + (k + l - 1)) := by
  intro A B
  have hAcard : A.card = k + l - 1 := reg_card hReg x
  have hAsub : A ⊆ Finset.univ.erase x := by
    intro u hu
    rw [Finset.mem_filter] at hu
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, Finset.mem_univ u⟩
  have hBcard : B.card = k + l - 1 := by
    rw [Finset.card_sdiff_of_subset hAsub, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin, hAcard]
    omega
  have hxA : x ∉ A := by simp [A]
  have hxB : x ∉ B := by simp [B]
  have hABdisj : Disjoint A B := disjoint_sdiff_self_right
  have hABunion : A ∪ B = Finset.univ.erase x := Finset.union_sdiff_of_subset hAsub
  have hdegB_sum : ∀ b ∈ B, degIn G A b + degIn G B b = k + l - 1 := by
    intro b hb
    unfold degIn
    rw [← Finset.card_union_of_disjoint (hABdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ← Finset.filter_union, hABunion]
    have hx_not : ¬ G.Adj b x := by
      have := (Finset.mem_sdiff.mp hb).2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact fun h => this h.symm
    have heq : (Finset.univ.erase x).filter (G.Adj b) = Finset.univ.filter (G.Adj b) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun hux => hx_not (hux ▸ h), h⟩⟩
    rw [heq, reg_card hReg b]
  have hdegBA_pos : ∀ b ∈ B, 1 ≤ degIn G A b := by
    intro b hb
    have h1 := hdegB_sum b hb
    have h2 := degIn_le_card_sub_one G B hb
    omega
  have hdegA_sum : ∀ a ∈ A, degIn G A a + degIn G B a = k + l - 2 := by
    intro a ha
    unfold degIn
    rw [← Finset.card_union_of_disjoint (hABdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ← Finset.filter_union, hABunion]
    have hx_adj : G.Adj a x := ((Finset.mem_filter.mp ha).2).symm
    have heq : (Finset.univ.erase x).filter (G.Adj a) = (Finset.univ.filter (G.Adj a)).erase x := by
      ext u
      simp [and_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_adj⟩),
      reg_card hReg a]
    omega
  have hdegAB_le : ∀ a ∈ A, degIn G B a ≤ k + l - 2 := by
    intro a ha
    have := hdegA_sum a ha
    omega
  have hdc : ∑ b ∈ B, degIn G A b = ∑ a ∈ A, degIn G B a := by
    calc ∑ b ∈ B, degIn G A b
        = ∑ b ∈ B, ∑ a ∈ A, if G.Adj b a then 1 else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          unfold degIn
          rw [Finset.card_filter]
      _ = ∑ a ∈ A, ∑ b ∈ B, if G.Adj b a then 1 else 0 := Finset.sum_comm
      _ = ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [G.adj_comm]
      _ = ∑ a ∈ A, degIn G B a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          unfold degIn
          rw [Finset.card_filter]
  have hsumB : ∑ b ∈ B, degIn G B b = (∑ a ∈ A, degIn G A a) + (k + l - 1) := by
    have h1 : (∑ b ∈ B, degIn G A b) + (∑ b ∈ B, degIn G B b) = (k + l - 1) * (k + l - 1) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hdegB_sum, Finset.sum_const, hBcard]
      simp
    have h2 : (∑ a ∈ A, degIn G A a) + (∑ a ∈ A, degIn G B a) = (k + l - 1) * (k + l - 2) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hdegA_sum, Finset.sum_const, hAcard]
      simp
    have hmul : (k + l - 1) * (k + l - 1) = (k + l - 1) * (k + l - 2) + (k + l - 1) := by
      have : k + l - 1 = (k + l - 2) + 1 := by omega
      rw [this]
      ring
    omega
  exact ⟨hAcard, hBcard, hxA, hxB, hABdisj, hABunion, hdegB_sum, hdegBA_pos,
    hdegA_sum, hdegAB_le, hsumB⟩

private lemma close_P2k3_distinct (hk : 3 ≤ k) (hl : k ≤ l)
    {x : Fin (2 * k + 2 * l - 1)}
    (hAcard : (Finset.univ.filter (G.Adj x)).card = k + l - 1)
    {P : List (Fin (2 * k + 2 * l - 1))}
    (hP : IsPath G P)
    (hPB : ∀ v ∈ P, v ∈ (Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x)))
    (hPlen : P.length = 2 * k - 3)
    {a₁ a₂ : Fin (2 * k + 2 * l - 1)}
    (ha₁ : a₁ ∈ (Finset.univ.filter (G.Adj x)).filter (G.Adj (P[0]'(by omega))))
    (ha₂ : a₂ ∈ (Finset.univ.filter (G.Adj x)).filter (G.Adj (P[2 * k - 4]'(by omega))))
    (hne : a₁ ≠ a₂) :
    HasCycleWithLeaves G k l := by
  let A := Finset.univ.filter (G.Adj x)
  let B := (Finset.univ.erase x) \ A
  have hABdisj : Disjoint A B := disjoint_sdiff_self_right
  have ha₁A : a₁ ∈ A := (Finset.mem_filter.mp ha₁).1
  have ha₂A : a₂ ∈ A := (Finset.mem_filter.mp ha₂).1
  have ha₁x : G.Adj x a₁ := (Finset.mem_filter.mp ha₁A).2
  have ha₂x : G.Adj x a₂ := (Finset.mem_filter.mp ha₂A).2
  have ha₁P0 : G.Adj a₁ (P[0]'(by omega)) := ((Finset.mem_filter.mp ha₁).2).symm
  have ha₂Pl : G.Adj (P[2 * k - 4]'(by omega)) a₂ := (Finset.mem_filter.mp ha₂).2
  have hnotA_P : ∀ a ∈ A, a ∉ P := fun a ha hPmem =>
    Finset.disjoint_left.mp hABdisj ha (hPB a hPmem)
  have hx_notP : x ∉ P := fun hPmem => by
    have := hPB x hPmem
    simp at this
  let C : List (Fin (2 * k + 2 * l - 1)) := x :: a₁ :: (P ++ [a₂])
  have hClen : C.length = 2 * k := by simp [C, hPlen]; omega
  have hCnd : C.Nodup := by
    simp only [C, List.nodup_cons, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, not_or, not_false_eq_true, and_true]
    refine ⟨⟨G.ne_of_adj ha₁x, hx_notP, G.ne_of_adj ha₂x⟩,
      ⟨hnotA_P a₁ ha₁A, hne⟩, ?_⟩
    rw [List.nodup_append]
    exact ⟨hP.1, List.nodup_singleton a₂, fun u hu v hv huv => by
      simp only [List.mem_singleton] at hv
      exact hnotA_P a₂ ha₂A (hv ▸ huv ▸ hu)⟩
  have hCget : ∀ (j : ℕ) (hj : j + 2 < C.length),
      C[j + 2]'hj = (P ++ [a₂])[j]'(by
        simp only [C, List.length_cons, List.length_append, List.length_singleton] at hj ⊢; omega) :=
    fun j hj => by simp [C]
  have hC : IsCycle G C := by
    refine ⟨by omega, hCnd, ?_⟩
    intro i hi
    have hik : i < 2 * k := by omega
    by_cases h0 : i = 0
    · subst h0
      have hm : (0 + 1) % C.length = 1 := by rw [hClen]; exact Nat.mod_eq_of_lt (by omega)
      simp [C, hm, ha₁x]
    · by_cases h1 : i = 1
      · subst h1
        have hm : (1 + 1) % C.length = 2 := by rw [hClen]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hm]
        have hc1 : C[1]'(by omega) = a₁ := by simp [C]
        have hc2 : C[2]'(by omega) = P[0]'(by omega) := by
          rw [hCget 0 (by omega)]; exact List.getElem_append_left (by omega)
        rw [hc1, hc2]; exact ha₁P0
      · by_cases hmid : i + 1 < 2 * k - 1
        · have hm : (i + 1) % C.length = i + 1 := by rw [hClen]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hm]
          have hci : C[i]'(by omega) = P[i - 2]'(by omega) := by
            have := hCget (i - 2) (by omega)
            rw [List.getElem_append_left (by omega)] at this
            simpa [show i - 2 + 2 = i by omega] using this
          have hci1 : C[i + 1]'(by omega) = P[i - 1]'(by omega) := by
            have := hCget (i - 1) (by omega)
            rw [List.getElem_append_left (by omega)] at this
            simpa [show i - 1 + 2 = i + 1 by omega] using this
          rw [hci, hci1]
          simpa [show i - 1 = (i - 2) + 1 by omega] using hP.2 (i - 2) (by omega)
        · by_cases hpen : i = 2 * k - 2
          · subst hpen
            have hm : (2 * k - 2 + 1) % C.length = 2 * k - 1 := by
              rw [hClen, show 2 * k - 2 + 1 = 2 * k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
            simp only [hm]
            have hci : C[2 * k - 2]'(by omega) = P[2 * k - 4]'(by omega) := by
              have := hCget (2 * k - 4) (by omega)
              rw [List.getElem_append_left (by omega)] at this
              simpa [show 2 * k - 4 + 2 = 2 * k - 2 by omega] using this
            have hci1 : C[2 * k - 1]'(by omega) = a₂ := by
              have := hCget (2 * k - 3) (by omega)
              rw [List.getElem_append_right (by omega)] at this
              simpa [show 2 * k - 3 + 2 = 2 * k - 1 by omega, hPlen] using this
            rw [hci, hci1]; exact ha₂Pl
          · have hi_eq : i = 2 * k - 1 := by omega
            subst hi_eq
            have hm : (2 * k - 1 + 1) % C.length = 0 := by rw [hClen]; rw [show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self]
            simp only [hm]
            have hci : C[2 * k - 1]'(by omega) = a₂ := by
              have := hCget (2 * k - 3) (by omega)
              rw [List.getElem_append_right (by omega)] at this
              simpa [show 2 * k - 3 + 2 = 2 * k - 1 by omega, hPlen] using this
            have hc0 : C[0]'(by omega) = x := by simp [C]
            rw [hci, hc0]; exact ha₂x.symm
  let L : Finset (Fin (2 * k + 2 * l - 1)) := (A.erase a₁).erase a₂
  have hLcard : l ≤ L.card := by
    have h1 : (A.erase a₁).card = k + l - 2 := by
      rw [Finset.card_erase_of_mem ha₁A, hAcard]; omega
    have h2 : L.card = k + l - 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, ha₂A⟩), h1]; omega
    omega
  have hL : ∀ u ∈ L, u ∉ C ∧ G.Adj (C[0]'(by omega)) u := by
    intro u hu
    have hu2 : u ≠ a₂ := (Finset.mem_erase.mp hu).1
    have hu1 : u ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have huA : u ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
    have hux : G.Adj x u := (Finset.mem_filter.mp huA).2
    refine ⟨?_, ?_⟩
    · simp only [C, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
        not_or, not_false_eq_true, and_true]
      exact ⟨(G.ne_of_adj hux).symm, hu1, hnotA_P u huA, hu2⟩
    · simp [C, hux]
  exact cycle_to_HasCycleWithLeaves (by omega) hC hClen hLcard hL

private lemma close_P2k3 (hk : 3 ≤ k) (hl : k ≤ l)
    (hReg : ∀ v : Fin (2 * k + 2 * l - 1),
      ∃ S : Finset (Fin (2 * k + 2 * l - 1)),
        S.card = k + l - 1 ∧ ∀ u, u ∈ S ↔ G.Adj v u)
    (x : Fin (2 * k + 2 * l - 1))
    {P : List (Fin (2 * k + 2 * l - 1))}
    (hP : IsPath G P)
    (hPB : ∀ v ∈ P, v ∈ (Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x)))
    (hPlen : P.length = 2 * k - 3) :
    HasCycleWithLeaves G k l := by
  let A := Finset.univ.filter (G.Adj x)
  let B := (Finset.univ.erase x) \ A
  obtain ⟨hAcard, hBcard, _, _, _, _, hdegB_sum, hdegBA_pos, _, hdegAB_le, _⟩ :=
    partition_props hk hl hReg x
  let p0 := P[0]'(by omega)
  let pl := P[2 * k - 4]'(by omega)
  have hp0B : p0 ∈ B := hPB p0 (List.getElem_mem _)
  have hplB : pl ∈ B := hPB pl (List.getElem_mem _)
  by_cases hdist : ∃ a₁ ∈ A.filter (G.Adj p0), ∃ a₂ ∈ A.filter (G.Adj pl), a₁ ≠ a₂
  · obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := hdist
    exact close_P2k3_distinct hk hl hAcard hP hPB hPlen ha₁ ha₂ hne
  · push Not at hdist
    have hN0_pos : 0 < (A.filter (G.Adj p0)).card := hdegBA_pos p0 hp0B
    have hNl_pos : 0 < (A.filter (G.Adj pl)).card := hdegBA_pos pl hplB
    obtain ⟨aStar, haStar0⟩ := Finset.card_pos.mp hN0_pos
    obtain ⟨aTmp, haTmpl⟩ := Finset.card_pos.mp hNl_pos
    have haStarl : aStar ∈ A.filter (G.Adj pl) := by
      have := hdist aStar haStar0 aTmp haTmpl
      rwa [this]
    have hN0_eq : A.filter (G.Adj p0) = {aStar} := by
      ext a
      simp only [Finset.mem_singleton]
      exact ⟨fun ha => hdist a ha aStar haStarl, fun h => h ▸ haStar0⟩
    have hNl_eq : A.filter (G.Adj pl) = {aStar} := by
      ext a
      simp only [Finset.mem_singleton]
      exact ⟨fun ha => (hdist aStar haStar0 a ha).symm, fun h => h ▸ haStarl⟩
    have hdeg0A : degIn G A p0 = 1 := by unfold degIn; rw [hN0_eq, Finset.card_singleton]
    have hdeglA : degIn G A pl = 1 := by unfold degIn; rw [hNl_eq, Finset.card_singleton]
    have hcomp0 : ∀ b ∈ B, b ≠ p0 → G.Adj p0 b := by
      have hcard : degIn G B p0 = (B.erase p0).card := by
        have hs := hdegB_sum p0 hp0B
        have hBc : B.card = k + l - 1 := hBcard
        rw [Finset.card_erase_of_mem hp0B, hBc]
        have : degIn G A p0 + degIn G B p0 = k + l - 1 := hs
        omega
      have hsub : B.filter (G.Adj p0) ⊆ B.erase p0 := fun u hu => by
        rw [Finset.mem_filter] at hu
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, hu.1⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by unfold degIn at hcard; omega)
      intro b hb hbp
      have : b ∈ B.filter (G.Adj p0) := heq.symm ▸ Finset.mem_erase.mpr ⟨hbp, hb⟩
      exact (Finset.mem_filter.mp this).2
    have hcompl : ∀ b ∈ B, b ≠ pl → G.Adj pl b := by
      have hcard : degIn G B pl = (B.erase pl).card := by
        have hs := hdegB_sum pl hplB
        have hBc : B.card = k + l - 1 := hBcard
        rw [Finset.card_erase_of_mem hplB, hBc]
        have : degIn G A pl + degIn G B pl = k + l - 1 := hs
        omega
      have hsub : B.filter (G.Adj pl) ⊆ B.erase pl := fun u hu => by
        rw [Finset.mem_filter] at hu
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, hu.1⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by unfold degIn at hcard; omega)
      intro b hb hbp
      have : b ∈ B.filter (G.Adj pl) := heq.symm ▸ Finset.mem_erase.mpr ⟨hbp, hb⟩
      exact (Finset.mem_filter.mp this).2
    have haStarA : aStar ∈ A := (Finset.mem_filter.mp haStar0).1
    have hlt : (B.filter (G.Adj aStar)).card < B.card := by
      have hle := hdegAB_le aStar haStarA
      have hBc : B.card = k + l - 1 := hBcard
      have hle' : (B.filter (G.Adj aStar)).card ≤ k + l - 2 := by
        simpa [degIn] using hle
      omega
    obtain ⟨b', hb'B, hb'na⟩ : ∃ b' ∈ B, ¬ G.Adj aStar b' := by
      by_contra h
      push Not at h
      have heq : B.filter (G.Adj aStar) = B := Finset.filter_true_of_mem h
      rw [heq] at hlt; exact lt_irrefl _ hlt
    have hb'ne0 : b' ≠ p0 := fun h => hb'na (h ▸ ((Finset.mem_filter.mp haStar0).2).symm)
    have hb'nel : b' ≠ pl := fun h => hb'na (h ▸ ((Finset.mem_filter.mp haStarl).2).symm)
    obtain ⟨a', ha'⟩ := Finset.card_pos.mp (hdegBA_pos b' hb'B)
    have ha'ne : a' ≠ aStar := fun h => hb'na (h ▸ ((Finset.mem_filter.mp ha').2).symm)
    by_cases hb'P : b' ∈ P
    · let j := P.idxOf b'
      have hj_lt : j < P.length := List.idxOf_lt_length_iff.mpr hb'P
      have hPj : P[j]'hj_lt = b' := List.getElem_idxOf hj_lt
      have hj_pos : 1 ≤ j := by
        by_contra h
        have hj0 : j = 0 := by omega
        apply hb'ne0
        rw [← hPj]; congr 1
      have hj_le : j ≤ 2 * k - 5 := by
        by_contra h
        have hjl : j = 2 * k - 4 := by omega
        apply hb'nel
        rw [← hPj]; congr 1
      let P1 := (P.drop j).take (2 * k - 4 - j)
      let P2 := P.take j
      let P' := P1 ++ P2 ++ [pl]
      have hP1len : P1.length = 2 * k - 4 - j := by simp [P1, hPlen]; omega
      have hP2len : P2.length = j := by simp [P2, hPlen]; omega
      have hP'len : P'.length = 2 * k - 3 := by simp [P', hP1len, hP2len]; omega
      have hP1B : ∀ v ∈ P1, v ∈ B := fun v hv =>
        hPB v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
      have hP2B : ∀ v ∈ P2, v ∈ B := fun v hv =>
        hPB v (List.mem_of_mem_take hv)
      have hP12disj : ∀ v ∈ P1, v ∉ P2 := by
        intro v hv1 hv2
        obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hv1
        obtain ⟨i2, hi2, heq⟩ := List.getElem_of_mem hv2
        simp only [P1, List.getElem_take, List.getElem_drop] at heq
        simp only [P2, List.getElem_take] at heq
        have := (List.Nodup.getElem_inj_iff hP.1).mp heq
        omega
      have hP1pl : pl ∉ P1 := by
        intro hv
        obtain ⟨i1, hi1, heq⟩ := List.getElem_of_mem hv
        simp only [P1, List.getElem_take, List.getElem_drop, pl] at heq
        have := (List.Nodup.getElem_inj_iff hP.1).mp heq
        rw [hP1len] at hi1; omega
      have hP2pl : pl ∉ P2 := by
        intro hv
        obtain ⟨i2, hi2, heq⟩ := List.getElem_of_mem hv
        simp only [P2, List.getElem_take, pl] at heq
        have := (List.Nodup.getElem_inj_iff hP.1).mp heq
        rw [hP2len] at hi2; omega
      have hP12 : IsPath G (P1 ++ P2) := by
        refine IsPath.append ((hP.drop j).take _) (hP.take j) (by omega) (by omega) hP12disj ?_
        have hlast : P1[P1.length - 1]'(by omega) = P[2 * k - 5]'(by omega) := by
          simp only [P1, List.getElem_take, List.getElem_drop]
          congr 1; rw [hP1len]; omega
        have hfirst : P2[0]'(by omega) = p0 := by simp [P2, p0]
        rw [hlast, hfirst]
        refine (hcomp0 (P[2 * k - 5]'(by omega)) (hPB _ (List.getElem_mem _)) ?_).symm
        intro heq
        have := (List.Nodup.getElem_inj_iff hP.1).mp heq
        omega
      have hP' : IsPath G P' := by
        refine IsPath.append hP12 (IsPath.singleton pl) (by simp [hP1len, hP2len]; omega) (by simp)
          (fun v hv hvs => by
            simp at hvs; subst hvs
            rw [List.mem_append] at hv
            exact hv.elim hP1pl hP2pl) ?_
        have hlast : (P1 ++ P2)[(P1 ++ P2).length - 1]'(by simp [hP1len, hP2len]; omega) =
            P[j - 1]'(by omega) := by
          rw [List.getElem_append_right (by simp [hP1len, hP2len]; omega)]
          simp only [P2, List.getElem_take, List.length_append, hP1len, hP2len]
          congr 1; omega
        rw [hlast]
        simp only [List.getElem_singleton]
        refine (hcompl (P[j - 1]'(by omega)) (hPB _ (List.getElem_mem _)) ?_).symm
        intro heq
        have := (List.Nodup.getElem_inj_iff hP.1).mp heq
        omega
      have hP'B : ∀ v ∈ P', v ∈ B := by
        intro v hv
        simp only [P', List.mem_append, List.mem_singleton] at hv
        rcases hv with (hv1 | hv2) | rfl
        · exact hP1B v hv1
        · exact hP2B v hv2
        · exact hplB
      have hP'0 : P'[0]'(by omega) = b' := by
        simp only [P']
        rw [List.getElem_append_left (by simp [hP1len, hP2len]; omega),
          List.getElem_append_left (by omega)]
        simp [P1, hPj]
      have hP'l : P'[2 * k - 4]'(by omega) = pl := by
        simp only [P']
        rw [List.getElem_append_right (by simp [hP1len, hP2len]; omega)]
        simp [hP1len, hP2len]
      exact close_P2k3_distinct hk hl hAcard hP' hP'B hP'len
        (by rwa [hP'0]) (by rwa [hP'l]) ha'ne
    · let Q := P.take (2 * k - 5)
      let P' := b' :: (Q ++ [pl])
      have hQlen : Q.length = 2 * k - 5 := by simp [Q, hPlen]; omega
      have hP'len : P'.length = 2 * k - 3 := by simp [P', hQlen]; omega
      have hQpl : pl ∉ Q := by
        intro hv
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hv
        simp only [Q, List.getElem_take, pl] at heq
        have := (List.Nodup.getElem_inj_iff hP.1).mp heq
        rw [hQlen] at hi; omega
      have hQpl_path : IsPath G (Q ++ [pl]) := by
        refine IsPath.append (hP.take _) (IsPath.singleton pl) (by omega) (by simp)
          (fun v hv hvs => by
            simp only [List.mem_singleton] at hvs
            exact hQpl (hvs ▸ hv)) ?_
        have hlast : Q[Q.length - 1]'(by omega) = P[2 * k - 6]'(by omega) := by
          simp only [Q, List.getElem_take]; congr 1; rw [hQlen]; omega
        rw [hlast]
        simp only [List.getElem_singleton]
        refine (hcompl (P[2 * k - 6]'(by omega)) (hPB _ (List.getElem_mem _)) ?_).symm
        intro heq
        have := (List.Nodup.getElem_inj_iff hP.1).mp heq
        omega
      have hP' : IsPath G P' := by
        refine IsPath.cons hQpl_path (by simp [hQlen]) ?_ ?_
        · simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨fun hv => hb'P (List.mem_of_mem_take hv), hb'nel⟩
        · have hfirst : (Q ++ [pl])[0]'(by simp [hQlen]) = p0 := by
            rw [List.getElem_append_left (by omega)]
            simp [Q, p0]
          rw [hfirst]
          exact (hcomp0 b' hb'B hb'ne0).symm
      have hP'B : ∀ v ∈ P', v ∈ B := by
        intro v hv
        simp only [P', List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | hvQ | rfl
        · exact hb'B
        · exact hPB v (List.mem_of_mem_take hvQ)
        · exact hplB
      have hP'0 : P'[0]'(by omega) = b' := by simp [P']
      have hP'l : P'[2 * k - 4]'(by omega) = pl := by
        have hstep : P'[2 * k - 4]'(by omega) = (Q ++ [pl])[2 * k - 5]'(by simp [hQlen]) := by
          simp [P', show 2 * k - 4 = (2 * k - 5) + 1 by omega]
        rw [hstep, List.getElem_append_right (by omega)]
        simp [hQlen]
      exact close_P2k3_distinct hk hl hAcard hP' hP'B hP'len
        (by rwa [hP'0]) (by rwa [hP'l]) ha'ne

private lemma has_P3_of_sum_gt (hl : 3 ≤ l)
    {G : SimpleGraph (Fin (2 * 3 + 2 * l - 1))}
    (hReg : ∀ v : Fin (2 * 3 + 2 * l - 1),
      ∃ S : Finset (Fin (2 * 3 + 2 * l - 1)),
        S.card = 3 + l - 1 ∧ ∀ u, u ∈ S ↔ G.Adj v u)
    (x : Fin (2 * 3 + 2 * l - 1))
    (hsum : 3 + l - 1 < ∑ b ∈ (Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x)),
      degIn G ((Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x))) b) :
    HasCycleWithLeaves G 3 l := by
  let B := (Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x))
  have hBcard : B.card = 3 + l - 1 := (partition_props (k := 3) (by omega) hl hReg x).2.1
  have hlt : ∑ _b ∈ B, (1 : ℕ) < ∑ b ∈ B, degIn G B b := by
    rw [Finset.sum_const, hBcard]; simpa using hsum
  obtain ⟨b0, hb0B, hdeg⟩ := Finset.exists_lt_of_sum_lt hlt
  have h1lt : 1 < (B.filter (G.Adj b0)).card := hdeg
  obtain ⟨b1, hb1, b2, hb2, hne⟩ := Finset.one_lt_card.mp h1lt
  have hb1B : b1 ∈ B := (Finset.mem_filter.mp hb1).1
  have hb2B : b2 ∈ B := (Finset.mem_filter.mp hb2).1
  have h10 : G.Adj b1 b0 := ((Finset.mem_filter.mp hb1).2).symm
  have h02 : G.Adj b0 b2 := (Finset.mem_filter.mp hb2).2
  have hP : IsPath G [b1, b0, b2] := by
    refine ⟨?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton b2⟩⟩
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or]
        exact ⟨G.ne_of_adj h10, hne⟩
      · simp only [List.mem_singleton]
        exact G.ne_of_adj h02
    · intro i hi
      match i with
      | 0 => exact h10
      | 1 => exact h02
      | i + 2 => simp only [List.length_cons, List.length_nil] at hi; omega
  have hPB : ∀ v ∈ [b1, b0, b2], v ∈ B := by
    intro v hv
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  exact close_P2k3 (k := 3) (by omega) hl hReg x hP hPB (by simp)

private lemma solve_k3 {l : ℕ} (hl : 3 ≤ l)
    {G : SimpleGraph (Fin (2 * 3 + 2 * l - 1))}
    (hReg : ∀ v : Fin (2 * 3 + 2 * l - 1),
      ∃ S : Finset (Fin (2 * 3 + 2 * l - 1)),
        S.card = 3 + l - 1 ∧ ∀ u, u ∈ S ↔ G.Adj v u) :
    HasCycleWithLeaves G 3 l ∨ HasCycleWithLeaves Gᶜ 3 l := by
  let x : Fin (2 * 3 + 2 * l - 1) := ⟨0, by omega⟩
  let A := Finset.univ.filter (G.Adj x)
  let B := (Finset.univ.erase x) \ A
  obtain ⟨hAcard, _, _, _, _, _, _, _, hdegA_sum, _, hsumB⟩ :=
    partition_props (k := 3) (by omega) hl hReg x
  have hsum_compl : (∑ a ∈ A, degIn G A a) + (∑ a ∈ A, degIn Gᶜ A a) =
      (3 + l - 1) * (3 + l - 2) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ a ∈ A, degIn G A a + degIn Gᶜ A a = 3 + l - 2 := by
      intro a ha
      have hdisj : Disjoint (A.filter (G.Adj a)) (A.filter (Gᶜ.Adj a)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rw [Finset.mem_filter] at hu1 hu2
        exact hu2.2.2 hu1.2
      have hunion : A.filter (G.Adj a) ∪ A.filter (Gᶜ.Adj a) = A.erase a := by
        ext u
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, SimpleGraph.compl_adj]
        constructor
        · rintro (⟨huA, hadj⟩ | ⟨huA, hne, _⟩)
          · exact ⟨(G.ne_of_adj hadj).symm, huA⟩
          · exact ⟨hne.symm, huA⟩
        · rintro ⟨hne, huA⟩
          by_cases hadj : G.Adj a u
          · exact Or.inl ⟨huA, hadj⟩
          · exact Or.inr ⟨huA, hne.symm, hadj⟩
      have hcu : (A.filter (G.Adj a)).card + (A.filter (Gᶜ.Adj a)).card = (A.erase a).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [Finset.card_erase_of_mem ha, hAcard] at hcu
      have h1 : degIn G A a = (A.filter (G.Adj a)).card := by
        unfold degIn; exact congrArg Finset.card (by ext u; simp)
      have h2 : degIn Gᶜ A a = (A.filter (Gᶜ.Adj a)).card := by
        unfold degIn; exact congrArg Finset.card (by ext u; simp)
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hAcard]; simp
  have htotal : (∑ b ∈ B, degIn G B b) + (∑ a ∈ A, degIn Gᶜ A a) =
      (3 + l - 1) * (3 + l - 1) := by
    have hmul : (3 + l - 1) * (3 + l - 1) = (3 + l - 1) * (3 + l - 2) + (3 + l - 1) := by
      have : 3 + l - 1 = (3 + l - 2) + 1 := by omega
      rw [this]; ring
    have hsb : ∑ b ∈ B, degIn G B b = (∑ a ∈ A, degIn G A a) + (3 + l - 1) := hsumB
    omega
  have hbig : 2 * (3 + l - 1) < (3 + l - 1) * (3 + l - 1) := by
    have : 5 ≤ 3 + l - 1 := by omega
    nlinarith
  by_cases hG : 3 + l - 1 < ∑ b ∈ B, degIn G B b
  · exact Or.inl (has_P3_of_sum_gt hl hReg x hG)
  · right
    have hGc : 3 + l - 1 < ∑ a ∈ A, degIn Gᶜ A a := by omega
    have hBc : (Finset.univ.erase x) \ (Finset.univ.filter (Gᶜ.Adj x)) = A := by
      ext u
      simp only [A, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter, true_and, SimpleGraph.compl_adj, not_and, not_not]
      constructor
      · intro ⟨hne, h⟩
        exact h hne.symm
      · intro h
        exact ⟨(G.ne_of_adj h).symm, fun _ => h⟩
    apply has_P3_of_sum_gt (G := Gᶜ) hl (reg_compl (by omega) hl hReg) x
    convert hGc using 1
    exact Finset.sum_congr (by convert hBc) fun b _ => degIn_congr_set (by convert hBc)

end Partition

section Greedy

variable {V : Type*} [DecidableEq V]

private structure GreedyDecomp (G : SimpleGraph V) (U : Finset V) (Ps : List (List V)) : Prop where
  ne_nil : ∀ P ∈ Ps, P ≠ []
  is_path : ∀ P ∈ Ps, IsPath G P
  sub : ∀ P ∈ Ps, ∀ v ∈ P, v ∈ U
  disj : Ps.Pairwise (fun P Q => ∀ v, v ∈ P → v ∉ Q)
  cover : ∀ v ∈ U, ∃ P ∈ Ps, v ∈ P
  max_len : ∀ (t : ℕ) (ht : t < Ps.length) (Q : List V),
    IsPath G Q → (∀ v ∈ Q, v ∈ U) →
    (∀ j < t, ∀ hj : j < Ps.length, ∀ v ∈ Q, v ∉ Ps[j]) →
    Q.length ≤ Ps[t].length

private lemma exists_longest_path (G : SimpleGraph V) (U : Finset V) (hU : U.Nonempty) :
    ∃ P : List V, P ≠ [] ∧ IsPath G P ∧ (∀ v ∈ P, v ∈ U) ∧
      ∀ Q : List V, IsPath G Q → (∀ v ∈ Q, v ∈ U) → Q.length ≤ P.length := by
  let pred : ℕ → Prop := fun m => ∃ P : List V, P.length = m ∧ IsPath G P ∧ ∀ v ∈ P, v ∈ U
  obtain ⟨u0, hu0⟩ := hU
  have h1 : pred 1 := ⟨[u0], rfl, IsPath.singleton u0, fun v hv => by simp at hv; rwa [hv]⟩
  have hle : ∀ Q : List V, IsPath G Q → (∀ v ∈ Q, v ∈ U) → Q.length ≤ U.card := by
    intro Q hQ hQU
    rw [← List.toFinset_card_of_nodup hQ.1]
    exact Finset.card_le_card (fun v hv => hQU v (List.mem_toFinset.mp hv))
  let m := Nat.findGreatest pred U.card
  have hm_spec : pred m := Nat.findGreatest_spec (P := pred) (show 1 ≤ U.card by
    exact Finset.card_pos.mpr ⟨u0, hu0⟩) h1
  obtain ⟨P, hPlen, hPpath, hPU⟩ := hm_spec
  have h1_le_m : 1 ≤ m := Nat.le_findGreatest (Finset.card_pos.mpr ⟨u0, hu0⟩) h1
  refine ⟨P, List.ne_nil_of_length_pos (by omega), hPpath, hPU, ?_⟩
  intro Q hQ hQU
  rw [hPlen]
  exact Nat.le_findGreatest (hle Q hQ hQU) ⟨Q, rfl, hQ, hQU⟩

private lemma exists_greedyDecomp (G : SimpleGraph V) :
    ∀ (n : ℕ) (U : Finset V), U.card ≤ n → ∃ Ps : List (List V), GreedyDecomp G U Ps := by
  intro n
  induction n with
  | zero =>
    intro U hU
    have hUe : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hUe
    refine ⟨[], ⟨by simp, by simp, by simp, by simp, by simp, fun t ht => by simp at ht⟩⟩
  | succ n ih =>
    intro U hU
    by_cases hne : U.Nonempty
    · obtain ⟨P, hPne, hPpath, hPU, hPmax⟩ := exists_longest_path G U hne
      let U' := U \ P.toFinset
      have hU'card : U'.card ≤ n := by
        have hsub : P.toFinset ⊆ U := fun v hv => hPU v (List.mem_toFinset.mp hv)
        have hpos : 0 < P.toFinset.card := by
          rw [List.toFinset_card_of_nodup hPpath.1]
          exact List.length_pos_of_ne_nil hPne
        rw [Finset.card_sdiff_of_subset hsub]
        omega
      obtain ⟨rest, hrest⟩ := ih U' hU'card
      refine ⟨P :: rest, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro Q hQ
        simp only [List.mem_cons] at hQ
        exact hQ.elim (fun h => h ▸ hPne) (hrest.ne_nil Q)
      · intro Q hQ
        simp only [List.mem_cons] at hQ
        exact hQ.elim (fun h => h ▸ hPpath) (hrest.is_path Q)
      · intro Q hQ v hv
        simp only [List.mem_cons] at hQ
        rcases hQ with rfl | hQr
        · exact hPU v hv
        · exact (Finset.mem_sdiff.mp (hrest.sub Q hQr v hv)).1
      · rw [List.pairwise_cons]
        refine ⟨?_, hrest.disj⟩
        intro Q hQ v hvP hvQ
        have := (Finset.mem_sdiff.mp (hrest.sub Q hQ v hvQ)).2
        exact this (List.mem_toFinset.mpr hvP)
      · intro v hv
        by_cases hvP : v ∈ P
        · exact ⟨P, by simp, hvP⟩
        · obtain ⟨Q, hQ, hvQ⟩ := hrest.cover v (Finset.mem_sdiff.mpr ⟨hv, by simpa using hvP⟩)
          exact ⟨Q, by simp [hQ], hvQ⟩
      · intro t ht Q hQ hQU havoid
        cases t with
        | zero => exact hPmax Q hQ hQU
        | succ t' =>
          have ht' : t' < rest.length := by simp at ht; omega
          have hQU' : ∀ v ∈ Q, v ∈ U' := fun v hv =>
            Finset.mem_sdiff.mpr ⟨hQU v hv, by
              rw [List.mem_toFinset]
              exact havoid 0 (by omega) (by simp) v hv⟩
          have havoid' : ∀ j < t', ∀ hj : j < rest.length, ∀ v ∈ Q, v ∉ rest[j] :=
            fun j hjt hj v hv => havoid (j + 1) (by omega) (by simp [hj]) v hv
          exact hrest.max_len t' ht' Q hQ hQU' havoid'
    · have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hUe
      refine ⟨[], ⟨by simp, by simp, by simp, by simp, by simp, fun t ht => by simp at ht⟩⟩

private lemma GreedyDecomp.sum_lengths {G : SimpleGraph V} {U : Finset V} {Ps : List (List V)}
    (hd : GreedyDecomp G U Ps) : (Ps.map List.length).sum = U.card := by
  rw [list_sum_map_length_eq_card Ps (fun P hP => (hd.is_path P hP).1) hd.disj]
  congr 1
  ext v
  simp only [List.mem_toFinset, List.mem_flatten]
  exact ⟨fun ⟨P, hP, hvP⟩ => hd.sub P hP v hvP, fun hv => hd.cover v hv⟩

private lemma GreedyDecomp.degIn_eq_sum {G : SimpleGraph V} {U : Finset V} {Ps : List (List V)}
    (hd : GreedyDecomp G U Ps) (v : V) :
    degIn G U v = (Ps.map (fun P => degIn G P.toFinset v)).sum := by
  have heq : U = Ps.flatten.toFinset := by
    ext u
    simp only [List.mem_toFinset, List.mem_flatten]
    exact ⟨fun hu => hd.cover u hu, fun ⟨P, hP, huP⟩ => hd.sub P hP u huP⟩
  rw [heq]
  exact card_filter_flatten_eq_sum Ps (G.Adj v) hd.disj

private lemma GreedyDecomp.not_mem_other {G : SimpleGraph V} {U : Finset V} {Ps : List (List V)}
    (hd : GreedyDecomp G U Ps) {i j : ℕ} (hi : i < Ps.length) (hj : j < Ps.length) (hne : i ≠ j)
    {v : V} (hv : v ∈ Ps[i]) : v ∉ Ps[j] := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact List.pairwise_iff_getElem.mp hd.disj i j hi hj hlt v hv
  · intro hvj
    exact List.pairwise_iff_getElem.mp hd.disj j i hj hi hgt v hvj hv

private lemma GreedyDecomp.mono_len {G : SimpleGraph V} {U : Finset V} {Ps : List (List V)}
    (hd : GreedyDecomp G U Ps) {i j : ℕ} (hij : i ≤ j) (hj : j < Ps.length) :
    Ps[j].length ≤ Ps[i].length := by
  have hi : i < Ps.length := by omega
  apply hd.max_len i hi Ps[j] (hd.is_path _ (List.getElem_mem _))
    (hd.sub _ (List.getElem_mem _))
  intro t ht htl v hv
  exact hd.not_mem_other hj htl (by omega) hv

private lemma GreedyDecomp.lemma_D1a {G : SimpleGraph V} {U : Finset V} {Ps : List (List V)}
    (hd : GreedyDecomp G U Ps) {t : ℕ} (ht : t < Ps.length) {z : V}
    (hzU : z ∈ U) (hzav : ∀ j ≤ t, ∀ hj : j < Ps.length, z ∉ Ps[j]) :
    let P := Ps[t]
    have hPne : 0 < P.length := List.length_pos_of_ne_nil (hd.ne_nil P (List.getElem_mem _))
    ¬ G.Adj z (P[0]'hPne) ∧ ¬ G.Adj z (P[P.length - 1]'(by omega)) := by
  intro P hPne
  have hPpath : IsPath G P := hd.is_path P (List.getElem_mem _)
  have hPU : ∀ v ∈ P, v ∈ U := hd.sub P (List.getElem_mem _)
  have hzP : z ∉ P := hzav t (le_refl t) ht
  constructor
  · intro hadj
    have hQ : IsPath G (z :: P) := IsPath.cons hPpath hPne hzP hadj
    have hmax := hd.max_len t ht (z :: P) hQ
      (fun v hv => by simp at hv; exact hv.elim (fun h => h ▸ hzU) (hPU v))
      (fun j hjt hj v hv => by
        simp at hv
        exact hv.elim (fun h => h ▸ hzav j (by omega) hj)
          (hd.not_mem_other ht hj (by omega)))
    simp [P] at hmax
  · intro hadj
    have hQ : IsPath G (P ++ [z]) :=
      IsPath.append hPpath (IsPath.singleton z) hPne (by simp)
        (fun v hv hvs => by simp at hvs; subst hvs; exact hzP hv) hadj.symm
    have hmax := hd.max_len t ht (P ++ [z]) hQ
      (fun v hv => by simp at hv; exact hv.elim (hPU v) (fun h => h ▸ hzU))
      (fun j hjt hj v hv => by
        simp at hv
        exact hv.elim (hd.not_mem_other ht hj (by omega))
          (fun h => h ▸ hzav j (by omega) hj))
    simp [P] at hmax

private lemma GreedyDecomp.lemma_D1b {G : SimpleGraph V} {U : Finset V} {Ps : List (List V)}
    (hd : GreedyDecomp G U Ps) {t : ℕ} (ht : t < Ps.length) {z : V}
    (hzU : z ∈ U) (hzav : ∀ j ≤ t, ∀ hj : j < Ps.length, z ∉ Ps[j])
    {i : ℕ} (hi : i + 1 < Ps[t].length) :
    ¬ (G.Adj z (Ps[t][i]'(by omega)) ∧ G.Adj z (Ps[t][i + 1]'hi)) := by
  rintro ⟨h1, h2⟩
  let P := Ps[t]
  have hiP : i + 1 < P.length := hi
  have hPpath : IsPath G P := hd.is_path P (List.getElem_mem _)
  have hPU : ∀ v ∈ P, v ∈ U := hd.sub P (List.getElem_mem _)
  have hzP : z ∉ P := hzav t (le_refl t) ht
  let Q := P.take (i + 1) ++ z :: P.drop (i + 1)
  have hlen1 : (P.take (i + 1)).length = i + 1 := by simp [P]; omega
  have hlen2 : (P.drop (i + 1)).length = P.length - (i + 1) := by simp [P]
  have hQsub : ∀ v ∈ Q, v = z ∨ v ∈ P := by
    intro v hv
    simp only [Q, List.mem_append, List.mem_cons] at hv
    rcases hv with hL | rfl | hR
    · exact Or.inr (List.mem_of_mem_take hL)
    · exact Or.inl rfl
    · exact Or.inr (List.mem_of_mem_drop hR)
  have hdisj : ∀ v ∈ P.take (i + 1), v ∉ P.drop (i + 1) := by
    intro v hv1 hv2
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hv1
    obtain ⟨b, hb, heq⟩ := List.getElem_of_mem hv2
    simp only [List.getElem_take, List.getElem_drop] at heq
    have := (List.Nodup.getElem_inj_iff hPpath.1).mp heq
    omega
  have hRpath : IsPath G (z :: P.drop (i + 1)) := by
    refine IsPath.cons (hPpath.drop (i + 1)) (by simp only [List.length_drop]; omega)
      (fun h => hzP (List.mem_of_mem_drop h)) ?_
    simpa [List.getElem_drop] using h2
  have hQpath : IsPath G Q := by
    have htlen : (P.take (i + 1)).length = i + 1 := by
      simp only [List.length_take]; exact Nat.min_eq_left (by omega)
    refine IsPath.append (hPpath.take (i + 1)) hRpath (by rw [htlen]; omega) (by simp)
      (fun v hv1 hv2 => by
        simp only [List.mem_cons] at hv2
        rcases hv2 with rfl | hvd
        · exact hzP (List.mem_of_mem_take hv1)
        · exact hdisj v hv1 hvd) ?_
    have hlast : (P.take (i + 1))[(P.take (i + 1)).length - 1]'(by rw [htlen]; omega) =
        P[i]'(by omega) := by
      simp only [List.getElem_take]; congr 1; rw [htlen]; omega
    rw [hlast]; simpa using h1.symm
  have hmax := hd.max_len t ht Q hQpath
    (fun v hv => (hQsub v hv).elim (fun h => h ▸ hzU) (hPU v))
    (fun j hjt hj v hv => (hQsub v hv).elim
      (fun h => h ▸ hzav j (by omega) hj)
      (hd.not_mem_other ht hj (by omega)))
  have hQlen : Q.length = P.length + 1 := by
    have hl1 : (P.take (i + 1)).length = i + 1 := by
      simp only [List.length_take]; exact Nat.min_eq_left (by omega)
    have hl2 : (P.drop (i + 1)).length = P.length - (i + 1) := List.length_drop
    simp only [Q, List.length_append, List.length_cons, hl1, hl2]; omega
  change Q.length ≤ P.length at hmax
  omega

private lemma GreedyDecomp.lemma_D1c {G : SimpleGraph V} {U : Finset V} {Ps : List (List V)}
    (hd : GreedyDecomp G U Ps) {t : ℕ} (ht : t < Ps.length) {z : V}
    (hzU : z ∈ U) (hzav : ∀ j ≤ t, ∀ hj : j < Ps.length, z ∉ Ps[j]) :
    2 * degIn G Ps[t].toFinset z ≤ Ps[t].length - 1 := by
  let P := Ps[t]
  have hPpath : IsPath G P := hd.is_path P (List.getElem_mem _)
  have hPne : 0 < P.length := List.length_pos_of_ne_nil (hd.ne_nil P (List.getElem_mem _))
  obtain ⟨h0, hl⟩ := hd.lemma_D1a ht hzU hzav
  let I : Finset ℕ := (Finset.range P.length).filter (fun i => ∃ hi : i < P.length, G.Adj z P[i])
  have hIcard : I.card = degIn G P.toFinset z := by
    unfold degIn
    refine Finset.card_bij (fun i hi => P[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
      ?_ ?_ ?_
    · intro i hi
      obtain ⟨hi', hadj⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hadj⟩
    · intro i hi j hj heq
      exact (List.Nodup.getElem_inj_iff hPpath.1).mp heq
    · intro v hv
      rw [Finset.mem_filter, List.mem_toFinset] at hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv.1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hv.2⟩, rfl⟩
  have hIsub : I ⊆ Finset.Ico 1 P.length := by
    intro i hi
    obtain ⟨hr, hi', hadj⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_range] at hr
    refine Finset.mem_Ico.mpr ⟨?_, hr⟩
    by_contra h
    have : i = 0 := by omega
    subst this
    exact h0 hadj
  have hI1sub : I.image (· + 1) ⊆ Finset.Ico 1 P.length := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hr, hi', hadj⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_range] at hr
    refine Finset.mem_Ico.mpr ⟨by omega, ?_⟩
    by_contra h
    have : i = P.length - 1 := by omega
    apply hl
    have heq : P[P.length - 1]'(by omega) = P[i]'hi' := by congr 1; omega
    rwa [heq]
  have hdisj : Disjoint I (I.image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm2
    obtain ⟨hi1, hadj1⟩ := (Finset.mem_filter.mp hm1).2
    obtain ⟨hi2, hadj2⟩ := (Finset.mem_filter.mp hi).2
    exact hd.lemma_D1b ht hzU hzav hi1 ⟨hadj2, hadj1⟩
  have hsum : I.card + (I.image (· + 1)).card ≤ (Finset.Ico 1 P.length).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hIsub hI1sub)
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h), Nat.card_Ico, hIcard] at hsum
  change 2 * degIn G P.toFinset z ≤ P.length - 1
  omega

private lemma GreedyDecomp.lemma_D2 {G : SimpleGraph V} {U : Finset V} {Ps : List (List V)}
    (hd : GreedyDecomp G U Ps) {t : ℕ} (ht : t < Ps.length) {z : V}
    (hzU : z ∈ U) (hzav : ∀ j ≤ t, ∀ hj : j < Ps.length, z ∉ Ps[j]) :
    let P := Ps[t]
    have hPne : 0 < P.length := List.length_pos_of_ne_nil (hd.ne_nil P (List.getElem_mem _))
    let u := P[P.length - 1]'(by omega)
    degIn G P.toFinset u + degIn G P.toFinset z ≤ P.length - 1 := by
  intro P hPne u
  have hPpath : IsPath G P := hd.is_path P (List.getElem_mem _)
  have hPU : ∀ v ∈ P, v ∈ U := hd.sub P (List.getElem_mem _)
  have hzP : z ∉ P := hzav t (le_refl t) ht
  obtain ⟨h0, hl⟩ := hd.lemma_D1a ht hzU hzav
  let Iu : Finset ℕ := (Finset.range (P.length - 1)).filter
    (fun i => ∃ hi : i < P.length, G.Adj u P[i])
  let Iz : Finset ℕ := (Finset.range P.length).filter
    (fun i => ∃ hi : i < P.length, G.Adj z P[i])
  have hIu_card : Iu.card = degIn G P.toFinset u := by
    unfold degIn
    refine Finset.card_bij (fun i hi => P[i]'(by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, hadj⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hadj⟩
    · intro i hi j hj heq
      exact (List.Nodup.getElem_inj_iff hPpath.1).mp heq
    · intro v hv
      rw [Finset.mem_filter, List.mem_toFinset] at hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv.1
      have hne_last : i ≠ P.length - 1 := by
        intro h
        have heq : P[i]'hi = u := by simp [u, h]
        exact G.loopless.irrefl u (heq ▸ hv.2)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi, hv.2⟩, rfl⟩
  have hIz_card : Iz.card = degIn G P.toFinset z := by
    unfold degIn
    refine Finset.card_bij (fun i hi => P[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
      ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, hadj⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hadj⟩
    · intro i hi j hj heq
      exact (List.Nodup.getElem_inj_iff hPpath.1).mp heq
    · intro v hv
      rw [Finset.mem_filter, List.mem_toFinset] at hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv.1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hv.2⟩, rfl⟩
  have hIz_bounds : ∀ i ∈ Iz, 1 ≤ i ∧ i + 1 < P.length := by
    intro i hi
    obtain ⟨hr, hi', hadj⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_range] at hr
    refine ⟨?_, ?_⟩
    · by_contra h
      have hi0 : i = 0 := by omega
      exact h0 (by simpa [hi0] using hadj)
    · by_contra h
      have hil : i = P.length - 1 := by omega
      exact hl (by simpa [hil] using hadj)
  have hIz_sub : Iz.image (· - 1) ⊆ Finset.range (P.length - 1) := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    have := hIz_bounds i hi
    exact Finset.mem_range.mpr (by omega)
  have hIz_inj : (Iz.image (· - 1)).card = Iz.card := by
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    have h1 := hIz_bounds a ha
    have h2 := hIz_bounds b hb
    dsimp only at hab
    omega
  have hdisj : Disjoint Iu (Iz.image (· - 1)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm2
    obtain ⟨hi_pos, hi_lt⟩ := hIz_bounds i hi
    obtain ⟨hm_lt, hadj_u⟩ := (Finset.mem_filter.mp hm1).2
    obtain ⟨_, hadj_z⟩ := (Finset.mem_filter.mp hi).2
    let Q := P.take i ++ (P.drop i).reverse ++ [z]
    have hlen1 : (P.take i).length = i := by simp only [List.length_take]; exact Nat.min_eq_left (by omega)
    have hlen2 : (P.drop i).reverse.length = P.length - i := by simp only [List.length_reverse, List.length_drop]
    have hQsub : ∀ v ∈ Q, v = z ∨ v ∈ P := by
      intro v hv
      simp only [Q, List.mem_append, List.mem_reverse, List.mem_singleton] at hv
      rcases hv with (hL | hR) | rfl
      · exact Or.inr (List.mem_of_mem_take hL)
      · exact Or.inr (List.mem_of_mem_drop hR)
      · exact Or.inl rfl
    have h12disj : ∀ v ∈ P.take i, v ∉ (P.drop i).reverse := by
      intro v hv1 hv2
      rw [List.mem_reverse] at hv2
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hv1
      obtain ⟨b, hb, heq⟩ := List.getElem_of_mem hv2
      simp only [List.getElem_take, List.getElem_drop] at heq
      have := (List.Nodup.getElem_inj_iff hPpath.1).mp heq
      omega
    have h12 : IsPath G (P.take i ++ (P.drop i).reverse) := by
      refine IsPath.append (hPpath.take i) (hPpath.drop i).reverse (by omega) (by omega) h12disj ?_
      have hlast : (P.take i)[(P.take i).length - 1]'(by omega) = P[i - 1]'hm_lt := by
        simp only [List.getElem_take]; congr 1; omega
      have hfirst : (P.drop i).reverse[0]'(by omega) = u := by
        rw [List.getElem_reverse]
        simp only [List.getElem_drop, List.length_drop, u]
        congr 1; omega
      rw [hlast, hfirst]
      exact hadj_u.symm
    have hQpath : IsPath G Q := by
      refine IsPath.append h12 (IsPath.singleton z) (by simp [hlen1, hlen2]; omega) (by simp)
        (fun v hv hvs => by
          simp at hvs; subst hvs
          rw [List.mem_append, List.mem_reverse] at hv
          exact hv.elim (fun h => hzP (List.mem_of_mem_take h))
            (fun h => hzP (List.mem_of_mem_drop h))) ?_
      have hlast : (P.take i ++ (P.drop i).reverse)[(P.take i ++ (P.drop i).reverse).length - 1]'
          (by simp [hlen1, hlen2]; omega) = P[i]'(by omega) := by
        rw [List.getElem_append_right (by simp [hlen1, hlen2]; omega)]
        rw [List.getElem_reverse]
        simp only [List.getElem_drop, List.length_append, List.length_drop, hlen1, hlen2]
        congr 1; omega
      rw [hlast]; simp only [List.getElem_singleton]
      exact hadj_z.symm
    have hmax := hd.max_len t ht Q hQpath
      (fun v hv => (hQsub v hv).elim (fun h => h ▸ hzU) (hPU v))
      (fun j hjt hj v hv => (hQsub v hv).elim
        (fun h => h ▸ hzav j (by omega) hj)
        (hd.not_mem_other ht hj (by omega)))
    have hQlen : Q.length = P.length + 1 := by simp [Q, hlen1, hlen2]; omega
    change Q.length ≤ P.length at hmax
    omega
  have hsum : Iu.card + (Iz.image (· - 1)).card ≤ (Finset.range (P.length - 1)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hIz_sub)
  rw [hIu_card, hIz_inj, hIz_card, Finset.card_range] at hsum
  exact hsum

private def plen (Ps : List (List V)) (t : ℕ) : ℕ :=
  if ht : t < Ps.length then Ps[t].length else 0

private noncomputable def pdeg (G : SimpleGraph V) (Ps : List (List V)) (v : V) (t : ℕ) : ℕ :=
  if ht : t < Ps.length then degIn G Ps[t].toFinset v else 0

private lemma plen_of_lt {Ps : List (List V)} {t : ℕ} (ht : t < Ps.length) :
    plen Ps t = Ps[t].length := dif_pos ht

private lemma pdeg_of_lt {G : SimpleGraph V} {Ps : List (List V)} {v : V} {t : ℕ}
    (ht : t < Ps.length) : pdeg G Ps v t = degIn G Ps[t].toFinset v := dif_pos ht

private lemma GreedyDecomp.sum_take_sub_eq {G : SimpleGraph V} {U : Finset V} {Ps : List (List V)}
    (hd : GreedyDecomp G U Ps) {q : ℕ} (hq : q ≤ Ps.length) :
    ∑ t ∈ Finset.range q, plen Ps t = ((Ps.take q).map List.length).sum := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih (by omega), plen_of_lt (by omega)]
    have htk : Ps.take (q + 1) = Ps.take q ++ [Ps[q]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
    rw [htk, List.map_append, List.sum_append]
    simp

private lemma GreedyDecomp.sum_take_le_card {G : SimpleGraph V} {U : Finset V} {Ps : List (List V)}
    (hd : GreedyDecomp G U Ps) (q : ℕ) :
    ((Ps.take q).map List.length).sum ≤ U.card := by
  rw [← hd.sum_lengths]
  have heq : Ps = Ps.take q ++ Ps.drop q := (List.take_append_drop q Ps).symm
  conv_rhs => rw [heq]
  rw [List.map_append, List.sum_append]
  omega

private lemma GreedyDecomp.sum_degIn_eq_sum_range {G : SimpleGraph V} {U : Finset V}
    {Ps : List (List V)} (hd : GreedyDecomp G U Ps) (v : V) :
    degIn G U v = ∑ t ∈ Finset.range Ps.length, pdeg G Ps v t := by
  rw [hd.degIn_eq_sum v]
  have : ∀ (L : List (List V)), (L.map (fun P => degIn G P.toFinset v)).sum =
      ∑ t : Fin L.length, degIn G L[t.val].toFinset v := fun L => by
    rw [← List.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) (by simp)
  rw [this Ps]
  calc ∑ t : Fin Ps.length, degIn G Ps[t.val].toFinset v
      = ∑ t : Fin Ps.length, pdeg G Ps v t.val :=
        Finset.sum_congr rfl fun t _ => (pdeg_of_lt t.isLt).symm
    _ = ∑ t ∈ Finset.range Ps.length, pdeg G Ps v t :=
        Fin.sum_univ_eq_sum_range (pdeg G Ps v) Ps.length

private lemma GreedyDecomp.cor_D3 {G : SimpleGraph V} {U : Finset V} {Ps : List (List V)}
    (hd : GreedyDecomp G U Ps) {j q : ℕ} (hj : j + 1 < Ps.length) (hq1 : j + 2 ≤ q)
    (hq2 : q ≤ Ps.length) :
    have h1 : 0 < Ps[j].length := List.length_pos_of_ne_nil (hd.ne_nil _ (List.getElem_mem _))
    have h2 : 0 < Ps[j + 1].length := List.length_pos_of_ne_nil (hd.ne_nil _ (List.getElem_mem _))
    let u := Ps[j][Ps[j].length - 1]'(by omega)
    let v := Ps[j + 1][0]'h2
    degIn G U u + degIn G U v ≤ ((Ps.take q).map List.length).sum - q := by
  intro h1 h2 u v
  have hsum_u : degIn G U u = ∑ t ∈ Finset.range (j + 1), pdeg G Ps u t := by
    rw [hd.sum_degIn_eq_sum_range u]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun t ht hnot => ?_
    rw [Finset.mem_range] at ht hnot
    rw [pdeg_of_lt ht]
    refine degIn_eq_zero_of_forall_not_adj fun w hw => ?_
    rw [List.mem_toFinset] at hw
    have hwav : ∀ i ≤ j, ∀ hi : i < Ps.length, w ∉ Ps[i] :=
      fun i hij hi => hd.not_mem_other ht hi (by omega) hw
    exact fun hadj => (hd.lemma_D1a (by omega) (hd.sub _ (List.getElem_mem _) w hw) hwav).2 hadj.symm
  have hsum_v : degIn G U v = ∑ t ∈ Finset.range (j + 2), pdeg G Ps v t := by
    rw [hd.sum_degIn_eq_sum_range v]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun t ht hnot => ?_
    rw [Finset.mem_range] at ht hnot
    rw [pdeg_of_lt ht]
    refine degIn_eq_zero_of_forall_not_adj fun w hw => ?_
    rw [List.mem_toFinset] at hw
    have hwav : ∀ i ≤ j + 1, ∀ hi : i < Ps.length, w ∉ Ps[i] :=
      fun i hij hi => hd.not_mem_other ht hi (by omega) hw
    exact fun hadj => (hd.lemma_D1a hj (hd.sub _ (List.getElem_mem _) w hw) hwav).1 hadj.symm
  have hpair : degIn G U u + degIn G U v ≤ ∑ t ∈ Finset.range (j + 2), (plen Ps t - 1) := by
    rw [hsum_u, hsum_v, Finset.sum_range_succ (n := j + 1),
      Finset.sum_range_succ (n := j + 1) (f := fun t => plen Ps t - 1)]
    have hv_last : pdeg G Ps v (j + 1) ≤ plen Ps (j + 1) - 1 := by
      rw [pdeg_of_lt hj, plen_of_lt hj]
      have := degIn_le_card_sub_one G Ps[j + 1].toFinset (List.mem_toFinset.mpr (List.getElem_mem h2))
      rwa [List.toFinset_card_of_nodup (hd.is_path _ (List.getElem_mem _)).1] at this
    have hinit : (∑ t ∈ Finset.range (j + 1), pdeg G Ps u t) +
        (∑ t ∈ Finset.range (j + 1), pdeg G Ps v t) ≤
        ∑ t ∈ Finset.range (j + 1), (plen Ps t - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t ht => ?_
      rw [Finset.mem_range] at ht
      rw [pdeg_of_lt (by omega), pdeg_of_lt (by omega), plen_of_lt (by omega)]
      by_cases htj : t < j
      · have huav : ∀ i ≤ t, ∀ hi : i < Ps.length, u ∉ Ps[i] :=
          fun i hit hi => hd.not_mem_other (by omega) hi (by omega) (List.getElem_mem _)
        have hvav : ∀ i ≤ t, ∀ hi : i < Ps.length, v ∉ Ps[i] :=
          fun i hit hi => hd.not_mem_other hj hi (by omega) (List.getElem_mem _)
        have hdu := hd.lemma_D1c (by omega) (hd.sub _ (List.getElem_mem _) u (List.getElem_mem _)) huav
        have hdv := hd.lemma_D1c (by omega) (hd.sub _ (List.getElem_mem _) v (List.getElem_mem _)) hvav
        omega
      · have hteq : t = j := by omega
        have hu_eq : Ps[t]'(by omega) = Ps[j]'(by omega) := by congr 1
        have hlen_t : (Ps[t]'(by omega)).length = Ps[j].length := congrArg List.length hu_eq
        have h1' : degIn G (Ps[t]'(by omega)).toFinset u +
            degIn G (Ps[t]'(by omega)).toFinset v =
            degIn G Ps[j].toFinset u + degIn G Ps[j].toFinset v := by simp only [hu_eq]
        rw [h1', hlen_t]
        have hvav : ∀ i ≤ j, ∀ hi : i < Ps.length, v ∉ Ps[i] :=
          fun i hij hi => hd.not_mem_other hj hi (by omega) (List.getElem_mem _)
        exact hd.lemma_D2 (by omega) (hd.sub _ (List.getElem_mem _) v (List.getElem_mem _)) hvav
    omega
  have hmono : ∑ t ∈ Finset.range (j + 2), (plen Ps t - 1) ≤
      ∑ t ∈ Finset.range q, (plen Ps t - 1) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hq1)
  have hsub_sum : (∑ t ∈ Finset.range q, (plen Ps t - 1)) =
      ((Ps.take q).map List.length).sum - q := by
    rw [← hd.sum_take_sub_eq hq2]
    have heq : (∑ t ∈ Finset.range q, (plen Ps t - 1)) + q = ∑ t ∈ Finset.range q, plen Ps t := by
      have hq_eq : q = ∑ _t ∈ Finset.range q, 1 := by simp
      calc (∑ t ∈ Finset.range q, (plen Ps t - 1)) + q
          = (∑ t ∈ Finset.range q, (plen Ps t - 1)) + ∑ _t ∈ Finset.range q, 1 := by rw [← hq_eq]
        _ = ∑ t ∈ Finset.range q, ((plen Ps t - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ t ∈ Finset.range q, plen Ps t := Finset.sum_congr rfl fun t ht => by
            have htlt : t < Ps.length := by rw [Finset.mem_range] at ht; omega
            rw [plen_of_lt htlt]
            have := List.length_pos_of_ne_nil (hd.ne_nil (Ps[t]'htlt) (List.getElem_mem htlt))
            omega
    omega
  omega

private lemma GreedyDecomp.cor_D4 {G : SimpleGraph V} {U : Finset V} {Ps : List (List V)}
    (hd : GreedyDecomp G U Ps) {idx : ℕ} (hidx : idx < Ps.length)
    {w : V} (hw : w ∈ Ps[idx])
    (hw_end : ∀ (h0 : 0 < Ps[idx].length), w = Ps[idx][0]'h0 ∨ w = Ps[idx][Ps[idx].length - 1]'(by omega)) :
    degIn G U w ≤ U.card - (idx + 1) ∧
    ((∀ h0 : 0 < Ps.length, 3 ≤ Ps[0].length) → 1 ≤ idx → degIn G U w ≤ U.card - (idx + 2)) ∧
    ((∀ h0 : 0 < Ps.length, Ps[0].length ≤ 2) → 1 ≤ idx → degIn G U w ≤ 1) := by
  have h0P : 0 < Ps.length := by omega
  have hwU : w ∈ U := hd.sub _ (List.getElem_mem _) w hw
  have hdeg_sum : degIn G U w = ∑ t ∈ Finset.range (idx + 1), pdeg G Ps w t := by
    rw [hd.sum_degIn_eq_sum_range w]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun t ht hnot => ?_
    rw [Finset.mem_range] at ht hnot
    rw [pdeg_of_lt ht]
    refine degIn_eq_zero_of_forall_not_adj fun u hu => ?_
    rw [List.mem_toFinset] at hu
    have huav : ∀ i ≤ idx, ∀ hi : i < Ps.length, u ∉ Ps[i] :=
      fun i hii hi => hd.not_mem_other ht hi (by omega) hu
    have hD1 := hd.lemma_D1a hidx (hd.sub _ (List.getElem_mem _) u hu) huav
    have hlen_pos : 0 < Ps[idx].length := List.length_pos_of_ne_nil (hd.ne_nil _ (List.getElem_mem _))
    rcases hw_end hlen_pos with rfl | rfl
    · exact fun h => hD1.1 h.symm
    · exact fun h => hD1.2 h.symm
  have hterm_le : ∀ t < idx + 1, pdeg G Ps w t ≤ plen Ps t - 1 := by
    intro t ht
    have htlt : t < Ps.length := by omega
    rw [pdeg_of_lt htlt, plen_of_lt htlt]
    by_cases hteq : t = idx
    · have ht_eq_P : Ps[t]'htlt = Ps[idx]'hidx := by congr 1
      rw [ht_eq_P]
      have := degIn_le_card_sub_one G Ps[idx].toFinset (List.mem_toFinset.mpr hw)
      rwa [List.toFinset_card_of_nodup (hd.is_path _ (List.getElem_mem hidx)).1] at this
    · have hwav : ∀ i ≤ t, ∀ hi : i < Ps.length, w ∉ Ps[i] :=
        fun i hit hi => hd.not_mem_other hidx hi (by omega) hw
      have := hd.lemma_D1c htlt hwU hwav
      omega
  have hsub_sum : ∑ t ∈ Finset.range (idx + 1), (plen Ps t - 1) =
      ((Ps.take (idx + 1)).map List.length).sum - (idx + 1) := by
    rw [← hd.sum_take_sub_eq (by omega)]
    have heq : (∑ t ∈ Finset.range (idx + 1), (plen Ps t - 1)) + (idx + 1) =
        ∑ t ∈ Finset.range (idx + 1), plen Ps t := by
      have hq_eq : idx + 1 = ∑ _t ∈ Finset.range (idx + 1), 1 := by simp
      calc (∑ t ∈ Finset.range (idx + 1), (plen Ps t - 1)) + (idx + 1)
          = (∑ t ∈ Finset.range (idx + 1), (plen Ps t - 1)) + ∑ _t ∈ Finset.range (idx + 1), 1 := by rw [← hq_eq]
        _ = ∑ t ∈ Finset.range (idx + 1), ((plen Ps t - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ t ∈ Finset.range (idx + 1), plen Ps t := Finset.sum_congr rfl fun t ht => by
            have htlt : t < Ps.length := by rw [Finset.mem_range] at ht; omega
            rw [plen_of_lt htlt]
            have := List.length_pos_of_ne_nil (hd.ne_nil (Ps[t]'htlt) (List.getElem_mem htlt))
            omega
    omega
  have hRle : ((Ps.take (idx + 1)).map List.length).sum ≤ U.card := hd.sum_take_le_card (idx + 1)
  have hidx_le_R : idx + 1 ≤ ((Ps.take (idx + 1)).map List.length).sum := by
    rw [← hd.sum_take_sub_eq (by omega)]
    calc idx + 1 = ∑ _t ∈ Finset.range (idx + 1), 1 := by simp
      _ ≤ ∑ t ∈ Finset.range (idx + 1), plen Ps t :=
        Finset.sum_le_sum fun t ht => by
          have htlt : t < Ps.length := by rw [Finset.mem_range] at ht; omega
          rw [plen_of_lt htlt]
          exact List.length_pos_of_ne_nil (hd.ne_nil (Ps[t]'htlt) (List.getElem_mem htlt))
  refine ⟨?_, ?_, ?_⟩
  · rw [hdeg_sum]
    have := Finset.sum_le_sum fun t ht => hterm_le t (Finset.mem_range.mp ht)
    omega
  · intro hr0 hpos
    have h0ge := hr0 h0P
    have hwav0 : ∀ i ≤ 0, ∀ hi : i < Ps.length, w ∉ Ps[i] :=
      fun i hi0 hi => hd.not_mem_other hidx hi (by omega) hw
    have hd0 := hd.lemma_D1c h0P hwU hwav0
    rw [hdeg_sum]
    have hsplit : ∑ t ∈ Finset.range (idx + 1), pdeg G Ps w t + 1 ≤
        ∑ t ∈ Finset.range (idx + 1), (plen Ps t - 1) := by
      have h0mem : 0 ∈ Finset.range (idx + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0mem,
        ← Finset.add_sum_erase _ (fun t => plen Ps t - 1) h0mem]
      have hrest : ∑ t ∈ (Finset.range (idx + 1)).erase 0, pdeg G Ps w t ≤
          ∑ t ∈ (Finset.range (idx + 1)).erase 0, (plen Ps t - 1) :=
        Finset.sum_le_sum fun t ht => hterm_le t (Finset.mem_range.mp (Finset.mem_of_mem_erase ht))
      rw [pdeg_of_lt h0P, plen_of_lt h0P]
      omega
    omega
  · intro hr0 hpos
    have h0le := hr0 h0P
    rw [hdeg_sum]
    have hpt : ∀ t ∈ Finset.range (idx + 1), pdeg G Ps w t ≤ if t = idx then 1 else 0 := by
      intro t ht
      rw [Finset.mem_range] at ht
      have htlt : t < Ps.length := by omega
      rw [pdeg_of_lt htlt]
      have htlen : Ps[t].length ≤ 2 := le_trans (hd.mono_len (Nat.zero_le t) htlt) h0le
      by_cases hteq : t = idx
      · have ht_eq_P : Ps[t]'htlt = Ps[idx]'hidx := by congr 1
        rw [ht_eq_P, if_pos hteq]
        have hlen_idx : Ps[idx].length ≤ 2 := by rw [← ht_eq_P]; exact htlen
        have := degIn_le_card_sub_one G Ps[idx].toFinset (List.mem_toFinset.mpr hw)
        rw [List.toFinset_card_of_nodup (hd.is_path _ (List.getElem_mem hidx)).1] at this
        omega
      · simp only [hteq, ite_false]
        have hwav : ∀ i ≤ t, ∀ hi : i < Ps.length, w ∉ Ps[i] :=
          fun i hit hi => hd.not_mem_other hidx hi (by omega) hw
        have := hd.lemma_D1c htlt hwU hwav
        omega
    calc ∑ t ∈ Finset.range (idx + 1), pdeg G Ps w t
        ≤ ∑ t ∈ Finset.range (idx + 1), if t = idx then 1 else 0 := Finset.sum_le_sum hpt
      _ = 1 := by simp

private lemma GreedyDecomp.r0_r1_ge {G : SimpleGraph V} {U : Finset V} {Ps : List (List V)}
    (hd : GreedyDecomp G U Ps) (hsum : 3 ≤ ∑ v ∈ U, degIn G U v) :
    (∀ h0 : 0 < Ps.length, 3 ≤ Ps[0].length) ∨
    (∃ h1 : 1 < Ps.length, Ps[0].length = 2 ∧ Ps[1].length = 2) := by
  by_cases hU : U.Nonempty
  · have h0P : 0 < Ps.length := by
      by_contra h
      have hnil : Ps = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain ⟨u, hu⟩ := hU
      obtain ⟨P, hP, _⟩ := hd.cover u hu
      simp [hnil] at hP
    by_cases h3 : 3 ≤ Ps[0].length
    · exact Or.inl (fun _ => h3)
    · right
      have h0pos : 0 < Ps[0].length := List.length_pos_of_ne_nil (hd.ne_nil _ (List.getElem_mem _))
      have h0le2 : Ps[0].length ≤ 2 := by omega
      by_cases h0eq1 : Ps[0].length = 1
      · exfalso
        have hzero : ∑ v ∈ U, degIn G U v = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          rw [hd.degIn_eq_sum v]
          refine List.sum_eq_zero fun m hm => ?_
          obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hm
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hP
          have htlen : Ps[t].length = 1 := by
            have h1 := hd.mono_len (Nat.zero_le t) ht
            have h2 := List.length_pos_of_ne_nil (hd.ne_nil (Ps[t]'ht) (List.getElem_mem ht))
            omega
          by_cases hvP : v ∈ Ps[t]
          · have := degIn_le_card_sub_one G Ps[t].toFinset (List.mem_toFinset.mpr hvP)
            rw [List.toFinset_card_of_nodup (hd.is_path _ (List.getElem_mem _)).1] at this
            omega
          · have hcov : ∃ s, ∃ hs : s < Ps.length, v ∈ Ps[s]'hs := by
              obtain ⟨Q, hQ, hvQ⟩ := hd.cover v hv
              obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hQ
              exact ⟨s, hs, hvQ⟩
            obtain ⟨s, hs, hvs⟩ := hcov
            have hst : s ≠ t := fun h => hvP (h ▸ hvs)
            rcases Nat.lt_or_gt_of_ne hst with hlt | hgt
            · refine degIn_eq_zero_of_forall_not_adj fun u hu => ?_
              rw [List.mem_toFinset] at hu
              have huav : ∀ i ≤ s, ∀ hi : i < Ps.length, u ∉ Ps[i] :=
                fun i his hi => hd.not_mem_other ht hi (by omega) hu
              have hslen : Ps[s].length = 1 := by
                have h1 := hd.mono_len (Nat.zero_le s) hs
                have h2 := List.length_pos_of_ne_nil (hd.ne_nil (Ps[s]'hs) (List.getElem_mem hs))
                omega
              have hvs0 : v = Ps[s][0]'(by omega) := by
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvs
                congr 1; omega
              rw [hvs0]
              exact fun h => (hd.lemma_D1a hs (hd.sub _ (List.getElem_mem _) u hu) huav).1 h.symm
            · have hvav : ∀ i ≤ t, ∀ hi : i < Ps.length, v ∉ Ps[i] :=
                fun i hit hi => hd.not_mem_other hs hi (by omega) hvs
              have := hd.lemma_D1c ht hv hvav
              omega
        omega
      · have h0eq2 : Ps[0].length = 2 := by omega
        by_cases h1P : 1 < Ps.length
        · have h1le2 : Ps[1].length ≤ 2 :=
            le_trans (hd.mono_len (Nat.zero_le 1) h1P) (le_of_eq h0eq2)
          have h1pos : 0 < Ps[1].length :=
          List.length_pos_of_ne_nil (hd.ne_nil (Ps[1]'h1P) (List.getElem_mem h1P))
          by_cases h1eq2 : Ps[1].length = 2
          · exact ⟨h1P, h0eq2, h1eq2⟩
          · exfalso
            have h1eq1 : Ps[1].length = 1 := by omega
            have hle2 : ∑ v ∈ U, degIn G U v ≤ 2 := by
              have hpt : ∀ v ∈ U, degIn G U v ≤ if v ∈ Ps[0] then 1 else 0 := by
                intro v hv
                by_cases hv0 : v ∈ Ps[0]
                · simp only [hv0, ite_true]
                  have := (hd.cor_D4 h0P hv0 (fun hpos => by
                    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv0
                    have : i = 0 ∨ i = 1 := by omega
                    rcases this with rfl | rfl
                    · exact Or.inl rfl
                    · exact Or.inr (by simp [h0eq2]))).1
                  have hdeg : degIn G U v = degIn G Ps[0].toFinset v := by
                    rw [hd.sum_degIn_eq_sum_range v]
                    have : 0 ∈ Finset.range Ps.length := Finset.mem_range.mpr h0P
                    rw [Finset.sum_eq_single 0]
                    · rw [pdeg_of_lt h0P]
                    · intro t ht ht0
                      rw [Finset.mem_range] at ht
                      rw [pdeg_of_lt ht]
                      refine degIn_eq_zero_of_forall_not_adj fun u hu => ?_
                      rw [List.mem_toFinset] at hu
                      have huav : ∀ i ≤ 0, ∀ hi : i < Ps.length, u ∉ Ps[i] :=
                        fun i hi0 hi => hd.not_mem_other ht hi (by omega) hu
                      have hD1 := hd.lemma_D1a h0P (hd.sub _ (List.getElem_mem _) u hu) huav
                      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv0
                      have : i = 0 ∨ i = 1 := by omega
                      rcases this with rfl | rfl
                      · exact fun h => hD1.1 h.symm
                      · exact fun h => hD1.2 (by simpa [h0eq2] using h.symm)
                    · intro h; exact absurd this h
                  rw [hdeg]
                  have hsub := degIn_le_card_sub_one G Ps[0].toFinset (List.mem_toFinset.mpr hv0)
                  rw [List.toFinset_card_of_nodup (hd.is_path _ (List.getElem_mem _)).1] at hsub
                  omega
                · simp only [hv0, ite_false]
                  obtain ⟨Q, hQ, hvQ⟩ := hd.cover v hv
                  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hQ
                  have hs1 : 1 ≤ s := by
                    by_contra h; exact hv0 (by simpa [show s = 0 by omega] using hvQ)
                  have hslen : Ps[s].length = 1 := by
                    have h1 := hd.mono_len hs1 hs
                    have h2 := List.length_pos_of_ne_nil (hd.ne_nil (Ps[s]'hs) (List.getElem_mem hs))
                    omega
                  have := (hd.cor_D4 hs hvQ (fun hpos => by
                    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvQ
                    exact Or.inl (by congr 1; omega))).2.2 (fun _ => by omega) hs1
                  have hdeg : degIn G U v = 0 := by
                    rw [hd.sum_degIn_eq_sum_range v]
                    refine Finset.sum_eq_zero fun t ht => ?_
                    rw [Finset.mem_range] at ht
                    rw [pdeg_of_lt ht]
                    by_cases hts : t = s
                    · have ht_eq_P : Ps[t]'ht = Ps[s]'hs := by congr 1
                      rw [ht_eq_P]
                      have hsub := degIn_le_card_sub_one G Ps[s].toFinset (List.mem_toFinset.mpr hvQ)
                      rw [List.toFinset_card_of_nodup (hd.is_path _ (List.getElem_mem hs)).1] at hsub
                      omega
                    · rcases Nat.lt_or_gt_of_ne hts with hlt | hgt
                      · have hvav : ∀ i ≤ t, ∀ hi : i < Ps.length, v ∉ Ps[i] :=
                          fun i hit hi => hd.not_mem_other hs hi (by omega) hvQ
                        have hD := hd.lemma_D1c ht hv hvav
                        have htlen : Ps[t].length ≤ 2 := le_trans (hd.mono_len (Nat.zero_le t) ht) (by omega)
                        omega
                      · refine degIn_eq_zero_of_forall_not_adj fun u hu => ?_
                        rw [List.mem_toFinset] at hu
                        have huav : ∀ i ≤ s, ∀ hi : i < Ps.length, u ∉ Ps[i] :=
                          fun i his hi => hd.not_mem_other ht hi (by omega) hu
                        have hD1 := hd.lemma_D1a hs (hd.sub _ (List.getElem_mem _) u hu) huav
                        have hvs0 : v = Ps[s][0]'(by omega) := by
                          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvQ
                          congr 1; omega
                        rw [hvs0]
                        exact fun h => hD1.1 h.symm
                  omega
              calc ∑ v ∈ U, degIn G U v
                  ≤ ∑ v ∈ U, if v ∈ Ps[0] then 1 else 0 := Finset.sum_le_sum hpt
                _ = (U.filter (fun v => v ∈ Ps[0])).card := by rw [Finset.card_filter]
                _ ≤ Ps[0].toFinset.card := Finset.card_le_card (fun v hv =>
                  List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2)
                _ = Ps[0].length := List.toFinset_card_of_nodup (hd.is_path _ (List.getElem_mem _)).1
                _ = 2 := h0eq2
            omega
        · exfalso
          have hPslen : Ps.length = 1 := by omega
          have hUcard : U.card = 2 := by
            have hsuml := hd.sum_lengths
            have hPs_eq : Ps = [Ps[0]'h0P] := List.ext_getElem (by simp [hPslen]) (fun i hi1 hi2 => by
              have hi0 : i = 0 := by simp at hi2; exact hi2
              subst hi0; rfl)
            rw [hPs_eq] at hsuml
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, h0eq2] at hsuml
            exact hsuml.symm
          have hle2 : ∑ v ∈ U, degIn G U v ≤ 2 := by
            calc ∑ v ∈ U, degIn G U v
                ≤ ∑ _v ∈ U, 1 := Finset.sum_le_sum fun v hv => by
                  have := degIn_le_card_sub_one G U hv; omega
              _ = U.card := by simp
              _ = 2 := hUcard
          omega
  · have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    subst hUe; simp at hsum

end Greedy

section Stitch

variable {V : Type*} [DecidableEq V]

private lemma exists_distinct_pick (Ss : List (Finset V))
    (hcard : ∀ (i : ℕ) (hi : i < Ss.length), i < Ss[i].card) :
    ∃ (xs : List V) (hlen : xs.length = Ss.length), xs.Nodup ∧
      ∀ (i : ℕ) (hi : i < Ss.length), xs[i]'(hlen ▸ hi) ∈ Ss[i] := by
  have haux : ∀ (m : ℕ) (hm : m ≤ Ss.length),
      ∃ (xs : List V) (hlen : xs.length = m), xs.Nodup ∧
        ∀ (i : ℕ) (hi : i < m), xs[i]'(hlen ▸ hi) ∈ Ss[i]'(by omega) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨[], rfl, List.nodup_nil, fun _ h => by simp at h⟩
    | succ m ih =>
      intro hm
      obtain ⟨xs, hlen, hnd, hmem⟩ := ih (by omega)
      have hpos : 0 < (Ss[m]'(by omega) \ xs.toFinset).card := by
        have h1 := hcard m (by omega)
        have h2 := Finset.le_card_sdiff xs.toFinset (Ss[m]'(by omega))
        have h3 : xs.toFinset.card = m := by rw [List.toFinset_card_of_nodup hnd, hlen]
        omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      have haS : a ∈ Ss[m]'(by omega) := (Finset.mem_sdiff.mp ha).1
      have haN : a ∉ xs := by simpa using (Finset.mem_sdiff.mp ha).2
      refine ⟨xs ++ [a], by simp [hlen], ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton a, fun u hu v hv huv => by
          simp only [List.mem_singleton] at hv
          exact haN (hv ▸ huv ▸ hu)⟩
      · intro i hi
        by_cases him : i < m
        · rw [List.getElem_append_left (by omega)]
          exact hmem i him
        · have hieq : i = m := by omega
          rw [List.getElem_append_right (by omega)]
          have h0 : ([a])[i - xs.length]'(by simp [hlen]; omega) = a := by simp [hlen, hieq]
          rw [h0]; simpa [hieq] using haS
  exact haux Ss.length (le_refl _)

private def interleave : List (List V) → List V → List V
  | [Q], [] => Q
  | Q :: Qs, a :: as => Q ++ a :: interleave Qs as
  | _, _ => []

private lemma interleave_length : ∀ (Qs : List (List V)) (bs : List V),
    Qs.length = bs.length + 1 →
    (interleave Qs bs).length = (Qs.map List.length).sum + bs.length
  | [Q], [], _ => by simp [interleave]
  | Q :: Q2 :: rest, a :: as, h => by
    have h' : (Q2 :: rest).length = as.length + 1 := by
      simp only [List.length_cons] at h ⊢; omega
    simp only [interleave, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    rw [interleave_length (Q2 :: rest) as h']
    simp only [List.map_cons, List.sum_cons]
    omega
  | [], _, h => by simp at h
  | [_], _ :: _, h => by simp at h
  | _ :: _ :: _, [], h => by simp at h

private lemma interleave_mem : ∀ (Qs : List (List V)) (bs : List V),
    Qs.length = bs.length + 1 →
    ∀ v, v ∈ interleave Qs bs ↔ (∃ Q ∈ Qs, v ∈ Q) ∨ v ∈ bs
  | [Q], [], _, v => by simp [interleave]
  | Q :: Q2 :: rest, a :: as, h, v => by
    have h' : (Q2 :: rest).length = as.length + 1 := by
      simp only [List.length_cons] at h ⊢; omega
    simp only [interleave, List.mem_append, List.mem_cons]
    rw [interleave_mem (Q2 :: rest) as h' v]
    constructor
    · rintro (hQ | rfl | ⟨R, hR, hvR⟩ | hvas)
      · exact Or.inl ⟨Q, Or.inl rfl, hQ⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨R, Or.inr (List.mem_cons.mp hR), hvR⟩
      · exact Or.inr (Or.inr hvas)
    · rintro (⟨R, hR, hvR⟩ | (rfl | hvas))
      · rcases hR with hRQ | hR'
        · exact Or.inl (hRQ ▸ hvR)
        · exact Or.inr (Or.inr (Or.inl ⟨R, List.mem_cons.mpr hR', hvR⟩))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr hvas))
  | [], _, h, _ => by simp at h
  | [_], _ :: _, h, _ => by simp at h
  | _ :: _ :: _, [], h, _ => by simp at h

private lemma interleave_head : ∀ (Qs : List (List V)) (bs : List V)
    (hlen : Qs.length = bs.length + 1)
    (hQ0 : 0 < (Qs[0]'(by omega)).length),
    ∃ hpos : 0 < (interleave Qs bs).length,
      (interleave Qs bs)[0]'hpos = (Qs[0]'(by omega))[0]'hQ0
  | [Q], [], _, hQ0 => ⟨by simpa [interleave] using hQ0, by simp [interleave]⟩
  | Q :: Q2 :: rest, a :: as, _, hQ0 =>
    ⟨by simp [interleave], by
      simp only [interleave]
      exact List.getElem_append_left hQ0⟩
  | [], _, h, _ => by simp at h
  | [_], _ :: _, h, _ => by simp at h
  | _ :: _ :: _, [], h, _ => by simp at h

private lemma interleave_last : ∀ (Qs : List (List V)) (bs : List V)
    (hlen : Qs.length = bs.length + 1)
    (hQl : 0 < (Qs[bs.length]'(by omega)).length),
    ∃ hpos : 0 < (interleave Qs bs).length,
      (interleave Qs bs)[(interleave Qs bs).length - 1]'(by omega) =
        (Qs[bs.length]'(by omega))[(Qs[bs.length]'(by omega)).length - 1]'(by omega)
  | [Q], [], _, hQl => ⟨by simpa [interleave] using hQl, by simp [interleave]⟩
  | Q :: Q2 :: rest, a :: as, h, hQl => by
    have h' : (Q2 :: rest).length = as.length + 1 := by
      simp only [List.length_cons] at h ⊢; omega
    obtain ⟨hpos, hlast⟩ := interleave_last (Q2 :: rest) as h' (by simpa using hQl)
    refine ⟨by simp [interleave], ?_⟩
    simp only [interleave]
    rw [List.getElem_append_right (by simp)]
    have hidx : (Q ++ a :: interleave (Q2 :: rest) as).length - 1 - Q.length =
        (interleave (Q2 :: rest) as).length - 1 + 1 := by
      simp only [List.length_append, List.length_cons]; omega
    simp only [hidx, List.getElem_cons_succ]
    simpa using hlast
  | [], _, h, _ => by simp at h
  | [_], _ :: _, h, _ => by simp at h
  | _ :: _ :: _, [], h, _ => by simp at h

private lemma interleave_isPath {G : SimpleGraph V} :
    ∀ (Qs : List (List V)) (bs : List V)
      (hlen : Qs.length = bs.length + 1)
      (hQ : ∀ Q ∈ Qs, IsPath G Q ∧ 0 < Q.length)
      (hQpos : ∀ (j : ℕ) (hj : j < Qs.length), 0 < (Qs[j]'hj).length),
      Qs.Pairwise (fun P Q => ∀ v, v ∈ P → v ∉ Q) →
      bs.Nodup →
      (∀ b ∈ bs, ∀ Q ∈ Qs, b ∉ Q) →
      (∀ (j : ℕ) (hj : j < bs.length),
        G.Adj ((Qs[j]'(by omega))[(Qs[j]'(by omega)).length - 1]'(by
          have := hQpos j (by omega); omega)) (bs[j]'hj) ∧
        G.Adj (bs[j]'hj) ((Qs[j + 1]'(by omega))[0]'(hQpos (j + 1) (by omega)))) →
      IsPath G (interleave Qs bs)
  | [Q], [], _, hQ, _, _, _, _, _ => (hQ Q (by simp)).1
  | Q :: Q2 :: rest, a :: as, hlen, hQ, hQpos, hdisj, hbsnd, hbQ, hbr => by
    have hlen' : (Q2 :: rest).length = as.length + 1 := by
      simp only [List.length_cons] at hlen ⊢; omega
    rw [List.pairwise_cons] at hdisj
    rw [List.nodup_cons] at hbsnd
    have hrec : IsPath G (interleave (Q2 :: rest) as) :=
      interleave_isPath (Q2 :: rest) as hlen'
        (fun R hR => hQ R (by simp [hR]))
        (fun j hj => hQpos (j + 1) (by simp only [List.length_cons] at hj ⊢; omega))
        hdisj.2 hbsnd.2
        (fun b hb R hR => hbQ b (by simp [hb]) R (by simp [hR]))
        (fun j hj => hbr (j + 1) (by simp only [List.length_cons] at hj ⊢; omega))
    obtain ⟨hQpath, hQ0pos⟩ := hQ Q (by simp)
    have hQ2pos : 0 < Q2.length := (hQ Q2 (by simp)).2
    obtain ⟨hpos_i, hhead_i⟩ := interleave_head (Q2 :: rest) as hlen' hQ2pos
    obtain ⟨hbr0_L, hbr0_R⟩ := hbr 0 (by simp)
    have htail : IsPath G (a :: interleave (Q2 :: rest) as) := by
      refine IsPath.cons hrec hpos_i ?_ (by rw [hhead_i]; exact hbr0_R)
      rw [interleave_mem (Q2 :: rest) as hlen']
      rintro (⟨R, hR, haR⟩ | haas)
      · exact hbQ a (by simp) R (by simp [hR]) haR
      · exact hbsnd.1 haas
    simp only [interleave]
    refine IsPath.append hQpath htail hQ0pos (by simp) ?_ hbr0_L
    intro v hvQ hvt
    simp only [List.mem_cons] at hvt
    rcases hvt with rfl | hvi
    · exact hbQ v (by simp) Q (by simp) hvQ
    · rw [interleave_mem (Q2 :: rest) as hlen'] at hvi
      rcases hvi with ⟨R, hR, hvR⟩ | hvas
      · exact hdisj.1 R hR v hvQ hvR
      · exact hbQ v (by simp [hvas]) Q (by simp) hvQ
  | [], _, h, _, _, _, _, _, _ => by simp at h
  | [_], _ :: _, h, _, _, _, _, _, _ => by simp at h
  | _ :: _ :: _, [], h, _, _, _, _, _, _ => by simp at h

private lemma stitch_cycle {k l : ℕ} {G : SimpleGraph (Fin (2 * k + 2 * l - 1))}
    (hk : 3 ≤ k) (hl : k ≤ l)
    {x : Fin (2 * k + 2 * l - 1)}
    (hAcard : (Finset.univ.filter (G.Adj x)).card = k + l - 1)
    {Qs : List (List (Fin (2 * k + 2 * l - 1)))}
    {bs : List (Fin (2 * k + 2 * l - 1))}
    {aStart aEnd : Fin (2 * k + 2 * l - 1)}
    (hlen : Qs.length = bs.length + 1)
    (hy_le : bs.length ≤ k - 3)
    (hsum : (Qs.map List.length).sum = 2 * k - 3 - bs.length)
    (hQ : ∀ Q ∈ Qs, IsPath G Q ∧ 0 < Q.length)
    (hQB : ∀ Q ∈ Qs, ∀ v ∈ Q, v ∈ (Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x)))
    (hdisj : Qs.Pairwise (fun P Q => ∀ v, v ∈ P → v ∉ Q))
    (haS_A : aStart ∈ Finset.univ.filter (G.Adj x))
    (haE_A : aEnd ∈ Finset.univ.filter (G.Adj x))
    (hbs_A : ∀ b ∈ bs, b ∈ Finset.univ.filter (G.Adj x))
    (hA_nd : (aStart :: aEnd :: bs).Nodup)
    (hstart : G.Adj aStart ((Qs[0]'(by omega))[0]'((hQ _ (List.getElem_mem (by omega))).2)))
    (hend : G.Adj ((Qs[bs.length]'(by omega))[(Qs[bs.length]'(by omega)).length - 1]'(by
      have := (hQ _ (List.getElem_mem (show bs.length < Qs.length by omega))).2; omega)) aEnd)
    (hbr : ∀ (j : ℕ) (hj : j < bs.length),
      G.Adj ((Qs[j]'(by omega))[(Qs[j]'(by omega)).length - 1]'(by
        have := (hQ _ (List.getElem_mem (show j < Qs.length by omega))).2; omega)) (bs[j]'hj) ∧
      G.Adj (bs[j]'hj) ((Qs[j + 1]'(by omega))[0]'(
        (hQ _ (List.getElem_mem (show j + 1 < Qs.length by omega))).2))) :
    HasCycleWithLeaves G k l := by
  let A := Finset.univ.filter (G.Adj x)
  let B := (Finset.univ.erase x) \ A
  have hABdisj : Disjoint A B := disjoint_sdiff_self_right
  have hnotA_Q : ∀ a ∈ A, ∀ Q ∈ Qs, a ∉ Q := fun a ha Q hQm haQ =>
    Finset.disjoint_left.mp hABdisj ha (hQB Q hQm a haQ)
  have hx_notA : x ∉ A := by simp [A]
  have hx_notQ : ∀ Q ∈ Qs, x ∉ Q := fun Q hQm hxQ => by
    have := hQB Q hQm x hxQ; simp at this
  have hAnd_s : aStart ≠ aEnd ∧ aStart ∉ bs ∧ aEnd ∉ bs ∧ bs.Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hA_nd
    exact ⟨hA_nd.1.1, hA_nd.1.2, hA_nd.2.1, hA_nd.2.2⟩
  obtain ⟨haSE, haSbs, haEbs, hbsnd⟩ := hAnd_s
  let mid := interleave Qs bs
  have hmid_len : mid.length = 2 * k - 3 := by
    rw [interleave_length Qs bs hlen, hsum]; omega
  have hQpos : ∀ (j : ℕ) (hj : j < Qs.length), 0 < (Qs[j]'hj).length :=
    fun j hj => (hQ (Qs[j]'hj) (List.getElem_mem hj)).2
  have hmid_path : IsPath G mid :=
    interleave_isPath Qs bs hlen hQ hQpos hdisj hbsnd
      (fun b hb Q hQm => hnotA_Q b (hbs_A b hb) Q hQm) hbr
  obtain ⟨hmid_pos, hmid_head⟩ := interleave_head Qs bs hlen (hQpos 0 (by omega))
  obtain ⟨_, hmid_last⟩ := interleave_last Qs bs hlen (hQpos bs.length (by omega))
  have hmid_mem : ∀ v, v ∈ mid ↔ (∃ Q ∈ Qs, v ∈ Q) ∨ v ∈ bs :=
    interleave_mem Qs bs hlen
  let C := x :: aStart :: (mid ++ [aEnd])
  have hClen : C.length = 2 * k := by simp [C, hmid_len]; omega
  have hx_nmid : x ∉ mid := by
    rw [hmid_mem]
    rintro (⟨Q, hQm, hxQ⟩ | hxbs)
    · exact hx_notQ Q hQm hxQ
    · exact hx_notA (hbs_A x hxbs)
  have haS_nmid : aStart ∉ mid := by
    rw [hmid_mem]
    rintro (⟨Q, hQm, haQ⟩ | habs)
    · exact hnotA_Q aStart haS_A Q hQm haQ
    · exact haSbs habs
  have haE_nmid : aEnd ∉ mid := by
    rw [hmid_mem]
    rintro (⟨Q, hQm, haQ⟩ | habs)
    · exact hnotA_Q aEnd haE_A Q hQm haQ
    · exact haEbs habs
  have haSx : G.Adj x aStart := (Finset.mem_filter.mp haS_A).2
  have haEx : G.Adj x aEnd := (Finset.mem_filter.mp haE_A).2
  have hCnd : C.Nodup := by
    simp only [C, List.nodup_cons, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, not_or, not_false_eq_true, and_true]
    refine ⟨⟨G.ne_of_adj haSx, hx_nmid, G.ne_of_adj haEx⟩, ⟨haS_nmid, haSE⟩, ?_⟩
    rw [List.nodup_append]
    exact ⟨hmid_path.1, List.nodup_singleton aEnd, fun u hu v hv huv => by
      simp only [List.mem_singleton] at hv
      exact haE_nmid (hv ▸ huv ▸ hu)⟩
  have hCget : ∀ (j : ℕ) (hj : j + 2 < C.length),
      C[j + 2]'hj = (mid ++ [aEnd])[j]'(by
        simp only [C, List.length_cons, List.length_append, List.length_singleton] at hj ⊢; omega) :=
    fun j hj => by simp [C]
  have hC : IsCycle G C := by
    refine ⟨by omega, hCnd, ?_⟩
    intro i hi
    have hik : i < 2 * k := by omega
    by_cases h0 : i = 0
    · subst h0
      have hm : (0 + 1) % C.length = 1 := by rw [hClen]; exact Nat.mod_eq_of_lt (by omega)
      simp [C, hm, haSx]
    · by_cases h1 : i = 1
      · subst h1
        have hm : (1 + 1) % C.length = 2 := by rw [hClen]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hm]
        have hc1 : C[1]'(by omega) = aStart := by simp [C]
        have hc2 : C[2]'(by omega) = mid[0]'hmid_pos := by
          rw [hCget 0 (by omega)]; exact List.getElem_append_left hmid_pos
        rw [hc1, hc2, hmid_head]; exact hstart
      · by_cases hmid_i : i + 1 < 2 * k - 1
        · have hm : (i + 1) % C.length = i + 1 := by rw [hClen]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hm]
          have hci : C[i]'(by omega) = mid[i - 2]'(by omega) := by
            have := hCget (i - 2) (by omega)
            rw [List.getElem_append_left (by omega)] at this
            simpa [show i - 2 + 2 = i by omega] using this
          have hci1 : C[i + 1]'(by omega) = mid[i - 1]'(by omega) := by
            have := hCget (i - 1) (by omega)
            rw [List.getElem_append_left (by omega)] at this
            simpa [show i - 1 + 2 = i + 1 by omega] using this
          rw [hci, hci1]
          simpa [show i - 1 = (i - 2) + 1 by omega] using hmid_path.2 (i - 2) (by omega)
        · by_cases hpen : i = 2 * k - 2
          · subst hpen
            have hm : (2 * k - 2 + 1) % C.length = 2 * k - 1 := by
              rw [hClen, show 2 * k - 2 + 1 = 2 * k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
            simp only [hm]
            have hci : C[2 * k - 2]'(by omega) = mid[mid.length - 1]'(by omega) := by
              have := hCget (2 * k - 4) (by omega)
              rw [List.getElem_append_left (by omega)] at this
              have hstep : C[2 * k - 2]'(by omega) = C[(2 * k - 4) + 2]'(by omega) := by congr 1; omega
              rw [hstep, this]; congr 1; omega
            have hci1 : C[2 * k - 1]'(by omega) = aEnd := by
              have := hCget (2 * k - 3) (by omega)
              rw [List.getElem_append_right (by omega)] at this
              simpa [show 2 * k - 3 + 2 = 2 * k - 1 by omega, hmid_len] using this
            rw [hci, hci1, hmid_last]; exact hend
          · have hi_eq : i = 2 * k - 1 := by omega
            subst hi_eq
            have hm : (2 * k - 1 + 1) % C.length = 0 := by rw [hClen]; rw [show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self]
            simp only [hm]
            have hci : C[2 * k - 1]'(by omega) = aEnd := by
              have := hCget (2 * k - 3) (by omega)
              rw [List.getElem_append_right (by omega)] at this
              simpa [show 2 * k - 3 + 2 = 2 * k - 1 by omega, hmid_len] using this
            have hc0 : C[0]'(by omega) = x := by simp [C]
            rw [hci, hc0]; exact haEx.symm
  let used := (aStart :: aEnd :: bs).toFinset
  let L := A \ used
  have hused_sub : used ⊆ A := by
    intro u hu
    simp only [used, List.mem_toFinset, List.mem_cons] at hu
    rcases hu with rfl | rfl | hub
    · exact haS_A
    · exact haE_A
    · exact hbs_A u hub
  have hLcard : l ≤ L.card := by
    rw [Finset.card_sdiff_of_subset hused_sub, hAcard, List.toFinset_card_of_nodup hA_nd]
    simp only [List.length_cons]
    omega
  have hL : ∀ u ∈ L, u ∉ C ∧ G.Adj (C[0]'(by omega)) u := by
    intro u hu
    have huA : u ∈ A := (Finset.mem_sdiff.mp hu).1
    have huN : u ∉ used := (Finset.mem_sdiff.mp hu).2
    simp only [used, List.mem_toFinset, List.mem_cons, not_or] at huN
    have hux : G.Adj x u := (Finset.mem_filter.mp huA).2
    refine ⟨?_, by simp [C, hux]⟩
    simp only [C, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      not_or, not_false_eq_true, and_true]
    refine ⟨(G.ne_of_adj hux).symm, huN.1, ?_, huN.2.1⟩
    rw [hmid_mem]
    rintro (⟨Q, hQm, huQ⟩ | hubs)
    · exact hnotA_Q u huA Q hQm huQ
    · exact huN.2.2 hubs
  exact cycle_to_HasCycleWithLeaves (by omega) hC hClen hLcard hL

end Stitch

section Main

private lemma degIn_eq_filter_card {V : Type*} {G : SimpleGraph V} (S : Finset V) (v : V)
    {d : DecidablePred (G.Adj v)} :
    degIn G S v = (@Finset.filter V (G.Adj v) d S).card := by
  unfold degIn; exact congrArg Finset.card (by ext u; simp)

private lemma card_inter_A_ge {k l : ℕ} {G : SimpleGraph (Fin (2 * k + 2 * l - 1))}
    {A B : Finset (Fin (2 * k + 2 * l - 1))}
    (hAcard : A.card = k + l - 1)
    (hdegB_sum : ∀ b ∈ B, degIn G A b + degIn G B b = k + l - 1)
    {u v : Fin (2 * k + 2 * l - 1)} (hu : u ∈ B) (hv : v ∈ B) :
    (k + l - 1) - (degIn G B u + degIn G B v) ≤
      ((A.filter (G.Adj u)) ∩ (A.filter (G.Adj v))).card := by
  have h1 := Finset.card_union_add_card_inter (A.filter (G.Adj u)) (A.filter (G.Adj v))
  have h2 : (A.filter (G.Adj u) ∪ A.filter (G.Adj v)).card ≤ A.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hu' : (A.filter (G.Adj u)).card + (B.filter (G.Adj u)).card = k + l - 1 := by
    rw [← degIn_eq_filter_card, ← degIn_eq_filter_card]; exact hdegB_sum u hu
  have hv' : (A.filter (G.Adj v)).card + (B.filter (G.Adj v)).card = k + l - 1 := by
    rw [← degIn_eq_filter_card, ← degIn_eq_filter_card]; exact hdegB_sum v hv
  have hdu : degIn G B u = (B.filter (G.Adj u)).card := degIn_eq_filter_card B u
  have hdv : degIn G B v = (B.filter (G.Adj v)).card := degIn_eq_filter_card B v
  rw [hAcard] at h2
  omega

private lemma sum_plen_ge {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {Ps : List (List V)} (hd : GreedyDecomp G U Ps) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i < Ps.length) :
    S.card ≤ ∑ i ∈ S, plen Ps i := by
  calc S.card = ∑ _i ∈ S, 1 := by simp
    _ ≤ ∑ i ∈ S, plen Ps i := Finset.sum_le_sum fun i hi => by
      have hi' := hS i hi
      rw [plen_of_lt hi']
      exact List.length_pos_of_ne_nil (hd.ne_nil (Ps[i]'hi') (List.getElem_mem hi'))

private lemma caseA_solve {k l : ℕ} (hk : 4 ≤ k) (hl : k ≤ l)
    {G : SimpleGraph (Fin (2 * k + 2 * l - 1))}
    {x : Fin (2 * k + 2 * l - 1)}
    (hAcard : (Finset.univ.filter (G.Adj x)).card = k + l - 1)
    (hBcard : ((Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x))).card = k + l - 1)
    (hdegB_sum : ∀ b ∈ (Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x)),
      degIn G (Finset.univ.filter (G.Adj x)) b +
      degIn G ((Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x))) b = k + l - 1)
    {Ps : List (List (Fin (2 * k + 2 * l - 1)))}
    (hd : GreedyDecomp G ((Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x))) Ps)
    (hr0r1 : (∀ h0 : 0 < Ps.length, 3 ≤ Ps[0].length) ∨
             (∃ _h1 : 1 < Ps.length, Ps[0].length = 2 ∧ Ps[1].length = 2))
    {y : ℕ} (hy_ge_1 : 1 ≤ y) (hy_lt : y < Ps.length)
    (hCaseA : ((Ps.take y).map List.length).sum + y ≤ 2 * k - 4)
    (hs_prop : 2 * k - 2 ≤ ((Ps.take (y + 1)).map List.length).sum + (y + 1))
    (hRs_step : ((Ps.take (y + 1)).map List.length).sum =
      ((Ps.take y).map List.length).sum + Ps[y].length)
    (hbridge_card : ∀ (j : ℕ) (hj : j < y),
      have h1 : 0 < Ps[j].length := List.length_pos_of_ne_nil (hd.ne_nil (Ps[j]'(by omega)) (List.getElem_mem (by omega)))
      have h2 : 0 < Ps[j + 1].length := List.length_pos_of_ne_nil (hd.ne_nil (Ps[j + 1]'(by omega)) (List.getElem_mem (by omega)))
      y + 1 ≤ (((Finset.univ.filter (G.Adj x)).filter (G.Adj (Ps[j][Ps[j].length - 1]'(by omega)))) ∩
        ((Finset.univ.filter (G.Adj x)).filter (G.Adj (Ps[j + 1][0]'h2)))).card) :
    HasCycleWithLeaves G k l := by
  let A := Finset.univ.filter (G.Adj x)
  let B := (Finset.univ.erase x) \ A
  let Ry := ((Ps.take y).map List.length).sum
  have h0P : 0 < Ps.length := by omega
  have hsum_Ry : ∑ t ∈ Finset.range y, plen Ps t = Ry := hd.sum_take_sub_eq (by omega)
  let r' := 2 * k - 3 - Ry - y
  have hr'_pos : 1 ≤ r' := by omega
  have hr'_le : r' ≤ Ps[y].length := by omega
  have hy_le : y ≤ k - 3 := by
    rcases hr0r1 with h3 | ⟨_, hr0_2, hr1_2⟩
    · have hR_ge : y + 2 ≤ Ry := by
        rw [← hsum_Ry]
        have h0m : 0 ∈ Finset.range y := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h0m, plen_of_lt h0P]
        have hr0_3 := h3 h0P
        have hrest := sum_plen_ge hd ((Finset.range y).erase 0) (fun i hi => by
          have := Finset.mem_range.mp (Finset.mem_of_mem_erase hi); omega)
        rw [Finset.card_erase_of_mem h0m, Finset.card_range] at hrest
        omega
      omega
    · by_cases hy2 : 2 ≤ y
      · have hR_ge : y + 2 ≤ Ry := by
          rw [← hsum_Ry]
          have h0m : 0 ∈ Finset.range y := Finset.mem_range.mpr (by omega)
          have h1m : 1 ∈ (Finset.range y).erase 0 :=
            Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          rw [← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ h1m,
            plen_of_lt h0P, plen_of_lt (show 1 < Ps.length by omega)]
          have hrest := sum_plen_ge hd (((Finset.range y).erase 0).erase 1) (fun i hi => by
            have := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)); omega)
          rw [Finset.card_erase_of_mem h1m, Finset.card_erase_of_mem h0m, Finset.card_range] at hrest
          omega
        omega
      · omega
  let w : Fin (2 * k + 2 * l - 1) := Ps[y][r' - 1]'(by omega)
  have hwB : w ∈ B := hd.sub _ (List.getElem_mem hy_lt) w (List.getElem_mem _)
  have h0len : 0 < Ps[0].length := List.length_pos_of_ne_nil (hd.ne_nil (Ps[0]'h0P) (List.getElem_mem h0P))
  let v0 : Fin (2 * k + 2 * l - 1) := Ps[0][0]'h0len
  have hv0B : v0 ∈ B := hd.sub _ (List.getElem_mem h0P) v0 (List.getElem_mem h0len)
  have hend_card : y + 1 ≤ (A.filter (G.Adj w)).card := by
    have hwdeg : degIn G B w ≤ (k + l - 1) - (y + 1) := by
      by_cases h1 : r' = 1
      · have hD4 := (hd.cor_D4 hy_lt (w := w) (List.getElem_mem _) (fun hpos => Or.inl (by
          dsimp only [w]; congr 1; omega))).1
        simpa [hBcard] using hD4
      · by_cases hlast : r' = Ps[y].length
        · have hD4 := (hd.cor_D4 hy_lt (w := w) (List.getElem_mem _) (fun hpos => Or.inr (by
            dsimp only [w]; congr 1; omega))).1
          simpa [hBcard] using hD4
        · have hry_ge3 : 3 ≤ Ps[y].length := by omega
          rw [hd.sum_degIn_eq_sum_range w]
          have hpt : ∀ t ∈ Finset.range Ps.length,
              pdeg G Ps w t ≤
                if t < y then plen Ps t - 2
                else if t = y then plen Ps t - 1
                else plen Ps t := by
            intro t ht
            have htlt : t < Ps.length := Finset.mem_range.mp ht
            rw [pdeg_of_lt htlt, plen_of_lt htlt]
            by_cases hty : t < y
            · simp only [hty, ite_true]
              have hrt3 : 3 ≤ Ps[t].length := le_trans hry_ge3 (hd.mono_len (by omega) hy_lt)
              have hwav : ∀ i ≤ t, ∀ hi : i < Ps.length, w ∉ Ps[i] :=
                fun i hit hi => hd.not_mem_other hy_lt hi (by omega) (List.getElem_mem _)
              obtain ⟨h0na, hlna⟩ := hd.lemma_D1a htlt hwB hwav
              have hne_end : Ps[t][0]'(by omega) ≠ Ps[t][Ps[t].length - 1]'(by omega) := by
                intro heq
                have := (List.Nodup.getElem_inj_iff (hd.is_path _ (List.getElem_mem htlt)).1).mp heq
                omega
              have hsub : Ps[t].toFinset.filter (G.Adj w) ⊆
                  (Ps[t].toFinset.erase (Ps[t][0]'(by omega))).erase
                    (Ps[t][Ps[t].length - 1]'(by omega)) := by
                intro u hu
                rw [Finset.mem_filter] at hu
                refine Finset.mem_erase.mpr ⟨fun he => hlna (he ▸ hu.2),
                  Finset.mem_erase.mpr ⟨fun he => h0na (he ▸ hu.2), hu.1⟩⟩
              have hcard_le := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_end.symm,
                    List.mem_toFinset.mpr (List.getElem_mem _)⟩),
                Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.getElem_mem _)),
                List.toFinset_card_of_nodup (hd.is_path _ (List.getElem_mem htlt)).1] at hcard_le
              exact hcard_le
            · by_cases hteq : t = y
              · have ht_eq_P : Ps[t]'htlt = Ps[y]'hy_lt := by congr 1
                rw [ht_eq_P, if_neg (by omega), if_pos hteq]
                have := degIn_le_card_sub_one G Ps[y].toFinset (v := w) (List.mem_toFinset.mpr (List.getElem_mem _))
                rwa [List.toFinset_card_of_nodup (hd.is_path _ (List.getElem_mem hy_lt)).1] at this
              · simp only [hty, hteq, ite_false]
                have := degIn_le_card G Ps[t].toFinset w
                rwa [List.toFinset_card_of_nodup (hd.is_path _ (List.getElem_mem htlt)).1] at this
          have hsum_le := Finset.sum_le_sum hpt
          have htot_eq : ∑ t ∈ Finset.range Ps.length, plen Ps t = k + l - 1 := by
            rw [hd.sum_take_sub_eq (le_refl _), List.take_length, hd.sum_lengths, hBcard]
          have hloss : (∑ t ∈ Finset.range Ps.length,
              if t < y then plen Ps t - 2
              else if t = y then plen Ps t - 1
              else plen Ps t) + (2 * y + 1) =
              ∑ t ∈ Finset.range Ps.length, plen Ps t := by
            have hadd : 2 * y + 1 = ∑ t ∈ Finset.range Ps.length,
                if t < y then 2 else if t = y then 1 else 0 := by
              have hsub1 : (Finset.range Ps.length).filter (· < y) = Finset.range y := by
                ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
              have hsplit : ∀ t, (if t < y then 2 else if t = y then 1 else 0) =
                  (if t < y then 2 else 0) + (if t = y then 1 else 0) := by
                intro t; split_ifs <;> omega
              simp_rw [hsplit]
              rw [Finset.sum_add_distrib, ← Finset.sum_filter, hsub1]
              have hymem : y ∈ Finset.range Ps.length := Finset.mem_range.mpr hy_lt
              simp [hymem]; omega
            rw [hadd, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t ht => ?_
            have htlt : t < Ps.length := Finset.mem_range.mp ht
            rw [plen_of_lt htlt]
            by_cases hty : t < y
            · have hrt3 : 3 ≤ Ps[t].length := le_trans hry_ge3 (hd.mono_len (by omega) hy_lt)
              simp only [hty, ite_true]; omega
            · by_cases hteq : t = y
              · have ht_eq_P : Ps[t]'htlt = Ps[y]'hy_lt := by congr 1
                rw [if_neg (by omega), if_pos hteq, if_neg (by omega), if_pos hteq, ht_eq_P]
                have hpy : 0 < Ps[y].length :=
                  List.length_pos_of_ne_nil (hd.ne_nil (Ps[y]'hy_lt) (List.getElem_mem hy_lt))
                exact Nat.sub_add_cancel hpy
              · simp only [hty, hteq, ite_false]; omega
          omega
    have hdeg : (A.filter (G.Adj w)).card + (B.filter (G.Adj w)).card = k + l - 1 := by
      rw [← degIn_eq_filter_card, ← degIn_eq_filter_card]; exact hdegB_sum w hwB
    have hdw : degIn G B w = (B.filter (G.Adj w)).card := degIn_eq_filter_card B w
    omega
  have hstart_card : y + 2 ≤ (A.filter (G.Adj v0)).card := by
    have hv0deg : degIn G B v0 ≤ Ps[0].length - 1 := by
      rw [hd.sum_degIn_eq_sum_range v0]
      have h0m : 0 ∈ Finset.range Ps.length := Finset.mem_range.mpr h0P
      rw [Finset.sum_eq_single 0]
      · rw [pdeg_of_lt h0P]
        have := degIn_le_card_sub_one G Ps[0].toFinset (List.mem_toFinset.mpr (List.getElem_mem h0len))
        rwa [List.toFinset_card_of_nodup (hd.is_path _ (List.getElem_mem h0P)).1] at this
      · intro t ht ht0
        have htlt : t < Ps.length := Finset.mem_range.mp ht
        rw [pdeg_of_lt htlt]
        refine degIn_eq_zero_of_forall_not_adj fun u hu => ?_
        rw [List.mem_toFinset] at hu
        have huav : ∀ i ≤ 0, ∀ hi : i < Ps.length, u ∉ Ps[i] :=
          fun i hi0 hi => hd.not_mem_other htlt hi (by omega) hu
        exact fun h => (hd.lemma_D1a h0P (hd.sub _ (List.getElem_mem htlt) u hu) huav).1 h.symm
      · intro h; exact absurd h0m h
    have hr0_le_Ry : Ps[0].length - 1 ≤ Ry - y := by
      rw [← hsum_Ry]
      have h0m : 0 ∈ Finset.range y := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0m, plen_of_lt h0P]
      have hrest := sum_plen_ge hd ((Finset.range y).erase 0) (fun i hi => by
        have := Finset.mem_range.mp (Finset.mem_of_mem_erase hi); omega)
      rw [Finset.card_erase_of_mem h0m, Finset.card_range] at hrest
      omega
    have hdeg : (A.filter (G.Adj v0)).card + (B.filter (G.Adj v0)).card = k + l - 1 := by
      rw [← degIn_eq_filter_card, ← degIn_eq_filter_card]; exact hdegB_sum v0 hv0B
    have hdv0 : degIn G B v0 = (B.filter (G.Adj v0)).card := degIn_eq_filter_card B v0
    omega
  let brSet : ℕ → Finset (Fin (2 * k + 2 * l - 1)) := fun j =>
    if hj : j < y then
      (A.filter (G.Adj (Ps[j][Ps[j].length - 1]'(by
        have := List.length_pos_of_ne_nil (hd.ne_nil (Ps[j]'(by omega)) (List.getElem_mem (by omega))); omega)))) ∩
      (A.filter (G.Adj (Ps[j + 1][0]'(
        List.length_pos_of_ne_nil (hd.ne_nil (Ps[j + 1]'(by omega)) (List.getElem_mem (by omega)))))))
    else ∅
  let Ss : List (Finset (Fin (2 * k + 2 * l - 1))) :=
    List.ofFn (fun j : Fin y => brSet j.val) ++ [A.filter (G.Adj w), A.filter (G.Adj v0)]
  have hSslen : Ss.length = y + 2 := by simp [Ss]
  have hSscard : ∀ (i : ℕ) (hi : i < Ss.length), i < Ss[i].card := by
    intro i hi
    by_cases hiy : i < y
    · have heq : Ss[i]'hi = brSet i := by
        simp only [Ss]; rw [List.getElem_append_left (by simp; omega)]; simp
      rw [heq]; simp only [brSet, dif_pos hiy]
      have hbc := hbridge_card i hiy
      have hcard_eq : (A.filter (G.Adj (Ps[i][Ps[i].length - 1]'(by
          have := List.length_pos_of_ne_nil (hd.ne_nil (Ps[i]'(by omega)) (List.getElem_mem (by omega))); omega))) ∩
        A.filter (G.Adj (Ps[i + 1][0]'(
          List.length_pos_of_ne_nil (hd.ne_nil (Ps[i + 1]'(by omega)) (List.getElem_mem (by omega))))))).card =
        ((Finset.univ.filter (G.Adj x)).filter (G.Adj (Ps[i][Ps[i].length - 1]'(by
          have := List.length_pos_of_ne_nil (hd.ne_nil (Ps[i]'(by omega)) (List.getElem_mem (by omega))); omega))) ∩
        (Finset.univ.filter (G.Adj x)).filter (G.Adj (Ps[i + 1][0]'(
          List.length_pos_of_ne_nil (hd.ne_nil (Ps[i + 1]'(by omega)) (List.getElem_mem (by omega))))))).card := rfl
      omega
    · simp only [Ss]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn]
      by_cases hieq : i = y
      · have : i - y = 0 := by omega
        simp only [this, List.getElem_cons_zero]; omega
      · have : i - y = 1 := by omega
        simp only [this, List.getElem_cons_succ, List.getElem_cons_zero]; omega
  obtain ⟨xs, hxslen, hxsnd, hxsmem⟩ := exists_distinct_pick Ss hSscard
  let bs := xs.take y
  let aEnd := xs[y]'(by omega)
  let aStart := xs[y + 1]'(by omega)
  have hbslen : bs.length = y := by
    simp only [bs, List.length_take]; exact Nat.min_eq_left (by omega)
  let Qs := Ps.take y ++ [Ps[y].take r']
  have hQslen : Qs.length = y + 1 := by
    simp only [Qs, List.length_append, List.length_take, List.length_singleton]
    rw [Nat.min_eq_left (by omega)]
  have hQssum : (Qs.map List.length).sum = 2 * k - 3 - y := by
    simp only [Qs, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    have htk : (Ps[y].take r').length = r' := by
      simp only [List.length_take]; exact Nat.min_eq_left hr'_le
    rw [htk]; show Ry + r' = 2 * k - 3 - y; omega
  have hQ_all : ∀ Q ∈ Qs, IsPath G Q ∧ 0 < Q.length := by
    intro Q hQm
    simp only [Qs, List.mem_append, List.mem_singleton] at hQm
    rcases hQm with hQ1 | rfl
    · have hPm := List.mem_of_mem_take hQ1
      exact ⟨hd.is_path Q hPm, List.length_pos_of_ne_nil (hd.ne_nil Q hPm)⟩
    · exact ⟨(hd.is_path _ (List.getElem_mem hy_lt)).take r', by
        simp only [List.length_take]; rw [Nat.min_eq_left hr'_le]; omega⟩
  have hQB_all : ∀ Q ∈ Qs, ∀ v ∈ Q, v ∈ B := by
    intro Q hQm v hv
    simp only [Qs, List.mem_append, List.mem_singleton] at hQm
    rcases hQm with hQ1 | rfl
    · exact hd.sub Q (List.mem_of_mem_take hQ1) v hv
    · exact hd.sub _ (List.getElem_mem hy_lt) v (List.mem_of_mem_take hv)
  have hQdisj : Qs.Pairwise (fun P Q => ∀ v, v ∈ P → v ∉ Q) := by
    rw [List.pairwise_append]
    refine ⟨hd.disj.sublist (List.take_sublist y Ps), List.pairwise_singleton _ _, ?_⟩
    intro P hPm Q hQm v hvP hvQ
    simp only [List.mem_singleton] at hQm; subst hQm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hPm
    rw [List.getElem_take] at hvP
    have hiy : i < y := by rw [List.length_take] at hi; omega
    exact hd.not_mem_other (by omega) hy_lt (by omega) hvP (List.mem_of_mem_take hvQ)
  have hA_nd : (aStart :: aEnd :: bs).Nodup := by
    have hmem_bs : ∀ a, a ∈ bs → ∃ i, ∃ hi : i < y, xs[i]'(by omega) = a := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨i, by rw [hbslen] at hi; exact hi, by simp [bs]⟩
    simp only [List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨?_, ?_⟩, ⟨?_, hxsnd.sublist (List.take_sublist y xs)⟩⟩
    · intro heq; have := (List.Nodup.getElem_inj_iff hxsnd).mp heq; omega
    · intro hmem; obtain ⟨i, hi, heq⟩ := hmem_bs aStart hmem
      have := (List.Nodup.getElem_inj_iff hxsnd).mp heq; omega
    · intro hmem; obtain ⟨i, hi, heq⟩ := hmem_bs aEnd hmem
      have := (List.Nodup.getElem_inj_iff hxsnd).mp heq; omega
  have hbr_mem : ∀ (j : ℕ) (hj : j < y), bs[j]'(by omega) ∈ brSet j := by
    intro j hj
    have hmem := hxsmem j (by omega)
    have heq : Ss[j]'(by omega) = brSet j := by
      simp only [Ss]; rw [List.getElem_append_left (by simp; omega)]; simp
    rw [heq] at hmem
    simpa [bs] using hmem
  have haE_mem : aEnd ∈ A.filter (G.Adj w) := by
    have hmem := hxsmem y (by omega)
    simp only [Ss] at hmem
    rw [List.getElem_append_right (by simp)] at hmem
    simpa [aEnd] using hmem
  have haS_mem : aStart ∈ A.filter (G.Adj v0) := by
    have hmem := hxsmem (y + 1) (by omega)
    simp only [Ss] at hmem
    rw [List.getElem_append_right (by simp)] at hmem
    simpa [aStart] using hmem
  refine stitch_cycle (by omega) hl hAcard (by omega) (by omega) (by omega)
    hQ_all hQB_all hQdisj
    (Finset.mem_filter.mp haS_mem).1
    (Finset.mem_filter.mp haE_mem).1
    (fun b hb => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      have hjy : j < y := by rw [hbslen] at hj; exact hj
      have hm := hbr_mem j hjy
      simp only [brSet, dif_pos hjy] at hm
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).1)
    hA_nd ?_ ?_ ?_
  · have hQ0 : Qs[0]'(by omega) = Ps[0]'h0P := by
      simp only [Qs]; rw [List.getElem_append_left (by simp; omega)]; exact List.getElem_take
    exact adj_congr rfl (by simp [hQ0, v0]) ((Finset.mem_filter.mp haS_mem).2).symm
  · have hQy : Qs[bs.length]'(by omega) = Ps[y].take r' := by
      simp only [Qs]; rw [List.getElem_append_right (by simp; omega)]; simp [hbslen]
    have hlast_eq : (Qs[bs.length]'(by omega))[(Qs[bs.length]'(by omega)).length - 1]'(by
        have := (hQ_all _ (List.getElem_mem (show bs.length < Qs.length by omega))).2; omega) = w := by
      simp only [hQy, List.getElem_take, w]
      congr 1; simp only [List.length_take]; rw [Nat.min_eq_left hr'_le]
    exact adj_congr hlast_eq.symm rfl (Finset.mem_filter.mp haE_mem).2
  · intro j hj
    have hjy : j < y := by omega
    have hm := hbr_mem j hjy
    simp only [brSet, dif_pos hjy] at hm
    obtain ⟨hL, hR⟩ := Finset.mem_inter.mp hm
    have hQj : Qs[j]'(by omega) = Ps[j]'(by omega) := by
      simp only [Qs]; rw [List.getElem_append_left (by simp; omega)]; exact List.getElem_take
    constructor
    · exact adj_congr (by simp [hQj]) rfl (Finset.mem_filter.mp hL).2
    · by_cases hlast : j + 1 < y
      · have hQj1 : Qs[j + 1]'(by omega) = Ps[j + 1]'(by omega) := by
          simp only [Qs]; rw [List.getElem_append_left (by simp; omega)]; exact List.getElem_take
        exact adj_congr rfl (by simp [hQj1]) ((Finset.mem_filter.mp hR).2).symm
      · have hjeq : j + 1 = y := by omega
        have hQj1 : Qs[j + 1]'(by omega) = Ps[y].take r' := by
          simp only [Qs]; rw [List.getElem_append_right (by simp; omega)]; simp [hjeq]
        have hfirst_eq : (Qs[j + 1]'(by omega))[0]'(
            (hQ_all _ (List.getElem_mem (show j + 1 < Qs.length by omega))).2) =
            Ps[j + 1][0]'(List.length_pos_of_ne_nil (hd.ne_nil (Ps[j + 1]'(by omega)) (List.getElem_mem (by omega)))) := by
          have hps : Ps[y]'hy_lt = Ps[j + 1]'(by omega) := by congr 1; exact hjeq.symm
          simp only [hQj1, List.getElem_take, hps]
        exact adj_congr rfl hfirst_eq.symm ((Finset.mem_filter.mp hR).2).symm

private lemma arith_y_le_M {k l y : ℕ} (hk : 4 ≤ k) (hl : k ≤ l) (hy : y ≤ k - 3) :
    y + 2 + 1 ≤ k + l - 1 := by omega

private lemma caseB_hbr_eq_last {V : Type*} {Ps : List (List V)} {y : ℕ} {vEnd : V}
    (h0P : 0 < Ps.length) (hy_ge_1 : 1 ≤ y) (hy_lt : y < Ps.length)
    (hr0_ge_2 : 2 ≤ (Ps[0]'h0P).length)
    (hPs_pos : ∀ m (hm : m < Ps.length), 0 < (Ps[m]'hm).length)
    {Qs : List (List V)} (hQslen : Qs.length = y + 1)
    (hQs_def : Qs = ((Ps[0]'h0P).drop 1) :: ((Ps.drop 1).take (y - 1) ++ [[vEnd]]))
    {j : ℕ} (hj : j < y)
    (hQj_pos : 0 < (Qs[j]'(by omega)).length) :
    (Qs[j]'(by omega))[(Qs[j]'(by omega)).length - 1]'(by omega) =
      Ps[j][Ps[j].length - 1]'(by have := hPs_pos j (by omega); omega) := by
  have hmid_len : ((Ps.drop 1).take (y - 1)).length = y - 1 := by
    simp only [List.length_take, List.length_drop]; omega
  by_cases hj0 : j = 0
  · have hq : Qs[j]'(by omega) = (Ps[0]'h0P).drop 1 := by
      have : Qs[j]'(by omega) = Qs[0]'(by omega) := by congr 1
      rw [this]; subst hQs_def; rfl
    have hps : Ps[j]'(by omega) = Ps[0]'h0P := by congr 1
    have hdrop_pos : 0 < ((Ps[0]'h0P).drop 1).length := by simp only [List.length_drop]; omega
    exact (list_last_congr hq hQj_pos hdrop_pos).trans
      ((list_last_drop_one hr0_ge_2).trans
        (list_last_congr hps.symm (by omega) (hPs_pos j (by omega))))
  · have hq : Qs[j]'(by omega) = Ps[j]'(by omega) := by
      subst hQs_def
      have hstep : (((Ps[0]'h0P).drop 1) :: ((Ps.drop 1).take (y - 1) ++ [[vEnd]]))[j]'(by omega) =
          (((Ps[0]'h0P).drop 1) :: ((Ps.drop 1).take (y - 1) ++ [[vEnd]]))[(j - 1) + 1]'(by omega) := by
        congr 1; omega
      rw [hstep, List.getElem_cons_succ, List.getElem_append_left (by rw [hmid_len]; omega)]
      simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
    exact list_last_congr hq hQj_pos (hPs_pos j (by omega))

private lemma caseB_hbr_eq_first {V : Type*} {Ps : List (List V)} {y : ℕ}
    (h0P : 0 < Ps.length) (hy_ge_1 : 1 ≤ y) (hy_lt : y < Ps.length)
    (hPs_pos : ∀ m (hm : m < Ps.length), 0 < (Ps[m]'hm).length)
    {Qs : List (List V)} (hQslen : Qs.length = y + 1)
    (hQs_def : Qs = ((Ps[0]'h0P).drop 1) :: ((Ps.drop 1).take (y - 1) ++ [[Ps[y][0]'(hPs_pos y hy_lt)]]))
    {j : ℕ} (hj : j < y)
    (hQj1_pos : 0 < (Qs[j + 1]'(by omega)).length) :
    (Qs[j + 1]'(by omega))[0]'hQj1_pos = Ps[j + 1][0]'(hPs_pos (j + 1) (by omega)) := by
  have hmid_len : ((Ps.drop 1).take (y - 1)).length = y - 1 := by
    simp only [List.length_take, List.length_drop]; omega
  by_cases hje : j < y - 1
  · have hq : Qs[j + 1]'(by omega) = Ps[j + 1]'(by omega) := by
      subst hQs_def
      rw [List.getElem_cons_succ, List.getElem_append_left (by rw [hmid_len]; omega)]
      simp only [List.getElem_take, List.getElem_drop]; congr 1; exact Nat.add_comm 1 j
    exact list_head_congr hq hQj1_pos (hPs_pos (j + 1) (by omega))
  · have hjeq : j + 1 = y := by omega
    have hq : Qs[j + 1]'(by omega) = [Ps[y][0]'(hPs_pos y hy_lt)] := by
      subst hQs_def
      rw [List.getElem_cons_succ, List.getElem_append_right (by rw [hmid_len]; omega)]
      have hidx : j - ((Ps.drop 1).take (y - 1)).length = 0 := by rw [hmid_len]; omega
      simp only [hidx, List.getElem_singleton]
    have hps : Ps[y]'hy_lt = Ps[j + 1]'(by omega) := by congr 1; exact hjeq.symm
    exact (list_head_congr hq hQj1_pos (by simp)).trans
      (by simp only [List.getElem_singleton]; exact list_head_congr hps (hPs_pos y hy_lt) (hPs_pos (j + 1) (by omega)))

private lemma caseB_Qs_props {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : Finset V}
    {Ps Qs : List (List V)} (hd : GreedyDecomp G B Ps) {k y : ℕ}
    (h0P : 0 < Ps.length) (hy_ge_1 : 1 ≤ y) (hy_lt : y < Ps.length)
    (hr0_ge_2 : 2 ≤ (Ps[0]'h0P).length)
    (hB_eq : ((Ps.take y).map List.length).sum + y = 2 * k - 3)
    (hylen_pos : 0 < Ps[y].length)
    (hQs_def : Qs = ((Ps[0]'h0P).drop 1) :: ((Ps.drop 1).take (y - 1) ++ [[Ps[y][0]'hylen_pos]])) :
    Qs.length = y + 1 ∧
    (Qs.map List.length).sum = 2 * k - 3 - y ∧
    (∀ Q ∈ Qs, IsPath G Q ∧ 0 < Q.length) ∧
    (∀ Q ∈ Qs, ∀ v ∈ Q, v ∈ B) ∧
    Qs.Pairwise (fun P Q => ∀ v, v ∈ P → v ∉ Q) := by
  subst hQs_def
  let Ry := ((Ps.take y).map List.length).sum
  let vEnd := Ps[y][0]'hylen_pos
  have hvEndB : vEnd ∈ B := hd.sub _ (List.getElem_mem hy_lt) vEnd (List.getElem_mem _)
  have hmid_tk_len : ((Ps.drop 1).take (y - 1)).length = y - 1 := by
    simp only [List.length_take, List.length_drop]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_append, List.length_nil, hmid_tk_len]; omega
  · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      List.map_nil, List.sum_nil, Nat.add_zero, List.length_drop, List.length_singleton]
    have hdecomp : (Ps[0]'h0P).length + (((Ps.drop 1).take (y - 1)).map List.length).sum = Ry := by
      have htk : Ps.take y = (Ps[0]'h0P) :: (Ps.drop 1).take (y - 1) := by
        have hy1 : y = (y - 1) + 1 := by omega
        conv_lhs => rw [hy1]
        have hcons : Ps = (Ps[0]'h0P) :: Ps.drop 1 := by
          cases Ps with
          | nil => simp at h0P
          | cons a t => simp
        conv_lhs => rw [hcons]
        rw [List.take_succ_cons]
      simpa [Ry, List.map_cons, List.sum_cons] using congrArg (fun L => (L.map List.length).sum) htk.symm
    omega
  · intro Q hQm
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hQm
    rcases hQm with rfl | hQmid | rfl
    · exact ⟨(hd.is_path _ (List.getElem_mem h0P)).drop 1, by simp only [List.length_drop]; omega⟩
    · have hPm := List.mem_of_mem_drop (List.mem_of_mem_take hQmid)
      exact ⟨hd.is_path Q hPm, List.length_pos_of_ne_nil (hd.ne_nil Q hPm)⟩
    · exact ⟨IsPath.singleton vEnd, by simp⟩
  · intro Q hQm v hv
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hQm
    rcases hQm with rfl | hQmid | rfl
    · exact hd.sub _ (List.getElem_mem h0P) v (List.mem_of_mem_drop hv)
    · exact hd.sub Q (List.mem_of_mem_drop (List.mem_of_mem_take hQmid)) v hv
    · simp only [List.mem_singleton] at hv; exact hv ▸ hvEndB
  · rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro Q hQm v hv0 hvQ
      have hv0' := List.mem_of_mem_drop hv0
      simp only [List.mem_append, List.mem_singleton] at hQm
      rcases hQm with hQmid | rfl
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hQmid
        simp only [List.getElem_take, List.getElem_drop] at hvQ
        have hi' : i < y - 1 := by rw [hmid_tk_len] at hi; exact hi
        exact hd.not_mem_other h0P (by omega) (by omega) hv0' hvQ
      · simp only [List.mem_singleton] at hvQ
        exact hd.not_mem_other h0P hy_lt (by omega) hv0' (hvQ ▸ List.getElem_mem _)
    · rw [List.pairwise_append]
      refine ⟨(hd.disj.sublist (List.drop_sublist 1 Ps)).sublist (List.take_sublist _ _),
        List.pairwise_singleton _ _, ?_⟩
      intro P hPm Q hQm v hvP hvQ
      simp only [List.mem_singleton] at hQm; subst hQm
      simp only [List.mem_singleton] at hvQ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hPm
      simp only [List.getElem_take, List.getElem_drop] at hvP
      have hi' : i < y - 1 := by rw [hmid_tk_len] at hi; exact hi
      exact hd.not_mem_other (by omega) hy_lt (by omega) hvP (hvQ ▸ List.getElem_mem _)

private lemma caseB_A_nodup {V : Type*} {xs : List V} {y : ℕ}
    (hy_ge_1 : 1 ≤ y) (hxslen : xs.length = y + 2) (hxsnd : xs.Nodup) :
    (xs[0]'(by omega) :: xs[y + 1]'(by omega) :: ((xs.drop 2).take (y - 1) ++ [xs[1]'(by omega)])).Nodup := by
  let aStart := xs[0]'(by omega)
  let lastBr := xs[1]'(by omega)
  let earlyBrs := (xs.drop 2).take (y - 1)
  let aEnd := xs[y + 1]'(by omega)
  let bs := earlyBrs ++ [lastBr]
  have hearly_len : earlyBrs.length = y - 1 := by
    simp only [earlyBrs, List.length_take, List.length_drop]; omega
  have hidx_bs : ∀ a ∈ bs, ∃ i, ∃ hi : i < y + 2, (i = 1 ∨ (2 ≤ i ∧ i < y + 1)) ∧ xs[i]'(by omega) = a := by
    intro a ha
    simp only [bs, List.mem_append, List.mem_singleton] at ha
    rcases ha with hae | rfl
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hae
      refine ⟨i + 2, by rw [hearly_len] at hi; omega, Or.inr ⟨by omega, by rw [hearly_len] at hi; omega⟩, ?_⟩
      simp only [earlyBrs, List.getElem_take, List.getElem_drop]; congr 1; omega
    · exact ⟨1, by omega, Or.inl rfl, rfl⟩
  have hbs_nd : bs.Nodup := by
    rw [List.nodup_append]
    refine ⟨(hxsnd.sublist (List.drop_sublist 2 xs)).sublist (List.take_sublist _ _),
      List.nodup_singleton _, fun u hu v hv huv => ?_⟩
    simp only [List.mem_singleton] at hv
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hu
    simp only [earlyBrs, List.getElem_take, List.getElem_drop] at heq
    have := (List.Nodup.getElem_inj_iff hxsnd).mp (heq.trans (huv.trans hv))
    omega
  change (aStart :: aEnd :: bs).Nodup
  simp only [List.nodup_cons, List.mem_cons, not_or]
  refine ⟨⟨?_, ?_⟩, ⟨?_, hbs_nd⟩⟩
  · intro heq; have := (List.Nodup.getElem_inj_iff hxsnd).mp heq; omega
  · intro hm; obtain ⟨i, hi, hir, heq⟩ := hidx_bs aStart hm
    have := (List.Nodup.getElem_inj_iff hxsnd).mp heq; omega
  · intro hm; obtain ⟨i, hi, hir, heq⟩ := hidx_bs aEnd hm
    have := (List.Nodup.getElem_inj_iff hxsnd).mp heq; omega

private lemma caseB_bridge_step {V : Type*} {G : SimpleGraph V}
    {Ps Qs : List (List V)} {earlyBrs : List V} {lastBr : V} {bs : List V} {y : ℕ}
    (h0P : 0 < Ps.length) (hy_ge_1 : 1 ≤ y) (hy_lt : y < Ps.length)
    (hr0_ge_2 : 2 ≤ (Ps[0]'h0P).length)
    (hPs_pos : ∀ m (hm : m < Ps.length), 0 < (Ps[m]'hm).length)
    (hQslen : Qs.length = y + 1)
    (hQs_def : Qs = ((Ps[0]'h0P).drop 1) :: ((Ps.drop 1).take (y - 1) ++ [[Ps[y][0]'(hPs_pos y hy_lt)]]))
    (hQpos : ∀ m (hm : m < Qs.length), 0 < (Qs[m]'hm).length)
    (hbs_def : bs = earlyBrs ++ [lastBr])
    (hearly_len : earlyBrs.length = y - 1)
    (hbslen : bs.length = y)
    (hearly_adj : ∀ (j : ℕ) (hj : j < y - 1),
      G.Adj (Ps[j][Ps[j].length - 1]'(by have := hPs_pos j (by omega); omega)) (earlyBrs[j]'(by omega)) ∧
      G.Adj (earlyBrs[j]'(by omega)) (Ps[j + 1][0]'(hPs_pos (j + 1) (by omega))))
    (hlast_adj :
      G.Adj (Ps[y - 1][Ps[y - 1].length - 1]'(by have := hPs_pos (y - 1) (by omega); omega)) lastBr ∧
      G.Adj lastBr (Ps[y - 1 + 1][0]'(hPs_pos (y - 1 + 1) (by omega)))) :
    ∀ (j : ℕ) (hj : j < bs.length),
      G.Adj ((Qs[j]'(by omega))[(Qs[j]'(by omega)).length - 1]'(by have := hQpos j (by omega); omega)) (bs[j]'hj) ∧
      G.Adj (bs[j]'hj) ((Qs[j + 1]'(by omega))[0]'(hQpos (j + 1) (by omega))) := by
  intro j hj
  have hjy : j < y := by omega
  have hlast_eq := caseB_hbr_eq_last h0P hy_ge_1 hy_lt hr0_ge_2 hPs_pos hQslen hQs_def hjy
    (hQpos j (by omega))
  have hfirst_eq := caseB_hbr_eq_first h0P hy_ge_1 hy_lt hPs_pos hQslen hQs_def hjy
    (hQpos (j + 1) (by omega))
  by_cases hje : j < y - 1
  · obtain ⟨hL, hR⟩ := hearly_adj j hje
    have hbj : bs[j]'hj = earlyBrs[j]'(by omega) := by
      subst hbs_def; exact List.getElem_append_left (by omega)
    exact ⟨adj_congr hlast_eq.symm hbj.symm hL, adj_congr hbj.symm hfirst_eq.symm hR⟩
  · have hjeq : j = y - 1 := by omega
    obtain ⟨hL, hR⟩ := hlast_adj
    have hbj : bs[j]'hj = lastBr := by
      subst hbs_def
      rw [List.getElem_append_right (by omega)]
      have hidx : j - earlyBrs.length = 0 := by omega
      simp only [hidx, List.getElem_singleton]
    have hps_eq : Ps[j]'(by omega) = Ps[y - 1]'(by omega) := by congr 1
    have hps1_eq : Ps[j + 1]'(by omega) = Ps[y - 1 + 1]'(by omega) := by congr 1; omega
    have hL' : G.Adj (Ps[j][Ps[j].length - 1]'(by have := hPs_pos j (by omega); omega)) lastBr :=
      adj_congr (list_last_congr hps_eq.symm (hPs_pos (y - 1) (by omega)) (hPs_pos j (by omega)))
        rfl hL
    have hR' : G.Adj lastBr (Ps[j + 1][0]'(hPs_pos (j + 1) (by omega))) :=
      adj_congr rfl (list_head_congr hps1_eq.symm (hPs_pos (y - 1 + 1) (by omega)) (hPs_pos (j + 1) (by omega)))
        hR
    exact ⟨adj_congr hlast_eq.symm hbj.symm hL', adj_congr hbj.symm hfirst_eq.symm hR'⟩

private lemma caseB_pick {k l : ℕ} (hk : 4 ≤ k) (hl : k ≤ l)
    {G : SimpleGraph (Fin (2 * k + 2 * l - 1))}
    {x : Fin (2 * k + 2 * l - 1)}
    (hAcard : (Finset.univ.filter (G.Adj x)).card = k + l - 1)
    (hBcard : ((Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x))).card = k + l - 1)
    (hdegB_sum : ∀ b ∈ (Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x)),
      degIn G (Finset.univ.filter (G.Adj x)) b +
      degIn G ((Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x))) b = k + l - 1)
    (hdegBA_pos : ∀ b ∈ (Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x)),
      1 ≤ degIn G (Finset.univ.filter (G.Adj x)) b)
    {Ps : List (List (Fin (2 * k + 2 * l - 1)))}
    (hd : GreedyDecomp G ((Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x))) Ps)
    (hr0r1 : (∀ h0 : 0 < Ps.length, 3 ≤ Ps[0].length) ∨
             (∃ _h1 : 1 < Ps.length, Ps[0].length = 2 ∧ Ps[1].length = 2))
    {y : ℕ} (hy_ge_1 : 1 ≤ y) (hy_lt : y < Ps.length)
    (hB_eq : ((Ps.take y).map List.length).sum + y = 2 * k - 3)
    (hbridge_card : ∀ (j : ℕ) (hj : j < y),
      have h1 : 0 < Ps[j].length := List.length_pos_of_ne_nil (hd.ne_nil (Ps[j]'(by omega)) (List.getElem_mem (by omega)))
      have h2 : 0 < Ps[j + 1].length := List.length_pos_of_ne_nil (hd.ne_nil (Ps[j + 1]'(by omega)) (List.getElem_mem (by omega)))
      y + 1 ≤ (((Finset.univ.filter (G.Adj x)).filter (G.Adj (Ps[j][Ps[j].length - 1]'(by omega)))) ∩
        ((Finset.univ.filter (G.Adj x)).filter (G.Adj (Ps[j + 1][0]'h2)))).card)
    (h0P : 0 < Ps.length)
    (hr0_ge_2 : 2 ≤ (Ps[0]'h0P).length)
    (hPs_pos : ∀ m (hm : m < Ps.length), 0 < (Ps[m]'hm).length) :
    ∃ (aStart aEnd lastBr : Fin (2 * k + 2 * l - 1))
      (earlyBrs : List (Fin (2 * k + 2 * l - 1))),
      y ≤ k - 3 ∧
      earlyBrs.length = y - 1 ∧
      (aStart :: aEnd :: (earlyBrs ++ [lastBr])).Nodup ∧
      aStart ∈ Finset.univ.filter (G.Adj x) ∧
      G.Adj ((Ps[0]'h0P)[1]'(by omega)) aStart ∧
      aEnd ∈ Finset.univ.filter (G.Adj x) ∧
      G.Adj (Ps[y][0]'(hPs_pos y hy_lt)) aEnd ∧
      lastBr ∈ Finset.univ.filter (G.Adj x) ∧
      G.Adj (Ps[y - 1][Ps[y - 1].length - 1]'(by have := hPs_pos (y - 1) (by omega); omega)) lastBr ∧
      G.Adj lastBr (Ps[y - 1 + 1][0]'(hPs_pos (y - 1 + 1) (by omega))) ∧
      (∀ (j : ℕ) (hj : j < y - 1),
        ∃ (hje : j < earlyBrs.length),
          earlyBrs[j]'hje ∈ Finset.univ.filter (G.Adj x) ∧
          G.Adj (Ps[j][Ps[j].length - 1]'(by have := hPs_pos j (by omega); omega)) (earlyBrs[j]'hje) ∧
          G.Adj (earlyBrs[j]'hje) (Ps[j + 1][0]'(hPs_pos (j + 1) (by omega)))) := by
  let A := Finset.univ.filter (G.Adj x)
  let B := (Finset.univ.erase x) \ A
  let Ry := ((Ps.take y).map List.length).sum
  have hsum_Ry : ∑ t ∈ Finset.range y, plen Ps t = Ry := hd.sum_take_sub_eq (by omega)
  have hR1 : ((Ps.take 1).map List.length).sum = (Ps[0]'h0P).length := by
    rw [List.take_add_one, List.take_zero, List.getElem?_eq_getElem h0P]; simp
  have hy_le : y ≤ k - 3 := by
    have hdiff_ge_2 : 2 ≤ Ry - y := by
      rcases hr0r1 with h3 | ⟨_, hr0_2, hr1_2⟩
      · rw [← hsum_Ry]
        have h0m : 0 ∈ Finset.range y := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h0m, plen_of_lt h0P]
        have hr0_3 := h3 h0P
        have hrest := sum_plen_ge hd ((Finset.range y).erase 0) (fun i hi => by
          have := Finset.mem_range.mp (Finset.mem_of_mem_erase hi); omega)
        rw [Finset.card_erase_of_mem h0m, Finset.card_range] at hrest
        omega
      · have hy_ge_2 : 2 ≤ y := by
          by_contra h
          have hy1 : y = 1 := by omega
          have hB1 : ((Ps.take 1).map List.length).sum + 1 = 2 * k - 3 := by rwa [hy1] at hB_eq
          rw [hR1, hr0_2] at hB1; omega
        rw [← hsum_Ry]
        have h0m : 0 ∈ Finset.range y := Finset.mem_range.mpr (by omega)
        have h1m : 1 ∈ (Finset.range y).erase 0 :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        rw [← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ h1m,
          plen_of_lt h0P, plen_of_lt (show 1 < Ps.length by omega)]
        have hrest := sum_plen_ge hd (((Finset.range y).erase 0).erase 1) (fun i hi => by
          have := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)); omega)
        rw [Finset.card_erase_of_mem h1m, Finset.card_erase_of_mem h0m, Finset.card_range] at hrest
        omega
    omega
  let vStart : Fin (2 * k + 2 * l - 1) := (Ps[0]'h0P)[1]'(by omega)
  have hylen_pos : 0 < Ps[y].length := hPs_pos y hy_lt
  let vEnd : Fin (2 * k + 2 * l - 1) := Ps[y][0]'hylen_pos
  have hvStartB : vStart ∈ B := hd.sub _ (List.getElem_mem h0P) vStart (List.getElem_mem _)
  have hvEndB : vEnd ∈ B := hd.sub _ (List.getElem_mem hy_lt) vEnd (List.getElem_mem _)
  have hstart_card : 1 ≤ (A.filter (G.Adj vStart)).card := hdegBA_pos vStart hvStartB
  let brSet : ℕ → Finset (Fin (2 * k + 2 * l - 1)) := fun j =>
    if hj : j < y then
      (A.filter (G.Adj (Ps[j][Ps[j].length - 1]'(by have := hPs_pos j (by omega); omega)))) ∩
      (A.filter (G.Adj (Ps[j + 1][0]'(hPs_pos (j + 1) (by omega)))))
    else ∅
  have hlast_br_card : 2 ≤ (brSet (y - 1)).card := by
    simp only [brSet, dif_pos (show y - 1 < y by omega)]
    have hbc := hbridge_card (y - 1) (by omega)
    have : (A.filter (G.Adj (Ps[y - 1][Ps[y - 1].length - 1]'(by have := hPs_pos (y - 1) (by omega); omega))) ∩
      A.filter (G.Adj (Ps[y - 1 + 1][0]'(hPs_pos (y - 1 + 1) (by omega))))).card =
      ((Finset.univ.filter (G.Adj x)).filter (G.Adj (Ps[y - 1][Ps[y - 1].length - 1]'(by have := hPs_pos (y - 1) (by omega); omega))) ∩
      (Finset.univ.filter (G.Adj x)).filter (G.Adj (Ps[y - 1 + 1][0]'(hPs_pos (y - 1 + 1) (by omega))))).card := rfl
    omega
  have hearly_br_card : ∀ (j : ℕ) (hj : j < y - 1), j + 2 < (brSet j).card := by
    intro j hj
    have hjy : j < y := by omega
    simp only [brSet, dif_pos hjy]
    have hD3 := hd.cor_D3 (j := j) (q := y) (by omega) (by omega) (by omega)
    have hlen_j : 0 < Ps[j].length := hPs_pos j (by omega)
    have hlen_j1 : 0 < Ps[j + 1].length := hPs_pos (j + 1) (by omega)
    have hc := card_inter_A_ge hAcard hdegB_sum
      (u := Ps[j][Ps[j].length - 1]'(by omega))
      (v := Ps[j + 1][0]'hlen_j1)
      (hd.sub (Ps[j]'(by omega)) (List.getElem_mem (by omega)) _ (List.getElem_mem (by omega)))
      (hd.sub (Ps[j + 1]'(by omega)) (List.getElem_mem (by omega)) _ (List.getElem_mem hlen_j1))
    have hD3' : degIn G B (Ps[j][Ps[j].length - 1]'(by omega)) +
        degIn G B (Ps[j + 1][0]'hlen_j1) ≤ Ry - y := hD3
    have hy_le_Ry : y ≤ Ry := by
      rw [← hsum_Ry]
      calc y = (Finset.range y).card := (Finset.card_range y).symm
        _ ≤ ∑ i ∈ Finset.range y, plen Ps i := sum_plen_ge hd _ (fun i hi => by
            have := Finset.mem_range.mp hi; omega)
    have hRy_eq : Ry = 2 * k - 3 - y := by dsimp only [Ry]; omega
    have hcard_ge := le_trans (Nat.sub_le_sub_left hD3' (k + l - 1)) hc
    have hlt_br : j + 2 < (k + l - 1) - (Ry - y) := by omega
    exact lt_of_lt_of_le hlt_br hcard_ge
  have hend_card : y + 2 ≤ (A.filter (G.Adj vEnd)).card := by
    have hD4 := hd.cor_D4 hy_lt (w := vEnd) (List.getElem_mem _) (fun _ => Or.inl rfl)
    have hsum' : (A.filter (G.Adj vEnd)).card + (B.filter (G.Adj vEnd)).card = k + l - 1 := by
      rw [← degIn_eq_filter_card, ← degIn_eq_filter_card]; exact hdegB_sum vEnd hvEndB
    have hdv : degIn G B vEnd = (B.filter (G.Adj vEnd)).card := degIn_eq_filter_card B vEnd
    have hM := arith_y_le_M hk hl hy_le
    have hy_le_M : y + 2 ≤ k + l - 1 := Nat.le_trans (Nat.le_succ _) hM
    rcases hr0r1 with h3 | ⟨_, hr0_2, _⟩
    · have hdeg : degIn G B vEnd ≤ (k + l - 1) - (y + 2) := by
        have := hD4.2.1 h3 hy_ge_1
        rwa [hBcard] at this
      have hB_le : (B.filter (G.Adj vEnd)).card ≤ (k + l - 1) - (y + 2) := hdv ▸ hdeg
      have hadd : (B.filter (G.Adj vEnd)).card + (y + 2) ≤ (k + l - 1) :=
        Nat.add_le_of_le_sub hy_le_M hB_le
      have hstep : y + 2 + (B.filter (G.Adj vEnd)).card ≤
          (A.filter (G.Adj vEnd)).card + (B.filter (G.Adj vEnd)).card := by
        rw [hsum', Nat.add_comm]; exact hadd
      exact Nat.le_of_add_le_add_right hstep
    · have hdeg : degIn G B vEnd ≤ 1 := hD4.2.2 (fun _ => by omega) hy_ge_1
      have hB_le : (B.filter (G.Adj vEnd)).card ≤ 1 := hdv ▸ hdeg
      have hstep : y + 2 + (B.filter (G.Adj vEnd)).card ≤
          (A.filter (G.Adj vEnd)).card + (B.filter (G.Adj vEnd)).card := by
        rw [hsum']
        exact le_trans (Nat.add_le_add_left hB_le (y + 2)) hM
      exact Nat.le_of_add_le_add_right hstep
  let Ss : List (Finset (Fin (2 * k + 2 * l - 1))) :=
    [A.filter (G.Adj vStart), brSet (y - 1)] ++
    List.ofFn (fun j : Fin (y - 1) => brSet j.val) ++
    [A.filter (G.Adj vEnd)]
  have hSslen : Ss.length = y + 2 := by simp [Ss]; omega
  have hSscard : ∀ (i : ℕ) (hi : i < Ss.length), i < Ss[i].card := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simpa [Ss] using hstart_card
    · by_cases hi1 : i = 1
      · subst hi1; exact lt_of_lt_of_le (by omega) hlast_br_card
      · by_cases hie : i < y + 1
        · simp only [Ss]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp only [List.length_cons, List.length_nil, List.getElem_ofFn]
          have h := hearly_br_card (i - 2) (by omega)
          rw [show i - 2 + 2 = i by omega] at h
          exact h
        · have hieq : i = y + 1 := by omega
          simp only [Ss]
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
          have hidx : i - (2 + (y - 1)) = 0 := by omega
          simp only [hidx, List.getElem_singleton]; omega
  obtain ⟨xs, hxslen, hxsnd, hxsmem⟩ := exists_distinct_pick Ss hSscard
  let aStart := xs[0]'(by omega)
  let lastBr := xs[1]'(by omega)
  let earlyBrs := (xs.drop 2).take (y - 1)
  let aEnd := xs[y + 1]'(by omega)
  have hearly_len : earlyBrs.length = y - 1 := by
    simp only [earlyBrs, List.length_take, List.length_drop]; omega
  have hA_nd : (aStart :: aEnd :: (earlyBrs ++ [lastBr])).Nodup :=
    caseB_A_nodup hy_ge_1 (hxslen.trans hSslen) hxsnd
  have haS_mem : aStart ∈ A.filter (G.Adj vStart) := by
    simpa [Ss, aStart] using hxsmem 0 (by omega)
  have hlast_mem : lastBr ∈ brSet (y - 1) := by
    simpa [Ss, lastBr] using hxsmem 1 (by omega)
  have haE_mem : aEnd ∈ A.filter (G.Adj vEnd) := by
    have hmem := hxsmem (y + 1) (by omega)
    simp only [Ss] at hmem
    rw [List.getElem_append_right (by simp; omega)] at hmem
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn] at hmem
    have hidx : y + 1 - (2 + (y - 1)) = 0 := by omega
    simpa [hidx, aEnd] using hmem
  have hearly_mem : ∀ (j : ℕ) (hj : j < y - 1), earlyBrs[j]'(by omega) ∈ brSet j := by
    intro j hj
    have hmem := hxsmem (j + 2) (by omega)
    simp only [Ss] at hmem
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]; omega)] at hmem
    rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at hmem
    simp only [List.length_cons, List.length_nil, List.getElem_ofFn,
      show j + 2 - 2 = j by omega] at hmem
    simpa [earlyBrs, List.getElem_take, List.getElem_drop, Nat.add_comm] using hmem
  simp only [brSet, dif_pos (show y - 1 < y by omega)] at hlast_mem
  obtain ⟨hlastL, hlastR⟩ := Finset.mem_inter.mp hlast_mem
  refine ⟨aStart, aEnd, lastBr, earlyBrs, hy_le, hearly_len, hA_nd,
    (Finset.mem_filter.mp haS_mem).1, (Finset.mem_filter.mp haS_mem).2,
    (Finset.mem_filter.mp haE_mem).1, (Finset.mem_filter.mp haE_mem).2,
    (Finset.mem_filter.mp hlastL).1, (Finset.mem_filter.mp hlastL).2,
    ((Finset.mem_filter.mp hlastR).2).symm, ?_⟩
  intro j hj
  have hje : j < earlyBrs.length := by omega
  have hm := hearly_mem j hj
  simp only [brSet, dif_pos (show j < y by omega)] at hm
  obtain ⟨hL, hR⟩ := Finset.mem_inter.mp hm
  exact ⟨hje, (Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hL).2,
    ((Finset.mem_filter.mp hR).2).symm⟩

private lemma caseB_solve {k l : ℕ} (hk : 4 ≤ k) (hl : k ≤ l)
    {G : SimpleGraph (Fin (2 * k + 2 * l - 1))}
    {x : Fin (2 * k + 2 * l - 1)}
    (hAcard : (Finset.univ.filter (G.Adj x)).card = k + l - 1)
    (hBcard : ((Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x))).card = k + l - 1)
    (hdegB_sum : ∀ b ∈ (Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x)),
      degIn G (Finset.univ.filter (G.Adj x)) b +
      degIn G ((Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x))) b = k + l - 1)
    (hdegBA_pos : ∀ b ∈ (Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x)),
      1 ≤ degIn G (Finset.univ.filter (G.Adj x)) b)
    {Ps : List (List (Fin (2 * k + 2 * l - 1)))}
    (hd : GreedyDecomp G ((Finset.univ.erase x) \ (Finset.univ.filter (G.Adj x))) Ps)
    (hr0r1 : (∀ h0 : 0 < Ps.length, 3 ≤ Ps[0].length) ∨
             (∃ _h1 : 1 < Ps.length, Ps[0].length = 2 ∧ Ps[1].length = 2))
    {y : ℕ} (hy_ge_1 : 1 ≤ y) (hy_lt : y < Ps.length)
    (hB_eq : ((Ps.take y).map List.length).sum + y = 2 * k - 3)
    (hbridge_card : ∀ (j : ℕ) (hj : j < y),
      have h1 : 0 < Ps[j].length := List.length_pos_of_ne_nil (hd.ne_nil (Ps[j]'(by omega)) (List.getElem_mem (by omega)))
      have h2 : 0 < Ps[j + 1].length := List.length_pos_of_ne_nil (hd.ne_nil (Ps[j + 1]'(by omega)) (List.getElem_mem (by omega)))
      y + 1 ≤ (((Finset.univ.filter (G.Adj x)).filter (G.Adj (Ps[j][Ps[j].length - 1]'(by omega)))) ∩
        ((Finset.univ.filter (G.Adj x)).filter (G.Adj (Ps[j + 1][0]'h2)))).card) :
    HasCycleWithLeaves G k l := by
  have h0P : 0 < Ps.length := by omega
  have hr0_ge_2 : 2 ≤ (Ps[0]'h0P).length := by
    rcases hr0r1 with h3 | ⟨_, hr0_2, _⟩
    · have := h3 h0P; omega
    · omega
  have hPs_pos : ∀ m (hm : m < Ps.length), 0 < (Ps[m]'hm).length :=
    fun m hm => List.length_pos_of_ne_nil (hd.ne_nil (Ps[m]'hm) (List.getElem_mem hm))
  obtain ⟨aStart, aEnd, lastBr, earlyBrs, hy_le, hearly_len, hA_nd,
    haSA, haS_adj, haEA, haE_adj, hlastA, hlast_L, hlast_R, hearly⟩ :=
    caseB_pick hk hl hAcard hBcard hdegB_sum hdegBA_pos hd hr0r1 hy_ge_1 hy_lt
      hB_eq hbridge_card h0P hr0_ge_2 hPs_pos
  let bs := earlyBrs ++ [lastBr]
  have hbslen : bs.length = y := by
    simp only [bs, List.length_append, List.length_singleton, hearly_len]; omega
  let vEnd := Ps[y][0]'(hPs_pos y hy_lt)
  let Qs := ((Ps[0]'h0P).drop 1) :: ((Ps.drop 1).take (y - 1) ++ [[vEnd]])
  have hmid_tk_len : ((Ps.drop 1).take (y - 1)).length = y - 1 := by
    simp only [List.length_take, List.length_drop]; omega
  obtain ⟨hQslen, hQssum, hQ_all, hQB_all, hQdisj⟩ :=
    caseB_Qs_props hd h0P hy_ge_1 hy_lt hr0_ge_2 hB_eq (hPs_pos y hy_lt) (Qs := Qs) rfl
  refine stitch_cycle (Qs := Qs) (bs := bs) (aStart := aStart) (aEnd := aEnd)
    (by omega) hl hAcard
    (by rw [hQslen, hbslen])
    (by rw [hbslen]; exact hy_le)
    (by rw [hQssum, hbslen])
    hQ_all hQB_all hQdisj haSA haEA ?_ hA_nd ?_ ?_ ?_
  · intro b hb
    simp only [bs, List.mem_append, List.mem_singleton] at hb
    rcases hb with hbe | rfl
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbe
      have hj' : j < y - 1 := by omega
      obtain ⟨_, hmem, _, _⟩ := hearly j hj'
      exact hmem
    · exact hlastA
  · exact adj_congr rfl (by simp [Qs]) haS_adj.symm
  · have hQy : Qs[bs.length]'(by omega) = [vEnd] := by
      have hstep : Qs[bs.length]'(by omega) = Qs[(y - 1) + 1]'(by omega) := by congr 1; omega
      rw [hstep]; simp only [Qs, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hmid_tk_len])]
      have hidx : (y - 1) - ((Ps.drop 1).take (y - 1)).length = 0 := by rw [hmid_tk_len]; omega
      simp only [hidx, List.getElem_singleton]
    have hvEnd_eq : vEnd = (Qs[bs.length]'(by omega))[(Qs[bs.length]'(by omega)).length - 1]'(by
        have := (hQ_all _ (List.getElem_mem (show bs.length < Qs.length by omega))).2; omega) :=
      (by simp : vEnd = ([vEnd])[([vEnd]).length - 1]'(by simp)).trans
        (list_last_congr hQy.symm (by simp) ((hQ_all _ (List.getElem_mem (by omega))).2))
    exact adj_congr hvEnd_eq rfl haE_adj
  · have hQpos : ∀ m (hm : m < Qs.length), 0 < (Qs[m]'hm).length :=
      fun m hm => (hQ_all (Qs[m]'hm) (List.getElem_mem hm)).2
    exact caseB_bridge_step h0P hy_ge_1 hy_lt hr0_ge_2 hPs_pos hQslen rfl hQpos
      rfl hearly_len hbslen
      (fun j hj => by obtain ⟨_, _, hL, hR⟩ := hearly j hj; exact ⟨hL, hR⟩)
      ⟨hlast_L, hlast_R⟩

private lemma solve_k_ge_4 {k l : ℕ} (hk : 4 ≤ k) (hl : k ≤ l)
    {G : SimpleGraph (Fin (2 * k + 2 * l - 1))}
    (hReg : ∀ v : Fin (2 * k + 2 * l - 1),
      ∃ S : Finset (Fin (2 * k + 2 * l - 1)),
        S.card = k + l - 1 ∧ ∀ u, u ∈ S ↔ G.Adj v u) :
    HasCycleWithLeaves G k l := by
  let x : Fin (2 * k + 2 * l - 1) := ⟨0, by omega⟩
  let A := Finset.univ.filter (G.Adj x)
  let B := (Finset.univ.erase x) \ A
  obtain ⟨hAcard, hBcard, _, _, _, _, hdegB_sum, hdegBA_pos, _, _, hsumB⟩ :=
    partition_props (by omega) hl hReg x
  obtain ⟨Ps, hd⟩ := exists_greedyDecomp G B.card B (le_refl _)
  have hsum_ge : 3 ≤ ∑ b ∈ B, degIn G B b := by
    have hsb : ∑ b ∈ B, degIn G B b = (∑ a ∈ A, degIn G A a) + (k + l - 1) := hsumB
    omega
  have hr0r1 := hd.r0_r1_ge hsum_ge
  have h0P : 0 < Ps.length := by
    by_contra h
    have hnil : Ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hsuml := hd.sum_lengths
    have hBc : B.card = k + l - 1 := hBcard
    simp [hnil] at hsuml; omega
  by_cases hlong : 2 * k - 3 ≤ Ps[0].length
  · have hP := (hd.is_path _ (List.getElem_mem h0P)).take (2 * k - 3)
    have hPB : ∀ v ∈ Ps[0].take (2 * k - 3), v ∈ B := fun v hv =>
      hd.sub _ (List.getElem_mem h0P) v (List.mem_of_mem_take hv)
    have hPlen : (Ps[0].take (2 * k - 3)).length = 2 * k - 3 := by
      simp only [List.length_take]; exact Nat.min_eq_left hlong
    exact close_P2k3 (by omega) hl hReg x hP hPB hPlen
  · have hr0_le : Ps[0].length ≤ 2 * k - 4 := by omega
    let R : ℕ → ℕ := fun t => ((Ps.take t).map List.length).sum
    have hRm : R Ps.length = k + l - 1 := by
      show ((Ps.take Ps.length).map List.length).sum = k + l - 1
      rw [List.take_length, hd.sum_lengths, hBcard]
    have hR1 : R 1 = Ps[0].length := by
      show ((Ps.take 1).map List.length).sum = Ps[0].length
      rw [List.take_add_one, List.take_zero, List.getElem?_eq_getElem h0P]; simp
    have h1P : 1 < Ps.length := by
      by_contra h
      have hlen1 : Ps.length = 1 := by omega
      have h1m : R 1 = k + l - 1 := by rwa [hlen1] at hRm
      omega
    have hex_s : ∃ s : ℕ, 2 * k - 2 ≤ R s + s :=
      ⟨Ps.length, by rw [hRm]; omega⟩
    let s := Nat.find hex_s
    have hs_prop : 2 * k - 2 ≤ R s + s := Nat.find_spec hex_s
    have hs_le_m : s ≤ Ps.length := Nat.find_min' hex_s (by rw [hRm]; omega)
    have hs_ge_2 : 2 ≤ s := by
      by_contra h
      rcases Nat.lt_or_eq_of_le (show s ≤ 1 by omega) with hs0 | hs1
      · have hs0' : s = 0 := by omega
        rw [hs0'] at hs_prop; simp [R] at hs_prop; omega
      · rw [hs1] at hs_prop; omega
    let y := s - 1
    have hy_ge_1 : 1 ≤ y := by omega
    have hy_lt : y < Ps.length := by omega
    have hs_eq : s = y + 1 := by omega
    have hprev : R y + y ≤ 2 * k - 3 := by
      have := Nat.find_min hex_s (show y < s by omega)
      omega
    have hRs_step : R (y + 1) = R y + Ps[y].length := by
      show ((Ps.take (y + 1)).map List.length).sum = ((Ps.take y).map List.length).sum + Ps[y].length
      rw [List.take_add_one, List.getElem?_eq_getElem hy_lt, List.map_append, List.sum_append]; simp
    have hs_prop' : 2 * k - 2 ≤ R (y + 1) + (y + 1) := hs_eq ▸ hs_prop
    have hbridge_card : ∀ (j : ℕ) (hj : j < y),
        have h1 : 0 < Ps[j].length := List.length_pos_of_ne_nil (hd.ne_nil (Ps[j]'(by omega)) (List.getElem_mem (by omega)))
        have h2 : 0 < Ps[j + 1].length := List.length_pos_of_ne_nil (hd.ne_nil (Ps[j + 1]'(by omega)) (List.getElem_mem (by omega)))
        y + 1 ≤ ((A.filter (G.Adj (Ps[j][Ps[j].length - 1]'(by omega)))) ∩
          (A.filter (G.Adj (Ps[j + 1][0]'h2)))).card := by
      intro j hj h1 h2
      have hD3 := hd.cor_D3 (j := j) (q := y + 1) (by omega) (by omega) (by omega)
      have hRs_le : R (y + 1) ≤ k + l - 1 := by
        have := hd.sum_take_le_card (y + 1)
        exact le_trans this (le_of_eq hBcard)
      have hc := card_inter_A_ge hAcard hdegB_sum
        (u := Ps[j][Ps[j].length - 1]'(by omega))
        (v := Ps[j + 1][0]'h2)
        (hd.sub (Ps[j]'(by omega)) (List.getElem_mem (by omega)) _ (List.getElem_mem (by omega)))
        (hd.sub (Ps[j + 1]'(by omega)) (List.getElem_mem (by omega)) _ (List.getElem_mem h2))
      have hD3' : degIn G B (Ps[j][Ps[j].length - 1]'(by omega)) +
          degIn G B (Ps[j + 1][0]'h2) ≤ R (y + 1) - (y + 1) := hD3
      have hsub : y + 1 ≤ R (y + 1) := by
        have hsum_y1 := hd.sum_take_sub_eq (q := y + 1) (by omega)
        calc y + 1 = (Finset.range (y + 1)).card := (Finset.card_range _).symm
          _ ≤ ∑ i ∈ Finset.range (y + 1), plen Ps i := sum_plen_ge hd _ (fun i hi => by
              have := Finset.mem_range.mp hi; omega)
          _ = R (y + 1) := hsum_y1
      have hcard_ge : (k + l - 1) - (R (y + 1) - (y + 1)) ≤
          ((A.filter (G.Adj (Ps[j][Ps[j].length - 1]'(by omega)))) ∩
            (A.filter (G.Adj (Ps[j + 1][0]'h2)))).card := by
        exact le_trans (Nat.sub_le_sub_left hD3' (k + l - 1)) hc
      omega
    by_cases hCaseA : R y + y ≤ 2 * k - 4
    · exact caseA_solve hk hl hAcard hBcard hdegB_sum hd hr0r1 hy_ge_1 hy_lt
        hCaseA hs_prop' hRs_step hbridge_card
    · exact caseB_solve hk hl hAcard hBcard hdegB_sum hdegBA_pos hd hr0r1 hy_ge_1 hy_lt
        (show R y + y = 2 * k - 3 by omega) hbridge_card

lemma solve_H1 : OMA.R_ramsey_number_odd_linked_double_stars_R1_H3_R1.H1 := by
  intro k l hk hl G hReg
  by_cases hk3 : k = 3
  · subst hk3
    exact solve_k3 hl hReg
  · exact Or.inl (solve_k_ge_4 (by omega) hl hReg)

end Main

end OMA.P_ramsey_number_odd_linked_double_stars_R1_H3_R1_H1

theorem OMA.solution : OMA.R_ramsey_number_odd_linked_double_stars_R1_H3_R1.H1 :=
  OMA.P_ramsey_number_odd_linked_double_stars_R1_H3_R1_H1.solve_H1
