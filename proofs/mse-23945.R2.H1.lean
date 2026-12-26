import OMAReductions.R_mse_23945_R2
import Mathlib

/-!
# Proof of `mse-23945.R2.H1` (Kelly's 1957 Reconstruction Theorem for Disconnected Graphs)

Every disconnected finite simple graph on at least `3` vertices is uniquely determined up to
isomorphism by its vertex-deleted deck (`OMA.S_mse_23945.SameDeck`).

Adapted under Apache-2.0 from the merged proof
`proofs/ReconstructionConjecture.reconstruction_conjecture.R2.H1.lean` (`OMA.KellyDisc`),
working directly with the `OMA.S_mse_23945.SameDeck` card form.
-/

namespace OMA.KellyDiscMSE23945

open SimpleGraph Finset

open Classical

section general

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A component: a vertex set inducing a connected graph and closed under adjacency. -/
def IsComp (K : SimpleGraph X) (S : Finset X) : Prop :=
  (K.induce (S : Set X)).Connected ∧ ∀ x y, x ∈ S → K.Adj x y → y ∈ S

/-- Number of induced copies of `F`. -/
noncomputable def sC {k : ℕ} (K : SimpleGraph X) (F : SimpleGraph (Fin k)) : ℕ :=
  Finset.card (univ.filter fun S : Finset X => Nonempty (K.induce (S : Set X) ≃g F))

/-- Number of components isomorphic to `F`. -/
noncomputable def cC {k : ℕ} (K : SimpleGraph X) (F : SimpleGraph (Fin k)) : ℕ :=
  Finset.card (univ.filter fun S : Finset X => IsComp K S ∧ Nonempty (K.induce (S : Set X) ≃g F))

/-- The vertex set of the component of `x`. -/
noncomputable def R (K : SimpleGraph X) (x : X) : Finset X := univ.filter (K.Reachable x)

theorem nonempty_iso_congr {A B C : Type} {G : SimpleGraph A} {H : SimpleGraph B}
    {F : SimpleGraph C} (e : G ≃g H) : Nonempty (G ≃g F) ↔ Nonempty (H ≃g F) :=
  ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

noncomputable def indInd (K : SimpleGraph X) (U : Set X) (T : Set U) :
    (K.induce U).induce T ≃g K.induce (Subtype.val '' T) where
  toEquiv := Equiv.Set.image Subtype.val T Subtype.val_injective
  map_rel_iff' := Iff.rfl

noncomputable def indMap (K : SimpleGraph X) (U : Set X) (T : Finset U) :
    (K.induce U).induce (T : Set U) ≃g
      K.induce ((T.map (Function.Embedding.subtype _) : Finset X) : Set X) :=
  (indInd K U (T : Set U)).trans (by rw [Finset.coe_map]; exact Iso.refl)

theorem reach_of_induce {K : SimpleGraph X} {s : Set X} {a b : s}
    (h : (K.induce s).Reachable a b) : K.Reachable a b :=
  h.map (Embedding.induce s).toHom

theorem closed_reach {K : SimpleGraph X} {S : Finset X}
    (hS : ∀ x y, x ∈ S → K.Adj x y → y ∈ S) {x y : X} (hx : x ∈ S) (h : K.Reachable x y) :
    y ∈ S := by
  obtain ⟨p⟩ := h
  revert hx
  induction p with
  | nil => exact id
  | cons h' _ ih => exact fun hx => ih (hS _ _ hx h')

theorem mem_R {K : SimpleGraph X} {x y : X} : y ∈ R K x ↔ K.Reachable x y := by
  simp [R]

theorem R_eq {K : SimpleGraph X} {S : Finset X} (hS : IsComp K S) {x : X} (hx : x ∈ S) :
    R K x = S := by
  ext y
  rw [mem_R]
  exact ⟨closed_reach hS.2 hx, fun hy => reach_of_induce (hS.1.preconnected ⟨x, hx⟩ ⟨y, hy⟩)⟩

theorem R_comp (K : SimpleGraph X) (x : X) : IsComp K (R K x) := by
  refine ⟨?_, fun a b ha hab => mem_R.2 ((mem_R.1 ha).trans hab.reachable)⟩
  have hset : ((R K x : Finset X) : Set X) = (K.connectedComponentMk x).supp := by
    ext y
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Finset.mem_coe, mem_R]
    exact reachable_comm
  rw [hset]
  exact (K.connectedComponentMk x).connected_toSimpleGraph

theorem R_adj {K : SimpleGraph X} {a b : X} (h : K.Adj a b) : R K a = R K b := by
  ext y
  rw [mem_R, mem_R]
  exact ⟨h.symm.reachable.trans, h.reachable.trans⟩

theorem comp_nonempty {K : SimpleGraph X} {S : Finset X} (hS : IsComp K S) : ∃ x, x ∈ S :=
  let ⟨⟨x, hx⟩⟩ := hS.1.nonempty
  ⟨x, hx⟩

theorem sC_card {k : ℕ} {K : SimpleGraph X} {F : SimpleGraph (Fin k)} {S : Finset X}
    (h : Nonempty (K.induce (S : Set X) ≃g F)) : S.card = k :=
  let ⟨f⟩ := h
  by simpa using Fintype.card_congr f.toEquiv

theorem card_restrict (U : Set X) [Fintype U] (P : Finset X → Prop) :
    Finset.card (univ.filter fun T : Finset U => P (T.map (Function.Embedding.subtype _))) =
      Finset.card (univ.filter fun S : Finset X => (∀ x ∈ S, x ∈ U) ∧ P S) := by
  refine card_bij (fun T _ => T.map (Function.Embedding.subtype _)) (fun T hT => ?_)
    (fun a _ b _ h => map_injective _ h) fun S hS => ?_
  · simp only [mem_filter, mem_univ, true_and] at hT ⊢
    exact ⟨fun x hx => by obtain ⟨y, -, rfl⟩ := mem_map.1 hx; exact y.2, hT⟩
  · simp only [mem_filter, mem_univ, true_and] at hS
    have e := subtype_map_of_mem hS.1
    refine ⟨_, ?_, e⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [e]
    exact hS.2

theorem sC_induce {k : ℕ} (K : SimpleGraph X) (U : Set X) [Fintype U] (F : SimpleGraph (Fin k)) :
    sC (K.induce U) F = Finset.card (univ.filter fun S : Finset X =>
      (∀ x ∈ S, x ∈ U) ∧ Nonempty (K.induce (S : Set X) ≃g F)) := by
  have h := card_restrict U (fun S => Nonempty (K.induce (S : Set X) ≃g F))
  unfold sC
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    ext T
    simp only [mem_filter, mem_univ, true_and]
    exact nonempty_iso_congr (indMap K U T)
  · congr 1

theorem sC_iso {k : ℕ} {K : SimpleGraph X} {L : SimpleGraph Y} (e : K ≃g L)
    (F : SimpleGraph (Fin k)) : sC K F = sC L F :=
  card_equiv e.toEquiv.finsetCongr fun S => by
    simp only [mem_filter, mem_univ, true_and, Equiv.finsetCongr_apply]
    exact nonempty_iso_congr (e.induce (by rw [coe_map]; exact e.injective.injOn.bijOn_image))

theorem kelly_sum {k : ℕ} (K : SimpleGraph X) (F : SimpleGraph (Fin k)) :
    ∑ v, sC (K.induce {u | u ≠ v}) F = (Fintype.card X - k) * sC K F := by
  have h1 : ∀ v, sC (K.induce {u | u ≠ v}) F = ∑ S : Finset X,
      if v ∉ S ∧ Nonempty (K.induce (S : Set X) ≃g F) then 1 else 0 := by
    intro v
    rw [sC_induce, card_filter]
    refine sum_congr rfl (fun S _ => ?_)
    have hiff : (∀ x ∈ S, x ∈ {u | u ≠ v}) ↔ v ∉ S :=
      ⟨fun h hv => h v hv rfl, fun h x hx hxv => h (hxv ▸ hx)⟩
    simp only [hiff]
  rw [sum_congr rfl (fun v _ => h1 v), sum_comm]
  unfold sC
  rw [card_filter, mul_sum]
  refine sum_congr rfl (fun S _ => ?_)
  by_cases hP : Nonempty (K.induce (S : Set X) ≃g F)
  · simp only [hP, and_true, if_true, mul_one]
    rw [← card_filter]
    have hc := card_filter_add_card_filter_not (s := (univ : Finset X)) (fun v => v ∈ S)
    have hS : (univ : Finset X).filter (fun v => v ∈ S) = S := by
      ext x
      simp
    rw [hS, card_univ, sC_card hP] at hc
    omega
  · simp [hP]

noncomputable def sumIso (K : SimpleGraph X) (S : Set X)
    (hS : ∀ x y, x ∈ S → K.Adj x y → y ∈ S) : K.induce S ⊕g K.induce Sᶜ ≃g K where
  toEquiv := Equiv.Set.sumCompl S
  map_rel_iff' := by
    intro a b
    rcases a with a | a <;> rcases b with b | b
    · rw [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inl, sum_adj_inl]
      exact Iff.rfl
    · rw [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr]
      exact iff_of_false (fun h => b.2 (hS _ _ a.2 h)) (not_adj_sum_inl_inr _ _)
    · rw [Equiv.Set.sumCompl_apply_inr, Equiv.Set.sumCompl_apply_inl]
      exact iff_of_false (fun h => a.2 (hS _ _ b.2 h.symm))
        (fun h => not_adj_sum_inl_inr _ _ h.symm)
    · rw [Equiv.Set.sumCompl_apply_inr, Equiv.Set.sumCompl_apply_inr, sum_adj_inr]
      exact Iff.rfl

theorem isComp_induce {K : SimpleGraph X} {U : Set X} (hU : ∀ x y, x ∈ U → K.Adj x y → y ∈ U)
    (T : Finset U) : IsComp (K.induce U) T ↔ IsComp K (T.map (Function.Embedding.subtype _)) := by
  unfold IsComp
  rw [(indMap K U T).connected_iff]
  refine and_congr Iff.rfl ⟨fun h x y hx hxy => ?_, fun h x y hx hxy => ?_⟩
  · obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
    have hy := hU _ _ x'.2 hxy
    exact mem_map.2 ⟨⟨y, hy⟩, h x' ⟨y, hy⟩ hx' hxy, rfl⟩
  · obtain ⟨y', hy', e⟩ := mem_map.1 (h x.1 y.1 (mem_map.2 ⟨x, hx, rfl⟩) hxy)
    exact Subtype.ext e ▸ hy'

theorem cC_induce {k : ℕ} (K : SimpleGraph X) {U : Set X} [Fintype U]
    (hU : ∀ x y, x ∈ U → K.Adj x y → y ∈ U) (F : SimpleGraph (Fin k)) :
    cC (K.induce U) F = Finset.card (univ.filter fun S : Finset X => (∀ x ∈ S, x ∈ U) ∧
      (IsComp K S ∧ Nonempty (K.induce (S : Set X) ≃g F))) := by
  have h := card_restrict U (fun S => IsComp K S ∧ Nonempty (K.induce (S : Set X) ≃g F))
  unfold cC
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    ext T
    simp only [mem_filter, mem_univ, true_and]
    exact and_congr (isComp_induce hU T) (nonempty_iso_congr (indMap K U T))
  · congr 1
    ext S
    simp only [mem_filter, mem_univ, true_and]

theorem eq_of_meet {K : SimpleGraph X} {S T : Finset X} (hS : IsComp K S) (hT : IsComp K T)
    {x : X} (hxS : x ∈ S) (hxT : x ∈ T) : S = T :=
  (R_eq hS hxS).symm.trans (R_eq hT hxT)

theorem remove_comp {k : ℕ} (K : SimpleGraph X) {S : Finset X} (hS : IsComp K S)
    (F : SimpleGraph (Fin k)) :
    cC K F = cC (K.induce ((S : Set X)ᶜ)) F +
      (if Nonempty (K.induce (S : Set X) ≃g F) then 1 else 0) := by
  rw [cC_induce K (U := (↑S)ᶜ) (fun _ _ hx h hy => hx (hS.2 _ _ hy h.symm)) F]
  have hc := card_filter_add_card_filter_not
    (s := univ.filter fun R : Finset X => IsComp K R ∧ Nonempty (K.induce (R : Set X) ≃g F))
    (fun R : Finset X => ∀ x ∈ R, x ∈ ((S : Set X)ᶜ))
  rw [filter_filter, filter_filter] at hc
  unfold cC
  rw [← hc]
  congr 1
  · congr 1
    ext R
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm
  · split_ifs with hP
    · rw [card_eq_one]
      refine ⟨S, ?_⟩
      ext R
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨hR, _⟩, hD⟩
        obtain ⟨x, hxR, hxS⟩ := not_forall₂.1 hD
        exact eq_of_meet hR hS hxR (of_not_not hxS)
      · rintro rfl
        exact ⟨⟨hS, hP⟩, fun hD => (comp_nonempty hS).elim fun x hx => hD x hx hx⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro R - ⟨⟨hR, hRF⟩, hD⟩
      obtain ⟨x, hxR, hxS⟩ := not_forall₂.1 hD
      exact hP (eq_of_meet hR hS hxR (of_not_not hxS) ▸ hRF)

theorem match_comp {K : SimpleGraph X} {L : SimpleGraph Y}
    (hc : ∀ k (F : SimpleGraph (Fin k)), F.Connected → cC K F = cC L F) {S : Finset X}
    (hS : IsComp K S) :
    ∃ T : Finset Y, IsComp L T ∧ Nonempty (K.induce (S : Set X) ≃g L.induce (T : Set Y)) := by
  have e := Iso.map (Fintype.equivFin _) (K.induce (S : Set X))
  have h1 : 0 < cC K _ := card_pos.2 ⟨S, mem_filter.2 ⟨mem_univ _, hS, ⟨e⟩⟩⟩
  rw [hc _ _ (e.connected_iff.mp hS.1)] at h1
  obtain ⟨T, hT⟩ := card_pos.1 h1
  obtain ⟨hT1, ⟨f⟩⟩ := (mem_filter.1 hT).2
  exact ⟨T, hT1, ⟨e.trans f.symm⟩⟩

theorem iso_of_cC : ∀ (n : ℕ) {X Y : Type} [Fintype X] [Fintype Y] (K : SimpleGraph X)
    (L : SimpleGraph Y), Fintype.card X = n →
    (∀ k (F : SimpleGraph (Fin k)), F.Connected → cC K F = cC L F) → Nonempty (K ≃g L) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X Y _ _ K L hn hc
  by_cases hX : Nonempty X
  · obtain ⟨x⟩ := hX
    have hS := R_comp K x
    obtain ⟨T, hT, ⟨φ⟩⟩ := match_comp hc hS
    have hlt : Fintype.card ((R K x : Set X)ᶜ : Set X) < n := by
      rw [← hn]
      exact Fintype.card_subtype_lt (x := x) fun h => h (mem_R.2 .rfl)
    obtain ⟨ψ⟩ := ih _ hlt (K.induce ((R K x : Set X)ᶜ)) (L.induce ((T : Set Y)ᶜ)) rfl
      fun k F hF => by
        have hK := remove_comp K hS F
        have hL := remove_comp L hT F
        have hiff := nonempty_iso_congr (F := F) φ
        rw [hc k F hF] at hK
        by_cases hP : Nonempty (K.induce (R K x : Set X) ≃g F)
        · simp only [hP, hiff.mp hP, if_true] at hK hL
          omega
        · simp only [hP, mt hiff.mpr hP, if_false] at hK hL
          omega
    exact ⟨((sumIso K _ hS.2).symm.trans (φ.sumCongr ψ)).trans (sumIso L _ hT.2)⟩
  · by_cases hY : Nonempty Y
    · obtain ⟨S, hS, -⟩ := match_comp (fun k F hF => (hc k F hF).symm) (R_comp L hY.some)
      exact (hX ⟨(comp_nonempty hS).choose⟩).elim
    · have := not_nonempty_iff.1 hX
      have := not_nonempty_iff.1 hY
      exact ⟨⟨Equiv.equivOfIsEmpty X Y, fun {a} => isEmptyElim a⟩⟩

/-- Vertices whose component has more than `k` vertices. -/
def Uset (K : SimpleGraph X) (k : ℕ) : Set X := {x | k < (R K x).card}

theorem Uset_closed (K : SimpleGraph X) (k : ℕ) :
    ∀ x y, x ∈ Uset K k → K.Adj x y → y ∈ Uset K k := fun x y hx h => by
  change k < (R K y).card
  rw [← R_adj h]
  exact hx

theorem s_rec {k : ℕ} (K : SimpleGraph X) (F : SimpleGraph (Fin k)) (hF : F.Connected) :
    sC K F = cC K F + sC (K.induce (Uset K k)) F := by
  rw [sC_induce]
  have hc := card_filter_add_card_filter_not
    (s := univ.filter fun S : Finset X => Nonempty (K.induce (S : Set X) ≃g F))
    (fun S : Finset X => ∀ x ∈ S, x ∈ Uset K k)
  rw [filter_filter, filter_filter] at hc
  unfold sC cC
  rw [← hc, add_comm]
  congr 1
  · congr 1
    ext S
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hP, hD⟩
      have hcard := sC_card hP
      obtain ⟨f⟩ := hP
      obtain ⟨x, hxS, hxk⟩ := not_forall₂.1 hD
      change ¬ k < (R K x).card at hxk
      have : S ⊆ R K x := fun y hy => mem_R.2 (reach_of_induce
        ((f.connected_iff.mpr hF).preconnected ⟨x, hxS⟩ ⟨y, hy⟩))
      exact ⟨eq_of_subset_of_card_le this (by omega) ▸ R_comp K x, ⟨f⟩⟩
    · rintro ⟨hC, hP⟩
      refine ⟨hP, fun hD => ?_⟩
      obtain ⟨x, hx⟩ := comp_nonempty hC
      have h1 : k < (R K x).card := hD x hx
      rw [R_eq hC hx, sC_card hP] at h1
      omega
  · congr 1
    ext S
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm

theorem cC_U {k j : ℕ} (K : SimpleGraph X) (F : SimpleGraph (Fin j)) :
    cC (K.induce (Uset K k)) F = if k < j then cC K F else 0 := by
  rw [cC_induce K (Uset_closed K k) F]
  split_ifs with hkj
  · unfold cC
    congr 1
    ext S
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => h.2, fun h => ⟨fun x hx => ?_, h⟩⟩
    show k < (R K x).card
    rwa [R_eq h.1 hx, sC_card h.2]
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro S - ⟨hD, hC, hP⟩
    obtain ⟨x, hx⟩ := comp_nonempty hC
    have h1 : k < (R K x).card := hD x hx
    rw [R_eq hC hx, sC_card hP] at h1
    exact hkj h1

theorem cC_big {k : ℕ} (K : SimpleGraph X) (hK : ¬ K.Connected) (hk : Fintype.card X ≤ k)
    (F : SimpleGraph (Fin k)) : cC K F = 0 := by
  unfold cC
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro S - ⟨⟨h, -⟩, hP⟩
  have := sC_card hP
  rw [eq_univ_of_card S (by have := card_le_univ S; omega), coe_univ] at h
  exact hK ((induceUnivIso K).connected_iff.mp h)

end general

theorem H_disc {V : Type} [Fintype V] {G H : SimpleGraph V} (hG : ¬ G.Connected)
    (h3 : 3 ≤ Fintype.card V) (hD : S_mse_23945.SameDeck G H) : ¬ H.Connected := fun hH => by
  obtain ⟨σ, hc⟩ := hD
  obtain ⟨T, hle, hT⟩ := hH.exists_isTree_le
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
  obtain ⟨a, rfl⟩ := σ.surjective u
  obtain ⟨b, rfl⟩ := σ.surjective v
  have k : ∀ a, T.degree (σ a) = 1 → (G.induce {a}ᶜ).Preconnected := fun a h =>
    ((hc a).some.connected_iff.2 ((hT.1.induce_compl_singleton_of_degree_eq_one h).mono
      fun _ _ h => hle h)).1
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := univ)
    (card_le_two.trans_lt (by rw [card_univ]; omega))
  have h := induce_union_connected (k a hu) (k b hv) ⟨c, by simpa using hc⟩
  rw [← Set.compl_inter, Set.singleton_inter_of_notMem (s := {b}) (ne_of_apply_ne σ huv),
    Set.compl_empty] at h
  exact hG ((induceUnivIso G).connected_iff.mp h)

theorem H1proof : OMA.R_mse_23945_R2.H1 := by
  rintro V _ h3 G H hG ⟨σ, hc⟩
  have hH := H_disc hG h3 ⟨σ, hc⟩
  have key : ∀ m k (F : SimpleGraph (Fin k)), F.Connected → Fintype.card V ≤ k + m →
      cC G F = cC H F := by
    intro m
    induction m with
    | zero =>
      intro k F _ hk
      rw [cC_big G hG (by omega), cC_big H hH (by omega)]
    | succ m ih =>
      intro k F hF hk
      by_cases hk' : Fintype.card V ≤ k + m
      · exact ih k F hF hk'
      obtain ⟨ψ⟩ := iso_of_cC _ (G.induce (Uset G k)) (H.induce (Uset H k)) rfl fun j F' hF' => by
        rw [cC_U, cC_U]
        split_ifs
        exacts [ih j F' hF' (by omega), rfl]
      have := s_rec G F hF
      have := s_rec H F hF
      have := sC_iso ψ F
      have : sC G F = sC H F := by
        rw [← Nat.mul_left_cancel_iff (Nat.sub_pos_of_lt (by omega : k < Fintype.card V)),
          ← kelly_sum, ← kelly_sum]
        refine Fintype.sum_equiv σ _ _ fun v => ?_
        obtain ⟨φ⟩ := hc v
        exact sC_iso φ F
      omega
  exact iso_of_cC _ G H rfl (fun k F hF => key (Fintype.card V) k F hF (by omega))

end OMA.KellyDiscMSE23945

theorem OMA.solution : OMA.R_mse_23945_R2.H1 :=
  OMA.KellyDiscMSE23945.H1proof
