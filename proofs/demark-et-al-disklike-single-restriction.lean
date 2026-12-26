import OMAStatements.S_demark_et_al_disklike_single_restriction
import Mathlib

section

open OMA.S_demark_et_al_disklike_single_restriction

variable {G : Type*} [Group G] {O : TransferSystem G}
  {K H L J : Subgroup G}

private def c (g : G) : Subgroup G ≃o Subgroup G :=
  (MulAut.conj g).mapSubgroup

private lemma c_inv (g : G) : c g⁻¹ = (c g).symm := by
  rw [c, map_inv]
  rfl

private lemma c_self {g : G} (hg : g ∈ H) : c g H = H :=
  Subgroup.conj_smul_eq_self_of_mem hg

private lemma conj_rel (g : G) (h : O.rel K H) : O.rel (c g K) (c g H) :=
  O.conj g h

private lemma rel_inf (hk : O.rel K H) (hl : O.rel L H) : O.rel (K ⊓ L) H :=
  O.trans (O.restrict hk (O.refines hl)) hl

variable (O K H) in
private def Good : Prop :=
  O.rel K H ∧ ∀ J ≤ H, O.rel (K ⊓ J) H → O.rel J H

private lemma good_conj (g : G) (hk : Good O K H) : Good O (c g K) (c g H) :=
  ⟨conj_rel g hk.1, fun X hx hr => by
    simpa using conj_rel g (hk.2 _ ((c g).symm_apply_le.2 hx)
      (by simpa [c_inv] using conj_rel g⁻¹ hr))⟩

private lemma least_normalized [Finite G] (P : Subgroup G → Prop)
    (hne : ∃ X, P X) (hi : ∀ {X Y}, P X → P Y → P (X ⊓ Y))
    (hc : ∀ g ∈ J, ∀ {X}, P X → P (c g X)) :
    ∃ A, P A ∧ (∀ X, P X → A ≤ X) ∧ ∀ g ∈ J, c g A = A :=
  let ⟨A, ha, hm⟩ := exists_minimal_of_wellFoundedLT P hne
  have least X (hx : P X) : A ≤ X := (hm (hi ha hx) inf_le_left).trans inf_le_right
  ⟨A, ha, least, fun g hg => le_antisymm
    ((c g).le_symm_apply.1 (c_inv g ▸ least _ (hc _ (J.inv_mem hg) ha)))
    (least _ (hc g hg ha))⟩

private lemma good_restrict [Finite G] (hd : IsDisklike O) (hk : Good O K H)
    (hl : L ≤ H) : Good O (K ⊓ L) L := by
  refine ⟨O.restrict hk.1 hl, fun J hj hr => ?_⟩
  have hjh := hj.trans hl
  -- The least good source in H is normalized by J.
  obtain ⟨N, hn, hmin, hnorm⟩ := least_normalized (J := J) (Good O · H) ⟨K, hk⟩
    (fun hx hy => ⟨rel_inf hx.1 hy.1, fun X h hr =>
      hy.2 X h (hx.2 _ (inf_le_right.trans h) (by rwa [inf_assoc] at hr))⟩)
    fun g hg _ hx => c_self (hjh hg) ▸ good_conj g hx
  -- Close N ⊓ J inside H. Its closure A is still normalized by J.
  obtain ⟨A, ⟨ha, hna⟩, hleast, hja⟩ := least_normalized (J := J)
    (fun X => O.rel X H ∧ N ⊓ J ≤ X) ⟨N, hn.1, inf_le_left⟩
    (fun hx hy => ⟨rel_inf hx.1 hy.1, le_inf hx.2 hy.2⟩)
    fun g hg _ hx => ⟨c_self (hjh hg) ▸ conj_rel g hx.1,
      by simpa [hnorm g hg, c_self hg] using (c g).monotone hx.2⟩
  have han := hleast N ⟨hn.1, inf_le_left⟩
  -- A disklike transfer is the restriction of a transfer to the whole group.
  obtain ⟨_, hs, hT⟩ := hd
  obtain ⟨B, hb, he⟩ := hT {
    rel X Y := ∃ A, O.rel A ⊤ ∧ A ⊓ Y = X
    refines := fun ⟨_, _, h⟩ => h ▸ inf_le_right
    refl _ := ⟨⊤, O.refl _, top_inf_eq _⟩
    conj g _ Y := fun ⟨A, ha, h⟩ =>
      ⟨c g A, (c g).map_top ▸ conj_rel g ha, h ▸ ((c g).map_inf A Y).symm⟩
    restrict := fun ⟨A, ha, h⟩ hz => ⟨A, ha, by simp [← h, inf_assoc, hz]⟩
    trans := fun ⟨A, ha, h⟩ ⟨B, hb, h'⟩ => ⟨A ⊓ B, rel_inf ha hb, h ▸ h' ▸ inf_assoc _ _ _⟩ }
    (fun X hx => ⟨X, hs X hx, inf_top_eq _⟩) hr
  have hab := hleast _ ⟨O.restrict hb le_top,
    fun y hy => ⟨(he.ge ⟨⟨hmin K hk hy.1, hj hy.2⟩, hy.2⟩).1, hjh hy.2⟩⟩
  -- The product J A intersects N in A and L in J.
  have product := Subgroup.coe_mul_of_left_le_normalizer_right J A
    fun g hg => Subgroup.mem_normalizer_iff_map_conj_eq.2 (hja g hg)
  have hN : N ⊓ (J ⊔ A) = A := by
    refine le_antisymm ?_ (le_inf han le_sup_right)
    rintro x ⟨hx, hx'⟩
    obtain ⟨j, hj', a, ha', rfl⟩ := product.le hx'
    exact A.mul_mem (hna ⟨(N.mul_mem_cancel_right (han ha')).mp hx, hj'⟩) ha'
  have hL : (J ⊔ A) ⊓ L = J := by
    refine le_antisymm ?_ (le_inf le_sup_left hj)
    rintro x ⟨hx, hx'⟩
    obtain ⟨j, hj', a, ha', rfl⟩ := product.le hx
    exact J.mul_mem hj' (he.le ⟨(hab ha').1, (L.mul_mem_cancel_left (hj hj')).mp hx'⟩).2
  exact hL ▸ O.restrict (hn.2 _ (sup_le hjh (O.refines ha)) (by rwa [hN])) hl

end

theorem OMA.solution : type_of% @OMA.S_demark_et_al_disklike_single_restriction.main := by
  exact fun O hd K H hk => ⟨fun ⟨T, ht, h⟩ J hj => ht.2 hj.le h, fun hs => ⟨{
    rel := Good O
    refines h := O.refines h.1
    refl H := ⟨O.refl H, fun X hx hr => inf_eq_right.mpr hx ▸ hr⟩
    conj g := good_conj g
    restrict := good_restrict hd
    trans hl hk := ⟨O.trans hl.1 hk.1, fun J hj hr => hk.2 J hj (O.trans (hl.2 _ inf_le_left
      (by rw [inf_left_comm, inf_comm]; exact O.restrict hr (O.refines hk.1))) hk.1)⟩ },
    ⟨fun _ _ h => h.1, fun _ J _ hj hk hr => hk.2 J hj (O.trans hr hk.1)⟩, hk,
    fun J hj hr => hj.eq_or_lt.elim (· ▸ O.refl _) fun h => hs J h
      (by simpa using O.restrict hr (O.refines hk))⟩⟩
