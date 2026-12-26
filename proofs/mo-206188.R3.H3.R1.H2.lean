import OMAReductions.R_mo_206188_R3_H3_R1

/-!
A minimal normal factor and its translates. The argument keeps track of
orders and indices along a chain of joins, without choosing coordinates
on a direct product.
-/

section
open Subgroup

variable {X F : Type} [Group X] [Group F] [Finite X] {N M : Subgroup X} [N.Normal]

instance : Finite (Subgroup X) := .of_injective _ SetLike.coe_injective

def FCMinNormal (B : Subgroup X) : Prop :=
  B.Normal ∧ B ≠ ⊥ ∧ ∀ A : Subgroup X, A.Normal → A ≤ B → A = ⊥ ∨ A = B

lemma fcImg {B : Subgroup X} (h : FCMinNormal B) (e : MulAut X) :
    FCMinNormal (e.mapSubgroup B) :=
  ⟨h.1.map _ e.surjective, e.mapSubgroup.map_bot ▸ e.mapSubgroup.injective.ne h.2.1, fun A n le =>
    (h.2.2 (e.mapSubgroup.symm A) (n.map _ e.symm.surjective)
      (e.mapSubgroup.symm_apply_le.2 le)).imp
      (fun q => (e.mapSubgroup.symm_apply_eq.1 q).trans e.mapSubgroup.map_bot)
      e.mapSubgroup.symm_apply_eq.1⟩

lemma fcSep {B A : Subgroup X} (h : FCMinNormal B) (n : A.Normal) (l : ¬B ≤ A) :
    Disjoint B A := by
  have := h.1
  exact disjoint_iff.2 ((h.2.2 (B ⊓ A) inferInstance inf_le_left).resolve_right (l ∘ inf_eq_left.1))

lemma fcCen {B A : Subgroup X} (h : FCMinNormal B) (n : A.Normal) (l : ¬B ≤ A) :
    A ≤ centralizer (B : Set X) := fun a ha =>
  mem_centralizer_iff.2 fun b hb =>
    (commute_of_normal_of_disjoint B A h.1 n (fcSep h n l) b a hb ha).eq

lemma fcTr (e : MulAut X) (B : Subgroup X) :
    e.mapSubgroup (centralizer (B : Set X)) = centralizer (e.mapSubgroup B : Set X) := by
  have h : e.mapSubgroup.symm (centralizer (e.mapSubgroup B : Set X)) ≤
      centralizer (e.mapSubgroup.symm (e.mapSubgroup B) : Set X) :=
    map_centralizer_le_centralizer_image _ (e.symm : X →* X)
  rw [OrderIso.symm_apply_apply] at h
  exact le_antisymm (map_centralizer_le_centralizer_image _ (e : X →* X))
    (e.mapSubgroup.symm_apply_le.1 h)

def FCSt (φ : F →* MulAut X) (A : Subgroup X) : Prop :=
  ∀ f, (φ f).mapSubgroup A = A

lemma fcTm (φ : F →* MulAut X) (f g : F) (A : Subgroup X) :
    (φ f).mapSubgroup ((φ g).mapSubgroup A) = (φ (f*g)).mapSubgroup A := by
  rw [map_mul, MulEquiv.mapSubgroup_apply, MulEquiv.mapSubgroup_apply, map_map]
  rfl

lemma fcGen (φ : F →* MulAut X) {B : Subgroup X} (h : FCMinNormal B)
    (irr : ∀ A : Subgroup X, A.Normal → FCSt φ A → A = ⊥ ∨ A = ⊤) :
    (⨆ i : F, (φ i).mapSubgroup B) = ⊤ := by
  have n : ∀ i : F, ((φ i).mapSubgroup B).Normal := fun i => (fcImg h _).1
  have s : FCSt φ (⨆ i : F, (φ i).mapSubgroup B) := fun f => by
    simp_rw [OrderIso.map_iSup, fcTm]
    exact (Equiv.mulLeft f).iSup_comp (g := fun i => (φ i).mapSubgroup B)
  exact (irr _ (iSup_normal _) s).resolve_left fun e => (fcImg h (φ 1)).2.1 (iSup_eq_bot.1 e 1)

lemma fcMeet (φ : F →* MulAut X) {K : Subgroup X} (s : FCSt φ K) (B : Subgroup X) :
    FCSt φ (⨅ i : F, K ⊔ centralizer ((φ i).mapSubgroup B : Set X)) := fun f => by
  simp_rw [OrderIso.map_iInf, SupHomClass.map_sup, s f, fcTr, fcTm]
  exact (Equiv.mulLeft f).iInf_comp
    (g := fun i => K ⊔ centralizer ((φ i).mapSubgroup B : Set X))

lemma fcSlice (U B : Subgroup X) :
    Nat.card ↥(U ⊓ B : Subgroup X) * U.relIndex B = Nat.card B := by
  have c := relIndex_mul_relIndex (⊥ : Subgroup X) (U ⊓ B) B bot_le inf_le_right
  rwa [relIndex_bot_left, relIndex_bot_left, inf_relIndex_right] at c

lemma fcJoin (U B : Subgroup X) [B.Normal] :
    Nat.card ↥(U ⊔ B : Subgroup X) = Nat.card B * B.relIndex U := by
  have c := relIndex_mul_relIndex (⊥ : Subgroup X) B (U ⊔ B) bot_le le_sup_right
  rwa [relIndex_bot_left, relIndex_bot_left, relIndex_sup_right, eq_comm] at c

lemma fcIdx (U B : Subgroup X) [B.Normal] :
    U.index = U.relIndex B * (U ⊔ B).index := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥U))
  have t := fcSlice B U
  rw [inf_comm] at t
  rw [card_mul_index, ← mul_assoc, ← t, mul_right_comm _ (B.relIndex U) (U.relIndex B), fcSlice,
    ← fcJoin, card_mul_index]

lemma fcImI (φ : F →* MulAut X) {K : Subgroup X} (s : FCSt φ K) (B : Subgroup X)
    (i : F) : K.relIndex ((φ i).mapSubgroup B) = K.relIndex B := by
  nth_rw 1 [← s i]
  exact relIndex_map_map_of_injective (f := (φ i : X →* X)) K B (φ i).injective

lemma fcChain (φ : F →* MulAut X) {B K : Subgroup X} (h : FCMinNormal B)
    (s : FCSt φ K) (irr : ∀ A : Subgroup X, A.Normal → FCSt φ A → A = ⊥ ∨ A = ⊤)
    (V : Subgroup X) (v : V = ⨅ j : F, K ⊔ centralizer ((φ j).mapSubgroup B : Set X))
    (A : Subgroup X) (n : A.Normal) :
    ∃ k : ℕ, Nat.card X = Nat.card A * Nat.card B ^ k ∧
      (V = K → (K ⊔ A).index = K.relIndex B ^ k) ∧
      (V = ⊤ → ∃ e : ℕ, (K ⊔ A).index = Nat.card B ^ e) := by
  induction A using WellFoundedGT.induction with
  | ind A ih =>
    by_cases atTop : A = ⊤
    · subst A
      exact ⟨0, by simp, by simp, fun _ => ⟨0, by simp⟩⟩
    obtain ⟨i, miss⟩ : ∃ i : F, ¬ (φ i).mapSubgroup B ≤ A := by
      by_contra! hle
      exact atTop (top_unique (fcGen φ h irr ▸ iSup_le hle))
    let D := (φ i).mapSubgroup B
    have d : FCMinNormal D := fcImg h _
    have nd := d.1
    have size : Nat.card D = Nat.card B := card_mapSubgroup B _
    obtain ⟨k, order, proj, subd⟩ := ih (A ⊔ D) (left_lt_sup.2 miss) inferInstance
    have step : (K ⊔ A).index = (K ⊔ A).relIndex D * (K ⊔ (A ⊔ D)).index := by
      rw [fcIdx (K ⊔ A) D, sup_assoc]
    refine ⟨k+1, ?_, fun eq => ?_, fun eq => ?_⟩
    · rw [order, fcJoin, ← inf_relIndex_right, disjoint_iff.1 (fcSep d n miss), relIndex_bot_left,
        size]
      ring
    · have : (K ⊔ A) ⊓ D = K ⊓ D := by
        refine le_antisymm (le_inf ((le_iInf fun j => ?_).trans (v.symm.trans eq).le) inf_le_right)
          (inf_le_inf_right _ le_sup_left)
        have hj := fcImg h (φ j)
        by_cases le : (φ j).mapSubgroup B ≤ D
        · rw [(d.2.2 _ hj.1 le).resolve_left hj.2.1]
          exact inf_le_left.trans (sup_le_sup_left (fcCen d n miss) _)
        · exact inf_le_right.trans ((fcCen hj nd le).trans le_sup_right)
      rw [step, ← inf_relIndex_right, this, inf_relIndex_right, fcImI φ s B i, proj eq, pow_succ']
    · have : ((K ⊔ A) ⊓ D).Normal := by
        rw [← normalizer_eq_top_iff, eq_top_iff, ← eq, v]
        exact (iInf_le _ i).trans (sup_le
          ((le_inf (le_sup_left.trans le_normalizer) le_normalizer_of_normal).trans
            inf_normalizer_le_normalizer_inf)
          ((centralizer_le fun _ h => h.2).trans (centralizer_le_normalizer _)))
      obtain ⟨e, he⟩ := subd eq
      rcases d.2.2 _ this inf_le_right with big | one
      · exact ⟨e+1, by rw [step, he, ← inf_relIndex_right, big, relIndex_bot_left, size, pow_succ']⟩
      · exact ⟨e, by rw [step, he, relIndex_eq_one.2 (inf_eq_right.1 one), one_mul]⟩

def fcAct (N M : Subgroup X) [N.Normal] : M →* MulAut N :=
  MulAut.conjNormal.comp M.subtype

lemma fcStI (A : Subgroup N) :
    FCSt (fcAct N M) A ↔ M ≤ normalizer (A.map N.subtype : Set X) := by
  have move (m : M) : (A.map N.subtype).map (MulAut.conj (m : X) : X →* X) =
      ((fcAct N M m).mapSubgroup A).map N.subtype := by
    rw [MulEquiv.mapSubgroup_apply, map_map, map_map]
    rfl
  exact ⟨fun s m hm => mem_normalizer_iff_map_conj_eq.2 (by rw [move ⟨m, hm⟩, s]),
    fun n m => map_subtype_inj.1 ((move m).symm.trans (mem_normalizer_iff_map_conj_eq.1 (n m.2)))⟩

lemma fcInvK : FCSt (fcAct N M) (M.subgroupOf N) := by
  rw [fcStI, subgroupOf_map_subtype]
  exact (le_inf le_normalizer le_normalizer_of_normal).trans inf_normalizer_le_normalizer_inf

lemma fcIrr
    (mn : ∀ L : Subgroup X, L.Normal → L ≤ N → L = ⊥ ∨ L = N) (full : M ⊔ N = ⊤)
    (A : Subgroup N) (n : A.Normal) (s : FCSt (fcAct N M) A) :
    A = ⊥ ∨ A = ⊤ := by
  have nn : N ≤ normalizer (A.map N.subtype : Set X) :=
    le_normalizer_iff.2 fun y hy _ ⟨x, hx, e⟩ => e ▸ ⟨_, n.conj_mem x hx ⟨y, hy⟩, rfl⟩
  have normal : (A.map N.subtype).Normal :=
    normalizer_eq_top_iff.1 (top_unique (full ▸ sup_le ((fcStI _).1 s) nn))
  exact (mn _ normal (map_subtype_le A)).imp
    (fun e => map_subtype_inj.1 (e.trans (Subgroup.map_bot _).symm))
    fun e => map_subtype_inj.1 (e.trans (N.range_subtype.symm.trans N.subtype.range_eq_map))

lemma fcMax (mx : IsCoatom M ∨ M = ⊤) (A : Subgroup N) (l : M.subgroupOf N ≤ A)
    (s : FCSt (fcAct N M) A) : A = M.subgroupOf N ∨ A = ⊤ := by
  by_cases le : A.map N.subtype ≤ M
  · exact .inl (le_antisymm (map_le_iff_le_comap.1 le) l)
  have full : M ⊔ A.map N.subtype = ⊤ :=
    mx.elim (fun h => h.lt_iff.1 (left_lt_sup.2 le)) fun h => by simp [h]
  refine .inr (map_subtype_inj.1 ?_)
  rw [← N.subtype.range_eq_map, N.range_subtype]
  refine le_antisymm (map_subtype_le A) fun x hx => ?_
  have mem : x ∈ ((M ⊔ A.map N.subtype : Subgroup X) : Set X) := full ▸ mem_top x
  rw [coe_mul_of_left_le_normalizer_right _ _ ((fcStI _).1 s)] at mem
  obtain ⟨m, hm, a, ha, rfl⟩ := Set.mem_mul.1 mem
  exact (A.map N.subtype).mul_mem
    ((subgroupOf_map_subtype M N ▸ map_mono l : M ⊓ N ≤ A.map N.subtype)
      ⟨hm, (N.mul_mem_cancel_right (map_subtype_le A ha)).1 hx⟩) ha

lemma fcLift {B : Subgroup N} (h : FCMinNormal B)
    (mn : ∀ L : Subgroup X, L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (full : M ⊔ N = ⊤) (mx : IsCoatom M ∨ M = ⊤) :
    ∃ k : ℕ, Nat.card N = Nat.card B ^ k ∧
      (M.index = (M.subgroupOf N).relIndex B ^ k ∨ ∃ e : ℕ, M.index = Nat.card B ^ e) := by
  have eq : (M.subgroupOf N).index = M.index := by
    rw [fcIdx M N, full, index_top, mul_one]
    rfl
  obtain ⟨k, size, low, high⟩ :=
    fcChain (fcAct N M) h fcInvK (fcIrr mn full) _ rfl ⊥ inferInstance
  simp only [card_bot, one_mul, sup_bot_eq, eq] at size low high
  exact ⟨k, size, (fcMax mx _ (le_iInf fun _ => le_sup_left) (fcMeet _ fcInvK B)).imp low high⟩

lemma fcFind [Nontrivial X] (ns : ¬ IsSimpleGroup X) :
    ∃ B : Subgroup X, FCMinNormal B ∧ B ≠ ⊤ := by
  have some : ∃ U : Subgroup X, U.Normal ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
    by_contra! h
    exact ns ⟨fun U n => or_iff_not_imp_left.mpr (h U n)⟩
  obtain ⟨B, hB, m⟩ := exists_minimal_of_wellFoundedLT _ some
  exact ⟨B, ⟨hB.1, hB.2.1, fun A n le => or_iff_not_imp_left.2 fun ne =>
    le_antisymm le (m ⟨n, ne, fun e => hB.2.2 (top_unique (e ▸ le))⟩ le)⟩, hB.2.2⟩

theorem OMA.solution : OMA.R_mo_206188_R3_H3_R1.H2 := by
  intro G _ _ N _ mn ns many
  have : Nontrivial N :=
    N.nontrivial_iff_ne_bot.2 fun e => by simp [Subgroup.card_eq_one.2 e] at many
  obtain ⟨B, h, proper⟩ := fcFind ns
  have b2 : 2 ≤ Nat.card B := B.one_lt_card_iff_ne_bot.2 h.2.1
  obtain ⟨k, size, _⟩ := fcLift h mn (M := ⊤) (top_sup_eq _) (.inr rfl)
  have hk : 2 ≤ k := by
    have small := (card_le_card_group B).lt_of_ne (mt (eq_top_of_card_eq B) proper)
    by_contra! e
    interval_cases k <;> simp only [pow_zero, pow_one] at size <;> omega
  have hb : 6 ≤ Nat.card B := by
    rw [size, Nat.primeFactors_pow _ (by omega)] at many
    by_contra! lt
    exact many.not_ge ((by decide +kernel : ∀ i : Fin 6, i.val.primeFactors.card ≤ 3) ⟨_, lt⟩)
  refine ⟨Nat.card B, k, hb, hk, size, fun M mx miss => ?_⟩
  obtain ⟨j, ord, indices⟩ :=
    fcLift h mn (codisjoint_iff.1 (mx.not_le_iff_codisjoint.1 miss)) (.inl mx)
  obtain rfl : j = k := Nat.pow_right_injective b2 (ord.symm.trans size)
  have hi := M.one_lt_index_of_ne_top mx.1
  rcases indices with eq | ⟨e, eq⟩ <;> rw [eq] at hi
  · exact .inl ⟨_, (one_lt_pow_iff (by omega)).1 hi, eq⟩
  · exact .inr ⟨e, Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hi), eq⟩

end
