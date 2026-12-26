import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1

private theorem degree_pow (n : ℕ) (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) (hp : IsPGroup 2 G)
    (ht : MulAction.IsPretransitive G (Fin n)) : ∃ k : ℕ, n = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let a : Fin n := ⟨0, hn⟩
  obtain ⟨k, hk⟩ := hp.card_orbit a
  rw [MulAction.orbit_eq_univ] at hk
  exact ⟨k, by simpa using hk⟩


private theorem commutator_le_coatom {Q : Type*} [Group Q] [Finite Q]
    (hp : IsPGroup 2 Q) {M : Subgroup Q} (hM : IsCoatom M) : commutator Q ≤ M := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent Q := hp.isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  let f := QuotientGroup.mk' M
  have hker : f.ker = M := QuotientGroup.ker_mk' M
  have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective M
  have : Nontrivial (Q ⧸ M) := by
    by_contra h
    have : Subsingleton (Q ⧸ M) := not_nontrivial_iff_subsingleton.mp h
    apply hM.1
    rw [← hker]
    exact MonoidHom.ker_eq_top_iff.mpr (by ext x; exact Subsingleton.elim _ _)
  have : IsSimpleGroup (Q ⧸ M) := by
    refine ⟨fun S _ => ?_⟩
    by_cases hS : S = ⊥
    · exact Or.inl hS
    · right
      apply Subgroup.comap_injective hsurj
      rw [Subgroup.comap_top]
      apply hM.2
      have hs := (Subgroup.comap_lt_comap_of_surjective hsurj).mpr (bot_lt_iff_ne_bot.mpr hS)
      simpa only [MonoidHom.comap_bot, hker] using hs
  have : Group.IsNilpotent (Q ⧸ M) := (hp.to_quotient M).isNilpotent
  exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance

private theorem index_comm_ge_four {Q : Type*} [Group Q] [Finite Q]
    (hp : IsPGroup 2 Q) (hc : commutator Q ≠ ⊥) :
    4 ≤ Nat.card (Q ⧸ commutator Q) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let C := commutator Q
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hp.to_quotient C)
  by_contra! h4
  have hk1 : k ≤ 1 := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide +kernel : 0 < 2) (show 2 ≤ k by omega)
    change 4 ≤ 2 ^ k at hle
    change Nat.card (Q ⧸ C) < 4 at h4
    omega
  have hcyc : IsCyclic (Q ⧸ C) := isCyclic_of_card_dvd_prime (p := 2) (hk ▸ pow_dvd_pow 2 hk1)
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective C a
  have hgen : Subgroup.zpowers g ⊔ C = ⊤ := by
    rw [← QuotientGroup.ker_mk' C, ← Subgroup.comap_map_eq,
      MonoidHom.map_zpowers, ha, Subgroup.comap_top]
  rcases eq_top_or_exists_le_coatom (Subgroup.zpowers g) with htop | ⟨M, hM, hle⟩
  · have : IsCyclic Q := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, htop⟩
    exact hc (commutator_eq_bot_iff Q |>.mpr inferInstance)
  · exact hM.1 (top_le_iff.mp (hgen ▸ sup_le hle (commutator_le_coatom hp hM)))

/-- Every finite normal generating set has more than one quarter of the given size. -/
private abbrev NormalGeneratorsAbove (X : Type*) [Group X] (bound : ℕ) : Prop :=
  ∀ T : Finset X, Subgroup.normalClosure (T : Set X) = ⊤ → bound < 4 * T.card

private noncomputable abbrev centralizerOrder {Q : Type*} [Group Q] (F : Subgroup Q) : ℕ :=
  Nat.card (Subgroup.centralizer (F : Set Q))

private noncomputable abbrev commutatorOrder {Q : Type*} [Group Q] (F : Subgroup Q) : ℕ :=
  Nat.card (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q)

/-- A normal subgroup and its two cardinality bounds for the given degree. -/
private abbrev HasWitness (Q : Type*) [Group Q] (n a b : ℕ) : Prop :=
  ∃ F : Subgroup Q, F.Normal ∧ centralizerOrder F ≤ 2 ^ (n / 4) ∧
    commutatorOrder F ^ a * centralizerOrder F ^ b ≤ 2 ^ (a * (n / 2))

private abbrev EightC2 := Multiplicative (ZMod 2)

private abbrev EightPoints := Fin 3 → EightC2

private abbrev eightSylow : Subgroup (Equiv.Perm EightPoints) :=
  (iteratedWreathToPermHom EightC2 3).range

/-- In degree 8 the stronger exceptional bound also gives the large excess bound. -/
private abbrev EightProperty (G : Type*) [Group G] : Prop :=
  NormalGeneratorsAbove G 8 →
    ∀ (N : Subgroup G) [N.Normal], commutator (G ⧸ N) ≠ ⊥ →
      8 < Nat.card (G ⧸ N) →
      (NormalGeneratorsAbove G 12 → HasWitness (G ⧸ N) 8 1 3) ∧
      (¬ NormalGeneratorsAbove G 12 → NormalGeneratorsAbove (G ⧸ N) 8 →
        HasWitness (G ⧸ N) 8 1 1)

/-- Degree 8, inside one explicit Sylow subgroup. -/
private abbrev EightModelCase : Prop :=
  ∀ K : Subgroup (IteratedWreathProduct EightC2 3),
    MulAction.IsPretransitive (K.map (iteratedWreathToPermHom EightC2 3)) EightPoints →
      EightProperty K

/-- Quotients above the small order cutoff at a specified degree. -/
private abbrev LargeQuotientCase (n : ℕ) : Prop :=
  ∀ G : Subgroup (Equiv.Perm (Fin n)),
    IsPGroup 2 G → MulAction.IsPretransitive G (Fin n) →
    NormalGeneratorsAbove G n →
    ∀ (N : Subgroup G) [N.Normal], commutator (G ⧸ N) ≠ ⊥ →
      2 ^ (n / 4 + 1) < Nat.card (G ⧸ N) →
      (¬ NormalGeneratorsAbove G (n + 4) → NormalGeneratorsAbove (G ⧸ N) n →
        HasWitness (G ⧸ N) n 1 1) ∧
      (NormalGeneratorsAbove G (n + 4) → HasWitness (G ⧸ N) n 4 5)





private theorem high_of_cube {Q : Type*} [Group Q]
    [Finite Q] (h : HasWitness Q 8 1 3) : HasWitness Q 8 4 5 := by
  obtain ⟨F, hF, hC, hB⟩ := h
  refine ⟨F, hF, hC, ?_⟩
  have hc : 0 < centralizerOrder F := Nat.card_pos
  have hB' : commutatorOrder F * centralizerOrder F ^ 3 ≤ 16 := by
    simpa [HasWitness] using hB
  calc
    commutatorOrder F ^ 4 * centralizerOrder F ^ 5
      ≤ commutatorOrder F ^ 4 * centralizerOrder F ^ 12 := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide +kernel))
    _ = (commutatorOrder F * centralizerOrder F ^ 3) ^ 4 := by rw [mul_pow, ← pow_mul]
    _ ≤ 16 ^ 4 := Nat.pow_le_pow_left hB' 4
    _ = _ := rfl

private theorem center_index_ge_four {Q : Type*} [Group Q] [Finite Q]
    (hp : IsPGroup 2 Q) (hc : commutator Q ≠ ⊥) :
    4 ≤ Nat.card (Q ⧸ Subgroup.center Q) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Z := Subgroup.center Q
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hp.to_quotient Z)
  have hk2 : 2 ≤ k := by
    by_contra! h
    have hd : Nat.card (Q ⧸ Z) ∣ 2 := hk ▸ (pow_dvd_pow 2 (by omega : k ≤ 1))
    have : IsCyclic (Q ⧸ Subgroup.center Q) := isCyclic_of_card_dvd_prime (p := 2) hd
    exact hc ((commutator_eq_bot_iff Q).mpr (isMulCommutative_of_isCyclic_quotient_center_self Q))
  exact hk ▸ Nat.pow_le_pow_right (by decide +kernel : 0 < 2) hk2

private theorem top_orders_le {Q : Type*} [Group Q] [Finite Q] (hp : IsPGroup 2 Q)
    (hc : commutator Q ≠ ⊥) (b : ℕ) (hQ : Nat.card Q ≤ 4 * b) :
    centralizerOrder (⊤ : Subgroup Q) ≤ b ∧ commutatorOrder (⊤ : Subgroup Q) ≤ b := by
  simp only [centralizerOrder, Subgroup.coe_top, Subgroup.centralizer_univ]
  change Nat.card (Subgroup.center Q) ≤ b ∧ Nat.card (commutator Q) ≤ b
  have hBound (S : Subgroup Q) (hS : 4 ≤ S.index) : Nat.card S ≤ b := by
    have hmul := Nat.mul_le_mul_left (Nat.card S) hS
    rw [S.card_mul_index] at hmul
    omega
  exact ⟨hBound _ (center_index_ge_four hp hc), hBound _ (index_comm_ge_four hp hc)⟩

private theorem witness_of_top_orders {Q : Type*} [Group Q] (n a e b : ℕ)
    (hC : centralizerOrder (⊤ : Subgroup Q) ≤ b)
    (hD : commutatorOrder (⊤ : Subgroup Q) ≤ b)
    (hb : b ≤ 2 ^ (n / 4)) (hpow : b ^ a * b ^ e ≤ 2 ^ (a * (n / 2))) :
    HasWitness Q n a e := by
  refine ⟨⊤, inferInstance, hC.trans hb, ?_⟩
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hD a) (Nat.pow_le_pow_left hC e)).trans hpow

private theorem two_generators_of_small_nonabelian {Q : Type*} [Group Q] [Finite Q]
    (hp : IsPGroup 2 Q) (hc : commutator Q ≠ ⊥) (hQ : Nat.card Q ≤ 8) :
    ∃ T : Finset Q, Subgroup.normalClosure (T : Set Q) = ⊤ ∧ T.card ≤ 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ : ∃ x : Q, x ^ 2 ≠ 1 := by
    by_contra! hall
    have hi (g : Q) : g⁻¹ = g := by
      exact inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hall g)
    exact hc ((commutator_eq_bot_iff Q).mpr ⟨⟨fun a b => by
      simpa only [hi] using mul_inv_rev a b⟩⟩)
  let K := Subgroup.zpowers x
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hp.to_subgroup K)
  have h4 : 4 ≤ Nat.card K := by
    have hk2 : 2 ≤ k := by
      by_contra! h
      apply hx
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [← Nat.card_zpowers, show Subgroup.zpowers x = K from rfl, hk]
      exact pow_dvd_pow 2 (show k ≤ 1 by omega)
    exact hk ▸ Nat.pow_le_pow_right (by decide +kernel : 0 < 2) hk2
  by_cases htop : K = ⊤
  · refine ⟨{x}, ?_, by simp⟩
    apply top_unique
    rw [← htop, Subgroup.zpowers_le]
    exact Subgroup.subset_normalClosure (by simp)
  · obtain ⟨y, _, hy⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr htop)
    let T : Finset Q := {x, y}
    let L := Subgroup.normalClosure (T : Set Q)
    have hKL : K ≤ L := Subgroup.zpowers_le.mpr (Subgroup.subset_normalClosure (by simp [T]))
    have hyL : y ∈ L := Subgroup.subset_normalClosure (by simp [T])
    have hlt : Nat.card K < Nat.card L := by
      let _ : Fintype K := Fintype.ofFinite K
      let _ : Fintype L := Fintype.ofFinite L
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      apply Fintype.card_lt_of_injective_not_surjective (Subgroup.inclusion hKL)
        (Subgroup.inclusion_injective hKL)
      intro hs
      obtain ⟨z, hz⟩ := hs ⟨y, hyL⟩
      have heq : z.val = y := congrArg Subtype.val hz
      exact hy (heq ▸ z.property)
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hp.to_subgroup L)
    have hm3 : 3 ≤ m := by
      by_contra! h
      have hle := Nat.pow_le_pow_right (by decide +kernel : 0 < 2) (show m ≤ 2 by omega)
      change 2 ^ m ≤ 4 at hle
      omega
    have h8 : 8 ≤ Nat.card L := hm ▸ Nat.pow_le_pow_right (by decide +kernel : 0 < 2) hm3
    have htopL : L = ⊤ := L.eq_top_of_le_card (by
      have := L.card_le_card_group
      omega)
    exact ⟨T, htopL, Finset.card_le_two⟩

private theorem card_perm_four_group (G : Subgroup (Equiv.Perm (Fin 4)))
    (hp : IsPGroup 2 G) : Nat.card G ≤ 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hp
  have hd : 2 ^ k ∣ 24 := by
    rw [← hk]
    exact (show Nat.card (Equiv.Perm (Fin 4)) = 24 from
      (Nat.card_perm.trans (by rw [Nat.card_fin]; rfl))) ▸ G.card_subgroup_dvd_card
  have hk3 : k ≤ 3 := by
    by_contra! h
    exact (by decide +kernel : ¬ 16 ∣ 24) ((pow_dvd_pow 2 (by omega : 4 ≤ k)).trans hd)
  exact hk ▸ Nat.pow_le_pow_right (by decide +kernel : 0 < 2) hk3

private theorem degree_choices (n : ℕ) (hmin : 4 ≤ n) (hmax : n ≤ 32)
    (G : Subgroup (Equiv.Perm (Fin n))) (hp : IsPGroup 2 G)
    (ht : MulAction.IsPretransitive G (Fin n)) :
    n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 := by
  obtain ⟨k, hk⟩ := degree_pow n (by omega) G hp ht
  have hk5 : k ≤ 5 := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide +kernel : 0 < 2) (show 6 ≤ k by omega)
    change 64 ≤ 2 ^ k at hle
    omega
  interval_cases k <;> norm_num at hk <;> omega

private theorem not_above_of_generators {X : Type*} [Group X] {b : ℕ}
    (h : ∃ T : Finset X, Subgroup.normalClosure (T : Set X) = ⊤ ∧ 4 * T.card ≤ b) :
    ¬ NormalGeneratorsAbove X b := by
  rintro hAll
  obtain ⟨T, hT, hb⟩ := h
  exact (Nat.not_lt_of_ge hb) (hAll T hT)

private theorem above_map {A B : Type*} [Group A] [Group B]
    (f : A ≃* B) {b : ℕ} (h : NormalGeneratorsAbove A b) :
    NormalGeneratorsAbove B b := by
  intro T hT
  let S := T.map f.symm.toEquiv.toEmbedding
  have hS : Subgroup.normalClosure (S : Set A) = ⊤ := by
    change Subgroup.normalClosure (↑(T.map f.symm.toEquiv.toEmbedding) : Set A) = ⊤
    rw [Finset.coe_map]
    change Subgroup.normalClosure (f.symm.toMonoidHom '' (T : Set B)) = ⊤
    rw [← Subgroup.map_normalClosure _ f.symm.toMonoidHom f.symm.surjective,
      hT, Subgroup.map_top_of_surjective _ f.symm.surjective]
  simpa only [S, Finset.card_map] using h S hS

private theorem above_congr {X Y : Type*} [Group X] [Group Y]
    (e : X ≃* Y) (b : ℕ) :
    NormalGeneratorsAbove X b ↔ NormalGeneratorsAbove Y b :=
  ⟨above_map e, above_map e.symm⟩

private theorem witness_map {X Y : Type*} [Group X] [Group Y]
    (e : X ≃* Y) {n a b : ℕ} (h : HasWitness X n a b) :
    HasWitness Y n a b := by
  obtain ⟨F, hF, hC, hD⟩ := h
  let J := F.map e.toMonoidHom
  have hc : (Subgroup.centralizer (F : Set X)).map e.toMonoidHom =
      Subgroup.centralizer (J : Set Y) := by
    ext y
    constructor
    · intro hy
      change y ∈ Subgroup.centralizer (e.toMonoidHom '' (F : Set X))
      exact Subgroup.map_centralizer_le_centralizer_image _ e.toMonoidHom hy
    · intro hy
      refine ⟨e.symm y, Subgroup.mem_centralizer_iff.mpr ?_, e.apply_symm_apply y⟩
      intro x hx
      have hxy := Subgroup.mem_centralizer_iff.mp hy (e x) ⟨x, hx, rfl⟩
      apply e.injective
      simpa only [map_mul, e.apply_symm_apply] using hxy
  have hcent : centralizerOrder F = centralizerOrder J := by
    unfold centralizerOrder
    rw [← hc, Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective]
  have hcomm : commutatorOrder F = commutatorOrder J := by
    unfold commutatorOrder
    have hm : (⁅F, (⊤ : Subgroup X)⁆ : Subgroup X).map e.toMonoidHom =
        (⁅J, (⊤ : Subgroup Y)⁆ : Subgroup Y) := by
      rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ e.surjective]
    rw [← hm, Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective]
  exact ⟨J, hF.map _ e.surjective, hcent ▸ hC, hcent ▸ hcomm ▸ hD⟩

private theorem eight_transport {X Y : Type*} [Group X] [Group Y]
    (e : X ≃* Y) (h : EightProperty Y) : EightProperty X := by
  intro hX N hN hna hQ
  let M := N.map e.toMonoidHom
  have : M.Normal := hN.map _ e.surjective
  let q := QuotientGroup.congr N M e rfl
  have hna' : commutator (Y ⧸ M) ≠ ⊥ := by
    intro hbot
    have hb := (commutator_eq_bot_iff (Y ⧸ M)).mp hbot
    exact hna ((commutator_eq_bot_iff (X ⧸ N)).mpr ⟨⟨fun x y =>
      q.injective (by simp only [map_mul, hb.is_comm.comm (q x) (q y)])⟩⟩)
  have hQ' : 8 < Nat.card (Y ⧸ M) := Nat.card_congr q.toEquiv ▸ hQ
  obtain ⟨hA, hB⟩ := h ((above_congr e 8).mp hX) M hna' hQ'
  exact ⟨fun ha => witness_map q.symm (hA ((above_congr e 12).mp ha)),
    fun hb hd => witness_map q.symm (hB (fun hy => hb ((above_congr e 12).mpr hy))
      ((above_congr q 8).mp hd))⟩

private theorem relabel_transitive {α β : Type*} (e : α ≃ β)
    (G : Subgroup (Equiv.Perm α)) (h : MulAction.IsPretransitive G α) :
    MulAction.IsPretransitive (G.map e.permCongrHom.toMonoidHom) β := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨⟨g, hg⟩, hxy⟩ := h.exists_smul_eq (e.symm x) (e.symm y)
  refine ⟨⟨e.permCongrHom g, ⟨g, hg, rfl⟩⟩, ?_⟩
  change e (g (e.symm x)) = y
  change g (e.symm x) = e.symm y at hxy
  rw [hxy, e.apply_symm_apply]

private theorem eight_of_model (hEight : EightModelCase) (G : Subgroup (Equiv.Perm (Fin 8)))
    (hp : IsPGroup 2 G) (ht : MulAction.IsPretransitive G (Fin 8)) : EightProperty G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card EightPoints = 8 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_congr (Multiplicative.toAdd : EightC2 ≃ ZMod 2)]
    simp
  let e : Fin 8 ≃ EightPoints :=
    (Finite.equivFinOfCardEq hcard).symm
  let A := G.map e.permCongrHom.toMonoidHom
  have hpA : IsPGroup 2 A := hp.map _
  obtain ⟨S, hAS⟩ := hpA.exists_le_sylow
  let P : Sylow 2 (Equiv.Perm EightPoints) := Sylow.ofCard eightSylow (by
    rw [eightSylow, Nat.card_congr
      (MonoidHom.ofInjective (iteratedWreathToPermHomInj EightC2 3)).symm.toEquiv,
      IteratedWreathProduct.card, Nat.card_perm, hcard,
      Nat.card_congr (Multiplicative.toAdd : EightC2 ≃ ZMod 2), Nat.card_zmod]
    change _ = 2 ^ (Nat.factorial (2 ^ 3)).factorization 2
    rw [← Nat.multiplicity_eq_factorization Nat.prime_two (Nat.factorial_ne_zero _),
      Nat.Prime.multiplicity_factorial_pow Nat.prime_two])
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm EightPoints) S P
  let B := A.map (MulAut.conj g).toMonoidHom
  have hBP : B ≤ eightSylow := by
    change A.map (MulAut.conj g).toMonoidHom ≤ (P : Subgroup (Equiv.Perm EightPoints))
    rw [← hg]
    exact Subgroup.map_mono hAS
  have hB : MulAction.IsPretransitive B EightPoints := by
    have htA := relabel_transitive e G ht
    refine ⟨fun x y => ?_⟩
    obtain ⟨⟨u, hu⟩, huv⟩ := htA.exists_smul_eq (g⁻¹ x) (g⁻¹ y)
    refine ⟨⟨MulAut.conj g u, ⟨u, hu, rfl⟩⟩, ?_⟩
    change (MulAut.conj g u) x = y
    rw [MulAut.conj_apply]
    change g (u (g⁻¹ x)) = y
    change u (g⁻¹ x) = g⁻¹ y at huv
    rw [huv]
    exact g.apply_symm_apply y
  let f := iteratedWreathToPermHom EightC2 3
  let K := B.comap f
  have hKB : K.map f = B := Subgroup.map_comap_eq_self hBP
  have hK : MulAction.IsPretransitive (K.map f) EightPoints := hKB.symm ▸ hB
  let gk : K ≃* B := (K.equivMapOfInjective f (iteratedWreathToPermHomInj EightC2 3)).trans
    (MulEquiv.subgroupCongr hKB)
  exact eight_transport ((e.permCongrHom.subgroupMap G).trans
    (((MulAut.conj g).subgroupMap A).trans gk.symm)) (hEight K hK)

/-- Above degree 32 the permutation group has a small normal generating set. -/
def H1 : Prop :=
  ∀ n : ℕ, 32 < n → ∀ G : Subgroup (Equiv.Perm (Fin n)),
    IsPGroup 2 G → MulAction.IsPretransitive G (Fin n) →
      ∃ T : Finset G, Subgroup.normalClosure (T : Set G) = ⊤ ∧ 4 * T.card ≤ n

/-- The degree-eight cases inside the explicit Sylow subgroup, with quotient order greater than 8. -/
def H2 : Prop := EightModelCase

/-- The degree-sixteen cases with quotient order greater than 32. -/
def H3 : Prop := LargeQuotientCase 16

/-- The degree-thirty-two cases with quotient order greater than 512. -/
def H4 : Prop := LargeQuotientCase 32

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1.H4 := by
  intro hCut hEight hSixteen hThirtyTwo n hn G hp ht hG N hN hna
  have hmax : n ≤ 32 := by
    by_contra! h
    exact not_above_of_generators (hCut n h G hp ht) hG
  have hq := hp.to_quotient N
  have hLow : (∃ T : Finset G, Subgroup.normalClosure (T : Set G) = ⊤ ∧
      4 * T.card ≤ n + 4) → ¬ NormalGeneratorsAbove G (n + 4) :=
    not_above_of_generators
  rcases degree_choices n hn hmax G hp ht with rfl | rfl | rfl | rfl
  · have hG8 := card_perm_four_group G hp
    have hQ8 : Nat.card (G ⧸ N) ≤ 8 :=
      (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective N)).trans hG8
    have hGN : commutator G ≠ ⊥ := by
      intro h
      have : IsMulCommutative G := (commutator_eq_bot_iff G).mp h
      exact hna ((commutator_eq_bot_iff (G ⧸ N)).mpr
        (Function.Surjective.mul_comm (f := (QuotientGroup.mk' N).toMulHom)
          (QuotientGroup.mk'_surjective N) inferInstance))
    obtain ⟨T, hT, hTc⟩ := two_generators_of_small_nonabelian hp hGN hG8
    obtain ⟨hc, hd⟩ := top_orders_le hq hna 2 hQ8
    refine ⟨fun hh _ => by omega, fun _ _ => ?_, fun he => ?_⟩
    · simpa only [HasWitness, pow_one] using
        witness_of_top_orders 4 1 1 2 hc hd (by decide +kernel) (by decide +kernel)
    · exact False.elim (by have := he T hT; omega)
  · have hw : (NormalGeneratorsAbove G 12 → HasWitness (G ⧸ N) 8 1 3) ∧
        (¬ NormalGeneratorsAbove G 12 → NormalGeneratorsAbove (G ⧸ N) 8 →
          HasWitness (G ⧸ N) 8 1 1) := by
      by_cases hQ : 8 < Nat.card (G ⧸ N)
      · exact eight_of_model hEight G hp ht hG N hna hQ
      · obtain ⟨hc, hd⟩ := top_orders_le hq hna 2 (by omega)
        exact ⟨fun _ => witness_of_top_orders 8 1 3 2 hc hd (by decide +kernel) (by decide +kernel),
          fun _ _ => witness_of_top_orders 8 1 1 2 hc hd (by decide +kernel) (by decide +kernel)⟩
    refine ⟨fun _ h => ?_, fun h hk => ?_, fun h => ?_⟩
    · simpa only [HasWitness, pow_one] using hw.1 h
    · simpa only [HasWitness, pow_one] using hw.2 (hLow h) hk
    · exact high_of_cube (hw.1 h)
  · have hw : (¬ NormalGeneratorsAbove G 20 → NormalGeneratorsAbove (G ⧸ N) 16 →
          HasWitness (G ⧸ N) 16 1 1) ∧
        (NormalGeneratorsAbove G 20 → HasWitness (G ⧸ N) 16 4 5) := by
      by_cases hQ : 32 < Nat.card (G ⧸ N)
      · exact hSixteen G hp ht hG N hna hQ
      · obtain ⟨hc, hd⟩ := top_orders_le hq hna 8 (by omega)
        exact ⟨fun _ _ => witness_of_top_orders 16 1 1 8 hc hd (by decide +kernel) (by decide +kernel),
          fun _ => witness_of_top_orders 16 4 5 8 hc hd (by decide +kernel) (by decide +kernel)⟩
    refine ⟨fun hh _ => by omega, fun h hk => ?_, fun h => hw.2 h⟩
    simpa only [HasWitness, pow_one] using hw.1 (hLow h) hk
  · have hw : (¬ NormalGeneratorsAbove G 36 → NormalGeneratorsAbove (G ⧸ N) 32 →
          HasWitness (G ⧸ N) 32 1 1) ∧
        (NormalGeneratorsAbove G 36 → HasWitness (G ⧸ N) 32 4 5) := by
      by_cases hQ : 512 < Nat.card (G ⧸ N)
      · exact hThirtyTwo G hp ht hG N hna hQ
      · obtain ⟨hc, hd⟩ := top_orders_le hq hna 128 (by omega)
        exact ⟨fun _ _ => witness_of_top_orders 32 1 1 128 hc hd (by decide +kernel) (by decide +kernel),
          fun _ => witness_of_top_orders 32 4 5 128 hc hd (by decide +kernel) (by decide +kernel)⟩
    refine ⟨fun hh _ => by omega, fun h hk => ?_, fun h => hw.2 h⟩
    simpa only [HasWitness, pow_one] using hw.1 (hLow h) hk

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1
