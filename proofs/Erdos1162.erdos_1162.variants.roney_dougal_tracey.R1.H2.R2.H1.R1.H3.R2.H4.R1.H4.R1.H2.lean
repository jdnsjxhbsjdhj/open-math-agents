import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1
import Mathlib

/-! Proof of the degree-8 model case (EightModelCase) for Roney-Dougal and Tracey Theorem 5.7. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H2

/- Part 1: Pure 2-group lemmas -/

private abbrev NormalGeneratorsAbove (X : Type*) [Group X] (bound : ℕ) : Prop :=
  ∀ T : Finset X, Subgroup.normalClosure (T : Set X) = ⊤ → bound < 4 * T.card

private noncomputable abbrev centralizerOrder {Q : Type*} [Group Q] (F : Subgroup Q) : ℕ :=
  Nat.card (Subgroup.centralizer (F : Set Q))

private noncomputable abbrev commutatorOrder {Q : Type*} [Group Q] (F : Subgroup Q) : ℕ :=
  Nat.card (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q)

private abbrev HasWitness (Q : Type*) [Group Q] (n a b : ℕ) : Prop :=
  ∃ F : Subgroup Q, F.Normal ∧ centralizerOrder F ≤ 2 ^ (n / 4) ∧
    commutatorOrder F ^ a * centralizerOrder F ^ b ≤ 2 ^ (a * (n / 2))

private abbrev EightC2 := Multiplicative (ZMod 2)
private abbrev EightPoints := Fin 3 → EightC2

private abbrev EightProperty (G : Type*) [Group G] : Prop :=
  NormalGeneratorsAbove G 8 →
    ∀ (N : Subgroup G) [N.Normal], commutator (G ⧸ N) ≠ ⊥ →
      8 < Nat.card (G ⧸ N) →
      (NormalGeneratorsAbove G 12 → HasWitness (G ⧸ N) 8 1 3) ∧
      (¬ NormalGeneratorsAbove G 12 → NormalGeneratorsAbove (G ⧸ N) 8 →
        HasWitness (G ⧸ N) 8 1 1)

private abbrev EightModelCase : Prop :=
  ∀ K : Subgroup (IteratedWreathProduct EightC2 3),
    MulAction.IsPretransitive (K.map (iteratedWreathToPermHom EightC2 3)) EightPoints →
      EightProperty K

private lemma mk'_eq_one_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (x : G) :
    QuotientGroup.mk' N x = 1 ↔ x ∈ N := by
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']

private def ab2Kill (G : Type*) [Group G] : Subgroup G :=
  Subgroup.closure ({g : G | ∃ x : G, g = x * x} ∪ {g : G | ∃ x y : G, g = x * y * x⁻¹ * y⁻¹})

private lemma mul_self_mem_ab2Kill {G : Type*} [Group G] (x : G) :
    x * x ∈ ab2Kill G :=
  Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)

private lemma comm_mem_ab2Kill {G : Type*} [Group G] (x y : G) :
    x * y * x⁻¹ * y⁻¹ ∈ ab2Kill G :=
  Subgroup.subset_closure (Or.inr ⟨x, y, rfl⟩)

private lemma commutator_le_ab2Kill (G : Type*) [Group G] :
    commutator G ≤ ab2Kill G := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x, y, rfl⟩
  exact comm_mem_ab2Kill x y

private instance ab2Kill_normal (G : Type*) [Group G] : (ab2Kill G).Normal := by
  refine ⟨fun g hg x => ?_⟩
  induction hg using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · have : x * (a * a) * x⁻¹ = (x * a * x⁻¹) * (x * a * x⁻¹) := by group
      rw [this]
      exact mul_self_mem_ab2Kill _
    · have : x * (a * b * a⁻¹ * b⁻¹) * x⁻¹ =
          (x * a * x⁻¹) * (x * b * x⁻¹) * (x * a * x⁻¹)⁻¹ * (x * b * x⁻¹)⁻¹ := by group
      rw [this]
      exact comm_mem_ab2Kill _ _
  | one => simp
  | mul a b _ _ ha hb =>
    have : x * (a * b) * x⁻¹ = (x * a * x⁻¹) * (x * b * x⁻¹) := by group
    rw [this]
    exact (ab2Kill G).mul_mem ha hb
  | inv a _ ha =>
    have : x * a⁻¹ * x⁻¹ = (x * a * x⁻¹)⁻¹ := by group
    rw [this]
    exact (ab2Kill G).inv_mem ha

private lemma c2_eq_cases (q : EightC2) : q = 1 ∨ q = Multiplicative.ofAdd (1 : ZMod 2) := by
  generalize hz : Multiplicative.toAdd q = z
  fin_cases z
  · left
    exact Multiplicative.toAdd.injective (hz.trans rfl)
  · right
    exact Multiplicative.toAdd.injective (hz.trans rfl)

private lemma eightC2_mul_self (a : EightC2) : a * a = 1 := by
  rcases c2_eq_cases a with rfl | rfl <;> decide

private lemma ab2Kill_le_ker_zmod2 {G : Type*} [Group G] (φ : G →* EightC2) :
    ab2Kill G ≤ φ.ker := by
  rw [ab2Kill, Subgroup.closure_le]
  rintro _ (⟨x, rfl⟩ | ⟨x, y, rfl⟩)
  · simp [MonoidHom.mem_ker, map_mul, eightC2_mul_self]
  · simp [MonoidHom.mem_ker, map_mul, map_inv, mul_assoc]

private lemma exists_zmod2_hom_of_index_two {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (hK : K.index = 2) :
    ∃ φ : G →* EightC2, Function.Surjective φ ∧ φ.ker = K := by
  classical
  have : K.Normal := Subgroup.normal_of_index_eq_two hK
  have hcard : Nat.card (G ⧸ K) = 2 := hK
  have hnt : Nontrivial (G ⧸ K) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q₀, hq₀1⟩ := exists_ne (1 : G ⧸ K)
  have hq_cases : ∀ q : G ⧸ K, q = 1 ∨ q = q₀ := by
    let _ : Fintype (G ⧸ K) := Fintype.ofFinite _
    let S : Finset (G ⧸ K) := {1, q₀}
    have hSc : S.card = 2 := by simp [S, Finset.card_insert_of_notMem, hq₀1.symm]
    have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by
      rw [hSc, ← Nat.card_eq_fintype_card, hcard])
    intro q
    have : q ∈ S := hSu ▸ Finset.mem_univ q
    simpa [S] using this
  have hq₀sq : q₀ * q₀ = 1 := by
    rcases hq_cases (q₀ * q₀) with h1 | h2
    · exact h1
    · exfalso
      have h3 : q₀⁻¹ * (q₀ * q₀) = q₀⁻¹ * q₀ := congrArg (q₀⁻¹ * ·) h2
      simp only [inv_mul_cancel_left, inv_mul_cancel] at h3
      exact hq₀1 h3
  let gen : EightC2 := Multiplicative.ofAdd (1 : ZMod 2)
  let φ : G →* EightC2 :=
    { toFun := fun g => if g ∈ K then 1 else gen
      map_one' := by simp [K.one_mem]
      map_mul' := fun a b => by
        by_cases ha : a ∈ K <;> by_cases hb : b ∈ K
        · simp [ha, hb, K.mul_mem ha hb]
        · have hab : a * b ∉ K := fun h => hb (by simpa using K.mul_mem (K.inv_mem ha) h)
          simp [ha, hb, hab]
        · have hab : a * b ∉ K := fun h => ha (by simpa using K.mul_mem h (K.inv_mem hb))
          simp [ha, hb, hab]
        · have hqa : QuotientGroup.mk' K a = q₀ :=
            (hq_cases _).resolve_left (fun h => ha ((mk'_eq_one_iff K a).mp h))
          have hqb : QuotientGroup.mk' K b = q₀ :=
            (hq_cases _).resolve_left (fun h => hb ((mk'_eq_one_iff K b).mp h))
          have hab : a * b ∈ K :=
            (mk'_eq_one_iff K (a * b)).mp (by rw [map_mul, hqa, hqb, hq₀sq])
          simp [ha, hb, hab, eightC2_mul_self] }
  refine ⟨φ, ?_, ?_⟩
  · intro y
    rcases c2_eq_cases y with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective K q₀
      have hgK : g ∉ K := fun h => hq₀1 (hg ▸ (mk'_eq_one_iff K g).mpr h)
      exact ⟨g, by simp [φ, hgK, gen]⟩
  · ext x
    have hgen1 : gen ≠ 1 := fun h =>
      (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd h)
    simp [φ, MonoidHom.mem_ker, hgen1]

private lemma coatom_index_eq_two {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) {M : Subgroup G} (hM : IsCoatom M) :
    M.index = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent G := hp.isNilpotent
  have : M.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have hq : IsPGroup 2 (G ⧸ M) := hp.to_quotient M
  have hnt : Nontrivial (G ⧸ M) := by
    by_contra h
    have : Subsingleton (G ⧸ M) := not_nontrivial_iff_subsingleton.mp h
    apply hM.1
    rw [← QuotientGroup.ker_mk' M]
    exact MonoidHom.ker_eq_top_iff.mpr (by ext x; exact Subsingleton.elim _ _)
  have hsimp : ∀ S : Subgroup (G ⧸ M), S.Normal → S = ⊥ ∨ S = ⊤ := by
    intro S _
    by_cases hS : S = ⊥
    · exact Or.inl hS
    · right
      apply Subgroup.comap_injective (QuotientGroup.mk'_surjective M)
      rw [Subgroup.comap_top]
      apply hM.2
      have hs := (Subgroup.comap_lt_comap_of_surjective (QuotientGroup.mk'_surjective M)).mpr
        (bot_lt_iff_ne_bot.mpr hS)
      simpa only [MonoidHom.comap_bot, QuotientGroup.ker_mk'] using hs
  have hZnt : Nontrivial (Subgroup.center (G ⧸ M)) := hq.center_nontrivial
  have hZtop : Subgroup.center (G ⧸ M) = ⊤ := by
    rcases hsimp (Subgroup.center (G ⧸ M)) inferInstance with hbot | htop
    · exfalso
      obtain ⟨⟨z, hz⟩, hz1⟩ := exists_ne (1 : Subgroup.center (G ⧸ M))
      have : z ∈ (⊥ : Subgroup (G ⧸ M)) := hbot ▸ hz
      exact hz1 (Subtype.ext (Subgroup.mem_bot.mp this))
    · exact htop
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hq
  have hk1 : k = 1 := by
    by_contra hne
    have hge1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk
      exact absurd (Finite.card_le_one_iff_subsingleton.mp hk.le) (not_subsingleton_iff_nontrivial.mpr hnt)
    have hge2 : 2 ≤ k := by omega
    obtain ⟨x, hx1⟩ := exists_ne (1 : G ⧸ M)
    obtain ⟨r, hr⟩ := hq x
    have hord_dvd : orderOf x ∣ 2 ^ r := orderOf_dvd_of_pow_eq_one hr
    obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
    have he1 : 1 ≤ e := by
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero] at he
      exact hx1 (orderOf_eq_one_iff.mp he)
    let w : G ⧸ M := x ^ (2 ^ (e - 1))
    have hw_ord : orderOf w = 2 := by
      dsimp only [w]
      rw [orderOf_pow' _ (by positivity), he]
      have hsub : 2 ^ e = 2 ^ (e - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel he1]
      rw [hsub, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by positivity)]
    let S : Subgroup (G ⧸ M) := Subgroup.zpowers w
    have hSnorm : S.Normal := by
      refine ⟨fun s hs g => ?_⟩
      have hsc : s ∈ Subgroup.center (G ⧸ M) := hZtop ▸ trivial
      rw [Subgroup.mem_center_iff.mp hsc g, mul_inv_cancel_right]
      exact hs
    have hScard : Nat.card S = 2 := by rw [Nat.card_zpowers, hw_ord]
    rcases hsimp S hSnorm with hbot | htop
    · rw [hbot, Subgroup.card_bot] at hScard; omega
    · rw [htop, Subgroup.card_top, hk] at hScard
      have : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hge2
      omega
  change Nat.card (G ⧸ M) = 2
  rw [hk, hk1, pow_one]

private lemma ab2Kill_le_coatom {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) {M : Subgroup G} (hM : IsCoatom M) :
    ab2Kill G ≤ M := by
  obtain ⟨φ, _, hker⟩ := exists_zmod2_hom_of_index_two M (coatom_index_eq_two hp hM)
  exact hker ▸ ab2Kill_le_ker_zmod2 φ

private lemma exists_closure_card_le_of_ab2 {Q : Type*} [Group Q] [Finite Q]
    (hab : ∀ x : Q, x * x = 1) (hcomm : ∀ x y : Q, x * y = y * x) :
    ∀ r : ℕ, Nat.card Q ≤ 2 ^ r →
      ∃ T : Finset Q, T.card ≤ r ∧ Subgroup.closure (T : Set Q) = ⊤ := by
  classical
  intro r
  induction r generalizing Q with
  | zero =>
    intro hcard
    have hsub : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp (by simpa using hcard)
    refine ⟨∅, by simp, ?_⟩
    ext x; simp [Subsingleton.elim x 1]
  | succ r ih =>
    intro hcard
    by_cases hsub : Subsingleton Q
    · refine ⟨∅, by simp, ?_⟩
      ext x; simp [Subsingleton.elim x 1]
    · have hnt : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨x, hx1⟩ := exists_ne (1 : Q)
      let X : Subgroup Q := Subgroup.zpowers x
      have : X.Normal := ⟨fun s hs g => by rw [hcomm g s, mul_inv_cancel_right]; exact hs⟩
      have hxord : orderOf x = 2 := by
        have h2 : x ^ 2 = 1 := by simpa [pow_two] using hab x
        have hd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one h2
        rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2'
        · exact absurd (orderOf_eq_one_iff.mp h1) hx1
        · exact h2'
      have hXcard : Nat.card X = 2 := by rw [Nat.card_zpowers, hxord]
      have hQcard : Nat.card (Q ⧸ X) ≤ 2 ^ r := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup X
        rw [hXcard] at hlag
        rw [pow_succ] at hcard
        omega
      have habQ : ∀ q : Q ⧸ X, q * q = 1 := by
        intro q
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective X q
        rw [← map_mul, hab a, map_one]
      have hcommQ : ∀ q₁ q₂ : Q ⧸ X, q₁ * q₂ = q₂ * q₁ := by
        intro q₁ q₂
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective X q₁
        obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective X q₂
        rw [← map_mul, ← map_mul, hcomm a b]
      obtain ⟨T', hT'card, hT'gen⟩ := ih habQ hcommQ hQcard
      let lift (q : Q ⧸ X) : Q := (QuotientGroup.mk'_surjective X q).choose
      have hlift (q : Q ⧸ X) : QuotientGroup.mk' X (lift q) = q :=
        (QuotientGroup.mk'_surjective X q).choose_spec
      let T : Finset Q := insert x (T'.image lift)
      refine ⟨T, ?_, ?_⟩
      · calc T.card ≤ (T'.image lift).card + 1 := Finset.card_insert_le _ _
          _ ≤ T'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ r + 1 := Nat.add_le_add_right hT'card 1
      · apply top_unique
        intro g _
        let L : Subgroup Q := Subgroup.closure (T : Set Q)
        have hXleL : X ≤ L := Subgroup.zpowers_le.mpr
          (Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self x _)))
        have hmapTop : L.map (QuotientGroup.mk' X) = ⊤ := by
          apply top_unique
          rw [← hT'gen, Subgroup.closure_le]
          intro q hq
          refine ⟨lift q, Subgroup.subset_closure ?_, hlift q⟩
          exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift hq))
        have hgmap : QuotientGroup.mk' X g ∈ L.map (QuotientGroup.mk' X) := hmapTop ▸ trivial
        obtain ⟨l, hlL, hlg⟩ := hgmap
        have hdiv : l⁻¹ * g ∈ X := by
          rw [← QuotientGroup.ker_mk' X, MonoidHom.mem_ker, map_mul, map_inv, hlg, inv_mul_cancel]
        simpa [mul_assoc] using L.mul_mem hlL (hXleL hdiv)

private lemma exists_gen_of_card_quot_ab2Kill {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) {r : ℕ} (hcard : Nat.card (G ⧸ ab2Kill G) ≤ 2 ^ r) :
    ∃ T : Finset G, T.card ≤ r ∧ Subgroup.normalClosure (T : Set G) = ⊤ := by
  classical
  let K := ab2Kill G
  have habQ : ∀ q : G ⧸ K, q * q = 1 := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K q
    rw [← map_mul]
    exact (mk'_eq_one_iff K _).mpr (mul_self_mem_ab2Kill a)
  have hcommQ : ∀ q₁ q₂ : G ⧸ K, q₁ * q₂ = q₂ * q₁ := by
    intro q₁ q₂
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K q₁
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective K q₂
    have hc : QuotientGroup.mk' K (a * b * a⁻¹ * b⁻¹) = 1 :=
      (mk'_eq_one_iff K _).mpr (comm_mem_ab2Kill a b)
    simp only [map_mul, map_inv] at hc
    have hmul := congrArg (· * (QuotientGroup.mk' K b * QuotientGroup.mk' K a)) hc
    simpa [mul_assoc] using hmul
  obtain ⟨T', hT'card, hT'gen⟩ := exists_closure_card_le_of_ab2 habQ hcommQ r hcard
  let lift (q : G ⧸ K) : G := (QuotientGroup.mk'_surjective K q).choose
  have hlift (q : G ⧸ K) : QuotientGroup.mk' K (lift q) = q :=
    (QuotientGroup.mk'_surjective K q).choose_spec
  let T : Finset G := T'.image lift
  have hLtop : Subgroup.closure (T : Set G) = ⊤ := by
    rcases eq_top_or_exists_le_coatom (Subgroup.closure (T : Set G)) with htop | ⟨M, hM, hle⟩
    · exact htop
    · exfalso
      have hKM : K ≤ M := ab2Kill_le_coatom hp hM
      have hsup : Subgroup.closure (T : Set G) ⊔ K = ⊤ := by
        apply top_unique
        intro g _
        have hmap : (Subgroup.closure (T : Set G)).map (QuotientGroup.mk' K) = ⊤ := by
          apply top_unique
          rw [← hT'gen, Subgroup.closure_le]
          intro q hq
          refine ⟨lift q, Subgroup.subset_closure ?_, hlift q⟩
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem lift hq)
        obtain ⟨l, hl, hlg⟩ : QuotientGroup.mk' K g ∈ (Subgroup.closure (T : Set G)).map (QuotientGroup.mk' K) :=
          hmap ▸ trivial
        have hdiv : l⁻¹ * g ∈ K := by
          rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker, map_mul, map_inv, hlg, inv_mul_cancel]
        have hprod : l * (l⁻¹ * g) ∈ Subgroup.closure (T : Set G) ⊔ K :=
          Subgroup.mul_mem _ ((le_sup_left : Subgroup.closure (T : Set G) ≤ _) hl)
            ((le_sup_right : K ≤ _) hdiv)
        simpa [mul_assoc] using hprod
      exact hM.1 (top_le_iff.mp (hsup ▸ sup_le hle hKM))
  refine ⟨T, Finset.card_image_le.trans hT'card, ?_⟩
  exact top_unique (hLtop ▸ (Subgroup.closure_le _).mpr Subgroup.subset_normalClosure)

private lemma card_quot_ab2Kill_le_card_quot_commutator {G : Type*} [Group G] [Finite G] :
    Nat.card (G ⧸ ab2Kill G) ≤ Nat.card (G ⧸ commutator G) := by
  let f : G ⧸ commutator G →* G ⧸ ab2Kill G :=
    QuotientGroup.map (commutator G) (ab2Kill G) (MonoidHom.id G) (by
      simpa using commutator_le_ab2Kill G)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (ab2Kill G) q
    exact ⟨QuotientGroup.mk' (commutator G) g, rfl⟩
  exact Nat.card_le_card_of_surjective f hf

private lemma card_quot_commutator_ge_8 {Q : Type*} [Group Q] [Finite Q]
    (hp : IsPGroup 2 Q) (hab : NormalGeneratorsAbove Q 8) :
    8 ≤ Nat.card (Q ⧸ commutator Q) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hp.to_quotient (ab2Kill Q))
  have hk3 : 3 ≤ k := by
    by_contra! h
    have hle : Nat.card (Q ⧸ ab2Kill Q) ≤ 2 ^ 2 := by
      rw [hk]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    obtain ⟨T, hTc, hTg⟩ := exists_gen_of_card_quot_ab2Kill hp hle
    have := hab T hTg
    omega
  have h8 : 8 ≤ Nat.card (Q ⧸ ab2Kill Q) :=
    hk ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk3
  exact h8.trans card_quot_ab2Kill_le_card_quot_commutator

private lemma not_above12_of_card_quot_commutator_le_8 {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (h8 : Nat.card (G ⧸ commutator G) ≤ 8) :
    ¬ NormalGeneratorsAbove G 12 := by
  intro hab
  have hle : Nat.card (G ⧸ ab2Kill G) ≤ 2 ^ 3 :=
    card_quot_ab2Kill_le_card_quot_commutator.trans h8
  obtain ⟨T, hTc, hTg⟩ := exists_gen_of_card_quot_ab2Kill hp hle
  have := hab T hTg
  omega

private lemma card_quot_commutator_quotient_le {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    Nat.card ((G ⧸ N) ⧸ commutator (G ⧸ N)) ≤ Nat.card (G ⧸ commutator G) := by
  let π : G →* (G ⧸ N) ⧸ commutator (G ⧸ N) :=
    (QuotientGroup.mk' (commutator (G ⧸ N))).comp (QuotientGroup.mk' N)
  have hπsurj : Function.Surjective π :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective N)
  have hcomm : commutator G ≤ π.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    change QuotientGroup.mk' (commutator (G ⧸ N)) (QuotientGroup.mk' N (x * y * x⁻¹ * y⁻¹)) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    exact (mk'_eq_one_iff _ _).mpr (Subgroup.commutator_mem_commutator (by trivial) (by trivial))
  let f : G ⧸ commutator G →* (G ⧸ N) ⧸ commutator (G ⧸ N) :=
    QuotientGroup.lift (commutator G) π hcomm
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := hπsurj q
    exact ⟨QuotientGroup.mk' (commutator G) g, rfl⟩
  exact Nat.card_le_card_of_surjective f hf

private lemma center_index_ge_four {Q : Type*} [Group Q] [Finite Q]
    (hp : IsPGroup 2 Q) (hc : commutator Q ≠ ⊥) :
    4 ≤ (Subgroup.center Q).index := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hp.to_quotient (Subgroup.center Q))
  have hk2 : 2 ≤ k := by
    by_contra! h
    have hd : Nat.card (Q ⧸ Subgroup.center Q) ∣ 2 := hk ▸ pow_dvd_pow 2 (by omega : k ≤ 1)
    have : IsCyclic (Q ⧸ Subgroup.center Q) := isCyclic_of_card_dvd_prime (p := 2) hd
    exact hc ((commutator_eq_bot_iff Q).mpr (isMulCommutative_of_isCyclic_quotient_center_self Q))
  change 4 ≤ Nat.card (Q ⧸ Subgroup.center Q)
  exact hk ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk2

private lemma centralizerOrder_top {Q : Type*} [Group Q] :
    centralizerOrder (⊤ : Subgroup Q) = Nat.card (Subgroup.center Q) := by
  simp only [centralizerOrder, Subgroup.coe_top, Subgroup.centralizer_univ]

private lemma commutatorOrder_top {Q : Type*} [Group Q] :
    commutatorOrder (⊤ : Subgroup Q) = Nat.card (commutator Q) := rfl

private lemma witness_card_16 {Q : Type*} [Group Q] [Finite Q]
    (hp : IsPGroup 2 Q) (hc : commutator Q ≠ ⊥)
    (hcard : Nat.card Q = 16) (hab : NormalGeneratorsAbove Q 8) :
    HasWitness Q 8 1 1 := by
  have hZ4 : Nat.card (Subgroup.center Q) ≤ 4 := by
    have hidx := center_index_ge_four hp hc
    have hlag := (Subgroup.center Q).card_mul_index
    rw [hcard] at hlag
    nlinarith
  have hC2 : Nat.card (commutator Q) ≤ 2 := by
    have hq8 := card_quot_commutator_ge_8 hp hab
    have hlag := (commutator Q).card_mul_index
    change Nat.card (commutator Q) * Nat.card (Q ⧸ commutator Q) = Nat.card Q at hlag
    rw [hcard] at hlag
    nlinarith
  refine ⟨⊤, inferInstance, ?_, ?_⟩
  · rw [centralizerOrder_top]; exact hZ4
  · rw [centralizerOrder_top, commutatorOrder_top, pow_one, pow_one]
    change Nat.card (commutator Q) * Nat.card (Subgroup.center Q) ≤ 16
    nlinarith

private lemma card_commutator_le_two_of_center_index_four {Q : Type*} [Group Q] [Finite Q]
    (hc : commutator Q ≠ ⊥) (hidx : (Subgroup.center Q).index = 4) :
    Nat.card (commutator Q) ≤ 2 := by
  classical
  let Z := Subgroup.center Q
  have hQcard : Nat.card (Q ⧸ Z) = 4 := hidx
  have hnotcyc : ¬ IsCyclic (Q ⧸ Z) := by
    intro hcyc
    exact hc ((commutator_eq_bot_iff Q).mpr (isMulCommutative_of_isCyclic_quotient_center_self Q))
  have hsq : ∀ q : Q ⧸ Z, q * q = 1 := by
    intro q
    let _ : Fintype (Q ⧸ Z) := Fintype.ofFinite _
    have hd : orderOf q ∣ 2 ^ 2 := by
      change orderOf q ∣ 4
      rw [← hQcard, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    obtain ⟨e, he2, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hne4 : orderOf q ≠ 4 := by
      intro h4
      apply hnotcyc
      refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨q, ?_⟩
      exact Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, h4, hQcard])
    have hle2 : orderOf q ∣ 2 := by
      interval_cases e
      · rw [he, pow_zero]; exact one_dvd 2
      · rw [he, pow_one]
      · exfalso; exact hne4 (by simpa using he)
    simpa [pow_two] using orderOf_dvd_iff_pow_eq_one.mp hle2
  have hcommQZ : ∀ q₁ q₂ : Q ⧸ Z, q₁ * q₂ = q₂ * q₁ := by
    intro q₁ q₂
    have hi : ∀ u : Q ⧸ Z, u⁻¹ = u := fun u => inv_eq_of_mul_eq_one_right (hsq u)
    simpa [hi] using (mul_inv_rev q₂ q₁).symm
  have hcomm_le_Z : commutator Q ≤ Z := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, ← mk'_eq_one_iff Z]
    change QuotientGroup.mk' Z (x * y * x⁻¹ * y⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [hcommQZ (QuotientGroup.mk' Z x) (QuotientGroup.mk' Z y)]
    group
  let cm (x y : Q) : Q := x * y * x⁻¹ * y⁻¹
  have hcm_Z : ∀ x y : Q, cm x y ∈ Z := fun x y =>
    hcomm_le_Z (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
  have hcm_mul_left : ∀ x₁ x₂ y : Q, cm (x₁ * x₂) y = cm x₁ y * cm x₂ y := by
    intro x₁ x₂ y
    have h1 : x₁ * cm x₂ y = cm x₂ y * x₁ := Subgroup.mem_center_iff.mp (hcm_Z x₂ y) x₁
    have h2 : cm x₁ y * cm x₂ y = cm x₂ y * cm x₁ y :=
      Subgroup.mem_center_iff.mp (hcm_Z x₂ y) (cm x₁ y)
    rw [h2]
    dsimp only [cm] at h1 ⊢
    calc (x₁ * x₂) * y * (x₁ * x₂)⁻¹ * y⁻¹
        = x₁ * (x₂ * y * x₂⁻¹ * y⁻¹) * (y * x₁⁻¹ * y⁻¹) := by group
      _ = (x₂ * y * x₂⁻¹ * y⁻¹) * x₁ * (y * x₁⁻¹ * y⁻¹) := by rw [h1]
      _ = (x₂ * y * x₂⁻¹ * y⁻¹) * (x₁ * y * x₁⁻¹ * y⁻¹) := by group
  have hcm_mul_right : ∀ x y₁ y₂ : Q, cm x (y₁ * y₂) = cm x y₁ * cm x y₂ := by
    intro x y₁ y₂
    have h1 : y₁ * cm x y₂ = cm x y₂ * y₁ := Subgroup.mem_center_iff.mp (hcm_Z x y₂) y₁
    dsimp only [cm] at h1 ⊢
    calc x * (y₁ * y₂) * x⁻¹ * (y₁ * y₂)⁻¹
        = (x * y₁ * x⁻¹ * y₁⁻¹) * (y₁ * (x * y₂ * x⁻¹ * y₂⁻¹) * y₁⁻¹) := by group
      _ = (x * y₁ * x⁻¹ * y₁⁻¹) * ((x * y₂ * x⁻¹ * y₂⁻¹) * y₁ * y₁⁻¹) := by rw [h1]
      _ = (x * y₁ * x⁻¹ * y₁⁻¹) * (x * y₂ * x⁻¹ * y₂⁻¹) := by group
  have hcm_z_left : ∀ z y : Q, z ∈ Z → cm z y = 1 := by
    intro z y hz; dsimp only [cm]; rw [← Subgroup.mem_center_iff.mp hz y]; group
  have hcm_z_right : ∀ x z : Q, z ∈ Z → cm x z = 1 := by
    intro x z hz; dsimp only [cm]; rw [Subgroup.mem_center_iff.mp hz x]; group
  have hnt : Nontrivial (Q ⧸ Z) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨qa, hqa1⟩ := exists_ne (1 : Q ⧸ Z)
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective Z qa
  let A : Subgroup (Q ⧸ Z) := Subgroup.zpowers qa
  have hAcard : Nat.card A = 2 := by
    rw [Nat.card_zpowers]
    have hd : orderOf qa ∣ 2 := orderOf_dvd_of_pow_eq_one (by simpa [pow_two] using hsq qa)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hqa1
    · exact h2
  have hAneTop : A ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.card_top, hQcard] at hAcard; omega
  obtain ⟨qb, _, hqbA⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hAneTop)
  obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective Z qb
  have hcover : ∀ q : Q ⧸ Z, q = 1 ∨ q = qa ∨ q = qb ∨ q = qa * qb := by
    let S : Finset (Q ⧸ Z) := {1, qa, qb, qa * qb}
    have hqb1 : qb ≠ 1 := fun h => hqbA (h ▸ A.one_mem)
    have hqbqa : qb ≠ qa := fun h => hqbA (h ▸ Subgroup.mem_zpowers qa)
    have hqab1 : qa * qb ≠ 1 := by
      intro h
      have : qb = qa := by
        calc qb = qa * (qa * qb) := by rw [← mul_assoc, hsq qa, one_mul]
          _ = qa := by rw [h, mul_one]
      exact hqbqa this
    have hqabqa : qa * qb ≠ qa := by
      intro h
      have h' := congrArg (qa⁻¹ * ·) h
      simp only [inv_mul_cancel_left, inv_mul_cancel] at h'
      exact hqb1 h'
    have hqabqb : qa * qb ≠ qb := by
      intro h
      have h' := congrArg (· * qb⁻¹) h
      simp only [mul_inv_cancel_right, mul_inv_cancel] at h'
      exact hqa1 h'
    have hScard : S.card = 4 := by
      simp [S, Finset.card_insert_of_notMem, hqa1.symm, hqb1.symm, hqbqa.symm,
        hqab1.symm, hqabqa.symm, hqabqb.symm]
    let _ : Fintype (Q ⧸ Z) := Fintype.ofFinite (Q ⧸ Z)
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by
      rw [hScard, ← Nat.card_eq_fintype_card, hQcard])
    intro q
    have : q ∈ S := hSuniv ▸ Finset.mem_univ q
    simpa [S] using this
  have ha2 : a * a ∈ Z := (mk'_eq_one_iff Z _).mp (by rw [map_mul, ha, hsq qa])
  have hab2 : cm a b * cm a b = 1 := by
    rw [← hcm_mul_left a a b, hcm_z_left (a * a) b ha2]
  have hba : cm b a = cm a b := by
    have hinv : cm b a = (cm a b)⁻¹ := by dsimp only [cm]; group
    rw [hinv]
    exact inv_eq_of_mul_eq_one_right hab2
  have hself : ∀ x : Q, cm x x = 1 := fun x => by dsimp only [cm]; group
  have hcm_in : ∀ x y : Q, cm x y ∈ Subgroup.zpowers (cm a b) := by
    have hrep : ∀ x : Q, (∃ z ∈ Z, x = z) ∨ (∃ z ∈ Z, x = a * z) ∨
        (∃ z ∈ Z, x = b * z) ∨ (∃ z ∈ Z, x = a * b * z) := by
      intro x
      rcases hcover (QuotientGroup.mk' Z x) with h1 | h2 | h3 | h4
      · left; exact ⟨x, (mk'_eq_one_iff Z _).mp h1, rfl⟩
      · right; left
        refine ⟨a⁻¹ * x, (mk'_eq_one_iff Z _).mp ?_, by group⟩
        rw [map_mul, map_inv, ha, h2, inv_mul_cancel]
      · right; right; left
        refine ⟨b⁻¹ * x, (mk'_eq_one_iff Z _).mp ?_, by group⟩
        rw [map_mul, map_inv, hb, h3, inv_mul_cancel]
      · right; right; right
        refine ⟨(a * b)⁻¹ * x, (mk'_eq_one_iff Z _).mp ?_, by group⟩
        rw [map_mul, map_inv, map_mul, ha, hb, h4, inv_mul_cancel]
    intro x y
    have h1mem : (1 : Q) ∈ Subgroup.zpowers (cm a b) := Subgroup.one_mem _
    have habmem : cm a b ∈ Subgroup.zpowers (cm a b) := Subgroup.mem_zpowers _
    rcases hrep x with ⟨z₁, hz₁, rfl⟩ | ⟨z₁, hz₁, rfl⟩ | ⟨z₁, hz₁, rfl⟩ | ⟨z₁, hz₁, rfl⟩ <;>
    rcases hrep y with ⟨z₂, hz₂, rfl⟩ | ⟨z₂, hz₂, rfl⟩ | ⟨z₂, hz₂, rfl⟩ | ⟨z₂, hz₂, rfl⟩ <;>
    simp only [hcm_mul_left, hcm_mul_right, hcm_z_left _ _ hz₁, hcm_z_right _ _ hz₂,
      hself, hba, mul_one, one_mul, hab2, h1mem, habmem]
  have hle : commutator Q ≤ Subgroup.zpowers (cm a b) := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    exact hcm_in x y
  calc Nat.card (commutator Q)
      ≤ Nat.card (Subgroup.zpowers (cm a b)) := Subgroup.card_le_of_le hle
    _ = orderOf (cm a b) := Nat.card_zpowers _
    _ ≤ 2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (by simpa [pow_two] using hab2))

private lemma witness_card_32 {Q : Type*} [Group Q] [Finite Q]
    (hp : IsPGroup 2 Q) (hc : commutator Q ≠ ⊥)
    (hcard : Nat.card Q = 32) (hcomm4 : Nat.card (commutator Q) = 4) :
    HasWitness Q 8 1 1 := by
  have hZ4 : Nat.card (Subgroup.center Q) ≤ 4 := by
    have hidx := center_index_ge_four hp hc
    have hlag := (Subgroup.center Q).card_mul_index
    rw [hcard] at hlag
    by_contra! hgt
    have hidx4 : (Subgroup.center Q).index = 4 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hp.to_subgroup (Subgroup.center Q))
      have hk3 : 3 ≤ k := by
        by_contra! hk2
        have hle4 : 2 ^ k ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 2 by omega)
        omega
      have hZ8 : 8 ≤ Nat.card (Subgroup.center Q) :=
        hk ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk3
      nlinarith
    have := card_commutator_le_two_of_center_index_four hc hidx4
    omega
  refine ⟨⊤, inferInstance, ?_, ?_⟩
  · rw [centralizerOrder_top]; exact hZ4
  · rw [centralizerOrder_top, commutatorOrder_top, hcomm4, pow_one, pow_one]
    change 4 * Nat.card (Subgroup.center Q) ≤ 16
    omega

private lemma normal_inter_center_nontrivial {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (N : Subgroup G) [hNnorm : N.Normal] (hN : N ≠ ⊥) :
    N ⊓ Subgroup.center G ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MulAction G N :=
    { smul := fun g n => ⟨g * n.1 * g⁻¹, hNnorm.conj_mem n.1 n.2 g⟩
      one_smul := fun n => Subtype.ext (show (1 : G) * n.1 * (1 : G)⁻¹ = n.1 by simp)
      mul_smul := fun g₁ g₂ n => Subtype.ext (show (g₁ * g₂) * n.1 * (g₁ * g₂)⁻¹ =
        g₁ * (g₂ * n.1 * g₂⁻¹) * g₁⁻¹ by group) }
  have h1fix : (1 : N) ∈ MulAction.fixedPoints G N :=
    fun g => Subtype.ext (show g * (1 : G) * g⁻¹ = 1 by simp)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hp.to_subgroup N)
  have hk1 : 1 ≤ k := by
    by_contra! hk0
    have h0 : k = 0 := by omega
    rw [h0, pow_zero] at hk
    have hsub : Subsingleton N := Finite.card_le_one_iff_subsingleton.mp hk.le
    apply hN
    ext x
    simp only [Subgroup.mem_bot]
    exact ⟨fun hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1), fun hx => hx ▸ N.one_mem⟩
  have h2dvd : 2 ∣ Nat.card N := by
    rw [hk]
    exact dvd_pow_self 2 (by omega)
  obtain ⟨b, hbfix, h1neb⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point N h2dvd h1fix
  have hbZ : b.1 ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hbg : g * b.1 * g⁻¹ = b.1 := congrArg Subtype.val (hbfix g)
    calc g * b.1 = (g * b.1 * g⁻¹) * g := by group
      _ = b.1 * g := by rw [hbg]
  intro hbot
  have hb1 : b.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ (⟨b.2, hbZ⟩ : b.1 ∈ N ⊓ Subgroup.center G))
  exact h1neb (Subtype.ext hb1.symm)

/- Part 2: Classification of index-2 subgroups via linear homs -/

private def linHom {G : Type*} [Group G] {d : ℕ}
    (Ψ : G →* (Fin d → EightC2)) (c : Fin d → Bool) : G →* EightC2 where
  toFun g := ∏ i : Fin d, if c i then Ψ g i else 1
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul, Pi.mul_apply, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases c i <;> simp

private lemma index_two_eq_linHom_ker {G : Type*} [Group G] [Finite G] {d : ℕ}
    (Ψ : G →* (Fin d → EightC2)) (hΨsurj : Function.Surjective Ψ)
    (hΨker : Ψ.ker ≤ ab2Kill G)
    (K : Subgroup G) (hK : K.index = 2) :
    ∃ c : Fin d → Bool, c ≠ (fun _ => false) ∧ K = (linHom Ψ c).ker := by
  classical
  obtain ⟨φ, hφsurj, hφker⟩ := exists_zmod2_hom_of_index_two K hK
  have hkerle : Ψ.ker ≤ φ.ker := hΨker.trans (ab2Kill_le_ker_zmod2 φ)
  let fFun (v : Fin d → EightC2) : EightC2 := φ (hΨsurj v).choose
  have hfspec : ∀ g : G, fFun (Ψ g) = φ g := by
    intro g
    have hdiff : (hΨsurj (Ψ g)).choose⁻¹ * g ∈ Ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, (hΨsurj (Ψ g)).choose_spec, inv_mul_cancel]
    have hφdiff : φ ((hΨsurj (Ψ g)).choose⁻¹ * g) = 1 := hkerle hdiff
    rw [map_mul, map_inv] at hφdiff
    exact inv_mul_eq_one.mp hφdiff
  have hf1 : fFun 1 = 1 := by
    have := hfspec 1
    simpa [map_one] using this
  have hfmul : ∀ u v : Fin d → EightC2, fFun (u * v) = fFun u * fFun v := by
    intro u v
    obtain ⟨a, rfl⟩ := hΨsurj u
    obtain ⟨b, rfl⟩ := hΨsurj v
    rw [← map_mul, hfspec, hfspec, hfspec, map_mul]
  let f : (Fin d → EightC2) →* EightC2 := ⟨⟨fFun, hf1⟩, hfmul⟩
  let gen : EightC2 := Multiplicative.ofAdd (1 : ZMod 2)
  let c : Fin d → Bool := fun i => decide (f (Pi.mulSingle i gen) ≠ 1)
  have hbasis : ∀ v : Fin d → EightC2, v = ∏ i : Fin d, Pi.mulSingle i (v i) := by
    intro v
    ext j
    simp [Finset.prod_apply, Pi.mulSingle_apply]
  have hf_eq : ∀ v : Fin d → EightC2, f v = ∏ i : Fin d, if c i then v i else 1 := by
    intro v
    conv_lhs => rw [hbasis v]
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rcases c2_eq_cases (v i) with h1 | h2
    · rw [h1, Pi.mulSingle_one, map_one]; cases c i <;> rfl
    · rw [h2]
      by_cases hci : f (Pi.mulSingle i gen) = 1
      · simp [c, hci, gen]
      · have hval : f (Pi.mulSingle i gen) = gen :=
          (c2_eq_cases _).resolve_left hci
        simp [c, hval, gen]
  have hφ_eq : φ = linHom Ψ c := by
    ext g
    change φ g = ∏ i : Fin d, if c i then Ψ g i else 1
    rw [← hfspec g]
    exact hf_eq (Ψ g)
  refine ⟨c, ?_, hφker.symm.trans (by rw [hφ_eq])⟩
  intro hc0
  obtain ⟨g, hg⟩ := hφsurj gen
  rw [hφ_eq, hc0] at hg
  simp [linHom] at hg
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd hg.symm)

/- Part 3: Concrete 7-bit model `P3Bit` of `IteratedWreathProduct EightC2 3` -/

private structure P2Bit where
  x0 : Bool
  x1 : Bool
  x2 : Bool
  deriving DecidableEq

private def P2Bit.mul (a b : P2Bit) : P2Bit :=
  ⟨xor a.x0 (if a.x2 then b.x1 else b.x0),
   xor a.x1 (if a.x2 then b.x0 else b.x1),
   xor a.x2 b.x2⟩

private lemma P2Bit.mul_assoc (a b c : P2Bit) :
    P2Bit.mul (P2Bit.mul a b) c = P2Bit.mul a (P2Bit.mul b c) := by
  cases a with | mk a0 a1 a2 =>
  cases b with | mk b0 b1 b2 =>
  cases c with | mk c0 c1 c2 =>
  cases a2 <;> cases b2 <;> simp [P2Bit.mul]

private structure P3Bit where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  deriving DecidableEq

private lemma P3Bit.ext {a b : P3Bit}
    (h0 : a.b0 = b.b0) (h1 : a.b1 = b.b1) (h2 : a.b2 = b.b2)
    (h3 : a.b3 = b.b3) (h4 : a.b4 = b.b4) (h5 : a.b5 = b.b5) (h6 : a.b6 = b.b6) : a = b := by
  cases a; cases b; congr

private def P3Bit.lo (a : P3Bit) : P2Bit := ⟨a.b0, a.b1, a.b2⟩
private def P3Bit.hi (a : P3Bit) : P2Bit := ⟨a.b3, a.b4, a.b5⟩
private def P3Bit.mk2 (u v : P2Bit) (r : Bool) : P3Bit := ⟨u.x0, u.x1, u.x2, v.x0, v.x1, v.x2, r⟩

private lemma P3Bit.lo_mk2 (u v : P2Bit) (r : Bool) : (P3Bit.mk2 u v r).lo = u := rfl
private lemma P3Bit.hi_mk2 (u v : P2Bit) (r : Bool) : (P3Bit.mk2 u v r).hi = v := rfl
private lemma P3Bit.b6_mk2 (u v : P2Bit) (r : Bool) : (P3Bit.mk2 u v r).b6 = r := rfl

private def P3Bit.ofNat7 (n : ℕ) : P3Bit :=
  ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3, n.testBit 4, n.testBit 5, n.testBit 6⟩

private def P3Bit.equivBool7 : P3Bit ≃ Bool × Bool × Bool × Bool × Bool × Bool × Bool where
  toFun a := (a.b0, a.b1, a.b2, a.b3, a.b4, a.b5, a.b6)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv a := by cases a; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _, _⟩; rfl

private instance : Fintype P3Bit :=
  Fintype.ofEquiv (Bool × Bool × Bool × Bool × Bool × Bool × Bool) P3Bit.equivBool7.symm

private def P3Bit.mul (a b : P3Bit) : P3Bit :=
  if a.b6 then P3Bit.mk2 (P2Bit.mul a.lo b.hi) (P2Bit.mul a.hi b.lo) (xor a.b6 b.b6)
  else P3Bit.mk2 (P2Bit.mul a.lo b.lo) (P2Bit.mul a.hi b.hi) (xor a.b6 b.b6)

private def P3Bit.one : P3Bit := ⟨false, false, false, false, false, false, false⟩

private def P3Bit.inv (a : P3Bit) : P3Bit :=
  let (i0, i1) := if a.b2 then (a.b1, a.b0) else (a.b0, a.b1)
  let (i3, i4) := if a.b5 then (a.b4, a.b3) else (a.b3, a.b4)
  if a.b6 then ⟨i3, i4, a.b5, i0, i1, a.b2, true⟩
  else ⟨i0, i1, a.b2, i3, i4, a.b5, false⟩

private instance : Group P3Bit where
  mul := P3Bit.mul
  one := P3Bit.one
  inv := P3Bit.inv
  mul_assoc a b c := by
    change P3Bit.mul (P3Bit.mul a b) c = P3Bit.mul a (P3Bit.mul b c)
    cases h1 : a.b6 <;> cases h2 : b.b6 <;>
    simp only [P3Bit.mul, h1, h2, P3Bit.lo_mk2, P3Bit.hi_mk2, P3Bit.b6_mk2,
      Bool.false_eq_true, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      Bool.not_not, ↓reduceIte, P2Bit.mul_assoc]
  one_mul a := by
    change P3Bit.mul P3Bit.one a = a
    cases a with | mk a0 a1 a2 a3 a4 a5 a6 =>
    simp [P3Bit.mul, P3Bit.one, P3Bit.mk2, P3Bit.lo, P3Bit.hi, P2Bit.mul]
  mul_one a := by
    change P3Bit.mul a P3Bit.one = a
    cases a with | mk a0 a1 a2 a3 a4 a5 a6 =>
    cases a6 <;> cases a2 <;> cases a5 <;>
    simp [P3Bit.mul, P3Bit.one, P3Bit.mk2, P3Bit.lo, P3Bit.hi, P2Bit.mul]
  inv_mul_cancel a := by
    change P3Bit.mul (P3Bit.inv a) a = P3Bit.one
    cases a with | mk a0 a1 a2 a3 a4 a5 a6 =>
    cases a6 <;> cases a2 <;> cases a5 <;>
    simp [P3Bit.mul, P3Bit.inv, P3Bit.one, P3Bit.mk2, P3Bit.lo, P3Bit.hi, P2Bit.mul]

private def boolToC2 (b : Bool) : EightC2 :=
  Multiplicative.ofAdd (if b then (1 : ZMod 2) else 0)

private def c2ToBool (x : EightC2) : Bool :=
  decide (Multiplicative.toAdd x = 1)

private lemma c2ToBool_boolToC2 (b : Bool) : c2ToBool (boolToC2 b) = b := by
  cases b <;> decide

private lemma boolToC2_c2ToBool (x : EightC2) : boolToC2 (c2ToBool x) = x := by
  rcases c2_eq_cases x with rfl | rfl <;> decide

private lemma c2ToBool_mul (x y : EightC2) : c2ToBool (x * y) = xor (c2ToBool x) (c2ToBool y) := by
  rcases c2_eq_cases x with rfl | rfl <;> rcases c2_eq_cases y with rfl | rfl <;> decide

private lemma c2ToBool_one : c2ToBool 1 = false := by decide
private lemma c2ToBool_gen : c2ToBool (Multiplicative.ofAdd (1 : ZMod 2)) = true := by decide

private lemma boolToC2_xor (a b : Bool) : boolToC2 (xor a b) = boolToC2 a * boolToC2 b := by
  cases a <;> cases b <;> decide

private def p3ToBitFun (w : IteratedWreathProduct EightC2 3) : P3Bit :=
  let c0 : EightC2 := 1
  let c1 : EightC2 := Multiplicative.ofAdd (1 : ZMod 2)
  let L0 := w.left c0
  let L1 := w.left c1
  ⟨c2ToBool (L0.left c0).right,
   c2ToBool (L0.left c1).right,
   c2ToBool L0.right,
   c2ToBool (L1.left c0).right,
   c2ToBool (L1.left c1).right,
   c2ToBool L1.right,
   c2ToBool w.right⟩

private def bitToP3Fun (a : P3Bit) : IteratedWreathProduct EightC2 3 :=
  let mkP1 (b : Bool) : IteratedWreathProduct EightC2 1 := ⟨fun _ => PUnit.unit, boolToC2 b⟩
  let mkP2 (x0 x1 x2 : Bool) : IteratedWreathProduct EightC2 2 :=
    ⟨fun q => if c2ToBool q then mkP1 x1 else mkP1 x0, boolToC2 x2⟩
  ⟨fun q => if c2ToBool q then mkP2 a.b3 a.b4 a.b5 else mkP2 a.b0 a.b1 a.b2, boolToC2 a.b6⟩

private lemma iw_mul_left {n : ℕ} (u v : IteratedWreathProduct EightC2 (n + 1)) (q : EightC2) :
    (u * v).left q = u.left q * v.left (u.right⁻¹ * q) := rfl

private lemma iw_mul_right {n : ℕ} (u v : IteratedWreathProduct EightC2 (n + 1)) :
    (u * v).right = u.right * v.right := rfl

private def p3Equiv : IteratedWreathProduct EightC2 3 ≃* P3Bit where
  toFun := p3ToBitFun
  invFun := bitToP3Fun
  left_inv w := by
    apply RegularWreathProduct.ext
    · funext q
      apply RegularWreathProduct.ext
      · funext q1
        apply RegularWreathProduct.ext
        · funext q2; exact PUnit.ext _ _
        · rcases c2_eq_cases q with rfl | rfl <;> rcases c2_eq_cases q1 with rfl | rfl <;>
          simp [bitToP3Fun, p3ToBitFun, c2ToBool_one, c2ToBool_gen, boolToC2_c2ToBool]
      · rcases c2_eq_cases q with rfl | rfl <;>
        simp [bitToP3Fun, p3ToBitFun, c2ToBool_one, c2ToBool_gen, boolToC2_c2ToBool]
    · simp [bitToP3Fun, p3ToBitFun, boolToC2_c2ToBool]
  right_inv a := by
    cases a with | mk b0 b1 b2 b3 b4 b5 b6 =>
    simp [p3ToBitFun, bitToP3Fun, c2ToBool_boolToC2, c2ToBool_one, c2ToBool_gen]
  map_mul' u v := by
    change p3ToBitFun (u * v) = P3Bit.mul (p3ToBitFun u) (p3ToBitFun v)
    have hinv1 : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) :=
      inv_eq_of_mul_eq_one_right (eightC2_mul_self _)
    rcases c2_eq_cases u.right with hur | hur <;>
    rcases c2_eq_cases (u.left 1).right with hu0 | hu0 <;>
    rcases c2_eq_cases (u.left (Multiplicative.ofAdd 1)).right with hu1 | hu1 <;>
    apply P3Bit.ext <;> simp only [p3ToBitFun, P3Bit.mul, P3Bit.mk2, P3Bit.lo, P3Bit.hi, P2Bit.mul,
      iw_mul_left, iw_mul_right, hur, hu0, hu1, inv_one, hinv1, one_mul, mul_one,
      eightC2_mul_self, c2ToBool_mul, c2ToBool_one, c2ToBool_gen, Bool.false_eq_true,
      ↓reduceIte, Bool.false_xor, Bool.true_xor]

private lemma p3Equiv_apply (w : IteratedWreathProduct EightC2 3) : p3Equiv w = p3ToBitFun w := rfl

private def actBit (a : P3Bit) (p : Bool × Bool × Bool) : Bool × Bool × Bool :=
  let q2 := xor a.b6 p.2.2
  let (p0, p1, p2) := if q2 then (a.b3, a.b4, a.b5) else (a.b0, a.b1, a.b2)
  let q1 := xor p2 p.2.1
  let f := if q1 then p1 else p0
  (xor f p.1, q1, q2)

private def ptsEquiv : EightPoints ≃ Bool × Bool × Bool where
  toFun f := (c2ToBool (f 0), c2ToBool (f 1), c2ToBool (f 2))
  invFun p i := match i with
    | ⟨0, _⟩ => boolToC2 p.1
    | ⟨1, _⟩ => boolToC2 p.2.1
    | ⟨2, _⟩ => boolToC2 p.2.2
  left_inv f := by
    funext i
    fin_cases i <;> simp [boolToC2_c2ToBool]
  right_inv p := by
    rcases p with ⟨x0, x1, x2⟩
    simp [c2ToBool_boolToC2]

private lemma iteratedWreath_step (n : ℕ) (u : IteratedWreathProduct EightC2 (n + 1))
    (g : Fin (n + 1) → EightC2) :
    (iteratedWreathToPermHom EightC2 (n + 1) u g (Fin.last n) = u.right * g (Fin.last n)) ∧
    (∀ i : Fin n, iteratedWreathToPermHom EightC2 (n + 1) u g i.castSucc =
      iteratedWreathToPermHom EightC2 n (u.left (u.right * g (Fin.last n))) (fun j => g j.castSucc) i) := by
  have hcomp : iteratedWreathToPermHom EightC2 (n + 1) u g =
      (Fin.succFunEquiv EightC2 n).symm
        (iteratedWreathToPermHom EightC2 n (u.left (u.right * g (Fin.last n))) (fun j => g j.castSucc),
         u.right * g (Fin.last n)) := rfl
  rw [hcomp]
  constructor
  · have h := (Fin.succFunEquiv EightC2 n).apply_symm_apply
      (iteratedWreathToPermHom EightC2 n (u.left (u.right * g (Fin.last n))) (fun j => g j.castSucc),
       u.right * g (Fin.last n))
    exact congrArg Prod.snd h
  · intro i
    have h := (Fin.succFunEquiv EightC2 n).apply_symm_apply
      (iteratedWreathToPermHom EightC2 n (u.left (u.right * g (Fin.last n))) (fun j => g j.castSucc),
       u.right * g (Fin.last n))
    exact congrFun (congrArg Prod.fst h) i

private lemma iteratedWreath3_apply (w : IteratedWreathProduct EightC2 3) (f : EightPoints) :
    let q2 := w.right * f 2
    let w2 := w.left q2
    let q1 := w2.right * f 1
    let w1 := w2.left q1
    let q0 := w1.right * f 0
    iteratedWreathToPermHom EightC2 3 w f 0 = q0 ∧
    iteratedWreathToPermHom EightC2 3 w f 1 = q1 ∧
    iteratedWreathToPermHom EightC2 3 w f 2 = q2 := by
  dsimp only
  obtain ⟨h2, h2'⟩ := iteratedWreath_step 2 w f
  obtain ⟨h1, h1'⟩ := iteratedWreath_step 1 (w.left (w.right * f 2)) (fun j => f j.castSucc)
  obtain ⟨h0, _⟩ := iteratedWreath_step 0 ((w.left (w.right * f 2)).left ((w.left (w.right * f 2)).right * f 1))
    (fun j => f j.castSucc.castSucc)
  refine ⟨?_, ?_, h2⟩
  · exact (h2' 0).trans ((h1' 0).trans h0)
  · exact (h2' 1).trans h1

private lemma actBit_eq (w : IteratedWreathProduct EightC2 3) (f : EightPoints) :
    ptsEquiv (iteratedWreathToPermHom EightC2 3 w f) = actBit (p3Equiv w) (ptsEquiv f) := by
  obtain ⟨h0, h1, h2⟩ := iteratedWreath3_apply w f
  rw [p3Equiv_apply]
  change (c2ToBool (iteratedWreathToPermHom EightC2 3 w f 0),
          c2ToBool (iteratedWreathToPermHom EightC2 3 w f 1),
          c2ToBool (iteratedWreathToPermHom EightC2 3 w f 2)) =
    actBit (p3ToBitFun w) (c2ToBool (f 0), c2ToBool (f 1), c2ToBool (f 2))
  rw [h0, h1, h2]
  simp only [actBit, p3ToBitFun]
  rcases c2_eq_cases (w.right * f 2) with hq2 | hq2
  · have hq2b : xor (c2ToBool w.right) (c2ToBool (f 2)) = false := by
      rw [← c2ToBool_mul, hq2]; rfl
    simp only [hq2, hq2b, Bool.false_eq_true, ↓reduceIte]
    rcases c2_eq_cases ((w.left 1).right * f 1) with hq1 | hq1
    · have hq1b : xor (c2ToBool (w.left 1).right) (c2ToBool (f 1)) = false := by
        rw [← c2ToBool_mul, hq1]; rfl
      simp only [hq1, hq1b, Bool.false_eq_true, ↓reduceIte, c2ToBool_mul, c2ToBool_one]
    · have hq1b : xor (c2ToBool (w.left 1).right) (c2ToBool (f 1)) = true := by
        rw [← c2ToBool_mul, hq1]; rfl
      simp only [hq1, hq1b, ↓reduceIte, c2ToBool_mul, c2ToBool_one, c2ToBool_gen]
  · have hq2b : xor (c2ToBool w.right) (c2ToBool (f 2)) = true := by
      rw [← c2ToBool_mul, hq2]; rfl
    simp only [hq2, hq2b, ↓reduceIte]
    rcases c2_eq_cases ((w.left (Multiplicative.ofAdd 1)).right * f 1) with hq1 | hq1
    · have hq1b : xor (c2ToBool (w.left (Multiplicative.ofAdd 1)).right) (c2ToBool (f 1)) = false := by
        rw [← c2ToBool_mul, hq1]; rfl
      simp only [hq1, hq1b, Bool.false_eq_true, ↓reduceIte, c2ToBool_mul, c2ToBool_one, c2ToBool_gen]
    · have hq1b : xor (c2ToBool (w.left (Multiplicative.ofAdd 1)).right) (c2ToBool (f 1)) = true := by
        rw [← c2ToBool_mul, hq1]; rfl
      simp only [hq1, hq1b, ↓reduceIte, c2ToBool_mul, c2ToBool_gen]

/- Part 4: Explicit structure of `P3Bit`, maximal subgroups, and order-32 subgroups -/

private lemma card_bool_eq_two : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma card_P3Bit : Nat.card P3Bit = 128 := by
  rw [Nat.card_congr P3Bit.equivBool7]
  simp only [Nat.card_prod, card_bool_eq_two]

private lemma isPGroup_P3Bit : IsPGroup 2 P3Bit :=
  IsPGroup.of_card (n := 7) (by rw [card_P3Bit]; decide)

private def P3Bit.h1b (a : P3Bit) : Bool := xor a.b0 (xor a.b1 (xor a.b3 a.b4))
private def P3Bit.h2b (a : P3Bit) : Bool := xor a.b2 a.b5
private def P3Bit.h3b (a : P3Bit) : Bool := a.b6

private lemma xor4_comm (x0 x1 x2 x3 y0 y1 y2 y3 : Bool) :
    xor (xor x0 y0) (xor (xor x1 y1) (xor (xor x2 y2) (xor x3 y3))) =
    xor (xor x0 (xor x1 (xor x2 x3))) (xor y0 (xor y1 (xor y2 y3))) := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;>
  cases y0 <;> cases y1 <;> cases y2 <;> cases y3 <;> rfl

private lemma xor2_comm (x0 x1 y0 y1 : Bool) :
    xor (xor x0 y0) (xor x1 y1) = xor (xor x0 x1) (xor y0 y1) := by
  cases x0 <;> cases x1 <;> cases y0 <;> cases y1 <;> rfl

private lemma xor4_perm (a b c d : Bool) :
    xor a (xor b (xor c d)) = xor c (xor d (xor a b)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma P3Bit.h1b_mul (a b : P3Bit) : (a * b).h1b = xor a.h1b b.h1b := by
  change P3Bit.h1b (P3Bit.mul a b) = xor a.h1b b.h1b
  cases a with | mk a0 a1 a2 a3 a4 a5 a6 =>
  cases b with | mk b0 b1 b2 b3 b4 b5 b6 =>
  cases a6 <;> cases a2 <;> cases a5 <;>
  simp only [P3Bit.h1b, P3Bit.mul, P3Bit.mk2, P3Bit.lo, P3Bit.hi, P2Bit.mul, Bool.false_eq_true, ↓reduceIte]
  · exact xor4_comm a0 a1 a3 a4 b0 b1 b3 b4
  · rw [xor4_comm]; congr 1; cases b0 <;> cases b1 <;> cases b3 <;> cases b4 <;> rfl
  · rw [xor4_comm]; congr 1; cases b0 <;> cases b1 <;> cases b3 <;> cases b4 <;> rfl
  · rw [xor4_comm]; congr 1; cases b0 <;> cases b1 <;> cases b3 <;> cases b4 <;> rfl
  · rw [xor4_comm]; congr 1; cases b0 <;> cases b1 <;> cases b3 <;> cases b4 <;> rfl
  · rw [xor4_comm]; congr 1; cases b0 <;> cases b1 <;> cases b3 <;> cases b4 <;> rfl
  · rw [xor4_comm]; congr 1; cases b0 <;> cases b1 <;> cases b3 <;> cases b4 <;> rfl
  · rw [xor4_comm]; congr 1; cases b0 <;> cases b1 <;> cases b3 <;> cases b4 <;> rfl

private lemma P3Bit.h2b_mul (a b : P3Bit) : (a * b).h2b = xor a.h2b b.h2b := by
  change P3Bit.h2b (P3Bit.mul a b) = xor a.h2b b.h2b
  cases a with | mk a0 a1 a2 a3 a4 a5 a6 =>
  cases b with | mk b0 b1 b2 b3 b4 b5 b6 =>
  cases a6 <;>
  simp only [P3Bit.h2b, P3Bit.mul, P3Bit.mk2, P3Bit.lo, P3Bit.hi, P2Bit.mul, Bool.false_eq_true, ↓reduceIte]
  · exact xor2_comm a2 a5 b2 b5
  · rw [xor2_comm]; congr 1; exact Bool.xor_comm b5 b2

private lemma P3Bit.h3b_mul (a b : P3Bit) : (a * b).h3b = xor a.h3b b.h3b := by
  change P3Bit.h3b (P3Bit.mul a b) = xor a.h3b b.h3b
  cases a with | mk a0 a1 a2 a3 a4 a5 a6 =>
  cases a6 <;> rfl

private def P3Bit.h1 : P3Bit →* EightC2 where
  toFun a := boolToC2 a.h1b
  map_one' := rfl
  map_mul' a b := by rw [← boolToC2_xor, P3Bit.h1b_mul]

private def P3Bit.h2 : P3Bit →* EightC2 where
  toFun a := boolToC2 a.h2b
  map_one' := rfl
  map_mul' a b := by rw [← boolToC2_xor, P3Bit.h2b_mul]

private def P3Bit.h3 : P3Bit →* EightC2 where
  toFun a := boolToC2 a.h3b
  map_one' := rfl
  map_mul' a b := by rw [← boolToC2_xor, P3Bit.h3b_mul]

private lemma P3Bit.h1_apply (a : P3Bit) : P3Bit.h1 a = boolToC2 a.h1b := rfl
private lemma P3Bit.h2_apply (a : P3Bit) : P3Bit.h2 a = boolToC2 a.h2b := rfl
private lemma P3Bit.h3_apply (a : P3Bit) : P3Bit.h3 a = boolToC2 a.h3b := rfl

private def P3Bit.psi : P3Bit →* (Fin 3 → EightC2) where
  toFun a := ![P3Bit.h1 a, P3Bit.h2 a, P3Bit.h3 a]
  map_one' := by ext i; fin_cases i <;> rfl
  map_mul' a b := by ext i; fin_cases i <;> simp [map_mul]

private lemma P3Bit.psi_surj : Function.Surjective P3Bit.psi := by
  intro v
  refine ⟨⟨c2ToBool (v 0), false, c2ToBool (v 1), false, false, false, c2ToBool (v 2)⟩, ?_⟩
  ext i
  fin_cases i <;> simp [P3Bit.psi, P3Bit.h1_apply, P3Bit.h2_apply, P3Bit.h3_apply,
    P3Bit.h1b, P3Bit.h2b, P3Bit.h3b, boolToC2_c2ToBool]

private def p3CommWitnesses : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk true false false false false false false), (P3Bit.mk false false true false false false false)),
   ((P3Bit.mk true false false true false false false), (P3Bit.mk true false false false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk false true false true false false false), (P3Bit.mk false true false false false false false), (P3Bit.mk false false false false false true true)),
   ((P3Bit.mk true false false false true false false), (P3Bit.mk true false false false false false false), (P3Bit.mk false false false false false true true)), ((P3Bit.mk false true false false true false false), (P3Bit.mk false true false false false false false), (P3Bit.mk false false false false false false true)),
   ((P3Bit.mk false false false true true false false), (P3Bit.mk false false false true false false false), (P3Bit.mk false false false false false true false)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk false false false false false false true)),
   ((P3Bit.mk false false true false false true false), (P3Bit.mk false false true false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk true true true false false true false), (P3Bit.mk true true true false false false false), (P3Bit.mk false false false true false false true)),
   ((P3Bit.mk true false true true false true false), (P3Bit.mk true false true false false false false), (P3Bit.mk false false false true false false true)), ((P3Bit.mk false true true true false true false), (P3Bit.mk false true true false false false false), (P3Bit.mk false false false false false false true)),
   ((P3Bit.mk true false true false true true false), (P3Bit.mk true false true false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk false true true false true true false), (P3Bit.mk false true true false false false false), (P3Bit.mk false false false true false false true)),
   ((P3Bit.mk false false true true true true false), (P3Bit.mk false false true false false false false), (P3Bit.mk false false false true false false true)), ((P3Bit.mk true true true true true true false), (P3Bit.mk true true true false false false false), (P3Bit.mk false false false false false false true))]

private lemma P3Bit.psi_ker_eq_commutator : P3Bit.psi.ker = commutator P3Bit := by
  apply le_antisymm
  · intro x hx
    have hxb : x.h1b = false ∧ x.h2b = false ∧ x.h3b = false := by
      have h0 : P3Bit.h1 x = 1 := congrFun hx 0
      have h1 : P3Bit.h2 x = 1 := congrFun hx 1
      have h2 : P3Bit.h3 x = 1 := congrFun hx 2
      refine ⟨?_, ?_, ?_⟩
      · simpa [P3Bit.h1_apply, c2ToBool_boolToC2, c2ToBool_one] using congrArg c2ToBool h0
      · simpa [P3Bit.h2_apply, c2ToBool_boolToC2, c2ToBool_one] using congrArg c2ToBool h1
      · simpa [P3Bit.h3_apply, c2ToBool_boolToC2, c2ToBool_one] using congrArg c2ToBool h2
    have hmem : ∃ t ∈ p3CommWitnesses, t.1 = x ∧ t.2.1 * t.2.2 * t.2.1⁻¹ * t.2.2⁻¹ = t.1 := by
      have hcheck : ∀ y : P3Bit, (y.h1b = false ∧ y.h2b = false ∧ y.h3b = false) →
          ∃ t ∈ p3CommWitnesses, t.1 = y ∧ t.2.1 * t.2.2 * t.2.1⁻¹ * t.2.2⁻¹ = t.1 := by
        decide +kernel
      exact hcheck x hxb
    obtain ⟨t, _, rfl, heq⟩ := hmem
    rw [← heq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top t.2.1) (Subgroup.mem_top t.2.2)
  · rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def]
    funext i
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, Pi.one_apply]
    rw [mul_comm (P3Bit.psi a i), mul_assoc, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]

private lemma P3Bit.card_quot_commutator : Nat.card (P3Bit ⧸ commutator P3Bit) = 8 := by
  rw [← P3Bit.psi_ker_eq_commutator]
  have e := QuotientGroup.quotientKerEquivOfSurjective P3Bit.psi P3Bit.psi_surj
  rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin,
    Nat.card_congr (Multiplicative.toAdd : EightC2 ≃ ZMod 2), Nat.card_zmod]
  decide

private lemma P3Bit.psi_ker_le_ab2Kill : P3Bit.psi.ker ≤ ab2Kill P3Bit :=
  P3Bit.psi_ker_eq_commutator ▸ commutator_le_ab2Kill P3Bit

/- Part 4a: Properties of `P3Bit` itself -/

private def p3Z2Pred (a : P3Bit) : Bool :=
  a == (P3Bit.mk false false false false false false false) || a == (P3Bit.mk true true false false false false false) || a == (P3Bit.mk false false false true true false false) || a == (P3Bit.mk true true false true true false false)

private def p3Z2List : List P3Bit :=
  [(P3Bit.mk false false false false false false false), (P3Bit.mk true true false false false false false), (P3Bit.mk false false false true true false false), (P3Bit.mk true true false true true false false)]

private lemma p3Z2Pred_iff (a : P3Bit) : p3Z2Pred a = true ↔ a ∈ p3Z2List := by
  simp [p3Z2Pred, p3Z2List, or_assoc]

private def p3Z2Sub : Subgroup P3Bit where
  carrier := {a : P3Bit | p3Z2Pred a = true}
  one_mem' := by decide
  mul_mem' := by
    intro a b ha hb
    change p3Z2Pred a = true at ha
    change p3Z2Pred b = true at hb
    change p3Z2Pred (a * b) = true
    rw [p3Z2Pred_iff] at ha hb ⊢
    have : ∀ x ∈ p3Z2List, ∀ y ∈ p3Z2List, x * y ∈ p3Z2List := by decide +kernel
    exact this a ha b hb
  inv_mem' := by
    intro a ha
    change p3Z2Pred a = true at ha
    change p3Z2Pred a⁻¹ = true
    rw [p3Z2Pred_iff] at ha ⊢
    have : ∀ x ∈ p3Z2List, x⁻¹ ∈ p3Z2List := by decide +kernel
    exact this a ha

private lemma card_p3Z2Sub : Nat.card p3Z2Sub = 4 := by
  change Nat.card {a : P3Bit // p3Z2Pred a = true} = 4
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private lemma card_center_P3Bit : Nat.card (Subgroup.center P3Bit) = 2 := by
  have hmem27 : (P3Bit.mk true true false true true false false) ∈ Subgroup.center P3Bit := by
    rw [Subgroup.mem_center_iff]
    have : ∀ g : P3Bit, g * (P3Bit.mk true true false true true false false) = (P3Bit.mk true true false true true false false) * g := by decide +kernel
    exact this
  have hsub : ∀ x : P3Bit, x ∈ Subgroup.center P3Bit ↔ x = 1 ∨ x = (P3Bit.mk true true false true true false false) := by
    intro x
    constructor
    · intro hx
      have h65 := Subgroup.mem_center_iff.mp hx ((P3Bit.mk true false false false false false true))
      have h4 := Subgroup.mem_center_iff.mp hx ((P3Bit.mk false false true false false false false))
      have hchk : ∀ y : P3Bit, (P3Bit.mk true false false false false false true) * y = y * (P3Bit.mk true false false false false false true) →
          (P3Bit.mk false false true false false false false) * y = y * (P3Bit.mk false false true false false false false) → y = 1 ∨ y = (P3Bit.mk true true false true true false false) := by
        decide +kernel
      exact hchk x h65 h4
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact hmem27
  have hne27 : (1 : P3Bit) ≠ (P3Bit.mk true true false true true false false) := by decide
  let e : (Subgroup.center P3Bit) ≃ Bool :=
    { toFun := fun x => decide (x.1 = (P3Bit.mk true true false true true false false))
      invFun := fun b => if b then ⟨(P3Bit.mk true true false true true false false), hmem27⟩ else ⟨1, Subgroup.one_mem _⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases (hsub x).mp hx with rfl | rfl <;> apply Subtype.ext <;> simp [hne27]
      right_inv := fun b => by cases b <;> simp [hne27] }
  rw [Nat.card_congr e, card_bool_eq_two]

private lemma card_center_P3Bit_quot_center :
    Nat.card (Subgroup.center (P3Bit ⧸ Subgroup.center P3Bit)) ≤ 2 := by
  let Z := Subgroup.center P3Bit
  let pre := (Subgroup.center (P3Bit ⧸ Z)).comap (QuotientGroup.mk' Z)
  have hpre_le : pre ≤ p3Z2Sub := by
    intro x hx
    have hcm : ∀ g : P3Bit, x * g * x⁻¹ * g⁻¹ ∈ Z := by
      intro g
      rw [← mk'_eq_one_iff Z]
      have hxc : QuotientGroup.mk' Z x ∈ Subgroup.center (P3Bit ⧸ Z) := hx
      have hcg := Subgroup.mem_center_iff.mp hxc (QuotientGroup.mk' Z g)
      simp only [map_mul, map_inv]
      rw [← hcg]; group
    have hZeq : ∀ y : P3Bit, y ∈ Z → y = 1 ∨ y = (P3Bit.mk true true false true true false false) := by
      intro y hy
      have h65 := Subgroup.mem_center_iff.mp hy ((P3Bit.mk true false false false false false true))
      have h4 := Subgroup.mem_center_iff.mp hy ((P3Bit.mk false false true false false false false))
      have hchk : ∀ u : P3Bit, (P3Bit.mk true false false false false false true) * u = u * (P3Bit.mk true false false false false false true) →
          (P3Bit.mk false false true false false false false) * u = u * (P3Bit.mk false false true false false false false) → u = 1 ∨ u = (P3Bit.mk true true false true true false false) := by
        decide +kernel
      exact hchk y h65 h4
    have h1 := hZeq _ (hcm ((P3Bit.mk true false false false false false false)))
    have h4 := hZeq _ (hcm ((P3Bit.mk false false true false false false false)))
    have h64 := hZeq _ (hcm ((P3Bit.mk false false false false false false true)))
    have hchk2 : ∀ y : P3Bit,
        (y * (P3Bit.mk true false false false false false false) * y⁻¹ * ((P3Bit.mk true false false false false false false))⁻¹ = 1 ∨
         y * (P3Bit.mk true false false false false false false) * y⁻¹ * ((P3Bit.mk true false false false false false false))⁻¹ = (P3Bit.mk true true false true true false false)) →
        (y * (P3Bit.mk false false true false false false false) * y⁻¹ * ((P3Bit.mk false false true false false false false))⁻¹ = 1 ∨
         y * (P3Bit.mk false false true false false false false) * y⁻¹ * ((P3Bit.mk false false true false false false false))⁻¹ = (P3Bit.mk true true false true true false false)) →
        (y * (P3Bit.mk false false false false false false true) * y⁻¹ * ((P3Bit.mk false false false false false false true))⁻¹ = 1 ∨
         y * (P3Bit.mk false false false false false false true) * y⁻¹ * ((P3Bit.mk false false false false false false true))⁻¹ = (P3Bit.mk true true false true true false false)) →
        p3Z2Pred y = true := by decide +kernel
    exact hchk2 x h1 h4 h64
  have hpre_card : Nat.card pre ≤ 4 :=
    (Subgroup.card_le_of_le hpre_le).trans card_p3Z2Sub.le
  have hZle : Z ≤ pre := by
    intro z hz
    change QuotientGroup.mk' Z z ∈ Subgroup.center (P3Bit ⧸ Z)
    rw [(mk'_eq_one_iff Z z).mpr hz]
    exact Subgroup.one_mem _
  have hmul : Nat.card (Subgroup.center (P3Bit ⧸ Z)) * Nat.card Z = Nat.card pre := by
    let φ : pre →* Subgroup.center (P3Bit ⧸ Z) :=
      { toFun := fun x => ⟨QuotientGroup.mk' Z x.1, x.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
    have hφsurj : Function.Surjective φ := by
      rintro ⟨q, hq⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z q
      exact ⟨⟨g, hq⟩, rfl⟩
    have hker : Nat.card φ.ker = Nat.card Z := by
      let e : φ.ker ≃ Z :=
        { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, (mk'_eq_one_iff Z x).mp (congrArg Subtype.val hx)⟩
          invFun := fun ⟨z, hz⟩ => ⟨⟨z, hZle hz⟩, Subtype.ext ((mk'_eq_one_iff Z z).mpr hz)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr e
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφsurj).toEquiv
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [hq, hker] at hlag
    exact hlag.symm
  rw [card_center_P3Bit] at hmul
  dsimp only [Z] at hmul
  omega

private lemma p3_comm_in_z2_part1 :
    ∀ x ∈ (p3CommWitnesses.map Prod.fst).take 8, ∀ y : P3Bit,
      p3Z2Pred (x * y * x⁻¹ * y⁻¹) = true := by decide +kernel

private lemma p3_comm_in_z2_part2 :
    ∀ x ∈ (p3CommWitnesses.map Prod.fst).drop 8, ∀ y : P3Bit,
      p3Z2Pred (x * y * x⁻¹ * y⁻¹) = true := by decide +kernel

private lemma witness_P3Bit : HasWitness P3Bit 8 1 1 := by
  have hcle : Subgroup.centralizer (commutator P3Bit : Set P3Bit) ≤ p3Z2Sub := by
    intro x hx
    have h9 : (P3Bit.mk true false false true false false false) ∈ commutator P3Bit := by
      rw [← P3Bit.psi_ker_eq_commutator]; ext i; fin_cases i <;> decide
    have h36 : (P3Bit.mk false false true false false true false) ∈ commutator P3Bit := by
      rw [← P3Bit.psi_ker_eq_commutator]; ext i; fin_cases i <;> decide
    have h3 : (P3Bit.mk true true false false false false false) ∈ commutator P3Bit := by
      rw [← P3Bit.psi_ker_eq_commutator]; ext i; fin_cases i <;> decide
    have hchk : ∀ y : P3Bit,
        (P3Bit.mk true false false true false false false) * y = y * (P3Bit.mk true false false true false false false) →
        (P3Bit.mk false false true false false true false) * y = y * (P3Bit.mk false false true false false true false) →
        (P3Bit.mk true true false false false false false) * y = y * (P3Bit.mk true true false false false false false) → p3Z2Pred y = true := by decide +kernel
    exact hchk x (Subgroup.mem_centralizer_iff.mp hx _ h9)
      (Subgroup.mem_centralizer_iff.mp hx _ h36)
      (Subgroup.mem_centralizer_iff.mp hx _ h3)
  have hcm_le : (⁅commutator P3Bit, (⊤ : Subgroup P3Bit)⁆ : Subgroup P3Bit) ≤ p3Z2Sub := by
    rw [Subgroup.commutator_le]
    intro a ha b _
    rw [← P3Bit.psi_ker_eq_commutator] at ha
    have hab : a.h1b = false ∧ a.h2b = false ∧ a.h3b = false := by
      have h0 : P3Bit.h1 a = 1 := congrFun ha 0
      have h1 : P3Bit.h2 a = 1 := congrFun ha 1
      have h2 : P3Bit.h3 a = 1 := congrFun ha 2
      refine ⟨?_, ?_, ?_⟩
      · simpa [P3Bit.h1_apply, c2ToBool_boolToC2, c2ToBool_one] using congrArg c2ToBool h0
      · simpa [P3Bit.h2_apply, c2ToBool_boolToC2, c2ToBool_one] using congrArg c2ToBool h1
      · simpa [P3Bit.h3_apply, c2ToBool_boolToC2, c2ToBool_one] using congrArg c2ToBool h2
    have hmem : a ∈ p3CommWitnesses.map Prod.fst := by
      have hchk : ∀ x : P3Bit, (x.h1b = false ∧ x.h2b = false ∧ x.h3b = false) →
          x ∈ p3CommWitnesses.map Prod.fst := by decide +kernel
      exact hchk a hab
    have hsplit : a ∈ (p3CommWitnesses.map Prod.fst).take 8 ∨
        a ∈ (p3CommWitnesses.map Prod.fst).drop 8 := by
      rw [← List.mem_append, List.take_append_drop]
      exact hmem
    rcases hsplit with h1 | h2
    · exact p3_comm_in_z2_part1 a h1 b
    · exact p3_comm_in_z2_part2 a h2 b
  have hc4 : centralizerOrder (commutator P3Bit) ≤ 4 :=
    (Subgroup.card_le_of_le hcle).trans card_p3Z2Sub.le
  have hd4 : commutatorOrder (commutator P3Bit) ≤ 4 :=
    (Subgroup.card_le_of_le hcm_le).trans card_p3Z2Sub.le
  refine ⟨commutator P3Bit, inferInstance, hc4, ?_⟩
  rw [pow_one, pow_one]
  change commutatorOrder (commutator P3Bit) * centralizerOrder (commutator P3Bit) ≤ 16
  nlinarith

/- Part 4b: Generic witness helpers for subgroups of `P3Bit` -/

private def noDupP3 : List P3Bit → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => x == y)) && noDupP3 xs

private lemma nodup_of_noDupP3 : ∀ l : List P3Bit, noDupP3 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [noDupP3, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl, nodup_of_noDupP3 xs h.2⟩

private def checkCommList (p : P3Bit → Bool) (ws : List (P3Bit × P3Bit × P3Bit)) : Bool :=
  ws.all (fun t => p t.2.1 && p t.2.2 &&
    (P3Bit.mul (P3Bit.mul (P3Bit.mul t.2.1 t.2.2) (P3Bit.inv t.2.1)) (P3Bit.inv t.2.2) == t.1))

private lemma hmem_of_checkCommList (p : P3Bit → Bool) (ws : List (P3Bit × P3Bit × P3Bit))
    (h : checkCommList p ws = true) :
    ∀ t ∈ ws, p t.2.1 = true ∧ p t.2.2 = true ∧
      t.2.1 * t.2.2 * t.2.1⁻¹ * t.2.2⁻¹ = t.1 := by
  intro t ht
  have h1 := List.all_eq_true.mp h t ht
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

private lemma comm_card_ge_of_witnesses (K : Subgroup P3Bit) (p : P3Bit → Bool)
    (hp : ∀ x, x ∈ K ↔ p x = true)
    (ws : List (P3Bit × P3Bit × P3Bit))
    (hnd : (ws.map Prod.fst).Nodup)
    (hmem : ∀ t ∈ ws, p t.2.1 = true ∧ p t.2.2 = true ∧
      t.2.1 * t.2.2 * t.2.1⁻¹ * t.2.2⁻¹ = t.1) :
    ws.length ≤ Nat.card (commutator K) := by
  classical
  let f : Fin ws.length → commutator K := fun i =>
    let t := ws.get i
    have ht : t ∈ ws := List.get_mem ws i
    have h := hmem t ht
    ⟨⟨t.1, h.2.2 ▸ K.mul_mem (K.mul_mem (K.mul_mem ((hp _).mpr h.1) ((hp _).mpr h.2.1))
      (K.inv_mem ((hp _).mpr h.1))) (K.inv_mem ((hp _).mpr h.2.1))⟩, by
      have hcm : (⟨t.2.1, (hp _).mpr h.1⟩ : K) * ⟨t.2.2, (hp _).mpr h.2.1⟩ *
          (⟨t.2.1, (hp _).mpr h.1⟩ : K)⁻¹ * (⟨t.2.2, (hp _).mpr h.2.1⟩ : K)⁻¹ ∈ commutator K :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      convert hcm using 1
      exact Subtype.ext h.2.2.symm⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hval : (ws.get i).1 = (ws.get j).1 := congrArg (fun x : commutator K => x.1.1) hij
    have hmap : (ws.map Prod.fst).get (i.cast (List.length_map _).symm) =
        (ws.map Prod.fst).get (j.cast (List.length_map _).symm) := by
      simpa using hval
    have heq := List.Nodup.get_inj_iff hnd |>.mp hmap
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  simpa using Nat.card_le_card_of_injective f hfinj

private lemma card_quot_commutator_le_of_witnesses (K : Subgroup P3Bit) (p : P3Bit → Bool)
    (hp : ∀ x, x ∈ K ↔ p x = true)
    (hKcard : Nat.card K = m)
    (ws : List (P3Bit × P3Bit × P3Bit))
    (hnd : noDupP3 (ws.map Prod.fst) = true)
    (hmem : checkCommList p ws = true)
    (hdiv : m ≤ 8 * ws.length) :
    Nat.card (K ⧸ commutator K) ≤ 8 := by
  have hpos : 0 < Nat.card K := by
    rw [Nat.card_pos_iff]; exact ⟨⟨1, K.one_mem⟩, inferInstance⟩
  have hle := comm_card_ge_of_witnesses K p hp ws (nodup_of_noDupP3 _ hnd) (hmem_of_checkCommList p ws hmem)
  have hlag := (commutator K).card_mul_index
  change Nat.card (commutator K) * Nat.card (K ⧸ commutator K) = Nat.card K at hlag
  rw [hKcard] at hlag hpos
  nlinarith

private lemma center_card_le_two_of_witnesses (K : Subgroup P3Bit) (p : P3Bit → Bool)
    (hp : ∀ x, x ∈ K ↔ p x = true) (a b : P3Bit)
    (ha : p a = true) (hb : p b = true)
    (hchk : ∀ x : P3Bit, p x = true → a * x = x * a → b * x = x * b →
      x = 1 ∨ x = (P3Bit.mk true true false true true false false)) :
    Nat.card (Subgroup.center K) ≤ 2 := by
  let f : Subgroup.center K → Bool := fun x => decide (x.1.1 = (P3Bit.mk true true false true true false false))
  have hfinj : Function.Injective f := by
    intro ⟨⟨x, hxK⟩, hxZ⟩ ⟨⟨y, hyK⟩, hyZ⟩ hxy
    have hxa : a * x = x * a :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hxZ ⟨a, (hp a).mpr ha⟩)
    have hxb : b * x = x * b :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hxZ ⟨b, (hp b).mpr hb⟩)
    have hya : a * y = y * a :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hyZ ⟨a, (hp a).mpr ha⟩)
    have hyb : b * y = y * b :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hyZ ⟨b, (hp b).mpr hb⟩)
    have hne : (1 : P3Bit) ≠ (P3Bit.mk true true false true true false false) := by decide
    rcases hchk x ((hp x).mp hxK) hxa hxb with rfl | rfl <;>
    rcases hchk y ((hp y).mp hyK) hya hyb with rfl | rfl
    · rfl
    · simp only [f, hne, decide_false, decide_true] at hxy; exact absurd hxy (by decide)
    · simp only [f, hne, decide_false, decide_true] at hxy; exact absurd hxy (by decide)
    · rfl
  simpa using Nat.card_le_card_of_injective f hfinj

private lemma ker_le_ab2Kill_of_witnesses {d : ℕ} (M : Subgroup P3Bit) (p : P3Bit → Bool)
    (hp : ∀ x, x ∈ M ↔ p x = true)
    (Ψ : M →* (Fin d → EightC2))
    (q : P3Bit → Bool)
    (hq : ∀ x (hx : x ∈ M), Ψ ⟨x, hx⟩ = 1 ↔ q x = true)
    (ws : List (P3Bit × Bool × P3Bit × P3Bit))
    (hcov : ∀ x : P3Bit, p x = true → q x = true →
      ∃ t ∈ ws, t.1 = x ∧ p t.2.2.1 = true ∧
        if t.2.1 then t.2.2.1 * t.2.2.1 = t.1
        else p t.2.2.2 = true ∧ t.2.2.1 * t.2.2.2 * t.2.2.1⁻¹ * t.2.2.2⁻¹ = t.1) :
    Ψ.ker ≤ ab2Kill M := by
  intro ⟨x, hxM⟩ hxKer
  have hqx : q x = true := (hq x hxM).mp hxKer
  obtain ⟨t, _, rfl, ht1, ht2⟩ := hcov x ((hp x).mp hxM) hqx
  cases hsq : t.2.1
  · simp only [hsq, Bool.false_eq_true, ↓reduceIte] at ht2
    have hcm := comm_mem_ab2Kill (⟨t.2.2.1, (hp _).mpr ht1⟩ : M) ⟨t.2.2.2, (hp _).mpr ht2.1⟩
    convert hcm using 1
    exact Subtype.ext ht2.2.symm
  · simp only [hsq, ↓reduceIte] at ht2
    have hsqM := mul_self_mem_ab2Kill (⟨t.2.2.1, (hp _).mpr ht1⟩ : M)
    convert hsqM using 1
    exact Subtype.ext ht2.symm

private def BitTransitive (K : Subgroup P3Bit) : Prop :=
  ∀ pt : Bool × Bool × Bool, ∃ x ∈ K, actBit x (false, false, false) = pt

private lemma bitTransitive_of_pretransitive (K : Subgroup (IteratedWreathProduct EightC2 3))
    (hK : MulAction.IsPretransitive (K.map (iteratedWreathToPermHom EightC2 3)) EightPoints) :
    BitTransitive (K.map p3Equiv.toMonoidHom) := by
  intro pt
  obtain ⟨⟨σ, w, hwK, rfl⟩, hσ⟩ := hK.exists_smul_eq (ptsEquiv.symm (false, false, false)) (ptsEquiv.symm pt)
  refine ⟨p3Equiv w, ⟨w, hwK, rfl⟩, ?_⟩
  have hact := actBit_eq w (ptsEquiv.symm (false, false, false))
  rw [ptsEquiv.apply_symm_apply] at hact
  rw [← hact]
  change ptsEquiv (iteratedWreathToPermHom EightC2 3 w (ptsEquiv.symm (false, false, false))) = pt
  have hσ' : iteratedWreathToPermHom EightC2 3 w (ptsEquiv.symm (false, false, false)) = ptsEquiv.symm pt := hσ
  rw [hσ', ptsEquiv.apply_symm_apply]

private lemma not_bitTransitive_of_missing (K : Subgroup P3Bit) (p : P3Bit → Bool)
    (hp : ∀ x, x ∈ K ↔ p x = true) (target : Bool × Bool × Bool)
    (hmiss : ∀ x : P3Bit, p x = true → actBit x (false, false, false) ≠ target) :
    ¬ BitTransitive K := by
  intro htr
  obtain ⟨x, hxK, hx⟩ := htr target
  exact hmiss x ((hp x).mp hxK) hx

/- Part 4c: Maximal subgroups `M_1..M_7` and all order-32 transitive subgroups -/

private def mPred (c1 c2 c3 : Bool) (a : P3Bit) : Bool :=
  !xor (if c1 then a.h1b else false) (xor (if c2 then a.h2b else false) (if c3 then a.h3b else false))

private lemma linHom_psi_ker_iff (c : Fin 3 → Bool) (a : P3Bit) :
    a ∈ (linHom P3Bit.psi c).ker ↔ mPred (c 0) (c 1) (c 2) a = true := by
  rw [MonoidHom.mem_ker]
  change (∏ i : Fin 3, if c i then P3Bit.psi a i else 1) = 1 ↔ _
  rw [Fin.prod_univ_three]
  have h0 : P3Bit.psi a 0 = boolToC2 a.h1b := rfl
  have h1 : P3Bit.psi a 1 = boolToC2 a.h2b := rfl
  have h2 : P3Bit.psi a 2 = boolToC2 a.h3b := rfl
  rw [h0, h1, h2]
  have hite : ∀ (b x : Bool), (if b then boolToC2 x else 1) = boolToC2 (if b then x else false) := by
    intro b x; cases b <;> rfl
  rw [hite, hite, hite, ← boolToC2_xor, ← boolToC2_xor, Bool.xor_assoc]
  constructor
  · intro h
    have h0' := congrArg c2ToBool h
    rw [c2ToBool_boolToC2, c2ToBool_one] at h0'
    simp only [mPred, h0']
    rfl
  · intro h
    simp only [mPred, Bool.not_eq_true'] at h
    rw [h]; rfl

-- Special order-32 subgroup K04 = ker(h1) ∩ ker(h2)
private def k04Pred (a : P3Bit) : Bool := !a.h1b && !a.h2b

private lemma k04_comm_mem (a b : P3Bit) (ha : k04Pred a = true) (hb : k04Pred b = true) :
    a * b * a⁻¹ * b⁻¹ = 1 ∨ a * b * a⁻¹ * b⁻¹ = (P3Bit.mk true true false true true false false) := by
  -- Fast pure algebraic proof: in k04, b5 = b2 and b4 = xor b0 (xor b1 b3)
  have ha1 : a.h1b = false := by simpa [k04Pred] using (Bool.and_eq_true _ _ |>.mp ha).1
  have ha2 : a.h2b = false := by simpa [k04Pred] using (Bool.and_eq_true _ _ |>.mp ha).2
  have hb1 : b.h1b = false := by simpa [k04Pred] using (Bool.and_eq_true _ _ |>.mp hb).1
  have hb2 : b.h2b = false := by simpa [k04Pred] using (Bool.and_eq_true _ _ |>.mp hb).2
  have ha5 : a.b5 = a.b2 := by
    unfold P3Bit.h2b at ha2; cases h1 : a.b2 <;> cases h2 : a.b5 <;> simp_all
  have hb5 : b.b5 = b.b2 := by
    unfold P3Bit.h2b at hb2; cases h1 : b.b2 <;> cases h2 : b.b5 <;> simp_all
  have ha4 : a.b4 = xor a.b0 (xor a.b1 a.b3) := by
    unfold P3Bit.h1b at ha1
    cases h0 : a.b0 <;> cases h1 : a.b1 <;> cases h3 : a.b3 <;> cases h4 : a.b4 <;> simp_all
  have hb4 : b.b4 = xor b.b0 (xor b.b1 b.b3) := by
    unfold P3Bit.h1b at hb1
    cases h0 : b.b0 <;> cases h1 : b.b1 <;> cases h3 : b.b3 <;> cases h4 : b.b4 <;> simp_all
  cases a with | mk a0 a1 a2 a3 a4 a5 a6 =>
  cases b with | mk b0 b1 b2 b3 b4 b5 b6 =>
  dsimp only at ha5 hb5 ha4 hb4
  rw [ha5, hb5, ha4, hb4]
  have hcheck : ∀ (x0 x1 x2 x3 x6 y0 y1 y2 y3 y6 : Bool),
      let u : P3Bit := ⟨x0, x1, x2, x3, xor x0 (xor x1 x3), x2, x6⟩
      let v : P3Bit := ⟨y0, y1, y2, y3, xor y0 (xor y1 y3), y2, y6⟩
      u * v * u⁻¹ * v⁻¹ = 1 ∨ u * v * u⁻¹ * v⁻¹ = (P3Bit.mk true true false true true false false) := by decide +kernel
  exact hcheck a0 a1 a2 a3 a6 b0 b1 b2 b3 b6

private lemma k04_props (K : Subgroup P3Bit) (hp : ∀ x, x ∈ K ↔ k04Pred x = true) :
    Nat.card (commutator K) ≤ 2 ∧ Nat.card (Subgroup.center K) ≤ 2 := by
  have h27K : (P3Bit.mk true true false true true false false) ∈ K := (hp _).mpr (by decide)
  let g27 : K := ⟨(P3Bit.mk true true false true true false false), h27K⟩
  constructor
  · have hle : commutator K ≤ Subgroup.zpowers g27 := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
      rw [SetLike.mem_coe, commutatorElement_def]
      rcases k04_comm_mem a b ((hp a).mp ha) ((hp b).mp hb) with h1 | h27
      · have : (⟨a, ha⟩ : K) * ⟨b, hb⟩ * (⟨a, ha⟩ : K)⁻¹ * (⟨b, hb⟩ : K)⁻¹ = 1 := Subtype.ext h1
        rw [this]; exact Subgroup.one_mem _
      · have : (⟨a, ha⟩ : K) * ⟨b, hb⟩ * (⟨a, ha⟩ : K)⁻¹ * (⟨b, hb⟩ : K)⁻¹ = g27 := Subtype.ext h27
        rw [this]; exact Subgroup.mem_zpowers _
    have h27sq : g27 ^ 2 = 1 := Subtype.ext (show (P3Bit.mk true true false true true false false) ^ 2 = 1 by decide)
    calc Nat.card (commutator K)
        ≤ Nat.card (Subgroup.zpowers g27) := Subgroup.card_le_of_le hle
      _ = orderOf g27 := Nat.card_zpowers _
      _ ≤ 2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h27sq)
  · let f : Subgroup.center K → Bool := fun x => decide (x.1.1 = (P3Bit.mk true true false true true false false))
    have hfinj : Function.Injective f := by
      intro ⟨⟨x, hxK⟩, hxZ⟩ ⟨⟨y, hyK⟩, hyZ⟩ hxy
      have hchk : ∀ u : P3Bit, k04Pred u = true →
          (P3Bit.mk true true false false false false false) * u = u * (P3Bit.mk true true false false false false false) →
          (P3Bit.mk true false false true false false false) * u = u * (P3Bit.mk true false false true false false false) →
          (P3Bit.mk false false true false false true false) * u = u * (P3Bit.mk false false true false false true false) →
          (P3Bit.mk false false false false false false true) * u = u * (P3Bit.mk false false false false false false true) →
          u = 1 ∨ u = (P3Bit.mk true true false true true false false) := by decide +kernel
      have h3 : k04Pred ((P3Bit.mk true true false false false false false)) = true := by decide
      have h9 : k04Pred ((P3Bit.mk true false false true false false false)) = true := by decide
      have h36 : k04Pred ((P3Bit.mk false false true false false true false)) = true := by decide
      have h64 : k04Pred ((P3Bit.mk false false false false false false true)) = true := by decide
      have hx := hchk x ((hp x).mp hxK)
        (congrArg Subtype.val (Subgroup.mem_center_iff.mp hxZ ⟨_, (hp _).mpr h3⟩))
        (congrArg Subtype.val (Subgroup.mem_center_iff.mp hxZ ⟨_, (hp _).mpr h9⟩))
        (congrArg Subtype.val (Subgroup.mem_center_iff.mp hxZ ⟨_, (hp _).mpr h36⟩))
        (congrArg Subtype.val (Subgroup.mem_center_iff.mp hxZ ⟨_, (hp _).mpr h64⟩))
      have hy := hchk y ((hp y).mp hyK)
        (congrArg Subtype.val (Subgroup.mem_center_iff.mp hyZ ⟨_, (hp _).mpr h3⟩))
        (congrArg Subtype.val (Subgroup.mem_center_iff.mp hyZ ⟨_, (hp _).mpr h9⟩))
        (congrArg Subtype.val (Subgroup.mem_center_iff.mp hyZ ⟨_, (hp _).mpr h36⟩))
        (congrArg Subtype.val (Subgroup.mem_center_iff.mp hyZ ⟨_, (hp _).mpr h64⟩))
      have hne : (1 : P3Bit) ≠ (P3Bit.mk true true false true true false false) := by decide
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · simp only [f, hne, decide_false, decide_true] at hxy; exact absurd hxy (by decide)
      · simp only [f, hne, decide_false, decide_true] at hxy; exact absurd hxy (by decide)
      · rfl
    simpa using Nat.card_le_card_of_injective f hfinj

-- Generic hom builder for M_i (d = 3 or d = 2)
private def bitHom (f : P3Bit → Bool) (M : Subgroup P3Bit) (p : P3Bit → Bool)
    (hp : ∀ x, x ∈ M ↔ p x = true)
    (h1 : f 1 = false)
    (hmul : ∀ a b : P3Bit, p a = true → p b = true → f (a * b) = xor (f a) (f b)) :
    M →* EightC2 where
  toFun x := boolToC2 (f x.1)
  map_one' := by change boolToC2 (f 1) = 1; rw [h1]; rfl
  map_mul' a b := by
    rw [← boolToC2_xor]
    congr 1
    exact hmul a.1 b.1 ((hp a.1).mp a.2) ((hp b.1).mp b.2)

private lemma bitHom_apply (f : P3Bit → Bool) (M : Subgroup P3Bit) (p : P3Bit → Bool)
    (hp : ∀ x, x ∈ M ↔ p x = true)
    (h1 : f 1 = false)
    (hmul : ∀ a b : P3Bit, p a = true → p b = true → f (a * b) = xor (f a) (f b))
    (x : M) : bitHom f M p hp h1 hmul x = boolToC2 (f x.1) := rfl

private lemma bitHom_f3_mul (a b : P3Bit) (_ha : mPred true false false a = true)
    (hb : mPred true false false b = true) :
    xor (a * b).b0 (a * b).b1 = xor (xor a.b0 a.b1) (xor b.b0 b.b1) := by
  cases a with | mk a0 a1 a2 a3 a4 a5 a6 =>
  cases b with | mk b0 b1 b2 b3 b4 b5 b6 =>
  have hbeq : xor b3 b4 = xor b0 b1 := by
    simp only [mPred, P3Bit.h1b] at hb
    cases b0 <;> cases b1 <;> cases b3 <;> cases b4 <;> simp_all
  change xor (P3Bit.mul ⟨a0, a1, a2, a3, a4, a5, a6⟩ ⟨b0, b1, b2, b3, b4, b5, b6⟩).b0
    (P3Bit.mul ⟨a0, a1, a2, a3, a4, a5, a6⟩ ⟨b0, b1, b2, b3, b4, b5, b6⟩).b1 = _
  cases a6 <;> cases a2 <;>
  simp only [P3Bit.mul, P3Bit.mk2, P3Bit.lo, P3Bit.hi, P2Bit.mul, Bool.false_eq_true, ↓reduceIte]
  · exact xor2_comm a0 a1 b0 b1
  · rw [xor2_comm]; congr 1; exact Bool.xor_comm b1 b0
  · rw [xor2_comm, hbeq]
  · rw [xor2_comm, Bool.xor_comm b4 b3, hbeq]

private lemma bitHom_f4_mul (a b : P3Bit) (_ha : mPred false true false a = true)
    (hb : mPred false true false b = true) :
    (a * b).b2 = xor a.b2 b.b2 := by
  cases a with | mk a0 a1 a2 a3 a4 a5 a6 =>
  cases b with | mk b0 b1 b2 b3 b4 b5 b6 =>
  have hbeq : b5 = b2 := by
    simp only [mPred, P3Bit.h2b] at hb
    cases b2 <;> cases b5 <;> simp_all
  change (P3Bit.mul ⟨a0, a1, a2, a3, a4, a5, a6⟩ ⟨b0, b1, b2, b3, b4, b5, b6⟩).b2 = _
  cases a6 <;>
  simp only [P3Bit.mul, P3Bit.mk2, P3Bit.lo, P3Bit.hi, P2Bit.mul, Bool.false_eq_true, ↓reduceIte, hbeq]

private lemma bitHom_f7_mul (a b : P3Bit) (_ha : mPred true true false a = true)
    (hb : mPred true true false b = true) :
    xor (a * b).b0 (xor (a * b).b1 (a * b).b2) =
      xor (xor a.b0 (xor a.b1 a.b2)) (xor b.b0 (xor b.b1 b.b2)) := by
  cases a with | mk a0 a1 a2 a3 a4 a5 a6 =>
  cases b with | mk b0 b1 b2 b3 b4 b5 b6 =>
  have hbeq : xor b3 (xor b4 b5) = xor b0 (xor b1 b2) := by
    simp only [mPred, P3Bit.h1b, P3Bit.h2b] at hb
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp_all
  change xor (P3Bit.mul ⟨a0, a1, a2, a3, a4, a5, a6⟩ ⟨b0, b1, b2, b3, b4, b5, b6⟩).b0
    (xor (P3Bit.mul ⟨a0, a1, a2, a3, a4, a5, a6⟩ ⟨b0, b1, b2, b3, b4, b5, b6⟩).b1
      (P3Bit.mul ⟨a0, a1, a2, a3, a4, a5, a6⟩ ⟨b0, b1, b2, b3, b4, b5, b6⟩).b2) = _
  have h3 : ∀ x0 x1 x2 y0 y1 y2 : Bool,
      xor (xor x0 y0) (xor (xor x1 y1) (xor x2 y2)) = xor (xor x0 (xor x1 x2)) (xor y0 (xor y1 y2)) := by
    decide
  cases a6 <;> cases a2 <;>
  simp only [P3Bit.mul, P3Bit.mk2, P3Bit.lo, P3Bit.hi, P2Bit.mul, Bool.false_eq_true, ↓reduceIte]
  · exact h3 a0 a1 false b0 b1 b2
  · rw [h3]; congr 1; cases b0 <;> cases b1 <;> cases b2 <;> rfl
  · rw [h3, hbeq]
  · rw [h3]; rw [← hbeq]; cases b3 <;> cases b4 <;> cases b5 <;> rfl

-- Witness lists from probes/part4_data.lean
private def m1Ab2W : List (P3Bit × Bool × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), true, (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), true, (P3Bit.mk true false true true false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false false false true true false false), true, (P3Bit.mk true false false true false true false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false true true false false), true, (P3Bit.mk true false true true false true false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false false true false false true false), true, (P3Bit.mk false false true false false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true true false false true false), true, (P3Bit.mk true false true true false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false false true true true true false), true, (P3Bit.mk false true true true false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true true true true true false), true, (P3Bit.mk true true true false false false true), (P3Bit.mk false false false false false false false))]
private def m1Cm8 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk false false true false false false false), (P3Bit.mk true false false true false false false)), ((P3Bit.mk false false false true true false false), (P3Bit.mk true false false true false false false), (P3Bit.mk false false false false false true false)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk false false true false false true false), (P3Bit.mk false false true false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk true true true false false true false), (P3Bit.mk true true true false false false false), (P3Bit.mk true false false true false false true)), ((P3Bit.mk false false true true true true false), (P3Bit.mk false false true false false false false), (P3Bit.mk true false false true false false true)), ((P3Bit.mk true true true true true true false), (P3Bit.mk true true true false false false false), (P3Bit.mk false false false false false false true))]
private def m1Sub1Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk false false true false false true false), (P3Bit.mk false false true false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk true true true true true true false), (P3Bit.mk true true true false false false false), (P3Bit.mk false false false false false false true))]
private def m1Sub3Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk false false true false false true false), (P3Bit.mk true false true true false false false), (P3Bit.mk true false true true false false true)), ((P3Bit.mk true true true true true true false), (P3Bit.mk true false true true false false false), (P3Bit.mk false false false false false false true))]
private def m1Sub5Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk true false false true false false true)), ((P3Bit.mk true true true false false true false), (P3Bit.mk true true true false false false false), (P3Bit.mk true false false true false false true)), ((P3Bit.mk false false true true true true false), (P3Bit.mk false false true false false false false), (P3Bit.mk true false false true false false true))]
private def m1Sub6Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk true false false true false false false), (P3Bit.mk false false true false false false true)), ((P3Bit.mk false false false true true false false), (P3Bit.mk true false false true false false false), (P3Bit.mk false false false false false true true)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk false false true false false false true))]
private def m1Sub7Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk false false true false false false true)), ((P3Bit.mk true true true false false true false), (P3Bit.mk true false true true false false false), (P3Bit.mk true false false true false false true)), ((P3Bit.mk false false true true true true false), (P3Bit.mk true false true true false false false), (P3Bit.mk false false true false false false true))]

private def m2Ab2W : List (P3Bit × Bool × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), true, (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), true, (P3Bit.mk true false true false false true false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true false false true false false false), true, (P3Bit.mk true false false false false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false true false true false false false), true, (P3Bit.mk false true true false false true true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true false false false true false false), true, (P3Bit.mk true false true false false true true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false true false false true false false), true, (P3Bit.mk false true false false false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false false false true true false false), true, (P3Bit.mk false false true true false true false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false true true false false), true, (P3Bit.mk true false true true false true false), (P3Bit.mk false false false false false false false))]
private def m2Cm8 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk true false false false false false false), (P3Bit.mk false false true false false true false)), ((P3Bit.mk true false false true false false false), (P3Bit.mk true false false false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk false true false true false false false), (P3Bit.mk false true false false false false false), (P3Bit.mk false false true false false true true)), ((P3Bit.mk true false false false true false false), (P3Bit.mk true false false false false false false), (P3Bit.mk false false true false false true true)), ((P3Bit.mk false true false false true false false), (P3Bit.mk false true false false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk false false false true true false false), (P3Bit.mk false false false true false false false), (P3Bit.mk false false true false false true false)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk false false false false false false true))]
private def m2Sub3Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true false false true false false false), (P3Bit.mk true false true false false true false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk false true false false true false false), (P3Bit.mk true false true false false true false), (P3Bit.mk true false false true false false true)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk false false false false false false true))]
private def m2Sub6Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk false false true false false true false), (P3Bit.mk true false false false false false true)), ((P3Bit.mk false false false true true false false), (P3Bit.mk false false true false false true false), (P3Bit.mk false false false true false false true)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk true false false false false false true))]
private def m2Sub7Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false true false true false false false), (P3Bit.mk true false true false false true false), (P3Bit.mk true false false false false false true)), ((P3Bit.mk true false false false true false false), (P3Bit.mk true false true false false true false), (P3Bit.mk false false false true false false true)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk true false false false false false true))]

private def m3Ab2W : List (P3Bit × Bool × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), true, (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), true, (P3Bit.mk true false true false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false false false true true false false), true, (P3Bit.mk false false false true false true false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false true true false false), true, (P3Bit.mk true false true true false true false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true false true true false true false), true, (P3Bit.mk true false true false false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false true true true false true false), true, (P3Bit.mk false false true true false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true false true false true true false), true, (P3Bit.mk true true true true false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false true true false true true false), true, (P3Bit.mk false true true false false false true), (P3Bit.mk false false false false false false false))]
private def m3Cm8 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk true false true false false false false), (P3Bit.mk true false false true false false false)), ((P3Bit.mk false false false true true false false), (P3Bit.mk true false false true false false false), (P3Bit.mk true false false false false true false)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk true false true true false true false), (P3Bit.mk true false true false false false false), (P3Bit.mk true false false true false false true)), ((P3Bit.mk false true true true false true false), (P3Bit.mk false true true false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk true false true false true true false), (P3Bit.mk true false true false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk false true true false true true false), (P3Bit.mk false true true false false false false), (P3Bit.mk true false false true false false true))]
private def m3Sub1Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk false true true true false true false), (P3Bit.mk false true true false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk true false true false true true false), (P3Bit.mk true false true false false false false), (P3Bit.mk false false false false false false true))]
private def m3Sub3Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk false true true true false true false), (P3Bit.mk false false true true false false false), (P3Bit.mk false false false false false false true)), ((P3Bit.mk true false true false true true false), (P3Bit.mk false false true true false false false), (P3Bit.mk false false true true false false true))]
private def m3Sub5Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk true false false true false false true)), ((P3Bit.mk true false true true false true false), (P3Bit.mk true false true false false false false), (P3Bit.mk true false false true false false true)), ((P3Bit.mk false true true false true true false), (P3Bit.mk false true true false false false false), (P3Bit.mk true false false true false false true))]
private def m3Sub6Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk true false false true false false false), (P3Bit.mk true false true false false false true)), ((P3Bit.mk false false false true true false false), (P3Bit.mk true false false true false false false), (P3Bit.mk true false false false false true true)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk true false true false false false true))]
private def m3Sub7Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk true false true false false false true)), ((P3Bit.mk true false true true false true false), (P3Bit.mk false false true true false false false), (P3Bit.mk true false true false false false true)), ((P3Bit.mk false true true false true true false), (P3Bit.mk false false true true false false false), (P3Bit.mk true false false true false false true))]

private def m5Ab2W : List (P3Bit × Bool × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), true, (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), true, (P3Bit.mk true false true true false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true false false true false false false), true, (P3Bit.mk true false false false false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false true false true false false false), true, (P3Bit.mk false true true false false true true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true false false false true false false), true, (P3Bit.mk true false true false false true true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false true false false true false false), true, (P3Bit.mk false true false false false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false false false true true false false), true, (P3Bit.mk true false false true false true false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false true true false false), true, (P3Bit.mk true false true true false true false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false false true false false true false), false, (P3Bit.mk false false true false false false false), (P3Bit.mk true false false false false false true)), ((P3Bit.mk true true true false false true false), false, (P3Bit.mk true true true false false false false), (P3Bit.mk false false false true false false true)), ((P3Bit.mk true false true true false true false), true, (P3Bit.mk true false true false false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false true true true false true false), true, (P3Bit.mk false false true true false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true false true false true true false), true, (P3Bit.mk true true true true false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false true true false true true false), true, (P3Bit.mk false true true false false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false false true true true true false), false, (P3Bit.mk false false true false false false false), (P3Bit.mk false false false true false false true)), ((P3Bit.mk true true true true true true false), false, (P3Bit.mk true true true false false false false), (P3Bit.mk true false false false false false true))]
private def m5Cm8 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk false false true false false false false), (P3Bit.mk true false false true false false false)), ((P3Bit.mk false false false true true false false), (P3Bit.mk true false false true false false false), (P3Bit.mk false false false false false true false)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk true false false false false false true)), ((P3Bit.mk false false true false false true false), (P3Bit.mk false false true false false false false), (P3Bit.mk true false false false false false true)), ((P3Bit.mk true true true false false true false), (P3Bit.mk true true true false false false false), (P3Bit.mk false false false true false false true)), ((P3Bit.mk false false true true true true false), (P3Bit.mk false false true false false false false), (P3Bit.mk false false false true false false true)), ((P3Bit.mk true true true true true true false), (P3Bit.mk true true true false false false false), (P3Bit.mk true false false false false false true))]
private def m5Sub2Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk false false true false false true false), (P3Bit.mk true false false false false false true)), ((P3Bit.mk false false false true true false false), (P3Bit.mk false false true false false true false), (P3Bit.mk false false false true false false true)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk true false false false false false true))]
private def m5Sub3Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk true false false true false false false), (P3Bit.mk true false true false false false true)), ((P3Bit.mk false false false true true false false), (P3Bit.mk true false false true false false false), (P3Bit.mk true false false false false true true)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk true false true false false false true))]

private def m6Ab2W : List (P3Bit × Bool × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), true, (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), true, (P3Bit.mk true false true false false true false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true false false true false false false), false, (P3Bit.mk true false false false false false false), (P3Bit.mk false false true false false false true)), ((P3Bit.mk false true false true false false false), false, (P3Bit.mk false true false false false false false), (P3Bit.mk false false false false false true true)), ((P3Bit.mk true false false false true false false), false, (P3Bit.mk true false false false false false false), (P3Bit.mk false false false false false true true)), ((P3Bit.mk false true false false true false false), false, (P3Bit.mk false true false false false false false), (P3Bit.mk false false true false false false true)), ((P3Bit.mk false false false true true false false), true, (P3Bit.mk false false true true false true false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false true true false false), true, (P3Bit.mk true false true true false true false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false false true false false true false), true, (P3Bit.mk false false true false false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true true false false true false), true, (P3Bit.mk true false true true false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true false true true false true false), true, (P3Bit.mk true false true false false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false true true true false true false), true, (P3Bit.mk false false true true false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true false true false true true false), true, (P3Bit.mk true true true true false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false true true false true true false), true, (P3Bit.mk false true true false false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false false true true true true false), true, (P3Bit.mk false true true true false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true true true true true false), true, (P3Bit.mk true true true false false false true), (P3Bit.mk false false false false false false false))]
private def m6Cm8 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk true false false false false false false), (P3Bit.mk false false true false false true false)), ((P3Bit.mk true false false true false false false), (P3Bit.mk true false false false false false false), (P3Bit.mk false false true false false false true)), ((P3Bit.mk false true false true false false false), (P3Bit.mk false true false false false false false), (P3Bit.mk false false false false false true true)), ((P3Bit.mk true false false false true false false), (P3Bit.mk true false false false false false false), (P3Bit.mk false false false false false true true)), ((P3Bit.mk false true false false true false false), (P3Bit.mk false true false false false false false), (P3Bit.mk false false true false false false true)), ((P3Bit.mk false false false true true false false), (P3Bit.mk false false false true false false false), (P3Bit.mk false false true false false true false)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk false false true false false false true))]
private def m6Sub1Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk true false false true false false false), (P3Bit.mk false false true false false false true)), ((P3Bit.mk false false false true true false false), (P3Bit.mk true false false true false false false), (P3Bit.mk false false false false false true true)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk false false true false false false true))]
private def m6Sub3Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk true false false true false false false), (P3Bit.mk true false true false false false true)), ((P3Bit.mk false false false true true false false), (P3Bit.mk true false false true false false false), (P3Bit.mk true false false false false true true)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk true false true false false false true))]

private def m7Ab2W : List (P3Bit × Bool × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), true, (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), true, (P3Bit.mk true false true false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true false false true false false false), true, (P3Bit.mk true false false false false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false true false true false false false), true, (P3Bit.mk false true true false false true true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true false false false true false false), true, (P3Bit.mk true false true false false true true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false true false false true false false), true, (P3Bit.mk false true false false false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false false false true true false false), true, (P3Bit.mk false false false true false true false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false true true false false), true, (P3Bit.mk true false true true false true false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk false false true false false true false), true, (P3Bit.mk false false true false false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true true false false true false), true, (P3Bit.mk true false true true false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true false true true false true false), false, (P3Bit.mk true false true false false false false), (P3Bit.mk false false false true false false true)), ((P3Bit.mk false true true true false true false), false, (P3Bit.mk false true true false false false false), (P3Bit.mk true false false false false false true)), ((P3Bit.mk true false true false true true false), false, (P3Bit.mk true false true false false false false), (P3Bit.mk true false false false false false true)), ((P3Bit.mk false true true false true true false), false, (P3Bit.mk false true true false false false false), (P3Bit.mk false false false true false false true)), ((P3Bit.mk false false true true true true false), true, (P3Bit.mk false true true true false false true), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true true true true true false), true, (P3Bit.mk true true true false false false true), (P3Bit.mk false false false false false false false))]
private def m7Cm8 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk true false true false false false false), (P3Bit.mk true false false true false false false)), ((P3Bit.mk false false false true true false false), (P3Bit.mk true false false true false false false), (P3Bit.mk true false false false false true false)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk true false false false false false true)), ((P3Bit.mk true false true true false true false), (P3Bit.mk true false true false false false false), (P3Bit.mk false false false true false false true)), ((P3Bit.mk false true true true false true false), (P3Bit.mk false true true false false false false), (P3Bit.mk true false false false false false true)), ((P3Bit.mk true false true false true true false), (P3Bit.mk true false true false false false false), (P3Bit.mk true false false false false false true)), ((P3Bit.mk false true true false true true false), (P3Bit.mk false true true false false false false), (P3Bit.mk false false false true false false true))]
private def m7Sub1Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk true false false true false false false), (P3Bit.mk false false true false false false true)), ((P3Bit.mk false false false true true false false), (P3Bit.mk true false false true false false false), (P3Bit.mk false false false false false true true)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk false false true false false false true))]
private def m7Sub2Cm4 : List (P3Bit × P3Bit × P3Bit) :=
  [((P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false), (P3Bit.mk false false false false false false false)), ((P3Bit.mk true true false false false false false), (P3Bit.mk false false true false false true false), (P3Bit.mk true false false false false false true)), ((P3Bit.mk false false false true true false false), (P3Bit.mk false false true false false true false), (P3Bit.mk false false false true false false true)), ((P3Bit.mk true true false true true false false), (P3Bit.mk true true false false false false false), (P3Bit.mk true false false false false false true))]

private lemma handle_M_d3 (M : Subgroup P3Bit) (p : P3Bit → Bool)
    (hp : ∀ x, x ∈ M ↔ p x = true)
    (f0 f1 f2 : P3Bit → Bool)
    (hf0_1 : f0 1 = false) (hf0_m : ∀ a b, p a = true → p b = true → f0 (a * b) = xor (f0 a) (f0 b))
    (hf1_1 : f1 1 = false) (hf1_m : ∀ a b, p a = true → p b = true → f1 (a * b) = xor (f1 a) (f1 b))
    (hf2_1 : f2 1 = false) (hf2_m : ∀ a b, p a = true → p b = true → f2 (a * b) = xor (f2 a) (f2 b))
    (hsurj : ∀ b0 b1 b2 : Bool, ∃ x : P3Bit, p x = true ∧ f0 x = b0 ∧ f1 x = b1 ∧ f2 x = b2)
    (ab2W : List (P3Bit × Bool × P3Bit × P3Bit))
    (hab2 : ∀ x : P3Bit, p x = true → (!f0 x && !f1 x && !f2 x) = true →
      ∃ t ∈ ab2W, t.1 = x ∧ p t.2.2.1 = true ∧
        if t.2.1 then t.2.2.1 * t.2.2.1 = t.1
        else p t.2.2.2 = true ∧ t.2.2.1 * t.2.2.2 * t.2.2.1⁻¹ * t.2.2.2⁻¹ = t.1)
    (K : Subgroup P3Bit) (hKM : K ≤ M) (hKidx : (K.subgroupOf M).index = 2) :
    ∃ (c0 c1 c2 : Bool), (c0 = true ∨ c1 = true ∨ c2 = true) ∧
      ∀ x : P3Bit, x ∈ K ↔ (p x && !xor (if c0 then f0 x else false)
        (xor (if c1 then f1 x else false) (if c2 then f2 x else false))) = true := by
  let φ0 := bitHom f0 M p hp hf0_1 hf0_m
  let φ1 := bitHom f1 M p hp hf1_1 hf1_m
  let φ2 := bitHom f2 M p hp hf2_1 hf2_m
  let Ψ : M →* (Fin 3 → EightC2) :=
    { toFun := fun x => ![φ0 x, φ1 x, φ2 x]
      map_one' := by ext i; fin_cases i <;> simp [map_one]
      map_mul' := fun a b => by ext i; fin_cases i <;> simp [map_mul] }
  have hΨ0 : ∀ x : M, Ψ x 0 = boolToC2 (f0 x.1) := fun _ => rfl
  have hΨ1 : ∀ x : M, Ψ x 1 = boolToC2 (f1 x.1) := fun _ => rfl
  have hΨ2 : ∀ x : M, Ψ x 2 = boolToC2 (f2 x.1) := fun _ => rfl
  have hΨsurj : Function.Surjective Ψ := by
    intro v
    obtain ⟨x, hx, h0, h1, h2⟩ := hsurj (c2ToBool (v 0)) (c2ToBool (v 1)) (c2ToBool (v 2))
    refine ⟨⟨x, (hp x).mpr hx⟩, ?_⟩
    funext i
    fin_cases i
    · change Ψ ⟨x, (hp x).mpr hx⟩ 0 = v 0; rw [hΨ0, h0, boolToC2_c2ToBool]
    · change Ψ ⟨x, (hp x).mpr hx⟩ 1 = v 1; rw [hΨ1, h1, boolToC2_c2ToBool]
    · change Ψ ⟨x, (hp x).mpr hx⟩ 2 = v 2; rw [hΨ2, h2, boolToC2_c2ToBool]
  have hq : ∀ x (hx : x ∈ M), Ψ ⟨x, hx⟩ = 1 ↔ (!f0 x && !f1 x && !f2 x) = true := by
    intro x hx
    constructor
    · intro h
      have h0 : f0 x = false := by
        simpa [hΨ0, c2ToBool_boolToC2, c2ToBool_one] using congrArg c2ToBool (congrFun h 0)
      have h1 : f1 x = false := by
        simpa [hΨ1, c2ToBool_boolToC2, c2ToBool_one] using congrArg c2ToBool (congrFun h 1)
      have h2 : f2 x = false := by
        simpa [hΨ2, c2ToBool_boolToC2, c2ToBool_one] using congrArg c2ToBool (congrFun h 2)
      simp [h0, h1, h2]
    · intro h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      funext i
      fin_cases i
      · change Ψ ⟨x, hx⟩ 0 = 1; rw [hΨ0, h.1.1]; rfl
      · change Ψ ⟨x, hx⟩ 1 = 1; rw [hΨ1, h.1.2]; rfl
      · change Ψ ⟨x, hx⟩ 2 = 1; rw [hΨ2, h.2]; rfl
  have hΨker : Ψ.ker ≤ ab2Kill M :=
    ker_le_ab2Kill_of_witnesses M p hp Ψ (fun x => !f0 x && !f1 x && !f2 x) hq ab2W hab2
  obtain ⟨c, hcne, hKeq⟩ := index_two_eq_linHom_ker Ψ hΨsurj hΨker (K.subgroupOf M) hKidx
  refine ⟨c 0, c 1, c 2, ?_, ?_⟩
  · by_contra h0
    push Not at h0
    apply hcne
    funext i
    fin_cases i <;> simp [h0]
  · intro x
    have hite : ∀ (b y : Bool), (if b then boolToC2 y else 1) = boolToC2 (if b then y else false) := by
      intro b y; cases b <;> rfl
    have hlin : ∀ (hxM : x ∈ M), (⟨x, hxM⟩ : M) ∈ (linHom Ψ c).ker ↔
        xor (if c 0 then f0 x else false)
          (xor (if c 1 then f1 x else false) (if c 2 then f2 x else false)) = false := by
      intro hxM
      rw [MonoidHom.mem_ker]
      change (∏ i : Fin 3, if c i then Ψ ⟨x, hxM⟩ i else 1) = 1 ↔ _
      rw [Fin.prod_univ_three, hΨ0, hΨ1, hΨ2, hite, hite, hite, ← boolToC2_xor, ← boolToC2_xor, Bool.xor_assoc]
      constructor
      · intro h
        simpa [c2ToBool_boolToC2, c2ToBool_one] using congrArg c2ToBool h
      · intro h; rw [h]; rfl
    constructor
    · intro hxK
      have hxM : x ∈ M := hKM hxK
      have hker : (⟨x, hxM⟩ : M) ∈ (linHom Ψ c).ker := by
        rw [← hKeq]; exact hxK
      have hb0 := (hlin hxM).mp hker
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨(hp x).mp hxM, hb0⟩
    · intro hpred
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
      have hxM : x ∈ M := (hp x).mpr hpred.1
      have hker : (⟨x, hxM⟩ : M) ∈ (linHom Ψ c).ker := (hlin hxM).mpr hpred.2
      change (⟨x, hxM⟩ : M) ∈ K.subgroupOf M
      rw [hKeq]
      exact hker

private lemma handle_M_d2 (M : Subgroup P3Bit) (p : P3Bit → Bool)
    (hp : ∀ x, x ∈ M ↔ p x = true)
    (f0 f1 : P3Bit → Bool)
    (hf0_1 : f0 1 = false) (hf0_m : ∀ a b, p a = true → p b = true → f0 (a * b) = xor (f0 a) (f0 b))
    (hf1_1 : f1 1 = false) (hf1_m : ∀ a b, p a = true → p b = true → f1 (a * b) = xor (f1 a) (f1 b))
    (hsurj : ∀ b0 b1 : Bool, ∃ x : P3Bit, p x = true ∧ f0 x = b0 ∧ f1 x = b1)
    (ab2W : List (P3Bit × Bool × P3Bit × P3Bit))
    (hab2 : ∀ x : P3Bit, p x = true → (!f0 x && !f1 x) = true →
      ∃ t ∈ ab2W, t.1 = x ∧ p t.2.2.1 = true ∧
        if t.2.1 then t.2.2.1 * t.2.2.1 = t.1
        else p t.2.2.2 = true ∧ t.2.2.1 * t.2.2.2 * t.2.2.1⁻¹ * t.2.2.2⁻¹ = t.1)
    (K : Subgroup P3Bit) (hKM : K ≤ M) (hKidx : (K.subgroupOf M).index = 2) :
    ∃ (c0 c1 : Bool), (c0 = true ∨ c1 = true) ∧
      ∀ x : P3Bit, x ∈ K ↔ (p x && !xor (if c0 then f0 x else false)
        (if c1 then f1 x else false)) = true := by
  let φ0 := bitHom f0 M p hp hf0_1 hf0_m
  let φ1 := bitHom f1 M p hp hf1_1 hf1_m
  let Ψ : M →* (Fin 2 → EightC2) :=
    { toFun := fun x => ![φ0 x, φ1 x]
      map_one' := by ext i; fin_cases i <;> simp [map_one]
      map_mul' := fun a b => by ext i; fin_cases i <;> simp [map_mul] }
  have hΨ0 : ∀ x : M, Ψ x 0 = boolToC2 (f0 x.1) := fun _ => rfl
  have hΨ1 : ∀ x : M, Ψ x 1 = boolToC2 (f1 x.1) := fun _ => rfl
  have hΨsurj : Function.Surjective Ψ := by
    intro v
    obtain ⟨x, hx, h0, h1⟩ := hsurj (c2ToBool (v 0)) (c2ToBool (v 1))
    refine ⟨⟨x, (hp x).mpr hx⟩, ?_⟩
    funext i
    fin_cases i
    · change Ψ ⟨x, (hp x).mpr hx⟩ 0 = v 0; rw [hΨ0, h0, boolToC2_c2ToBool]
    · change Ψ ⟨x, (hp x).mpr hx⟩ 1 = v 1; rw [hΨ1, h1, boolToC2_c2ToBool]
  have hq : ∀ x (hx : x ∈ M), Ψ ⟨x, hx⟩ = 1 ↔ (!f0 x && !f1 x) = true := by
    intro x hx
    constructor
    · intro h
      have h0 : f0 x = false := by
        simpa [hΨ0, c2ToBool_boolToC2, c2ToBool_one] using congrArg c2ToBool (congrFun h 0)
      have h1 : f1 x = false := by
        simpa [hΨ1, c2ToBool_boolToC2, c2ToBool_one] using congrArg c2ToBool (congrFun h 1)
      simp [h0, h1]
    · intro h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      funext i
      fin_cases i
      · change Ψ ⟨x, hx⟩ 0 = 1; rw [hΨ0, h.1]; rfl
      · change Ψ ⟨x, hx⟩ 1 = 1; rw [hΨ1, h.2]; rfl
  have hΨker : Ψ.ker ≤ ab2Kill M :=
    ker_le_ab2Kill_of_witnesses M p hp Ψ (fun x => !f0 x && !f1 x) hq ab2W hab2
  obtain ⟨c, hcne, hKeq⟩ := index_two_eq_linHom_ker Ψ hΨsurj hΨker (K.subgroupOf M) hKidx
  refine ⟨c 0, c 1, ?_, ?_⟩
  · by_contra h0
    push Not at h0
    apply hcne
    funext i
    fin_cases i <;> simp [h0]
  · intro x
    have hite : ∀ (b y : Bool), (if b then boolToC2 y else 1) = boolToC2 (if b then y else false) := by
      intro b y; cases b <;> rfl
    have hlin : ∀ (hxM : x ∈ M), (⟨x, hxM⟩ : M) ∈ (linHom Ψ c).ker ↔
        xor (if c 0 then f0 x else false) (if c 1 then f1 x else false) = false := by
      intro hxM
      rw [MonoidHom.mem_ker]
      change (∏ i : Fin 2, if c i then Ψ ⟨x, hxM⟩ i else 1) = 1 ↔ _
      rw [Fin.prod_univ_two, hΨ0, hΨ1, hite, hite, ← boolToC2_xor]
      constructor
      · intro h
        simpa [c2ToBool_boolToC2, c2ToBool_one] using congrArg c2ToBool h
      · intro h; rw [h]; rfl
    constructor
    · intro hxK
      have hxM : x ∈ M := hKM hxK
      have hker : (⟨x, hxM⟩ : M) ∈ (linHom Ψ c).ker := by
        rw [← hKeq]; exact hxK
      have hb0 := (hlin hxM).mp hker
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨(hp x).mp hxM, hb0⟩
    · intro hpred
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
      have hxM : x ∈ M := (hp x).mpr hpred.1
      have hker : (⟨x, hxM⟩ : M) ∈ (linHom Ψ c).ker := (hlin hxM).mpr hpred.2
      change (⟨x, hxM⟩ : M) ∈ K.subgroupOf M
      rw [hKeq]
      exact hker

-- Theorem (B): Every transitive maximal subgroup M (order 64) of P3Bit has |M/[M,M]| <= 8 and |Z(M)| <= 2
private lemma transitive_order_64_props (M : Subgroup P3Bit)
    (hMtr : BitTransitive M) (hMcard : Nat.card M = 64) :
    Nat.card (M ⧸ commutator M) ≤ 8 ∧ Nat.card (Subgroup.center M) ≤ 2 := by
  have hMidx : M.index = 2 := by
    have hlag := M.card_mul_index
    rw [hMcard, card_P3Bit] at hlag
    omega
  obtain ⟨c, hcne, hMeq⟩ := index_two_eq_linHom_ker P3Bit.psi P3Bit.psi_surj P3Bit.psi_ker_le_ab2Kill M hMidx
  have hp : ∀ x, x ∈ M ↔ mPred (c 0) (c 1) (c 2) x = true := fun x =>
    hMeq ▸ linHom_psi_ker_iff c x
  have hcne' : c 0 = true ∨ c 1 = true ∨ c 2 = true := by
    by_contra h0; push Not at h0; apply hcne; funext i; fin_cases i <;> simp [h0]
  rcases h0 : c 0 <;> rcases h1 : c 1 <;> rcases h2 : c 2 <;>
    simp only [h0, h1, h2] at hp hcne'
  · simp at hcne'
  · exfalso
    exact not_bitTransitive_of_missing M _ hp (false, false, true) (by decide +kernel) hMtr
  · exact ⟨card_quot_commutator_le_of_witnesses M _ hp hMcard m2Cm8 rfl (by decide +kernel) (by decide),
           center_card_le_two_of_witnesses M _ hp ((P3Bit.mk true false true false false true false)) ((P3Bit.mk false false false false false false true)) (by decide) (by decide) (by decide +kernel)⟩
  · exact ⟨card_quot_commutator_le_of_witnesses M _ hp hMcard m6Cm8 rfl (by decide +kernel) (by decide),
           center_card_le_two_of_witnesses M _ hp ((P3Bit.mk true false true false false true false)) ((P3Bit.mk false false true false false false true)) (by decide) (by decide) (by decide +kernel)⟩
  · exact ⟨card_quot_commutator_le_of_witnesses M _ hp hMcard m1Cm8 rfl (by decide +kernel) (by decide),
           center_card_le_two_of_witnesses M _ hp ((P3Bit.mk true false true true false false false)) ((P3Bit.mk false false false false false false true)) (by decide) (by decide) (by decide +kernel)⟩
  · exact ⟨card_quot_commutator_le_of_witnesses M _ hp hMcard m5Cm8 rfl (by decide +kernel) (by decide),
           center_card_le_two_of_witnesses M _ hp ((P3Bit.mk true false true true false false false)) ((P3Bit.mk true false false false false false true)) (by decide) (by decide) (by decide +kernel)⟩
  · exact ⟨card_quot_commutator_le_of_witnesses M _ hp hMcard m3Cm8 rfl (by decide +kernel) (by decide),
           center_card_le_two_of_witnesses M _ hp ((P3Bit.mk false false true true false false false)) ((P3Bit.mk false false false false false false true)) (by decide) (by decide) (by decide +kernel)⟩
  · exact ⟨card_quot_commutator_le_of_witnesses M _ hp hMcard m7Cm8 rfl (by decide +kernel) (by decide),
           center_card_le_two_of_witnesses M _ hp ((P3Bit.mk false false true true false false false)) ((P3Bit.mk true false false false false false true)) (by decide) (by decide) (by decide +kernel)⟩

private lemma m2_sub_props (M K : Subgroup P3Bit)
    (hpM : ∀ x, x ∈ M ↔ mPred false true false x = true)
    (hKM : K ≤ M) (hKidx : (K.subgroupOf M).index = 2)
    (hKtr : BitTransitive K) (hKcard : Nat.card K = 32) :
    Nat.card (K ⧸ commutator K) ≤ 8 ∨
      (Nat.card (commutator K) ≤ 2 ∧ Nat.card (Subgroup.center K) ≤ 2) := by
  obtain ⟨d0, d1, d2, hdne, hpK⟩ := handle_M_d3 M _ hpM
    (fun a => a.b2) P3Bit.h1b P3Bit.h3b
    rfl bitHom_f4_mul rfl (fun a b _ _ => P3Bit.h1b_mul a b) rfl (fun a b _ _ => P3Bit.h3b_mul a b)
    (by decide +kernel) m2Ab2W (by decide +kernel) K hKM hKidx
  rcases hd0 : d0 <;> rcases hd1 : d1 <;> rcases hd2 : d2 <;> simp only [hd0, hd1, hd2] at hpK hdne
  · simp at hdne
  · exact absurd hKtr (not_bitTransitive_of_missing K _ hpK (false, false, true) (by decide +kernel))
  · right
    exact k04_props K (fun x => (hpK x).trans (by
      have : ∀ a : P3Bit, ((mPred false true false a && !xor false (xor a.h1b false)) = true) ↔
          k04Pred a = true := by decide +kernel
      exact this x))
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m2Sub6Cm4 rfl (by decide +kernel) (by decide)
  · exact absurd hKtr (not_bitTransitive_of_missing K _ hpK (false, true, false) (by decide +kernel))
  · exact absurd hKtr (not_bitTransitive_of_missing K _ hpK (false, false, true) (by decide +kernel))
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m2Sub3Cm4 rfl (by decide +kernel) (by decide)
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m2Sub7Cm4 rfl (by decide +kernel) (by decide)

private lemma m6_sub_props (M K : Subgroup P3Bit)
    (hpM : ∀ x, x ∈ M ↔ mPred false true true x = true)
    (hKM : K ≤ M) (hKidx : (K.subgroupOf M).index = 2)
    (hKtr : BitTransitive K) (hKcard : Nat.card K = 32) :
    Nat.card (K ⧸ commutator K) ≤ 8 ∨
      (Nat.card (commutator K) ≤ 2 ∧ Nat.card (Subgroup.center K) ≤ 2) := by
  obtain ⟨d0, d1, hdne, hpK⟩ := handle_M_d2 M _ hpM
    P3Bit.h1b P3Bit.h2b rfl (fun a b _ _ => P3Bit.h1b_mul a b) rfl (fun a b _ _ => P3Bit.h2b_mul a b)
    (by decide +kernel) m6Ab2W (by decide +kernel) K hKM hKidx
  rcases hd0 : d0 <;> rcases hd1 : d1 <;> simp only [hd0, hd1] at hpK hdne
  · simp at hdne
  · exact absurd hKtr (not_bitTransitive_of_missing K _ hpK (false, false, true) (by decide +kernel))
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m6Sub1Cm4 rfl (by decide +kernel) (by decide)
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m6Sub3Cm4 rfl (by decide +kernel) (by decide)

private lemma m1_sub_props (M K : Subgroup P3Bit)
    (hpM : ∀ x, x ∈ M ↔ mPred true false false x = true)
    (hKM : K ≤ M) (hKidx : (K.subgroupOf M).index = 2)
    (hKtr : BitTransitive K) (hKcard : Nat.card K = 32) :
    Nat.card (K ⧸ commutator K) ≤ 8 ∨
      (Nat.card (commutator K) ≤ 2 ∧ Nat.card (Subgroup.center K) ≤ 2) := by
  obtain ⟨d0, d1, d2, hdne, hpK⟩ := handle_M_d3 M _ hpM
    (fun a => xor a.b0 a.b1) P3Bit.h2b P3Bit.h3b
    rfl bitHom_f3_mul rfl (fun a b _ _ => P3Bit.h2b_mul a b) rfl (fun a b _ _ => P3Bit.h3b_mul a b)
    (by decide +kernel) m1Ab2W (by decide +kernel) K hKM hKidx
  rcases hd0 : d0 <;> rcases hd1 : d1 <;> rcases hd2 : d2 <;> simp only [hd0, hd1, hd2] at hpK hdne
  · simp at hdne
  · exact absurd hKtr (not_bitTransitive_of_missing K _ hpK (false, false, true) (by decide +kernel))
  · right
    exact k04_props K (fun x => (hpK x).trans (by
      have : ∀ a : P3Bit, ((mPred true false false a && !xor false (xor a.h2b false)) = true) ↔
          k04Pred a = true := by decide +kernel
      exact this x))
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m1Sub6Cm4 rfl (by decide +kernel) (by decide)
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m1Sub1Cm4 rfl (by decide +kernel) (by decide)
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m1Sub5Cm4 rfl (by decide +kernel) (by decide)
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m1Sub3Cm4 rfl (by decide +kernel) (by decide)
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m1Sub7Cm4 rfl (by decide +kernel) (by decide)

private lemma m5_sub_props (M K : Subgroup P3Bit)
    (hpM : ∀ x, x ∈ M ↔ mPred true false true x = true)
    (hKM : K ≤ M) (hKidx : (K.subgroupOf M).index = 2)
    (hKtr : BitTransitive K) (hKcard : Nat.card K = 32) :
    Nat.card (K ⧸ commutator K) ≤ 8 ∨
      (Nat.card (commutator K) ≤ 2 ∧ Nat.card (Subgroup.center K) ≤ 2) := by
  obtain ⟨d0, d1, hdne, hpK⟩ := handle_M_d2 M _ hpM
    P3Bit.h1b P3Bit.h2b rfl (fun a b _ _ => P3Bit.h1b_mul a b) rfl (fun a b _ _ => P3Bit.h2b_mul a b)
    (by decide +kernel) m5Ab2W (by decide +kernel) K hKM hKidx
  rcases hd0 : d0 <;> rcases hd1 : d1 <;> simp only [hd0, hd1] at hpK hdne
  · simp at hdne
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m5Sub2Cm4 rfl (by decide +kernel) (by decide)
  · exact absurd hKtr (not_bitTransitive_of_missing K _ hpK (false, false, true) (by decide +kernel))
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m5Sub3Cm4 rfl (by decide +kernel) (by decide)

private lemma m3_sub_props (M K : Subgroup P3Bit)
    (hpM : ∀ x, x ∈ M ↔ mPred true true false x = true)
    (hKM : K ≤ M) (hKidx : (K.subgroupOf M).index = 2)
    (hKtr : BitTransitive K) (hKcard : Nat.card K = 32) :
    Nat.card (K ⧸ commutator K) ≤ 8 ∨
      (Nat.card (commutator K) ≤ 2 ∧ Nat.card (Subgroup.center K) ≤ 2) := by
  obtain ⟨d0, d1, d2, hdne, hpK⟩ := handle_M_d3 M _ hpM
    (fun a => xor a.b0 (xor a.b1 a.b2)) P3Bit.h1b P3Bit.h3b
    rfl bitHom_f7_mul rfl (fun a b _ _ => P3Bit.h1b_mul a b) rfl (fun a b _ _ => P3Bit.h3b_mul a b)
    (by decide +kernel) m3Ab2W (by decide +kernel) K hKM hKidx
  rcases hd0 : d0 <;> rcases hd1 : d1 <;> rcases hd2 : d2 <;> simp only [hd0, hd1, hd2] at hpK hdne
  · simp at hdne
  · exact absurd hKtr (not_bitTransitive_of_missing K _ hpK (false, false, true) (by decide +kernel))
  · right
    exact k04_props K (fun x => (hpK x).trans (by
      have : ∀ a : P3Bit, ((mPred true true false a && !xor false (xor a.h1b false)) = true) ↔
          k04Pred a = true := by decide +kernel
      exact this x))
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m3Sub6Cm4 rfl (by decide +kernel) (by decide)
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m3Sub1Cm4 rfl (by decide +kernel) (by decide)
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m3Sub5Cm4 rfl (by decide +kernel) (by decide)
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m3Sub3Cm4 rfl (by decide +kernel) (by decide)
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m3Sub7Cm4 rfl (by decide +kernel) (by decide)

private lemma m7_sub_props (M K : Subgroup P3Bit)
    (hpM : ∀ x, x ∈ M ↔ mPred true true true x = true)
    (hKM : K ≤ M) (hKidx : (K.subgroupOf M).index = 2)
    (hKtr : BitTransitive K) (hKcard : Nat.card K = 32) :
    Nat.card (K ⧸ commutator K) ≤ 8 ∨
      (Nat.card (commutator K) ≤ 2 ∧ Nat.card (Subgroup.center K) ≤ 2) := by
  obtain ⟨d0, d1, hdne, hpK⟩ := handle_M_d2 M _ hpM
    P3Bit.h1b P3Bit.h2b rfl (fun a b _ _ => P3Bit.h1b_mul a b) rfl (fun a b _ _ => P3Bit.h2b_mul a b)
    (by decide +kernel) m7Ab2W (by decide +kernel) K hKM hKidx
  rcases hd0 : d0 <;> rcases hd1 : d1 <;> simp only [hd0, hd1] at hpK hdne
  · simp at hdne
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m7Sub2Cm4 rfl (by decide +kernel) (by decide)
  · left; exact card_quot_commutator_le_of_witnesses K _ hpK hKcard m7Sub1Cm4 rfl (by decide +kernel) (by decide)
  · exact absurd hKtr (not_bitTransitive_of_missing K _ hpK (false, false, true) (by decide +kernel))

-- Theorem (C): Every transitive subgroup K (order 32) of P3Bit has EITHER |K/[K,K]| <= 8 OR (|[K,K]| <= 2 ∧ |Z(K)| <= 2)
private lemma transitive_order_32_props (K : Subgroup P3Bit)
    (hKtr : BitTransitive K) (hKcard : Nat.card K = 32) :
    Nat.card (K ⧸ commutator K) ≤ 8 ∨
      (Nat.card (commutator K) ≤ 2 ∧ Nat.card (Subgroup.center K) ≤ 2) := by
  have hKneTop : K ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.card_top, card_P3Bit] at hKcard; omega
  obtain ⟨M, hMcoat, hKM⟩ := (eq_top_or_exists_le_coatom K).resolve_left hKneTop
  have hMidx : M.index = 2 := coatom_index_eq_two isPGroup_P3Bit hMcoat
  have hMcard : Nat.card M = 64 := by
    have hlag := M.card_mul_index
    rw [hMidx, card_P3Bit] at hlag
    omega
  have hKidx : (K.subgroupOf M).index = 2 := by
    have hlag := (K.subgroupOf M).card_mul_index
    have hKsub : Nat.card (K.subgroupOf M) = Nat.card K := by
      let e : K.subgroupOf M ≃ K :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hKM x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr e
    rw [hKsub, hKcard, hMcard] at hlag
    omega
  have hMtr : BitTransitive M := fun pt => by
    obtain ⟨x, hxK, hx⟩ := hKtr pt; exact ⟨x, hKM hxK, hx⟩
  obtain ⟨c, hcne, hMeq⟩ := index_two_eq_linHom_ker P3Bit.psi P3Bit.psi_surj P3Bit.psi_ker_le_ab2Kill M hMidx
  have hpM : ∀ x, x ∈ M ↔ mPred (c 0) (c 1) (c 2) x = true := fun x =>
    hMeq ▸ linHom_psi_ker_iff c x
  have hcne' : c 0 = true ∨ c 1 = true ∨ c 2 = true := by
    by_contra h0; push Not at h0; apply hcne; funext i; fin_cases i <;> simp [h0]
  rcases h0 : c 0 <;> rcases h1 : c 1 <;> rcases h2 : c 2 <;>
    simp only [h0, h1, h2] at hpM hcne'
  · simp at hcne'
  · exfalso
    exact not_bitTransitive_of_missing M _ hpM (false, false, true) (by decide +kernel) hMtr
  · exact m2_sub_props M K hpM hKM hKidx hKtr hKcard
  · exact m6_sub_props M K hpM hKM hKidx hKtr hKcard
  · exact m1_sub_props M K hpM hKM hKidx hKtr hKcard
  · exact m5_sub_props M K hpM hKM hKidx hKtr hKcard
  · exact m3_sub_props M K hpM hKM hKidx hKtr hKcard
  · exact m7_sub_props M K hpM hKM hKidx hKtr hKcard

/- Part 5: Transport & Main Assembly of `EightModelCase` -/

private lemma witness_map {X Y : Type*} [Group X] [Group Y]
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

private lemma above_map {A B : Type*} [Group A] [Group B]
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

private lemma eight_transport {X Y : Type*} [Group X] [Group Y]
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
  obtain ⟨hA, hB⟩ := h (above_map e hX) M hna' hQ'
  exact ⟨fun ha => witness_map q.symm (hA (above_map e ha)),
    fun hb hd => witness_map q.symm (hB (fun hy => hb (above_map e.symm hy))
      (above_map q hd))⟩

private lemma card_pow2_cases {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (hgt : 8 < Nat.card G) (hle : Nat.card G ≤ 128) :
    Nat.card G = 16 ∨ Nat.card G = 32 ∨ Nat.card G = 64 ∨ Nat.card G = 128 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hp
  have hk4 : 4 ≤ k := by
    by_contra! h
    have : 2 ^ k ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 3 by omega)
    omega
  have hk7 : k ≤ 7 := by
    by_contra! h
    have : 256 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ k by omega)
    omega
  interval_cases k <;> simp_all

private lemma eightProperty_P3Bit_subgroup (K : Subgroup P3Bit) (hKtr : BitTransitive K) :
    EightProperty K := by
  intro hK8 N hN hna hQgt
  have hpK : IsPGroup 2 K := isPGroup_P3Bit.to_subgroup K
  have hpQ : IsPGroup 2 (K ⧸ N) := hpK.to_quotient N
  have hKle : Nat.card K ≤ 128 := card_P3Bit ▸ K.card_le_card_group
  have hQleK : Nat.card (K ⧸ N) ≤ Nat.card K :=
    Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective N)
  have hKgt : 8 < Nat.card K := lt_of_lt_of_le hQgt hQleK
  have handle_ab8 : Nat.card (K ⧸ commutator K) ≤ 8 →
      (Nat.card (K ⧸ N) = 16 ∨ Nat.card (K ⧸ N) = 32) →
      (NormalGeneratorsAbove K 12 → HasWitness (K ⧸ N) 8 1 3) ∧
      (¬ NormalGeneratorsAbove K 12 → NormalGeneratorsAbove (K ⧸ N) 8 →
        HasWitness (K ⧸ N) 8 1 1) := by
    intro hKab8 hQ1632
    have hnot12 := not_above12_of_card_quot_commutator_le_8 hpK hKab8
    refine ⟨fun h12 => absurd h12 hnot12, fun _ hQab8 => ?_⟩
    rcases hQ1632 with h16 | h32
    · exact witness_card_16 hpQ hna h16 hQab8
    · have hge8 := card_quot_commutator_ge_8 hpQ hQab8
      have hle8 := (card_quot_commutator_quotient_le N).trans hKab8
      have heq8 : Nat.card ((K ⧸ N) ⧸ commutator (K ⧸ N)) = 8 := by omega
      have hcm4 : Nat.card (commutator (K ⧸ N)) = 4 := by
        have hlag := (commutator (K ⧸ N)).card_mul_index
        change Nat.card (commutator (K ⧸ N)) * Nat.card ((K ⧸ N) ⧸ commutator (K ⧸ N)) = Nat.card (K ⧸ N) at hlag
        rw [heq8, h32] at hlag
        omega
      exact witness_card_32 hpQ hna h32 hcm4
  rcases card_pow2_cases hpK hKgt hKle with hK16 | hK32 | hK64 | hK128
  · have hQ16 : Nat.card (K ⧸ N) = 16 := by
      rcases card_pow2_cases hpQ hQgt (hQleK.trans hKle) with h | h | h | h <;> omega
    have hnot12 : ¬ NormalGeneratorsAbove K 12 := by
      intro h12
      have hKcomm : commutator K ≠ ⊥ := by
        intro hbot
        have : IsMulCommutative K := (commutator_eq_bot_iff K).mp hbot
        exact hna ((commutator_eq_bot_iff (K ⧸ N)).mpr
          (Function.Surjective.mul_comm (f := (QuotientGroup.mk' N).toMulHom)
            (QuotientGroup.mk'_surjective N) inferInstance))
      have hcm2 : 2 ≤ Nat.card (commutator K) := by
        have hnt : Nontrivial (commutator K) := by
          obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hKcomm
          exact ⟨a, 1, ha⟩
        exact Finite.one_lt_card_iff_nontrivial.mpr hnt
      have hlag := (commutator K).card_mul_index
      change Nat.card (commutator K) * Nat.card (K ⧸ commutator K) = Nat.card K at hlag
      rw [hK16] at hlag
      exact not_above12_of_card_quot_commutator_le_8 hpK (by nlinarith) h12
    exact ⟨fun h12 => absurd h12 hnot12, fun _ hQ8 => witness_card_16 hpQ hna hQ16 hQ8⟩
  · rcases transitive_order_32_props K hKtr hK32 with hKab8 | ⟨hcm2, hZ2⟩
    · have hQ1632 : Nat.card (K ⧸ N) = 16 ∨ Nat.card (K ⧸ N) = 32 := by
        rcases card_pow2_cases hpQ hQgt (hQleK.trans hKle) with h | h | h | h <;> omega
      exact handle_ab8 hKab8 hQ1632
    · have hKcomm : commutator K ≠ ⊥ := by
        intro hbot
        have : IsMulCommutative K := (commutator_eq_bot_iff K).mp hbot
        exact hna ((commutator_eq_bot_iff (K ⧸ N)).mpr
          (Function.Surjective.mul_comm (f := (QuotientGroup.mk' N).toMulHom)
            (QuotientGroup.mk'_surjective N) inferInstance))
      have hZ_eq_cm : commutator K = Subgroup.center K := by
        have hint := normal_inter_center_nontrivial hpK (commutator K) hKcomm
        have hnt : 1 < Nat.card (commutator K ⊓ Subgroup.center K : Subgroup K) := by
          obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hint
          exact Finite.one_lt_card_iff_nontrivial.mpr ⟨a, 1, ha⟩
        have hle1 := Subgroup.card_le_of_le (inf_le_left : commutator K ⊓ Subgroup.center K ≤ commutator K)
        have hle2 := Subgroup.card_le_of_le (inf_le_right : commutator K ⊓ Subgroup.center K ≤ Subgroup.center K)
        have heq1 : commutator K ⊓ Subgroup.center K = commutator K :=
          Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
        have heq2 : commutator K ⊓ Subgroup.center K = Subgroup.center K :=
          Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
        exact heq1.symm.trans heq2
      have hNbot : N = ⊥ := by
        by_contra hNne
        have hint := normal_inter_center_nontrivial hpK N hNne
        have hnt : 1 < Nat.card (N ⊓ Subgroup.center K : Subgroup K) := by
          obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hint
          exact Finite.one_lt_card_iff_nontrivial.mpr ⟨a, 1, ha⟩
        have hle2 := Subgroup.card_le_of_le (inf_le_right : N ⊓ Subgroup.center K ≤ Subgroup.center K)
        have hZleN : Subgroup.center K ≤ N := by
          have : N ⊓ Subgroup.center K = Subgroup.center K :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
          exact this ▸ inf_le_left
        have hcmleN : commutator K ≤ N := hZ_eq_cm ▸ hZleN
        apply hna
        rw [commutator_eq_bot_iff]
        exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcmleN
      let e : K ≃* K ⧸ N :=
        (QuotientGroup.quotientBot.symm).trans (QuotientGroup.congr ⊥ N (MulEquiv.refl K) (by simp [hNbot]))
      have hw13 : HasWitness K 8 1 3 := by
        refine ⟨⊤, inferInstance, ?_, ?_⟩
        · rw [centralizerOrder_top]; omega
        · rw [centralizerOrder_top, commutatorOrder_top, pow_one]
          change Nat.card (commutator K) * Nat.card (Subgroup.center K) ^ 3 ≤ 16
          have hZ3 : Nat.card (Subgroup.center K) ^ 3 ≤ 8 := by
            calc Nat.card (Subgroup.center K) ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left hZ2 3
              _ = 8 := by norm_num
          nlinarith
      have hw11 : HasWitness K 8 1 1 := by
        refine ⟨⊤, inferInstance, ?_, ?_⟩
        · rw [centralizerOrder_top]; omega
        · rw [centralizerOrder_top, commutatorOrder_top, pow_one, pow_one]
          change Nat.card (commutator K) * Nat.card (Subgroup.center K) ≤ 16
          nlinarith
      exact ⟨fun _ => witness_map e hw13, fun _ _ => witness_map e hw11⟩
  · obtain ⟨hKab8, hKZ2⟩ := transitive_order_64_props K hKtr hK64
    rcases card_pow2_cases hpQ hQgt (hQleK.trans hKle) with hQ16 | hQ32 | hQ64 | hQ128
    · exact handle_ab8 hKab8 (Or.inl hQ16)
    · exact handle_ab8 hKab8 (Or.inr hQ32)
    · have hNbot : N = ⊥ := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        rw [hQ64, hK64] at hlag
        have hN1 : Nat.card N = 1 := by omega
        have hsub : Subsingleton N := Finite.card_le_one_iff_subsingleton.mp hN1.le
        ext x
        simp only [Subgroup.mem_bot]
        exact ⟨fun hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1), fun hx => hx ▸ N.one_mem⟩
      have hnot12 := not_above12_of_card_quot_commutator_le_8 hpK hKab8
      refine ⟨fun h12 => absurd h12 hnot12, fun _ hQ8 => ?_⟩
      let e : K ≃* K ⧸ N :=
        (QuotientGroup.quotientBot.symm).trans (QuotientGroup.congr ⊥ N (MulEquiv.refl K) (by simp [hNbot]))
      have hcm8 : Nat.card (commutator K) ≤ 8 := by
        have hKge8 := card_quot_commutator_ge_8 hpK hK8
        have hlag := (commutator K).card_mul_index
        change Nat.card (commutator K) * Nat.card (K ⧸ commutator K) = Nat.card K at hlag
        rw [hK64] at hlag
        nlinarith
      refine witness_map e ⟨⊤, inferInstance, ?_, ?_⟩
      · rw [centralizerOrder_top]; omega
      · rw [centralizerOrder_top, commutatorOrder_top, pow_one, pow_one]
        change Nat.card (commutator K) * Nat.card (Subgroup.center K) ≤ 16
        nlinarith
    · omega
  · have hKtop : K = ⊤ := Subgroup.eq_top_of_card_eq K (by rw [hK128, card_P3Bit])
    let eK : K ≃* P3Bit := (MulEquiv.subgroupCongr hKtop).trans Subgroup.topEquiv
    have hKab8 : Nat.card (K ⧸ commutator K) ≤ 8 := by
      have hcmEq : (commutator K).map eK.toMonoidHom = commutator P3Bit := by
        change (⁅(⊤ : Subgroup K), ⊤⁆ : Subgroup K).map eK.toMonoidHom = ⁅(⊤ : Subgroup P3Bit), ⊤⁆
        rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ eK.surjective]
      let q := QuotientGroup.congr (commutator K) (commutator P3Bit) eK hcmEq
      rw [Nat.card_congr q.toEquiv, P3Bit.card_quot_commutator]
    rcases card_pow2_cases hpQ hQgt (hQleK.trans hKle) with hQ16 | hQ32 | hQ64 | hQ128
    · exact handle_ab8 hKab8 (Or.inl hQ16)
    · exact handle_ab8 hKab8 (Or.inr hQ32)
    · have hnot12 := not_above12_of_card_quot_commutator_le_8 hpK hKab8
      refine ⟨fun h12 => absurd h12 hnot12, fun _ hQ8 => ?_⟩
      have hN2 : Nat.card N = 2 := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        rw [hQ64, hK128] at hlag
        omega
      have hNne : N ≠ ⊥ := by
        intro hbot; rw [hbot, Subgroup.card_bot] at hN2; omega
      have hZK2 : Nat.card (Subgroup.center K) = 2 := by
        have hZeq : (Subgroup.center K).map eK.toMonoidHom = Subgroup.center P3Bit := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            rw [Subgroup.mem_center_iff]
            intro g
            obtain ⟨a, rfl⟩ := eK.surjective g
            change eK a * eK x = eK x * eK a
            rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx a]
          · intro hy
            refine ⟨eK.symm y, Subgroup.mem_center_iff.mpr fun a => eK.injective ?_, eK.apply_symm_apply y⟩
            rw [map_mul, map_mul, eK.apply_symm_apply, Subgroup.mem_center_iff.mp hy]
        rw [← Subgroup.card_map_of_injective (f := eK.toMonoidHom) eK.injective, hZeq, card_center_P3Bit]
      have hNeqZ : N = Subgroup.center K := by
        have hint := normal_inter_center_nontrivial hpK N hNne
        have hnt : 1 < Nat.card (N ⊓ Subgroup.center K : Subgroup K) := by
          obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hint
          exact Finite.one_lt_card_iff_nontrivial.mpr ⟨a, 1, ha⟩
        have h1 : N ⊓ Subgroup.center K = N := Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
        have h2 : N ⊓ Subgroup.center K = Subgroup.center K := Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
        exact h1.symm.trans h2
      have hNmap : N.map eK.toMonoidHom = Subgroup.center P3Bit := by
        rw [hNeqZ]
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [Subgroup.mem_center_iff]
          intro g; obtain ⟨a, rfl⟩ := eK.surjective g
          change eK a * eK x = eK x * eK a
          rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx a]
        · intro hy
          refine ⟨eK.symm y, Subgroup.mem_center_iff.mpr fun a => eK.injective ?_, eK.apply_symm_apply y⟩
          rw [map_mul, map_mul, eK.apply_symm_apply, Subgroup.mem_center_iff.mp hy]
      let qEquiv : K ⧸ N ≃* P3Bit ⧸ Subgroup.center P3Bit :=
        QuotientGroup.congr N (Subgroup.center P3Bit) eK hNmap
      have hZQ2 : Nat.card (Subgroup.center (K ⧸ N)) ≤ 2 := by
        have hZeq : (Subgroup.center (K ⧸ N)).map qEquiv.toMonoidHom =
            Subgroup.center (P3Bit ⧸ Subgroup.center P3Bit) := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            rw [Subgroup.mem_center_iff]
            intro g; obtain ⟨a, rfl⟩ := qEquiv.surjective g
            change qEquiv a * qEquiv x = qEquiv x * qEquiv a
            rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx a]
          · intro hy
            refine ⟨qEquiv.symm y, Subgroup.mem_center_iff.mpr fun a => qEquiv.injective ?_, qEquiv.apply_symm_apply y⟩
            rw [map_mul, map_mul, qEquiv.apply_symm_apply, Subgroup.mem_center_iff.mp hy]
        rw [← Subgroup.card_map_of_injective (f := qEquiv.toMonoidHom) qEquiv.injective, hZeq]
        exact card_center_P3Bit_quot_center
      have hcmQ8 : Nat.card (commutator (K ⧸ N)) ≤ 8 := by
        have hge8 := card_quot_commutator_ge_8 hpQ hQ8
        have hlag := (commutator (K ⧸ N)).card_mul_index
        change Nat.card (commutator (K ⧸ N)) * Nat.card ((K ⧸ N) ⧸ commutator (K ⧸ N)) = Nat.card (K ⧸ N) at hlag
        rw [hQ64] at hlag
        nlinarith
      refine ⟨⊤, inferInstance, ?_, ?_⟩
      · rw [centralizerOrder_top]; omega
      · rw [centralizerOrder_top, commutatorOrder_top, pow_one, pow_one]
        change Nat.card (commutator (K ⧸ N)) * Nat.card (Subgroup.center (K ⧸ N)) ≤ 16
        nlinarith
    · have hnot12 := not_above12_of_card_quot_commutator_le_8 hpK hKab8
      refine ⟨fun h12 => absurd h12 hnot12, fun _ _ => ?_⟩
      have hNbot : N = ⊥ := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        rw [hQ128, hK128] at hlag
        have hN1 : Nat.card N = 1 := by omega
        have hsub : Subsingleton N := Finite.card_le_one_iff_subsingleton.mp hN1.le
        ext x
        simp only [Subgroup.mem_bot]
        exact ⟨fun hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1), fun hx => hx ▸ N.one_mem⟩
      let e : P3Bit ≃* K ⧸ N :=
        eK.symm.trans ((QuotientGroup.quotientBot.symm).trans
          (QuotientGroup.congr ⊥ N (MulEquiv.refl K) (by simp [hNbot])))
      exact witness_map e witness_P3Bit

theorem eightModelCase_proof : EightModelCase := by
  intro K hKtr
  let K' := K.map p3Equiv.toMonoidHom
  have hK'tr : BitTransitive K' := bitTransitive_of_pretransitive K hKtr
  let e : K ≃* K' := K.equivMapOfInjective p3Equiv.toMonoidHom p3Equiv.injective
  exact eight_transport e (eightProperty_P3Bit_subgroup K' hK'tr)

end OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1.H2 :=
  OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H2.eightModelCase_proof
