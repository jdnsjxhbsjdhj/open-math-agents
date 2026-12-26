import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1
import Mathlib

/-!
Proof of Theorem 4.6 (epimorphism counting bound for finite 2-groups) of
Roney-Dougal and Tracey via Frattini-adapted generating sets, normal subgroup
index counting (Lemma 4.5), and commutator-fiber generation (Lemma 4.4).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H2

open Finset
open scoped commutatorElement

/- ### Part 1: Basic finite 2-group helpers -/

private lemma finite_subgroup {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

private lemma finite_monoidHom {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun φ : A →* B => (φ : A → B)) DFunLike.coe_injective

private lemma isPGroup_pi {ι : Type*} [Finite ι] {Q : ι → Type*} [∀ i, Group (Q i)]
    (hQ : ∀ i, IsPGroup 2 (Q i)) : IsPGroup 2 (∀ i, Q i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro g
  choose r hr using fun i => hQ i (g i)
  refine ⟨Finset.univ.sup r, ?_⟩
  funext i
  have hle : r i ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ i)
  have hmul : 2 ^ (Finset.univ.sup r) = 2 ^ (r i) * 2 ^ (Finset.univ.sup r - r i) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  change (g i) ^ (2 ^ (Finset.univ.sup r)) = 1
  rw [hmul, pow_mul, hr i, one_pow]

private lemma isPGroup_prod {A B : Type*} [Group A] [Group B]
    (hA : IsPGroup 2 A) (hB : IsPGroup 2 B) : IsPGroup 2 (A × B) := by
  intro ⟨a, b⟩
  obtain ⟨r₁, hr₁⟩ := hA a
  obtain ⟨r₂, hr₂⟩ := hB b
  refine ⟨max r₁ r₂, ?_⟩
  ext
  · change a ^ (2 ^ max r₁ r₂) = 1
    have h : 2 ^ max r₁ r₂ = 2 ^ r₁ * 2 ^ (max r₁ r₂ - r₁) := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_left _ _)]
    rw [h, pow_mul, hr₁, one_pow]
  · change b ^ (2 ^ max r₁ r₂) = 1
    have h : 2 ^ max r₁ r₂ = 2 ^ r₂ * 2 ^ (max r₁ r₂ - r₂) := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_right _ _)]
    rw [h, pow_mul, hr₂, one_pow]

private lemma isPGroup_subgroup {G : Type*} [Group G] (hG : IsPGroup 2 G)
    (H : Subgroup G) : IsPGroup 2 H := by
  intro ⟨x, hx⟩
  obtain ⟨r, hr⟩ := hG x
  exact ⟨r, Subtype.ext hr⟩

private lemma isPGroup_quotient {G : Type*} [Group G] (hG : IsPGroup 2 G)
    (N : Subgroup G) [N.Normal] : IsPGroup 2 (G ⧸ N) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  obtain ⟨r, hr⟩ := hG g
  refine ⟨r, ?_⟩
  rw [← map_pow (QuotientGroup.mk' N), hr, map_one]

private lemma card_sigma_le_mul {ι : Type*} [Finite ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (B : ℕ) (hB : ∀ i, Nat.card (α i) ≤ B) :
    Nat.card (Σ i : ι, α i) ≤ Nat.card ι * B := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Nat.card_sigma]
  calc ∑ i : ι, Nat.card (α i)
      ≤ ∑ _i : ι, B := Finset.sum_le_sum (fun i _ => hB i)
    _ = Fintype.card ι * B := by simp [Finset.sum_const]
    _ = Nat.card ι * B := by rw [Nat.card_eq_fintype_card]

/- ### Part 2: Doubling generation lemma -/

private lemma exists_finset_sup_closure_top {G : Type*} [Group G] [Finite G]
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    ∀ (r : ℕ) (H : Subgroup G), Nat.card G ≤ 2 ^ r * Nat.card H →
      ∃ T : Finset G, (T : Set G) ⊆ S ∧ T.card ≤ r ∧
        H ⊔ Subgroup.closure (T : Set G) = ⊤ := by
  classical
  intro r
  induction r with
  | zero =>
    intro H hH
    simp only [pow_zero, one_mul] at hH
    have htop : H = ⊤ := Subgroup.eq_top_of_le_card H hH
    exact ⟨∅, by simp, le_rfl, by simp [htop]⟩
  | succ r ih =>
    intro H hH
    by_cases htop : H = ⊤
    · exact ⟨∅, by simp, Nat.zero_le _, by simp [htop]⟩
    · have hex : ∃ x ∈ S, x ∉ H := by
        by_contra hall
        push Not at hall
        have hle : Subgroup.closure S ≤ H := (Subgroup.closure_le _).mpr hall
        rw [hS] at hle
        exact htop (top_le_iff.mp hle)
      obtain ⟨x, hxS, hxH⟩ := hex
      let H' : Subgroup G := H ⊔ Subgroup.closure {x}
      have hHle : H ≤ H' := le_sup_left
      have hHlt : H < H' := lt_of_le_of_ne hHle (fun heq => by
        have hx' : x ∈ H' := (le_sup_right : Subgroup.closure {x} ≤ H')
          (Subgroup.subset_closure (Set.mem_singleton x))
        exact hxH (heq ▸ hx'))
      have hdvd : Nat.card H ∣ Nat.card H' := Subgroup.card_dvd_of_le hHle
      have hltCard : Nat.card H < Nat.card H' := by
        let emb : H ↪ H' :=
          ⟨fun y => ⟨y.1, hHle y.2⟩, fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
        have hxNot : (⟨x, (le_sup_right : Subgroup.closure {x} ≤ H')
            (Subgroup.subset_closure (Set.mem_singleton x))⟩ : H') ∉
            Set.range emb := by
          rintro ⟨⟨y, hy⟩, hyx⟩
          have : y = x := congrArg Subtype.val hyx
          exact hxH (this ▸ hy)
        let _ : Fintype H := Fintype.ofFinite H
        let _ : Fintype H' := Fintype.ofFinite H'
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_injective_of_notMem emb emb.injective hxNot
      obtain ⟨q, hq⟩ := hdvd
      have hq2 : 2 ≤ q := by
        have hpos : 0 < Nat.card H := Nat.card_pos
        nlinarith
      have hmul2 : 2 * Nat.card H ≤ Nat.card H' := by
        rw [hq]
        nlinarith
      have hH' : Nat.card G ≤ 2 ^ r * Nat.card H' := by
        calc Nat.card G ≤ 2 ^ (r + 1) * Nat.card H := hH
          _ = 2 ^ r * (2 * Nat.card H) := by rw [pow_succ]; ring
          _ ≤ 2 ^ r * Nat.card H' := Nat.mul_le_mul_left _ hmul2
      obtain ⟨T', hT'sub, hT'card, hT'top⟩ := ih H' hH'
      refine ⟨insert x T', ?_, ?_, ?_⟩
      · intro y hy
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hy
        rcases hy with rfl | hy
        · exact hxS
        · exact hT'sub hy
      · exact (Finset.card_insert_le x T').trans (Nat.add_le_add_right hT'card 1)
      · have hcl : Subgroup.closure ((insert x T' : Finset G) : Set G) =
            Subgroup.closure {x} ⊔ Subgroup.closure (T' : Set G) := by
          rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union]
        rw [hcl, ← sup_assoc]
        exact hT'top

private lemma exists_finset_closure_top_of_card_le_two_pow {G : Type*} [Group G] [Finite G]
    (S : Set G) (hS : Subgroup.closure S = ⊤) (m : ℕ) (hG : Nat.card G ≤ 2 ^ m) :
    ∃ T : Finset G, (T : Set G) ⊆ S ∧ T.card ≤ m ∧ Subgroup.closure (T : Set G) = ⊤ := by
  have h1 : Nat.card G ≤ 2 ^ m * Nat.card (⊥ : Subgroup G) := by
    simpa [Nat.card_unique] using hG
  obtain ⟨T, hsub, hcard, htop⟩ := exists_finset_sup_closure_top S hS m ⊥ h1
  exact ⟨T, hsub, hcard, by simpa using htop⟩

/- ### Part 3: Squares subgroup Phi2 and Burnside Basis Decomposition -/

private def Phi2 (G : Type*) [Group G] : Subgroup G :=
  Subgroup.closure { x : G | ∃ g : G, g * g = x }

private lemma Phi2_normal (G : Type*) [Group G] : (Phi2 G).Normal := by
  refine ⟨fun x hx g => ?_⟩
  unfold Phi2 at hx ⊢
  refine Subgroup.closure_induction
    (p := fun y _ => g * y * g⁻¹ ∈ Subgroup.closure { x : G | ∃ a : G, a * a = x })
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, rfl⟩
    apply Subgroup.subset_closure
    refine ⟨g * a * g⁻¹, ?_⟩
    group
  · simp
  · intro x y _ _ hx' hy'
    have heq : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [heq]
    exact Subgroup.mul_mem _ hx' hy'
  · intro x _ hx'
    have heq : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
    rw [heq]
    exact Subgroup.inv_mem _ hx'

private lemma quotient_Phi2_mul_self (G : Type*) [Group G] :
    letI : (Phi2 G).Normal := Phi2_normal G
    ∀ x : G ⧸ Phi2 G, x * x = 1 := by
  intro x
  letI : (Phi2 G).Normal := Phi2_normal G
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Phi2 G) x
  rw [← map_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_closure ⟨g, rfl⟩

private lemma quotient_Phi2_comm (G : Type*) [Group G] :
    letI : (Phi2 G).Normal := Phi2_normal G
    ∀ x y : G ⧸ Phi2 G, x * y = y * x := by
  intro x y
  letI : (Phi2 G).Normal := Phi2_normal G
  have hx := quotient_Phi2_mul_self G x
  have hy := quotient_Phi2_mul_self G y
  have hxy := quotient_Phi2_mul_self G (x * y)
  have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  have hyinv : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  have hxyinv : (x * y)⁻¹ = x * y := inv_eq_of_mul_eq_one_right hxy
  rw [← hxyinv, mul_inv_rev, hxinv, hyinv]

private lemma card_quotient_Phi2_le_two_pow {G : Type*} [Group G] [Finite G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    letI : (Phi2 G).Normal := Phi2_normal G
    Nat.card (G ⧸ Phi2 G) ≤ 2 ^ S.card := by
  classical
  letI : (Phi2 G).Normal := Phi2_normal G
  letI : CommGroup (G ⧸ Phi2 G) :=
    { (inferInstance : Group (G ⧸ Phi2 G)) with mul_comm := quotient_Phi2_comm G }
  let π := QuotientGroup.mk' (Phi2 G)
  let eval : (S → Bool) → (G ⧸ Phi2 G) :=
    fun f => ∏ s : S, if f s then π s.1 else 1
  have hsurj : Function.Surjective eval := by
    have hrange : Subgroup.closure (π '' (S : Set G)) = ⊤ := by
      rw [← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
    let Img : Subgroup (G ⧸ Phi2 G) :=
      { carrier := Set.range eval
        one_mem' := ⟨fun _ => false, by simp [eval]⟩
        mul_mem' := by
          rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩
          refine ⟨fun s => xor (f₁ s) (f₂ s), ?_⟩
          dsimp only [eval]
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro s _
          rcases Bool.eq_false_or_eq_true (f₁ s) with h1 | h1 <;>
            rcases Bool.eq_false_or_eq_true (f₂ s) with h2 | h2 <;>
            simp [h1, h2, quotient_Phi2_mul_self]
        inv_mem' := by
          rintro _ ⟨f, rfl⟩
          refine ⟨f, ?_⟩
          have hsq : eval f * eval f = 1 := quotient_Phi2_mul_self G (eval f)
          exact (inv_eq_of_mul_eq_one_right hsq).symm }
    have hle : Subgroup.closure (π '' (S : Set G)) ≤ Img := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨fun t => decide (t.1 = s), ?_⟩
      dsimp only [eval]
      rw [Finset.prod_eq_single ⟨s, hs⟩]
      · simp
      · intro t _ ht
        have hne : t.1 ≠ s := fun h => ht (Subtype.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    intro q
    have hq : q ∈ Img := hle (hrange ▸ Subgroup.mem_top q)
    exact hq
  calc Nat.card (G ⧸ Phi2 G) ≤ Nat.card (S → Bool) := Nat.card_le_card_of_surjective eval hsurj
    _ = 2 ^ S.card := by
        rw [Nat.card_fun, show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_bool],
          show Nat.card ↥S = S.card by rw [Nat.card_eq_fintype_card, Fintype.card_coe]]

private lemma burnside_two_group {G : Type*} [Group G] [Finite G]
    (h2 : IsPGroup 2 G) {K : Subgroup G} (hsup : K ⊔ Phi2 G = ⊤) : K = ⊤ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Finite (Subgroup G) := finite_subgroup
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  by_contra hne
  let cand : Finset (Subgroup G) := Finset.univ.filter (fun M => K ≤ M ∧ M ≠ ⊤)
  have hKmem : K ∈ cand := by simp [cand, hne]
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image cand (fun M => Nat.card M) ⟨K, hKmem⟩
  simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hMmem
  rcases hMmem with ⟨hKM, hMtop⟩
  have : Group.IsNilpotent G := h2.isNilpotent
  have hMlt : M < ⊤ := lt_top_iff_ne_top.mpr hMtop
  have hMltNorm : M < Subgroup.normalizer (M : Set G) :=
    Group.normalizerCondition_of_isNilpotent M hMlt
  have hNormTop : Subgroup.normalizer (M : Set G) = ⊤ := by
    by_contra hnt
    have hmem : Subgroup.normalizer (M : Set G) ∈ cand := by
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hKM.trans Subgroup.le_normalizer, hnt⟩
    have hle := hMmax _ hmem
    obtain ⟨x, hxN, hxM⟩ := SetLike.exists_of_lt hMltNorm
    let emb : M ↪ Subgroup.normalizer (M : Set G) :=
      ⟨fun y => ⟨y.1, Subgroup.le_normalizer y.2⟩,
        fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hxNot : (⟨x, hxN⟩ : Subgroup.normalizer (M : Set G)) ∉ Set.range emb := by
      rintro ⟨⟨y, hy⟩, hyx⟩
      have hyx' : y = x := congrArg Subtype.val hyx
      exact hxM (hyx' ▸ hy)
    let _ : Fintype M := Fintype.ofFinite _
    let _ : Fintype (Subgroup.normalizer (M : Set G)) := Fintype.ofFinite _
    have hlt : Nat.card M < Nat.card (Subgroup.normalizer (M : Set G)) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_of_notMem emb emb.injective hxNot
    omega
  have : M.Normal := Subgroup.normalizer_eq_top_iff.mp hNormTop
  let Q := G ⧸ M
  have hQ2 : IsPGroup 2 Q := isPGroup_quotient h2 M
  have hQnt : Nontrivial Q := by
    obtain ⟨g, hg⟩ : ∃ g : G, g ∉ M := by
      by_contra h; push Not at h; exact hMtop (top_le_iff.mp (fun x _ => h x))
    exact ⟨⟨QuotientGroup.mk' M g, 1, fun h => hg ((QuotientGroup.eq_one_iff g).mp h)⟩⟩
  have := hQ2.center_nontrivial
  obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center Q)
  have hz_ne : (z : Q) ≠ 1 := fun h => hz1 (Subtype.ext h)
  obtain ⟨r, hr⟩ := hQ2 (z : Q)
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hr)
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at he
    exact hz_ne (orderOf_eq_one_iff.mp he)
  let w : Q := (z : Q) ^ (2 ^ (e - 1))
  have hw_ord : orderOf w = 2 := by
    dsimp only [w]
    rw [orderOf_pow' _ (by positivity), he]
    have hsub : 2 ^ e = 2 ^ (e - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel he_pos]
    rw [hsub, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by positivity)]
  have hw_ne : w ≠ 1 := fun h => by rw [h, orderOf_one] at hw_ord; omega
  let Z : Subgroup Q := Subgroup.zpowers w
  let M' : Subgroup G := Z.comap (QuotientGroup.mk' M)
  have hMltM' : M < M' := by
    have hle : M ≤ M' := fun x hx => by
      change QuotientGroup.mk' M x ∈ Z
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact Z.one_mem
    refine lt_of_le_of_ne hle (fun heq => ?_)
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M w
    have hgM' : g ∈ M' := by change QuotientGroup.mk' M g ∈ Z; rw [hg]; exact Subgroup.mem_zpowers w
    have hgM : g ∈ M := heq ▸ hgM'
    exact hw_ne (hg ▸ (QuotientGroup.eq_one_iff g).mpr hgM)
  have hM'top : M' = ⊤ := by
    by_contra hne'
    have hmem' : M' ∈ cand := by
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hKM.trans hMltM'.le, hne'⟩
    have hle := hMmax M' hmem'
    obtain ⟨x, hxM', hxM⟩ := SetLike.exists_of_lt hMltM'
    let emb : M ↪ M' :=
      ⟨fun y => ⟨y.1, hMltM'.le y.2⟩, fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hxNot : (⟨x, hxM'⟩ : M') ∉ Set.range emb := by
      rintro ⟨⟨y, hy⟩, hyx⟩
      have hyx' : y = x := congrArg Subtype.val hyx
      exact hxM (hyx' ▸ hy)
    let _ : Fintype M := Fintype.ofFinite _
    let _ : Fintype M' := Fintype.ofFinite _
    have hlt : Nat.card M < Nat.card M' := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_of_notMem emb emb.injective hxNot
    omega
  have hZtop : Z = ⊤ := by
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M q
    have hg : g ∈ M' := hM'top ▸ Subgroup.mem_top g
    simpa [M'] using hg
  have hQcard : Nat.card Q = 2 := by
    have h1 : Nat.card Z = Nat.card Q := by
      rw [hZtop]
      exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Subgroup.mem_top _)
    rw [← h1, Nat.card_zpowers, hw_ord]
  have hPhi_le_M : Phi2 G ≤ M := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g, rfl⟩
    apply (QuotientGroup.eq_one_iff (g * g)).mp
    change QuotientGroup.mk' M g * QuotientGroup.mk' M g = 1
    let _ : Fintype Q := Fintype.ofFinite Q
    rw [Nat.card_eq_fintype_card] at hQcard
    rw [← pow_two, ← hQcard]
    exact pow_card_eq_one
  have hleM : K ⊔ Phi2 G ≤ M := sup_le hKM hPhi_le_M
  rw [hsup] at hleM
  exact hMtop (top_le_iff.mp hleM)

private lemma map_Phi2_of_surjective {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (hφ : Function.Surjective φ) : (Phi2 G).map φ = Phi2 H := by
  unfold Phi2
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨φ g, (map_mul φ g g).symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨g, rfl⟩ := hφ h
    exact ⟨g * g, ⟨g, rfl⟩, map_mul φ g g⟩

private lemma Phi2_pi {s : ℕ} (P : Fin s → Type) [∀ j, Group (P j)] :
    Phi2 (∀ j : Fin s, P j) = Subgroup.pi Set.univ (fun j => Phi2 (P j)) := by
  classical
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g, rfl⟩ j _
    exact Subgroup.subset_closure ⟨g j, rfl⟩
  · intro g hg
    have hsingle_in : ∀ (j : Fin s) (x : P j), x ∈ Phi2 (P j) →
        Pi.mulSingle j x ∈ Phi2 (∀ i, P i) := by
      intro j x hxj
      have hmap : (Phi2 (P j)).map (MonoidHom.mulSingle P j) ≤ Phi2 (∀ i, P i) := by
        unfold Phi2
        rw [MonoidHom.map_closure]
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        exact Subgroup.subset_closure ⟨Pi.mulSingle j a, (map_mul (MonoidHom.mulSingle P j) a a).symm⟩
      exact hmap ⟨x, hxj, rfl⟩
    have hsupp : ∀ n : ℕ, ∀ f : ∀ j : Fin s, P j,
        (∀ j : Fin s, j.val < n → f j ∈ Phi2 (P j)) →
        (∀ j : Fin s, n ≤ j.val → f j = 1) →
        f ∈ Phi2 (∀ j : Fin s, P j) := by
      intro n
      induction n with
      | zero =>
        intro f _ h1
        have hf1 : f = 1 := funext fun j => h1 j (Nat.zero_le _)
        rw [hf1]; exact (Phi2 _).one_mem
      | succ n ih =>
        intro f hmem h1
        by_cases hlt : n < s
        · let j₀ : Fin s := ⟨n, hlt⟩
          let f' : ∀ j : Fin s, P j := fun j => if j = j₀ then 1 else f j
          have hf'_in : f' ∈ Phi2 (∀ j : Fin s, P j) := by
            apply ih f'
            · intro j hj
              have hjne : j ≠ j₀ := fun h => by subst h; simp [j₀] at hj
              simpa [f', hjne] using hmem j (by omega)
            · intro j hj
              by_cases hj0 : j = j₀
              · simp [f', hj0]
              · have : n + 1 ≤ j.val := by
                  have hne : j.val ≠ n := fun h => hj0 (Fin.ext h)
                  omega
                simpa [f', hj0] using h1 j this
          have hmul : f = f' * Pi.mulSingle j₀ (f j₀) := by
            funext j
            by_cases hj0 : j = j₀
            · subst hj0; simp [f']
            · simp [f', hj0]
          rw [hmul]
          exact (Phi2 _).mul_mem hf'_in (hsingle_in j₀ (f j₀) (hmem j₀ (by simp [j₀])))
        · exact ih f (fun j hj => hmem j (by omega)) (fun j hj => by omega)
    exact hsupp s g (fun j _ => hg j (Set.mem_univ j)) (fun j hj => by omega)

/-- Burnside basis decomposition of A adapted to the surjective projection A -> Pi P_j. -/
private lemma exists_adapted_generating_set
    {r s k dA : ℕ} (R : Fin r → Type) [∀ i, Group (R i)] [∀ i, Finite (R i)]
    (P : Fin s → Type) [∀ j, Group (P j)] [∀ j, Finite (P j)]
    (hR : ∀ i, IsPGroup 2 (R i))
    (hP : ∀ j, IsPGroup 2 (P j) ∧ Nat.card (P j) ≤ 2 ^ k)
    (A : Subgroup ((∀ i : Fin r, R i) × (∀ j : Fin s, P j)))
    [DecidableEq A]
    (hAsurj : Function.Surjective (fun a : A => a.1.2))
    (S₀ : Finset A) (hS₀card : S₀.card ≤ dA) (hS₀gen : Subgroup.closure (S₀ : Set A) = ⊤) :
    ∃ (Z_N : Finset A) (Z_fam : Fin s → Finset A),
      (∀ z ∈ Z_N, z.1.2 = 1) ∧
      (∀ j, (Z_fam j).card ≤ k ∧ ∀ z ∈ Z_fam j, z.1.2 j ≠ 1 ∧ ∀ j', j' ≠ j → z.1.2 j' = 1) ∧
      (Z_N ∪ Finset.univ.biUnion Z_fam).card ≤ dA ∧
      Subgroup.closure ((Z_N ∪ Finset.univ.biUnion Z_fam : Finset A) : Set A) = ⊤ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let Pprod := ∀ j : Fin s, P j
  let π : A →* Pprod := (MonoidHom.snd (∀ i : Fin r, R i) Pprod).comp A.subtype
  have hπ_surj : Function.Surjective π := hAsurj
  have hA2 : IsPGroup 2 A :=
    isPGroup_subgroup (isPGroup_prod (isPGroup_pi hR) (isPGroup_pi (fun j => (hP j).1))) A
  have hP2 : IsPGroup 2 Pprod := isPGroup_pi (fun j => (hP j).1)
  letI : (Phi2 A).Normal := Phi2_normal A
  letI : (Phi2 Pprod).Normal := Phi2_normal Pprod
  letI : ∀ j, (Phi2 (P j)).Normal := fun j => Phi2_normal (P j)
  let V := A ⧸ Phi2 A
  let W := Pprod ⧸ Phi2 Pprod
  have hV2 : IsPGroup 2 V := isPGroup_quotient hA2 (Phi2 A)
  have hW2 : IsPGroup 2 W := isPGroup_quotient hP2 (Phi2 Pprod)
  have hVcard_le : Nat.card V ≤ 2 ^ dA :=
    (card_quotient_Phi2_le_two_pow S₀ hS₀gen).trans (Nat.pow_le_pow_right (by decide) hS₀card)
  -- Induced surjective hom πbar : V →* W
  let πbar : V →* W :=
    QuotientGroup.map (Phi2 A) (Phi2 Pprod) π (by
      rw [← Subgroup.map_le_iff_le_comap, map_Phi2_of_surjective π hπ_surj])
  have hπbar_surj : Function.Surjective πbar := by
    intro w
    obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective (Phi2 Pprod) w
    obtain ⟨a, rfl⟩ := hπ_surj p
    exact ⟨QuotientGroup.mk' (Phi2 A) a, rfl⟩
  -- Product decomposition W ≃* ∀ j, (P j ⧸ Phi2 (P j))
  let toProd : Pprod →* ∀ j : Fin s, P j ⧸ Phi2 (P j) :=
    MonoidHom.pi (fun j => (QuotientGroup.mk' (Phi2 (P j))).comp (Pi.evalMonoidHom P j))
  have htoProd_surj : Function.Surjective toProd := by
    intro f
    choose p hp using fun j => QuotientGroup.mk'_surjective (Phi2 (P j)) (f j)
    exact ⟨p, funext hp⟩
  have htoProd_ker : toProd.ker = Phi2 Pprod := by
    rw [Phi2_pi]
    ext p
    simp only [MonoidHom.mem_ker]
    constructor
    · intro hp j _
      have hj := congrFun hp j
      exact (QuotientGroup.eq_one_iff (p j)).mp hj
    · intro hp
      funext j
      exact (QuotientGroup.eq_one_iff (p j)).mpr (hp j (Set.mem_univ j))
  let eW : W ≃* ∀ j : Fin s, P j ⧸ Phi2 (P j) :=
    (QuotientGroup.quotientMulEquivOfEq htoProd_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective toProd htoProd_surj)
  -- Exponent sizes of ker πbar and each W_j
  have hker2 : IsPGroup 2 πbar.ker := isPGroup_subgroup hV2 πbar.ker
  obtain ⟨dN', hdN'⟩ := hker2.exists_card_eq
  choose dj hdj using fun j => (isPGroup_quotient (hP j).1 (Phi2 (P j))).exists_card_eq
  have hdj_le : ∀ j, dj j ≤ k := by
    intro j
    have h1 : 2 ^ dj j ≤ 2 ^ k := by
      rw [← hdj j]
      exact (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)).trans (hP j).2
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
  have hWcard : Nat.card W = 2 ^ (∑ j : Fin s, dj j) := by
    rw [Nat.card_congr eW.toEquiv, Nat.card_pi]
    calc ∏ j : Fin s, Nat.card (P j ⧸ Phi2 (P j))
        = ∏ j : Fin s, 2 ^ dj j := Finset.prod_congr rfl (fun j _ => hdj j)
      _ = 2 ^ (∑ j : Fin s, dj j) := Finset.prod_pow_eq_pow_sum _ _ _
  have hsum_le : dN' + ∑ j : Fin s, dj j ≤ dA := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup πbar.ker
    have hq : Nat.card (V ⧸ πbar.ker) = Nat.card W :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πbar hπbar_surj).toEquiv
    rw [hq, hWcard, hdN', mul_comm, ← pow_add] at hlag
    have hpow : 2 ^ (dN' + ∑ j : Fin s, dj j) ≤ 2 ^ dA := hlag ▸ hVcard_le
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  -- Choose generating set of πbar.ker of size ≤ dN' and lift to Z_N ⊆ N
  have hU_ker : ∃ U : Finset πbar.ker, U.card ≤ dN' ∧ Subgroup.closure (U : Set πbar.ker) = ⊤ := by
    obtain ⟨U, _, hUcard, hUtop⟩ :=
      exists_finset_closure_top_of_card_le_two_pow (Set.univ : Set πbar.ker)
        (by simp) dN' (le_of_eq hdN')
    exact ⟨U, hUcard, hUtop⟩
  obtain ⟨U_N, hUN_card, hUN_gen⟩ := hU_ker
  have hker_lift : ∀ u : πbar.ker, ∃ a : A, a.1.2 = 1 ∧ QuotientGroup.mk' (Phi2 A) a = u.1 := by
    intro u
    obtain ⟨a₀, ha₀⟩ := QuotientGroup.mk'_surjective (Phi2 A) u.1
    have hπa₀ : π a₀ ∈ Phi2 Pprod := by
      have hu : πbar u.1 = 1 := u.2
      rw [← ha₀] at hu
      exact (QuotientGroup.eq_one_iff (π a₀)).mp hu
    rw [← map_Phi2_of_surjective π hπ_surj] at hπa₀
    obtain ⟨x, hxPhi, hxa₀⟩ := hπa₀
    refine ⟨a₀ * x⁻¹, ?_, ?_⟩
    · change π (a₀ * x⁻¹) = 1
      rw [map_mul, map_inv, hxa₀, mul_inv_cancel]
    · have hx1 : QuotientGroup.mk' (Phi2 A) x = 1 :=
        (QuotientGroup.eq_one_iff x).mpr hxPhi
      rw [map_mul, map_inv, hx1, inv_one, mul_one, ha₀]
  choose liftN hliftN_ker hliftN_mk using hker_lift
  let Z_N : Finset A := U_N.image liftN
  have hZN_sub : ∀ z ∈ Z_N, z.1.2 = 1 := by
    intro z hz
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
    exact hliftN_ker u
  have hZN_card : Z_N.card ≤ dN' := Finset.card_image_le.trans hUN_card
  -- For each j, choose generating set of P j ⧸ Phi2 (P j) of size ≤ dj j (excluding 1!) and lift
  have hB_each : ∀ j : Fin s, ∃ B : Finset (P j ⧸ Phi2 (P j)),
      (∀ b ∈ B, b ≠ 1) ∧ B.card ≤ dj j ∧ Subgroup.closure (B : Set (P j ⧸ Phi2 (P j))) = ⊤ := by
    intro j
    have hne1_gen : Subgroup.closure { x : P j ⧸ Phi2 (P j) | x ≠ 1 } = ⊤ := by
      apply top_le_iff.mp
      intro x _
      by_cases hx : x = 1
      · rw [hx]; exact Subgroup.one_mem _
      · exact Subgroup.subset_closure hx
    obtain ⟨B, hBsub, hBcard, hBgen⟩ :=
      exists_finset_closure_top_of_card_le_two_pow { x : P j ⧸ Phi2 (P j) | x ≠ 1 }
        hne1_gen (dj j) (le_of_eq (hdj j))
    exact ⟨B, fun b hb => hBsub hb, hBcard, hBgen⟩
  choose B_fam hB_ne1 hB_card hB_gen using hB_each
  have hliftP_ex : ∀ (j : Fin s) (b : P j ⧸ Phi2 (P j)),
      ∃ a : A, QuotientGroup.mk' (Phi2 (P j)) (a.1.2 j) = b ∧ ∀ j', j' ≠ j → a.1.2 j' = 1 := by
    intro j b
    obtain ⟨p, hp⟩ := QuotientGroup.mk'_surjective (Phi2 (P j)) b
    obtain ⟨a, ha⟩ := hπ_surj (Pi.mulSingle j p)
    refine ⟨a, ?_, ?_⟩
    · have hj : a.1.2 j = p := by
        have := congrFun ha j
        simpa [π] using this
      rw [hj, hp]
    · intro j' hj'
      have := congrFun ha j'
      simpa [π, Pi.mulSingle_eq_of_ne hj'] using this
  choose liftP hliftP_mk hliftP_zero using hliftP_ex
  let Z_fam : Fin s → Finset A := fun j => (B_fam j).image (liftP j)
  have hZfam_prop : ∀ j, (Z_fam j).card ≤ k ∧
      ∀ z ∈ Z_fam j, z.1.2 j ≠ 1 ∧ ∀ j', j' ≠ j → z.1.2 j' = 1 := by
    intro j
    refine ⟨(Finset.card_image_le.trans (hB_card j)).trans (hdj_le j), ?_⟩
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨?_, hliftP_zero j b⟩
    intro h1
    have := hliftP_mk j b
    rw [h1, map_one] at this
    exact hB_ne1 j b hb this.symm
  let Z : Finset A := Z_N ∪ Finset.univ.biUnion Z_fam
  have hZ_card : Z.card ≤ dA := by
    calc Z.card ≤ Z_N.card + (Finset.univ.biUnion Z_fam).card := Finset.card_union_le _ _
      _ ≤ Z_N.card + ∑ j : Fin s, (Z_fam j).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ dN' + ∑ j : Fin s, dj j :=
          Nat.add_le_add hZN_card (Finset.sum_le_sum (fun j _ => Finset.card_image_le.trans (hB_card j)))
      _ ≤ dA := hsum_le
  -- Prove Subgroup.closure Z = ⊤ via Burnside
  have hZ_gen : Subgroup.closure (Z : Set A) = ⊤ := by
    apply burnside_two_group hA2
    let K : Subgroup A := Subgroup.closure (Z : Set A)
    let Kbar : Subgroup V := K.map (QuotientGroup.mk' (Phi2 A))
    have hKbar_top : Kbar = ⊤ := by
      -- First show Kbar.map πbar = ⊤
      have hmap_top : Kbar.map πbar = ⊤ := by
        have hcomp : (Kbar.map πbar).map eW.toMonoidHom = ⊤ := by
          apply top_le_iff.mp
          intro f _
          have hsingle_in : ∀ (j : Fin s) (y : P j ⧸ Phi2 (P j)),
              Pi.mulSingle j y ∈ (Kbar.map πbar).map eW.toMonoidHom := by
            intro j y
            have hmem : y ∈ Subgroup.closure (B_fam j : Set (P j ⧸ Phi2 (P j))) := by
              rw [hB_gen j]; exact Subgroup.mem_top _
            have hsingle_le : (Subgroup.closure (B_fam j : Set (P j ⧸ Phi2 (P j)))).map
                (MonoidHom.mulSingle (fun i => P i ⧸ Phi2 (P i)) j) ≤
                (Kbar.map πbar).map eW.toMonoidHom := by
              rw [MonoidHom.map_closure]
              apply (Subgroup.closure_le _).mpr
              rintro _ ⟨b, hb, rfl⟩
              have haZ : liftP j b ∈ Z := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hb⟩)
              have haK : liftP j b ∈ K := Subgroup.subset_closure haZ
              refine ⟨πbar (QuotientGroup.mk' (Phi2 A) (liftP j b)),
                ⟨QuotientGroup.mk' (Phi2 A) (liftP j b), ⟨liftP j b, haK, rfl⟩, rfl⟩, ?_⟩
              funext j'
              change QuotientGroup.mk' (Phi2 (P j')) ((liftP j b).1.2 j') =
                Pi.mulSingle (M := fun i : Fin s => P i ⧸ Phi2 (P i)) j b j'
              by_cases hj' : j' = j
              · subst hj'; simp [hliftP_mk]
              · simp [hliftP_zero j b j' hj', Pi.mulSingle_eq_of_ne hj']
            exact hsingle_le ⟨y, hmem, rfl⟩
          have hsupp : ∀ n : ℕ, ∀ g : ∀ j : Fin s, P j ⧸ Phi2 (P j),
              (∀ j : Fin s, n ≤ j.val → g j = 1) →
              g ∈ (Kbar.map πbar).map eW.toMonoidHom := by
            intro n
            induction n with
            | zero =>
              intro g h1
              have hg1 : g = 1 := funext fun j => h1 j (Nat.zero_le _)
              rw [hg1]; exact Subgroup.one_mem _
            | succ n ih =>
              intro g h1
              by_cases hlt : n < s
              · let j₀ : Fin s := ⟨n, hlt⟩
                let g' : ∀ j : Fin s, P j ⧸ Phi2 (P j) := fun j => if j = j₀ then 1 else g j
                have hg'_in : g' ∈ (Kbar.map πbar).map eW.toMonoidHom := by
                  apply ih g'
                  intro j hj
                  by_cases hj0 : j = j₀
                  · simp [g', hj0]
                  · have : n + 1 ≤ j.val := by
                      have hne : j.val ≠ n := fun h => hj0 (Fin.ext h)
                      omega
                    simpa [g', hj0] using h1 j this
                have hmul : g = g' * Pi.mulSingle j₀ (g j₀) := by
                  funext j
                  by_cases hj0 : j = j₀
                  · subst hj0; simp [g']
                  · simp [g', hj0]
                rw [hmul]
                exact Subgroup.mul_mem _ hg'_in (hsingle_in j₀ (g j₀))
              · exact ih g (fun j hj => by omega)
          exact hsupp s f (fun j hj => by omega)
        have h1 := congrArg (Subgroup.map eW.symm.toMonoidHom) hcomp
        have hlhs : ((Kbar.map πbar).map eW.toMonoidHom).map eW.symm.toMonoidHom = Kbar.map πbar := by
          ext x; simp [Subgroup.mem_map]
        rw [hlhs, Subgroup.map_top_of_surjective _ eW.symm.surjective] at h1
        exact h1
      -- Second show πbar.ker ≤ Kbar
      have hker_le : πbar.ker ≤ Kbar := by
        intro v hv
        have hu : (⟨v, hv⟩ : πbar.ker) ∈ Subgroup.closure (U_N : Set πbar.ker) := by
          rw [hUN_gen]; exact Subgroup.mem_top _
        have hsub : (Subgroup.closure (U_N : Set πbar.ker)).map πbar.ker.subtype ≤ Kbar := by
          rw [MonoidHom.map_closure]
          apply (Subgroup.closure_le _).mpr
          rintro _ ⟨u, huU, rfl⟩
          refine ⟨liftN u, Subgroup.subset_closure ?_, hliftN_mk u⟩
          exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem liftN huU))
        exact hsub ⟨⟨v, hv⟩, hu, rfl⟩
      -- Combine to conclude Kbar = ⊤
      apply top_le_iff.mp
      intro v _
      have hv' : πbar v ∈ Kbar.map πbar := hmap_top ▸ Subgroup.mem_top _
      obtain ⟨w, hwK, hwv⟩ := hv'
      have hvw : w⁻¹ * v ∈ πbar.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hwv, inv_mul_cancel]
      simpa [mul_assoc] using Kbar.mul_mem hwK (hker_le hvw)
    -- Lift Kbar = ⊤ to K ⊔ Phi2 A = ⊤
    apply top_le_iff.mp
    intro a _
    have ha : QuotientGroup.mk' (Phi2 A) a ∈ Kbar := hKbar_top ▸ Subgroup.mem_top _
    obtain ⟨k', hk', hka⟩ := ha
    have hdiff : k'⁻¹ * a ∈ Phi2 A :=
      (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' (Phi2 A) (k'⁻¹ * a) = 1
        rw [map_mul, map_inv, hka, inv_mul_cancel])
    simpa [mul_assoc] using Subgroup.mul_mem (K ⊔ Phi2 A)
      ((le_sup_left : K ≤ K ⊔ Phi2 A) hk') ((le_sup_right : Phi2 A ≤ K ⊔ Phi2 A) hdiff)
  exact ⟨Z_N, Z_fam, hZN_sub, hZfam_prop, hZ_card, hZ_gen⟩

/- ### Part 4: Lemma 4.4 (Commutator-fiber generating set) -/

private lemma exists_centralizing_gen_set {G : Type*} [Group G] [Finite G] [DecidableEq G]
    (Z Z₁ T : Finset G) (hZ : Subgroup.closure (Z : Set G) = ⊤)
    (L : Subgroup G)
    (hcomm : ∀ z ∈ Z, z ∉ Z₁ → ∀ t ∈ T, ⁅t, z⁆ ∈ L) :
    ∃ X Y : Finset G,
      X.card ≤ (Nat.card L) ^ T.card ∧
      Y.card ≤ Z.card ∧
      (∀ y ∈ Y, ∀ t ∈ T, y * t = t * y) ∧
      Subgroup.closure ((Z₁ ∪ X ∪ Y : Finset G) : Set G) = ⊤ := by
  classical
  let Z₂ : Finset G := Z \ Z₁
  let tag : Z₂ → (T → L) := fun z t =>
    ⟨⁅t.1, z.1⁆, hcomm z.1 (Finset.mem_sdiff.mp z.2).1 (Finset.mem_sdiff.mp z.2).2 t.1 t.2⟩
  let imgs : Finset (T → L) := Finset.univ.image tag
  let rep : (T → L) → G := fun v =>
    if hv : ∃ z : Z₂, tag z = v then hv.choose.1 else 1
  have hrep_spec : ∀ z : Z₂, ∃ z' : Z₂, rep (tag z) = z'.1 ∧ tag z' = tag z := by
    intro z
    have hv : ∃ z' : Z₂, tag z' = tag z := ⟨z, rfl⟩
    refine ⟨hv.choose, ?_, hv.choose_spec⟩
    simp only [rep, dif_pos hv]
  let X : Finset G := imgs.image rep
  let Y' : Finset G := Z₂.attach.image (fun z => (rep (tag z))⁻¹ * z.1)
  refine ⟨X, Y', ?_, ?_, ?_, ?_⟩
  · have h1 : X.card ≤ imgs.card := Finset.card_image_le
    have h2 : imgs.card ≤ Nat.card (T → L) := by
      let _ : Fintype (T → L) := Fintype.ofFinite (T → L)
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_le_univ imgs
    have h3 : Nat.card (T → L) = (Nat.card L) ^ T.card := by
      rw [Nat.card_fun, show Nat.card ↥T = T.card by rw [Nat.card_eq_fintype_card, Fintype.card_coe]]
    exact (h1.trans h2).trans (le_of_eq h3)
  · calc Y'.card ≤ Z₂.attach.card := Finset.card_image_le
      _ = Z₂.card := Finset.card_attach
      _ ≤ Z.card := Finset.card_le_card Finset.sdiff_subset
  · intro y hy t ht
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z', hz'eq, hz'tag⟩ := hrep_spec z
    rw [hz'eq]
    have hteq : ⁅t, z'.1⁆ = ⁅t, z.1⁆ := by
      have := congrFun hz'tag ⟨t, ht⟩
      exact congrArg Subtype.val this
    change t * z'.1 * t⁻¹ * z'.1⁻¹ = t * z.1 * t⁻¹ * z.1⁻¹ at hteq
    have h1 : z'.1 * t⁻¹ * z'.1⁻¹ = z.1 * t⁻¹ * z.1⁻¹ := by
      have := mul_left_cancel (a := t) (by simpa [mul_assoc] using hteq)
      simpa [mul_assoc] using this
    have h2 : z'.1⁻¹ * z.1 * t⁻¹ = t⁻¹ * (z'.1⁻¹ * z.1) := by
      calc z'.1⁻¹ * z.1 * t⁻¹ = z'.1⁻¹ * (z.1 * t⁻¹ * z.1⁻¹) * z.1 := by group
        _ = z'.1⁻¹ * (z'.1 * t⁻¹ * z'.1⁻¹) * z.1 := by rw [← h1]
        _ = t⁻¹ * (z'.1⁻¹ * z.1) := by group
    have h3 : t * (z'.1⁻¹ * z.1 * t⁻¹) * t = t * (t⁻¹ * (z'.1⁻¹ * z.1)) * t := by rw [h2]
    simpa [mul_assoc] using h3.symm
  · apply le_antisymm le_top
    rw [← hZ]
    apply (Subgroup.closure_le _).mpr
    intro z hz
    by_cases hz1 : z ∈ Z₁
    · exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hz1)))
    · have hz2 : z ∈ Z₂ := Finset.mem_sdiff.mpr ⟨hz, hz1⟩
      let zz : Z₂ := ⟨z, hz2⟩
      have hxmem : rep (tag zz) ∈ X :=
        Finset.mem_image_of_mem rep (Finset.mem_image_of_mem tag (Finset.mem_univ zz))
      have hymem : (rep (tag zz))⁻¹ * z ∈ Y' :=
        Finset.mem_image_of_mem (fun w : Z₂ => (rep (tag w))⁻¹ * w.1) (Finset.mem_attach Z₂ zz)
      have hxcl : rep (tag zz) ∈ Subgroup.closure ((Z₁ ∪ X ∪ Y' : Finset G) : Set G) :=
        Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hxmem)))
      have hycl : (rep (tag zz))⁻¹ * z ∈ Subgroup.closure ((Z₁ ∪ X ∪ Y' : Finset G) : Set G) :=
        Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right _ hymem))
      simpa [mul_assoc] using Subgroup.mul_mem _ hxcl hycl

/- ### Part 5: Lemma 4.5 (Counting normal subgroups of bounded index in L) -/

private lemma exists_normal_index_two_of_lt {A : Type*} [Group A] [Finite A]
    (hA2 : IsPGroup 2 A) {H L : Subgroup A} [H.Normal] [L.Normal] (hHL : H < L) :
    ∃ M : Subgroup A, M.Normal ∧ H ≤ M ∧ M < L ∧ Nat.card (L ⧸ M.subgroupOf L) = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Finite (Subgroup A) := finite_subgroup
  let _ : Fintype (Subgroup A) := Fintype.ofFinite (Subgroup A)
  let cand : Finset (Subgroup A) :=
    Finset.univ.filter (fun M => M.Normal ∧ H ≤ M ∧ M < L)
  have hHmem : H ∈ cand := by
    simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨inferInstance, le_rfl, hHL⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image cand (fun M => Nat.card M) ⟨H, hHmem⟩
  simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hMmem
  rcases hMmem with ⟨hMnorm, hHM, hML⟩
  have : M.Normal := hMnorm
  refine ⟨M, hMnorm, hHM, hML, ?_⟩
  let Q := A ⧸ M
  have hQ2 : IsPGroup 2 Q := isPGroup_quotient hA2 M
  let Lbar : Subgroup Q := L.map (QuotientGroup.mk' M)
  have : Lbar.Normal := Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective M)
  -- Action of Q on Lbar by conjugation
  letI : MulAction Q Lbar :=
    { smul := fun g x => ⟨g * x.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 g⟩
      one_smul := fun x => Subtype.ext (by change (1 : Q) * x.1 * (1 : Q)⁻¹ = x.1; simp)
      mul_smul := fun g₁ g₂ x => Subtype.ext (by
        change (g₁ * g₂) * x.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * x.1 * g₂⁻¹) * g₁⁻¹; group) }
  have hLbar_nt : Nontrivial Lbar := by
    obtain ⟨x, hxL, hxM⟩ := SetLike.exists_of_lt hML
    refine ⟨⟨⟨QuotientGroup.mk' M x, ⟨x, hxL, rfl⟩⟩, 1, fun h => ?_⟩⟩
    exact hxM ((QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val h))
  have hLbar2 : IsPGroup 2 Lbar := isPGroup_subgroup hQ2 Lbar
  have h2dvd : 2 ∣ Nat.card Lbar := by
    obtain ⟨n, hn0, hn⟩ := hLbar2.nontrivial_iff_card.mp hLbar_nt
    exact hn.symm ▸ dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp hn0)
  have h1fix : (1 : Lbar) ∈ MulAction.fixedPoints Q Lbar := fun g =>
    Subtype.ext (by change g * 1 * g⁻¹ = 1; simp)
  obtain ⟨z, hzfix, hz1⟩ :=
    hQ2.exists_fixed_point_of_prime_dvd_card_of_fixed_point Lbar h2dvd h1fix
  have hz_ne : (z : Q) ≠ 1 := fun h => hz1 (Subtype.ext h).symm
  obtain ⟨r, hr⟩ := hQ2 (z : Q)
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hr)
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at he
    exact hz_ne (orderOf_eq_one_iff.mp he)
  let w : Q := (z : Q) ^ (2 ^ (e - 1))
  have hw_ord : orderOf w = 2 := by
    dsimp only [w]
    rw [orderOf_pow' _ (by positivity), he]
    have hsub : 2 ^ e = 2 ^ (e - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel he_pos]
    rw [hsub, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by positivity)]
  have hw_ne : w ≠ 1 := fun h => by rw [h, orderOf_one] at hw_ord; omega
  have hw_Lbar : w ∈ Lbar := Lbar.pow_mem z.2 _
  have hw_center : w ∈ Subgroup.center Q := by
    have hz_center : (z : Q) ∈ Subgroup.center Q := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hfg : g * (z : Q) * g⁻¹ = (z : Q) := congrArg Subtype.val (hzfix g)
      calc g * (z : Q) = (g * (z : Q) * g⁻¹) * g := by group
        _ = (z : Q) * g := by rw [hfg]
    exact Subgroup.pow_mem (Subgroup.center Q) hz_center _
  let Z : Subgroup Q := Subgroup.zpowers w
  have : Z.Normal := ⟨fun x hx g => by
    have hxc : x ∈ Subgroup.center Q := (Subgroup.zpowers_le.mpr hw_center) hx
    rw [Subgroup.mem_center_iff.mp hxc g, mul_inv_cancel_right]
    exact hx⟩
  have hZ_le_Lbar : Z ≤ Lbar := Subgroup.zpowers_le.mpr hw_Lbar
  let M' : Subgroup A := Z.comap (QuotientGroup.mk' M)
  have : M'.Normal := Subgroup.Normal.comap inferInstance (QuotientGroup.mk' M)
  have hMltM' : M < M' := by
    have hle : M ≤ M' := fun x hx => by
      change QuotientGroup.mk' M x ∈ Z
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]; exact Z.one_mem
    refine lt_of_le_of_ne hle (fun heq => ?_)
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M w
    have hgM' : g ∈ M' := by change QuotientGroup.mk' M g ∈ Z; rw [hg]; exact Subgroup.mem_zpowers w
    exact hw_ne (hg ▸ (QuotientGroup.eq_one_iff g).mpr (heq ▸ hgM'))
  have hM'leL : M' ≤ L := by
    intro x hx
    have hxLbar : QuotientGroup.mk' M x ∈ Lbar := hZ_le_Lbar hx
    obtain ⟨y, hyL, hyx⟩ := hxLbar
    have hdiff : y⁻¹ * x ∈ M := (QuotientGroup.eq_one_iff _).mp (by
      change QuotientGroup.mk' M (y⁻¹ * x) = 1
      rw [map_mul, map_inv, hyx, inv_mul_cancel])
    simpa [mul_assoc] using L.mul_mem hyL (hML.le hdiff)
  have hM'eqL : M' = L := by
    by_contra hne
    have hlt : M' < L := lt_of_le_of_ne hM'leL hne
    have hmem : M' ∈ cand := by
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨inferInstance, hHM.trans hMltM'.le, hlt⟩
    have hle := hMmax M' hmem
    obtain ⟨x, hxM', hxM⟩ := SetLike.exists_of_lt hMltM'
    let emb : M ↪ M' :=
      ⟨fun y => ⟨y.1, hMltM'.le y.2⟩, fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hxNot : (⟨x, hxM'⟩ : M') ∉ Set.range emb := by
      rintro ⟨⟨y, hy⟩, hyx⟩
      have hyx' : y = x := congrArg Subtype.val hyx
      exact hxM (hyx' ▸ hy)
    let _ : Fintype M := Fintype.ofFinite _
    let _ : Fintype M' := Fintype.ofFinite _
    have hcardlt : Nat.card M < Nat.card M' := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_of_notMem emb emb.injective hxNot
    omega
  have hZeqLbar : Z = Lbar := by
    dsimp only [Lbar]
    rw [← hM'eqL]
    exact (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) Z).symm
  -- Relate L ⧸ M.subgroupOf L to Lbar
  let πL : L →* Lbar :=
    { toFun := fun x => ⟨QuotientGroup.mk' M x.1, ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
  have hπL_surj : Function.Surjective πL := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hπL_ker : πL.ker = M.subgroupOf L := by
    ext ⟨x, hx⟩
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    constructor
    · intro h
      exact (QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val h)
    · intro h
      exact Subtype.ext ((QuotientGroup.eq_one_iff x).mpr h)
  have hcardEq : Nat.card (L ⧸ M.subgroupOf L) = Nat.card Lbar := by
    rw [← hπL_ker]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πL hπL_surj).toEquiv
  rw [hcardEq, ← hZeqLbar, Nat.card_zpowers, hw_ord]

private lemma card_index_two_normal_subgroups_le {A : Type*} [Group A] [Finite A]
    (L : Subgroup A) [L.Normal] (d : ℕ)
    (hLgen : ∃ S : Finset A, (S : Set A) ⊆ (L : Set A) ∧ S.card ≤ d ∧
      Subgroup.normalClosure (S : Set A) = L) :
    Nat.card { M : Subgroup A // M.Normal ∧ M ≤ L ∧ Nat.card (L ⧸ M.subgroupOf L) = 2 } ≤
      2 ^ d - 1 := by
  classical
  have : Finite (Subgroup A) := finite_subgroup
  obtain ⟨S, hSsub, hScard, hSgen⟩ := hLgen
  let Target := { f : S → Bool // ∃ s : S, f s = false }
  let chi : { M : Subgroup A // M.Normal ∧ M ≤ L ∧ Nat.card (L ⧸ M.subgroupOf L) = 2 } → Target :=
    fun M => ⟨fun s => decide (s.1 ∈ M.1), by
      by_contra hall
      push Not at hall
      have hsub : (S : Set A) ⊆ (M.1 : Set A) := by
        intro x hx
        have h1 : decide (x ∈ M.1) = true := by
          cases hb : decide (x ∈ M.1)
          · exact (hall ⟨x, hx⟩ hb).elim
          · rfl
        exact of_decide_eq_true h1
      have : M.1.Normal := M.2.1
      have hLleM : L ≤ M.1 :=
        le_trans (le_of_eq hSgen.symm) (Subgroup.normalClosure_le_normal hsub)
      have htop : M.1.subgroupOf L = ⊤ := by
        ext ⟨x, hx⟩; simp [Subgroup.mem_subgroupOf, hLleM hx]
      have hcard1 : Nat.card (L ⧸ M.1.subgroupOf L) = 1 := by
        rw [htop]
        have : Subsingleton (L ⧸ (⊤ : Subgroup L)) := ⟨fun a b => by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
          obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ b
          rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
          exact Subgroup.mem_top _⟩
        exact Nat.card_unique
      have := M.2.2.2
      omega⟩
  have hchi_inj : Function.Injective chi := by
    intro M₁ M₂ heq
    have hM12_S : ∀ s ∈ S, s ∈ M₁.1 ↔ s ∈ M₂.1 := by
      intro s hs
      have := congrFun (congrArg Subtype.val heq) ⟨s, hs⟩
      simpa [chi] using this
    -- For index-2 normal M ≤ L, L ⧸ M.subgroupOf L has card 2, hence M = ker of unique non-trivial hom
    -- Show M₁ = M₂ by showing M₁ ⊓ M₂ has index 2 in L (Wait: use ZMod 2 hom directly!)
    let homOf (M : { M : Subgroup A // M.Normal ∧ M ≤ L ∧ Nat.card (L ⧸ M.subgroupOf L) = 2 }) :
        L →* Multiplicative (ZMod 2) := by
      have : M.1.Normal := M.2.1
      let q := QuotientGroup.mk' (M.1.subgroupOf L)
      have hcard2 : Nat.card (L ⧸ M.1.subgroupOf L) = 2 := M.2.2.2
      -- Build iso (L ⧸ M.subgroupOf L) ≃* Multiplicative (ZMod 2)
      -- Even simpler: map x to 0 if x ∈ M else 1 in ZMod 2!
      refine
        { toFun := fun x => Multiplicative.ofAdd (if x.1 ∈ M.1 then (0 : ZMod 2) else 1)
          map_one' := by simp [M.1.one_mem]
          map_mul' := fun x y => by
            by_cases hx : x.1 ∈ M.1 <;> by_cases hy : y.1 ∈ M.1
            · simp [hx, hy, M.1.mul_mem hx hy]
            · have hxy : x.1 * y.1 ∉ M.1 := fun h =>
                hy (by simpa [mul_assoc] using M.1.mul_mem (M.1.inv_mem hx) h)
              simp [hx, hy, hxy]
            · have hxy : x.1 * y.1 ∉ M.1 := fun h =>
                hx (by simpa [mul_assoc] using M.1.mul_mem h (M.1.inv_mem hy))
              simp [hx, hy, hxy]
            · -- Both x, y ∉ M; since index is 2, their cosets are equal, so x * y ∈ M!
              have hxy : x.1 * y.1 ∈ M.1 := by
                have hne : q x ≠ 1 := fun h => hx ((QuotientGroup.eq_one_iff x).mp h)
                have hne' : q y ≠ 1 := fun h => hy ((QuotientGroup.eq_one_iff y).mp h)
                have hqeq : q x = q y := by
                  let _ : Fintype (L ⧸ M.1.subgroupOf L) := Fintype.ofFinite _
                  have hfc : Fintype.card (L ⧸ M.1.subgroupOf L) = 2 := by
                    rwa [← Nat.card_eq_fintype_card]
                  by_contra hxy_ne
                  have h3 : ({1, q x, q y} : Finset (L ⧸ M.1.subgroupOf L)).card = 3 := by
                    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                    · simp [hxy_ne]
                    · simp [hne.symm, hne'.symm]
                  have hle := Finset.card_le_univ ({1, q x, q y} : Finset (L ⧸ M.1.subgroupOf L))
                  omega
                have hinv : x⁻¹ * y ∈ M.1.subgroupOf L :=
                  QuotientGroup.eq.mp hqeq
                have hsq : x * x ∈ M.1.subgroupOf L := by
                  apply (QuotientGroup.eq_one_iff (x * x)).mp
                  change q x * q x = 1
                  let _ : Fintype (L ⧸ M.1.subgroupOf L) := Fintype.ofFinite _
                  have hfc : Fintype.card (L ⧸ M.1.subgroupOf L) = 2 := by
                    rwa [← Nat.card_eq_fintype_card]
                  calc q x * q x = q x ^ 2 := (pow_two _).symm
                    _ = q x ^ Fintype.card (L ⧸ M.1.subgroupOf L) := congrArg (fun n => q x ^ n) hfc.symm
                    _ = 1 := pow_card_eq_one
                have hprod := (M.1.subgroupOf L).mul_mem hsq hinv
                simpa [mul_assoc, Subgroup.mem_subgroupOf] using hprod
              have hxy' : (x * y).1 ∈ M.1 := hxy
              simp only [hx, hy, hxy', ↓reduceIte]
              decide }
    have hhom_eq : homOf M₁ = homOf M₂ := by
      let eqSub : Subgroup L := (homOf M₁).eqLocus (homOf M₂)
      let eqA : Subgroup A := eqSub.map L.subtype
      have : eqA.Normal := by
        refine ⟨?_⟩
        rintro _ ⟨x, hx, rfl⟩ g
        have hgxL : g * x.1 * g⁻¹ ∈ L := Subgroup.Normal.conj_mem inferInstance x.1 x.2 g
        refine ⟨⟨g * x.1 * g⁻¹, hgxL⟩, ?_, rfl⟩
        change homOf M₁ ⟨g * x.1 * g⁻¹, hgxL⟩ = homOf M₂ ⟨g * x.1 * g⁻¹, hgxL⟩
        have h1 : g * x.1 * g⁻¹ ∈ M₁.1 ↔ x.1 ∈ M₁.1 := by
          have : M₁.1.Normal := M₁.2.1
          exact ⟨fun h => by simpa [mul_assoc] using Subgroup.Normal.conj_mem inferInstance _ h g⁻¹,
                 fun h => Subgroup.Normal.conj_mem inferInstance _ h g⟩
        have h2 : g * x.1 * g⁻¹ ∈ M₂.1 ↔ x.1 ∈ M₂.1 := by
          have : M₂.1.Normal := M₂.2.1
          exact ⟨fun h => by simpa [mul_assoc] using Subgroup.Normal.conj_mem inferInstance _ h g⁻¹,
                 fun h => Subgroup.Normal.conj_mem inferInstance _ h g⟩
        change Multiplicative.ofAdd (if g * x.1 * g⁻¹ ∈ M₁.1 then (0 : ZMod 2) else 1) =
          Multiplicative.ofAdd (if g * x.1 * g⁻¹ ∈ M₂.1 then (0 : ZMod 2) else 1)
        simp only [h1, h2]
        exact hx
      have hSsub_eqA : (S : Set A) ⊆ (eqA : Set A) := by
        intro s hs
        refine ⟨⟨s, hSsub hs⟩, ?_, rfl⟩
        change Multiplicative.ofAdd (if s ∈ M₁.1 then (0 : ZMod 2) else 1) =
          Multiplicative.ofAdd (if s ∈ M₂.1 then (0 : ZMod 2) else 1)
        simp [hM12_S s hs]
      have hLle : L ≤ eqA :=
        le_trans (le_of_eq hSgen.symm) (Subgroup.normalClosure_le_normal hSsub_eqA)
      ext x
      obtain ⟨y, hy, hyx⟩ := hLle x.2
      have hxy : y = x := Subtype.ext hyx
      exact hxy ▸ hy
    apply Subtype.ext
    ext x
    by_cases hxL : x ∈ L
    · have h1 := congrFun (congrArg DFunLike.coe hhom_eq) ⟨x, hxL⟩
      change Multiplicative.ofAdd (if x ∈ M₁.1 then (0 : ZMod 2) else 1) =
        Multiplicative.ofAdd (if x ∈ M₂.1 then (0 : ZMod 2) else 1) at h1
      by_cases h1m : x ∈ M₁.1 <;> by_cases h2m : x ∈ M₂.1 <;> simp [h1m, h2m] at h1 ⊢
      exact absurd h1 (by decide)
    · exact ⟨fun h => (hxL (M₁.2.2.1 h)).elim, fun h => (hxL (M₂.2.2.1 h)).elim⟩
  have hTarget_card : Nat.card Target = 2 ^ S.card - 1 := by
    let allT : Finset (S → Bool) := Finset.univ
    let filt : Finset (S → Bool) := allT.filter (fun f => ∃ s : S, f s = false)
    have hfilt_eq : filt = allT.erase (fun _ => true) := by
      ext f
      simp only [filt, allT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true]
      constructor
      · rintro ⟨s, hs⟩ h
        have := congrFun h s
        simp [hs] at this
      · intro h
        by_contra hall
        push Not at hall
        apply h
        funext s
        cases hf : f s
        · exact (hall s hf).elim
        · rfl
    rw [Nat.card_eq_fintype_card]
    have hcard_sub : Fintype.card Target = filt.card := by
      rw [Fintype.card_subtype]
    rw [hcard_sub, hfilt_eq, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  calc Nat.card { M : Subgroup A // M.Normal ∧ M ≤ L ∧ Nat.card (L ⧸ M.subgroupOf L) = 2 }
      ≤ Nat.card Target := Nat.card_le_card_of_injective chi hchi_inj
    _ = 2 ^ S.card - 1 := hTarget_card
    _ ≤ 2 ^ d - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hScard) 1

/-- Lemma 4.5 of Roney-Dougal and Tracey (p = 2). -/
private lemma card_normal_subgroups_index_le {A : Type*} [Group A] [Finite A]
    (hA2 : IsPGroup 2 A) (d : ℕ) :
    ∀ (t : ℕ) (L : Subgroup A) [L.Normal],
      (∀ K : Subgroup A, K.Normal → K ≤ L →
        ∃ S : Finset A, (S : Set A) ⊆ (K : Set A) ∧ S.card ≤ d ∧
          Subgroup.normalClosure (S : Set A) = K) →
      Nat.card { H : Subgroup A // H.Normal ∧ H ≤ L ∧ Nat.card (L ⧸ H.subgroupOf L) ≤ 2 ^ t } ≤
        (2 ^ t) ^ d := by
  classical
  have : Finite (Subgroup A) := finite_subgroup
  intro t
  induction t with
  | zero =>
    intro L _ _
    have : Subsingleton { H : Subgroup A // H.Normal ∧ H ≤ L ∧ Nat.card (L ⧸ H.subgroupOf L) ≤ 2 ^ 0 } :=
      ⟨fun ⟨H₁, h₁⟩ ⟨H₂, h₂⟩ => by
        have eqL : ∀ H : Subgroup A, H.Normal → H ≤ L → Nat.card (L ⧸ H.subgroupOf L) ≤ 1 → H = L := by
          intro H hHnorm hHL hcard
          have : H.Normal := hHnorm
          have : Subsingleton (L ⧸ H.subgroupOf L) :=
            Finite.card_le_one_iff_subsingleton.mp hcard
          apply le_antisymm hHL
          intro x hx
          have h1 : QuotientGroup.mk' (H.subgroupOf L) ⟨x, hx⟩ = 1 := Subsingleton.elim _ _
          rw [QuotientGroup.mk'_apply] at h1
          exact (QuotientGroup.eq_one_iff (⟨x, hx⟩ : L)).mp h1
        apply Subtype.ext
        change H₁ = H₂
        rw [eqL H₁ h₁.1 h₁.2.1 (by simpa using h₁.2.2), eqL H₂ h₂.1 h₂.2.1 (by simpa using h₂.2.2)]⟩
    simpa using Finite.card_le_one_iff_subsingleton.mpr inferInstance
  | succ t ih =>
    intro L _ hdL
    let S_all := { H : Subgroup A // H.Normal ∧ H ≤ L ∧ Nat.card (L ⧸ H.subgroupOf L) ≤ 2 ^ (t + 1) }
    let S_eq := { H : S_all // H.1 = L }
    let S_lt := { H : S_all // H.1 ≠ L }
    have hsplit : Nat.card S_all = Nat.card S_eq + Nat.card S_lt := by
      let e : S_all ≃ S_eq ⊕ S_lt :=
        { toFun := fun H => if h : H.1 = L then Sum.inl ⟨H, h⟩ else Sum.inr ⟨H, h⟩
          invFun := fun x => x.elim Subtype.val Subtype.val
          left_inv := fun H => by dsimp only; split_ifs <;> rfl
          right_inv := fun x => by cases x with | inl a => simp [a.2] | inr b => simp [b.2] }
      rw [Nat.card_congr e, Nat.card_sum]
    have hSeq : Nat.card S_eq ≤ 1 := by
      have : Subsingleton S_eq := ⟨fun a b => Subtype.ext (Subtype.ext (a.2.trans b.2.symm))⟩
      exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
    -- Bound S_lt by summing over index-2 normal subgroups M of L
    let MIdx := { M : Subgroup A // M.Normal ∧ M ≤ L ∧ Nat.card (L ⧸ M.subgroupOf L) = 2 }
    let Fiber (M : MIdx) :=
      { H : Subgroup A // H.Normal ∧ H ≤ M.1 ∧ Nat.card (M.1 ⧸ H.subgroupOf M.1) ≤ 2 ^ t }
    have hSlt_embed : ∀ H : S_lt, ∃ M : MIdx, H.1.1 ≤ M.1 ∧
        Nat.card (M.1 ⧸ H.1.1.subgroupOf M.1) ≤ 2 ^ t := by
      intro ⟨⟨H, hHnorm, hHle, hHidx⟩, hHne⟩
      have : H.Normal := hHnorm
      have hHlt : H < L := lt_of_le_of_ne hHle hHne
      obtain ⟨M, hMnorm, hHM, hML, hM2⟩ := exists_normal_index_two_of_lt hA2 hHlt
      refine ⟨⟨M, hMnorm, hML.le, hM2⟩, hHM, ?_⟩
      -- Card relation: |L / H| = |L / M| * |M / H| = 2 * |M / H|
      have hlagL := Subgroup.card_eq_card_quotient_mul_card_subgroup (H.subgroupOf L)
      have hlagM := Subgroup.card_eq_card_quotient_mul_card_subgroup (M.subgroupOf L)
      have hlagMH := Subgroup.card_eq_card_quotient_mul_card_subgroup (H.subgroupOf M)
      have hcH_L : Nat.card (H.subgroupOf L) = Nat.card H :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hHle x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hcM_L : Nat.card (M.subgroupOf L) = Nat.card M :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hML.le x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hcH_M : Nat.card (H.subgroupOf M) = Nat.card H :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hHM x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hcH_L] at hlagL
      rw [hcM_L, hM2] at hlagM
      rw [hcH_M] at hlagMH
      have hmul_eq : Nat.card (L ⧸ H.subgroupOf L) * Nat.card H =
          (2 * Nat.card (M ⧸ H.subgroupOf M)) * Nat.card H := by
        calc Nat.card (L ⧸ H.subgroupOf L) * Nat.card H = Nat.card L := hlagL.symm
          _ = 2 * Nat.card M := hlagM
          _ = 2 * (Nat.card (M ⧸ H.subgroupOf M) * Nat.card H) := by rw [hlagMH]
          _ = (2 * Nat.card (M ⧸ H.subgroupOf M)) * Nat.card H := by ring
      have hHpos : 0 < Nat.card H := Nat.card_pos
      have hidx_eq : Nat.card (L ⧸ H.subgroupOf L) = 2 * Nat.card (M ⧸ H.subgroupOf M) :=
        Nat.eq_of_mul_eq_mul_right hHpos hmul_eq
      rw [hidx_eq, pow_succ'] at hHidx
      change Nat.card (M ⧸ H.subgroupOf M) ≤ 2 ^ t
      omega
    choose pickM hpickM_le hpickM_idx using hSlt_embed
    let emb : S_lt → Σ M : MIdx, Fiber M :=
      fun H => ⟨pickM H, ⟨H.1.1, H.1.2.1, hpickM_le H, hpickM_idx H⟩⟩
    have hemb_inj : Function.Injective emb := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun p : Σ M : MIdx, Fiber M => p.2.1) h))
    have hSlt_le : Nat.card S_lt ≤ (2 ^ d - 1) * (2 ^ t) ^ d := by
      calc Nat.card S_lt ≤ Nat.card (Σ M : MIdx, Fiber M) :=
            Nat.card_le_card_of_injective emb hemb_inj
        _ ≤ Nat.card MIdx * (2 ^ t) ^ d := card_sigma_le_mul _ (fun M => by
            have : M.1.Normal := M.2.1
            exact ih M.1 (fun K hK hKM => hdL K hK (hKM.trans M.2.2.1)))
        _ ≤ (2 ^ d - 1) * (2 ^ t) ^ d :=
            Nat.mul_le_mul_right _ (card_index_two_normal_subgroups_le L d (hdL L inferInstance le_rfl))
    have hpow_ge1 : 1 ≤ (2 ^ t) ^ d := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide))
    have h2d_ge1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    calc Nat.card S_all = Nat.card S_eq + Nat.card S_lt := hsplit
      _ ≤ 1 + (2 ^ d - 1) * (2 ^ t) ^ d := Nat.add_le_add hSeq hSlt_le
      _ ≤ (2 ^ t) ^ d + (2 ^ d - 1) * (2 ^ t) ^ d := Nat.add_le_add_right hpow_ge1 _
      _ = (1 + (2 ^ d - 1)) * (2 ^ t) ^ d := by ring
      _ = 2 ^ d * (2 ^ t) ^ d := by rw [Nat.add_sub_of_le h2d_ge1]
      _ = (2 * 2 ^ t) ^ d := (Nat.mul_pow 2 (2 ^ t) d).symm
      _ = (2 ^ (t + 1)) ^ d := by rw [pow_succ']

/- ### Part 6: Short words helper -/

private noncomputable def words {G : Type*} [Group G] (U : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 =>
    letI := Classical.decEq G
    words U n ∪ (words U n ×ˢ U).image (fun p => p.1 * p.2)

private lemma one_mem_words {G : Type*} [Group G] (U : Finset G) :
    ∀ n : ℕ, (1 : G) ∈ words U n
  | 0 => Finset.mem_singleton_self 1
  | n + 1 => by
    classical
    unfold words
    exact Finset.mem_union_left _ (one_mem_words U n)

private lemma words_subset_closure {G : Type*} [Group G] (U : Finset G) :
    ∀ n : ℕ, ∀ w ∈ words U n, w ∈ Subgroup.closure (U : Set G)
  | 0, w, hw => by
    rw [words, Finset.mem_singleton] at hw
    rw [hw]; exact Subgroup.one_mem _
  | n + 1, w, hw => by
    classical
    unfold words at hw
    rcases Finset.mem_union.mp hw with h1 | h2
    · exact words_subset_closure U n w h1
    · obtain ⟨⟨w', u⟩, hp, rfl⟩ := Finset.mem_image.mp h2
      rcases Finset.mem_product.mp hp with ⟨hw', hu⟩
      exact Subgroup.mul_mem _ (words_subset_closure U n w' hw') (Subgroup.subset_closure hu)

private lemma card_words_le {G : Type*} [Group G] (U : Finset G) :
    ∀ n : ℕ, (words U n).card ≤ (U.card + 1) ^ n
  | 0 => by simp [words]
  | n + 1 => by
    classical
    unfold words
    calc (words U n ∪ (words U n ×ˢ U).image (fun p => p.1 * p.2)).card
        ≤ (words U n).card + ((words U n ×ˢ U).image (fun p => p.1 * p.2)).card :=
          Finset.card_union_le _ _
      _ ≤ (words U n).card + (words U n ×ˢ U).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ = (words U n).card * (U.card + 1) := by rw [Finset.card_product]; ring
      _ ≤ (U.card + 1) ^ n * (U.card + 1) := Nat.mul_le_mul_right _ (card_words_le U n)
      _ = (U.card + 1) ^ (n + 1) := (pow_succ _ _).symm

private lemma words_surj_of_closure_map_top {A Q : Type*} [Group A] [Group Q] [Finite Q]
    (φ : A →* Q) (U : Finset A) (m : ℕ) (hm : Nat.card Q ≤ m)
    (hgen : (Subgroup.closure (U : Set A)).map φ = ⊤) :
    ∀ q : Q, ∃ w ∈ words U m, φ w = q := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let E (n : ℕ) : Finset Q := (words U n).image φ
  have hE_mono : ∀ n, E n ⊆ E (n + 1) := by
    intro n x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem φ (Finset.mem_union_left _ hw)
  have hE_closed : ∀ n, E n = E (n + 1) → ∀ q : Q, q ∈ E n := by
    intro n heq
    have hmul_u : ∀ x ∈ E n, ∀ u ∈ U, x * φ u ∈ E n := by
      intro x hx u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      rw [heq]
      refine Finset.mem_image.mpr ⟨w * u, ?_, map_mul φ w u⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(w, u), Finset.mem_product.mpr ⟨hw, hu⟩, rfl⟩)
    -- Subgroup of elements g ∈ Q such that ∀ x ∈ E n, x * g ∈ E n
    let Stab : Subgroup Q :=
      { carrier := { g : Q | ∀ x ∈ E n, x * g ∈ E n }
        one_mem' := fun x hx => by simpa using hx
        mul_mem' := fun ha hb x hx => by simpa [mul_assoc] using hb (x * _) (ha x hx)
        inv_mem' := fun {g} hg => by
          have hsub : (E n).image (fun y => y * g) ⊆ E n := by
            intro z hz
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
            exact hg y hy
          have hcard : ((E n).image (fun y => y * g)).card = (E n).card :=
            Finset.card_image_of_injective (E n) (mul_left_injective g)
          have heq_img : (E n).image (fun y => y * g) = E n :=
            Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          intro x hx
          have hx' : x ∈ (E n).image (fun y => y * g) := by rwa [heq_img]
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
          have : y = x * g⁻¹ := by rw [← hyx, mul_inv_cancel_right]
          exact this ▸ hy }
    have hU_sub : φ '' (U : Set A) ⊆ (Stab : Set Q) := by
      rintro _ ⟨u, hu, rfl⟩ x hx
      exact hmul_u x hx u hu
    have hStab_top : Stab = ⊤ := by
      have h1 : (Subgroup.closure (U : Set A)).map φ ≤ Stab := by
        rw [MonoidHom.map_closure]
        exact (Subgroup.closure_le _).mpr hU_sub
      rw [hgen] at h1
      exact top_le_iff.mp h1
    intro q
    have h1mem : (1 : Q) ∈ E n :=
      Finset.mem_image.mpr ⟨1, one_mem_words U n, map_one φ⟩
    have hqStab : q ∈ Stab := hStab_top ▸ Subgroup.mem_top q
    simpa using hqStab 1 h1mem
  have hgrow : ∀ n, (∀ q : Q, q ∈ E n) ∨ n + 1 ≤ (E n).card := by
    intro n
    induction n with
    | zero =>
      right
      have h1 : (1 : Q) ∈ E 0 := Finset.mem_image.mpr ⟨1, one_mem_words U 0, map_one φ⟩
      exact Finset.card_pos.mpr ⟨1, h1⟩
    | succ n ih =>
      rcases ih with hall | hcard
      · left; exact fun q => hE_mono n (hall q)
      · by_cases heq : E n = E (n + 1)
        · left; intro q; exact hE_mono n (hE_closed n heq q)
        · right
          have hlt : (E n).card < (E (n + 1)).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hE_mono n, heq⟩)
          omega
  have hall_m : ∀ q : Q, q ∈ E m := by
    rcases hgrow m with hall | hcard
    · exact hall
    · have hle : (E m).card ≤ Nat.card Q := by
        rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ (E m)
      omega
  intro q
  obtain ⟨w, hw, hwq⟩ := Finset.mem_image.mp (hall_m q)
  exact ⟨w, hw, hwq⟩

/- ### Part 7: Main proof of H2 -/

private lemma epimorphism_count_bound
    (k : ℕ) :
    let B₁ := k ^ 2 + k
    let B_W := (B₁ + 1) ^ (2 ^ k)
    let B_X := (2 ^ k) ^ k
    let c₇a_nat := 2 ^ k * B_W ^ k * (2 ^ k) ^ (B₁ + B_X)
    ∀ (r s : ℕ) (R : Fin r → Type) [∀ i, Group (R i)] [∀ i, Finite (R i)]
      (P : Fin s → Type) [∀ j, Group (P j)] [∀ j, Finite (P j)]
      (Q : Type) [Group Q] [Finite Q],
      (∀ i, IsPGroup 2 (R i) ∧ Nat.card (R i) ≤ 2 ^ k) →
      (∀ j, IsPGroup 2 (P j) ∧ Nat.card (P j) ≤ 2 ^ k) →
      IsPGroup 2 Q → Nat.card Q ≤ 2 ^ k →
      ∀ (A : Subgroup ((∀ i : Fin r, R i) × (∀ j : Fin s, P j))),
        Function.Surjective (fun a : A => a.1.2) →
        ∀ (F : Subgroup Q), F.Normal →
        ∀ (dA dN : ℕ),
          (∃ S : Finset A, S.card ≤ dA ∧ Subgroup.closure (S : Set A) = ⊤) →
          (∀ (K : Subgroup A), K.Normal →
            K ≤ commutator A ⊓ ((MonoidHom.snd (∀ i : Fin r, R i) (∀ j : Fin s, P j)).comp A.subtype).ker →
            ∃ S : Finset A, (S : Set A) ⊆ (K : Set A) ∧ S.card ≤ dN ∧ Subgroup.normalClosure (S : Set A) = K) →
          Nat.card { φ : A →* Q // Function.Surjective φ } ≤
            c₇a_nat * (max 1 dA) ^ k *
              (Nat.card (Subgroup.centralizer (F : Set Q))) ^ dA *
              (Nat.card (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q)) ^ dN := by
  classical
  intro B₁ B_W B_X c₇a_nat r s R _ _ P _ _ Q _ _ hR hP hQ2 hQcard A hAsurj F hFnorm dA dN hS₀ hdN
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : F.Normal := hFnorm
  have : Finite (Subgroup A) := finite_subgroup
  have : Finite (A →* Q) := finite_monoidHom
  obtain ⟨S₀, hS₀card, hS₀gen⟩ := hS₀
  have hA2 : IsPGroup 2 A :=
    isPGroup_subgroup (isPGroup_prod (isPGroup_pi (fun i => (hR i).1)) (isPGroup_pi (fun j => (hP j).1))) A
  let πP : A →* (∀ j : Fin s, P j) :=
    (MonoidHom.snd (∀ i : Fin r, R i) (∀ j : Fin s, P j)).comp A.subtype
  let N : Subgroup A := πP.ker
  have : N.Normal := πP.normal_ker
  -- Step 1: Burnside-adapted generating set Z = Z_N ∪ ⋃ j, Z_fam j
  obtain ⟨Z_N, Z_fam, hZN_sub, hZfam_prop, hZ_card, hZ_gen⟩ :=
    exists_adapted_generating_set R P (fun i => (hR i).1) hP A hAsurj S₀ hS₀card hS₀gen
  let Z : Finset A := Z_N ∪ Finset.univ.biUnion Z_fam
  -- Owner map: uniquely identifies j for z ∈ Z_fam j, and returns none for z ∈ Z_N
  let owner (a : A) : Option (Fin s) :=
    if h : ∃ j : Fin s, a.1.2 j ≠ 1 then some h.choose else none
  have howner_N : ∀ z ∈ Z_N, owner z = none := by
    intro z hz
    have h1 : z.1.2 = 1 := hZN_sub z hz
    have hno : ¬ ∃ j : Fin s, z.1.2 j ≠ 1 := by
      rintro ⟨j, hj⟩; exact hj (by rw [h1]; rfl)
    simp [owner, hno]
  have howner_fam : ∀ (j : Fin s) (z : A), z ∈ Z_fam j → owner z = some j := by
    intro j z hz
    have hne : z.1.2 j ≠ 1 := ((hZfam_prop j).2 z hz).1
    have hzero : ∀ j', j' ≠ j → z.1.2 j' = 1 := ((hZfam_prop j).2 z hz).2
    have hex : ∃ i : Fin s, z.1.2 i ≠ 1 := ⟨j, hne⟩
    simp only [owner, dif_pos hex]
    congr 1
    by_contra hne'
    exact hex.choose_spec (hzero hex.choose hne')
  -- Parameter 1: Choice1 = Fin k → Option Z
  let Choice1 := Fin k → Option Z
  let Z0_of (c₁ : Choice1) : Finset A :=
    Finset.univ.biUnion (fun i => match c₁ i with | none => ∅ | some z => {z.1})
  let J1_of (c₁ : Choice1) : Finset (Fin s) :=
    (Z0_of c₁).biUnion (fun z => match owner z with | none => ∅ | some j => {j})
  let Z1_of (c₁ : Choice1) : Finset A := Z0_of c₁ ∪ (J1_of c₁).biUnion Z_fam
  have hZ0_card : ∀ c₁ : Choice1, (Z0_of c₁).card ≤ k := by
    intro c₁
    calc (Z0_of c₁).card
        ≤ ∑ i : Fin k, (match c₁ i with | none => (∅ : Finset A) | some z => {z.1}).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, 1 :=
          Finset.sum_le_sum (f := fun i : Fin k => (match c₁ i with | none => (∅ : Finset A) | some z => {z.1}).card)
            (fun i _ => by cases c₁ i <;> simp)
      _ = k := by simp
  have hJ1_card : ∀ c₁ : Choice1, (J1_of c₁).card ≤ k := by
    intro c₁
    calc (J1_of c₁).card
        ≤ ∑ z ∈ Z0_of c₁, (match owner z with | none => (∅ : Finset (Fin s)) | some j => {j}).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Z0_of c₁, 1 :=
          Finset.sum_le_sum (f := fun z : A => (match owner z with | none => (∅ : Finset (Fin s)) | some j => {j}).card)
            (fun z _ => by cases owner z <;> simp)
      _ = (Z0_of c₁).card := by simp
      _ ≤ k := hZ0_card c₁
  have hZ1_card : ∀ c₁ : Choice1, (Z1_of c₁).card ≤ B₁ := by
    intro c₁
    calc (Z1_of c₁).card
        ≤ (Z0_of c₁).card + ((J1_of c₁).biUnion Z_fam).card := Finset.card_union_le _ _
      _ ≤ k + ∑ j ∈ J1_of c₁, (Z_fam j).card :=
          Nat.add_le_add (hZ0_card c₁) Finset.card_biUnion_le
      _ ≤ k + ∑ _j ∈ J1_of c₁, k :=
          Nat.add_le_add_left (Finset.sum_le_sum (fun j _ => (hZfam_prop j).1)) _
      _ = k + (J1_of c₁).card * k := by simp [Finset.sum_const]
      _ ≤ k + k * k := Nat.add_le_add_left (Nat.mul_le_mul_right k (hJ1_card c₁)) _
      _ = B₁ := by dsimp only [B₁]; ring
  have hZ1_comm_N : ∀ (c₁ : Choice1) (z : A), z ∈ Z → z ∉ Z1_of c₁ →
      ∀ g ∈ Subgroup.closure (Z1_of c₁ : Set A), ⁅g, z⁆ ∈ N := by
    intro c₁ z hz hz1 g hg
    -- Show {g : A | πP g * πP z = πP z * πP g} is a subgroup containing Z1_of c₁
    let C : Subgroup A :=
      { carrier := { g : A | πP g * πP z = πP z * πP g }
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change πP (a * b) * πP z = πP z * πP (a * b)
          rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
        inv_mem' := fun {a} ha => by
          change πP a⁻¹ * πP z = πP z * πP a⁻¹
          rw [map_inv]
          calc (πP a)⁻¹ * πP z = (πP a)⁻¹ * (πP z * πP a) * (πP a)⁻¹ := by group
            _ = (πP a)⁻¹ * (πP a * πP z) * (πP a)⁻¹ := by rw [← ha]
            _ = πP z * (πP a)⁻¹ := by group }
    have hZ1_le_C : (Z1_of c₁ : Set A) ⊆ (C : Set A) := by
      intro x hx
      have hxZ : x ∈ Z := by
        rcases Finset.mem_union.mp hx with hx0 | hxf
        · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx0
          cases hci : c₁ i with
          | none => simp [hci] at hi
          | some w =>
            simp only [hci, Finset.mem_singleton] at hi
            exact hi ▸ w.2
        · obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxf
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxj⟩)
      change πP x * πP z = πP z * πP x
      rcases Finset.mem_union.mp hz with hzN | hzF
      · have hz1' : πP z = 1 := hZN_sub z hzN
        rw [hz1', mul_one, one_mul]
      · obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.mp hzF
        have hj_not : j ∉ J1_of c₁ := fun hj =>
          hz1 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hzj⟩))
        rcases Finset.mem_union.mp hxZ with hxN | hxF
        · have hx1' : πP x = 1 := hZN_sub x hxN
          rw [hx1', mul_one, one_mul]
        · obtain ⟨j', _, hxj'⟩ := Finset.mem_biUnion.mp hxF
          have hj'_in : j' ∈ J1_of c₁ := by
            rcases Finset.mem_union.mp hx with hx0 | hxf
            · refine Finset.mem_biUnion.mpr ⟨x, hx0, ?_⟩
              rw [howner_fam j' x hxj']
              exact Finset.mem_singleton_self j'
            · obtain ⟨j'', hj'', hxj''⟩ := Finset.mem_biUnion.mp hxf
              have h1 := howner_fam j' x hxj'
              have h2 := howner_fam j'' x hxj''
              have heq : j' = j'' := Option.some.inj (h1.symm.trans h2)
              exact heq ▸ hj''
          have hjne : j' ≠ j := fun heq => hj_not (heq ▸ hj'_in)
          funext i
          change x.1.2 i * z.1.2 i = z.1.2 i * x.1.2 i
          by_cases hij : i = j
          · subst hij
            rw [((hZfam_prop j').2 x hxj').2 i (Ne.symm hjne), one_mul, mul_one]
          · rw [((hZfam_prop j).2 z hzj).2 i hij, mul_one, one_mul]
    have hgC : g ∈ C := ((Subgroup.closure_le _).mpr hZ1_le_C) hg
    change πP (g * z * g⁻¹ * z⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    change πP g * πP z * (πP g)⁻¹ * (πP z)⁻¹ = 1
    rw [hgC]
    group
  -- Parameter 2: given c₁, Choice2 c₁ = Fin k → words (Z1_of c₁) (2 ^ k)
  let W_of (c₁ : Choice1) : Finset A := words (Z1_of c₁) (2 ^ k)
  let Choice2 (c₁ : Choice1) := Fin k → W_of c₁
  let T_of (c₁ : Choice1) (c₂ : Choice2 c₁) : Finset A := Finset.univ.image (fun i => (c₂ i).1)
  let S_of (c₁ : Choice1) (c₂ : Choice2 c₁) : Subgroup A := Subgroup.closure (T_of c₁ c₂ : Set A)
  let Sn_of (c₁ : Choice1) (c₂ : Choice2 c₁) : Subgroup A := Subgroup.normalClosure (T_of c₁ c₂ : Set A)
  let L_of (c₁ : Choice1) (c₂ : Choice2 c₁) : Subgroup A :=
    ⁅Sn_of c₁ c₂, (⊤ : Subgroup A)⁆ ⊓ N
  have hL_norm : ∀ c₁ c₂, (L_of c₁ c₂).Normal := fun c₁ c₂ =>
    Subgroup.normal_inf_normal _ _
  have hL_le : ∀ c₁ c₂, L_of c₁ c₂ ≤ commutator A ⊓ N := fun c₁ c₂ =>
    inf_le_inf (Subgroup.commutator_mono le_top le_top) le_rfl
  -- Parameter 3: given c₁ c₂, normal subgroups H ≤ L_of c₁ c₂ of index ≤ |⁅F, ⊤⁆|
  let M_comm : ℕ := Nat.card (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q)
  have hMcomm_le_Q : M_comm ≤ 2 ^ k := by
    have h1 : M_comm ≤ Nat.card Q :=
      Nat.card_le_card_of_injective (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q).subtype
        (Subgroup.subtype_injective _)
    exact h1.trans hQcard
  have hMcomm_pow : ∃ t : ℕ, M_comm = 2 ^ t :=
    (isPGroup_subgroup hQ2 ⁅F, (⊤ : Subgroup Q)⁆).exists_card_eq
  let Choice3 (c₁ : Choice1) (c₂ : Choice2 c₁) :=
    { H : Subgroup A // H.Normal ∧ H ≤ L_of c₁ c₂ ∧
      Nat.card (L_of c₁ c₂ ⧸ H.subgroupOf (L_of c₁ c₂)) ≤ M_comm }
  -- Parameter 4: epimorphisms in the fiber of (c₁, c₂, H)
  let Epi := { φ : A →* Q // Function.Surjective φ }
  let Fiber4 (c₁ : Choice1) (c₂ : Choice2 c₁) (H : Choice3 c₁ c₂) :=
    { φ : Epi // (S_of c₁ c₂).map φ.1 = F ∧ H.1 ≤ φ.1.ker }
  -- Bound |Fiber4 c₁ c₂ H| using Lemma 4.4 in A ⧸ H
  have hFiber4_bound : ∀ c₁ c₂ H, Nat.card (Fiber4 c₁ c₂ H) ≤
      (2 ^ k) ^ (B₁ + B_X) * (Nat.card (Subgroup.centralizer (F : Set Q))) ^ dA := by
    intro c₁ c₂ H
    have : H.1.Normal := H.2.1
    let πH := QuotientGroup.mk' H.1
    let Abar := A ⧸ H.1
    let Zbar : Finset Abar := Z.image πH
    let Z1bar : Finset Abar := (Z1_of c₁).image πH
    let Tbar : Finset Abar := (T_of c₁ c₂).image πH
    let Lbar : Subgroup Abar := (L_of c₁ c₂).map πH
    have hZbar_gen : Subgroup.closure (Zbar : Set Abar) = ⊤ := by
      rw [Finset.coe_image, ← MonoidHom.map_closure, hZ_gen,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective H.1)]
    have hLbar_card : Nat.card Lbar ≤ 2 ^ k := by
      let πL : L_of c₁ c₂ →* Lbar :=
        { toFun := fun x => ⟨πH x.1, ⟨x.1, x.2, rfl⟩⟩
          map_one' := Subtype.ext (map_one πH)
          map_mul' := fun _ _ => Subtype.ext (map_mul πH _ _) }
      have hsurj : Function.Surjective πL := by
        rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      have hker : πL.ker = H.1.subgroupOf (L_of c₁ c₂) := by
        ext ⟨x, hx⟩
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
        constructor
        · intro h; exact (QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val h)
        · intro h; exact Subtype.ext ((QuotientGroup.eq_one_iff x).mpr h)
      have heq : Nat.card Lbar = Nat.card (L_of c₁ c₂ ⧸ H.1.subgroupOf (L_of c₁ c₂)) := by
        rw [← hker]
        exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πL hsurj).toEquiv).symm
      rw [heq]
      exact H.2.2.2.trans hMcomm_le_Q
    have hcomm_bar : ∀ zb ∈ Zbar, zb ∉ Z1bar → ∀ tb ∈ Tbar, ⁅tb, zb⁆ ∈ Lbar := by
      intro zb hzb hzb1 tb htb
      obtain ⟨z, hzZ, rfl⟩ := Finset.mem_image.mp hzb
      obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp htb
      have hz_not1 : z ∉ Z1_of c₁ := fun h => hzb1 (Finset.mem_image_of_mem πH h)
      have ht_cl : t ∈ Subgroup.closure (Z1_of c₁ : Set A) := by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htT
        exact words_subset_closure (Z1_of c₁) (2 ^ k) (c₂ i).1 (c₂ i).2
      have hN : ⁅t, z⁆ ∈ N := hZ1_comm_N c₁ z hzZ hz_not1 t ht_cl
      have hSn : t ∈ Sn_of c₁ c₂ := Subgroup.subset_normalClosure htT
      have hComm : ⁅t, z⁆ ∈ ⁅Sn_of c₁ c₂, (⊤ : Subgroup A)⁆ :=
        Subgroup.commutator_mem_commutator hSn (Subgroup.mem_top z)
      refine ⟨⁅t, z⁆, ⟨hComm, hN⟩, ?_⟩
      change πH (t * z * t⁻¹ * z⁻¹) = πH t * πH z * (πH t)⁻¹ * (πH z)⁻¹
      simp
    obtain ⟨Xbar, Ybar, hXcard, hYcard, hYcomm, hXYgen⟩ :=
      exists_centralizing_gen_set Zbar Z1bar Tbar hZbar_gen Lbar hcomm_bar
    have hZ1bar_card : Z1bar.card ≤ B₁ := Finset.card_image_le.trans (hZ1_card c₁)
    have hTbar_card : Tbar.card ≤ k :=
      Finset.card_image_le.trans (Finset.card_image_le.trans (by simp))
    have hXbar_card : Xbar.card ≤ B_X := by
      calc Xbar.card ≤ (Nat.card Lbar) ^ Tbar.card := hXcard
        _ ≤ (2 ^ k) ^ Tbar.card := Nat.pow_le_pow_left hLbar_card _
        _ ≤ (2 ^ k) ^ k := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) hTbar_card
    have hYbar_card : Ybar.card ≤ dA := hYcard.trans (Finset.card_image_le.trans hZ_card)
    -- Inject Fiber4 into (Z1bar → Q) × (Xbar → Q) × (Ybar → C_Q(F))
    let liftOf (φ : Fiber4 c₁ c₂ H) : Abar →* Q :=
      QuotientGroup.lift H.1 φ.1.1 (fun x hx => φ.2.2 hx)
    have hlift_Y : ∀ (φ : Fiber4 c₁ c₂ H) (y : Ybar),
        liftOf φ y.1 ∈ Subgroup.centralizer (F : Set Q) := by
      intro φ y
      rw [Subgroup.mem_centralizer_iff]
      intro f hf
      rw [← φ.2.1] at hf
      obtain ⟨s, hs, rfl⟩ := hf
      have hsbar : πH s ∈ Subgroup.closure (Tbar : Set Abar) := by
        rw [Finset.coe_image, ← MonoidHom.map_closure]
        exact ⟨s, hs, rfl⟩
      have hcomm_y : ∀ x ∈ Subgroup.closure (Tbar : Set Abar), x * y.1 = y.1 * x := by
        intro x hx
        refine Subgroup.closure_induction
          (p := fun w _ => w * y.1 = y.1 * w)
          (fun t ht => (hYcomm y.1 y.2 t ht).symm)
          (by simp)
          (fun a b _ _ ha hb => by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
          (fun a _ ha => by
            calc a⁻¹ * y.1 = a⁻¹ * (y.1 * a) * a⁻¹ := by group
              _ = a⁻¹ * (a * y.1) * a⁻¹ := by rw [← ha]
              _ = y.1 * a⁻¹ := by group)
          hx
      have hxy := hcomm_y (πH s) hsbar
      have hmap := congrArg (liftOf φ) hxy
      rw [map_mul, map_mul] at hmap
      have hls : liftOf φ (πH s) = φ.1.1 s := rfl
      rw [hls] at hmap
      exact hmap
    let eval : Fiber4 c₁ c₂ H →
        (Z1bar → Q) × (Xbar → Q) × (Ybar → Subgroup.centralizer (F : Set Q)) :=
      fun φ => (fun z => liftOf φ z.1, fun x => liftOf φ x.1,
        fun y => ⟨liftOf φ y.1, hlift_Y φ y⟩)
    have heval_inj : Function.Injective eval := by
      intro φ₁ φ₂ heq
      have h1 : ∀ z ∈ Z1bar, liftOf φ₁ z = liftOf φ₂ z := fun z hz =>
        congrFun (congrArg Prod.fst heq) ⟨z, hz⟩
      have h2 : ∀ x ∈ Xbar, liftOf φ₁ x = liftOf φ₂ x := fun x hx =>
        congrFun (congrArg (fun p => p.2.1) heq) ⟨x, hx⟩
      have h3 : ∀ y ∈ Ybar, liftOf φ₁ y = liftOf φ₂ y := fun y hy => by
        have hy3 := congrFun (congrArg (fun p => p.2.2) heq) ⟨y, hy⟩
        exact congrArg Subtype.val hy3
      have hlift_eq : liftOf φ₁ = liftOf φ₂ := by
        apply MonoidHom.eq_of_eqOn_dense (s := ((Z1bar ∪ Xbar ∪ Ybar : Finset Abar) : Set Abar)) hXYgen
        intro w hw
        simp only [Finset.mem_coe, Finset.mem_union] at hw
        rcases hw with (hz | hx) | hy
        · exact h1 w hz
        · exact h2 w hx
        · exact h3 w hy
      apply Subtype.ext; apply Subtype.ext
      ext a
      have := congrFun (congrArg DFunLike.coe hlift_eq) (πH a)
      exact this
    have hCQ_pos : 1 ≤ Nat.card (Subgroup.centralizer (F : Set Q)) := Nat.card_pos
    calc Nat.card (Fiber4 c₁ c₂ H)
        ≤ Nat.card ((Z1bar → Q) × (Xbar → Q) × (Ybar → Subgroup.centralizer (F : Set Q))) :=
          Nat.card_le_card_of_injective eval heval_inj
      _ = (Nat.card Q) ^ Z1bar.card * ((Nat.card Q) ^ Xbar.card *
            (Nat.card (Subgroup.centralizer (F : Set Q))) ^ Ybar.card) := by
          simp only [Nat.card_prod, Nat.card_fun,
            show Nat.card ↥Z1bar = Z1bar.card by rw [Nat.card_eq_fintype_card, Fintype.card_coe],
            show Nat.card ↥Xbar = Xbar.card by rw [Nat.card_eq_fintype_card, Fintype.card_coe],
            show Nat.card ↥Ybar = Ybar.card by rw [Nat.card_eq_fintype_card, Fintype.card_coe]]
      _ ≤ (2 ^ k) ^ B₁ * ((2 ^ k) ^ B_X *
            (Nat.card (Subgroup.centralizer (F : Set Q))) ^ dA) := by
          have h1 : (Nat.card Q) ^ Z1bar.card ≤ (2 ^ k) ^ B₁ :=
            (Nat.pow_le_pow_left hQcard _).trans
              (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) hZ1bar_card)
          have h2 : (Nat.card Q) ^ Xbar.card ≤ (2 ^ k) ^ B_X :=
            (Nat.pow_le_pow_left hQcard _).trans
              (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) hXbar_card)
          have h3 : (Nat.card (Subgroup.centralizer (F : Set Q))) ^ Ybar.card ≤
              (Nat.card (Subgroup.centralizer (F : Set Q))) ^ dA :=
            Nat.pow_le_pow_right hCQ_pos hYbar_card
          exact Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
      _ = (2 ^ k) ^ (B₁ + B_X) * (Nat.card (Subgroup.centralizer (F : Set Q))) ^ dA := by
          rw [← mul_assoc, ← pow_add]
  -- Now classify every φ ∈ Epi into Σ c₁ c₂ H, Fiber4 c₁ c₂ H
  have hclassify : ∀ φ : Epi, ∃ (c₁ : Choice1) (c₂ : Choice2 c₁) (H : Choice3 c₁ c₂),
      (S_of c₁ c₂).map φ.1 = F ∧ H.1 ≤ φ.1.ker := by
    intro φ
    -- Step A: pick Z0 ⊆ Z of card ≤ k with (closure Z0).map φ.1 = ⊤
    have hZimg_gen : Subgroup.closure (φ.1 '' (Z : Set A)) = ⊤ := by
      rw [← MonoidHom.map_closure, hZ_gen, Subgroup.map_top_of_surjective _ φ.2]
    obtain ⟨U_Q, hUQsub, hUQcard, hUQgen⟩ :=
      exists_finset_closure_top_of_card_le_two_pow (φ.1 '' (Z : Set A)) hZimg_gen k hQcard
    -- Lift each q ∈ U_Q to some z ∈ Z
    have hliftUQ : ∀ q : U_Q, ∃ z : Z, φ.1 z.1 = q.1 := by
      intro q
      obtain ⟨z, hz, hzq⟩ := hUQsub q.2
      exact ⟨⟨z, hz⟩, hzq⟩
    choose liftQ hliftQ using hliftUQ
    let eUQ : Fin U_Q.card ≃ U_Q := U_Q.equivFin.symm
    let c₁ : Choice1 := fun i =>
      if hi : i.val < U_Q.card then some (liftQ (eUQ ⟨i.val, hi⟩)) else none
    have hZ0_map_top : (Subgroup.closure (Z0_of c₁ : Set A)).map φ.1 = ⊤ := by
      rw [MonoidHom.map_closure]
      apply le_antisymm le_top
      rw [← hUQgen]
      apply (Subgroup.closure_le _).mpr
      intro q hq
      apply Subgroup.subset_closure
      let j : Fin U_Q.card := eUQ.symm ⟨q, hq⟩
      have hj_lt : j.val < k := lt_of_lt_of_le j.2 hUQcard
      refine ⟨(liftQ ⟨q, hq⟩).1, ?_, hliftQ ⟨q, hq⟩⟩
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨j.val, hj_lt⟩, Finset.mem_univ _, ?_⟩)
      have hj2 : j.val < U_Q.card := j.2
      simp only [c₁, dif_pos hj2]
      have he : eUQ ⟨j.val, hj2⟩ = ⟨q, hq⟩ := by
        simp [j]
      rw [he]
      exact Finset.mem_singleton_self _
    have hZ1_map_top : (Subgroup.closure (Z1_of c₁ : Set A)).map φ.1 = ⊤ := by
      apply top_le_iff.mp
      rw [← hZ0_map_top]
      exact Subgroup.map_mono (Subgroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_left))
    -- Step B: pick T_F ⊆ F of card ≤ k generating F, and lift each to W_of c₁
    have hFcard : Nat.card F ≤ 2 ^ k :=
      (Nat.card_le_card_of_injective F.subtype F.subtype_injective).trans hQcard
    obtain ⟨U_F, _, hUFcard, hUFgen⟩ :=
      exists_finset_closure_top_of_card_le_two_pow (Set.univ : Set F) (by simp) k hFcard
    have hword_surj := words_surj_of_closure_map_top φ.1 (Z1_of c₁) (2 ^ k) hQcard hZ1_map_top
    choose liftW hliftW_mem hliftW_eq using hword_surj
    let eUF : Fin U_F.card ≃ U_F := U_F.equivFin.symm
    let c₂ : Choice2 c₁ := fun i =>
      if hi : i.val < U_F.card then
        let q := (eUF ⟨i.val, hi⟩).1.1
        ⟨liftW q, hliftW_mem q⟩
      else ⟨1, one_mem_words (Z1_of c₁) (2 ^ k)⟩
    have hS_map_F : (S_of c₁ c₂).map φ.1 = F := by
      apply le_antisymm
      · dsimp only [S_of]
        rw [MonoidHom.map_closure]
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        dsimp only [c₂]
        split_ifs with hi
        · rw [hliftW_eq]
          exact (eUF ⟨i.val, hi⟩).1.2
        · rw [map_one]; exact F.one_mem
      · intro x hx
        have hxF : (⟨x, hx⟩ : F) ∈ Subgroup.closure (U_F : Set F) := by
          rw [hUFgen]; exact Subgroup.mem_top _
        have hsub : (Subgroup.closure (U_F : Set F)).map F.subtype ≤ (S_of c₁ c₂).map φ.1 := by
          rw [MonoidHom.map_closure]
          apply (Subgroup.closure_le _).mpr
          rintro _ ⟨u, huUF, rfl⟩
          let j : Fin U_F.card := eUF.symm ⟨u, huUF⟩
          have hj_lt : j.val < k := lt_of_lt_of_le j.2 hUFcard
          refine ⟨(c₂ ⟨j.val, hj_lt⟩).1, Subgroup.subset_closure ?_, ?_⟩
          · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun i => (c₂ i).1) (Finset.mem_univ _))
          · have hj2 : j.val < U_F.card := j.2
            simp only [c₂, dif_pos hj2]
            have he : eUF ⟨j.val, hj2⟩ = ⟨u, huUF⟩ := by
              simp [j]
            rw [he, hliftW_eq]
            rfl
        exact hsub ⟨⟨x, hx⟩, hxF, rfl⟩
    -- Step C: take H = φ.1.ker ⊓ L_of c₁ c₂
    let Hsub : Subgroup A := φ.1.ker ⊓ L_of c₁ c₂
    have : (L_of c₁ c₂).Normal := hL_norm c₁ c₂
    have : Hsub.Normal := Subgroup.normal_inf_normal _ _
    have hLmap_le : (L_of c₁ c₂).map φ.1 ≤ ⁅F, (⊤ : Subgroup Q)⁆ := by
      have hSn_map : (Sn_of c₁ c₂).map φ.1 = F := by
        apply le_antisymm
        · have hTsub : (T_of c₁ c₂ : Set A) ⊆ (F.comap φ.1 : Set A) := by
            intro t ht
            change φ.1 t ∈ F
            rw [← hS_map_F]
            exact ⟨t, Subgroup.subset_closure ht, rfl⟩
          have : (F.comap φ.1).Normal := Subgroup.Normal.comap hFnorm φ.1
          have h1 : Sn_of c₁ c₂ ≤ F.comap φ.1 := Subgroup.normalClosure_le_normal hTsub
          exact Subgroup.map_le_iff_le_comap.mpr h1
        · rw [← hS_map_F]
          exact Subgroup.map_mono ((Subgroup.closure_le _).mpr Subgroup.subset_normalClosure)
      have h1 : (L_of c₁ c₂).map φ.1 ≤ (⁅Sn_of c₁ c₂, (⊤ : Subgroup A)⁆).map φ.1 :=
        Subgroup.map_mono inf_le_left
      rw [Subgroup.map_commutator, hSn_map, Subgroup.map_top_of_surjective _ φ.2] at h1
      exact h1
    have hHidx : Nat.card (L_of c₁ c₂ ⧸ Hsub.subgroupOf (L_of c₁ c₂)) ≤ M_comm := by
      let φL : L_of c₁ c₂ →* (L_of c₁ c₂).map φ.1 :=
        { toFun := fun x => ⟨φ.1 x.1, ⟨x.1, x.2, rfl⟩⟩
          map_one' := Subtype.ext (map_one φ.1)
          map_mul' := fun _ _ => Subtype.ext (map_mul φ.1 _ _) }
      have hsurj : Function.Surjective φL := by
        rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      have hker : φL.ker = Hsub.subgroupOf (L_of c₁ c₂) := by
        ext ⟨x, hx⟩
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Hsub, Subgroup.mem_inf]
        constructor
        · intro h; exact ⟨congrArg Subtype.val h, hx⟩
        · intro h; exact Subtype.ext h.1
      have heq : Nat.card (L_of c₁ c₂ ⧸ Hsub.subgroupOf (L_of c₁ c₂)) =
          Nat.card ((L_of c₁ c₂).map φ.1) := by
        rw [← hker]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φL hsurj).toEquiv
      rw [heq]
      exact Nat.card_le_card_of_injective (Subgroup.inclusion hLmap_le) (Subgroup.inclusion_injective _)
    exact ⟨c₁, c₂, ⟨Hsub, inferInstance, inf_le_right, hHidx⟩, hS_map_F, inf_le_left⟩
  choose f1 f2 f3 hfS hfH using hclassify
  let totalMap : Epi → Σ (c₁ : Choice1) (c₂ : Choice2 c₁) (H : Choice3 c₁ c₂), Fiber4 c₁ c₂ H :=
    fun φ => ⟨f1 φ, f2 φ, f3 φ, ⟨φ, hfS φ, hfH φ⟩⟩
  have htotal_inj : Function.Injective totalMap := fun a b h =>
    congrArg (fun p : Σ (c₁ : Choice1) (c₂ : Choice2 c₁) (H : Choice3 c₁ c₂), Fiber4 c₁ c₂ H =>
      p.2.2.2.1) h
  -- Bound the cardinalities of Choice1, Choice2, Choice3
  have hC1_card : Nat.card Choice1 ≤ 2 ^ k * (max 1 dA) ^ k := by
    have h1 : Nat.card Choice1 = (Z.card + 1) ^ k := by
      rw [Nat.card_fun, Nat.card_fin,
        show Nat.card (Option ↥Z) = Z.card + 1 by
          rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]]
    rw [h1, ← Nat.mul_pow]
    apply Nat.pow_le_pow_left
    have hle : Z.card ≤ max 1 dA := hZ_card.trans (le_max_right 1 dA)
    have h1le : 1 ≤ max 1 dA := le_max_left 1 dA
    omega
  have hC2_card : ∀ c₁ : Choice1, Nat.card (Choice2 c₁) ≤ B_W ^ k := by
    intro c₁
    rw [Nat.card_fun, Nat.card_fin,
      show Nat.card ↥(W_of c₁) = (W_of c₁).card by rw [Nat.card_eq_fintype_card, Fintype.card_coe]]
    apply Nat.pow_le_pow_left
    calc (W_of c₁).card ≤ ((Z1_of c₁).card + 1) ^ (2 ^ k) := card_words_le (Z1_of c₁) (2 ^ k)
      _ ≤ (B₁ + 1) ^ (2 ^ k) := Nat.pow_le_pow_left (Nat.add_le_add_right (hZ1_card c₁) 1) _
  have hC3_card : ∀ c₁ c₂, Nat.card (Choice3 c₁ c₂) ≤ M_comm ^ dN := by
    intro c₁ c₂
    obtain ⟨t, ht⟩ := hMcomm_pow
    have : (L_of c₁ c₂).Normal := hL_norm c₁ c₂
    have h := card_normal_subgroups_index_le hA2 dN t (L_of c₁ c₂)
      (fun K hK hKL => hdN K hK (hKL.trans (hL_le c₁ c₂)))
    simpa only [Choice3, ht] using h
  -- Multiply the four sigma levels
  let F4B := (2 ^ k) ^ (B₁ + B_X) * (Nat.card (Subgroup.centralizer (F : Set Q))) ^ dA
  have hL3 : ∀ c₁ c₂, Nat.card (Σ H : Choice3 c₁ c₂, Fiber4 c₁ c₂ H) ≤ M_comm ^ dN * F4B := by
    intro c₁ c₂
    exact (card_sigma_le_mul F4B (hFiber4_bound c₁ c₂)).trans (Nat.mul_le_mul_right _ (hC3_card c₁ c₂))
  have hL2 : ∀ c₁, Nat.card (Σ (c₂ : Choice2 c₁) (H : Choice3 c₁ c₂), Fiber4 c₁ c₂ H) ≤
      B_W ^ k * (M_comm ^ dN * F4B) := by
    intro c₁
    exact (card_sigma_le_mul _ (hL3 c₁)).trans (Nat.mul_le_mul_right _ (hC2_card c₁))
  have hL1 : Nat.card (Σ (c₁ : Choice1) (c₂ : Choice2 c₁) (H : Choice3 c₁ c₂), Fiber4 c₁ c₂ H) ≤
      (2 ^ k * (max 1 dA) ^ k) * (B_W ^ k * (M_comm ^ dN * F4B)) :=
    (card_sigma_le_mul _ hL2).trans (Nat.mul_le_mul_right _ hC1_card)
  calc Nat.card Epi
      ≤ Nat.card (Σ (c₁ : Choice1) (c₂ : Choice2 c₁) (H : Choice3 c₁ c₂), Fiber4 c₁ c₂ H) :=
        Nat.card_le_card_of_injective totalMap htotal_inj
    _ ≤ (2 ^ k * (max 1 dA) ^ k) * (B_W ^ k * (M_comm ^ dN * F4B)) := hL1
    _ = c₇a_nat * (max 1 dA) ^ k *
          (Nat.card (Subgroup.centralizer (F : Set Q))) ^ dA * M_comm ^ dN := by
        dsimp only [c₇a_nat, F4B]; ring

end OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H2

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1.H2 := by
  intro k
  let B₁ := k ^ 2 + k
  let B_W := (B₁ + 1) ^ (2 ^ k)
  let B_X := (2 ^ k) ^ k
  let c₇a_nat := 2 ^ k * B_W ^ k * (2 ^ k) ^ (B₁ + B_X)
  have hc1 : 1 ≤ c₇a_nat := by
    dsimp only [c₇a_nat, B_W]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ ((B₁ + 1) ^ (2 ^ k)) ^ k :=
      Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
    have h3 : 1 ≤ (2 ^ k) ^ (B₁ + B_X) := Nat.one_le_pow _ _ h1
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  refine ⟨(c₇a_nat : ℝ), k, by exact_mod_cast hc1, ?_⟩
  intro r s R _ _ P _ _ Q _ _ hR hP hQ2 hQcard A hAsurj F hFnorm dA dN hS₀ hdN
  have hnat := OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H2.epimorphism_count_bound
    k r s R P Q hR hP hQ2 hQcard A hAsurj F hFnorm dA dN hS₀ hdN
  exact_mod_cast hnat
