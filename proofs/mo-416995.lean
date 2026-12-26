import OMAStatements.S_mo_416995

open OMA.S_mo_416995
open Subgroup
open scoped Pointwise commutatorElement

namespace OMA.S_mo_416995

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

omit [Finite G] in
private theorem mem_of_prime_to_p_order {K : Subgroup G} [K.Normal]
    (h : IsPGroup p (G ⧸ K)) {g : G} (hg : (orderOf g).Coprime p) : g ∈ K := by
  apply (QuotientGroup.eq_one_iff g).mp
  by_contra hne
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mp hg.symm
    ((h.dvd_orderOf hne).trans (orderOf_map_dvd (QuotientGroup.mk' K) g))

omit [Finite G] [Fact p.Prime] in
/-- The normal complement elements that normalize a $p$-subgroup centralize it. -/
private theorem pNilpotent_frobenius
    (h : IsPNilpotent p G) : FrobeniusCondition p G := by
  obtain ⟨K, hKn, hKp, n, hn⟩ := h
  have hQ : IsPGroup p (G ⧸ K) := IsPGroup.of_card hn
  intro H hH _
  have hDis : Disjoint K H := by
    exact IsPGroup.disjoint_of_coprime (IsPGroup.card (G := K)) hH hKp
  have hCent : ∀ {g : G}, g ∈ K → g ∈ normalizer (H : Set G) →
      g ∈ centralizer (H : Set G) := by
    intro g hg hN
    rw [mem_centralizer_iff]
    intro x hx
    have hh : g * x * g⁻¹ * x⁻¹ ∈ H :=
      H.mul_mem ((mem_normalizer_iff.mp hN x).mp hx) (H.inv_mem hx)
    have hk : g * x * g⁻¹ * x⁻¹ ∈ K := by
      rw [mul_assoc g x g⁻¹, mul_assoc]
      exact K.mul_mem hg (hKn.conj_mem _ (K.inv_mem hg) x)
    have he : g * x * g⁻¹ * x⁻¹ = 1 :=
      (Subgroup.mem_bot (G := G)).mp ((disjoint_iff_inf_le.mp hDis) ⟨hk, hh⟩)
    have hconj := eq_of_mul_inv_eq_one he
    calc
      x * g = (g * x * g⁻¹) * g := by rw [hconj]
      _ = g * x := by group
  rw [isPGroup_iff_pow_pow_eq_one]
  intro y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ y
  obtain ⟨k, hk⟩ := isPGroup_iff_pow_pow_eq_one.mp hQ (QuotientGroup.mk' K g.1)
  refine ⟨k, ?_⟩
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff (g ^ p ^ k)).mpr
  apply hCent _ (g ^ p ^ k).2
  apply (QuotientGroup.eq_one_iff ((g : G) ^ p ^ k)).mp
  change QuotientGroup.mk' K ((g : G) ^ p ^ k) = 1
  simpa only [map_pow] using hk

omit [Finite G] [Fact p.Prime] in
private theorem quotient_normalizer_pGroup
    (h : FrobeniusCondition p G) {D : Subgroup G} (hD : IsPGroup p D) :
    IsPGroup p (↥(normalizer (D : Set G)) ⧸
      (centralizer (D : Set G)).subgroupOf (normalizer (D : Set G))) := by
  by_cases hd : D = ⊥
  · subst D
    rw [isPGroup_iff_pow_pow_eq_one]
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ y
    refine ⟨0, ?_⟩
    rw [pow_zero, pow_one]
    apply (QuotientGroup.eq_one_iff g).mpr
    change (g : G) ∈ centralizer ((⊥ : Subgroup G) : Set G)
    rw [mem_centralizer_iff]
    intro x hx
    have : x = 1 := (Subgroup.mem_bot (G := G)).mp hx
    simp [this]
  · exact h D hD hd

private theorem sylow_normalizer_factor {D : Subgroup G}
    (h : FrobeniusCondition p G) (hD : IsPGroup p D)
    (R : Sylow p (normalizer (D : Set G))) (g : normalizer (D : Set G)) :
    ∃ r : R, (r : G)⁻¹ * (g : G) ∈ centralizer (D : Set G) := by
  let C := (centralizer (D : Set G)).subgroupOf (normalizer (D : Set G))
  let f := QuotientGroup.mk' C
  have htop : (R : Subgroup _).map f = ⊤ :=
    ((R.mapSurjective (QuotientGroup.mk'_surjective C)).3
      ((quotient_normalizer_pGroup h hD).to_subgroup ⊤) le_top).symm
  have hg : f g ∈ (R : Subgroup _).map f := by
    rw [htop]
    exact mem_top _
  obtain ⟨r, hr, he⟩ := mem_map.mp hg
  refine ⟨⟨r, hr⟩, ?_⟩
  change r⁻¹ * g ∈ C
  apply (QuotientGroup.eq_one_iff (r⁻¹ * g)).mp
  change f (r⁻¹ * g) = 1
  simp [he]

omit [Finite G] [Fact p.Prime] in
private theorem mem_conjugate_sylow (P : Sylow p G) (g : G) {x : G} (hx : x ∈ P) :
    g * x * g⁻¹ ∈ g • P :=
  Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) (P : Subgroup G) hx

/-- The normalizer of a proper subgroup of a Sylow subgroup gives a larger intersection. -/
private theorem larger_sylow_intersection
    (h : FrobeniusCondition p G) {D : Subgroup G} (P T : Sylow p G)
    (hDP : D < (P : Subgroup G)) (R : Sylow p (normalizer (D : Set G)))
    (hRT : (R : Subgroup _).map (normalizer (D : Set G)).subtype ≤ T) :
    ∃ c ∈ centralizer (D : Set G), D < (↑(c • P) : Subgroup G) ⊓ ↑T := by
  let N := normalizer (D : Set G)
  have hD := P.2.to_le hDP.le
  let V := (P : Subgroup G).subgroupOf N
  obtain ⟨U, hU⟩ := (P.2.comap_subtype (K := N)).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq N U R
  obtain ⟨r, hr⟩ := sylow_normalizer_factor h hD R g
  let c : N := (r : N)⁻¹ * g
  have hc : (c : G) ∈ centralizer (D : Set G) := hr
  have he : c • U = R := by
    change ((r : N)⁻¹ * g) • U = R
    rw [mul_smul, hg]
    exact Sylow.smul_eq_iff_mem_normalizer.mpr
      (le_normalizer ((R : Subgroup N).inv_mem r.prop))
  have hV : ∀ x : N, x ∈ V → (c : G) * x * (c : G)⁻¹ ∈ (↑((c : G) • P) : Subgroup G) ⊓ ↑T := by
    intro x hx
    refine ⟨mem_conjugate_sylow P c (show (x : G) ∈ P from hx), hRT ?_⟩
    exact mem_map.mpr ⟨c * x * c⁻¹, he ▸ mem_conjugate_sylow U c (hU hx), rfl⟩
  have hfix : ∀ x ∈ D, (c : G) * x * (c : G)⁻¹ = x := by
    intro x hx
    rw [← mem_centralizer_iff.mp hc x hx, mul_inv_cancel_right]
  refine ⟨c, hc, lt_of_le_of_ne (fun x hx ↦ ?_) (fun heq ↦ ?_)⟩
  · have hm := hV ⟨x, le_normalizer hx⟩ (show x ∈ P from hDP.le hx)
    change (c : G) * x * (c : G)⁻¹ ∈ (↑((c : G) • P) : Subgroup G) ⊓ ↑T at hm
    simpa only [hfix x hx] using hm
  · let E := D.subgroupOf (P : Subgroup G)
    let := P.2.isNilpotent
    have hE : E < ⊤ := by
      exact lt_top_iff_ne_top.mpr fun htop ↦
        hDP.not_ge (subgroupOf_eq_top.mp htop)
    have hlt := Group.normalizerCondition_of_isNilpotent E hE
    obtain ⟨x, hx, hxD⟩ := SetLike.exists_of_lt hlt
    have hxN : (x : G) ∈ N := by
      change x ∈ (normalizer (D : Set G)).subgroupOf (P : Subgroup G)
      rwa [subgroupOf_normalizer_eq hDP.le]
    have hx' : (c : G) * x * (c : G)⁻¹ ∈ D := heq ▸ hV ⟨x, hxN⟩ x.prop
    exact hxD ((mem_normalizer_iff.mp c.prop x).mpr hx')

/-- Two Sylow subgroups are conjugate by an element centralizing their intersection. -/
private theorem sylow_conjugate_centralizing
    (h : FrobeniusCondition p G) (P Q : Sylow p G) :
    ∃ c ∈ centralizer (((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) : Set G),
      c • P = Q := by
  let size (P Q : Sylow p G) := Nat.card G - Nat.card ((P : Subgroup G) ⊓ ↑Q : Subgroup G)
  suffices ∀ n : ℕ, ∀ P Q : Sylow p G, size P Q = n →
      ∃ c ∈ centralizer (((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) : Set G),
        c • P = Q by
    exact this _ P Q rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P Q hn
    by_cases hpq : P = Q
    · subst Q
      exact ⟨1, one_mem _, one_smul _ _⟩
    let D : Subgroup G := (P : Subgroup G) ⊓ ↑Q
    have hDP : D < (P : Subgroup G) := lt_of_le_of_ne inf_le_left fun he ↦
      hpq (Sylow.ext (P.3 Q.2 (inf_eq_left.mp he)).symm)
    have hDQ : D < (Q : Subgroup G) := lt_of_le_of_ne inf_le_right fun he ↦
      hpq (Sylow.ext (Q.3 P.2 (inf_eq_right.mp he)))
    let N := normalizer (D : Set G)
    let R : Sylow p N := Sylow.nonempty.some
    obtain ⟨T, hRT⟩ := (R.2.map N.subtype).exists_le_sylow
    have toT (S : Sylow p G) (hDS : D < (S : Subgroup G)) :
        ∃ c ∈ centralizer (D : Set G), c • S = T := by
      obtain ⟨c, hc, hlt⟩ := larger_sylow_intersection h S T hDS R hRT
      have hcard : Nat.card D < Nat.card ((↑(c • S) : Subgroup G) ⊓ ↑T : Subgroup G) :=
        lt_of_not_ge fun hge ↦ hlt.ne (eq_of_le_of_card_ge hlt.le hge)
      have hle := card_le_card_group ((↑(c • S) : Subgroup G) ⊓ ↑T)
      have hsize : size (c • S) T < n := by
        rw [← hn]
        dsimp only [size]
        change _ < Nat.card G - Nat.card D
        omega
      obtain ⟨d, hd, he⟩ := ih _ hsize (c • S) T rfl
      exact ⟨d * c, mul_mem (centralizer_le hlt.le hd) hc, by rw [mul_smul, he]⟩
    obtain ⟨a, ha, he₁⟩ := toT P hDP
    obtain ⟨b, hb, he₂⟩ := toT Q hDQ
    refine ⟨b⁻¹ * a, mul_mem (inv_mem hb) ha, ?_⟩
    rw [mul_smul, he₁, ← he₂, inv_smul_smul]

private theorem conjugate_in_sylow
    (h : FrobeniusCondition p G) (P : Sylow p G) (g x : G)
    (hx : x ∈ P) (hy : g * x * g⁻¹ ∈ P) :
    ∃ r ∈ P, g * x * g⁻¹ = r * x * r⁻¹ := by
  let Q : Sylow p G := g⁻¹ • P
  have hxQ : x ∈ Q := by
    have hm := mem_conjugate_sylow P g⁻¹ hy
    convert hm using 1
    group
  obtain ⟨c, hc, he⟩ := sylow_conjugate_centralizing h P Q
  have hgc : (g * c) • P = P := by
    rw [mul_smul, he]
    exact smul_inv_smul g P
  let n : normalizer ((P : Subgroup G) : Set G) :=
    ⟨g * c, Sylow.smul_eq_iff_mem_normalizer.mp hgc⟩
  let R := P.subtype (le_normalizer (H := (P : Subgroup G)))
  obtain ⟨r, hr⟩ := sylow_normalizer_factor h P.2 R n
  have hrP : (r : G) ∈ P := r.prop
  have hc' : c * x = x * c := (mem_centralizer_iff.mp hc x ⟨hx, hxQ⟩).symm
  have hr' : (r : G)⁻¹ * (g * c) * x = x * ((r : G)⁻¹ * (g * c)) :=
    (mem_centralizer_iff.mp hr x hx).symm
  have hg' : g * x = (r : G) * x * (r : G)⁻¹ * g := by
    have heq := congrArg (fun z : G => (r : G) * z * c⁻¹) hr'
    calc
      g * x = (r : G) * ((r : G)⁻¹ * (g * c) * x) * c⁻¹ := by
        rw [mul_assoc ((r : G)⁻¹) (g * c) x, mul_assoc g c x, hc']
        group
      _ = (r : G) * (x * ((r : G)⁻¹ * (g * c))) * c⁻¹ := heq
      _ = (r : G) * x * (r : G)⁻¹ * g := by group
  exact ⟨r, hrP, by rw [hg']; group⟩

private theorem focal_eq_commutator
    (h : FrobeniusCondition p G) (P : Sylow p G) :
    P.focalSubgroupOf = commutator P := by
  refine le_antisymm ?_ P.commutator_le_focalSubgroupOf
  rw [P.focalSubgroupOf_eq_closure, closure_le]
  rintro z ⟨x, hx, g, hz⟩
  have hy : g * x * g⁻¹ ∈ P := by
    have hm := P.mul_mem (P.inv_mem (show (z : G) ∈ P from z.prop)) hx
    change (z : G)⁻¹ * x ∈ P at hm
    rw [hz, commutatorElement_def] at hm
    convert hm using 1
    group
  obtain ⟨r, hr, hgr⟩ := conjugate_in_sylow h P g x hx hy
  have he : z = ⁅(⟨x, hx⟩ : P), (⟨r, hr⟩ : P)⁆ := by
    apply Subtype.ext
    change (z : G) = ⁅x, r⁆
    rw [hz, commutatorElement_def, commutatorElement_def]
    have hh := congrArg (fun t : G => x * t⁻¹) hgr
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using hh
  rw [he]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

omit [Finite G] [Fact p.Prime] in
/-- The normalizer quotient in a subgroup embeds in the ambient normalizer quotient. -/
private theorem frobenius_subgroup (h : FrobeniusCondition p G) (K : Subgroup G) :
    FrobeniusCondition p K := by
  intro H hH _
  let D := H.map K.subtype
  let N := normalizer (H : Set K)
  let M := normalizer (D : Set G)
  let C := (centralizer (H : Set K)).subgroupOf N
  let E := (centralizer (D : Set G)).subgroupOf M
  have hNK : ∀ g : N, (g : G) ∈ M := by
    intro g
    exact le_normalizer_map K.subtype (mem_map_of_mem K.subtype g.prop)
  let f : N →* M := (K.subtype.comp N.subtype).codRestrict M hNK
  have hker : ((QuotientGroup.mk' E).comp f).ker = C := by
    ext g
    change (QuotientGroup.mk' E (f g) = 1) ↔ _
    rw [show (QuotientGroup.mk' E (f g) = 1) ↔ f g ∈ E from QuotientGroup.eq_one_iff (f g)]
    change (g : G) ∈ centralizer (D : Set G) ↔ (g : K) ∈ centralizer (H : Set K)
    simp only [mem_centralizer_iff]
    constructor
    · intro hg x hx
      exact Subtype.ext (hg x (mem_map_of_mem K.subtype hx))
    · intro hg y hy
      obtain ⟨x, hx, hxy⟩ := mem_map.mp (show y ∈ H.map K.subtype from hy)
      rw [← hxy]
      exact congrArg Subtype.val (hg x hx)
  let fQ := QuotientGroup.lift C ((QuotientGroup.mk' E).comp f) hker.ge
  exact (quotient_normalizer_pGroup h (hH.map K.subtype)).of_injective fQ
    ((QuotientGroup.injective_lift_iff C _ hker.ge).mpr hker.symm)

omit [Finite G] in
private theorem pComplement_characteristic {K : Subgroup G} [K.Normal]
    (hK : (Nat.card K).Coprime p) (hQ : IsPGroup p (G ⧸ K)) :
    K.Characteristic := by
  refine characteristic_iff_le_comap.mpr fun e g hg ↦ mem_of_prime_to_p_order hQ ?_
  exact (orderOf_injective e.toMonoidHom e.injective g).symm ▸
    hK.coprime_dvd_left (K.orderOf_dvd_natCard hg)

universe u

/-- For a nontrivial Sylow subgroup, transfer to its abelianization has a proper kernel,
and the kernel’s normal complement is characteristic. -/
private theorem pNilpotent_of_frobenius_aux (p : ℕ) [Fact p.Prime] :
    ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n →
      FrobeniusCondition p G → IsPNilpotent p G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hn h
    by_cases hcard : p ∣ Nat.card G
    · let P : Sylow p G := Sylow.nonempty.some
      have hP : (P : Subgroup G) ≠ ⊥ := P.ne_bot_of_dvd_card hcard
      let K := P.transferFocal.ker
      have hQ : IsPGroup p (G ⧸ K) :=
        (P.2.to_quotient P.focalSubgroupOf).of_equiv
          (transferFocal.quotientKerMulEquivQuotientFocalSubroupOf P).symm
      have hK : K ≠ ⊤ := by
        intro he
        have hI := ker_restrict_transferFocal_eq_focalSubgroupOf P
        change K.comap (P : Subgroup G).subtype = P.focalSubgroupOf at hI
        rw [he, comap_top, focal_eq_commutator h P] at hI
        have : Nontrivial P := (nontrivial_iff_ne_bot (P : Subgroup G)).mpr hP
        let := P.2.isNilpotent
        exact (Group.IsSolvable.commutator_lt_top_of_nontrivial P).ne hI.symm
      have hlt : Nat.card K < n := by
        rw [← hn]
        exact lt_of_not_ge fun hge ↦ hK (K.eq_top_of_le_card hge)
      obtain ⟨L, hLn, hLp, j, hj⟩ := ih _ hlt K rfl (frobenius_subgroup h K)
      have := pComplement_characteristic hLp (IsPGroup.of_card hj)
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQ
      refine ⟨L.map K.subtype, inferInstance, ?_, j + k, ?_⟩
      · rwa [card_subtype]
      · rw [index_map_subtype, hj, show K.index = p ^ k from hk, pow_add]
    · refine ⟨⊤, inferInstance, ?_, 0, by simp⟩
      rw [card_top]
      exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hcard).symm

end OMA.S_mo_416995

theorem OMA.solution : type_of% @OMA.S_mo_416995.main := by
  intro G _ _ p _
  exact ⟨pNilpotent_frobenius, pNilpotent_of_frobenius_aux p _ G rfl⟩
