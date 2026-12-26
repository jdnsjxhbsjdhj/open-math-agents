import OMAReductions.R_Erdos835_johnson_chromaticNumber_R3

/-!
Elementary Steiner-system divisibility proof of `Erdos835.johnson_chromaticNumber.R3.H2`:
for every even `k ≥ 10` with `k + 1` composite, `k + 2 ≤ J(2 * k, k).chromaticNumber`.
-/

-- Credit: @GusEllerm

namespace Erdos835R3H2

open Finset SimpleGraph

lemma prime_not_dvd_choose {k p : ℕ} (hp : p.Prime) (hpk : p ∣ k + 1) :
    ¬ p ∣ (k + p).choose (p - 1) := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_le
  have hkp0 : ((k + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (k + 1) p).mpr hpk
  have hch0 : (((k + p).choose (p - 1) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  have hdesc1 : (k + p).descFactorial (p - 1) = (p - 1).factorial * (k + p).choose (p - 1) :=
    Nat.descFactorial_eq_factorial_mul_choose (k + p) (p - 1)
  have hprod_eq : (∏ i ∈ range (p - 1), ((k + p - i : ℕ) : ZMod p)) =
      (∏ i ∈ range (p - 1), ((p - 1 - i : ℕ) : ZMod p)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < p - 1 := mem_range.1 hi
    have heq : k + p - i = (k + 1) + (p - 1 - i) := by omega
    rw [heq, Nat.cast_add, hkp0, zero_add]
  have hfac_zero : (((p - 1).factorial : ℕ) : ZMod p) = 0 := by
    calc
      (((p - 1).factorial : ℕ) : ZMod p)
          = (((p - 1).descFactorial (p - 1) : ℕ) : ZMod p) := by rw [Nat.descFactorial_self]
      _ = ((∏ i ∈ range (p - 1), (p - 1 - i) : ℕ) : ZMod p) := by
            rw [Nat.descFactorial_eq_prod_range]
      _ = ∏ i ∈ range (p - 1), ((p - 1 - i : ℕ) : ZMod p) := by push_cast; rfl
      _ = ∏ i ∈ range (p - 1), ((k + p - i : ℕ) : ZMod p) := hprod_eq.symm
      _ = ((∏ i ∈ range (p - 1), (k + p - i) : ℕ) : ZMod p) := by push_cast; rfl
      _ = (((k + p).descFactorial (p - 1) : ℕ) : ZMod p) := by
            rw [← Nat.descFactorial_eq_prod_range]
      _ = (((p - 1).factorial * (k + p).choose (p - 1) : ℕ) : ZMod p) := by rw [hdesc1]
      _ = (((p - 1).factorial : ℕ) : ZMod p) * (((k + p).choose (p - 1) : ℕ) : ZMod p) := by
            push_cast; rfl
      _ = 0 := by rw [hch0, mul_zero]
  have hpdvd_fac : p ∣ (p - 1).factorial := (ZMod.natCast_eq_zero_iff _ p).mp hfac_zero
  have hle : p ≤ p - 1 := hp.dvd_factorial.mp hpdvd_fac
  omega

lemma johnson_composite_ge {k : ℕ} (hk : 3 ≤ k) (hnp : ¬ (k + 1).Prime) :
    ((k + 2 : ℕ) : ℕ∞) ≤ J(2 * k, k).chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra hlt
  have hm_le : m ≤ k + 1 := by omega
  obtain ⟨c⟩ := hm.mono hm_le
  have hex_unique : ∀ S : Finset (Fin (2 * k)), S.card = k - 1 →
      ∃! x : Fin (2 * k), x ∉ S ∧
        ∃ hcard : (insert x S).card = k, c ⟨insert x S, hcard⟩ = 0 := by
    intro S hS
    let R : Finset (Fin (2 * k)) := univ \ S
    have hRcard : R.card = k + 1 := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hS]
      omega
    let g : R → Fin (k + 1) := fun x =>
      c ⟨insert x.1 S, by
        have hxS : x.1 ∉ S := (mem_sdiff.1 x.2).2
        rw [card_insert_of_notMem hxS, hS]
        omega⟩
    have hg_inj : Function.Injective g := by
      intro x y hxy
      by_contra hne
      have hxS : x.1 ∉ S := (mem_sdiff.1 x.2).2
      have hyS : y.1 ∉ S := (mem_sdiff.1 y.2).2
      have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
      have hadj : J(2 * k, k).Adj
          ⟨insert x.1 S, by rw [card_insert_of_notMem hxS, hS]; omega⟩
          ⟨insert y.1 S, by rw [card_insert_of_notMem hyS, hS]; omega⟩ := by
        rw [SimpleGraph.johnson_adj]
        have hinter : insert x.1 S ∩ insert y.1 S = S := by
          ext z
          simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨hx1 | hz, hy1 | hz'⟩
            · exact absurd (hx1.symm.trans hy1) hne'
            · exact hz'
            · exact hz
            · exact hz
          · intro hz
            exact ⟨Or.inr hz, Or.inr hz⟩
        rw [hinter, hS]
        omega
      exact c.valid hadj hxy
    have hg_bij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).2 ⟨hg_inj, by simp [hRcard]⟩
    obtain ⟨x, hx⟩ := hg_bij.2 0
    have hxS : x.1 ∉ S := (mem_sdiff.1 x.2).2
    have hxcard : (insert x.1 S).card = k := by
      rw [card_insert_of_notMem hxS, hS]
      omega
    refine ⟨x.1, ⟨hxS, hxcard, hx⟩, ?_⟩
    rintro y ⟨hyS, hycard, hyc⟩
    have hyR : y ∈ R := mem_sdiff.2 ⟨mem_univ y, hyS⟩
    have hxy : g ⟨y, hyR⟩ = g x := by
      calc g ⟨y, hyR⟩ = c ⟨insert y S, _⟩ := rfl
        _ = 0 := hyc
        _ = g x := hx.symm
    exact congrArg Subtype.val (hg_inj hxy)
  let p := (k + 1).minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ k + 1 := Nat.minFac_dvd (k + 1)
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hp_le : p ≤ k := by
    have hle1 : p ≤ k + 1 := Nat.le_of_dvd (by omega) hp_dvd
    have hne : p ≠ k + 1 := fun h => hnp (h ▸ hp_prime)
    omega
  let U : Finset (Fin (2 * k)) := univ.filter fun i : Fin (2 * k) => i.1 < k - p
  have hUcard : U.card = k - p := by
    have hsub : U = (Finset.range (k - p)).attach.image
        (fun i => ⟨i.1, by have := Finset.mem_range.1 i.2; omega⟩) := by
      ext x
      simp only [U, mem_filter, mem_univ, true_and, mem_image, mem_attach, Finset.mem_range,
        Subtype.exists]
      constructor
      · intro hx
        exact ⟨x.1, hx, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    rw [hsub, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      card_attach, card_range]
  let W : Finset (Fin (2 * k)) := univ \ U
  have hWcard : W.card = k + p := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hUcard]
    omega
  have hUW_disj : ∀ B' ⊆ W, Disjoint U B' := fun B' hB' =>
    Finset.disjoint_left.2 fun x hxU hxB' => (mem_sdiff.1 (hB' hxB')).2 hxU
  classical
  let 𝒯 : Finset (Finset (Fin (2 * k))) := W.powersetCard (p - 1)
  let ℬ : Finset (Finset (Fin (2 * k))) :=
    (W.powersetCard p).filter fun B' =>
      ∃ hcard : (U ∪ B').card = k, c ⟨U ∪ B', hcard⟩ = 0
  let Φ : Finset (Fin (2 * k)) → Finset (Fin (2 * k)) := fun T' =>
    if hT : T' ∈ 𝒯 then
      let hcardUT : (U ∪ T').card = k - 1 := by
        have hTmem := mem_powersetCard.1 hT
        rw [card_union_of_disjoint (hUW_disj T' hTmem.1), hUcard, hTmem.2]
        omega
      insert (Classical.choose (hex_unique (U ∪ T') hcardUT).exists) T'
    else ∅
  have hΦ_maps : ∀ T' ∈ 𝒯, Φ T' ∈ ℬ := by
    intro T' hT
    have hTmem := mem_powersetCard.1 hT
    have hcardUT : (U ∪ T').card = k - 1 := by
      rw [card_union_of_disjoint (hUW_disj T' hTmem.1), hUcard, hTmem.2]
      omega
    let x := Classical.choose (hex_unique (U ∪ T') hcardUT).exists
    have hx_spec := Classical.choose_spec (hex_unique (U ∪ T') hcardUT).exists
    have hxU : x ∉ U := fun h => hx_spec.1 (mem_union_left T' h)
    have hxT' : x ∉ T' := fun h => hx_spec.1 (mem_union_right U h)
    have hxW : x ∈ W := mem_sdiff.2 ⟨mem_univ x, hxU⟩
    have hΦeq : Φ T' = insert x T' := dif_pos hT
    rw [hΦeq]
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨insert_subset hxW hTmem.1, ?_⟩, ?_⟩
    · rw [card_insert_of_notMem hxT', hTmem.2]
      omega
    · obtain ⟨hcard_ins, hc_ins⟩ := hx_spec.2
      have hunion : U ∪ insert x T' = insert x (U ∪ T') := by
        ext z; simp [or_left_comm]
      refine ⟨by rw [hunion]; exact hcard_ins, ?_⟩
      convert hc_ins using 2
      exact Subtype.ext hunion
  have hfiber : ∀ B' ∈ ℬ, (𝒯.filter fun T' => Φ T' = B') = B'.powersetCard (p - 1) := by
    intro B' hB'
    obtain ⟨hB'pow, hB'card, hB'c⟩ := mem_filter.1 hB'
    obtain ⟨hB'W, hB'p⟩ := mem_powersetCard.1 hB'pow
    ext T'
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨hT', hΦeq⟩
      have hTmem := mem_powersetCard.1 hT'
      refine ⟨?_, hTmem.2⟩
      rw [← hΦeq]
      simp only [Φ, dif_pos hT']
      exact subset_insert _ T'
    · rintro ⟨hT'B', hT'card⟩
      have hT'W : T' ⊆ W := hT'B'.trans hB'W
      have hT'mem : T' ∈ 𝒯 := mem_powersetCard.2 ⟨hT'W, hT'card⟩
      refine ⟨hT'mem, ?_⟩
      have hdiff_card : (B' \ T').card = 1 := by
        rw [card_sdiff, inter_eq_left.2 hT'B', hB'p, hT'card]
        omega
      obtain ⟨y, hy_eq⟩ := card_eq_one.1 hdiff_card
      have hy_mem : y ∈ B' \ T' := hy_eq ▸ mem_singleton_self y
      have hyB' : y ∈ B' := (mem_sdiff.1 hy_mem).1
      have hyT' : y ∉ T' := (mem_sdiff.1 hy_mem).2
      have hyU : y ∉ U := (mem_sdiff.1 (hB'W hyB')).2
      have hyUT : y ∉ U ∪ T' := fun h => by
        rcases mem_union.1 h with h1 | h2
        · exact hyU h1
        · exact hyT' h2
      have hins_eq : insert y T' = B' := by
        ext z
        simp only [mem_insert]
        constructor
        · rintro (rfl | hz)
          · exact hyB'
          · exact hT'B' hz
        · intro hz
          by_cases hzT' : z ∈ T'
          · exact Or.inr hzT'
          · have : z ∈ B' \ T' := mem_sdiff.2 ⟨hz, hzT'⟩
            rw [hy_eq, mem_singleton] at this
            exact Or.inl this
      have hcardUT : (U ∪ T').card = k - 1 := by
        rw [card_union_of_disjoint (hUW_disj T' hT'W), hUcard, hT'card]
        omega
      let x := Classical.choose (hex_unique (U ∪ T') hcardUT).exists
      have hx_spec := Classical.choose_spec (hex_unique (U ∪ T') hcardUT).exists
      have hunion_y : insert y (U ∪ T') = U ∪ B' := by
        rw [← hins_eq]
        ext z; simp
      have hy_spec : y ∉ U ∪ T' ∧
          ∃ hcard : (insert y (U ∪ T')).card = k, c ⟨insert y (U ∪ T'), hcard⟩ = 0 := by
        refine ⟨hyUT, by rw [hunion_y]; exact hB'card, ?_⟩
        convert hB'c using 2
        exact Subtype.ext hunion_y
      have hxy : x = y := (hex_unique (U ∪ T') hcardUT).unique hx_spec hy_spec
      simp only [Φ, dif_pos hT'mem]
      change insert x T' = B'
      rw [hxy, hins_eq]
  have hcard_T : 𝒯.card = (k + p).choose (p - 1) := by
    rw [card_powersetCard, hWcard]
  have hsum : 𝒯.card = ∑ B' ∈ ℬ, (𝒯.filter fun T' => Φ T' = B').card :=
    Finset.card_eq_sum_card_fiberwise hΦ_maps
  have hdiv : p ∣ (k + p).choose (p - 1) := by
    refine ⟨ℬ.card, ?_⟩
    rw [← hcard_T, hsum]
    have hconst : ∀ B' ∈ ℬ, (𝒯.filter fun T' => Φ T' = B').card = p := by
      intro B' hB'
      rw [hfiber B' hB', card_powersetCard, (mem_powersetCard.1 (mem_filter.1 hB').1).2]
      have : p - 1 + 1 = p := by omega
      simpa [this] using Nat.choose_succ_self_right (p - 1)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  exact prime_not_dvd_choose hp_prime hp_dvd hdiv

end Erdos835R3H2

theorem OMA.solution : OMA.R_Erdos835_johnson_chromaticNumber_R3.H2 := by
  intro k hk _ hnp
  exact Erdos835R3H2.johnson_composite_ge (by omega) hnp
