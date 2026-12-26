import OMAStatements.S_mo_311910
import Mathlib

open OMA.S_mo_311910

private lemma qg_eq_one_iff {H : Type*} [Group H] (N : Subgroup H) [N.Normal] (x : H) :
    (QuotientGroup.mk x : H ⧸ N) = 1 ↔ x ∈ N := by
  rw [show (1 : H ⧸ N) = QuotientGroup.mk 1 from rfl, QuotientGroup.eq, mul_one, inv_mem_iff]

theorem OMA.solution : type_of% @OMA.S_mo_311910.main := by
  intro S G _ _ zs zg hzs_c hzg_c hzs_sq hzg_sq
  dsimp only
  have hK_norm : (diagZ2 zs zg hzs_c hzg_c hzs_sq hzg_sq).Normal := ⟨by
    rintro ⟨s, g⟩ h ⟨a, b⟩
    rcases h with h | h
    · rw [h]; exact Or.inl (by simp)
    · rw [h]
      refine Or.inr (Prod.ext ?_ ?_)
      · change a * zs * a⁻¹ = zs
        rw [hzs_c a, mul_inv_cancel_right]
      · change b * zg * b⁻¹ = zg
        rw [hzg_c b, mul_inv_cancel_right]⟩
  have hZG_norm : (z2Sub zg hzg_c hzg_sq).Normal := ⟨by
    rintro g h a
    rcases h with h | h
    · rw [h]; exact Or.inl (by simp)
    · rw [h]; refine Or.inr ?_; rw [hzg_c a, mul_inv_cancel_right]⟩
  have hZS_norm : (z2Sub zs hzs_c hzs_sq).Normal := ⟨by
    rintro s h a
    rcases h with h | h
    · rw [h]; exact Or.inl (by simp)
    · rw [h]; refine Or.inr ?_; rw [hzs_c a, mul_inv_cancel_right]⟩
  have hcard : zs ≠ 1 → Nat.card (diagZ2 zs zg hzs_c hzg_c hzs_sq hzg_sq) = 2 := by
    classical
    intro hne
    let K := diagZ2 zs zg hzs_c hzg_c hzs_sq hzg_sq
    let e : Bool ≃ K := {
      toFun := fun b => if b then ⟨(zs, zg), Or.inr rfl⟩ else ⟨(1, 1), Or.inl rfl⟩
      invFun := fun p => if p.val.1 = 1 then false else true
      left_inv := fun b => by cases b <;> simp [hne]
      right_inv := fun p => by
        rcases p.property with hp | hp
        · ext <;> simp [hp]
        · ext <;> simp [hp, hne]
    }
    rw [← Nat.card_congr e]
    simp
  refine ⟨hK_norm, hZG_norm, hZS_norm, hcard, ?_, ?_⟩
  · -- (2) Short exact sequence 1 -> S -> (S x G)/K -> G/ZG -> 1
    intro _ _ hzg_ne
    let K := diagZ2 zs zg hzs_c hzg_c hzs_sq hzg_sq
    let ZG := z2Sub zg hzg_c hzg_sq
    let ι : S →* (S × G) ⧸ K :=
      (QuotientGroup.mk' K).comp (MonoidHom.inl S G)
    let rawπ : S × G →* G ⧸ ZG :=
      (QuotientGroup.mk' ZG).comp (MonoidHom.snd S G)
    have hker_le : K ≤ rawπ.ker := by
      rintro p (h | h)
      · rw [h]; exact map_one rawπ
      · rw [h]
        change (QuotientGroup.mk zg : G ⧸ ZG) = 1
        exact (qg_eq_one_iff ZG zg).mpr (Or.inr rfl)
    let π : (S × G) ⧸ K →* G ⧸ ZG := QuotientGroup.lift K rawπ hker_le
    refine ⟨ι, π, ?_, ?_, ?_⟩
    · -- injectivity of ι
      rw [injective_iff_map_eq_one]
      intro s hs
      have hmem : (s, (1 : G)) ∈ K := (qg_eq_one_iff K (s, 1)).mp hs
      rcases hmem with h1 | h2
      · exact (Prod.mk.inj h1).1
      · exact absurd (Prod.mk.inj h2).2.symm hzg_ne
    · -- surjectivity of π
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨QuotientGroup.mk (1, g), rfl⟩
    · -- exactness ker π = range ι
      ext q
      obtain ⟨⟨s, g⟩, rfl⟩ := QuotientGroup.mk_surjective q
      constructor
      · intro hker
        have hg : g ∈ ZG := (qg_eq_one_iff ZG g).mp hker
        rcases hg with hg1 | hg2
        · rw [hg1]; exact ⟨s, rfl⟩
        · rw [hg2]
          refine ⟨s * zs, ?_⟩
          change (QuotientGroup.mk (s * zs, (1 : G)) : (S × G) ⧸ K) = QuotientGroup.mk (s, zg)
          rw [QuotientGroup.eq]
          refine Or.inr (Prod.ext ?_ ?_)
          · change (s * zs)⁻¹ * s = zs
            rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
            exact inv_eq_of_mul_eq_one_right hzs_sq
          · change (1 : G)⁻¹ * zg = zg; simp
      · rintro ⟨s', hs'⟩
        have h : π (ι s') = 1 := rfl
        rw [← hs']; exact h
  · -- (3) Untwisted splitting when zg = 1
    intro _ _ hzg1
    let K := diagZ2 zs zg hzs_c hzg_c hzs_sq hzg_sq
    let ZS := z2Sub zs hzs_c hzs_sq
    let rawF : S × G →* (S ⧸ ZS) × G :=
      ((QuotientGroup.mk' ZS).comp (MonoidHom.fst S G)).prod (MonoidHom.snd S G)
    have hker : K ≤ rawF.ker := by
      rintro p (h | h)
      · rw [h]; exact map_one rawF
      · rw [h]
        apply Prod.ext
        · exact (qg_eq_one_iff ZS zs).mpr (Or.inr rfl)
        · exact hzg1
    let F : (S × G) ⧸ K →* (S ⧸ ZS) × G := QuotientGroup.lift K rawF hker
    refine ⟨MulEquiv.ofBijective F ⟨?_, ?_⟩⟩
    · rw [injective_iff_map_eq_one]
      intro q hq
      obtain ⟨⟨s, g⟩, rfl⟩ := QuotientGroup.mk_surjective q
      have hs : s ∈ ZS := (qg_eq_one_iff ZS s).mp (congrArg Prod.fst hq)
      have hg : g = 1 := congrArg Prod.snd hq
      rw [hg]
      apply (qg_eq_one_iff K (s, 1)).mpr
      rcases hs with hs1 | hs2
      · rw [hs1]; exact Or.inl rfl
      · rw [hs2]; exact Or.inr (Prod.ext rfl hzg1.symm)
    · rintro ⟨qs, g⟩
      obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective qs
      exact ⟨QuotientGroup.mk (s, g), rfl⟩
