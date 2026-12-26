import OMAStatements.S_mo_229245
import Mathlib

open scoped ComplexConjugate InnerProductSpace
open OMA.S_mo_229245

theorem OMA.solution : type_of% @OMA.S_mo_229245.main := by
  intro V _ _ _ J hJ hU K hre hsym s t hst
  have hN : conj s * s + conj t * t ≠ 0 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_add,
      Complex.ofReal_ne_zero]
    rcases hst with h | h
    · have := Complex.normSq_pos.2 h
      have := Complex.normSq_nonneg t
      linarith
    · have := Complex.normSq_pos.2 h
      have := Complex.normSq_nonneg s
      linarith
  have hsw : ∀ x y : V, ⟪x, J y⟫_ℂ = -⟪y, J x⟫_ℂ := by
    intro x y
    have h := hU (J x) y
    rw [hJ, inner_neg_left] at h
    rw [← h, neg_neg]
  have hlev : ∀ k w : V, ⟪J (gen J s t k), w⟫_ℂ = s * ⟪J k, w⟫_ℂ - t * ⟪k, w⟫_ℂ := by
    intro k w
    simp only [gen, map_add, LinearMap.map_smulₛₗ, hJ, inner_add_left, inner_smul_left,
      inner_neg_left, Complex.conj_conj]
    ring
  have horb : ∀ k w : V, ⟪gen J s t k, w⟫_ℂ = conj s * ⟪k, w⟫_ℂ + conj t * ⟪J k, w⟫_ℂ := by
    intro k w
    simp only [gen, inner_add_left, inner_smul_left]
  have hsymm0 : ∀ x y : V, ⟪x, y⟫_ℂ = 0 → ⟪y, x⟫_ℂ = 0 := fun x y h => inner_eq_zero_symm.1 h
  have hHJ : ∀ a ∈ OMA.S_mo_229245.harmonic J (K : Set V),
      J a ∈ OMA.S_mo_229245.harmonic J (K : Set V) := by
    intro a ha k hk
    obtain ⟨h1, h2⟩ := ha k hk
    refine ⟨?_, ?_⟩
    · rw [hsw, hsymm0 _ _ h2, neg_zero]
    · rw [hU, hsymm0 _ _ h1]
  have hHc : ∀ (c d : ℂ), ∀ a ∈ OMA.S_mo_229245.harmonic J (K : Set V),
      ∀ b ∈ OMA.S_mo_229245.harmonic J (K : Set V),
      c • a + d • b ∈ OMA.S_mo_229245.harmonic J (K : Set V) := by
    intro c d a ha b hb k hk
    obtain ⟨h1, h2⟩ := ha k hk
    obtain ⟨h3, h4⟩ := hb k hk
    simp [inner_add_right, inner_smul_right, h1, h2, h3, h4]
  have hgenH : ∀ a ∈ OMA.S_mo_229245.harmonic J (K : Set V),
      gen J s t a ∈ OMA.S_mo_229245.harmonic J (K : Set V) :=
    fun a ha => hHc s t a ha _ (hHJ a ha)
  have hO : ∀ o ∈ orbitTangent J (K : Set V) s t, o ∈ levelTangent J (K : Set V) s t := by
    intro o ho k hk
    unfold orbitTangent at ho
    induction ho using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      have e1 : ⟪J k, l⟫_ℂ = 0 := hsym k hk l hl
      have e2 : ⟪k, J l⟫_ℂ = 0 := hsymm0 _ _ (hsym l hl k hk)
      have e3 : ⟪l, k⟫_ℂ = ⟪k, l⟫_ℂ := by
        rw [← inner_conj_symm]
        exact Complex.conj_eq_iff_im.2 (hre k hk l hl)
      rw [hlev]
      simp only [gen, inner_add_right, inner_smul_right, e1, e2, hU, e3]
      ring
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have hOH : ∀ o ∈ orbitTangent J (K : Set V) s t, ∀ a ∈ OMA.S_mo_229245.harmonic J (K : Set V),
      ⟪o, a⟫_ℂ = 0 := by
    intro o ho a ha
    unfold orbitTangent at ho
    induction ho using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      rw [horb, (ha l hl).1, (ha l hl).2]
      simp
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hinv : ∀ a, conj s • gen J s t a + (-t) • J (gen J s t a)
      = (conj s * s + conj t * t) • a := by
    intro a
    simp only [gen, map_add, LinearMap.map_smulₛₗ, hJ]
    module
  refine ⟨hO, ?_, ?_⟩
  · intro a ha k hk
    rw [hlev, (hgenH a ha k hk).1, (hgenH a ha k hk).2]
    simp
  · intro w hw
    obtain ⟨o, ho, r, hr, rfl⟩ :=
      (orbitTangent J (K : Set V) s t).exists_add_mem_mem_orthogonal w
    have hrH : r ∈ OMA.S_mo_229245.harmonic J (K : Set V) := by
      intro k hk
      have h1 : ⟪gen J s t k, r⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).1 hr _ (Submodule.subset_span ⟨k, hk, rfl⟩)
      have h2 : ⟪J (gen J s t k), r⟫_ℂ = 0 := by
        have h3 := hw k hk
        rwa [inner_add_right, hO o ho k hk, zero_add] at h3
      rw [horb] at h1
      rw [hlev] at h2
      constructor
      · apply (mul_eq_zero.1 (?_ : (conj s * s + conj t * t) * _ = 0)).resolve_left hN
        linear_combination s * h1 - conj t * h2
      · apply (mul_eq_zero.1 (?_ : (conj s * s + conj t * t) * _ = 0)).resolve_left hN
        linear_combination t * h1 + conj s * h2
    have hNc : conj (conj s * s + conj t * t) = conj s * s + conj t * t := by
      simp only [map_add, map_mul, Complex.conj_conj]
      ring
    obtain ⟨N, hNdef⟩ : ∃ N, N = conj s * s + conj t * t := ⟨_, rfl⟩
    rw [← hNdef] at hN hNc
    refine ⟨(N⁻¹ * conj s) • r + (N⁻¹ * (-t)) • J r, ⟨hHc _ _ r hrH _ (hHJ r hrH), ?_⟩, ?_⟩
    · have : gen J s t ((N⁻¹ * conj s) • r + (N⁻¹ * (-t)) • J r) = r := by
        have : gen J s t ((N⁻¹ * conj s) • r + (N⁻¹ * (-t)) • J r)
            = (N⁻¹ * (conj s * s + conj t * t)) • r := by
          simp only [gen, map_add, LinearMap.map_smulₛₗ, hJ, map_mul, map_inv₀, hNc,
            Complex.conj_conj, map_neg]
          module
        rw [this, ← hNdef, inv_mul_cancel₀ hN, one_smul]
      rw [this, add_sub_cancel_right]
      exact ho
    · rintro b ⟨hb, hbo⟩
      have hd : r - gen J s t b ∈ orbitTangent J (K : Set V) s t := by
        have := Submodule.sub_mem _ hbo ho
        rwa [show o + r - gen J s t b - o = r - gen J s t b by abel] at this
      have hdH : r - gen J s t b ∈ OMA.S_mo_229245.harmonic J (K : Set V) := by
        have := hHc 1 (-1) r hrH _ (hgenH b hb)
        rwa [one_smul, neg_one_smul, ← sub_eq_add_neg] at this
      have h0 : r = gen J s t b := sub_eq_zero.1 (inner_self_eq_zero.1 (hOH _ hd _ hdH))
      rw [mul_smul, mul_smul, ← smul_add, h0, hinv, ← hNdef, smul_smul, inv_mul_cancel₀ hN,
        one_smul]
