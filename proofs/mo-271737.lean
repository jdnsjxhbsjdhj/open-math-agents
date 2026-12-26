import OMAStatements.S_mo_271737
import Mathlib

open OMA.S_mo_271737
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_271737.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ P U L _ hinf hsup
    let φ : L →* (P ⧸ U) := (QuotientGroup.mk' U).comp L.subtype
    have hinj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro l hl
      have hlu : (l : P) ∈ U := (QuotientGroup.eq_one_iff (l : P)).mp hl
      have hmem : (l : P) ∈ L ⊓ U := ⟨l.2, hlu⟩
      rw [hinf] at hmem
      exact Subtype.ext (Subgroup.mem_bot.mp hmem)
    have hsurj : Function.Surjective φ := by
      intro q
      obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective U q
      have hp : p ∈ (L : Set P) * (U : Set P) := by
        have hmem : p ∈ L ⊔ U := by rw [hsup]; trivial
        rwa [Subgroup.mem_sup_of_normal_right] at hmem
      obtain ⟨l, hl, u, hu, rfl⟩ := hp
      refine ⟨⟨l, hl⟩, ?_⟩
      change QuotientGroup.mk' U l = QuotientGroup.mk' U (l * u)
      have hu1 : QuotientGroup.mk' U u = 1 := (QuotientGroup.eq_one_iff u).mpr hu
      rw [map_mul, hu1, mul_one]
    exact ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩
  · intro G _ P U _ x0 y0
    dsimp only
    let C : Set G := {x | ∃ g : G, g * x0 * g⁻¹ = x}
    let C₁ : Set (P ⧸ U) := {y | ∃ q : P ⧸ U, q * y0 * q⁻¹ = y}
    have hinv : ∀ (p : P) (x : lusztigFiber P U C C₁),
        p * x.1 * p⁻¹ ∈ lusztigFiber P U C C₁ ∧
        QuotientGroup.mk' U (p * x.1 * p⁻¹) =
          QuotientGroup.mk' U p * (f2 P U C C₁ x).1 * (QuotientGroup.mk' U p)⁻¹ := by
      intro p ⟨x, ⟨g, hg⟩, ⟨q, hq⟩⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · refine ⟨(p : G) * g, ?_⟩
        change ((p : G) * g) * x0 * ((p : G) * g)⁻¹ = (p : G) * (x : G) * (p : G)⁻¹
        rw [← hg]; group
      · refine ⟨QuotientGroup.mk' U p * q, ?_⟩
        rw [map_mul, map_mul, map_inv, ← hq]; group
      · rw [map_mul, map_mul, map_inv]; rfl
    refine ⟨hinv, fun ⟨x, hx⟩ => ?_⟩
    have htrans : ∀ y1 y2 : C₁, ∃ p : P,
        QuotientGroup.mk' U p * y1.1 * (QuotientGroup.mk' U p)⁻¹ = y2.1 := by
      rintro ⟨y1, q1, hq1⟩ ⟨y2, q2, hq2⟩
      obtain ⟨p, hp⟩ := QuotientGroup.mk'_surjective U (q2 * q1⁻¹)
      refine ⟨p, ?_⟩
      dsimp only
      rw [hp, ← hq1, ← hq2]; group
    refine ⟨?_, ?_⟩
    · intro y
      obtain ⟨p, hp⟩ := htrans (f2 P U C C₁ ⟨x, hx⟩) y
      refine ⟨⟨p * x * p⁻¹, (hinv p ⟨x, hx⟩).1⟩, Subtype.ext ?_⟩
      rw [show (f2 P U C C₁ ⟨p * x * p⁻¹, (hinv p ⟨x, hx⟩).1⟩).1 =
        QuotientGroup.mk' U (p * x * p⁻¹) from rfl, (hinv p ⟨x, hx⟩).2, hp]
    · intro y1 y2
      obtain ⟨p, hp⟩ := htrans y1 y2
      have hpinv : QuotientGroup.mk' U p⁻¹ * y2.1 * (QuotientGroup.mk' U p⁻¹)⁻¹ = y1.1 := by
        rw [map_inv, ← hp]; group
      exact ⟨{
        toFun := fun ⟨x1, hx1⟩ =>
          ⟨⟨p * x1.1 * p⁻¹, (hinv p x1).1⟩, Subtype.ext (by
            have h1 := (hinv p x1).2
            rw [hx1] at h1
            exact h1.trans hp)⟩
        invFun := fun ⟨x2, hx2⟩ =>
          ⟨⟨p⁻¹ * x2.1 * (p⁻¹)⁻¹, (hinv p⁻¹ x2).1⟩, Subtype.ext (by
            have h2 := (hinv p⁻¹ x2).2
            rw [hx2] at h2
            exact h2.trans hpinv)⟩
        left_inv := fun ⟨x1, _⟩ => by
          apply Subtype.ext; apply Subtype.ext; group
        right_inv := fun ⟨x2, _⟩ => by
          apply Subtype.ext; apply Subtype.ext; group
      }⟩
  · intro G _ Ptilde U Utilde _ _ hle
    exact ⟨QuotientGroup.quotientQuotientEquivQuotient U Utilde hle⟩
  · intro G _ P U _ x p hp
    rw [Subgroup.mem_centralizer_iff] at hp ⊢
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rw [← map_mul, hp x rfl, map_mul]
