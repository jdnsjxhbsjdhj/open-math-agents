import OMAStatements.S_mo_450344

/-!
Source: https://mathoverflow.net/questions/450344
Credit: @Kay0k1

Algebraic reduction of cocycle rigidity on a transitive action. For a
prescribed homomorphism, a transfer exists exactly when its restriction
to a point stabilizer agrees up to one conjugation with the cocycle there.
The construction transports the conjugator along a choice of representatives.
This is pointwise, not a measurable extension theorem or full Zimmer rigidity.
-/

open OMA.S_mo_450344

theorem OMA.solution : type_of% @OMA.S_mo_450344.main := by
  intro G H X _ _ _ x ht a ha ρ
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b x, fun g hg => by rw [hb, hg]⟩
  rintro ⟨c,hc⟩
  choose t h using ht
  refine ⟨fun y => a (t y) x * c * (ρ (t y))⁻¹, ?_⟩
  intro g y
  let k := (t (g • y))⁻¹ * (g * t y)
  have hk : k • x = x := by
    dsimp [k]
    rw [mul_smul, mul_smul, h, inv_smul_eq_iff, h]
  have eq : t (g • y) * k = g * t y := mul_inv_cancel_left _ _
  have e := ha (t (g • y)) k x
  rw [eq, ha, h, hk, hc k hk] at e
  rw [eq_mul_inv_of_mul_eq e]
  dsimp [k]
  rw [map_mul, map_inv, map_mul]
  group
