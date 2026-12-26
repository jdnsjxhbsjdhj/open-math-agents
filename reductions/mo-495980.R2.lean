import OMAStatements.S_mo_495980

-- Credit: @bigdegenenergy
open Filter OMA.S_mo_495980
open scoped Topology BigOperators

namespace OMA.R_mo_495980_R2

/-- Finite elimination. Evaluating a row on the unit tables gives its 288
Eisenstein coefficients. The two normalizing rows are the winds at 0 and 1/3.
Each comparison is a linear form, separated from zero on the indicated balls.

For the finite calculation one can choose, in each CRT class, the first
coprime (c,d) in nonnegative max-norm order (breaking ties lexicographically),
and choose a by inversion modulo c, with b = (a*d-1)/c. For c=0 take the
identity. Row elimination over ℚ(ω) gives ranks 240, 282, 284, 286 on adding
Manin, T₂, U₃ and U₇ rows respectively, then 288 with the two normalizations.
The two coefficients in every comparison are integral Eisenstein pairs.
For instance the comparison at k=0 gives (-4,-1) and (-2,-2);
at k=-5 it gives (0,-1) and (0,0). -/
def H1 : Prop :=
  ∀ k : ℤ, -9 ≤ k → k < 16 → ∃ A B : EisensteinPair,
    (∀ u v : ℂ, ‖u - (90 - 182 * Complex.I) / 1000‖ < 1 / 1000 →
      ‖v - (113 + 169 * Complex.I) / 1000‖ < 1 / 1000 →
      valueE A * u + valueE B * v ≠ 0) ∧
    ∀ X : Fin 288 → ℂ,
    let L := fun (f : Array EisensteinPair → EisensteinPair) =>
      ∑ i : Fin 288, valueE (f (Array.ofFn fun j : Fin 288 =>
        if j = i then (1, 0) else zeroE)) * X i
    let W := fun r => L (fun tab => wind tab r)
    (∀ a b c d : ℤ, a*d-b*c=1 →
      let g := (a,b,c,d)
      let i := cosetIndex g
      let S := fun c d => L (fun tab => symbol tab c d)
      S c d + S d (-c) = 0 ∧
      S c d + S d (-c-d) + S (-c-d) c = 0 ∧
      (heckeTwoRows.contains i = true → L (fun tab => heckeSum tab 2 g) = 0) ∧
      ((i = 0 ∨ i = 252) → L (fun tab => heckeSum tab 3 g) = 0 ∧
        L (fun tab => heckeSum tab 7 g) = valueE (1,3) * S c d)) →
    W ((7:ℚ)^k * cusp) - W 0 = valueE A * W 0 + valueE B * W (1/3)

/-- The radial limits agree with the winding sums of the analytic symbols.
The two parabolic invariances are for the values themselves, not for all of
Γ₁(189); the latter would incorrectly annihilate the undilated comparison. -/
def H2 : Prop :=
  ∃ (P : ℚ → ℂ) (X : Fin 288 → ℂ),
    let L := fun (f : Array EisensteinPair → EisensteinPair) =>
      ∑ i : Fin 288, valueE (f (Array.ofFn fun j : Fin 288 =>
        if j = i then (1, 0) else zeroE)) * X i
    boundary P ∧ invariant P ∧ (∀ r, P r = L (fun tab => wind tab r)) ∧
    ∀ a b c d : ℤ, a*d-b*c=1 →
      let g := (a,b,c,d)
      let i := cosetIndex g
      let S := fun c d => L (fun tab => symbol tab c d)
      S c d + S d (-c) = 0 ∧
      S c d + S d (-c-d) + S (-c-d) c = 0 ∧
      (heckeTwoRows.contains i = true → L (fun tab => heckeSum tab 2 g) = 0) ∧
      ((i = 0 ∨ i = 252) → L (fun tab => heckeSum tab 3 g) = 0 ∧
        L (fun tab => heckeSum tab 7 g) = valueE (1,3) * S c d)

/-- Analytic enclosures of just the two basic radial limits. -/
def H3 : Prop :=
  ∃ u v : ℂ,
    Tendsto (radial 7 4 0) (𝓝[>] (0:ℝ)) (𝓝 u) ∧
    Tendsto (radial 7 4 (1/3)) (𝓝[>] (0:ℝ)) (𝓝 v) ∧
    ‖u - (90 - 182 * Complex.I) / 1000‖ < 1 / 1000 ∧
    ‖v - (113 + 169 * Complex.I) / 1000‖ < 1 / 1000

lemma positive_cycle {P : ℚ → ℂ} (h : invariant P) :
    Function.Periodic (fun n : ℕ => P ((7:ℚ)^n * cusp)) 16 := by
  intro n
  change P ((7:ℚ)^(n+16) * cusp) = P ((7:ℚ)^n * cusp)
  let m : ℤ := (7:ℤ)^n * 703 * 19548782688
  have he : (7:ℚ)^(n+16) * cusp = (7:ℚ)^n * cusp + (m:ℚ) := by
    unfold m cusp
    push_cast
    rw [pow_add]
    norm_num
    <;> ring
  rw [he]
  exact h.1 _ m

private lemma negative_cycle {P : ℚ → ℂ} (h : invariant P) :
    Function.Periodic (fun n : ℕ => P (cusp / (7:ℚ)^(n+1))) 9 := by
  intro n
  change P (cusp / (7:ℚ)^(n+9+1)) = P (cusp / (7:ℚ)^(n+1))
  let m : ℤ := 1700 * (7:ℤ)^n * 2126
  let r : ℚ := cusp / (7:ℚ)^(n+1)
  have hn : (7:ℚ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have he : 1 + 189 * (m:ℚ) * r = (7:ℚ)^9 := by
    unfold m r cusp
    push_cast
    rw [pow_succ]
    field_simp
    <;> ring
  rw [show n+9+1 = (n+1)+9 by omega, pow_add, ← div_div, ← he]
  exact h.2 r m (he.symm ▸ pow_ne_zero _ (by norm_num))

private lemma all_comparisons {P : ℚ → ℂ} (hp : invariant P)
    (hb : ∀ k : ℤ, -9 ≤ k → k < 16 → P ((7:ℚ)^k * cusp) ≠ P 0) :
    ∀ k : ℤ, P ((7:ℚ)^k * cusp) ≠ P 0 := by
  intro k
  cases k with
  | ofNat n =>
    have hn : n % 16 < 16 := Nat.mod_lt _ (by decide)
    have h := hb (↑(n % 16) : ℤ) (by omega) (by omega)
    change P ((7:ℚ)^(n:ℤ) * cusp) ≠ P 0
    rw [zpow_natCast] at h ⊢
    rw [← (positive_cycle hp).map_mod_nat n]
    exact h
  | negSucc n =>
    have hn : n % 9 < 9 := Nat.mod_lt _ (by decide)
    have h := hb (Int.negSucc (n % 9)) (by omega) (by omega)
    simp only [zpow_negSucc, ← div_eq_inv_mul] at h ⊢
    rw [← (negative_cycle hp).map_mod_nat n]
    exact h

/-- The parabolic cycles propagate the finite comparisons, and the oldform
normalization divides their differences by a nonzero power of seven. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_495980.main := by
  intro h₁ h₂ h₃
  obtain ⟨P, X, hlim, hpar, hwind, hrows⟩ := h₂
  obtain ⟨u, v, hu, hv, hub, hvb⟩ := h₃
  have eu : P 0 = u := tendsto_nhds_unique (hlim 0) hu
  have ev : P (1/3) = v := tendsto_nhds_unique (hlim (1/3)) hv
  have hb : ∀ k : ℤ, -9 ≤ k → k < 16 → P ((7:ℚ)^k * cusp) ≠ P 0 := by
    intro k hk hl
    obtain ⟨A, B, havoid, hform⟩ := h₁ k hk hl
    have e := hform X hrows
    dsimp only at e hwind
    simp only [← hwind] at e
    rw [eu, ev] at e
    apply sub_ne_zero.mp
    rw [eu, e]
    exact havoid u v hub hvb
  have hne := all_comparisons hpar hb
  refine ⟨7, 4, 39313, -703, 95067, -1700, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · decide
  · decide
  · unfold inGammaOne
    decide
  · decide
  · intro k
    have hr : ((-703:ℤ):ℚ) / ((-1700:ℤ):ℚ) = cusp := by norm_num [cusp]
    simp only [hr]
    refine ⟨(P ((7:ℚ)^k * cusp) - P 0) / (7:ℂ)^k, ?_, ?_⟩
    · exact div_ne_zero (sub_ne_zero.mpr (hne k)) (zpow_ne_zero _ (by norm_num))
    · exact ((hlim _).sub (hlim 0)).div_const _

end OMA.R_mo_495980_R2
