import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @drdedge

namespace NodeDepth

open WeierstrassCurve
open scoped WithZero

section

variable {K : Type} [Field K]

private def vert (E : WeierstrassCurve K) (x y : K) : K :=
  2 * y + E.a₁ * x + E.a₃

private def horiz (E : WeierstrassCurve K) (x y : K) : K :=
  3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y

private structure Near (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K) (x y : K) : Prop where
  eqn : E.toAffine.Equation x y
  ix : v x ≤ 1
  iy : v y ≤ 1
  cy : v (vert E x y) < 1
  bx : v (horiz E x y) < 1

variable {v : Valuation K ℤᵐ⁰} {E : WeierstrassCurve K} {x y z w : K}

private lemma small_mul {a b : K} (ha : v a ≤ 1) (hb : v b < 1) : v (a * b) < 1 := by
  rw [v.map_mul]
  exact mul_lt_of_le_one_of_lt ha hb

-- The partial derivatives at two points control the cube of their difference in x.
private lemma close_x (P : Near v E x y) (Q : Near v E z w) : v (x - z) < 1 := by
  have he : (x - z) ^ 3 = (x - z) * (horiz E x y + horiz E z w) -
      (y - w) * (vert E x y + vert E z w) := by
    have hp := (Affine.equation_iff' ..).mp P.eqn
    have hq := (Affine.equation_iff' ..).mp Q.eqn
    unfold horiz vert
    linear_combination 2 * hp - 2 * hq
  have h : v ((x - z) ^ 3) < 1 := by
    rw [he]
    exact v.map_sub_lt (small_mul (v.map_sub_le P.ix Q.ix) (v.map_add_lt P.bx Q.bx))
      (small_mul (v.map_sub_le P.iy Q.iy) (v.map_add_lt P.cy Q.cy))
  rw [v.map_pow] at h
  exact lt_of_not_ge fun hge => h.not_ge (one_le_pow₀ hge)

private lemma node (P : Near v E x y) (ha : v E.a₁ ≤ 1) (hu : v E.c₄ = 1) :
    ¬ v (E.a₁ ^ 2 + 4 * (E.a₂ + 3 * x)) < 1 := by
  intro hb
  have he : E.c₄ = (E.a₁ ^ 2 + 4 * (E.a₂ + 3 * x)) ^ 2 -
      24 * (2 * horiz E x y + E.a₁ * vert E x y) := by
    simp only [c₄, b₂, b₄, horiz, vert]
    ring
  have h : v E.c₄ < 1 := by
    rw [he]
    apply v.map_sub_lt
    · rw [v.map_pow]
      exact pow_lt_one₀ zero_le hb (by decide : (2 : ℕ) ≠ 0)
    · have h24 : v (24 : K) ≤ 1 := ofNat_mem v.integer 24
      have h2 : v (2 : K) ≤ 1 := ofNat_mem v.integer 2
      exact small_mul h24 (v.map_add_lt (small_mul h2 P.bx) (small_mul ha P.cy))
  exact h.ne hu

-- Translating the chosen point to the origin makes the last coefficient zero.
private lemma translated (P : Near v E x y) :
    E.Δ = (⟨E.a₁, E.a₂ + 3 * x, vert E x y, horiz E x y, 0⟩ : WeierstrassCurve K).Δ := by
  let C : VariableChange K := ⟨1, x, 0, y⟩
  have hc : C • E = ⟨E.a₁, E.a₂ + 3 * x, vert E x y, horiz E x y, 0⟩ := by
    have h := (Affine.equation_iff' ..).mp P.eqn
    ext <;> simp only [C, variableChange_def, inv_one, one_pow, Units.val_one, vert, horiz]
    all_goals first | ring1 | linear_combination -h
  rw [← hc, variableChange_Δ]
  simp [C]

private def rest (a b c m : K) : K :=
  -(a ^ 2 + 4 * b) ^ 2 * (b - a * m - m ^ 2) - 8 * c * (2 * m + a) ^ 3 -
    27 * c ^ 2 + 9 * (a ^ 2 + 4 * b) * (2 * m + a) * c

private lemma delta_factor (a b c m : K) :
    (⟨a, b, c, m * c, 0⟩ : WeierstrassCurve K).Δ = c ^ 2 * rest a b c m := by
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, rest]
  ring

private lemma rest_bound {a b c m : K} (ha : a ∈ v.integer) (hb : b ∈ v.integer)
    (hc : c ∈ v.integer) (hm : m ∈ v.integer) : v (rest a b c m) ≤ 1 := by
  let O := v.integer
  have hd : a ^ 2 + 4 * b ∈ O := add_mem (O.pow_mem ha 2) (mul_mem (ofNat_mem O 4) hb)
  have ht : 2 * m + a ∈ O := add_mem (mul_mem (ofNat_mem O 2) hm) ha
  have hf : b - a * m - m ^ 2 ∈ O := sub_mem (sub_mem hb (mul_mem ha hm)) (O.pow_mem hm 2)
  change rest a b c m ∈ O
  unfold rest
  exact add_mem
    (sub_mem
      (sub_mem (mul_mem (neg_mem (O.pow_mem hd 2)) hf)
        (mul_mem (mul_mem (ofNat_mem O 8) hc) (O.pow_mem ht 3)))
      (mul_mem (ofNat_mem O 27) (O.pow_mem hc 2)))
    (mul_mem (mul_mem (mul_mem (ofNat_mem O 9) hd) ht) hc)

variable [DecidableEq K]

private lemma lower (P : Near v E x y) (ha : v E.a₁ ≤ 1) (hb : v E.a₂ ≤ 1)
    (hy : y ≠ E.toAffine.negY x y)
    (h2 : v (E.toAffine.addX x x (E.toAffine.slope x x y y)) ≤ 1) :
    v E.Δ ≤ v (vert E x y) := by
  let m := E.toAffine.slope x x y y
  have hm : v m ≤ 1 := by
    by_contra! h
    have hlt : v E.a₁ * v m < v m ^ 2 :=
      mul_lt_of_le_one_of_lt ha (lt_self_pow₀ h (by decide : 1 < (2 : ℕ)))
    have hsum : v (E.toAffine.addX x x m + x + x + E.a₂) ≤ 1 :=
      v.map_add_le (v.map_add_le (v.map_add_le h2 P.ix) P.ix) hb
    have he : m ^ 2 = E.toAffine.addX x x m + x + x + E.a₂ - E.a₁ * m := by
      unfold Affine.addX
      ring
    have hbad : v (m ^ 2) < v m ^ 2 := by
      rw [he]
      apply v.map_sub_lt (hsum.trans_lt (one_lt_pow₀ h (by decide : (2 : ℕ) ≠ 0)))
      rwa [v.map_mul]
    rw [v.map_pow] at hbad
    exact lt_irrefl _ hbad
  have hB : horiz E x y = m * vert E x y := by
    have hc : vert E x y = y - E.toAffine.negY x y := by
      unfold vert Affine.negY
      ring
    unfold m horiz
    rw [hc, Affine.slope_of_Y_ne rfl hy, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
  have hA : E.a₂ + 3 * x ∈ v.integer :=
    add_mem (show E.a₂ ∈ v.integer from hb)
      (mul_mem (ofNat_mem v.integer 3) (show x ∈ v.integer from P.ix))
  have hr := rest_bound (v := v) (a := E.a₁) (c := vert E x y) (m := m) ha hA P.cy.le hm
  rw [translated P, hB, delta_factor, v.map_mul, v.map_pow, pow_two]
  exact (mul_le_of_le_one_right zero_le hr).trans (mul_le_of_le_one_right zero_le P.cy.le)

-- For an ordinary node the two secants through P and ±Q cannot have both
-- the sum of their slopes plus a₁ and the difference of their slopes small.
private lemma separate (P : Near v E x y) (Q : Near v E z w)
    (ha : v E.a₁ ≤ 1) (hu : v E.c₄ = 1) (hx : x ≠ z)
    (hp : v (E.toAffine.addX x z (E.toAffine.slope x z y w) - x) < 1)
    (hq : v (E.toAffine.addX x z (E.toAffine.slope x z y (E.toAffine.negY z w)) - x) < 1) :
    v (vert E x y) ≠ v (vert E z w) := by
  intro heq
  let m := E.toAffine.slope x z y w
  let n := E.toAffine.slope x z y (E.toAffine.negY z w)
  have hm : m * (x - z) = y - w := by
    unfold m
    rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  have hn : n * (x - z) = y - E.toAffine.negY z w := by
    unfold n
    rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  simp only [Affine.negY] at hn
  have hc : (x - z) * (m + n + E.a₁) = vert E x y := by
    unfold vert
    linear_combination hm + hn
  have hd : (x - z) * (n - m) = vert E z w := by
    unfold vert
    linear_combination hn - hm
  have hv : v (m + n + E.a₁) = v (n - m) := by
    apply mul_left_cancel₀ (v.ne_zero_iff.mpr (sub_ne_zero.mpr hx))
    rw [← v.map_mul, ← v.map_mul, hc, hd, heq]
  have hprod : (n - m) * (m + n + E.a₁) =
      (E.toAffine.addX x z n - x) - (E.toAffine.addX x z m - x) := by
    unfold Affine.addX
    ring
  have hlt : v ((n - m) * (m + n + E.a₁)) < 1 := by
    rw [hprod]
    exact v.map_sub_lt hq hp
  rw [v.map_mul, hv] at hlt
  have hdiff : v (n - m) < 1 :=
    lt_of_not_ge fun hge => hlt.not_ge (one_le_mul_of_one_le_of_one_le hge hge)
  have htan : v (2 * m + E.a₁) < 1 := by
    rw [show 2 * m + E.a₁ = (m + n + E.a₁) - (n - m) by ring]
    exact v.map_sub_lt (hv.trans_lt hdiff) hdiff
  apply node P ha hu
  have hb : E.a₁ ^ 2 + 4 * (E.a₂ + 3 * x) =
      (2 * m + E.a₁) ^ 2 - 4 * ((E.toAffine.addX x z m - x) + (z - x)) := by
    unfold Affine.addX
    ring
  rw [hb]
  apply v.map_sub_lt
  · rw [v.map_pow]
    exact pow_lt_one₀ zero_le htan (by decide : (2 : ℕ) ≠ 0)
  · have h4 : v (4 : K) ≤ 1 := ofNat_mem v.integer 4
    exact small_mul h4 (v.map_add_lt hp (close_x Q P))

private lemma near_sum {l : ℕ} (T : ZMod l →+ E.toAffine.Point)
    (hall : ∀ i x y (h : E.toAffine.Nonsingular x y),
      T i = Affine.Point.some x y h → Near v E x y)
    {i j : ZMod l} {p : E.toAffine.Nonsingular x y} {q : E.toAffine.Nonsingular z w}
    (hp : T i = Affine.Point.some x y p) (hq : T j = Affine.Point.some z w q)
    (hne : ¬ (x = z ∧ y = E.toAffine.negY z w)) :
    Near v E (E.toAffine.addX x z (E.toAffine.slope x z y w))
      (E.toAffine.addY x z y (E.toAffine.slope x z y w)) := by
  apply hall (i + j) _ _ (Affine.nonsingular_add p q hne)
  rw [map_add, hp, hq, Affine.Point.add_some hne]

end

private lemma count_depths {N : ℕ} {d : ℤᵐ⁰} (hd : d ≠ 0) (hm : d < 1)
    (f : Fin N → ℤᵐ⁰) (hlo : ∀ i, d ≤ f i) (hhi : ∀ i, f i < 1)
    (hinj : Function.Injective f) : N ≤ (WithZero.log d).natAbs + 1 := by
  have hn (i : Fin N) : f i ≠ 0 := ((zero_lt_iff.mpr hd).trans_le (hlo i)).ne'
  have hd' : WithZero.log d ≤ 0 := by
    simpa only [WithZero.log_one] using (WithZero.log_le_log hd one_ne_zero).mpr hm.le
  have hi (i : Fin N) : WithZero.log (f i) ≤ 0 := by
    simpa only [WithZero.log_one] using (WithZero.log_le_log (hn i) one_ne_zero).mpr (hhi i).le
  have hsize (i : Fin N) : (WithZero.log (f i)).natAbs ≤ (WithZero.log d).natAbs := by
    have h := (WithZero.log_le_log hd (hn i)).mpr (hlo i)
    have a := Int.ofNat_natAbs_of_nonpos hd'
    have b := Int.ofNat_natAbs_of_nonpos (hi i)
    omega
  let code (i : Fin N) : Fin ((WithZero.log d).natAbs + 1) :=
    ⟨(WithZero.log (f i)).natAbs, Nat.lt_succ_of_le (hsize i)⟩
  have hc : Function.Injective code := by
    intro i j h
    have he : WithZero.log (f i) = WithZero.log (f j) :=
      (Int.natAbs_inj_of_nonpos_of_nonpos (hi i) (hi j)).mp (congrArg Fin.val h)
    apply hinj
    exact (WithZero.exp_log (hn i)).symm.trans ((congrArg WithZero.exp he).trans
      (WithZero.exp_log (hn j)))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code hc

/-- Bound a cyclic subgroup whose nonzero points all specialise to the node. -/
theorem depth (K : Type) [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K)
    (hl : ∀ x ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v x ≤ 1)
    (hd : E.Δ ≠ 0) (hm : v E.Δ < 1) (hu : v E.c₄ = 1)
    (l : ℕ) [Fact l.Prime] (h5 : 5 ≤ l)
    (T : ZMod l →+ E.toAffine.Point) (ht : Function.Injective T)
    (hs : ∀ i : ZMod l, i ≠ 0 → ∀ (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1 ∧ v (2 * y + E.a₁ * x + E.a₃) < 1 ∧
        v (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) < 1) :
    l ≤ 2 * (WithZero.log (v E.Δ)).natAbs + 3 := by
  have ha := hl E.a₁ (by simp)
  have hb := hl E.a₂ (by simp)
  have hall (i : ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y)
      (he : T i = Affine.Point.some x y h) : Near v E x y := by
    have hi : i ≠ 0 := by
      intro h0
      rw [h0, map_zero] at he
      exact Affine.Point.some_ne_zero h he.symm
    obtain ⟨hx, hy, hc, hb'⟩ := hs i hi x y h he
    exact ⟨h.1, hx, hy, hc, hb'⟩
  -- The first half of the nonzero residues contains no opposite pair.
  let N := (l - 1) / 2
  let z (i : Fin N) : ZMod l := ((i.val + 1 : ℕ) : ZMod l)
  have vz (i : Fin N) : (z i).val = i.val + 1 := by
    have hi := i.isLt
    unfold N at hi
    exact ZMod.val_natCast_of_lt (by omega)
  have inz : Function.Injective z := by
    intro i j he
    have h : (z i).val = (z j).val := congrArg ZMod.val he
    rw [vz, vz] at h
    exact Fin.ext (Nat.succ.inj h)
  have nsum (i j : Fin N) : z i + z j ≠ 0 := by
    have hi := i.isLt
    have hj := j.isLt
    unfold N at hi hj
    have hlt : i.val + 1 + (j.val + 1) < l := by omega
    intro he
    unfold z at he
    rw [← Nat.cast_add] at he
    have h := (ZMod.val_natCast_of_lt hlt).symm.trans
      ((congrArg (fun a : ZMod l => a.val) he).trans ZMod.val_zero)
    omega
  have points (i : Fin N) : ∃ (x y : K) (h : E.toAffine.Nonsingular x y),
      T (z i) = Affine.Point.some x y h := by
    cases he : T (z i) with
    | zero =>
      have h0 : z i = 0 := ht (he.trans (map_zero T).symm)
      exact (nsum i i (by rw [h0, add_zero])).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  choose x y h e using points
  have p (i : Fin N) := hall _ _ _ (h i) (e i)
  let f (i : Fin N) := v (vert E (x i) (y i))
  have hlo (i : Fin N) : v E.Δ ≤ f i := by
    have hy : y i ≠ E.toAffine.negY (x i) (y i) := by
      intro hy
      apply nsum i i
      apply ht
      rw [map_add, e i, Affine.Point.add_self_of_Y_eq hy, map_zero]
    have q := near_sum T hall (e i) (e i) (fun H => hy H.2)
    exact lower (p i) ha hb hy q.ix
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hx : x i ≠ x j := by
      intro he
      rcases (Affine.Point.X_eq_iff (h₁ := h i) (h₂ := h j)).mp he with hp | hn
      · apply hne
        apply inz
        exact ht ((e i).trans (hp.trans (e j).symm))
      · apply nsum i j
        apply ht
        rw [map_add, e i, e j, hn, neg_add_cancel, map_zero]
    have hn : E.toAffine.Nonsingular (x j) (E.toAffine.negY (x j) (y j)) :=
      (Affine.nonsingular_neg ..).mpr (h j)
    have en : T (-(z j)) = Affine.Point.some _ _ hn := by
      rw [map_neg, e j, Affine.Point.neg_some]
    have plus := near_sum T hall (e i) (e j) (fun H => hx H.1)
    have minus := near_sum T hall (e i) en (fun H => hx H.1)
    exact separate (p i) (p j) ha hu hx (close_x plus (p i)) (close_x minus (p i)) hij
  have hn := count_depths (v.ne_zero_iff.mpr hd) hm f hlo (fun i => (p i).cy) hinj
  unfold N at hn
  obtain ⟨k, hk⟩ := (Fact.out : l.Prime).odd_of_ne_two (by omega)
  omega

end NodeDepth

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 :=
  NodeDepth.depth
