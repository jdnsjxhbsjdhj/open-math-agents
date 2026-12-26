import OMAStatements.S_mo_332837

/-!
Source: https://mathoverflow.net/questions/332837
Credit: @Kay0k1

Algebraic core of the second Chern class presentation via the dilogarithm
five-term relation and its group-averaging (elliptic/Tate-curve) deformation.

Over any field F and additive commutative group A:
1. Mobius (GL_2(F)) invariance of the cross-ratio cr(a, b, c, d).
2. Equivalence of the Bloch-Wigner five-term relation for D : F -> A
   (with inversion antisymmetry D(z^{-1}) = -D(z)) with the alternating
   5-point cross-ratio cocycle identity on (infty, 0, 1, x, y).
3. Elliptic/Tate-curve averaging stability: for any finite set S of GL_2(F)
   transformations (e.g. powers of q in the Tate curve F* / q^Z), summing a
   five-term cocycle over S preserves the five-point cocycle identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_332837.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ p q r s a b c d hdet ha hb hc hd had hbc
    unfold OMA.S_mo_332837.cr OMA.S_mo_332837.mob
    have hsub : ∀ u v : F, r * u + s ≠ 0 → r * v + s ≠ 0 →
        (p * u + q) / (r * u + s) - (p * v + q) / (r * v + s) =
          (p * s - q * r) * (u - v) / ((r * u + s) * (r * v + s)) := by
      intro u v hu hv
      rw [div_sub_div _ _ hu hv]
      ring
    rw [hsub a c ha hc, hsub b d hb hd, hsub a d ha hd, hsub b c hb hc]
    have had' : a - d ≠ 0 := sub_ne_zero.mpr had
    have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
    field_simp [hdet, ha, hb, hc, hd, had', hbc']
  · intro F A _ _ D hinv
    have hc1 : ∀ x : F, OMA.S_mo_332837.crInf 0 1 x = x := by
      intro x; unfold OMA.S_mo_332837.crInf; ring
    have hc2 : ∀ x y : F, x ≠ 0 → OMA.S_mo_332837.crInf 0 x y = y / x := by
      intro x y hx; unfold OMA.S_mo_332837.crInf; field_simp [hx]; ring
    have hc3 : ∀ x y : F, x ≠ 1 → y ≠ 1 →
        D (OMA.S_mo_332837.crInf 1 x y) = -D ((1 - x) / (1 - y)) := by
      intro x y hx hy
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      have heq : OMA.S_mo_332837.crInf 1 x y = ((1 - x) / (1 - y))⁻¹ := by
        unfold OMA.S_mo_332837.crInf
        rw [inv_div]
      rw [heq, hinv _ (div_ne_zero h1x h1y)]
    have hc4 : ∀ x y : F, x ≠ 0 → y ≠ 0 → x ≠ 1 → y ≠ 1 →
        D (OMA.S_mo_332837.cr 0 1 x y) = -D ((1 - x⁻¹) / (1 - y⁻¹)) := by
      intro x y hx hy hx1 hy1
      have h1x : 1 - x⁻¹ ≠ 0 := by
        intro h
        have : x⁻¹ = 1 := by exact eq_of_sub_eq_zero h |>.symm
        exact hx1 (by rw [← inv_inv x, this, inv_one])
      have h1y : 1 - y⁻¹ ≠ 0 := by
        intro h
        have : y⁻¹ = 1 := by exact eq_of_sub_eq_zero h |>.symm
        exact hy1 (by rw [← inv_inv y, this, inv_one])
      have heq : OMA.S_mo_332837.cr 0 1 x y = ((1 - x⁻¹) / (1 - y⁻¹))⁻¹ := by
        unfold OMA.S_mo_332837.cr
        rw [inv_div]
        field_simp [hx, hy, h1x, h1y]
        ring
      rw [heq, hinv _ (div_ne_zero h1x h1y)]
    constructor
    · intro hft x y hx hy hx1 hy1 hxy
      rw [hc1 x, hc1 y, hc2 x y hx, hc3 x y hx1 hy1, hc4 x y hx hy hx1 hy1]
      have h := hft x y hx hy hx1 hy1 hxy
      abel_nf at h ⊢
      exact h
    · intro hcoc x y hx hy hx1 hy1 hxy
      have h := hcoc x y hx hy hx1 hy1 hxy
      rw [hc1 x, hc1 y, hc2 x y hx, hc3 x y hx1 hy1, hc4 x y hx hy hx1 hy1] at h
      abel_nf at h ⊢
      exact h
  · intro F A ι _ _ S f D hcoc x y hx hy hx1 hy1 hxy
    dsimp only
    calc
      (∑ g ∈ S, D (OMA.S_mo_332837.crInf (f g 0) (f g 1) (f g x))) -
      (∑ g ∈ S, D (OMA.S_mo_332837.crInf (f g 0) (f g 1) (f g y))) +
      (∑ g ∈ S, D (OMA.S_mo_332837.crInf (f g 0) (f g x) (f g y))) -
      (∑ g ∈ S, D (OMA.S_mo_332837.crInf (f g 1) (f g x) (f g y))) +
      (∑ g ∈ S, D (OMA.S_mo_332837.cr (f g 0) (f g 1) (f g x) (f g y)))
        = ∑ g ∈ S, (D (OMA.S_mo_332837.crInf (f g 0) (f g 1) (f g x)) -
            D (OMA.S_mo_332837.crInf (f g 0) (f g 1) (f g y)) +
            D (OMA.S_mo_332837.crInf (f g 0) (f g x) (f g y)) -
            D (OMA.S_mo_332837.crInf (f g 1) (f g x) (f g y)) +
            D (OMA.S_mo_332837.cr (f g 0) (f g 1) (f g x) (f g y))) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
              ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      _ = ∑ _g ∈ S, (0 : A) := Finset.sum_congr rfl (fun g hg => hcoc g hg x y hx hy hx1 hy1 hxy)
      _ = 0 := Finset.sum_const_zero
