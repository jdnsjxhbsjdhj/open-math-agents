import OMAStatements.S_mo_504306
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_504306

namespace OMA.R_mo_504306_R2

-- Uniform occupancy in windows whose first point satisfies a small-ordinate bound.
def H1 : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ ∀ D : ℕ, ∃ H : ℕ,
    ∀ A B c : ℤ, H ≤ max A.natAbs B.natAbs →
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
      (∀ p : ℕ, p.Prime → ((p : ℤ) ^ 4 ∣ A) → ¬ ((p : ℤ) ^ 6 ∣ B)) →
      ∀ (t : Fin (k + 1) ↪o Fin D) (y : Fin (k + 1) → ℤ),
        (∀ i, 0 ≤ y i ∧
          y i ^ 2 = (c + (t i).val) ^ 3 + A * (c + (t i).val) + B) →
        let x : ℤ := c + (t 0).val
        let R : ℤ := 3 * |x| + D
        let K : ℤ := |3 * x ^ 2 + A| + R * D
        (y 0 ≤ 2 * R * (D : ℤ) ^ 3 ∨ y 0 ^ 3 ≤ 2 * K ^ 2 * (D : ℤ) ^ 3) → False

-- Large ordinates make the integer collinearity determinants vanish.
def H2 : Prop :=
  ∀ (D : ℕ) (A B c : ℤ) (t : Fin 4 ↪o Fin D) (y : Fin 4 → ℤ),
    (∀ i, 0 ≤ y i ∧
      y i ^ 2 = (c + (t i).val) ^ 3 + A * (c + (t i).val) + B) →
    let x : ℤ := c + (t 0).val
    let R : ℤ := 3 * |x| + D
    let K : ℤ := |3 * x ^ 2 + A| + R * D
    2 * R * (D : ℤ) ^ 3 < y 0 → 2 * K ^ 2 * (D : ℤ) ^ 3 < y 0 ^ 3 → False

private theorem quotient_eq_of_close {x z W : ℤ} (hW : 0 < W)
    (hpar : x / W % 2 = z / W % 2) (hclose : (x - z).natAbs < W.toNat) :
    x / W = z / W := by
  have hx := Int.ediv_mul_add_emod x W
  have hz := Int.ediv_mul_add_emod z W
  have hxr := Int.emod_nonneg x hW.ne'
  have hzr := Int.emod_nonneg z hW.ne'
  have hxr' := Int.emod_lt_of_pos x hW
  have hzr' := Int.emod_lt_of_pos z hW
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hgap : x / W + 2 ≤ z / W := by omega
    have hm := mul_le_mul_of_nonneg_right hgap hW.le
    rw [add_mul] at hm
    omega
  · have hgap : z / W + 2 ≤ x / W := by omega
    have hm := mul_le_mul_of_nonneg_right hgap hW.le
    rw [add_mul] at hm
    omega

private theorem same_sign_eq {y z : ℤ} (hs : (0 ≤ y ↔ 0 ≤ z))
    (he : y ^ 2 = z ^ 2) : y = z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact h
  · omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_504306.main := by
  classical
  intro hlocal htail
  obtain ⟨k, hk, hlocal⟩ := hlocal
  let Colors := Bool × Fin 2 × Fin k
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  refine ⟨Fintype.card Colors, Fintype.card_pos, ?_⟩
  intro D
  by_cases hD : D = 0
  · subst D
    exact ⟨0, fun A B _ _ _ => ⟨fun _ => Fintype.equivFin Colors (false, 0, ⟨0, by omega⟩), by simp⟩⟩
  obtain ⟨H, hH⟩ := hlocal D
  refine ⟨H, ?_⟩
  intro A B hheight hdisc hmin
  let W : ℤ := D
  have hW : 0 < W := by dsimp [W]; omega
  let block (q : ℤ) : Finset (Fin D) :=
    Finset.univ.filter (fun t : Fin D => ∃ y : ℤ, 0 ≤ y ∧
      y ^ 2 = (q * W + t.val) ^ 3 + A * (q * W + t.val) + B)
  have mem_block (q : ℤ) (t : Fin D) : t ∈ block q ↔
      ∃ y : ℤ, 0 ≤ y ∧ y ^ 2 = (q * W + (t.val : ℤ)) ^ 3 + A * (q * W + t.val) + B := by
    simp [block]
  have bound (q : ℤ) : (block q).card ≤ k := by
    by_contra! hcard
    obtain ⟨s, hsub, hs⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ (block q).card by omega)
    let t := s.orderEmbOfFin hs
    have hy (i : Fin (k + 1)) := (mem_block _ _).1 (hsub (s.orderEmbOfFin_mem hs i))
    choose y hy using hy
    let x : ℤ := q * W + (t 0).val
    let R : ℤ := 3 * |x| + W
    let K : ℤ := |3 * x ^ 2 + A| + R * W
    by_cases hlo : y 0 ≤ 2 * R * W ^ 3 ∨ y 0 ^ 3 ≤ 2 * K ^ 2 * W ^ 3
    · exact hH A B (q * W) hheight hdisc hmin t y hy hlo
    · push_neg at hlo
      let e := Fin.castLEOrderEmb (show 4 ≤ k + 1 by omega)
      exact htail D A B (q * W) (e.trans t) (fun i => y (e i))
        (fun i => hy (e i)) hlo.1 hlo.2
  let index (q : ℤ) (t : block q) : Fin k :=
    Fin.castLE (bound q) ((block q).equivFin t)
  have index_inj (q : ℤ) : Function.Injective (index q) := by
    intro s t he
    apply (block q).equivFin.injective
    apply Fin.ext
    exact congrArg (fun i : Fin k => i.val) he
  let rem (x : ℤ) : Fin D := ⟨(x % W).toNat, by
    have hn := Int.emod_nonneg x hW.ne'
    have hl := Int.emod_lt_of_pos x hW
    change (x % W).toNat < W.toNat
    omega⟩
  have rem_val (x : ℤ) : ((rem x).val : ℤ) = x % W :=
    Int.toNat_of_nonneg (Int.emod_nonneg x hW.ne')
  let pointRem (P : IntegralPoints A B) : block (P.val.1 / W) :=
    ⟨rem P.val.1, by
      apply (mem_block _ _).2
      rw [rem_val, Int.ediv_mul_add_emod]
      have hp : P.val.2 ^ 2 = P.val.1 ^ 3 + A * P.val.1 + B := P.property
      by_cases hy : 0 ≤ P.val.2
      · exact ⟨_, hy, hp⟩
      · exact ⟨-P.val.2, by omega, by simpa using hp⟩⟩
  let parity (x : ℤ) : Fin 2 := ⟨(x / W % 2).toNat, by omega⟩
  have parity_val (x : ℤ) : ((parity x).val : ℤ) = x / W % 2 :=
    Int.toNat_of_nonneg (by omega)
  let color (P : IntegralPoints A B) : Colors :=
    (decide (0 ≤ P.val.2), parity P.val.1, index (P.val.1 / W) (pointRem P))
  refine ⟨fun P => Fintype.equivFin Colors (color P), ?_⟩
  intro P Q hne hcolor
  have hc := (Fintype.equivFin Colors).injective hcolor
  by_contra hgap
  have hpar : parity P.val.1 = parity Q.val.1 :=
    congrArg (fun c : Colors => c.2.1) hc
  have hpar' := congrArg (fun t : Fin 2 => (t.val : ℤ)) hpar
  rw [parity_val, parity_val] at hpar'
  have hb := quotient_eq_of_close hW hpar' (show _ < W.toNat by
    dsimp [W]; omega)
  have hi : index (P.val.1 / W) (pointRem P) = index (Q.val.1 / W) (pointRem Q) :=
    congrArg (fun c : Colors => c.2.2) hc
  have rem_eq {p q : ℤ} (s : block p) (t : block q) (he : p = q)
      (hi : index p s = index q t) : s.val = t.val := by
    subst q
    exact congrArg Subtype.val (index_inj p hi)
  have hr : rem P.val.1 = rem Q.val.1 := rem_eq (pointRem P) (pointRem Q) hb hi
  have hv := congrArg (fun t : Fin D => (t.val : ℤ)) hr
  rw [rem_val, rem_val] at hv
  have hx : P.val.1 = Q.val.1 := by
    rw [← Int.ediv_mul_add_emod P.val.1 W, ← Int.ediv_mul_add_emod Q.val.1 W, hb, hv]
  have hy : P.val.2 = Q.val.2 := by
    apply same_sign_eq
    · have hs : decide (0 ≤ P.val.2) = decide (0 ≤ Q.val.2) :=
        congrArg (fun c : Colors => c.1) hc
      simpa only [decide_eq_decide] using hs
    · have hp : P.val.2 ^ 2 = _ := P.property
      have hq : Q.val.2 ^ 2 = _ := Q.property
      rw [hp, hq, hx]
  exact hne (Subtype.ext (Prod.ext hx hy))

end OMA.R_mo_504306_R2
