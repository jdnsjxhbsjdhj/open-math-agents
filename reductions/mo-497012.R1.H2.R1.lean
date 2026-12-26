import OMAReductions.R_mo_497012_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_497012

namespace OMA.R_mo_497012_R1_H2_R1

private abbrev L := LaurentPolynomial ℤ

private def posPart (p : L) : L :=
  AddMonoidAlgebra.ofCoeff (p.coeff.filter fun n => 0 < n)

private theorem pos_zero : posPart 0 = 0 := by simp [posPart, Finsupp.filter_zero]

private theorem pos_add (p q : L) : posPart (p + q) = posPart p + posPart q := by
  simp only [posPart, AddMonoidAlgebra.coeff_add, Finsupp.filter_add,
    AddMonoidAlgebra.ofCoeff_add]

private theorem positive_part (f : L) :
    ∃ p : Polynomial ℤ, posPart f = LaurentPolynomial.T 1 * p.toLaurent := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p + q, by rw [pos_add, hp, hq, map_add, mul_add]⟩
  | C_mul_T n a =>
    by_cases hn : 0 < n
    · let m := (n - 1).toNat
      have hm : (m : ℤ) + 1 = n := by dsimp [m]; omega
      refine ⟨Polynomial.monomial m a, ?_⟩
      have hs : posPart (LaurentPolynomial.C a * LaurentPolynomial.T n) =
          LaurentPolynomial.C a * LaurentPolynomial.T n := by
        rw [← LaurentPolynomial.single_eq_C_mul_T]
        simp only [posPart, AddMonoidAlgebra.coeff_single, Finsupp.filter_single_of_pos _ hn]
        rfl
      rw [hs, Polynomial.toLaurent_C_mul_T, ← hm, add_comm (m : ℤ) 1,
        LaurentPolynomial.T_add]
      ring
    · refine ⟨0, ?_⟩
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      simp only [posPart, AddMonoidAlgebra.coeff_single, Finsupp.filter_single_of_neg _ hn,
        AddMonoidAlgebra.ofCoeff_zero, map_zero, mul_zero]

private theorem pos_sub_invert (p : L) (hp : LaurentPolynomial.invert p = -p) :
    posPart p - LaurentPolynomial.invert (posPart p) = p := by
  ext n
  have ha (i : ℤ) : p.coeff (-i) = - p.coeff i := by
    simpa using congrArg (fun q : L => q.coeff i) hp
  change (posPart p - LaurentPolynomial.invert (posPart p)).coeff n = p.coeff n
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, LaurentPolynomial.invert_apply,
    posPart, Finsupp.filter_apply]
  by_cases hn : 0 < n
  · rw [if_pos hn, if_neg (show ¬ 0 < -n by omega), sub_zero]
  · by_cases hm : 0 < -n
    · rw [if_neg hn, if_pos hm, ha n, sub_neg_eq_add, zero_add]
    · have hzero : n = 0 := by omega
      have hh := ha 0
      simp only [neg_zero] at hh
      have hp0 : p.coeff 0 = 0 := by omega
      simp [hzero, hp0]

private noncomputable def barMap {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) :
    (M.Group →₀ L) →+ (M.Group →₀ L) where
  toFun c := c.sum fun y p =>
    let w := Classical.choose (M.toCoxeterSystem.exists_isReduced y)
    (LaurentPolynomial.invert p) • barOfWord M w
  map_zero' := Finsupp.sum_zero_index
  map_add' c d := by
    apply Finsupp.sum_add_index'
    · intro y
      simp
    · intro y p q
      simp [add_smul]

private theorem bar_eval {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (c : M.Group →₀ L) (z : M.Group) :
    (barMap M c) z =
      ∑ y ∈ c.support, LaurentPolynomial.invert (c y) *
        barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced y)) z := by
  simp only [barMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

private theorem bar_normalization {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (x : M.Group) (hx : IsDominant M x)
    (tri : ∀ y, IsDominant M y ∧ (y = x ∨ bruhatLE M y x) →
      let B := barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced y))
      B y = 1 ∧ ∀ z, B z ≠ 0 →
        (IsDominant M z ∧ (z = x ∨ bruhatLE M z x)) ∧
          (z = y ∨ M.toCoxeterSystem.length z < M.toCoxeterSystem.length y))
    (invol : ∀ c : M.Group →₀ L, (∀ y, c y ≠ 0 → IsDominant M y) →
      barMap M (barMap M c) = c) :
    ∃ c : M.Group →₀ L, IsCanonical M x c := by
  classical
  let len := M.toCoxeterSystem.length
  let good := fun y : M.Group => IsDominant M y ∧ (y = x ∨ bruhatLE M y x)
  have hbar (c : M.Group →₀ L) (hc : ∀ y, c y ≠ 0 → good y) (z : M.Group)
      (hz : ¬ good z) : (barMap M c) z = 0 := by
    rw [bar_eval]
    apply Finset.sum_eq_zero
    intro y hy
    have hb := (tri y (hc y (Finsupp.mem_support_iff.mp hy))).2 z
    have hbz : barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced y)) z = 0 :=
      not_not.mp (fun h => hz (hb h).1)
    rw [hbz, mul_zero]
  have htop (c : M.Group →₀ L) (hc : ∀ y, c y ≠ 0 → good y) (z : M.Group)
      (hz : ∀ y, c y ≠ 0 → len y ≤ len z) :
      (barMap M c) z = LaurentPolynomial.invert (c z) := by
    rw [bar_eval]
    have hoff (y : M.Group) (hy : y ∈ c.support) (hyn : y ≠ z) :
        LaurentPolynomial.invert (c y) *
          barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced y)) z = 0 := by
      have hcy := Finsupp.mem_support_iff.mp hy
      have ht := (tri y (hc y hcy)).2 z
      have hbz : barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced y)) z = 0 := by
        by_contra hn
        rcases (ht hn).2 with he | hl
        · exact hyn he.symm
        · exact (not_lt_of_ge (hz y hcy)) hl
      rw [hbz, mul_zero]
    by_cases hcz : c z = 0
    · rw [hcz, map_zero]
      exact Finset.sum_eq_zero (fun y hy =>
        hoff y hy (fun h => Finsupp.mem_support_iff.mp hy (h ▸ hcz)))
    · rw [Finset.sum_eq_single_of_mem z (Finsupp.mem_support_iff.mpr hcz)]
      · rw [(tri z (hc z hcz)).1, mul_one]
      · exact hoff
  have fix (n : ℕ) (c : M.Group →₀ L) (hn : n ≤ len x) (hcx : c x = 1)
      (hc : ∀ y, c y ≠ 0 → good y)
      (hpos : ∀ y, y ≠ x → ∃ p : Polynomial ℤ, c y = LaurentPolynomial.T 1 * p.toLaurent)
      (herr : ∀ y, (barMap M c - c) y ≠ 0 → len y < n) :
      ∃ f : M.Group →₀ L, IsCanonical M x f := by
    induction n generalizing c with
    | zero =>
      refine ⟨c, hcx, ?_, ?_⟩
      · intro y hy
        split
        · exact hpos y hy
        · rename_i hnot
          by_contra hcy
          obtain ⟨hdom, he | hb⟩ := hc y hcy
          · exact hy he
          · exact hnot ⟨hdom, hb⟩
      · change c = barMap M c
        symm
        apply sub_eq_zero.mp
        apply Finsupp.ext
        intro y
        change (barMap M c - c) y = 0
        by_contra hh
        exact Nat.not_lt_zero _ (herr y hh)
    | succ n ih =>
      let err := barMap M c - c
      have herrGood (y : M.Group) (hy : err y ≠ 0) : good y := by
        by_contra hnot
        have hcz : c y = 0 := not_not.mp (fun h => hnot (hc y h))
        exact hy (by simp [err, hbar c hc y hnot, hcz])
      have herrInv : barMap M err = -err := by
        rw [show err = barMap M c - c from rfl, map_sub,
          invol c (fun y hy => (hc y hy).1), neg_sub]
      let q := (err.filter fun y => len y = n).mapRange posPart pos_zero
      have heval (y : M.Group) : q y = if len y = n then posPart (err y) else 0 := by
        by_cases h : len y = n <;> simp [q, Finsupp.mapRange_apply, h, pos_zero]
      have hq (y : M.Group) (hy : q y ≠ 0) : good y ∧ len y = n := by
        by_cases h : len y = n
        · refine ⟨herrGood y ?_, h⟩
          intro he
          exact hy (by simp [heval, h, he, pos_zero])
        · exact (hy (by simp [heval, h])).elim
      apply ih (c + q) (Nat.le_of_succ_le hn)
      · have hqx : q x = 0 := by
          rw [heval, if_neg]
          omega
        simp [hcx, hqx]
      · intro y hy
        by_contra hnot
        have hcz : c y = 0 := not_not.mp (fun h => hnot (hc y h))
        have hqz : q y = 0 := not_not.mp (fun h => hnot (hq y h).1)
        exact hy (by simp [hcz, hqz])
      · intro y hy
        obtain ⟨p, hp⟩ := hpos y hy
        by_cases he : len y = n
        · obtain ⟨t, ht⟩ := positive_part (err y)
          exact ⟨p + t, by simp [heval, hp, he, ht, map_add, mul_add]⟩
        · exact ⟨p, by simp [heval, hp, he]⟩
      · intro y hy
        by_contra hnot
        have hny : n ≤ len y := Nat.le_of_not_gt hnot
        have hbq := htop q (fun z hz => (hq z hz).1) y
          (fun z hz => (hq z hz).2.le.trans hny)
        have hcanc : err y + LaurentPolynomial.invert (q y) - q y = 0 := by
          by_cases he : len y = n
          · have hbe := htop err herrGood y (fun z hz => by
              have := herr z hz
              omega)
            have hanti : LaurentPolynomial.invert (err y) = -err y := by
              rw [← hbe, herrInv, Finsupp.neg_apply]
            rw [heval, if_pos he]
            have hh := pos_sub_invert (err y) hanti
            calc
              _ = (posPart (err y) - LaurentPolynomial.invert (posPart (err y))) +
                    LaurentPolynomial.invert (posPart (err y)) - posPart (err y) :=
                congrArg (fun a : L => a + LaurentPolynomial.invert (posPart (err y)) -
                  posPart (err y)) hh.symm
              _ = 0 := by abel
          · have hey : err y = 0 := by
              by_contra h
              have := herr y h
              omega
            simp [heval, he, hey]
        apply hy
        rw [map_add, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply, hbq]
        change (barMap M c) y + LaurentPolynomial.invert (q y) - (c y + q y) = 0
        have hh : err y = (barMap M c) y - c y := rfl
        rw [hh] at hcanc
        convert hcanc using 1 <;> abel
  let e : M.Group →₀ L := Finsupp.single x 1
  have hxe : good x := ⟨hx, Or.inl rfl⟩
  have hebar : barMap M e =
      barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced x)) := by
    simp [barMap, e, Finsupp.sum_single_index]
  refine fix (len x) e le_rfl (Finsupp.single_eq_same) ?_ ?_ ?_
  · intro y hy
    have he : y = x := by
      by_contra hn
      exact hy (Finsupp.single_eq_of_ne hn)
    exact he.symm ▸ hxe
  · intro y hy
    exact ⟨0, by simp [e, Finsupp.single_eq_of_ne hy]⟩
  · intro y hy
    have hb := tri x hxe
    have hne : y ≠ x := by
      intro he
      subst y
      exact hy (by simp [hebar, e, hb.1])
    have hby : barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced x)) y ≠ 0 := by
      simpa [hebar, e, Finsupp.single_eq_of_ne hne] using hy
    exact ((hb.2 y hby).2).resolve_left hne

def H1 : Prop :=
  ∀ (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1))),
    (∀ i j, M.M i j = d.exponent i j) →
    ∀ x y : M.Group, IsDominant M y ∧ (y = x ∨ bruhatLE M y x) →
      let B := barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced y))
      B y = 1 ∧ ∀ z, B z ≠ 0 →
        (IsDominant M z ∧ (z = x ∨ bruhatLE M z x)) ∧
          (z = y ∨ M.toCoxeterSystem.length z < M.toCoxeterSystem.length y)

def H2 : Prop :=
  ∀ (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1))),
    (∀ i j, M.M i j = d.exponent i j) →
    let B := fun c : M.Group →₀ LaurentPolynomial ℤ => c.sum fun y p =>
      (LaurentPolynomial.invert p) •
        barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced y))
    ∀ c : M.Group →₀ LaurentPolynomial ℤ, (∀ y, c y ≠ 0 → IsDominant M y) →
      B (B c) = c

theorem main : H1 → H2 → OMA.R_mo_497012_R1.H2 := by
  intro h1 h2 d M hm x hx
  exact bar_normalization M x hx (h1 d M hm x) (h2 d M hm)

end OMA.R_mo_497012_R1_H2_R1
