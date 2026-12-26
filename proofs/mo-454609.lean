import OMAStatements.S_mo_454609

open OMA.S_mo_454609

namespace OMA.P454609

theorem frob_dual (k : Type) [Field k] (p : ℕ) [CharP k p] (x : DualNumber k) :
    x ^ p = incl k ((red k x) ^ p) := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_pow]
    rfl
  · rw [TrivSqZeroExt.snd_pow]
    show p • x.fst ^ p.pred • x.snd = (0 : k)
    rw [nsmul_eq_mul, CharP.cast_eq_zero k p, zero_mul]

theorem twist_const (k : Type) [Field k] (p : ℕ) [CharP k p] (W : WeierstrassCurve (DualNumber k)) :
    frobTwist p W = (frobTwist p (W.map (red k))).map (incl k) := by
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
  · exact frob_dual k p W.a₁
  · exact frob_dual k p W.a₂
  · exact frob_dual k p W.a₃
  · exact frob_dual k p W.a₄
  · exact frob_dual k p W.a₆

theorem map_ofJ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j : R) :
    (WeierstrassCurve.ofJNe0Or1728 j).map f = WeierstrassCurve.ofJNe0Or1728 (f j) := by
  ext <;> simp [WeierstrassCurve.ofJNe0Or1728, WeierstrassCurve.map, map_ofNat]

theorem j_congr {R : Type} [CommRing R] (W1 W2 : WeierstrassCurve R) [h1 : W1.IsElliptic]
    [h2 : W2.IsElliptic] (h : W1 = W2) : W1.j = W2.j := by
  subst h
  rfl

theorem exists_j (k : Type) [Field k] : ∃ j : k, j ≠ 0 ∧ j - 1728 ≠ 0 := by
  by_cases h : (1 : k) - 1728 = 0
  · refine ⟨-1, neg_ne_zero.2 one_ne_zero, fun h2 => ?_⟩
    have h3 : (2 : k) = 0 := by linear_combination h - h2
    have h4 : (1 : k) = 0 := by linear_combination h + 864 * h3
    exact one_ne_zero h4
  · exact ⟨1, one_ne_zero, h⟩

theorem isUnit_of_red (k : Type) [Field k] (x : DualNumber k) (hx : red k x ≠ 0) : IsUnit x :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (isUnit_iff_ne_zero.2 hx)

theorem red_J (k : Type) [Field k] (j : k) : red k (incl k j + DualNumber.eps) = j := by
  show (incl k j + DualNumber.eps : DualNumber k).fst = j
  rw [TrivSqZeroExt.fst_add, DualNumber.fst_eps, add_zero]
  rfl

end OMA.P454609

open OMA.P454609

theorem OMA.solution : type_of% @OMA.S_mo_454609.main := by
  intro k _ p _ _
  refine ⟨frob_dual k p, twist_const k p, ?_⟩
  obtain ⟨j, hj0, hj1⟩ := exists_j k
  have hJ := red_J k j
  have hJ1 : red k (incl k j + DualNumber.eps - 1728) = j - 1728 := by
    rw [map_sub, map_ofNat, hJ]
  haveI f1 : Fact (IsUnit j) := ⟨isUnit_iff_ne_zero.2 hj0⟩
  haveI f2 : Fact (IsUnit (j - 1728)) := ⟨isUnit_iff_ne_zero.2 hj1⟩
  haveI f3 : Fact (IsUnit (incl k j + DualNumber.eps)) :=
    ⟨isUnit_of_red k _ (by rw [hJ]; exact hj0)⟩
  haveI f4 : Fact (IsUnit (incl k j + DualNumber.eps - 1728)) :=
    ⟨isUnit_of_red k _ (by rw [hJ1]; exact hj1)⟩
  have hred : (WeierstrassCurve.ofJNe0Or1728 (incl k j + DualNumber.eps)).map (red k) =
      WeierstrassCurve.ofJNe0Or1728 j := by
    rw [map_ofJ, hJ]
  refine ⟨WeierstrassCurve.ofJNe0Or1728 j, WeierstrassCurve.ofJNe0Or1728 (incl k j + DualNumber.eps),
    inferInstance, inferInstance, hred, ?_, ?_⟩
  · intro C hC
    have h1 := j_congr _ _ hC
    rw [WeierstrassCurve.variableChange_j, WeierstrassCurve.map_j, WeierstrassCurve.ofJNe0Or1728_j,
      WeierstrassCurve.ofJNe0Or1728_j] at h1
    have h2 := congrArg TrivSqZeroExt.snd h1
    rw [TrivSqZeroExt.snd_add, DualNumber.snd_eps] at h2
    have h3 : (incl k j).snd = 0 := rfl
    rw [h3, zero_add] at h2
    exact zero_ne_one h2
  · rw [twist_const k p, hred, twist_const k p (WeierstrassCurve.map _ _), WeierstrassCurve.map_map]
    congr 2
