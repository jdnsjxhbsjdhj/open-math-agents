import OMAStatements.S_mo_446061

theorem OMA.solution : type_of% @OMA.S_mo_446061.main := by
  intro R D T _ _ _ _ _ d br i p h hskew hjac hder hdi hpd hpi hip hph
  intro lam2 U2 lam3 A U3
  have hda : ∀ x y : T, d (br (i x) (i y)) = 0 := by
    intro x y; simp [hder, hdi]
  have hdh : ∀ a : D, d a = 0 → d (h a) = i (p a) - a := by
    intro a ha; rw [hip, ha, map_zero, add_zero]
  have hdb : ∀ (u : D), d u = 0 → ∀ z : T, d (br u (i z)) = 0 := by
    intro u hu z; rw [hder, hu, hdi, map_zero, map_zero, LinearMap.zero_apply, add_zero]
  have hdl : ∀ (u : D) (z : T), br (d u) (i z) = d (br u (i z)) := by
    intro u z; rw [hder, hdi, map_zero, add_zero]
  have K1 : ∀ x y z : T, p (br (i (p (br (i x) (i y)))) (i z)) = p (br (br (i x) (i y)) (i z)) := by
    intro x y z
    have e : i (p (br (i x) (i y))) = br (i x) (i y) + d (h (br (i x) (i y))) := by
      rw [hdh _ (hda x y)]; abel
    rw [e, map_add, LinearMap.add_apply, map_add, hdl, hpd, add_zero]
  have J2 : ∀ x y z : T, lam2 (lam2 x y) z + lam2 (lam2 y z) x + lam2 (lam2 z x) y = 0 := by
    intro x y z
    simp only [lam2]
    rw [K1, K1, K1, ← map_add, ← map_add, hjac, map_zero]
  have P4 : ∀ x y z : T, d (A x y z) = 0 := by
    intro x y z
    simp only [A, U2, lam2]
    simp only [map_add]
    rw [← hdl, ← hdl, ← hdl, hdh _ (hda x y), hdh _ (hda y z), hdh _ (hda z x),
      hdh _ (hdb _ (hdi _) _), hdh _ (hdb _ (hdi _) _), hdh _ (hdb _ (hdi _) _), K1, K1, K1]
    have hJ := hjac (i x) (i y) (i z)
    have hJ2 := congrArg (fun a => i (p a)) hJ
    simp only [map_add, map_zero] at hJ2
    simp only [map_sub, LinearMap.sub_apply]
    rw [← sub_eq_zero.mpr hJ2, ← sub_eq_zero.mpr hJ]
    abel
  have P5 : ∀ x y z : T, p (A x y z) = lam3 x y z := by
    intro x y z
    simp only [A, lam3, U2, map_add, hph, add_zero]
  refine ⟨?_, J2, ?_, P4, P5, ?_⟩
  · intro x y
    simp only [lam2]
    rw [hskew, map_neg]
  · intro x y
    simp only [U2, lam2]
    rw [hdh _ (hda x y)]
  · intro x y z
    simp only [U3]
    rw [hdh _ (P4 x y z), P5]
    abel
