import OMAStatements.S_mo_302009

open OMA.S_mo_302009 Filter Topology

namespace IsoExample

def p : Quadratic := ⟨0, 0, 0, 1, 0, by norm_num⟩
def q : Quadratic := ⟨0, 0, -1, 0, 0, by norm_num⟩

lemma den (z : Plane) :
    denominator p q z = z.1 * (z.1 ^ 2 + z.2 ^ 2) := by
  simp [denominator, Quadratic.eval, p, q]
  <;> ring

lemma mem (z : Plane) : z ∈ domain p q ↔ z.1 ≠ 0 := by
  change denominator p q z ≠ 0 ↔ _
  rw [den]
  exact ⟨fun h => left_ne_zero_of_mul h, fun h => mul_ne_zero h (by positivity)⟩

lemma leaf (z : Plane) (h : z ∈ domain p q) :
    leafField p q z = (z.2, -z.1) := by
  have hx := (mem z).mp h
  have hs : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := by positivity
  unfold leafField
  rw [den]
  ext <;> simp [Quadratic.eval, p, q] <;> field_simp <;> ring

lemma line (z v : Plane) :
    HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z)

lemma dleaf (z v : Plane) (h : z ∈ domain p q) :
    deriv (fun t : ℝ => leafField p q (z + t • v)) 0 = (v.2, -v.1) := by
  have coord (x y : ℝ) : HasDerivAt (fun t : ℝ => x + t * y) y 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const y).const_add x)
  have he : ∀ᶠ t : ℝ in 𝓝 0, z.1 + t * v.1 ≠ 0 :=
    (coord z.1 v.1).continuousAt.eventually_ne (by simpa using (mem z).mp h)
  apply HasDerivAt.deriv
  apply ((coord z.2 v.2).prodMk (coord z.1 v.1).neg).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  exact leaf _ ((mem _).mpr ht)

noncomputable def w (c : ℝ) (z : Plane) := Real.exp (c * z.2)

lemma adm (c : ℝ) : admissible p q (w c) := by
  refine ⟨?_, fun z _ => Real.exp_ne_zero _⟩
  unfold w
  fun_prop

lemma br (c : ℝ) (z : Plane) (h : z ∈ domain p q) :
    bracket (leafField p q) (radialField (w c)) z =
      (w c z * (c * -z.1)) • z := by
  let v : Plane := (z.2, -z.1)
  have hw : HasDerivAt (fun t : ℝ => w c (z + t • v)) (w c z * (c * -z.1)) 0 := by
    simpa [w, v] using
      ((((hasDerivAt_id' (0 : ℝ)).mul_const (-z.1)).const_add z.2).const_mul c).exp
  unfold bracket
  rw [leaf z h, dleaf _ _ h]
  change deriv (fun t : ℝ => w c (z + t • v) • (z + t • v)) 0 - _ = _
  erw [(hw.smul (line z v)).deriv]
  ext <;> simp [radialField, v] <;> ring

lemma conn (c : ℝ) (z : Plane) (h : z ∈ domain p q) (a b : ℝ) :
    connection (leafField p q) (radialField (w c)) z a b = b * (c * -z.1) := by
  have hx := (mem z).mp h
  have hw : w c z ≠ 0 := (adm c).2 z h
  unfold connection
  rw [br c z h, leaf z h]
  have hd : determinant (z.2, -z.1) (radialField (w c) z) ≠ 0 := by
    convert mul_ne_zero hw (show z.1 ^ 2 + z.2 ^ 2 ≠ 0 by positivity) using 1
    simp [determinant, radialField]
    <;> ring
  apply (div_eq_iff hd).mpr
  simp [determinant, radialField]
  <;> ring

end IsoExample

open IsoExample

theorem OMA.solution : type_of% @OMA.S_mo_302009.main := by
  refine ⟨p, q, ⟨(1, 0), (mem _).mpr (by norm_num)⟩,
    ⟨w 0, adm 0, ?_⟩, ⟨w 1, adm 1, ?_⟩⟩
  · intro z hz
    refine ⟨1, fun t => Real.exp t • z, 0, 1, zero_lt_one, by simp, one_ne_zero, ?_⟩
    intro t _
    have ht : Real.exp t • z ∈ domain p q :=
      (mem _).mpr (mul_ne_zero (Real.exp_ne_zero t) ((mem z).mp hz))
    refine ⟨ht, ?_, ?_⟩
    · simpa [radialField, w] using (Real.hasDerivAt_exp t).smul_const z
    · rw [conn 0 _ ht]
      simp
  · intro z hz hi
    obtain ⟨ε, γ, a, b, he, hg, hb, H⟩ := hi
    have hc := (H 0 ⟨neg_lt_zero.mpr he, he⟩).2.2
    rw [hg, conn 1 z hz, one_mul] at hc
    exact mul_ne_zero hb (neg_ne_zero.mpr ((mem z).mp hz)) hc
