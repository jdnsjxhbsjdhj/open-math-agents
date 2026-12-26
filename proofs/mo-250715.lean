import OMAStatements.S_mo_250715

open OMA.S_mo_250715
open scoped Quaternion


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem quadratic (x : Oct) :
    octMul x x + octSmul (octNormSq x) octOne = octSmul (2 * x.1.re) x := by
  apply Prod.ext <;> apply Quaternion.ext <;>
    simp [octMul, octNormSq, octSmul, octOne, Quaternion.normSq_def', Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem conj_formula (x : Oct) :
    octConj x + x = octSmul (2 * x.1.re) octOne := by
  apply Prod.ext <;> apply Quaternion.ext <;>
    simp [octConj, octSmul, octOne] <;> ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem aut_laws (f : Oct → Oct) (hf : IsOctAut f) :
    (∀ r : ℝ, f (octSmul r octOne) = octSmul r octOne) ∧
    (∀ x, isImagOct x → isImagOct (f x)) ∧
    (∀ x, f (octConj x) = octConj (f x)) ∧
    (∀ x, octNormSq (f x) = octNormSq x) := by
  obtain ⟨bij, one, add, smul, mul⟩ := hf
  have scalar (r : ℝ) : f (octSmul r octOne) = octSmul r octOne := by rw [smul, one]
  have values (x : Oct) : (f x).1.re = x.1.re ∧ octNormSq (f x) = octNormSq x := by
    have q := congrArg f (quadratic x)
    rw [add, mul, scalar, smul] at q
    have diff : octSmul (2 * ((f x).1.re - x.1.re)) (f x) =
        octSmul (octNormSq (f x) - octNormSq x) octOne := by
      change octMul (f x) (f x) + octNormSq x • octOne = (2 * x.1.re) • f x at q
      have q' := quadratic (f x)
      change octMul (f x) (f x) + octNormSq (f x) • octOne = (2 * (f x).1.re) • f x at q'
      change (2 * ((f x).1.re - x.1.re)) • f x = (octNormSq (f x) - octNormSq x) • octOne
      rw [mul_sub, sub_smul, sub_smul, ← q, ← q']
      abel
    by_cases he : (f x).1.re = x.1.re
    · refine ⟨he, ?_⟩
      rw [he, sub_self, mul_zero] at diff
      have h := congrArg (fun z : Oct => z.1.re) diff
      simpa [octSmul, octOne, sub_eq_zero] using h.symm
    · let r := 2 * ((f x).1.re - x.1.re)
      have hr : r ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr he)
      have line : f x = octSmul (r⁻¹ * (octNormSq (f x) - octNormSq x)) octOne := by
        change r • f x = (octNormSq (f x) - octNormSq x) • octOne at diff
        have hh := congrArg (fun z : Oct => r⁻¹ • z) diff
        change f x = (r⁻¹ * (octNormSq (f x) - octNormSq x)) • octOne
        simpa [smul_smul, hr] using hh
      have hx := bij.1 (line.trans (scalar _).symm)
      exfalso
      apply he
      exact congrArg (fun z : Oct => z.1.re) (line.trans hx.symm)
  refine ⟨scalar, fun x hx => (values x).1.trans hx, ?_, fun x => (values x).2⟩
  intro x
  apply add_right_cancel (b := f x)
  rw [← add, conj_formula, scalar, conj_formula, (values x).1]

private theorem cycle_re (a : Quaternion ℝ) : (quatCycle a).re = a.re := rfl
private theorem cycle_i (a : Quaternion ℝ) : (quatCycle a).imI = a.imK := rfl
private theorem cycle_j (a : Quaternion ℝ) : (quatCycle a).imJ = a.imI := rfl
private theorem cycle_k (a : Quaternion ℝ) : (quatCycle a).imK = a.imJ := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem cycle_three (x : Oct) : octCycle (octCycle (octCycle x)) = x := by
  rcases x with ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩⟩
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem flip_two (x : Oct) : cdFlip (cdFlip x) = x := by
  simp [cdFlip]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem inner_aut (u : Quaternion ℝ) (hu : Quaternion.normSq u = 1) :
    IsOctAut (octInner u) := by
  have left : star u * u = 1 := by
    simpa [hu] using Quaternion.star_mul_self u
  have right : u * star u = 1 := by
    simpa [hu] using Quaternion.self_mul_star u
  have undo (x : Oct) : octInner (star u) (octInner u x) = x := by
    simp [octInner, mul_assoc, ← mul_assoc (star u) u, left, star_star]
  have redo (x : Oct) : octInner u (octInner (star u) x) = x := by
    simp [octInner, mul_assoc, ← mul_assoc u (star u), right, star_star]
  refine ⟨⟨Function.LeftInverse.injective undo, fun x => ⟨_, redo x⟩⟩, ?_, ?_, ?_, ?_⟩
  · simp [octInner, octOne, right]
  · intros
    simp [octInner, mul_add, add_mul]
  · intros
    simp [octInner, octSmul, mul_smul_comm, smul_mul_assoc]
  · intros
    simp [octInner, octMul, mul_add, add_mul, mul_sub, sub_mul, star_mul,
      mul_assoc, ← mul_assoc (star u) u, left]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem oct_norm_mul (x y : Oct) :
    octNormSq (octMul x y) = octNormSq x * octNormSq y := by
  have re_comm (a b : Quaternion ℝ) : (a * b).re = (b * a).re := by
    simp only [Quaternion.re_mul]
    ring
  have cyclic : (x.1 * (y.1 * (star x.2 * y.2))).re =
      (y.2 * (x.1 * (y.1 * star x.2))).re := by
    simpa only [mul_assoc] using re_comm (x.1 * y.1 * star x.2) y.2
  simp only [octNormSq, octMul, sub_eq_add_neg, Quaternion.normSq_add,
    Quaternion.normSq_neg, map_mul, Quaternion.normSq_star, star_neg, star_mul,
    star_star, mul_neg, Quaternion.re_neg, mul_assoc, cyclic]
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem oct_norm_zero : octNormSq 0 = 0 := by simp [octNormSq]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem oct_norm_eq_zero (x : Oct) : octNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold octNormSq at h
    have h₁ : 0 ≤ Quaternion.normSq x.1 := Quaternion.normSq_nonneg
    have h₂ : 0 ≤ Quaternion.normSq x.2 := Quaternion.normSq_nonneg
    exact Prod.ext (Quaternion.normSq_eq_zero.mp (by linarith))
      (Quaternion.normSq_eq_zero.mp (by linarith))
  · rintro rfl
    exact oct_norm_zero

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem coe_conj_products (x : Oct) :
    octMul x (octConj x) = octSmul (octNormSq x) octOne ∧
    octMul (octConj x) x = octSmul (octNormSq x) octOne := by
  constructor <;> apply Prod.ext <;>
    simp [octMul, octConj, octSmul, octOne, octNormSq, Quaternion.self_mul_star,
      Quaternion.star_mul_self, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_add]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem mul_smul_oct (x y : Oct) (r : ℝ) :
    octMul x (octSmul r y) = octSmul r (octMul x y) := by
  simp [octMul, octSmul, Quaternion.star_smul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem smul_mul_oct (x y : Oct) (r : ℝ) :
    octMul (octSmul r x) y = octSmul r (octMul x y) := by
  simp [octMul, octSmul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_250715.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, aut_laws, ?_, ?_, inner_aut⟩
  · intro x
    simp [octConj]
  · intro x y
    apply Prod.ext <;> simp [octConj, octMul, star_mul, sub_eq_add_neg] <;> abel
  · exact oct_norm_mul
  · intro x y h
    have hh := oct_norm_mul x y
    rw [h, oct_norm_zero] at hh
    exact (mul_eq_zero.mp hh.symm).imp (fun hx => (oct_norm_eq_zero x).mp hx)
      (fun hy => (oct_norm_eq_zero y).mp hy)
  · intro x hx
    dsimp only
    have hn : octNormSq x ≠ 0 := fun h => hx ((oct_norm_eq_zero x).mp h)
    rw [mul_smul_oct, smul_mul_oct, (coe_conj_products x).1, (coe_conj_products x).2]
    change (octNormSq x)⁻¹ • (octNormSq x • octOne) = octOne ∧
      (octNormSq x)⁻¹ • (octNormSq x • octOne) = octOne
    simp [smul_smul, hn]
  · intro x y
    constructor
    · apply Prod.ext <;> apply Quaternion.ext <;>
        simp [octMul] <;> ring
    · constructor <;> apply Prod.ext <;> apply Quaternion.ext <;>
        simp [octMul] <;> ring
  · dsimp only
    intro e
    have h := congrArg (fun x : Oct => x.2.imK) e
    let i : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let j : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    have hij : (i * j).imK = 1 := by
      rw [Quaternion.imK_mul]
      change (0 * 0 + 1 * 1 - 0 * 0 + 0 * 0 : ℝ) = 1
      norm_num
    have hji : (j * i).imK = -1 := by
      rw [Quaternion.imK_mul]
      change (0 * 0 + 0 * 0 - 1 * 1 + 0 * 0 : ℝ) = -1
      norm_num
    norm_num [octMul, Quaternion.imK_mul] at h
    change (i * j).imK = ((1 : Quaternion ℝ) * j * i).imK at h
    rw [one_mul, hij, hji] at h
    norm_num at h
  · refine ⟨⟨⟨Function.LeftInverse.injective flip_two, fun x => ⟨_, flip_two x⟩⟩, ?_, ?_, ?_, ?_⟩,
      funext flip_two, ?_⟩
    · simp [cdFlip, octOne]
    · intros
      simp [cdFlip, add_comm]
    · intros
      simp [cdFlip, octSmul]
    · intros
      simp [cdFlip, octMul, add_comm]
    · intro h
      have e := congrArg (fun f : Oct → Oct => (f (0,1)).2.re) h
      change -(1 : ℝ) = 1 at e
      norm_num at e
  · refine ⟨⟨⟨Function.LeftInverse.injective (g := octCycle ∘ octCycle) cycle_three,
      fun x => ⟨octCycle (octCycle x), cycle_three x⟩⟩, ?_, ?_, ?_, ?_⟩, funext cycle_three, ?_, ?_⟩
    · rfl
    · intros
      rfl
    · intros
      rfl
    · intro x y
      apply Prod.ext <;> apply Quaternion.ext <;>
        simp [octCycle, octMul, cycle_re, cycle_i, cycle_j, cycle_k] <;> ring
    · intro h
      have e := congrArg (fun f : Oct → Oct => (f (⟨0,1,0,0⟩,0)).1.imI) h
      change (0 : ℝ) = 1 at e
      norm_num at e
    · rfl
