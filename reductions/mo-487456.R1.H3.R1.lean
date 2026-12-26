import OMAReductions.R_mo_487456_R1
import Mathlib

/-!
Step `mo-487456.R1.H3.R1`: structural reduction of the nonassociative remainder
`mo-487456.R1.H3` (uniform order bound for nonassociative 3-generated Moufang loops
whose elements all satisfy `x * x = 1 ∨ (x * x) * x = 1`).

This step proves unconditionally:
* **Elimination of exponent-2 and mixed-order commutative loops**:
  - `comm_exp2_assoc`: every commutative Moufang loop of exponent 2 is associative.
  - `comm_admissible_exp3`: every commutative nonassociative `Admissible` Moufang loop
    has exponent 3 (`∀ x : L, (x * x) * x = 1`), ruling out all mixed-order `{2, 3}`
    commutative Moufang loops.
* **Complete core structure of commutative Moufang loops of exponent 3**:
  - Two-sided inverse `cmInv x = x * x` satisfying LIP/RIP and automorphic inverse
    `cmInv (x * y) = cmInv x * cmInv y` (`cmInv_mul_distrib`).
  - Left alternative law `x * (x * y) = (x * x) * y` (`cml3_left_alt`),
    the commutative Moufang identity `(x * y) * (x * z) = cmInv x * (y * z)` (`cml3_id`),
    and the left Moufang identity `x * (y * (x * z)) = (cmInv x * y) * z` (`cml3_left_moufang`).
  - Inner mapping `cml3T x y z = cmInv (x * y) * (x * (y * z))` is a loop automorphism
    fixing `x` and `y` (`cml3T_mul`, `cml3T_fix_left`, `cml3T_fix_right`).
  - Left-translation subgroup `G = Subgroup.closure {cml3L a, cml3L b, cml3L c} ≤ Equiv.Perm L`
    contains `cml3L x` for every `x ∈ L` (`cml3L_mem_closure`), satisfies
    `(cml3L x) ^ 3 = 1`, `cml3L x * cml3L y * cml3L x = cml3L (cmInv x * y)`,
    `(cml3L x * cml3L y) ^ 3 = 1`, and surjects onto `L` via `g ↦ g 1` (`cml3_exists_surj_mlt`).

This reduces `mo-487456.R1.H3` to three disjoint, strictly simpler subcases:
* `H1`: commutative, nonassociative, exponent-3 three-generated Moufang loops.
* `H2`: noncommutative, nonassociative, exponent-3 three-generated Moufang loops.
* `H3`: noncommutative, nonassociative `Admissible` three-generated Moufang loops
  containing an involution (`∃ x, x ≠ 1 ∧ x * x = 1`).
-/

namespace OMA.R_mo_487456_R1_H3_R1

open OMA.S_mo_487456 (MoufangLoop Generates Admissible)

/-- Subcase 1: commutative, nonassociative, exponent-3 three-generated Moufang loops. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (L : Type) [MoufangLoop L], Admissible L →
    (∃ x y z : L, (x * y) * z ≠ x * (y * z)) →
    (∀ x y : L, x * y = y * x) →
    (∀ x : L, (x * x) * x = 1) →
    Nonempty (L ↪ Fin B)

/-- Subcase 2: noncommutative, nonassociative, exponent-3 three-generated Moufang loops. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (L : Type) [MoufangLoop L], Admissible L →
    (∃ x y z : L, (x * y) * z ≠ x * (y * z)) →
    (∃ x y : L, x * y ≠ y * x) →
    (∀ x : L, (x * x) * x = 1) →
    Nonempty (L ↪ Fin B)

/-- Subcase 3: noncommutative, nonassociative admissible loops with an involution. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ (L : Type) [MoufangLoop L], Admissible L →
    (∃ x y z : L, (x * y) * z ≠ x * (y * z)) →
    (∃ x y : L, x * y ≠ y * x) →
    (∃ x : L, x ≠ 1 ∧ x * x = 1) →
    Nonempty (L ↪ Fin B)

/-! ### Inverse property in any commutative Moufang loop -/

section CommMoufang

variable {L : Type} [ml : MoufangLoop L]

/-- In any Moufang loop, if `x * y = 1` then `x * (y * z) = z` for all `z`. -/
lemma mul_inv_cancel_left_of_mul_eq_one {x y : L} (hxy : x * y = 1) (z : L) :
    x * (y * z) = z := by
  have hm := ml.moufang x y z
  rw [hxy, one_mul] at hm
  exact ((ml.rightBijective x).1 hm).symm

/-- In a commutative Moufang loop, every element with `x * y = 1` satisfies `y * (x * z) = z`. -/
lemma inv_mul_cancel_left_of_mul_eq_one (hcomm : ∀ a b : L, a * b = b * a)
    {x y : L} (hxy : x * y = 1) (z : L) : y * (x * z) = z := by
  have hyx : y * x = 1 := by rwa [hcomm]
  exact mul_inv_cancel_left_of_mul_eq_one hyx z

/-- Two-sided inverse in a commutative Moufang loop. -/
private noncomputable def cmInv (x : L) : L :=
  Classical.choose ((ml.leftBijective x).2 1)

private lemma mul_cmInv (x : L) : x * cmInv x = 1 :=
  Classical.choose_spec ((ml.leftBijective x).2 1)

private lemma cmInv_mul (hcomm : ∀ a b : L, a * b = b * a) (x : L) : cmInv x * x = 1 := by
  rw [hcomm]; exact mul_cmInv x

private lemma mul_cmInv_cancel_left (x y : L) : x * (cmInv x * y) = y :=
  mul_inv_cancel_left_of_mul_eq_one (mul_cmInv x) y

private lemma cmInv_mul_cancel_left (hcomm : ∀ a b : L, a * b = b * a) (x y : L) :
    cmInv x * (x * y) = y :=
  inv_mul_cancel_left_of_mul_eq_one hcomm (mul_cmInv x) y

private lemma mul_cmInv_cancel_right (hcomm : ∀ a b : L, a * b = b * a) (x y : L) :
    (y * x) * cmInv x = y := by
  rw [hcomm (y * x), hcomm y]; exact cmInv_mul_cancel_left hcomm x y

private lemma cmInv_mul_cancel_right (hcomm : ∀ a b : L, a * b = b * a) (x y : L) :
    (y * cmInv x) * x = y := by
  rw [hcomm (y * cmInv x), hcomm y]; exact mul_cmInv_cancel_left x y

private lemma cmInv_eq_of_mul_eq_one {x y : L} (h : x * y = 1) : cmInv x = y :=
  (ml.leftBijective x).1 (by change x * cmInv x = x * y; rw [mul_cmInv, h])

private lemma cmInv_one : cmInv (1 : L) = 1 :=
  cmInv_eq_of_mul_eq_one (one_mul 1)

private lemma cmInv_cmInv (hcomm : ∀ a b : L, a * b = b * a) (x : L) :
    cmInv (cmInv x) = x :=
  cmInv_eq_of_mul_eq_one (cmInv_mul hcomm x)

/-- Automorphic inverse property `(x * y)⁻¹ = x⁻¹ * y⁻¹` in any commutative Moufang loop. -/
private lemma cmInv_mul_distrib (hcomm : ∀ a b : L, a * b = b * a) (x y : L) :
    cmInv (x * y) = cmInv x * cmInv y := by
  apply cmInv_eq_of_mul_eq_one
  have hm := ml.moufang (x * y) (cmInv y) (cmInv x)
  rw [mul_cmInv_cancel_right hcomm y x, cmInv_mul_cancel_left hcomm x y] at hm
  have h1 : ((x * y) * (cmInv y * cmInv x)) * (x * y) = 1 * (x * y) := by
    rw [one_mul]; exact hm.symm
  have h2 := (ml.rightBijective (x * y)).1 h1
  rwa [hcomm (cmInv y) (cmInv x)] at h2

/-! ### Exponent-2 commutative Moufang loops are associative -/

theorem comm_exp2_assoc (hcomm : ∀ a b : L, a * b = b * a)
    (h2 : ∀ x : L, x * x = 1) :
    ∀ x y z : L, (x * y) * z = x * (y * z) := by
  have hcancel : ∀ a b : L, a * (a * b) = b :=
    fun a b => mul_inv_cancel_left_of_mul_eq_one (h2 a) b
  have hkey : ∀ x y w : L, (x * y) * w = y * (x * w) := by
    intro x y w
    have hm := ml.moufang x y (x * w)
    rw [hcomm (x * w) x, hcancel x w, hcomm (x * (y * (x * w))) x, hcancel x] at hm
    exact hm
  intro x y z
  calc (x * y) * z = (y * x) * z := by rw [hcomm x y]
    _ = x * (y * z) := hkey y x z

/-! ### Nonassociative commutative admissible Moufang loops have exponent 3 -/

private lemma cmInv_eq_sq_of_cube (hcomm : ∀ a b : L, a * b = b * a)
    {x : L} (hx : (x * x) * x = 1) : cmInv x = x * x := by
  apply cmInv_eq_of_mul_eq_one
  rw [hcomm]; exact hx

/-- Every commutative nonassociative admissible Moufang loop has exponent 3. -/
theorem comm_admissible_exp3 (hL : Admissible L)
    (hcomm : ∀ a b : L, a * b = b * a)
    (hna : ∃ x y z : L, (x * y) * z ≠ x * (y * z)) :
    ∀ x : L, (x * x) * x = 1 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨s, hs3⟩ := hnot
  have hs2 : s * s = 1 := (hL.2 s).resolve_right hs3
  have hsne : s ≠ 1 := fun h => hs3 (by rw [h, one_mul, one_mul])
  have hex_not2 : ∃ t : L, t * t ≠ 1 := by
    by_contra hall2
    push Not at hall2
    obtain ⟨x, y, z, hne⟩ := hna
    exact hne (comm_exp2_assoc hcomm hall2 x y z)
  obtain ⟨t, ht2⟩ := hex_not2
  have ht3 : (t * t) * t = 1 := (hL.2 t).resolve_left ht2
  have hsinv : cmInv s = s := cmInv_eq_of_mul_eq_one hs2
  have htinv : cmInv t = t * t := cmInv_eq_sq_of_cube hcomm ht3
  have hstinv : cmInv (s * t) = s * (t * t) := by
    rw [cmInv_mul_distrib hcomm, hsinv, htinv]
  rcases hL.2 (s * t) with h2 | h3
  · have heq : s * (t * t) = s * t := by
      rw [← hstinv]; exact cmInv_eq_of_mul_eq_one h2
    have htt : t * t = t := (ml.leftBijective s).1 heq
    rw [htt] at ht3
    exact ht2 ht3
  · have hsq_eq : (s * t) * (s * t) = s * (t * t) := by
      rw [← hstinv]; exact (cmInv_eq_sq_of_cube hcomm h3).symm
    have hm := ml.moufang s t t
    rw [hcomm t s, hcomm (s * (t * t)) s] at hm
    rw [mul_inv_cancel_left_of_mul_eq_one hs2 (t * t)] at hm
    rw [hsq_eq] at hm
    have hs1 : s * (t * t) = 1 * (t * t) := by rwa [one_mul]
    exact hsne ((ml.rightBijective (t * t)).1 hs1)

/-! ### Structural theory of commutative Moufang loops of exponent 3 -/

/-- Left alternative law `x * (x * y) = cmInv x * y` in a CML of exponent 3. -/
private theorem cml3_left_alt (hcomm : ∀ a b : L, a * b = b * a)
    (h3 : ∀ x : L, (x * x) * x = 1) (x y : L) :
    x * (x * y) = cmInv x * y := by
  have hsq : ∀ u : L, cmInv u = u * u := fun u => cmInv_eq_sq_of_cube hcomm (h3 u)
  have hm := ml.moufang x (cmInv y) (cmInv y)
  rw [hcomm (cmInv y) x, hcomm (x * (cmInv y * cmInv y)) x] at hm
  have h1 : (x * cmInv y) * (x * cmInv y) = cmInv (x * cmInv y) := (hsq _).symm
  rw [h1, cmInv_mul_distrib hcomm, cmInv_cmInv hcomm] at hm
  have h2 : cmInv y * cmInv y = y := by rw [← hsq (cmInv y), cmInv_cmInv hcomm]
  rw [h2] at hm
  exact hm.symm

/-- The commutative Moufang identity `(x * y) * (x * z) = cmInv x * (y * z)`. -/
private theorem cml3_id (hcomm : ∀ a b : L, a * b = b * a)
    (h3 : ∀ x : L, (x * x) * x = 1) (x y z : L) :
    (x * y) * (x * z) = cmInv x * (y * z) := by
  have hm := ml.moufang x y z
  rw [hcomm z x, hcomm (x * (y * z)) x, cml3_left_alt hcomm h3] at hm
  exact hm

/-- Dual form `x * (y * z) = (cmInv x * y) * (cmInv x * z)`. -/
private theorem cml3_distrib (hcomm : ∀ a b : L, a * b = b * a)
    (h3 : ∀ x : L, (x * x) * x = 1) (x y z : L) :
    x * (y * z) = (cmInv x * y) * (cmInv x * z) := by
  have h := cml3_id hcomm h3 (cmInv x) y z
  rw [cmInv_cmInv hcomm] at h
  exact h.symm

/-- Left Moufang identity `x * (y * (x * z)) = (cmInv x * y) * z` in a CML of exponent 3. -/
private theorem cml3_left_moufang (hcomm : ∀ a b : L, a * b = b * a)
    (h3 : ∀ x : L, (x * x) * x = 1) (x y z : L) :
    x * (y * (x * z)) = (cmInv x * y) * z := by
  have hm := ml.moufang x (cmInv x * y) z
  rw [mul_cmInv_cancel_left, hcomm z x, hcomm (x * ((cmInv x * y) * z)) x,
      cml3_left_alt hcomm h3] at hm
  have h := congrArg (fun u => x * u) hm
  simpa only [mul_cmInv_cancel_left] using h

/-- Inner mapping `T(x, y)(z) = (x * y)⁻¹ * (x * (y * z))`. -/
private noncomputable def cml3T (x y z : L) : L :=
  cmInv (x * y) * (x * (y * z))

private lemma cml3T_one (hcomm : ∀ a b : L, a * b = b * a) (x y : L) :
    cml3T x y 1 = 1 := by
  unfold cml3T; rw [mul_one, cmInv_mul hcomm]

private lemma cml3T_inv_eq (hcomm : ∀ a b : L, a * b = b * a)
    (h3 : ∀ x : L, (x * x) * x = 1) (x y u v : L) :
    cml3T x y (u * v) = cml3T (cmInv x) (cmInv y) u * cml3T (cmInv x) (cmInv y) v := by
  unfold cml3T
  rw [cml3_distrib hcomm h3 y u v,
      cml3_distrib hcomm h3 x (cmInv y * u) (cmInv y * v),
      cml3_distrib hcomm h3 (cmInv (x * y)) _ _]
  simp only [cmInv_mul_distrib hcomm, cmInv_cmInv hcomm]

/-- Every inner mapping `T(x, y)` is invariant under inverting both arguments. -/
private theorem cml3T_inv_args (hcomm : ∀ a b : L, a * b = b * a)
    (h3 : ∀ x : L, (x * x) * x = 1) (x y u : L) :
    cml3T x y u = cml3T (cmInv x) (cmInv y) u := by
  have h := cml3T_inv_eq hcomm h3 x y u 1
  rw [mul_one, cml3T_one hcomm, mul_one] at h
  exact h

/-- Every inner mapping `T(x, y)` preserves multiplication (is a loop endomorphism). -/
private theorem cml3T_mul (hcomm : ∀ a b : L, a * b = b * a)
    (h3 : ∀ x : L, (x * x) * x = 1) (x y u v : L) :
    cml3T x y (u * v) = cml3T x y u * cml3T x y v := by
  rw [cml3T_inv_eq hcomm h3, ← cml3T_inv_args hcomm h3, ← cml3T_inv_args hcomm h3]

private theorem cml3T_fix_left (hcomm : ∀ a b : L, a * b = b * a)
    (h3 : ∀ x : L, (x * x) * x = 1) (x y : L) :
    cml3T x y x = x := by
  unfold cml3T
  have h1 : x * (y * x) = cmInv x * y := by
    have := cml3_left_moufang hcomm h3 x y 1
    simpa only [mul_one] using this
  rw [h1, cmInv_mul_distrib hcomm]
  have h2 := cml3_id hcomm h3 (cmInv x) (cmInv y) y
  rw [cmInv_cmInv hcomm, cmInv_mul hcomm, mul_one] at h2
  exact h2

private theorem cml3T_fix_right (hcomm : ∀ a b : L, a * b = b * a)
    (h3 : ∀ x : L, (x * x) * x = 1) (x y : L) :
    cml3T x y y = y := by
  unfold cml3T
  rw [← cmInv_eq_sq_of_cube hcomm (h3 y), cmInv_mul_distrib hcomm x y,
      hcomm (cmInv x) (cmInv y), hcomm x (cmInv y), cml3_id hcomm h3,
      cmInv_cmInv hcomm, cmInv_mul hcomm, mul_one]

/-- Left translation by `x` as a permutation of `L`. -/
private noncomputable def cml3L (x : L) : Equiv.Perm L :=
  Equiv.ofBijective (fun y => x * y) (ml.leftBijective x)

@[simp] private lemma cml3L_apply (x y : L) : cml3L x y = x * y := rfl

private lemma cml3L_one : cml3L (1 : L) = 1 := by
  ext y; simp

private lemma cml3L_inv (x : L) :
    (cml3L x)⁻¹ = cml3L (cmInv x) := by
  apply Equiv.Perm.ext
  intro y
  apply (ml.leftBijective x).1
  change x * ((cml3L x)⁻¹ y) = x * (cmInv x * y)
  rw [mul_cmInv_cancel_left]
  exact (cml3L x).apply_symm_apply y

private lemma cml3L_pow3 (hcomm : ∀ a b : L, a * b = b * a)
    (h3 : ∀ x : L, (x * x) * x = 1) (x : L) :
    (cml3L x) ^ 3 = 1 := by
  ext y
  change x * (x * (x * y)) = y
  rw [cml3_left_alt hcomm h3 x (x * y), cmInv_mul_cancel_left hcomm]

private lemma cml3L_conj (hcomm : ∀ a b : L, a * b = b * a)
    (h3 : ∀ x : L, (x * x) * x = 1) (x y : L) :
    cml3L x * cml3L y * cml3L x = cml3L (cmInv x * y) := by
  ext z
  exact cml3_left_moufang hcomm h3 x y z

private lemma cml3L_mul (hcomm : ∀ a b : L, a * b = b * a)
    (h3 : ∀ x : L, (x * x) * x = 1) (x y : L) :
    cml3L (x * y) = (cml3L x)⁻¹ * cml3L y * (cml3L x)⁻¹ := by
  rw [cml3L_inv, cml3L_conj hcomm h3, cmInv_cmInv hcomm]

/-- Every pair of left translations satisfies `(L_x * L_y)^3 = 1`. -/
private theorem cml3L_pair_pow3 (hcomm : ∀ a b : L, a * b = b * a)
    (h3 : ∀ x : L, (x * x) * x = 1) (x y : L) :
    (cml3L x * cml3L y) ^ 3 = 1 := by
  have h1 : cml3L x * cml3L y * cml3L x = cml3L (cmInv x * y) := cml3L_conj hcomm h3 x y
  have h2 : cml3L (cmInv x * y) = (cml3L y)⁻¹ * (cml3L x)⁻¹ * (cml3L y)⁻¹ := by
    rw [hcomm (cmInv x) y, cml3L_mul hcomm h3, ← cml3L_inv x]
  have h3' : cml3L x * cml3L y * cml3L x = (cml3L y)⁻¹ * (cml3L x)⁻¹ * (cml3L y)⁻¹ :=
    h1.trans h2
  calc (cml3L x * cml3L y) ^ 3
      = (cml3L x * cml3L y * cml3L x) * (cml3L y * cml3L x * cml3L y) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = ((cml3L y)⁻¹ * (cml3L x)⁻¹ * (cml3L y)⁻¹) * (cml3L y * cml3L x * cml3L y) := by rw [h3']
    _ = 1 := by group

/-- In a 3-generated CML of exponent 3, the left-translation subgroup
`G = ⟨L_a, L_b, L_c⟩ ≤ Equiv.Perm L` contains `L_x` for all `x ∈ L`. -/
private theorem cml3L_mem_closure (hcomm : ∀ a b : L, a * b = b * a)
    (h3 : ∀ x : L, (x * x) * x = 1)
    {a b c : L} (hgen : Generates L a b c) (x : L) :
    cml3L x ∈ Subgroup.closure ({cml3L a, cml3L b, cml3L c} : Set (Equiv.Perm L)) := by
  set G := Subgroup.closure ({cml3L a, cml3L b, cml3L c} : Set (Equiv.Perm L))
  have hS := hgen {u : L | cml3L u ∈ G}
    (by change cml3L 1 ∈ G; rw [cml3L_one]; exact G.one_mem)
    (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp))
    (fun u v hu hv => by
      change cml3L (u * v) ∈ G
      rw [cml3L_mul hcomm h3]
      exact G.mul_mem (G.mul_mem (G.inv_mem hu) hv) (G.inv_mem hu))
    (fun u v w hu hw huv => by
      have hv : v = cmInv u * w := by rw [← huv, cmInv_mul_cancel_left hcomm]
      change cml3L v ∈ G
      rw [hv, ← cml3L_conj hcomm h3]
      exact G.mul_mem (G.mul_mem hu hw) hu)
    (fun u v w hv hw huv => by
      have hu : u = w * cmInv v := by rw [← huv, mul_cmInv_cancel_right hcomm]
      change cml3L u ∈ G
      rw [hu, cml3L_mul hcomm h3, ← cml3L_inv v]
      exact G.mul_mem (G.mul_mem (G.inv_mem hw) (G.inv_mem hv)) (G.inv_mem hw))
  have hx : x ∈ {u : L | cml3L u ∈ G} := by rw [hS]; exact Set.mem_univ x
  exact hx

/-- Evaluation at `1` surjects the 3-generated left-translation subgroup onto `L`. -/
private theorem cml3_exists_surj_mlt (hcomm : ∀ a b : L, a * b = b * a)
    (h3 : ∀ x : L, (x * x) * x = 1)
    {a b c : L} (hgen : Generates L a b c) :
    Function.Surjective
      (fun g : Subgroup.closure ({cml3L a, cml3L b, cml3L c} : Set (Equiv.Perm L)) =>
        g.val (1 : L)) := by
  intro x
  refine ⟨⟨cml3L x, cml3L_mem_closure hcomm h3 hgen x⟩, ?_⟩
  change x * 1 = x
  exact mul_one x

end CommMoufang

/-! ### Reduction theorem -/

theorem main : H1 → H2 → H3 → OMA.R_mo_487456_R1.H3 := by
  classical
  intro h1 h2 h3
  obtain ⟨B₁, h₁⟩ := h1
  obtain ⟨B₂, h₂⟩ := h2
  obtain ⟨B₃, h₃⟩ := h3
  refine ⟨B₁ + B₂ + B₃, ?_⟩
  intro L ml hL hna
  by_cases hcomm : ∀ x y : L, x * y = y * x
  · have hexp3 := comm_admissible_exp3 hL hcomm hna
    obtain ⟨e⟩ := h₁ L hL hna hcomm hexp3
    exact ⟨e.trans (Fin.castLEEmb (by omega))⟩
  · push Not at hcomm
    by_cases hinv : ∃ x : L, x ≠ 1 ∧ x * x = 1
    · obtain ⟨e⟩ := h₃ L hL hna hcomm hinv
      exact ⟨e.trans (Fin.castLEEmb (by omega))⟩
    · have hexp3 : ∀ x : L, (x * x) * x = 1 := by
        intro x
        by_cases hx1 : x = 1
        · rw [hx1, one_mul, one_mul]
        · exact (hL.2 x).resolve_left (fun hsq => hinv ⟨x, hx1, hsq⟩)
      obtain ⟨e⟩ := h₂ L hL hna hcomm hexp3
      exact ⟨e.trans (Fin.castLEEmb (by omega))⟩

end OMA.R_mo_487456_R1_H3_R1
