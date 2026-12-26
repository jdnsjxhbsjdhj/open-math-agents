import OMAReductions.R_mo_458772_R1

/-!
Proof of `OMA.R_mo_458772_R1.H1`: uniqueness of the first Weyl division algebra over `ℂ` up to
`ℂ`-algebra isomorphism.

We represent elements of the Weyl subalgebra `Algebra.adjoin ℂ {x, d}` using finitely supported
coefficient maps `(ℕ × ℕ) →₀ ℂ` evaluated at monomials `x ^ i * d ^ j`.
1. Using the formal partial derivatives corresponding to `[·, x]` and `[d, ·]` in characteristic
   zero, we prove that `evalWeyl x d` maps `(ℕ × ℕ) →₀ ℂ` bijectively onto `Algebra.adjoin ℂ {x, d}`.
2. We define the canonical multiplication `mulWeyl` on `(ℕ × ℕ) →₀ ℂ` by iterating right
   multiplication by `x` and `d`, proving `evalWeyl x d (mulWeyl f g) = evalWeyl x d f * evalWeyl x d g`
   in any first Weyl division algebra.
3. Using the right-fraction property in `D`, we obtain the right Ore condition for `mulWeyl` and
   construct mutually inverse `ℂ`-algebra homomorphisms `D →ₐ[ℂ] E` and `E →ₐ[ℂ] D` sending
   `evalWeyl xD dD f * (evalWeyl xD dD g)⁻¹` to `evalWeyl xE dE f * (evalWeyl xE dE g)⁻¹`.
-/

namespace OMA.Proof_mo_458772_R1_H1

open OMA.S_mo_458772

section WeylModel

private noncomputable def derivD (f : (ℕ × ℕ) →₀ ℂ) : (ℕ × ℕ) →₀ ℂ :=
  Finsupp.onFinset (f.support.image fun p => (p.1, p.2 - 1))
    (fun p => ((p.2 + 1 : ℕ) : ℂ) * f (p.1, p.2 + 1))
    (by
      intro p hp
      have hne : f (p.1, p.2 + 1) ≠ 0 := fun h => hp (by simp [h])
      exact Finset.mem_image.mpr ⟨(p.1, p.2 + 1), Finsupp.mem_support_iff.mpr hne, by simp⟩)

private noncomputable def derivX (f : (ℕ × ℕ) →₀ ℂ) : (ℕ × ℕ) →₀ ℂ :=
  Finsupp.onFinset (f.support.image fun p => (p.1 - 1, p.2))
    (fun p => ((p.1 + 1 : ℕ) : ℂ) * f (p.1 + 1, p.2))
    (by
      intro p hp
      have hne : f (p.1 + 1, p.2) ≠ 0 := fun h => hp (by simp [h])
      exact Finset.mem_image.mpr ⟨(p.1 + 1, p.2), Finsupp.mem_support_iff.mpr hne, by simp⟩)

private lemma derivD_apply (f : (ℕ × ℕ) →₀ ℂ) (p : ℕ × ℕ) :
    derivD f p = ((p.2 + 1 : ℕ) : ℂ) * f (p.1, p.2 + 1) := rfl

private lemma derivX_apply (f : (ℕ × ℕ) →₀ ℂ) (p : ℕ × ℕ) :
    derivX f p = ((p.1 + 1 : ℕ) : ℂ) * f (p.1 + 1, p.2) := rfl

private lemma derivD_zero : derivD 0 = 0 := by
  ext p; simp [derivD_apply]

private lemma derivD_add (f g : (ℕ × ℕ) →₀ ℂ) : derivD (f + g) = derivD f + derivD g := by
  ext p; simp [derivD_apply, mul_add]

private lemma derivX_zero : derivX 0 = 0 := by
  ext p; simp [derivX_apply]

private lemma derivX_add (f g : (ℕ × ℕ) →₀ ℂ) : derivX (f + g) = derivX f + derivX g := by
  ext p; simp [derivX_apply, mul_add]

private lemma derivD_single (i j : ℕ) (c : ℂ) :
    derivD (Finsupp.single (i, j) c) =
      if j = 0 then 0 else Finsupp.single (i, j - 1) ((j : ℂ) * c) := by
  cases j with
  | zero =>
    ext ⟨a, b⟩; simp [derivD_apply]
  | succ j =>
    ext ⟨a, b⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, derivD_apply, Finsupp.single_apply,
      Prod.mk.injEq, Nat.succ_inj]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; rfl
    · simp

private lemma derivX_single (i j : ℕ) (c : ℂ) :
    derivX (Finsupp.single (i, j) c) =
      if i = 0 then 0 else Finsupp.single (i - 1, j) ((i : ℂ) * c) := by
  cases i with
  | zero =>
    ext ⟨a, b⟩; simp [derivX_apply]
  | succ i =>
    ext ⟨a, b⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, derivX_apply, Finsupp.single_apply,
      Prod.mk.injEq, Nat.succ_inj]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; rfl
    · simp

private def totalDeg (f : (ℕ × ℕ) →₀ ℂ) : ℕ :=
  f.support.sup fun p => p.1 + p.2

private lemma totalDeg_derivD_lt {f : (ℕ × ℕ) →₀ ℂ} (hpos : 0 < totalDeg f) :
    totalDeg (derivD f) < totalDeg f := by
  change (derivD f).support.sup (fun p => p.1 + p.2) < totalDeg f
  rw [Finset.sup_lt_iff hpos]
  intro p hp
  have hne : ((p.2 + 1 : ℕ) : ℂ) * f (p.1, p.2 + 1) ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hf : (p.1, p.2 + 1) ∈ f.support :=
    Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  have hle : p.1 + (p.2 + 1) ≤ totalDeg f :=
    Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hf
  omega

private lemma totalDeg_derivX_lt {f : (ℕ × ℕ) →₀ ℂ} (hpos : 0 < totalDeg f) :
    totalDeg (derivX f) < totalDeg f := by
  change (derivX f).support.sup (fun p => p.1 + p.2) < totalDeg f
  rw [Finset.sup_lt_iff hpos]
  intro p hp
  have hne : ((p.1 + 1 : ℕ) : ℂ) * f (p.1 + 1, p.2) ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hf : (p.1 + 1, p.2) ∈ f.support :=
    Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  have hle : (p.1 + 1) + p.2 ≤ totalDeg f :=
    Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hf
  omega

private lemma exists_deriv_ne_zero {f : (ℕ × ℕ) →₀ ℂ} (hpos : 0 < totalDeg f) :
    derivD f ≠ 0 ∨ derivX f ≠ 0 := by
  have hex : ∃ p ∈ f.support, 0 < p.1 + p.2 := by
    by_contra hall
    push Not at hall
    have hle : totalDeg f ≤ 0 := Finset.sup_le fun p hp => hall p hp
    omega
  obtain ⟨⟨i, j⟩, hij, hsum⟩ := hex
  have hfij : f (i, j) ≠ 0 := Finsupp.mem_support_iff.mp hij
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · right
    have hi : 0 < i := by omega
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    intro h0
    have hval := congrArg (fun g : (ℕ × ℕ) →₀ ℂ => g (i', 0)) h0
    simp only [derivX_apply, Finsupp.coe_zero, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at hval
    rcases hval with hnat | hzero
    · omega
    · exact hfij hzero
  · left
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    intro h0
    have hval := congrArg (fun g : (ℕ × ℕ) →₀ ℂ => g (i, j')) h0
    simp only [derivD_apply, Finsupp.coe_zero, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at hval
    rcases hval with hnat | hzero
    · omega
    · exact hfij hzero

private noncomputable def mulRightD (f : (ℕ × ℕ) →₀ ℂ) : (ℕ × ℕ) →₀ ℂ :=
  f.sum fun p c => Finsupp.single (p.1, p.2 + 1) c

private noncomputable def mulRightX (f : (ℕ × ℕ) →₀ ℂ) : (ℕ × ℕ) →₀ ℂ :=
  f.sum fun p c =>
    Finsupp.single (p.1 + 1, p.2) c +
      if p.2 = 0 then 0 else Finsupp.single (p.1, p.2 - 1) (c * (p.2 : ℂ))

private noncomputable def mulWeyl (f g : (ℕ × ℕ) →₀ ℂ) : (ℕ × ℕ) →₀ ℂ :=
  g.sum fun p c => c • (mulRightD^[p.2] (mulRightX^[p.1] f))

private lemma mulRightD_zero : mulRightD 0 = 0 := by simp [mulRightD]

private lemma mulRightD_add (f g : (ℕ × ℕ) →₀ ℂ) :
    mulRightD (f + g) = mulRightD f + mulRightD g := by
  unfold mulRightD
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; simp [Finsupp.single_add]

private lemma mulRightD_single (i j : ℕ) (c : ℂ) :
    mulRightD (Finsupp.single (i, j) c) = Finsupp.single (i, j + 1) c := by
  simp [mulRightD]

private lemma mulRightX_zero : mulRightX 0 = 0 := by simp [mulRightX]

private lemma mulRightX_add (f g : (ℕ × ℕ) →₀ ℂ) :
    mulRightX (f + g) = mulRightX f + mulRightX g := by
  unfold mulRightX
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂
    by_cases h : p.2 = 0
    · simp [h, Finsupp.single_add]
    · simp only [h, ↓reduceIte, add_mul, Finsupp.single_add]
      abel

private lemma mulRightX_single (i j : ℕ) (c : ℂ) :
    mulRightX (Finsupp.single (i, j) c) =
      Finsupp.single (i + 1, j) c +
        if j = 0 then 0 else Finsupp.single (i, j - 1) (c * (j : ℂ)) := by
  unfold mulRightX
  rw [Finsupp.sum_single_index]
  simp

private lemma mulWeyl_zero (f : (ℕ × ℕ) →₀ ℂ) : mulWeyl f 0 = 0 := by simp [mulWeyl]

private lemma mulWeyl_add (f g₁ g₂ : (ℕ × ℕ) →₀ ℂ) :
    mulWeyl f (g₁ + g₂) = mulWeyl f g₁ + mulWeyl f g₂ := by
  unfold mulWeyl
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; simp [add_smul]

private lemma mulWeyl_single (f : (ℕ × ℕ) →₀ ℂ) (i j : ℕ) (c : ℂ) :
    mulWeyl f (Finsupp.single (i, j) c) = c • (mulRightD^[j] (mulRightX^[i] f)) := by
  unfold mulWeyl
  rw [Finsupp.sum_single_index]
  simp

end WeylModel

section WeylEval

variable {D : Type} [DivisionRing D] [Algebra ℂ D]

omit [Algebra ℂ D] in
private lemma d_mul_x_pow (x d : D) (hcomm : d * x - x * d = 1) :
    ∀ m : ℕ, d * x ^ m = x ^ m * d + (m : D) * x ^ (m - 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hdx : d * x = x * d + 1 := by rw [← hcomm]; abel
    cases m with
    | zero => simp [hdx]
    | succ m =>
      calc d * x ^ (m + 2)
          = (d * x ^ (m + 1)) * x := by rw [pow_succ, mul_assoc]
        _ = (x ^ (m + 1) * d + ((m + 1 : ℕ) : D) * x ^ m) * x := by rw [ih]; rfl
        _ = x ^ (m + 1) * (d * x) + ((m + 1 : ℕ) : D) * (x ^ m * x) := by
            rw [add_mul, mul_assoc, mul_assoc]
        _ = x ^ (m + 1) * (x * d + 1) + ((m + 1 : ℕ) : D) * x ^ (m + 1) := by
            rw [hdx, ← pow_succ]
        _ = x ^ (m + 2) * d + x ^ (m + 1) + ((m + 1 : ℕ) : D) * x ^ (m + 1) := by
            rw [mul_add, mul_one, ← mul_assoc, ← pow_succ]
        _ = x ^ (m + 2) * d + ((m + 2 : ℕ) : D) * x ^ (m + 1) := by
            rw [show ((m + 2 : ℕ) : D) = 1 + ((m + 1 : ℕ) : D) by
              rw [show m + 2 = 1 + (m + 1) by omega]; push_cast; rfl,
              add_mul, one_mul, add_assoc]

omit [Algebra ℂ D] in
private lemma d_pow_mul_x (x d : D) (hcomm : d * x - x * d = 1) :
    ∀ m : ℕ, d ^ m * x = x * d ^ m + (m : D) * d ^ (m - 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hdx : d * x = x * d + 1 := by rw [← hcomm]; abel
    cases m with
    | zero => simp [hdx]
    | succ m =>
      calc d ^ (m + 2) * x
          = d * (d ^ (m + 1) * x) := by rw [pow_succ', mul_assoc]
        _ = d * (x * d ^ (m + 1) + ((m + 1 : ℕ) : D) * d ^ m) := by rw [ih]; rfl
        _ = (d * x) * d ^ (m + 1) + (d * ((m + 1 : ℕ) : D)) * d ^ m := by
            rw [mul_add, ← mul_assoc, ← mul_assoc]
        _ = (x * d + 1) * d ^ (m + 1) + ((m + 1 : ℕ) : D) * (d * d ^ m) := by
            rw [hdx, ← Nat.cast_comm, mul_assoc]
        _ = x * d ^ (m + 2) + d ^ (m + 1) + ((m + 1 : ℕ) : D) * d ^ (m + 1) := by
            rw [add_mul, one_mul, mul_assoc, ← pow_succ', ← pow_succ']
        _ = x * d ^ (m + 2) + ((m + 2 : ℕ) : D) * d ^ (m + 1) := by
            rw [show ((m + 2 : ℕ) : D) = 1 + ((m + 1 : ℕ) : D) by
              rw [show m + 2 = 1 + (m + 1) by omega]; push_cast; rfl,
              add_mul, one_mul, add_assoc]

private noncomputable def evalWeyl (x d : D) (f : (ℕ × ℕ) →₀ ℂ) : D :=
  f.sum fun p c => algebraMap ℂ D c * x ^ p.1 * d ^ p.2

private lemma evalWeyl_zero (x d : D) : evalWeyl x d 0 = 0 := by simp [evalWeyl]

private lemma evalWeyl_add (x d : D) (f g : (ℕ × ℕ) →₀ ℂ) :
    evalWeyl x d (f + g) = evalWeyl x d f + evalWeyl x d g := by
  unfold evalWeyl
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂; simp only [map_add, add_mul]

private lemma evalWeyl_smul (x d : D) (a : ℂ) (f : (ℕ × ℕ) →₀ ℂ) :
    evalWeyl x d (a • f) = algebraMap ℂ D a * evalWeyl x d f := by
  induction f using Finsupp.induction_linear with
  | zero => simp [evalWeyl_zero]
  | add f g ihf ihg =>
    rw [smul_add, evalWeyl_add, evalWeyl_add, ihf, ihg, mul_add]
  | single p c =>
    simp only [Finsupp.smul_single, smul_eq_mul, evalWeyl, Finsupp.sum_single_index,
      map_zero, zero_mul, map_mul, mul_assoc]

private lemma evalWeyl_single (x d : D) (i j : ℕ) (c : ℂ) :
    evalWeyl x d (Finsupp.single (i, j) c) = algebraMap ℂ D c * x ^ i * d ^ j := by
  simp [evalWeyl]

private lemma evalWeyl_derivD (x d : D) (hcomm : d * x - x * d = 1) (f : (ℕ × ℕ) →₀ ℂ) :
    evalWeyl x d (derivD f) = evalWeyl x d f * x - x * evalWeyl x d f := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivD_zero, evalWeyl_zero]
  | add f g ihf ihg =>
    rw [derivD_add, evalWeyl_add, evalWeyl_add, ihf, ihg, add_mul, mul_add]
    abel
  | single p c =>
    rcases p with ⟨i, j⟩
    rw [derivD_single, evalWeyl_single]
    have hcx : x * algebraMap ℂ D c = algebraMap ℂ D c * x := (Algebra.commutes c x).symm
    have hcomm_xi : x * (algebraMap ℂ D c * x ^ i * d ^ j) =
        algebraMap ℂ D c * x ^ i * (x * d ^ j) := by
      calc x * (algebraMap ℂ D c * x ^ i * d ^ j)
          = (x * algebraMap ℂ D c) * x ^ i * d ^ j := by simp only [mul_assoc]
        _ = (algebraMap ℂ D c * x) * x ^ i * d ^ j := by rw [hcx]
        _ = algebraMap ℂ D c * (x * x ^ i) * d ^ j := by simp only [mul_assoc]
        _ = algebraMap ℂ D c * (x ^ i * x) * d ^ j := by rw [pow_mul_comm']
        _ = algebraMap ℂ D c * x ^ i * (x * d ^ j) := by simp only [mul_assoc]
    cases j with
    | zero =>
      simp only [↓reduceIte, evalWeyl_zero]
      rw [hcomm_xi, pow_zero, mul_one, mul_one, sub_self]
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, evalWeyl_single]
      rw [hcomm_xi, mul_assoc (algebraMap ℂ D c * x ^ i), d_pow_mul_x x d hcomm (j + 1)]
      simp only [Nat.add_sub_cancel, mul_add, add_sub_cancel_left]
      have hcast : algebraMap ℂ D (((j + 1 : ℕ) : ℂ) * c) =
          algebraMap ℂ D c * ((j + 1 : ℕ) : D) := by
        rw [mul_comm, map_mul, map_natCast]
      rw [hcast]
      calc algebraMap ℂ D c * ((j + 1 : ℕ) : D) * x ^ i * d ^ j
          = algebraMap ℂ D c * (((j + 1 : ℕ) : D) * x ^ i) * d ^ j := by simp only [mul_assoc]
        _ = algebraMap ℂ D c * (x ^ i * ((j + 1 : ℕ) : D)) * d ^ j := by rw [Nat.cast_comm]
        _ = algebraMap ℂ D c * x ^ i * (((j + 1 : ℕ) : D) * d ^ j) := by simp only [mul_assoc]

private lemma evalWeyl_derivX (x d : D) (hcomm : d * x - x * d = 1) (f : (ℕ × ℕ) →₀ ℂ) :
    evalWeyl x d (derivX f) = d * evalWeyl x d f - evalWeyl x d f * d := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivX_zero, evalWeyl_zero]
  | add f g ihf ihg =>
    rw [derivX_add, evalWeyl_add, evalWeyl_add, ihf, ihg, mul_add, add_mul]
    abel
  | single p c =>
    rcases p with ⟨i, j⟩
    rw [derivX_single, evalWeyl_single]
    have hcd : d * algebraMap ℂ D c = algebraMap ℂ D c * d := (Algebra.commutes c d).symm
    have hright : algebraMap ℂ D c * x ^ i * d ^ j * d =
        algebraMap ℂ D c * (x ^ i * d) * d ^ j := by
      calc algebraMap ℂ D c * x ^ i * d ^ j * d
          = algebraMap ℂ D c * x ^ i * (d ^ j * d) := by simp only [mul_assoc]
        _ = algebraMap ℂ D c * x ^ i * (d * d ^ j) := by rw [pow_mul_comm']
        _ = algebraMap ℂ D c * (x ^ i * d) * d ^ j := by simp only [mul_assoc]
    have hleft : d * (algebraMap ℂ D c * x ^ i * d ^ j) =
        algebraMap ℂ D c * (d * x ^ i) * d ^ j := by
      calc d * (algebraMap ℂ D c * x ^ i * d ^ j)
          = (d * algebraMap ℂ D c) * x ^ i * d ^ j := by simp only [mul_assoc]
        _ = (algebraMap ℂ D c * d) * x ^ i * d ^ j := by rw [hcd]
        _ = algebraMap ℂ D c * (d * x ^ i) * d ^ j := by simp only [mul_assoc]
    cases i with
    | zero =>
      simp only [↓reduceIte, evalWeyl_zero]
      rw [hleft, hright, pow_zero, mul_one, one_mul, sub_self]
    | succ i =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, evalWeyl_single]
      rw [hleft, hright, d_mul_x_pow x d hcomm (i + 1)]
      simp only [Nat.add_sub_cancel, mul_add, add_mul, add_sub_cancel_left]
      have hcast : algebraMap ℂ D (((i + 1 : ℕ) : ℂ) * c) =
          algebraMap ℂ D c * ((i + 1 : ℕ) : D) := by
        rw [mul_comm, map_mul, map_natCast]
      rw [hcast]
      simp only [mul_assoc]

private lemma evalWeyl_mulRightD (x d : D) (f : (ℕ × ℕ) →₀ ℂ) :
    evalWeyl x d (mulRightD f) = evalWeyl x d f * d := by
  induction f using Finsupp.induction_linear with
  | zero => simp [mulRightD_zero, evalWeyl_zero]
  | add f g ihf ihg =>
    rw [mulRightD_add, evalWeyl_add, evalWeyl_add, ihf, ihg, add_mul]
  | single p c =>
    rcases p with ⟨i, j⟩
    rw [mulRightD_single, evalWeyl_single, evalWeyl_single, pow_succ, ← mul_assoc]

private lemma evalWeyl_mulRightX (x d : D) (hcomm : d * x - x * d = 1) (f : (ℕ × ℕ) →₀ ℂ) :
    evalWeyl x d (mulRightX f) = evalWeyl x d f * x := by
  induction f using Finsupp.induction_linear with
  | zero => simp [mulRightX_zero, evalWeyl_zero]
  | add f g ihf ihg =>
    rw [mulRightX_add, evalWeyl_add, evalWeyl_add, ihf, ihg, add_mul]
  | single p c =>
    rcases p with ⟨i, j⟩
    rw [mulRightX_single, evalWeyl_add, evalWeyl_single, evalWeyl_single,
      mul_assoc (algebraMap ℂ D c * x ^ i) (d ^ j) x, d_pow_mul_x x d hcomm j, mul_add]
    have h1 : algebraMap ℂ D c * x ^ (i + 1) * d ^ j =
        algebraMap ℂ D c * x ^ i * (x * d ^ j) := by
      rw [pow_succ]; simp only [mul_assoc]
    rw [h1]
    congr 1
    cases j with
    | zero => simp [evalWeyl_zero]
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, evalWeyl_single, map_mul,
        map_natCast]
      calc algebraMap ℂ D c * ((j + 1 : ℕ) : D) * x ^ i * d ^ j
          = algebraMap ℂ D c * (((j + 1 : ℕ) : D) * x ^ i) * d ^ j := by simp only [mul_assoc]
        _ = algebraMap ℂ D c * (x ^ i * ((j + 1 : ℕ) : D)) * d ^ j := by rw [Nat.cast_comm]
        _ = algebraMap ℂ D c * x ^ i * (((j + 1 : ℕ) : D) * d ^ j) := by simp only [mul_assoc]

private lemma evalWeyl_mulRightD_iter (x d : D) :
    ∀ n : ℕ, ∀ f : (ℕ × ℕ) →₀ ℂ, evalWeyl x d (mulRightD^[n] f) = evalWeyl x d f * d ^ n := by
  intro n
  induction n with
  | zero => intro f; simp
  | succ n ih =>
    intro f
    rw [Function.iterate_succ_apply', evalWeyl_mulRightD, ih, pow_succ, ← mul_assoc]

private lemma evalWeyl_mulRightX_iter (x d : D) (hcomm : d * x - x * d = 1) :
    ∀ n : ℕ, ∀ f : (ℕ × ℕ) →₀ ℂ, evalWeyl x d (mulRightX^[n] f) = evalWeyl x d f * x ^ n := by
  intro n
  induction n with
  | zero => intro f; simp
  | succ n ih =>
    intro f
    rw [Function.iterate_succ_apply', evalWeyl_mulRightX x d hcomm, ih, pow_succ, ← mul_assoc]

private lemma evalWeyl_mulWeyl (x d : D) (hcomm : d * x - x * d = 1)
    (f g : (ℕ × ℕ) →₀ ℂ) :
    evalWeyl x d (mulWeyl f g) = evalWeyl x d f * evalWeyl x d g := by
  induction g using Finsupp.induction_linear with
  | zero => simp [mulWeyl_zero, evalWeyl_zero]
  | add g₁ g₂ ih₁ ih₂ =>
    rw [mulWeyl_add, evalWeyl_add, evalWeyl_add, ih₁, ih₂, mul_add]
  | single p c =>
    rcases p with ⟨i, j⟩
    rw [mulWeyl_single, evalWeyl_smul, evalWeyl_mulRightD_iter,
      evalWeyl_mulRightX_iter x d hcomm, evalWeyl_single]
    calc algebraMap ℂ D c * (evalWeyl x d f * x ^ i * d ^ j)
        = (algebraMap ℂ D c * evalWeyl x d f) * x ^ i * d ^ j := by simp only [mul_assoc]
      _ = (evalWeyl x d f * algebraMap ℂ D c) * x ^ i * d ^ j := by
          rw [Algebra.commutes c (evalWeyl x d f)]
      _ = evalWeyl x d f * (algebraMap ℂ D c * x ^ i * d ^ j) := by simp only [mul_assoc]

private lemma mem_range_evalWeyl_of_mem_adjoin (x d : D) (hcomm : d * x - x * d = 1)
    {a : D} (ha : a ∈ Algebra.adjoin ℂ ({x, d} : Set D)) :
    ∃ f : (ℕ × ℕ) →₀ ℂ, evalWeyl x d f = a := by
  let S : Set D := Set.range (evalWeyl x d)
  have hS_add : ∀ {u v : D}, u ∈ S → v ∈ S → u + v ∈ S := by
    rintro u v ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, evalWeyl_add x d f g⟩
  have hS_smul : ∀ (c : ℂ) {u : D}, u ∈ S → algebraMap ℂ D c * u ∈ S := by
    rintro c u ⟨f, rfl⟩
    exact ⟨c • f, evalWeyl_smul x d c f⟩
  have hS_one : (1 : D) ∈ S := by
    refine ⟨Finsupp.single (0, 0) 1, ?_⟩
    simp [evalWeyl_single]
  let M : Subalgebra ℂ D :=
    { carrier := {b : D | ∀ u ∈ S, u * b ∈ S}
      mul_mem' := fun hb₁ hb₂ u hu => by
        rw [← mul_assoc]
        exact hb₂ _ (hb₁ u hu)
      one_mem' := fun u hu => by simpa using hu
      add_mem' := fun hb₁ hb₂ u hu => by
        rw [mul_add]
        exact hS_add (hb₁ u hu) (hb₂ u hu)
      zero_mem' := fun u _ => by
        refine ⟨0, ?_⟩
        simp [evalWeyl_zero]
      algebraMap_mem' := fun c u hu => by
        rw [← Algebra.commutes c u]
        exact hS_smul c hu }
  have hadj : Algebra.adjoin ℂ ({x, d} : Set D) ≤ M := by
    apply Algebra.adjoin_le
    intro b hb
    rcases hb with h | h
    · rw [h]
      rintro u ⟨f, rfl⟩
      exact ⟨mulRightX f, evalWeyl_mulRightX x d hcomm f⟩
    · rw [h]
      rintro u ⟨f, rfl⟩
      exact ⟨mulRightD f, evalWeyl_mulRightD x d f⟩
  have haM : a ∈ M := hadj ha
  simpa [S] using haM 1 hS_one

private lemma evalWeyl_of_totalDeg_eq_zero (x d : D) {f : (ℕ × ℕ) →₀ ℂ} (h0 : totalDeg f = 0) :
    evalWeyl x d f = algebraMap ℂ D (f (0, 0)) := by
  have hsub : f.support ⊆ {(0, 0)} := by
    intro p hp
    have hle : p.1 + p.2 ≤ 0 := h0 ▸ Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hp
    exact Finset.mem_singleton.mpr (Prod.ext (by omega) (by omega))
  have heq : f = Finsupp.single (0, 0) (f (0, 0)) := by
    ext p
    by_cases hp : p = (0, 0)
    · subst hp; simp
    · rw [Finsupp.single_apply, if_neg (Ne.symm hp)]
      by_contra hne
      exact hp (Finset.mem_singleton.mp (hsub (Finsupp.mem_support_iff.mpr hne)))
  conv_lhs => rw [heq]
  simp [evalWeyl_single]

private lemma evalWeyl_injective (x d : D) (hcomm : d * x - x * d = 1) :
    Function.Injective (evalWeyl x d) := by
  have hker : ∀ n : ℕ, ∀ f : (ℕ × ℕ) →₀ ℂ, totalDeg f = n → evalWeyl x d f = 0 → f = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hn hzero
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have hval := evalWeyl_of_totalDeg_eq_zero x d hn
        rw [hzero] at hval
        have hc0 : f (0, 0) = 0 := (algebraMap ℂ D).injective (by rw [map_zero]; exact hval.symm)
        ext p
        by_cases hp : p = (0, 0)
        · subst hp; simp [hc0]
        · by_contra hne
          have hle : p.1 + p.2 ≤ 0 :=
            hn ▸ Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) (Finsupp.mem_support_iff.mpr hne)
          exact hp (Prod.ext (by omega) (by omega))
      · rcases exists_deriv_ne_zero (hn ▸ hpos) with hd | hx
        · exfalso
          have hdz : evalWeyl x d (derivD f) = 0 := by
            rw [evalWeyl_derivD x d hcomm, hzero, zero_mul, mul_zero, sub_self]
          exact hd (ih _ (hn ▸ totalDeg_derivD_lt (hn ▸ hpos)) (derivD f) rfl hdz)
        · exfalso
          have hxz : evalWeyl x d (derivX f) = 0 := by
            rw [evalWeyl_derivX x d hcomm, hzero, mul_zero, zero_mul, sub_self]
          exact hx (ih _ (hn ▸ totalDeg_derivX_lt (hn ▸ hpos)) (derivX f) rfl hxz)
  intro f g hfg
  have hsub : evalWeyl x d (f - g) = 0 := by
    have h1 : evalWeyl x d (f - g) + evalWeyl x d g = evalWeyl x d f := by
      rw [← evalWeyl_add, sub_add_cancel]
    rw [hfg] at h1
    exact add_right_cancel (h1.trans (zero_add _).symm)
  exact sub_eq_zero.mp (hker _ (f - g) rfl hsub)

private lemma evalWeyl_ne_zero (x d : D) (hcomm : d * x - x * d = 1)
    {f : (ℕ × ℕ) →₀ ℂ} (hf : f ≠ 0) : evalWeyl x d f ≠ 0 := by
  intro h0
  exact hf (evalWeyl_injective x d hcomm (h0.trans (evalWeyl_zero x d).symm))

private lemma exists_frac_finsupp (x d : D) (hcomm : d * x - x * d = 1)
    (hfrac : ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({x, d} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({x, d} : Set D), b ≠ 0 ∧ z = a * b⁻¹)
    (z : D) :
    ∃ p : ((ℕ × ℕ) →₀ ℂ) × ((ℕ × ℕ) →₀ ℂ),
      p.2 ≠ 0 ∧ z = evalWeyl x d p.1 * (evalWeyl x d p.2)⁻¹ := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac z
  obtain ⟨f, rfl⟩ := mem_range_evalWeyl_of_mem_adjoin x d hcomm ha
  obtain ⟨g, rfl⟩ := mem_range_evalWeyl_of_mem_adjoin x d hcomm hb
  refine ⟨(f, g), ?_, rfl⟩
  intro hg0
  dsimp only at hg0
  exact hb0 (by rw [hg0, evalWeyl_zero])

private lemma right_ore (x d : D) (hcomm : d * x - x * d = 1)
    (hfrac : ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({x, d} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({x, d} : Set D), b ≠ 0 ∧ z = a * b⁻¹)
    (f₁ f₂ : (ℕ × ℕ) →₀ ℂ) (hf₂ : f₂ ≠ 0) :
    ∃ u v : (ℕ × ℕ) →₀ ℂ, u ≠ 0 ∧ mulWeyl f₁ u = mulWeyl f₂ v := by
  obtain ⟨⟨v, u⟩, hu0, heq⟩ :=
    exists_frac_finsupp x d hcomm hfrac ((evalWeyl x d f₂)⁻¹ * evalWeyl x d f₁)
  refine ⟨u, v, hu0, ?_⟩
  apply evalWeyl_injective x d hcomm
  rw [evalWeyl_mulWeyl x d hcomm, evalWeyl_mulWeyl x d hcomm]
  have hf₂0 : evalWeyl x d f₂ ≠ 0 := evalWeyl_ne_zero x d hcomm hf₂
  have hu0' : evalWeyl x d u ≠ 0 := evalWeyl_ne_zero x d hcomm hu0
  calc evalWeyl x d f₁ * evalWeyl x d u
      = evalWeyl x d f₂ * ((evalWeyl x d f₂)⁻¹ * evalWeyl x d f₁) * evalWeyl x d u := by
          rw [← mul_assoc, mul_inv_cancel₀ hf₂0, one_mul]
    _ = evalWeyl x d f₂ * (evalWeyl x d v * (evalWeyl x d u)⁻¹) * evalWeyl x d u := by
          rw [heq]
    _ = evalWeyl x d f₂ * evalWeyl x d v := by
          rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hu0', mul_one]

end WeylEval

section WeylIso

variable {D E : Type} [DivisionRing D] [Algebra ℂ D] [DivisionRing E] [Algebra ℂ E]

private lemma frac_well_defined
    (xD dD : D) (hcommD : dD * xD - xD * dD = 1)
    (hfracD : ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({xD, dD} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({xD, dD} : Set D), b ≠ 0 ∧ z = a * b⁻¹)
    (xE dE : E) (hcommE : dE * xE - xE * dE = 1)
    {f₁ g₁ f₂ g₂ : (ℕ × ℕ) →₀ ℂ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (heq : evalWeyl xD dD f₁ * (evalWeyl xD dD g₁)⁻¹ =
      evalWeyl xD dD f₂ * (evalWeyl xD dD g₂)⁻¹) :
    evalWeyl xE dE f₁ * (evalWeyl xE dE g₁)⁻¹ =
      evalWeyl xE dE f₂ * (evalWeyl xE dE g₂)⁻¹ := by
  obtain ⟨u, v, hu0, hguv⟩ := right_ore xD dD hcommD hfracD g₁ g₂ hg₂
  have hg₁D : evalWeyl xD dD g₁ ≠ 0 := evalWeyl_ne_zero xD dD hcommD hg₁
  have hg₂D : evalWeyl xD dD g₂ ≠ 0 := evalWeyl_ne_zero xD dD hcommD hg₂
  have huD : evalWeyl xD dD u ≠ 0 := evalWeyl_ne_zero xD dD hcommD hu0
  have hv0 : v ≠ 0 := by
    intro hv
    have h0 : evalWeyl xD dD (mulWeyl g₁ u) = 0 := by
      rw [hguv, hv, mulWeyl_zero, evalWeyl_zero]
    rw [evalWeyl_mulWeyl xD dD hcommD] at h0
    exact mul_ne_zero hg₁D huD h0
  have hfuv : mulWeyl f₁ u = mulWeyl f₂ v := by
    apply evalWeyl_injective xD dD hcommD
    rw [evalWeyl_mulWeyl xD dD hcommD, evalWeyl_mulWeyl xD dD hcommD]
    have hgeD : evalWeyl xD dD g₁ * evalWeyl xD dD u = evalWeyl xD dD g₂ * evalWeyl xD dD v := by
      rw [← evalWeyl_mulWeyl xD dD hcommD, ← evalWeyl_mulWeyl xD dD hcommD, hguv]
    calc evalWeyl xD dD f₁ * evalWeyl xD dD u
        = evalWeyl xD dD f₁ * (evalWeyl xD dD g₁)⁻¹ * (evalWeyl xD dD g₁ * evalWeyl xD dD u) := by
            rw [mul_assoc, ← mul_assoc (evalWeyl xD dD g₁)⁻¹, inv_mul_cancel₀ hg₁D, one_mul]
      _ = evalWeyl xD dD f₂ * (evalWeyl xD dD g₂)⁻¹ * (evalWeyl xD dD g₂ * evalWeyl xD dD v) := by
            rw [heq, hgeD]
      _ = evalWeyl xD dD f₂ * evalWeyl xD dD v := by
            rw [mul_assoc, ← mul_assoc (evalWeyl xD dD g₂)⁻¹, inv_mul_cancel₀ hg₂D, one_mul]
  have hgeE : evalWeyl xE dE g₁ * evalWeyl xE dE u = evalWeyl xE dE g₂ * evalWeyl xE dE v := by
    rw [← evalWeyl_mulWeyl xE dE hcommE, ← evalWeyl_mulWeyl xE dE hcommE, hguv]
  have hfeE : evalWeyl xE dE f₁ * evalWeyl xE dE u = evalWeyl xE dE f₂ * evalWeyl xE dE v := by
    rw [← evalWeyl_mulWeyl xE dE hcommE, ← evalWeyl_mulWeyl xE dE hcommE, hfuv]
  have huE : evalWeyl xE dE u ≠ 0 := evalWeyl_ne_zero xE dE hcommE hu0
  have hvE : evalWeyl xE dE v ≠ 0 := evalWeyl_ne_zero xE dE hcommE hv0
  calc evalWeyl xE dE f₁ * (evalWeyl xE dE g₁)⁻¹
      = (evalWeyl xE dE f₁ * evalWeyl xE dE u) * (evalWeyl xE dE g₁ * evalWeyl xE dE u)⁻¹ := by
          rw [mul_inv_rev, ← mul_assoc, mul_assoc (evalWeyl xE dE f₁), mul_inv_cancel₀ huE, mul_one]
    _ = (evalWeyl xE dE f₂ * evalWeyl xE dE v) * (evalWeyl xE dE g₂ * evalWeyl xE dE v)⁻¹ := by
          rw [hfeE, hgeE]
    _ = evalWeyl xE dE f₂ * (evalWeyl xE dE g₂)⁻¹ := by
          rw [mul_inv_rev, ← mul_assoc, mul_assoc (evalWeyl xE dE f₂), mul_inv_cancel₀ hvE, mul_one]

private noncomputable def weylHom
    (xD dD : D) (hcommD : dD * xD - xD * dD = 1)
    (hfracD : ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({xD, dD} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({xD, dD} : Set D), b ≠ 0 ∧ z = a * b⁻¹)
    (xE dE : E) (hcommE : dE * xE - xE * dE = 1) : D →ₐ[ℂ] E := by
  let toFun : D → E := fun z =>
    let p := Classical.choose (exists_frac_finsupp xD dD hcommD hfracD z)
    evalWeyl xE dE p.1 * (evalWeyl xE dE p.2)⁻¹
  have htoFun : ∀ (f g : (ℕ × ℕ) →₀ ℂ), g ≠ 0 →
      toFun (evalWeyl xD dD f * (evalWeyl xD dD g)⁻¹) =
        evalWeyl xE dE f * (evalWeyl xE dE g)⁻¹ := by
    intro f g hg
    dsimp only [toFun]
    set p := Classical.choose (exists_frac_finsupp xD dD hcommD hfracD
      (evalWeyl xD dD f * (evalWeyl xD dD g)⁻¹))
    have hp := Classical.choose_spec (exists_frac_finsupp xD dD hcommD hfracD
      (evalWeyl xD dD f * (evalWeyl xD dD g)⁻¹))
    exact frac_well_defined xD dD hcommD hfracD xE dE hcommE hp.1 hg hp.2.symm
  have hone : (Finsupp.single (0, 0) (1 : ℂ)) ≠ 0 := by simp
  refine
    { toFun := toFun
      map_one' := by
        have h1 : (1 : D) = evalWeyl xD dD (Finsupp.single (0, 0) 1) *
            (evalWeyl xD dD (Finsupp.single (0, 0) 1))⁻¹ := by
          simp [evalWeyl_single]
        rw [h1, htoFun _ _ hone]
        simp [evalWeyl_single]
      map_zero' := by
        have h0 : (0 : D) = evalWeyl xD dD 0 *
            (evalWeyl xD dD (Finsupp.single (0, 0) 1))⁻¹ := by
          simp [evalWeyl_zero]
        rw [h0, htoFun _ _ hone]
        simp [evalWeyl_zero]
      commutes' := fun c => by
        have hc : algebraMap ℂ D c = evalWeyl xD dD (Finsupp.single (0, 0) c) *
            (evalWeyl xD dD (Finsupp.single (0, 0) 1))⁻¹ := by
          simp [evalWeyl_single]
        rw [hc, htoFun _ _ hone]
        simp [evalWeyl_single]
      map_add' := fun z₁ z₂ => by
        obtain ⟨⟨f₁, g₁⟩, hg₁, rfl⟩ := exists_frac_finsupp xD dD hcommD hfracD z₁
        obtain ⟨⟨f₂, g₂⟩, hg₂, rfl⟩ := exists_frac_finsupp xD dD hcommD hfracD z₂
        obtain ⟨u, v, hu0, hguv⟩ := right_ore xD dD hcommD hfracD g₁ g₂ hg₂
        have hg₁D : evalWeyl xD dD g₁ ≠ 0 := evalWeyl_ne_zero xD dD hcommD hg₁
        have huD : evalWeyl xD dD u ≠ 0 := evalWeyl_ne_zero xD dD hcommD hu0
        have hv0 : v ≠ 0 := by
          intro hv
          have h0 : evalWeyl xD dD (mulWeyl g₁ u) = 0 := by
            rw [hguv, hv, mulWeyl_zero, evalWeyl_zero]
          rw [evalWeyl_mulWeyl xD dD hcommD] at h0
          exact mul_ne_zero hg₁D huD h0
        have hgu0 : mulWeyl g₁ u ≠ 0 := by
          intro h0
          have he := congrArg (evalWeyl xD dD) h0
          rw [evalWeyl_mulWeyl xD dD hcommD, evalWeyl_zero] at he
          exact mul_ne_zero hg₁D huD he
        have hvD : evalWeyl xD dD v ≠ 0 := evalWeyl_ne_zero xD dD hcommD hv0
        have huE : evalWeyl xE dE u ≠ 0 := evalWeyl_ne_zero xE dE hcommE hu0
        have hvE : evalWeyl xE dE v ≠ 0 := evalWeyl_ne_zero xE dE hcommE hv0
        have hgeD : evalWeyl xD dD (mulWeyl g₁ u) = evalWeyl xD dD g₂ * evalWeyl xD dD v := by
          rw [hguv, evalWeyl_mulWeyl xD dD hcommD]
        have hgeE : evalWeyl xE dE (mulWeyl g₁ u) = evalWeyl xE dE g₂ * evalWeyl xE dE v := by
          rw [hguv, evalWeyl_mulWeyl xE dE hcommE]
        have hsumD : evalWeyl xD dD f₁ * (evalWeyl xD dD g₁)⁻¹ +
            evalWeyl xD dD f₂ * (evalWeyl xD dD g₂)⁻¹ =
            evalWeyl xD dD (mulWeyl f₁ u + mulWeyl f₂ v) *
              (evalWeyl xD dD (mulWeyl g₁ u))⁻¹ := by
          rw [evalWeyl_add, add_mul]
          congr 1
          · rw [evalWeyl_mulWeyl xD dD hcommD, evalWeyl_mulWeyl xD dD hcommD, mul_inv_rev,
              ← mul_assoc, mul_assoc (evalWeyl xD dD f₁), mul_inv_cancel₀ huD, mul_one]
          · rw [evalWeyl_mulWeyl xD dD hcommD, hgeD, mul_inv_rev, ← mul_assoc,
              mul_assoc (evalWeyl xD dD f₂), mul_inv_cancel₀ hvD, mul_one]
        rw [hsumD, htoFun _ _ hgu0, htoFun _ _ hg₁, htoFun _ _ hg₂]
        rw [evalWeyl_add, add_mul]
        congr 1
        · rw [evalWeyl_mulWeyl xE dE hcommE, evalWeyl_mulWeyl xE dE hcommE, mul_inv_rev,
            ← mul_assoc, mul_assoc (evalWeyl xE dE f₁), mul_inv_cancel₀ huE, mul_one]
        · rw [evalWeyl_mulWeyl xE dE hcommE, hgeE, mul_inv_rev, ← mul_assoc,
            mul_assoc (evalWeyl xE dE f₂), mul_inv_cancel₀ hvE, mul_one]
      map_mul' := fun z₁ z₂ => by
        obtain ⟨⟨f₁, g₁⟩, hg₁, rfl⟩ := exists_frac_finsupp xD dD hcommD hfracD z₁
        obtain ⟨⟨f₂, g₂⟩, hg₂, rfl⟩ := exists_frac_finsupp xD dD hcommD hfracD z₂
        obtain ⟨u, v, hu0, hfg⟩ := right_ore xD dD hcommD hfracD f₂ g₁ hg₁
        have hg₁D : evalWeyl xD dD g₁ ≠ 0 := evalWeyl_ne_zero xD dD hcommD hg₁
        have hg₂D : evalWeyl xD dD g₂ ≠ 0 := evalWeyl_ne_zero xD dD hcommD hg₂
        have huD : evalWeyl xD dD u ≠ 0 := evalWeyl_ne_zero xD dD hcommD hu0
        have hg₁E : evalWeyl xE dE g₁ ≠ 0 := evalWeyl_ne_zero xE dE hcommE hg₁
        have huE : evalWeyl xE dE u ≠ 0 := evalWeyl_ne_zero xE dE hcommE hu0
        have hgu0 : mulWeyl g₂ u ≠ 0 := by
          intro h0
          have he := congrArg (evalWeyl xD dD) h0
          rw [evalWeyl_mulWeyl xD dD hcommD, evalWeyl_zero] at he
          exact mul_ne_zero hg₂D huD he
        have hswapD : (evalWeyl xD dD g₁)⁻¹ * evalWeyl xD dD f₂ =
            evalWeyl xD dD v * (evalWeyl xD dD u)⁻¹ := by
          have he : evalWeyl xD dD f₂ * evalWeyl xD dD u = evalWeyl xD dD g₁ * evalWeyl xD dD v := by
            rw [← evalWeyl_mulWeyl xD dD hcommD, ← evalWeyl_mulWeyl xD dD hcommD, hfg]
          calc (evalWeyl xD dD g₁)⁻¹ * evalWeyl xD dD f₂
              = (evalWeyl xD dD g₁)⁻¹ * (evalWeyl xD dD f₂ * evalWeyl xD dD u) *
                  (evalWeyl xD dD u)⁻¹ := by
                  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ huD, mul_one]
            _ = (evalWeyl xD dD g₁)⁻¹ * (evalWeyl xD dD g₁ * evalWeyl xD dD v) *
                  (evalWeyl xD dD u)⁻¹ := by rw [he]
            _ = evalWeyl xD dD v * (evalWeyl xD dD u)⁻¹ := by
                  rw [← mul_assoc (evalWeyl xD dD g₁)⁻¹, inv_mul_cancel₀ hg₁D, one_mul]
        have hswapE : (evalWeyl xE dE g₁)⁻¹ * evalWeyl xE dE f₂ =
            evalWeyl xE dE v * (evalWeyl xE dE u)⁻¹ := by
          have he : evalWeyl xE dE f₂ * evalWeyl xE dE u = evalWeyl xE dE g₁ * evalWeyl xE dE v := by
            rw [← evalWeyl_mulWeyl xE dE hcommE, ← evalWeyl_mulWeyl xE dE hcommE, hfg]
          calc (evalWeyl xE dE g₁)⁻¹ * evalWeyl xE dE f₂
              = (evalWeyl xE dE g₁)⁻¹ * (evalWeyl xE dE f₂ * evalWeyl xE dE u) *
                  (evalWeyl xE dE u)⁻¹ := by
                  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ huE, mul_one]
            _ = (evalWeyl xE dE g₁)⁻¹ * (evalWeyl xE dE g₁ * evalWeyl xE dE v) *
                  (evalWeyl xE dE u)⁻¹ := by rw [he]
            _ = evalWeyl xE dE v * (evalWeyl xE dE u)⁻¹ := by
                  rw [← mul_assoc (evalWeyl xE dE g₁)⁻¹, inv_mul_cancel₀ hg₁E, one_mul]
        have hmulD : evalWeyl xD dD f₁ * (evalWeyl xD dD g₁)⁻¹ *
            (evalWeyl xD dD f₂ * (evalWeyl xD dD g₂)⁻¹) =
            evalWeyl xD dD (mulWeyl f₁ v) * (evalWeyl xD dD (mulWeyl g₂ u))⁻¹ := by
          rw [evalWeyl_mulWeyl xD dD hcommD, evalWeyl_mulWeyl xD dD hcommD, mul_inv_rev]
          calc evalWeyl xD dD f₁ * (evalWeyl xD dD g₁)⁻¹ *
                (evalWeyl xD dD f₂ * (evalWeyl xD dD g₂)⁻¹)
              = evalWeyl xD dD f₁ * ((evalWeyl xD dD g₁)⁻¹ * evalWeyl xD dD f₂) *
                  (evalWeyl xD dD g₂)⁻¹ := by simp only [mul_assoc]
            _ = evalWeyl xD dD f₁ * (evalWeyl xD dD v * (evalWeyl xD dD u)⁻¹) *
                  (evalWeyl xD dD g₂)⁻¹ := by rw [hswapD]
            _ = evalWeyl xD dD f₁ * evalWeyl xD dD v *
                  ((evalWeyl xD dD u)⁻¹ * (evalWeyl xD dD g₂)⁻¹) := by simp only [mul_assoc]
        rw [hmulD, htoFun _ _ hgu0, htoFun _ _ hg₁, htoFun _ _ hg₂]
        rw [evalWeyl_mulWeyl xE dE hcommE, evalWeyl_mulWeyl xE dE hcommE, mul_inv_rev]
        calc evalWeyl xE dE f₁ * evalWeyl xE dE v *
              ((evalWeyl xE dE u)⁻¹ * (evalWeyl xE dE g₂)⁻¹)
            = evalWeyl xE dE f₁ * (evalWeyl xE dE v * (evalWeyl xE dE u)⁻¹) *
                (evalWeyl xE dE g₂)⁻¹ := by simp only [mul_assoc]
          _ = evalWeyl xE dE f₁ * ((evalWeyl xE dE g₁)⁻¹ * evalWeyl xE dE f₂) *
                (evalWeyl xE dE g₂)⁻¹ := by rw [← hswapE]
          _ = evalWeyl xE dE f₁ * (evalWeyl xE dE g₁)⁻¹ *
                (evalWeyl xE dE f₂ * (evalWeyl xE dE g₂)⁻¹) := by simp only [mul_assoc] }

private lemma weylHom_apply_frac
    (xD dD : D) (hcommD : dD * xD - xD * dD = 1)
    (hfracD : ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({xD, dD} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({xD, dD} : Set D), b ≠ 0 ∧ z = a * b⁻¹)
    (xE dE : E) (hcommE : dE * xE - xE * dE = 1)
    (f g : (ℕ × ℕ) →₀ ℂ) (hg : g ≠ 0) :
    weylHom xD dD hcommD hfracD xE dE hcommE (evalWeyl xD dD f * (evalWeyl xD dD g)⁻¹) =
      evalWeyl xE dE f * (evalWeyl xE dE g)⁻¹ := by
  change evalWeyl xE dE _ * (evalWeyl xE dE _)⁻¹ = _
  have hp := Classical.choose_spec (exists_frac_finsupp xD dD hcommD hfracD
    (evalWeyl xD dD f * (evalWeyl xD dD g)⁻¹))
  exact frac_well_defined xD dD hcommD hfracD xE dE hcommE hp.1 hg hp.2.symm

end WeylIso

end OMA.Proof_mo_458772_R1_H1

theorem OMA.solution : OMA.R_mo_458772_R1.H1 := by
  intro D E _ _ _ _ hD hE
  obtain ⟨xD, dD, hcommD, hfracD⟩ := hD
  obtain ⟨xE, dE, hcommE, hfracE⟩ := hE
  let φ : D →ₐ[ℂ] E := OMA.Proof_mo_458772_R1_H1.weylHom xD dD hcommD hfracD xE dE hcommE
  let ψ : E →ₐ[ℂ] D := OMA.Proof_mo_458772_R1_H1.weylHom xE dE hcommE hfracE xD dD hcommD
  refine ⟨AlgEquiv.ofAlgHom φ ψ ?_ ?_⟩
  · ext w
    obtain ⟨⟨f, g⟩, hg, rfl⟩ :=
      OMA.Proof_mo_458772_R1_H1.exists_frac_finsupp xE dE hcommE hfracE w
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ]
    rw [OMA.Proof_mo_458772_R1_H1.weylHom_apply_frac xE dE hcommE hfracE xD dD hcommD f g hg,
      OMA.Proof_mo_458772_R1_H1.weylHom_apply_frac xD dD hcommD hfracD xE dE hcommE f g hg]
  · ext z
    obtain ⟨⟨f, g⟩, hg, rfl⟩ :=
      OMA.Proof_mo_458772_R1_H1.exists_frac_finsupp xD dD hcommD hfracD z
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ]
    rw [OMA.Proof_mo_458772_R1_H1.weylHom_apply_frac xD dD hcommD hfracD xE dE hcommE f g hg,
      OMA.Proof_mo_458772_R1_H1.weylHom_apply_frac xE dE hcommE hfracE xD dD hcommD f g hg]
