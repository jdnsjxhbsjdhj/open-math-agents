import OMAStatements.S_mo_381343
import Mathlib

namespace OMA_Helpers
open MeasureTheory Matrix OMA.S_mo_381343

variable {N : ℕ} {E P A : Type}

/-- entrywise derivative -/
def HD (f : ℝ → Matrix (Fin N) (Fin N) ℂ) (f' : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => f s i j) (f' i j) t

theorem HD.mul {f g : ℝ → Matrix (Fin N) (Fin N) ℂ} {f' g' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hf : HD f f' t) (hg : HD g g' t) : HD (fun s => f s * g s) (f' * g t + f t * g') t := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hf i k).mul (hg k j)

theorem HD.add {f g : ℝ → Matrix (Fin N) (Fin N) ℂ} {f' g' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hf : HD f f' t) (hg : HD g g' t) : HD (fun s => f s + g s) (f' + g') t :=
  fun i j => (hf i j).add (hg i j)

theorem HD.const (M : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : HD (fun _ => M) 0 t :=
  fun i j => hasDerivAt_const t (M i j)

theorem HD.letter {U : ℝ → E → Matrix (Fin N) (Fin N) ℂ} {V : E → Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (h : ∀ e, HD (fun s => U s e) (V e) t) (l : E × Bool) :
    HD (fun s => letter (U s) l) (letter V l) t := by
  intro i j
  unfold OMA.S_mo_381343.letter
  cases l.2
  · simpa using (h l.1 j i).star
  · simpa using h l.1 i j

section
open scoped Matrix.Norms.Operator
theorem HD.exp (X : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HD (fun s => NormedSpace.exp (s • X)) (X * NormedSpace.exp (t • X)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t
  intro i j
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) j
end

/-- derivative of hol -/
def dhol (U V : E → Matrix (Fin N) (Fin N) ℂ) : List (E × Bool) → Matrix (Fin N) (Fin N) ℂ
  | [] => 0
  | l :: w => letter V l * hol U w + letter U l * dhol U V w

theorem HD.hol {U : ℝ → E → Matrix (Fin N) (Fin N) ℂ} {V : E → Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (h : ∀ e, HD (fun s => U s e) (V e) t) (w : List (E × Bool)) :
    HD (fun s => hol (U s) w) (dhol (U t) V w) t := by
  induction w with
  | nil => exact HD.const 1 t
  | cons l w ih => exact (HD.letter h l).mul ih

theorem HD.dhol (U : E → Matrix (Fin N) (Fin N) ℂ) {V : ℝ → E → Matrix (Fin N) (Fin N) ℂ}
    {V' : E → Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (h : ∀ e, HD (fun s => V s e) (V' e) t) (w : List (E × Bool)) :
    HD (fun s => dhol U (V s) w) (dhol U V' w) t := by
  induction w with
  | nil => exact HD.const 0 t
  | cons l w ih =>
    have := ((HD.letter h l).mul (HD.const (OMA.S_mo_381343.hol U w) t)).add
      ((HD.const (OMA.S_mo_381343.letter U l) t).mul ih)
    simpa [OMA_Helpers.dhol] using this

theorem letter_add (V W : E → Matrix (Fin N) (Fin N) ℂ) (l : E × Bool) :
    letter (V + W) l = letter V l + letter W l := by
  unfold letter; split_ifs <;> simp

theorem letter_smul (c : ℝ) (V : E → Matrix (Fin N) (Fin N) ℂ) (l : E × Bool) :
    letter (c • V) l = c • letter V l := by
  unfold letter; split_ifs <;> simp [Matrix.conjTranspose_smul]

theorem dhol_add (U V W : E → Matrix (Fin N) (Fin N) ℂ) (w : List (E × Bool)) :
    dhol U (V + W) w = dhol U V w + dhol U W w := by
  induction w with
  | nil => simp [dhol]
  | cons l w ih => simp only [dhol, ih, letter_add, add_mul, mul_add]; abel

theorem dhol_smul (c : ℝ) (U V : E → Matrix (Fin N) (Fin N) ℂ) (w : List (E × Bool)) :
    dhol U (c • V) w = c • dhol U V w := by
  induction w with
  | nil => simp [dhol]
  | cons l w ih => simp only [dhol, ih, letter_smul, smul_mul_assoc, mul_smul_comm, smul_add]

theorem dhol_self (U : E → Matrix (Fin N) (Fin N) ℂ) (w : List (E × Bool)) :
    dhol U U w = (w.length : ℝ) • hol U w := by
  induction w with
  | nil => simp [dhol]
  | cons l w ih =>
    simp only [dhol, ih, hol, List.length_cons, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
      mul_smul_comm]
    abel

section upd
variable [DecidableEq E]

theorem letter_update_ne (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (M : Matrix (Fin N) (Fin N) ℂ)
    (l : E × Bool) (h : l.1 ≠ e) : letter (Function.update U e M) l = letter U l := by
  simp [letter, Function.update_of_ne h]

theorem letter_single_ne (e : E) (M : Matrix (Fin N) (Fin N) ℂ)
    (l : E × Bool) (h : l.1 ≠ e) : letter (Pi.single e M) l = 0 := by
  simp [letter, Pi.single_eq_of_ne h]

theorem hol_update_ne (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (M : Matrix (Fin N) (Fin N) ℂ)
    (w : List (E × Bool)) (h : e ∉ w.map Prod.fst) : hol (Function.update U e M) w = hol U w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [hol, ih h.2, letter_update_ne U e M l (Ne.symm h.1)]

theorem dhol_single_ne (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (M : Matrix (Fin N) (Fin N) ℂ)
    (w : List (E × Bool)) (h : e ∉ w.map Prod.fst) : dhol U (Pi.single e M) w = 0 := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [dhol, ih h.2, letter_single_ne e M l (Ne.symm h.1), zero_mul, mul_zero, add_zero]

theorem dhol_update (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (M M' : Matrix (Fin N) (Fin N) ℂ)
    (w : List (E × Bool)) (h : (w.map Prod.fst).Nodup) :
    dhol (Function.update U e M) (Pi.single e M') w = dhol U (Pi.single e M') w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases hl : l.1 = e
    · have h1 := h.1
      rw [hl] at h1
      simp only [dhol, hol_update_ne U e M w h1, dhol_single_ne _ e M' w h1, mul_zero]
    · simp only [dhol, ih h.2, letter_single_ne e M' l hl, letter_update_ne U e M l hl, zero_mul]
end upd

/-- derivative of the action, linear in V -/
noncomputable def dS [Fintype P] (β : ℝ) (bd : P → List (E × Bool))
    (U : E → Matrix (Fin N) (Fin N) ℂ) : (E → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℝ] ℝ where
  toFun V := -(β * ∑ p, (trace (dhol U V (bd p))).re)
  map_add' V W := by simp [dhol_add, Finset.sum_add_distrib]; ring
  map_smul' c V := by simp [dhol_smul, Matrix.trace_smul, ← Finset.mul_sum]; ring

theorem HD.retrace {f : ℝ → Matrix (Fin N) (Fin N) ℂ} {f' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hf : HD f f' t) : HasDerivAt (fun s => (trace (f s)).re) (trace f').re t := by
  have : HasDerivAt (fun s => trace (f s)) (trace f') t := by
    unfold Matrix.trace
    exact HasDerivAt.fun_sum fun k _ => hf k k
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t this)

theorem hasDerivAt_wilson [Fintype P] (β : ℝ) (bd : P → List (E × Bool))
    {U : ℝ → E → Matrix (Fin N) (Fin N) ℂ} {V : E → Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (h : ∀ e, HD (fun s => U s e) (V e) t) :
    HasDerivAt (fun s => wilson β bd (U s)) (dS β bd (U t) V) t := by
  have := (HasDerivAt.fun_sum (u := Finset.univ) fun p _ =>
    ((HD.hol h (bd p)).retrace.const_sub (N : ℝ))).const_mul β
  simpa [wilson, dS] using this

theorem hasDerivAt_dS [Fintype P] (β : ℝ) (bd : P → List (E × Bool))
    (U : E → Matrix (Fin N) (Fin N) ℂ) {V : ℝ → E → Matrix (Fin N) (Fin N) ℂ}
    {V' : E → Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (h : ∀ e, HD (fun s => V s e) (V' e) t) :
    HasDerivAt (fun s => dS β bd U (V s)) (dS β bd U V') t :=
  ((HasDerivAt.fun_sum (u := Finset.univ) fun p _ =>
    ((HD.dhol U h (bd p)).retrace)).const_mul β).neg

section mv
variable [DecidableEq E]

theorem HD_move (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (X : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) (e' : E) :
    HD (fun s => move U e (NormedSpace.exp (s • X)) e')
      ((Pi.single e (X * move U e (NormedSpace.exp (t • X)) e) : E → Matrix (Fin N) (Fin N) ℂ) e') t := by
  by_cases h : e' = e
  · subst h
    simpa [move, mul_assoc] using (HD.exp X t).mul (HD.const (U e') t)
  · simpa [move, h] using HD.const (U e') t

theorem move_zero (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (X : Matrix (Fin N) (Fin N) ℂ) :
    move U e (NormedSpace.exp ((0 : ℝ) • X)) = U := by
  simp [move]

theorem grad_eq [Fintype P] (β : ℝ) (bd : P → List (E × Bool)) (X : A → Matrix (Fin N) (Fin N) ℂ)
    (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (a : A) :
    grad (wilson β bd) X U e a = dS β bd U (Pi.single e (X a * U e)) := by
  have := (hasDerivAt_wilson β bd (fun e' => HD_move U e (X a) 0 e')).deriv
  rw [move_zero] at this
  exact this

theorem hasDerivAt_G [Fintype P] (β : ℝ) (bd : P → List (E × Bool))
    (hbd : ∀ p, ((bd p).map Prod.fst).Nodup)
    (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (X : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s => dS β bd (move U e (NormedSpace.exp (s • X)))
        (Pi.single e (X * move U e (NormedSpace.exp (s • X)) e)))
      (dS β bd (move U e (NormedSpace.exp (t • X)))
        (Pi.single e (X * X * move U e (NormedSpace.exp (t • X)) e))) t := by
  have key : ∀ M M', dS β bd (move U e M) (Pi.single e M') = dS β bd U (Pi.single e M') := by
    intro M M'
    simp only [dS, LinearMap.coe_mk, AddHom.coe_mk, move, dhol_update U e _ M' _ (hbd _)]
  simp only [key]
  apply hasDerivAt_dS
  intro e'
  by_cases h : e' = e
  · subst h
    have := (HD.const X t).mul (HD_move U e' X t e')
    simpa [mul_assoc] using this
  · simpa [h] using HD.const (0 : Matrix (Fin N) (Fin N) ℂ) t

theorem sum_L [Fintype P] [Fintype E] [Fintype A] (β C : ℝ) (ℓ : ℕ) (bd : P → List (E × Bool))
    (hbd : ∀ p, (bd p).length = ℓ) (X : A → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∑ a, X a * X a = (-C) • (1 : Matrix (Fin N) (Fin N) ℂ))
    (U : E → Matrix (Fin N) (Fin N) ℂ) :
    ∑ e, ∑ a, dS β bd U (Pi.single e (X a * X a * U e)) =
      C * ℓ * (β * N * Fintype.card P - wilson β bd U) := by
  have h : ∑ e, ∑ a, (Pi.single e (X a * X a * U e) : E → Matrix (Fin N) (Fin N) ℂ) = (-C) • U := by
    funext e'
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single e']
    · simp only [Pi.single_eq_same, ← Finset.sum_mul, hX]
      simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne (Ne.symm hb)]
    · simp
  simp only [← map_sum]
  rw [h, map_smul]
  simp only [dS, LinearMap.coe_mk, AddHom.coe_mk, dhol_self, hbd, wilson, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

theorem part1 [Fintype P] [Fintype E] [Fintype A] (β : ℝ) (bd : P → List (E × Bool))
    (X : A → Matrix (Fin N) (Fin N) ℂ) (U : ℝ → E → Matrix (Fin N) (Fin N) ℂ)
    (hU : IsFlow (wilson β bd) X U) (t : ℝ) :
    HasDerivAt (fun t => wilson β bd (U t)) (-∑ e, ∑ a, grad (wilson β bd) X (U t) e a ^ 2) t := by
  have h := hasDerivAt_wilson β bd (V := fun e => -(∑ a, grad (wilson β bd) X (U t) e a • X a) * U t e)
    (fun e i j => hU t e i j)
  convert h using 1
  have hV : (fun e => -(∑ a, grad (wilson β bd) X (U t) e a • X a) * U t e) =
      ∑ e, ∑ a, (-grad (wilson β bd) X (U t) e a) •
        (Pi.single e (X a * U t e) : E → Matrix (Fin N) (Fin N) ℂ) := by
    funext e'
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single e']
    · simp [Finset.sum_mul]
    · intro b _ hb
      simp [Pi.single_eq_of_ne (Ne.symm hb)]
    · simp
  rw [hV]
  simp only [map_sum, map_smul, ← grad_eq, smul_eq_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by ring
end mv

section cont
variable {T : Type*} [TopologicalSpace T]

theorem cont_letter {U : T → E → Matrix (Fin N) (Fin N) ℂ} (hU : ∀ e, Continuous fun x => U x e)
    (l : E × Bool) : Continuous fun x => letter (U x) l := by
  unfold letter
  cases l.2
  · simpa using (hU l.1).matrix_conjTranspose
  · simpa using hU l.1

theorem cont_hol {U : T → E → Matrix (Fin N) (Fin N) ℂ} (hU : ∀ e, Continuous fun x => U x e)
    (w : List (E × Bool)) : Continuous fun x => hol (U x) w := by
  induction w with
  | nil => exact continuous_const
  | cons l w ih => exact (cont_letter hU l).matrix_mul ih

theorem cont_dhol {U V : T → E → Matrix (Fin N) (Fin N) ℂ} (hU : ∀ e, Continuous fun x => U x e)
    (hV : ∀ e, Continuous fun x => V x e)
    (w : List (E × Bool)) : Continuous fun x => dhol (U x) (V x) w := by
  induction w with
  | nil => exact continuous_const
  | cons l w ih =>
    exact ((cont_letter hV l).matrix_mul (cont_hol hU w)).add ((cont_letter hU l).matrix_mul ih)

theorem cont_wilson [Fintype P] (β : ℝ) (bd : P → List (E × Bool))
    {U : T → E → Matrix (Fin N) (Fin N) ℂ} (hU : ∀ e, Continuous fun x => U x e) :
    Continuous fun x => wilson β bd (U x) := by
  unfold wilson
  exact continuous_const.mul (continuous_finsetSum _ fun p _ =>
    continuous_const.sub (Complex.continuous_re.comp (cont_hol hU (bd p)).matrix_trace))

theorem cont_dS [Fintype P] (β : ℝ) (bd : P → List (E × Bool))
    {U V : T → E → Matrix (Fin N) (Fin N) ℂ} (hU : ∀ e, Continuous fun x => U x e)
    (hV : ∀ e, Continuous fun x => V x e) :
    Continuous fun x => dS β bd (U x) (V x) := by
  exact (continuous_const.mul (continuous_finsetSum _ fun p _ =>
    (Complex.continuous_re.comp (cont_dhol hU hV (bd p)).matrix_trace))).neg
end cont

/-- integration by parts on a compact group -/
theorem int_zero {G : Type*} [TopologicalSpace G] [CompactSpace G] [Group G] [ContinuousMul G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (F F' : G → ℝ) (hF : Continuous F) (hF' : Continuous F') (m : ℝ → G)
    (h : ∀ g s, HasDerivAt (fun s => F (m s * g)) (F' (m s * g)) s) : ∫ g, F' g ∂μ = 0 := by
  obtain ⟨M, hM⟩ := (isCompact_range hF').isBounded.exists_norm_le
  have hM' : ∀ g, ‖F' g‖ ≤ M := fun g => hM _ ⟨g, rfl⟩
  have hint : ∀ f : G → ℝ, Continuous f → Integrable f μ := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ) (x₀ := (0:ℝ))
    (F := fun s g => F (m s * g)) (F' := fun s g => F' (m s * g)) (bound := fun _ => M)
    (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (hint _ (hF.comp (continuous_const.mul continuous_id))).1)
    (hint _ (hF.comp (continuous_const.mul continuous_id)))
    (hint _ (hF'.comp (continuous_const.mul continuous_id))).1
    (Filter.Eventually.of_forall fun g s _ => hM' _)
    (integrable_const M)
    (Filter.Eventually.of_forall fun g s _ => h g s)).2
  simp only [integral_mul_left_eq_self] at key
  exact key.unique (hasDerivAt_const _ _)

theorem cont_link {H : Subgroup (unitaryGroup (Fin N) ℂ)} (e : E) :
    Continuous fun g : E → H => link g e :=
  continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply e))

theorem part2 [Fintype E] [DecidableEq E] [Fintype P] [Fintype A] (β C : ℝ) (ℓ : ℕ) (bd : P → List (E × Bool))
      (H : Subgroup (unitaryGroup (Fin N) ℂ)) [CompactSpace H] (X : A → Matrix (Fin N) (Fin N) ℂ)
      (hbd : ∀ p, ((bd p).map Prod.fst).Nodup ∧ (bd p).length = ℓ)
      (hH : ∀ a (s : ℝ), ∃ h : H, ((h : unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = NormedSpace.exp (s • X a))
      (hX : ∑ a, X a * X a = (-C) • (1 : Matrix (Fin N) (Fin N) ℂ))
      [MeasurableSpace (E → H)] [BorelSpace (E → H)] (μ : Measure (E → H)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
        ∫ g, (∑ e, ∑ a, grad (wilson β bd) X (link g) e a ^ 2) * Real.exp (-wilson β bd (link g)) ∂μ =
          C * ℓ * ∫ g, (β * N * Fintype.card P - wilson β bd (link g)) * Real.exp (-wilson β bd (link g)) ∂μ := by
  have hint : ∀ f : (E → H) → ℝ, Continuous f → Integrable f μ := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have cW : Continuous fun g : E → H => Real.exp (-wilson β bd (link g)) :=
    Real.continuous_exp.comp (cont_wilson β bd cont_link).neg
  have cD : ∀ e (K : Matrix (Fin N) (Fin N) ℂ), Continuous fun g : E → H =>
      dS β bd (link g) (Pi.single e (K * link g e)) := by
    intro e K
    refine cont_dS β bd cont_link fun e' => ?_
    by_cases h : e' = e
    · subst h
      simpa using continuous_const.matrix_mul (cont_link e')
    · simpa [h] using continuous_const
  have cF : ∀ e a, Continuous fun g : E → H => (dS β bd (link g) (Pi.single e (X a * X a * link g e))
      - dS β bd (link g) (Pi.single e (X a * link g e)) ^ 2) * Real.exp (-wilson β bd (link g)) :=
    fun e a => ((cD e _).sub ((cD e _).pow 2)).mul cW
  have hz : ∀ e a, ∫ g : E → H, (dS β bd (link g) (Pi.single e (X a * X a * link g e))
      - dS β bd (link g) (Pi.single e (X a * link g e)) ^ 2) * Real.exp (-wilson β bd (link g)) ∂μ = 0 := by
    intro e a
    choose h hh using hH a
    refine int_zero μ (fun g => dS β bd (link g) (Pi.single e (X a * link g e)) * Real.exp (-wilson β bd (link g)))
      _ ((cD e _).mul cW) (cF e a) (fun s => Pi.mulSingle e (h s)) ?_
    intro g s
    have hl : ∀ s, link (Pi.mulSingle e (h s) * g) = move (link g) e (NormedSpace.exp (s • X a)) := by
      intro s
      funext e'
      by_cases h' : e' = e
      · subst h'
        simp [link, move, hh]
      · simp [link, move, h']
    simp only [hl]
    have h1 := hasDerivAt_G β bd (fun p => (hbd p).1) (link g) e (X a) s
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-wilson β bd (move (link g) e (NormedSpace.exp (s • X a)))))
        (Real.exp (-wilson β bd (move (link g) e (NormedSpace.exp (s • X a)))) *
          -(dS β bd (move (link g) e (NormedSpace.exp (s • X a)))
            (Pi.single e (X a * move (link g) e (NormedSpace.exp (s • X a)) e)))) s :=
      (hasDerivAt_wilson β bd (fun e' => HD_move (link g) e (X a) s e')).neg.exp
    refine HasDerivAt.congr_deriv (h1.mul h2) ?_
    linear_combination (0 : ℝ)
  rw [← integral_const_mul, ← sub_eq_zero, ← integral_sub]
  · have : ∀ g : E → H, (∑ e, ∑ a, grad (wilson β bd) X (link g) e a ^ 2) * Real.exp (-wilson β bd (link g))
        - C * ℓ * ((β * N * Fintype.card P - wilson β bd (link g)) * Real.exp (-wilson β bd (link g))) =
        -∑ e, ∑ a, (dS β bd (link g) (Pi.single e (X a * X a * link g e))
      - dS β bd (link g) (Pi.single e (X a * link g e)) ^ 2) * Real.exp (-wilson β bd (link g)) := by
      intro g
      simp only [← Finset.sum_mul, Finset.sum_sub_distrib]
      rw [sum_L β C ℓ bd (fun p => (hbd p).2) X hX]
      simp only [grad_eq]
      ring
    simp only [this]
    rw [integral_neg, integral_finsetSum _ fun e _ => hint _ (continuous_finsetSum _ fun a _ => cF e a)]
    rw [Finset.sum_eq_zero, neg_zero]
    intro e _
    rw [integral_finsetSum _ fun a _ => hint _ (cF e a)]
    exact Finset.sum_eq_zero fun a _ => hz e a
  · simp only [grad_eq]
    exact hint _ ((continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun a _ => (cD e _).pow 2).mul cW)
  · exact hint _ (continuous_const.mul ((continuous_const.sub (cont_wilson β bd cont_link)).mul cW))

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_381343.main := by
  intro N E P A _ _ _ _ β C ℓ bd H _ X hbd hH hX
  refine ⟨fun U hU t => OMA_Helpers.part1 β bd X U hU t, ?_⟩
  intro _ _ μ _ _
  have h2 := OMA_Helpers.part2 β C ℓ bd H X hbd hH hX μ
  refine ⟨h2, fun Φ hΦ => ?_⟩
  rw [neg_mul, ← h2, ← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have := (OMA_Helpers.part1 β bd X (Φ g) (hΦ g).1 0).deriv
  simp only [this, (hΦ g).2, neg_mul]
