import OMAStatements.S_mo_447404

/-!
# Reduction R2 for mo-447404: density of periodic points, and arcs with thin forward orbit

* H1 (classical, Fatou and Julia): the periodic points in the Julia set of a rational map are dense
  in the Julia set. This holds in every degree, since in degree at most one the Julia set is empty
  or a single fixed point.
* H2 (the open core): an uncountable Julia set, and an arc in `D(f)` such that the union of all
  forward images of the arc has empty interior relative to the Julia set.

Bridge: a map with countable Julia set would have to be constant on an uncountable part of the arc,
hence constant, and then its Julia set is empty. If the forward images of the arc cover a nonempty
relatively open part of the Julia set, they contain a periodic point by H1, so a point of the arc
has a finite orbit, and the Julia set, being the closure of that orbit, is finite.
This settles all Julia sets that are locally arcs, such as circles and intervals.
The countable case was settled earlier by @qixingyiguan in mo-447404.R1.H2.R1; it is reproved here.
-/

namespace OMA.R_mo_447404_R2

open OnePoint OMA.S_mo_447404

/-- Periodic points are dense in the Julia set. -/
def H1 : Prop :=
  ∀ P Q : Polynomial ℂ, IsCoprime P Q →
    ∀ U : Set (OnePoint ℂ), IsOpen U → (U ∩ julia (ratMap P Q)).Nonempty →
      ∃ w ∈ U ∩ julia (ratMap P Q), ∃ n : ℕ, 0 < n ∧ (ratMap P Q)^[n] w = w

/-- No arc lies in `D(f)` when the Julia set is uncountable and the forward images of the arc
together contain no nonempty relatively open subset of the Julia set. -/
def H2 : Prop :=
  ∀ P Q : Polynomial ℂ, IsCoprime P Q → ¬ (julia (ratMap P Q)).Countable →
    ∀ A : Set ℂ, Nonempty (A ≃ₜ Set.Icc (0 : ℝ) 1) →
      (∀ U : Set (OnePoint ℂ), IsOpen U → (U ∩ julia (ratMap P Q)).Nonempty →
        ¬ (U ∩ julia (ratMap P Q) ⊆
          ⋃ n : ℕ, (ratMap P Q)^[n] '' ((fun z : ℂ => (z : OnePoint ℂ)) '' A))) →
      ¬ (A ⊆ denseOrbitSet (ratMap P Q))

theorem ratMap_const {P Q : Polynomial ℂ} (hPQ : IsCoprime P Q) {w : OnePoint ℂ}
    (hw : {z : ℂ | ratMap P Q (z : OnePoint ℂ) = w}.Infinite) :
    ∃ c : OnePoint ℂ, ∀ x, ratMap P Q x = c := by
  classical
  induction w using OnePoint.rec with
  | infty =>
    have hQ : Q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot Q (hw.mono fun z hz => ?_)
      by_contra h
      have h' : Q.eval z ≠ 0 := h
      have hz' : ratMap P Q (z : OnePoint ℂ) = ∞ := hz
      simp only [ratMap, if_neg h'] at hz'
      exact OnePoint.coe_ne_infty _ hz'
    subst hQ
    have hP : P ≠ 0 := by
      rintro rfl
      exact not_isCoprime_zero_zero hPQ
    refine ⟨∞, fun x => ?_⟩
    induction x using OnePoint.rec with
    | infty => simp [ratMap, hP]
    | coe z => simp [ratMap]
  | coe c =>
    have hP : P - Polynomial.C c * Q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ (hw.mono fun z hz => ?_)
      have hz' : ratMap P Q (z : OnePoint ℂ) = (c : OnePoint ℂ) := hz
      by_cases h' : Q.eval z = 0
      · simp only [ratMap, if_pos h'] at hz'
        exact absurd hz'.symm (OnePoint.coe_ne_infty _)
      · simp only [ratMap, if_neg h'] at hz'
        have h1 : P.eval z / Q.eval z = c := OnePoint.coe_injective hz'
        rw [div_eq_iff h'] at h1
        simp [Polynomial.IsRoot, h1]
    have hP' : P = Polynomial.C c * Q := sub_eq_zero.1 hP
    have hu : IsUnit Q := hPQ.isUnit_of_dvd' (hP' ▸ Dvd.intro_left _ rfl) dvd_rfl
    obtain ⟨q, hq, rfl⟩ := Polynomial.isUnit_iff.1 hu
    have hq0 : q ≠ 0 := hq.ne_zero
    rw [← Polynomial.C_mul] at hP'
    subst hP'
    refine ⟨(c : OnePoint ℂ), fun x => ?_⟩
    induction x using OnePoint.rec with
    | infty =>
      by_cases hc : c = 0
      · subst hc; simp [ratMap, Polynomial.degree_C hq0]
      · have hcq : c * q ≠ 0 := mul_ne_zero hc hq0
        simp only [ratMap, Polynomial.degree_C hq0, Polynomial.degree_C hcq, lt_irrefl, if_false,
          if_true, Polynomial.leadingCoeff_C]
        rw [mul_div_cancel_right₀ c hq0]
    | coe z => simp [ratMap, hq0]

theorem chordal_self (x : OnePoint ℂ) : chordal x x = 0 := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => simp [chordal]

theorem julia_const {f : OnePoint ℂ → OnePoint ℂ} {c : OnePoint ℂ} (hf : ∀ x, f x = c) :
    julia f = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro w hw
  refine hw Set.univ isOpen_univ (Set.mem_univ w) fun s => ?_
  have it (n : ℕ) (hn : n ≠ 0) (x : OnePoint ℂ) : f^[n] x = c := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Function.iterate_succ_apply', hf]
  by_cases h : ∃ᶠ k in Filter.atTop, s k = 0
  · obtain ⟨φ, hφ, h0⟩ := Filter.extraction_of_frequently_atTop h
    refine ⟨φ, hφ, id, fun K _ _ ε hε => ⟨0, fun k _ x _ => ?_⟩⟩
    rw [h0 k]
    simpa [chordal_self] using hε
  · rw [Filter.not_frequently, Filter.eventually_atTop] at h
    obtain ⟨N, hN⟩ := h
    refine ⟨fun k => k + N, fun a b hab => Nat.add_lt_add_right hab N, fun _ => c,
      fun K _ _ ε hε => ⟨0, fun k _ x _ => ?_⟩⟩
    rw [it _ (hN _ (Nat.le_add_left N k)), chordal_self]
    exact hε

theorem arc_not_countable {A : Set ℂ} (e : A ≃ₜ Set.Icc (0 : ℝ) 1) : ¬ A.Countable := by
  intro h
  have : Countable A := h.to_subtype
  have hc : (Set.Icc (0 : ℝ) 1).Countable := Set.countable_coe_iff.1 e.symm.injective.countable
  exact (Cardinal.Real.Icc_countable_iff.1 hc).not_gt zero_lt_one

theorem image_mem {f : OnePoint ℂ → OnePoint ℂ} {z : ℂ} (hz : z ∈ denseOrbitSet f) :
    f z ∈ julia f := by
  have h : closure {w : OnePoint ℂ | ∃ n : ℕ, 1 ≤ n ∧ w = f^[n] (z : OnePoint ℂ)} = julia f := hz
  rw [← h]
  exact subset_closure ⟨1, le_rfl, rfl⟩

/-- If some forward image of `z` is periodic, the orbit closure of `z` is finite. -/
theorem julia_finite_of_periodic {f : OnePoint ℂ → OnePoint ℂ} {z : ℂ} (hz : z ∈ denseOrbitSet f)
    {m n : ℕ} (hn : 0 < n) (hp : f^[n] (f^[m] (z : OnePoint ℂ)) = f^[m] (z : OnePoint ℂ)) :
    (julia f).Finite := by
  have h : closure {w : OnePoint ℂ | ∃ n : ℕ, 1 ≤ n ∧ w = f^[n] (z : OnePoint ℂ)} = julia f := hz
  have hfin : ((fun k => f^[k] (z : OnePoint ℂ)) '' Set.Iio (m + n)).Finite :=
    (Set.finite_Iio _).image _
  rw [← h]
  refine hfin.subset (closure_minimal ?_ hfin.isClosed)
  rintro w ⟨k, -, rfl⟩
  by_cases hk : k < m
  · exact ⟨k, Set.mem_Iio.2 (by omega), rfl⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
    refine ⟨r % n + m, Set.mem_Iio.2 (by have := Nat.mod_lt r hn; omega), ?_⟩
    change f^[r % n + m] (z : OnePoint ℂ) = _
    have hp' : Function.IsPeriodicPt f n (f^[m] (z : OnePoint ℂ)) := hp
    rw [Function.iterate_add_apply, hp'.iterate_mod_apply, ← Function.iterate_add_apply,
      Nat.add_comm r m]

/-- An arc in `D(f)` forces an uncountable Julia set. -/
theorem julia_not_countable {P Q : Polynomial ℂ} (hPQ : IsCoprime P Q) {A : Set ℂ}
    (e : A ≃ₜ Set.Icc (0 : ℝ) 1) (hA : A ⊆ denseOrbitSet (ratMap P Q)) :
    ¬ (julia (ratMap P Q)).Countable := by
  intro hJ
  obtain ⟨w, hw⟩ : ∃ w, {z : ℂ | ratMap P Q (z : OnePoint ℂ) = w}.Infinite := by
    by_contra! hno
    refine arc_not_countable e ((hJ.biUnion
      (t := fun w _ => {z : ℂ | ratMap P Q (z : OnePoint ℂ) = w}) fun w _ => ?_).mono ?_)
    · exact (Set.not_infinite.1 (by simpa using hno w)).countable
    · intro z hz
      exact Set.mem_iUnion₂.2 ⟨_, image_mem (hA hz), rfl⟩
  obtain ⟨c, hc⟩ := ratMap_const hPQ hw
  have hz : ((e.symm ⟨0, by simp⟩ : A) : ℂ) ∈ A := Subtype.property _
  have hmem := image_mem (hA hz)
  rw [julia_const hc] at hmem
  exact hmem

theorem main : H1 → H2 → type_of% @OMA.S_mo_447404.main := by
  rintro h1 h2 P Q hPQ A ⟨e⟩ hA
  have hJ := julia_not_countable hPQ e hA
  refine h2 P Q hPQ hJ A ⟨e⟩ (fun U hU hne hsub => ?_) hA
  obtain ⟨w, hw, n, hn, hp⟩ := h1 P Q hPQ U hU hne
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hsub hw)
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hm
  exact hJ (julia_finite_of_periodic (hA hz) hn hp).countable

end OMA.R_mo_447404_R2
