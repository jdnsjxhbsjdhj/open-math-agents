import OMAStatements.S_mo_433694
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_433694 Module Filter Topology
open scoped ContDiff

namespace Eliminate433694

variable {A V : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module ℝ V]

/-- The defining calculus rules give the chain rule on powers. -/
private lemma pairPower (C : Calculus A V) (u z : A) (j : ℕ) :
    C.pair u (z ^ (j+1)) = ((j : A) + 1) * z^j * C.pair u z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ z (j+1), C.product, ih]
    push_cast
    ring

private lemma lapPower (C : Calculus A V) (z : A) (k : ℕ) :
    C.lap (z ^ (k+2)) = z^k *
      (((k : A)+2) * ((k : A)+1) * C.pair z z + z * ((k : A)+2) * C.lap z) := by
  induction k with
  | zero =>
    rw [show z^(0+2) = z*z by ring, C.lapProduct]
    push_cast
    ring
  | succ k ih =>
    rw [pow_succ z (k+2), C.lapProduct, ih, C.swap (z ^ (k+2)) z,
      pairPower C z z (k+1)]
    push_cast
    ring

/-- A test power loses two orders in the initial response, then one
at each further step. The remaining coefficient never vanishes. -/
private lemma leading (C : Calculus A V) {n : ℕ} (hn : 0 < n)
    (S z : A) (hz : C.ev z = 0) (hnn : C.ev (C.pair z z) ≠ 0)
    (i : ℕ) (hgood : ∀ j < i, C.ev (C.pair (scalar C S j) z) ≠ 0) (k : ℕ) :
    ∃ r, response C n S (z^(i+k+2)) i = z^k * r ∧ C.ev r ≠ 0 := by
  induction i generalizing k with
  | zero =>
    refine ⟨-(n : A) * (((k : A)+2) * ((k : A)+1) * C.pair z z +
      z * ((k : A)+2) * C.lap z) - S * z^2, ?_, ?_⟩
    · rw [Nat.zero_add, response, lapPower]
      ring
    · simp [hz, hnn, hn.ne', map_ofNat, show (k : ℝ)+1 ≠ 0 by positivity,
        show (k : ℝ)+2 ≠ 0 by positivity]
  | succ i ih =>
    obtain ⟨r, hr, hval⟩ := ih (fun j hj => hgood j (by omega)) (k+1)
    let U := scalar C S i
    refine ⟨2 * (((k : A)+1) * C.pair U z * r + z * C.pair U r) -
      z^(i+3) * scalar C S (i+1), ?_, ?_⟩
    · rw [response, show i.succ+k+2 = i+(k+1)+2 by omega, hr, C.product, pairPower]
      unfold U
      ring
    · have hu : C.ev (C.pair U z) ≠ 0 := hgood i (by omega)
      simp [hz, hval, hu, map_ofNat, show (k : ℝ)+1 ≠ 0 by positivity]

/-- Use a dependence among the metric covectors to eliminate evaluation
of X. This holds whether or not the coefficients are uniquely determined. -/
private lemma universal (C : Calculus A V) (n : ℕ) (S : A)
    (m : ℕ) (a : Fin m → ℝ)
    (ha : ∑ i, a i • C.D (scalar C S i.val) = C.D (scalar C S m)) :
    ∀ w, ConformalData C n S w → Equation C n S a w := by
  rintro w ⟨X, x, hx, hs, hpair⟩
  have h (k : ℕ) : response C n S w k = X (scalar C S k) := by
    induction k with
    | zero => exact hs.symm
    | succ k ih =>
      rw [response, ih, scalar, hpair]
  unfold Equation
  simpa only [h, hx, map_sum, map_smul, smul_eq_mul] using congrArg x ha

private lemma firstRelation [Module.Finite ℝ V] (v : ℕ → V) :
    ∃ (m : ℕ) (a : Fin m → ℝ), m ≤ finrank ℝ V ∧
      LinearIndependent ℝ (fun i : Fin m => v i.val) ∧ ∑ i, a i • v i.val = v m := by
  classical
  let P := fun m : ℕ => LinearIndependent ℝ (fun i : Fin m => v i.val)
  have bound : ¬ P (finrank ℝ V + 1) := by
    intro h
    have hle := h.fintype_card_le_finrank
    simp at hle
  have existsBad : ∃ m : ℕ, ¬ P (m+1) := ⟨_, bound⟩
  let m := Nat.find existsBad
  have hbad : ¬ P (m+1) := Nat.find_spec existsBad
  have hgood : P m := by
    by_cases hz : m = 0
    · rw [hz]
      exact linearIndependent_empty_type
    · have hmn : m-1 < Nat.find existsBad := by change m-1 < m; omega
      have h := not_not.mp (Nat.find_min existsBad hmn)
      rwa [show m-1+1 = m by omega] at h
  have hspan : v m ∈ Submodule.span ℝ (Set.range fun i : Fin m => v i.val) := by
    by_contra hn
    exact hbad (linearIndependent_finSucc'.mpr ⟨hgood, hn⟩)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  exact ⟨m, a, Nat.find_min' existsBad bound, hgood, ha⟩

private lemma pairNonzero (C : Calculus A V) {v : V} (hv : v ≠ 0) :
    ∃ w, C.B v w ≠ 0 := by
  by_contra! hall
  apply hv
  apply C.regular
  ext w
  simp [hall]

/-- Perturb off each successive hyperplane. The non-null condition is
open even in indefinite signature. No topology on V is required. -/
private lemma avoid (C : Calculus A V) [Nontrivial V] (v : ℕ → V) (m : ℕ)
    (hv : ∀ i < m, v i ≠ 0) :
    ∃ z, C.B z z ≠ 0 ∧ ∀ i < m, C.B (v i) z ≠ 0 := by
  induction m with
  | zero =>
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    obtain ⟨w, h⟩ := pairNonzero C hu
    suffices ∃ z, C.B z z ≠ 0 by
      obtain ⟨z, hz⟩ := this
      exact ⟨z, hz, by simp⟩
    by_contra! hall
    have hub := hall (u+w)
    simp only [map_add, LinearMap.add_apply, hall, C.symm w u] at hub
    exact h (by linarith)
  | succ m ih =>
    obtain ⟨z, hz, hprev⟩ := ih (fun i hi => hv i (by omega))
    by_cases hnew : C.B (v m) z = 0
    · obtain ⟨w, hw⟩ := pairNonzero C (hv m (by omega))
      let b := fun t : ℝ => z + t • w
      have he : ∀ᶠ t in 𝓝 (0 : ℝ), C.B (b t) (b t) ≠ 0 := by
        have hc : Continuous (fun t => C.B (b t) (b t)) := by
          simp only [b, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul]
          fun_prop
        exact hc.continuousAt.eventually_ne (by simpa [b] using hz)
      have hp : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin m, C.B (v i.val) (b t) ≠ 0 := by
        rw [Filter.eventually_all]
        intro i
        have hc : Continuous (fun t => C.B (v i.val) (b t)) := by
          simp only [b, map_add, map_smul, smul_eq_mul]
          fun_prop
        exact hc.continuousAt.eventually_ne (by simpa [b] using hprev i.val i.isLt)
      obtain ⟨t, ⟨ht, ht'⟩, ht0⟩ :=
        ((he.and hp).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ)) |>.and
          (show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin)).exists
      refine ⟨b t, ht, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | rfl
      · exact ht' ⟨i, hil⟩
      · simp [b, hnew, ht0, hw]
    · refine ⟨z, hz, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | rfl
      · exact hprev i hil
      · exact hnew

private theorem eliminationProof : Elimination := by
  intro R W _ _ _ _ _ C n hn hd S
  have : Nontrivial W := (finrank_pos_iff (R := ℝ)).mp (by rw [hd]; omega)
  let v := fun i => C.D (scalar C S i)
  obtain ⟨m, a, hm, hi, ha⟩ := firstRelation v
  refine ⟨universal C n S, m, a, hm.trans_eq hd, hi, ha, universal C n S m a ha, ?_⟩
  -- Choose a germ z whose differential avoids the null cone and
  -- the hyperplanes orthogonal to each preceding invariant.
  obtain ⟨w, hw, hw'⟩ := avoid C v m (fun i h => hi.ne_zero ⟨i, h⟩)
  obtain ⟨z, hz, hdw⟩ := C.coordinates w
  have hnz : C.ev (C.pair z z) ≠ 0 := by rwa [C.atPoint, hdw]
  have good : ∀ j < m, C.ev (C.pair (scalar C S j) z) ≠ 0 := by
    intro j hj
    rw [C.atPoint, hdw]
    exact hw' j hj
  -- The test function z^(m+2) kills every lower response but the last.
  have vanish (i : Fin m) : C.ev (response C n S (z^(m+2)) i.val) = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le i.isLt
    obtain ⟨r, hr, _⟩ := leading C hn S z hz hnz i.val
      (fun j hj => good j (by omega)) (k+1)
    rw [show i.val+(k+1)+2 = m+2 by omega] at hr
    simp [hr, hz]
  obtain ⟨r, hr, hval⟩ := leading C hn S z hz hnz m good 0
  simp only [Nat.add_zero, pow_zero, one_mul] at hr
  refine ⟨z, hz, ?_⟩
  intro h
  apply hval
  simpa only [Equation, vanish, mul_zero, Finset.sum_const_zero, hr] using h.symm

end Eliminate433694

theorem OMA.solution : type_of% @OMA.S_mo_433694.main := by
  refine ⟨Eliminate433694.eliminationProof, ?_⟩
  intro w hw
  let f := fun t => w t / 2
  have hf : ContDiff ℝ ∞ f := hw.div_const 2
  let X := fun t => ∫ u in (0 : ℝ)..t, f u
  have hd (t : ℝ) : HasDerivAt X (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 t)
      hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have hderiv : deriv X = f := funext fun t => (hd t).deriv
  refine ⟨X, contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩, ?_⟩
  · rwa [hderiv]
  · intro t
    rw [hderiv]
    unfold f
    ring
