import OMAStatements.S_mo_511195
import Mathlib

open Filter Function in
-- An orbit that gains at least `d > 0` per step once above its start is strictly increasing and
-- tends to `+∞` (it stays above `a + n * d`).
lemma oma_orbit {f : ℝ → ℝ} {a d : ℝ} (hd : 0 < d) (h : ∀ x ≥ a, x + d ≤ f x) :
    StrictMono (f^[·] a) ∧ Tendsto (f^[·] a) atTop atTop :=
  have H : ∀ n, a + n * d ≤ f^[n] a := fun n => n.rec (by simp) fun n ih => by
    rw [iterate_succ_apply']; push_cast; linarith [h (f^[n] a) (by nlinarith)]
  ⟨strictMono_nat_of_lt_succ fun n => by
    rw [iterate_succ_apply']
    linarith [h (f^[n] a) (by nlinarith [H n])],
    tendsto_atTop_mono H (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hd))⟩

open OMA.S_mo_511195 Function in
theorem OMA.solution : type_of% @OMA.S_mo_511195.main := by
  unfold quadF quadR
  refine ⟨fun c z => ?_, fun w => ?_,
    -- (3) repelling direction: `g x ≥ x + w ^ 2` above `w > 0`
    fun w hw => oma_orbit (sq_pos_of_pos hw) fun x hx => by unfold fatouG; gcongr,
    fun w a b => ?_, fun c hc => ?_⟩
  · -- (1) the parabolic cusp: after computing the derivative, a polynomial system
    simp
    grind
  · -- (2) conjugacy to the Fatou normal form `g w = w + w ^ 2`
    unfold fatouG
    simp
    ring
  · -- (4) attracting petal: invariant `-x * (n + 1 / -w) ≤ 1` for `x = g^[n] w ∈ (-1, 0)`
    have c := neg_pos.2 b
    have H : ∀ n, fatouG^[n] w < 0 ∧ -1 < fatouG^[n] w ∧ -fatouG^[n] w * (n + 1 / -w) ≤ 1 :=
      fun n => n.rec (by simp [a, b, b.ne]) fun n ⟨_, _, _⟩ => by
        rw [iterate_succ_apply', fatouG]
        push_cast
        and_intros <;> nlinarith
    have B := fun n => (le_div_iff₀ (by positivity)).2 (H n).2.2
    exact ⟨fun n => ⟨(H n).2.1, (H n).1, B n⟩,
      strictMono_nat_of_lt_succ fun n => by rw [iterate_succ_apply', fatouG]; nlinarith [(H n).1],
      squeeze_zero_norm (fun n => (abs_of_neg (H n).1).trans_le (B n))
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_div_atTop _)⟩
  · -- (5) beyond the cusp: `x ^ 2 + c ≥ x + (c - 1 / 4)`, so no fixed point and escape to `+∞`
    have P : ∀ x, x + (c - 1 / 4) ≤ x ^ 2 + c := fun x => by linarith [sq_nonneg (x - 1 / 2)]
    exact ⟨fun x hx => by linarith [P x], fun x0 => (oma_orbit (by linarith) fun x _ => P x).2⟩
