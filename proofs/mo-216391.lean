import OMAStatements.S_mo_216391

open OMA.S_mo_216391

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_216391.main := by
  intro R _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    refine Prod.ext (by simp [d, mul]) ?_
    simp [d, mul, derivative_mul]
  · intro u
    refine Prod.ext (by simp [d]) (by simp [d])
  · constructor
    · intro h n hn
      obtain ⟨c, v, hv⟩ := h (0, X ^ (n - 1)) (by simp [d])
      have h2 := congrArg (fun w : A R => w.2.coeff (n - 1)) hv
      have e : n - 1 + 1 = n := by omega
      have e' : ((n - 1 : ℕ) : R) + 1 = n := by
        rw [← Nat.cast_add_one, e]
      simp [d, coeff_derivative, e, e'] at h2
      exact isUnit_iff_exists_inv'.2 ⟨v.1.coeff n, h2.symm⟩
    · intro h u hu
      have h1 : derivative u.1 = 0 := by
        have := congrArg Prod.snd hu
        simpa [d] using this
      have hc : u.1 = C (u.1.coeff 0) := by
        ext k
        cases k with
        | zero => simp
        | succ k =>
          have h2 := congrArg (fun q : R[X] => q.coeff k) h1
          simp only [coeff_derivative, coeff_zero] at h2
          have h3 := h (k + 1) (Nat.succ_pos k)
          push_cast at h3
          rw [coeff_C_succ]
          exact h3.mul_left_eq_zero.mp h2
      have int : ∀ g : R[X], ∃ q : R[X], derivative q = g := by
        intro g
        induction g using Polynomial.induction_on' with
        | add p q hp hq =>
          obtain ⟨a, ha⟩ := hp
          obtain ⟨b, hb⟩ := hq
          exact ⟨a + b, by rw [derivative_add, ha, hb]⟩
        | monomial k r =>
          obtain ⟨w, hw⟩ := h (k + 1) (Nat.succ_pos k)
          refine ⟨monomial (k + 1) (r * (w⁻¹ : Rˣ)), ?_⟩
          rw [derivative_monomial, Nat.add_sub_cancel, ← hw, mul_assoc, Units.inv_mul, mul_one]
      obtain ⟨q, hq⟩ := int u.2
      refine ⟨u.1.coeff 0, (q, 0), Prod.ext ?_ ?_⟩
      · simpa [d] using hc
      · simp [d, hq]
  · intro p hp h0 hR
    refine ⟨?_, ?_⟩
    · refine Prod.ext (by simp [d]) ?_
      simp [d, derivative_X_pow, h0]
    · rintro ⟨c, v, hv⟩
      have h2 := congrArg (fun w : A R => w.1.coeff p) hv
      simp [d, coeff_C, hp.ne_zero] at h2
