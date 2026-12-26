import OMAStatements.S_mo_491075
import Mathlib

-- Problem: mo-491075
-- Upstream: https://mathoverflow.net/questions/491075
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_491075.main := by
  constructor
  · intro K _ d S hS P hP
    apply MvPolynomial.funext_set (fun _ => S) (fun _ => hS)
    intro x hx
    rw [map_zero]
    exact hP x (fun i => hx i (Set.mem_univ i))
  intro p hp K _ hu hcast _ x y a b hx hy hne
  have pp := hp.out.pos
  have unitNorm : ∀ (z : K) (n : ℕ), z ^ (p ^ n) = 1 → ‖z‖ = 1 := by
    intro z n h
    apply (pow_left_inj₀ (norm_nonneg z) zero_le_one (pow_pos pp n).ne').mp
    rw [← norm_pow, h, norm_one, one_pow]
  have ny := unitNorm y b hy
  have yn : y ≠ 0 := norm_ne_zero_iff.mp (by rw [ny]; exact one_ne_zero)
  let z := x / y
  have nz : ‖z‖ = 1 := by simp [z, norm_div, unitNorm x a hx, ny]
  have zn : z ≠ 1 := mt (div_eq_one_iff_eq yn).mp hne
  have hz : z ^ (p ^ (a + b)) = 1 := by
    rw [show z = x / y from rfl, div_pow, pow_add, pow_mul, hx, one_pow,
      Nat.mul_comm, pow_mul, hy, one_pow, div_one]
  have ex : ∀ n : ℕ, z ^ (p ^ n) = 1 → ∃ m : ℕ, IsPrimitiveRoot (z ^ m) p := by
    intro n
    induction n with
    | zero => intro h; exact (zn (by simpa using h)).elim
    | succ n ih =>
      intro h
      rw [pow_succ, pow_mul] at h
      by_cases e : z ^ (p ^ n) = 1
      · exact ih e
      have ho := (hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h)).resolve_left
        (mt orderOf_eq_one_iff.mp e)
      have hr := IsPrimitiveRoot.orderOf (z ^ (p ^ n))
      rw [ho] at hr
      exact ⟨p ^ n, hr⟩
  obtain ⟨m, hm⟩ := ex _ hz
  have bound (k : ℕ) : ‖1 - z ^ k‖ ≤ ‖1 - z‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 1 - z ^ (k + 1) = (1 - z ^ k) + z ^ k * (1 - z) by ring]
      apply (hu _ _).trans
      exact max_le ih (by simp [norm_mul, norm_pow, nz])
  have eq : ‖1 - z‖ = ‖x - y‖ := by
    rw [norm_sub_rev, show z - 1 = (x - y) / y by rw [sub_div, div_self yn],
      norm_div, ny, div_one]
  have hprim : IsPrimitiveRoot (z ^ m) (p - 1 + 1) := by rwa [Nat.sub_add_cancel pp]
  have prod := hprim.prod_one_sub_pow_eq_order
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel pp] at prod
  rw [← hcast, ← prod, norm_prod]
  calc
    _ ≤ ∏ _i ∈ Finset.range (p - 1), ‖x - y‖ := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      rw [← pow_mul, ← eq]
      exact bound _
    _ = _ := by simp
