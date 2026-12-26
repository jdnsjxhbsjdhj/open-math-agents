import OMAStatements.S_mo_422702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422702.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B _ g hg
    have C : ∀ n c : ℕ, 0 < n → 0 < c → ∀ k : ℤ, g (n * c) ((c : ℤ) * k) = g n k := by
      intro n c hn hc k
      have := hg n (n * c) hn (dvd_mul_right n c) (Nat.mul_pos hn hc) k
      rwa [Nat.mul_div_cancel_left c hn] at this
    have hrep : ∀ n : ℕ, 0 < n → ∀ k : ℤ,
        g ((k : ℚ) / (n : ℚ)).den ((k : ℚ) / (n : ℚ)).num = g n k := by
      intro n hn k
      obtain ⟨q, hq⟩ : ∃ q : ℚ, q = (k : ℚ) / (n : ℚ) := ⟨_, rfl⟩
      rw [← hq]
      have hden : 0 < q.den := q.den_pos
      have cross : (q.den : ℤ) * k = (n : ℤ) * q.num := by
        have h1 : (q.num : ℚ) / (q.den : ℚ) = (k : ℚ) / (n : ℚ) := by
          rw [Rat.num_div_den, hq]
        rw [div_eq_div_iff (by exact_mod_cast hden.ne') (by exact_mod_cast hn.ne')] at h1
        have h2 : (q.num * n : ℤ) = k * q.den := by exact_mod_cast h1
        linear_combination -h2
      rw [← C n q.den hn hden k, cross, ← C q.den n hden hn q.num, Nat.mul_comm q.den n]
    have hadd : ∀ a b : ℚ, g (a + b).den (a + b).num = g a.den a.num + g b.den b.num := by
      intro a b
      have ha := a.den_pos
      have hb := b.den_pos
      have e : (((b.den * a.num + a.den * b.num : ℤ)) : ℚ) / ((a.den * b.den : ℕ) : ℚ)
          = a + b := by
        have ha' : (a.den : ℚ) ≠ 0 := by positivity
        have hb' : (b.den : ℚ) ≠ 0 := by positivity
        have h1 : a * a.den = a.num := Rat.mul_den_eq_num a
        have h2 : b * b.den = b.num := Rat.mul_den_eq_num b
        push_cast
        rw [div_eq_iff (mul_ne_zero ha' hb')]
        linear_combination (-(b.den : ℚ)) * h1 - (a.den : ℚ) * h2
      rw [← e, hrep _ (Nat.mul_pos ha hb), map_add, C a.den b.den ha hb,
        Nat.mul_comm a.den b.den, C b.den a.den hb ha]
    let h : ℚ →+ B := AddMonoidHom.mk' (fun q => g q.den q.num) hadd
    refine ⟨h, fun n hn k => hrep n hn k, fun h' hh' => AddMonoidHom.ext fun q => ?_⟩
    have := hh' q.den q.den_pos q.num
    rw [Rat.num_div_den] at this
    rw [this]
    rfl
  · intro n m hn hdvd hm k
    obtain ⟨c, rfl⟩ := hdvd
    have hc : 0 < c := Nat.pos_of_mul_pos_left hm
    rw [Nat.mul_div_cancel_left c hn]
    have hn' : (n : ℚ) ≠ 0 := by positivity
    have hc' : (c : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  · intro N hN B _ g hg n hn
    refine AddMonoidHom.ext fun x => ?_
    have := hg n (n * N) hn (dvd_mul_right n N) (Nat.mul_pos hn hN) x
    rw [Nat.mul_div_cancel_left N hn, ZMod.natCast_self, zero_mul, map_zero] at this
    rw [AddMonoidHom.zero_apply]
    exact this.symm
  · intro e
    refine AddMonoidHom.ext fun q => ?_
    obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = (e q).natAbs + 1 := ⟨_, rfl⟩
    have hn : (n : ℚ) ≠ 0 := by rw [hn_def]; positivity
    have hq : q = n • (q / n) := by rw [nsmul_eq_mul]; field_simp
    have hdiv : (n : ℤ) ∣ e q := by
      refine ⟨e (q / n), ?_⟩
      conv_lhs => rw [hq]
      rw [map_nsmul, nsmul_eq_mul]
    rw [AddMonoidHom.zero_apply]
    have hna : ((n : ℤ)).natAbs = n := Int.natAbs_natCast n
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by rw [hna]; omega)
