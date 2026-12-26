import FormalConjectures.ErdosProblems.«1099»

namespace OMA.E1099
open Finset Filter Real Erdos1099

private noncomputable def g : ℕ → ℝ → ℝ
  | 0, x => -log x
  | j + 1, x => j.factorial / x ^ (j + 1)

private noncomputable def diff : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | j + 1, f => fun x => diff j f x - diff j f (x + 1)

private lemma diff_deriv (k j : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (diff k (g j)) (-diff k (g (j + 1)) x) x := by
  induction k generalizing x with
  | zero =>
    cases j with
    | zero => exact (hasDerivAt_log hx.ne').neg.congr_deriv (by simp [g, diff])
    | succ j =>
      refine ((hasDerivAt_const x (j.factorial : ℝ)).div ((hasDerivAt_id x).pow (j + 1)) (pow_ne_zero _ hx.ne')).congr_deriv ?_
      simp only [g, diff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, id_eq, Nat.add_sub_cancel, mul_one, zero_mul, zero_sub, Pi.pow_apply]
      field_simp; ring
  | succ k ih =>
    refine ((ih hx).sub ((ih (by linarith)).comp_add_const x 1)).congr_deriv ?_
    simp [diff]; ring

private lemma diff_val (k j : ℕ) (x : ℝ) (hx : 0 < x) : ∃ y, x ≤ y ∧ y ≤ x + k ∧ diff k (g j) x = g (j + k) y := by
  induction k generalizing j x with
  | zero => exact ⟨x, le_rfl, by simp, by simp [diff]⟩
  | succ k ih =>
    have hd {z} (hz : x ≤ z) := diff_deriv k j (hx.trans_le hz)
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope (diff k (g j)) (fun z => -diff k (g (j + 1)) z) (a := x) (b := x + 1)
      (by linarith) (fun _ h => (hd h.1).continuousAt.continuousWithinAt) fun _ h => hd h.1.le
    obtain ⟨y, hy, hy', hyv⟩ := ih (j + 1) z (hx.trans hz.1)
    simp only [add_sub_cancel_left, div_one] at he
    refine ⟨y, hz.1.le.trans hy, by push_cast; linarith [hz.2], ?_⟩
    change diff k (g j) x - diff k (g j) (x + 1) = _; rw [show j + (k + 1) = j + 1 + k by omega, ← hyv]; linarith

private def pair : ℕ → ℕ → ℕ × ℕ
  | 0, x => (1, x)
  | j + 1, x => ((pair j x).1 * (pair j (x + 1)).2, (pair j x).2 * (pair j (x + 1)).1)

private lemma pair_prop (j x : ℕ) (hx : 0 < x) :
    0 < (pair j x).1 ∧ 0 < (pair j x).2 ∧ (pair j x).1 * (pair j x).2 ∣ (x + j).factorial ^ (2 ^ j) ∧
    log (pair j x).1 - log (pair j x).2 = diff j (g 0) x := by
  induction j generalizing x with
  | zero => simp [pair, g, diff, hx, Nat.dvd_factorial hx le_rfl]
  | succ j ih =>
    obtain ⟨ha, hb, hd, he⟩ := ih x hx; obtain ⟨ha', hb', hd', he'⟩ := ih (x + 1) (by omega)
    have H := Nat.mul_dvd_mul (hd.trans (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (by omega : x + j ≤ x + (j + 1))) _)) hd'
    refine ⟨Nat.mul_pos ha hb', Nat.mul_pos hb ha', ?_, ?_⟩
    · convert H using 1
      · dsimp [pair]; ring
      · rw [show x + 1 + j = x + (j + 1) by omega, pow_succ, pow_mul, sq]
    · dsimp [pair, diff]; push_cast
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
      simp only [Nat.cast_add, Nat.cast_one] at he'; linarith

private def copies (D x : ℕ) := 2 ^ D * D.factorial * x ^ 2

private def box (D x : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => box D x j * ((pair (j + 1) x).1 * (pair (j + 1) x).2) ^ copies D x

private def base (D x : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => base D x j * (pair (j + 1) x).2 ^ copies D x

private lemma box_pos (D j : ℕ) {x : ℕ} (hx : 0 < x) : 0 < box D x j := by
  induction j with
  | zero => simp [box]
  | succ j ih => obtain ⟨ha, hb, -⟩ := pair_prop (j + 1) x hx; exact Nat.mul_pos ih (pow_pos (Nat.mul_pos ha hb) _)

private lemma base_dvd (D j x : ℕ) : base D x j ∣ box D x j := by
  induction j with
  | zero => rfl
  | succ j ih => exact Nat.mul_dvd_mul ih (pow_dvd_pow_of_dvd (dvd_mul_left ..) _)

private lemma box_dvd (D x j : ℕ) (hx : 0 < x) (hj : j ≤ D) : box D x j ∣ (x + D).factorial ^ (j * 2 ^ D * copies D x) := by
  induction j with
  | zero => simp [box]
  | succ j ih =>
    rw [Nat.succ_mul, Nat.add_mul, pow_add]
    refine Nat.mul_dvd_mul (ih (by omega)) ?_
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd ((pair_prop (j + 1) x hx).2.2.1.trans ((pow_dvd_pow_of_dvd
      (Nat.factorial_dvd_factorial (Nat.add_le_add_left hj x)) _).trans (pow_dvd_pow _ (Nat.pow_le_pow_right (by decide) hj)))) _

private lemma net (D x j : ℕ) (hx : 0 < x) (hDx : D ≤ x) (hj : j ≤ D) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ x) :
    ∃ v, 0 < v ∧ v ∣ box D x j ∧ 0 ≤ u + log (base D x j) - log v ∧
      u + log (base D x j) - log v ≤ D.factorial * x / (x : ℝ) ^ j := by
  induction j with
  | zero =>
    refine ⟨1, by decide, dvd_rfl, by simpa [base], ?_⟩
    simpa [base] using hu'.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast D.factorial_pos))
  | succ j ih =>
    obtain ⟨v, hv, hdiv, hlo, hhi⟩ := ih (by omega)
    let e := u + log (base D x j) - log v
    let gp := log (pair (j + 1) x).1 - log (pair (j + 1) x).2
    obtain ⟨y, hy, hy', he⟩ := diff_val (j + 1) 0 x (by positivity)
    rw [Nat.zero_add] at he; simp only [g] at he
    have hge : gp = j.factorial / y ^ (j + 1) := (pair_prop (j + 1) x hx).2.2.2.trans he
    have hg : 1 / (2 * (x : ℝ)) ^ (j + 1) ≤ gp := by
      rw [hge]; refine div_le_div₀ (by positivity) (by exact_mod_cast Nat.factorial_pos j) (pow_pos (lt_of_lt_of_le (by positivity) hy) _) ?_
      exact pow_le_pow_left₀ (by linarith) (by linarith [show ((j + 1 : ℕ) : ℝ) ≤ x by exact_mod_cast hj.trans hDx]) _
    have hg' : gp ≤ (j + 1).factorial / (x : ℝ) ^ (j + 1) := by
      rw [hge]; refine div_le_div₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ j)) (by positivity) (by gcongr)
    have gpos : 0 < gp := lt_of_lt_of_le (by positivity) hg
    let r := ⌊e / gp⌋₊
    have rle : r ≤ copies D x := Nat.floor_le_of_le ((div_le_iff₀ gpos).2 <| hhi.trans <|
      (show (D.factorial : ℝ) * x / (x : ℝ) ^ j ≤ (copies D x : ℝ) * (1 / (2 * (x : ℝ)) ^ (j + 1)) by
        dsimp [copies]; push_cast; rw [mul_pow, pow_succ (x : ℝ)]; field_simp; rw [pow_succ (x : ℝ)]
        nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj) (show (0 : ℝ) ≤ x * (x : ℝ) ^ j by positivity)]).trans
      (mul_le_mul_of_nonneg_left hg (by positivity)))
    obtain ⟨ha, hb, -⟩ := pair_prop (j + 1) x hx
    refine ⟨v * ((pair (j + 1) x).1 ^ r * (pair (j + 1) x).2 ^ (copies D x - r)), by positivity,
      Nat.mul_dvd_mul hdiv (by rw [mul_pow]; exact Nat.mul_dvd_mul (pow_dvd_pow _ rle) (pow_dvd_pow _ (Nat.sub_le ..))), ?_⟩
    have hpbase : 0 < base D x j := Nat.pos_of_dvd_of_pos (base_dvd ..) (box_pos D j hx)
    have eq : u + log (base D x (j + 1)) - log ((v * ((pair (j + 1) x).1 ^ r * (pair (j + 1) x).2 ^ (copies D x - r)) : ℕ) : ℝ) = e - r * gp := by
      simp only [base, Nat.cast_mul, Nat.cast_pow]
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
      simp only [log_pow, Nat.cast_sub rle]; dsimp only [e, gp]; ring
    rw [eq]
    have hr := (le_div_iff₀ gpos).1 (Nat.floor_le (div_nonneg hlo gpos.le) : (r : ℝ) ≤ e / gp)
    have hr' := (div_lt_iff₀ gpos).1 (Nat.lt_floor_add_one (e / gp))
    refine ⟨by linarith, (show e - r * gp ≤ gp by linarith).trans (hg'.trans ?_)⟩
    gcongr; exact (show ((j + 1).factorial : ℝ) ≤ D.factorial by exact_mod_cast Nat.factorial_le hj).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hx))

private lemma coarse (m s : ℕ) (hs : s ∣ m.factorial) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ log s) :
    ∃ y, 0 < y ∧ y ∣ s ∧ 0 ≤ u - log y ∧ u - log y ≤ log m := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have hs' := Nat.pos_of_dvd_of_pos hs m.factorial_pos
    by_cases h1 : s = 1
    · subst s; simp at hu'; exact ⟨1, by decide, dvd_rfl, by simpa, by simpa using hu'.trans (log_natCast_nonneg m)⟩
    let p := s.minFac; have pp := Nat.minFac_prime h1; obtain ⟨r, hr⟩ := Nat.minFac_dvd s
    have hpp := pp.one_lt; have hrd : r ∣ s := hr ▸ dvd_mul_left ..
    have hpr : 0 < r := Nat.pos_of_dvd_of_pos hrd hs'
    have hp : 0 < p := pp.pos
    have he : log s = log p + log r := by rw [hr, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    by_cases hle : u ≤ log r
    · obtain ⟨y, hy, hd, hlo, hhi⟩ := ih r (by nlinarith only [hr, Nat.mul_le_mul_right r (by omega : 2 ≤ p), hpr]) (hrd.trans hs) hle
      exact ⟨y, hy, hd.trans hrd, hlo, hhi⟩
    · have hpm := pp.dvd_factorial.1 ((Nat.minFac_dvd s).trans hs)
      exact ⟨r, hpr, hrd, by linarith, by linarith [log_le_log (by positivity : (0 : ℝ) < p) (by exact_mod_cast hpm : (p : ℝ) ≤ m)]⟩

private lemma local_net {m D x : ℕ} (hx : 0 < x) (hD : D ≤ x) (hs : 2 * ((x + D) * (D * 2 ^ D * copies D x)) < m)
    (hm : log m ≤ x) (u : ℝ) (hu : log (m - 1 : ℕ).factorial ≤ 2 * u) (hu' : 2 * u ≤ log m.factorial) :
    ∃ v, 0 < v ∧ v ∣ m.factorial ∧ 0 ≤ u - log v ∧ u - log v ≤ D.factorial * x / (x : ℝ) ^ D := by
  let S := (x + D) * (D * 2 ^ D * copies D x)
  let B := box D x D; let b := base D x D
  have hB : B ∣ S.factorial := (box_dvd D x D hx le_rfl).trans (by
    simpa [S, Nat.mul_comm] using Nat.prod_factorial_dvd_factorial_sum (range (D * 2 ^ D * copies D x)) fun _ => x + D)
  have hBp : 0 < B := box_pos D D hx; have hb : b ∣ B := base_dvd ..
  have hbp : 0 < b := Nat.pos_of_dvd_of_pos hb hBp
  have bnd (k : ℕ) (hk : 2 * S ≤ k) : 2 * log B ≤ log k.factorial := by
    have hsq : S.factorial ^ 2 ≤ k.factorial := Nat.le_of_dvd k.factorial_pos
      (by rw [sq]; exact (Nat.factorial_mul_factorial_dvd_factorial_add S S).trans (Nat.factorial_dvd_factorial (by omega)))
    have H := log_le_log (by positivity : (0 : ℝ) < (B : ℝ) ^ 2)
      (by exact_mod_cast (Nat.pow_le_pow_left (Nat.le_of_dvd S.factorial_pos hB) 2).trans hsq : (B : ℝ) ^ 2 ≤ k.factorial)
    simpa [log_pow] using H
  have hBlog := bnd (m - 1) (by omega); have hBlog' := bnd m (by omega)
  obtain ⟨r, hr⟩ := hB.trans (Nat.factorial_dvd_factorial (by omega : S ≤ m))
  have hrp : 0 < r := Nat.pos_of_dvd_of_pos (hr ▸ dvd_mul_left .. : r ∣ m.factorial) m.factorial_pos
  have hl : log m.factorial = log B + log r := by rw [hr, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  have hble := log_le_log (by positivity : (0 : ℝ) < b) (by exact_mod_cast Nat.le_of_dvd hBp hb : (b : ℝ) ≤ B)
  obtain ⟨y, hyp, hyd, hylo, hyhi⟩ := coarse m r (hr ▸ dvd_mul_left ..) (u - log b) (by linarith) (by linarith [log_natCast_nonneg b])
  obtain ⟨z, hzp, hzd, hzlo, hzhi⟩ := net D x D hx hD le_rfl hylo (hyhi.trans hm)
  refine ⟨z * y, Nat.mul_pos hzp hyp, hr ▸ Nat.mul_dvd_mul hzd hyd, ?_⟩
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
  change 0 ≤ u - log b - log y + log b - log z at hzlo
  change u - log b - log y + log b - log z ≤ _ at hzhi
  constructor <;> linarith

private lemma log_fac_le (m : ℕ) (hm : 0 < m) : log m.factorial ≤ (m : ℝ) ^ 2 := by
  have hh := log_le_log (by positivity : (0 : ℝ) < m.factorial) (by exact_mod_cast m.factorial_le_pow : (m.factorial : ℝ) ≤ (m : ℝ) ^ m)
  rw [log_pow] at hh
  nlinarith only [hh, mul_le_mul_of_nonneg_left (log_le_self (x := (m : ℝ)) (by positivity)) (show (0 : ℝ) ≤ m by positivity)]

private lemma centre_bounds (k : ℕ) : ∃ C > (0 : ℝ), ∀ n : ℕ, ∀ u : ℝ, 0 ≤ u → 2 * u ≤ log n.factorial →
    ∃ v, 0 < v ∧ v ∣ n.factorial ∧ 0 ≤ u - log v ∧ (u - log v) * (1 + u) ^ k ≤ C := by
  let D := 8 * k + 1; let K := D * 2 ^ D * (2 ^ D * D.factorial)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).eventually
    (isLittleO_log_id_atTop.bound (c := (1 : ℝ) / 8) (by norm_num)))
  let T := max t₀ (max (4 * K + 1) (max D 1)); let U := (T + 1) ^ 4
  refine ⟨max ((U : ℝ) ^ 2 * (1 + (U : ℝ) ^ 2) ^ k) (D.factorial * 257 ^ k),
    lt_of_lt_of_le (by positivity) (le_max_right ..), fun n u hu hun => ?_⟩
  classical
  have hex : ∃ m : ℕ, 2 * u ≤ log m.factorial := ⟨n, hun⟩
  let m := Nat.find hex; have hmn : m ≤ n := Nat.find_min' hex hun; have hmu : 2 * u ≤ log m.factorial := Nat.find_spec hex
  let x := m.sqrt.sqrt
  have hlo : x ^ 4 ≤ m := by nlinarith only [Nat.sqrt_le m, Nat.mul_le_mul (Nat.sqrt_le m.sqrt) (Nat.sqrt_le m.sqrt)]
  have hhi : m < (x + 1) ^ 4 := by
    have h4 : m.sqrt + 1 ≤ (x + 1) * (x + 1) := Nat.lt_succ_sqrt m.sqrt
    nlinarith only [Nat.lt_succ_sqrt m, Nat.mul_le_mul h4 h4]
  by_cases small : x < T
  · have hmU : m ≤ U := hhi.le.trans (Nat.pow_le_pow_left (by omega) 4)
    have hUpos : 0 < U := by dsimp [U]; positivity
    have huU : u ≤ (U : ℝ) ^ 2 := by
      have := log_le_log (by positivity : (0 : ℝ) < m.factorial) (by exact_mod_cast Nat.factorial_le hmU : (m.factorial : ℝ) ≤ U.factorial)
      linarith [log_fac_le U hUpos]
    refine ⟨1, by decide, one_dvd _, by simpa, ?_⟩
    simpa using (mul_le_mul huU (pow_le_pow_left₀ (by linarith) (by linarith) k) (by positivity) (by positivity)).trans (le_max_left ..)
  have hxT : T ≤ x := by omega
  have hx : 0 < x := by dsimp [T] at hxT; omega
  have hD : D ≤ x := by dsimp [T] at hxT; omega
  have hK : 4 * K < x := by dsimp [T] at hxT; omega
  have hm : 0 < m := (pow_pos hx 4).trans_le hlo
  have hsize : 2 * ((x + D) * (D * 2 ^ D * copies D x)) < m := by
    have HE : (x + D) * (D * 2 ^ D * copies D x) = (x + D) * K * x ^ 2 := by dsimp [K, copies]; ring
    rw [HE]; refine lt_of_lt_of_le ?_ hlo
    nlinarith only [Nat.mul_le_mul_right (K * x ^ 2) (show x + D ≤ 2 * x by omega), Nat.mul_lt_mul_of_pos_right hK (pow_pos hx 3)]
  have hlogm : log m ≤ x := by
    have hh := ht₀ x (by dsimp [T] at hxT; omega)
    change ‖log ((x : ℝ) + 1)‖ ≤ 1 / 8 * ‖(x : ℝ) + 1‖ at hh
    rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (x : ℝ) + 1)] at hh
    have h1 := log_le_log (by positivity : (0 : ℝ) < m) (by exact_mod_cast hhi.le : (m : ℝ) ≤ ((x : ℝ) + 1) ^ 4)
    rw [log_pow] at h1; norm_num only [Nat.cast_ofNat] at h1; linarith [(le_abs_self _).trans hh, show (1 : ℝ) ≤ x by exact_mod_cast hx]
  obtain ⟨v, hv, hd, h0, he⟩ := local_net hx hD hsize hlogm u (le_of_lt (lt_of_not_ge (Nat.find_min hex (by omega : m - 1 < m)))) hmu
  refine ⟨v, hv, hd.trans (Nat.factorial_dvd_factorial hmn), h0, ?_⟩
  have Hm : (m : ℝ) ≤ 16 * (x : ℝ) ^ 4 := by
    have H' : (m : ℝ) ≤ (2 * (x : ℝ)) ^ 4 := by exact_mod_cast hhi.le.trans (Nat.pow_le_pow_left (by omega : x + 1 ≤ 2 * x) 4)
    nlinarith only [H']
  have hu' : 1 + u ≤ 257 * (x : ℝ) ^ 8 := by
    nlinarith only [mul_self_le_mul_self (show (0 : ℝ) ≤ m by positivity) Hm, log_fac_le m hm, hmu, one_le_pow₀ (by exact_mod_cast hx : (1 : ℝ) ≤ x) (n := 8)]
  refine (mul_le_mul he (pow_le_pow_left₀ (by linarith) hu' k) (by positivity) (by positivity)).trans_eq ?_ |>.trans (le_max_right ..)
  dsimp [D]; rw [pow_succ, mul_pow, ← pow_mul]; field_simp

private lemma cost {α C t h : ℝ} {k : ℕ} (hα : 1 < α) (hk : 2 ≤ k * (α - 1)) (hC : 0 < C)
    (ht : 0 ≤ t) (hh : 0 < h) (he : h * (1 + t) ^ k ≤ C) :
    (exp h - 1) ^ α ≤ ((exp C) ^ α * C ^ (α - 1) * (1 + C)) * (1 / (1 + t) - 1 / (1 + (t + h))) := by
  have ht1 : 1 ≤ 1 + t := by linarith
  have h1p : 0 < 1 + t := by linarith
  have hC' : h ≤ C := (le_mul_of_one_le_right hh.le (one_le_pow₀ ht1)).trans he
  have hpow := rpow_le_rpow (by positivity : 0 ≤ h * (1 + t) ^ k) he (by linarith : 0 ≤ α - 1)
  rw [mul_rpow hh.le (by positivity), ← rpow_natCast_mul h1p.le] at hpow
  have h1 : h ^ (α - 1) * (1 + t) ^ 2 ≤ C ^ (α - 1) :=
    (mul_le_mul_of_nonneg_left (by simpa [rpow_two] using rpow_le_rpow_of_exponent_le ht1 hk) (rpow_nonneg hh.le _)).trans hpow
  have h2 : exp h - 1 ≤ exp C * h := by
    have he' := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (exp_pos h)) (exp_pos h).le
    rw [log_exp, mul_sub, mul_one, mul_inv_cancel₀ (exp_ne_zero h)] at he'
    exact he'.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 hC') hh.le)
  have h3 := rpow_le_rpow (by linarith [add_one_le_exp h] : 0 ≤ exp h - 1) h2 (by linarith : 0 ≤ α)
  rw [mul_rpow (exp_pos _).le hh.le, show h ^ α = h ^ (α - 1) * h by rw [← rpow_add_one hh.ne']; congr 1; ring] at h3
  rw [show 1 / (1 + t) - 1 / (1 + (t + h)) = h / ((1 + t) * (1 + t + h)) by rw [← add_assoc]; field_simp; ring]
  refine h3.trans ?_
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos h1p (by linarith))]
  have hf := (mul_le_mul_of_nonneg_left (by nlinarith only [hC', mul_nonneg ht hC.le] : 1 + t + h ≤ (1 + t) * (1 + C))
    (show 0 ≤ h ^ (α - 1) * (1 + t) by positivity)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + C by positivity)] : h ^ (α - 1) * (1 + t) * ((1 + t) * (1 + C)) ≤ C ^ (α - 1) * (1 + C))
  nlinarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ (exp C) ^ α * h by positivity)]

theorem main : type_of% @Erdos1099.erdos_1099.variants.factorial := fun α hα => by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (α - 1))
  have hk' : 2 ≤ (k : ℝ) * (α - 1) := ((div_lt_iff₀ (by linarith)).1 hk).le
  obtain ⟨C₀, hC₀, hnet⟩ := centre_bounds k
  let C := 2 * C₀; have hC : 0 < C := by positivity
  let W := (exp C) ^ α * C ^ (α - 1) * (1 + C); have hW : 0 ≤ W := by positivity
  refine ⟨2 * W, fun n => ?_⟩
  let N := n.factorial; let d := Nat.nth (· ∣ N); let l (i) := log (d i); let m := N.divisors.card - 1; let L := log N
  have hN : 0 < N := n.factorial_pos
  have hfin : (Set.ofPred (· ∣ N)).Finite := N.divisors.finite_toSet.subset fun _ h => Nat.mem_divisors.2 ⟨h, hN.ne'⟩
  have hset : hfin.toFinset = N.divisors := by ext v; simp [hN.ne']
  have hcard : m < N.divisors.card := by have := card_pos.2 ⟨1, Nat.mem_divisors.2 ⟨one_dvd _, hN.ne'⟩⟩; dsimp [m]; omega
  have dvd {i} (hi : i ≤ m) : d i ∣ N := Nat.nth_mem_of_lt_card hfin (hset ▸ hi.trans_lt hcard)
  have logB {i} (hi : i ≤ m) : l i ≤ L := log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos (dvd hi) hN) (by exact_mod_cast Nat.le_of_dvd hN (dvd hi))
  let a (i) := 1 / (1 + l i); let b (i) := 1 / (1 + (L - l i))
  have hstep {i} (hi : i < m) : ((d (i + 1) : ℝ) / d i - 1) ^ α ≤ W * ((a i - a (i + 1)) + (b (i + 1) - b i)) := by
    have h₁ := dvd hi.le; have h₂ := dvd hi
    have p₁ := Nat.pos_of_dvd_of_pos h₁ hN; have p₂ := Nat.pos_of_dvd_of_pos h₂ hN
    have hlt : d i < d (i + 1) := Nat.nth_lt_nth_of_lt_card hfin (Nat.lt_succ_self i) (hset ▸ (show i + 1 ≤ m from hi).trans_lt hcard)
    have hloglt : l i < l (i + 1) := log_lt_log (by positivity) (by exact_mod_cast hlt)
    have hlog0 : 0 ≤ l i := log_natCast_nonneg _; have hup := logB (i := i + 1) hi
    have ha : 0 ≤ a i - a (i + 1) := sub_nonneg.2 (one_div_le_one_div_of_le (by linarith) (by linarith))
    have hb : 0 ≤ b (i + 1) - b i := sub_nonneg.2 (one_div_le_one_div_of_le (by linarith) (by linarith))
    have hex : exp (l (i + 1) - l i) = (d (i + 1) : ℝ) / d i := by rw [exp_sub]; dsimp [l]; rw [exp_log (by positivity), exp_log (by positivity)]
    rw [← hex]; have hdif : 0 < l (i + 1) - l i := by linarith
    have hadj : ∀ v, v ∣ N → v ≤ d i ∨ d (i + 1) ≤ v := fun v hv => or_iff_not_imp_right.2 fun hh => Nat.le_nth_of_lt_nth_succ (lt_of_not_ge hh) hv
    let mid := (l i + l (i + 1)) / 2
    by_cases hmid : 2 * mid ≤ L
    · obtain ⟨v, hv, hdv, hlo, he⟩ := hnet n mid (by dsimp [mid]; linarith) hmid
      have hVA : log v ≤ l i := by
        rcases hadj v hdv with h | h
        · exact log_le_log (by positivity) (by exact_mod_cast h)
        · have := log_le_log (by positivity) (show (d (i + 1) : ℝ) ≤ v by exact_mod_cast h); dsimp [mid] at *; linarith
      have H : (l (i + 1) - l i) * (1 + l i) ^ k ≤ C := by
        have hc := mul_le_mul (by dsimp [mid]; linarith : mid - l i ≤ mid - log v)
          (pow_le_pow_left₀ (by linarith) (by dsimp [mid]; linarith : 1 + l i ≤ 1 + mid) k) (by positivity) hlo
        rw [show l (i + 1) - l i = 2 * (mid - l i) by dsimp [mid]; ring, mul_assoc]; dsimp [C]; linarith
      have h₃ := cost hα hk' hC hlog0 hdif H; rw [add_sub_cancel] at h₃
      exact h₃.trans (mul_le_mul_of_nonneg_left (by linarith) hW)
    · obtain ⟨v, hv, hdv, hlo, he⟩ := hnet n (L - mid) (by dsimp [mid]; linarith) (by linarith)
      obtain ⟨w, hw⟩ := hdv; have hw' : w ∣ N := show w ∣ n.factorial from hw ▸ dvd_mul_left ..; have hwp := Nat.pos_of_dvd_of_pos hw' hN
      have hlog : L = log v + log w := by dsimp [L, N]; rw [hw, Nat.cast_mul, log_mul (by positivity) (by positivity)]
      have hV : log v ≤ L - l (i + 1) := by
        rcases hadj w hw' with h | h
        · have := log_le_log (by positivity) (show (w : ℝ) ≤ d i by exact_mod_cast h); dsimp [mid] at *; linarith
        · have := log_le_log (by positivity) (show (d (i + 1) : ℝ) ≤ w by exact_mod_cast h); linarith
      have H : (l (i + 1) - l i) * (1 + (L - l (i + 1))) ^ k ≤ C := by
        have hc := mul_le_mul (by dsimp [mid]; linarith : l (i + 1) - mid ≤ L - mid - log v)
          (pow_le_pow_left₀ (by linarith) (by dsimp [mid]; linarith : 1 + (L - l (i + 1)) ≤ 1 + (L - mid)) k) (by positivity) hlo
        rw [show l (i + 1) - l i = 2 * (l (i + 1) - mid) by dsimp [mid]; ring, mul_assoc]; dsimp [C]; linarith
      have h₃ := cost hα hk' hC (sub_nonneg.2 hup) hdif H
      rw [show L - l (i + 1) + (l (i + 1) - l i) = L - l i by ring] at h₃
      exact h₃.trans (mul_le_mul_of_nonneg_left (by linarith) hW)
  change (∑ i : Fin m, ((d (i.1 + 1) : ℝ) / d i.1 - 1) ^ α) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun i => ((d (i + 1) : ℝ) / d i - 1) ^ α)]
  refine (sum_le_sum fun i hi => hstep (mem_range.1 hi)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_range_sub', sum_range_sub, mul_comm 2 W]
  have rA (i) : 0 ≤ a i ∧ a i ≤ 1 := by have := log_natCast_nonneg (d i); dsimp [a, l]; exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩
  have rB (i) (hi : i ≤ m) : 0 ≤ b i ∧ b i ≤ 1 := by have := sub_nonneg.2 (logB hi); dsimp [b]; exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩
  exact mul_le_mul_of_nonneg_left (by linarith only [(rA 0).2, (rA m).1, (rB m le_rfl).2, (rB 0 (Nat.zero_le m)).1]) hW

end OMA.E1099

theorem OMA.solution : type_of% @Erdos1099.erdos_1099.variants.factorial := OMA.E1099.main
