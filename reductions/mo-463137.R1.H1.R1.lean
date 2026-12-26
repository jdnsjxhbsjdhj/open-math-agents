import OMAReductions.R_mo_463137_R1

-- Reduction mo-463137.R1.H1.R1 of step mo-463137.R1.H1
-- Credit: @erubboli

/-!
Take m = 3, r = 2, and use only inputs t = 3u. The resulting cubic is
2 modulo 9, so its composite prime powers have exponent at least five.
In a block Y^10 ≤ u < 2 Y^10 there are only O(Y^7) such powers and their
von Mangoldt weight is O(Y^8) altogether.

For Y = M! the block is a whole number of periods for every modulus
through M. Möbius inversion thus separates a complete-residue average
from a signed sum over large divisors. Both estimates are hypotheses;
in particular no sieve cancellation beyond the cutoff is assumed proved.
-/

namespace OMA.R_mo_463137_R1_H1_R1

open OMA.S_mo_463137 ArithmeticFunction Finset Filter

/-- Positive lower bound for the truncated local root-density sum. -/
def H1 : Prop :=
  let F (u : ℕ) := 243*u^3 + 162*u^2 + 36*u + 2
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop,
    c ≤ -∑ d ∈ Icc 1 M, (moebius d : ℝ) * Real.log d *
      (((range d).filter fun u => d ∣ F u).card / (d : ℝ))

/-- Only the upper side of the large-divisor error needs cancellation. -/
def H2 : Prop :=
  let F (u : ℕ) := 243*u^3 + 162*u^2 + 36*u + 2
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
    let X := M.factorial ^ 10
    (∑ u ∈ Ico X (2*X), ∑ d ∈ (F u).divisors.filter (fun d => M < d),
      (moebius d : ℝ) * Real.log d) ≤ ε * (X : ℝ)

lemma cubic (u : ℕ) : value 3 2 (3*u) = 243*u^3 + 162*u^2 + 36*u + 2 := by
  unfold value
  apply Nat.div_eq_of_lt_le <;> nlinarith

lemma positive (u : ℕ) : 0 < value 3 2 (3*u) := by rw [cubic]; omega

lemma periods (d X : ℕ) (hd : 0 < d) (hX : d ∣ X) (f : ℕ → ℝ)
    (h : Function.Periodic f d) :
    ∑ u ∈ Ico X (2*X), f u = (X:ℝ) / d * ∑ u ∈ range d, f u := by
  have hmul (m : ℕ) : ∑ u ∈ range (m*d), f u = (m:ℝ) * ∑ u ∈ range d, f u := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, sum_range_add, ih]
      have H (i : ℕ) : f (m*d+i) = f i := by simpa [Nat.add_comm] using h.nat_mul m i
      simp only [H, Nat.cast_succ, add_mul, one_mul]
  obtain ⟨m, hm⟩ := hX
  rw [hm, Nat.mul_comm d, sum_Ico_eq_sub _ (by omega), ← Nat.mul_assoc, hmul, hmul]
  push_cast
  field_simp
  ring

lemma periodic_dvd (d : ℕ) : Function.Periodic
    (fun u => if d ∣ value 3 2 (3*u) then (1:ℝ) else 0) d := by
  intro u
  have he : u + d ≡ u [MOD d] := Nat.add_mod_right u d
  have hc : value 3 2 (3*(u+d)) ≡ value 3 2 (3*u) [MOD d] := by
    rw [cubic,cubic]
    exact ((((Nat.ModEq.refl 243).mul (he.pow 3)).add ((Nat.ModEq.refl 162).mul (he.pow 2))).add
      ((Nat.ModEq.refl 36).mul he)).add (Nat.ModEq.refl 2)
  dsimp only
  simp only [hc.dvd_iff (dvd_refl d)]

lemma split_block (M X : ℕ) (mult : ∀ d ∈ Icc 1 M, d ∣ X) :
    let F := fun u => value 3 2 (3*u)
    let g := fun d : ℕ => (moebius d : ℝ) * Real.log d
    (∑ u ∈ Ico X (2*X), vonMangoldt (F u)) =
      (X:ℝ) * (-∑ d ∈ Icc 1 M, g d * (((range d).filter fun u => d ∣ F u).card / (d:ℝ))) -
      ∑ u ∈ Ico X (2*X), ∑ d ∈ (F u).divisors.filter (fun d => M < d), g d := by
  intro F g
  have row (u : ℕ) : vonMangoldt (F u) =
      -(∑ d ∈ Icc 1 M, g d * (if d ∣ F u then (1:ℝ) else 0)) -
      ∑ d ∈ (F u).divisors.filter (fun d => M < d), g d := by
    have hset : ((Icc 1 M).filter fun d => d ∣ F u) = (F u).divisors.filter (fun d => ¬ M < d) := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors, not_lt]
      have hpos : 0 < F u := positive u
      exact ⟨fun ⟨h,hd⟩ => ⟨⟨hd,hpos.ne'⟩,h.2⟩,
        fun ⟨⟨hd,_⟩,h⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hpos,h⟩,hd⟩⟩
    have hsum : ∑ d ∈ (F u).divisors, g d = -vonMangoldt (F u) := sum_moebius_mul_log_eq
    simp only [mul_ite,mul_one,mul_zero]
    rw [← sum_filter, hset]
    linarith [sum_filter_add_sum_filter_not (F u).divisors (fun d => M < d) g]
  simp_rw [row]
  rw [sum_sub_distrib, sum_neg_distrib, sum_comm, mul_neg, mul_sum]
  congr 2
  apply sum_congr rfl
  intro d hd
  rw [← mul_sum, periods d X (mem_Icc.mp hd).1 (mult d hd) _ (periodic_dvd d), sum_boole]
  unfold F
  ring

lemma large_exponent (u p k : ℕ) (h : p^k = value 3 2 (3*u))
    (hk : 0 < k) (hne : k ≠ 1) : 5 ≤ k := by
  have hmod : p^k % 9 = 2 := by rw [h, cubic]; omega
  have bad (x : ℕ) (hx : x < 9) : x^2%9 ≠ 2 ∧ x^3%9 ≠ 2 ∧ x^4%9 ≠ 2 := by
    interval_cases x <;> decide
  obtain ⟨h2,h3,h4⟩ := bad (p%9) (Nat.mod_lt _ (by decide))
  rw [Nat.pow_mod] at hmod
  by_contra! ht
  interval_cases k <;> omega

lemma block_size (Y u : ℕ) (hY : 1 ≤ Y) (hu : u < 2*Y^10) :
    value 3 2 (3*u) ≤ (8*Y^6)^5 := by
  have h : 9*u+2 ≤ 20*Y^10 := by have := Nat.one_le_pow 10 Y (by omega); omega
  have he : value 3 2 (3*u) = (9*u+2)^3 / 3 := by unfold value; rw [← Nat.mul_assoc]
  rw [he]
  apply (Nat.div_le_self _ _).trans
  apply (Nat.pow_le_pow_left h 3).trans
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  exact Nat.mul_le_mul_right _ (by decide : 20^3 ≤ 8^5)

lemma block_log (Y u : ℕ) (hY : 1 ≤ Y) (hu : u < 2*Y^10) :
    value 3 2 (3*u) ≤ 2^(45*Y) := by
  refine (block_size _ _ hY hu).trans ?_
  rw [mul_pow, ← pow_mul]
  calc
    8^5 * Y^(6*5) ≤ 2^15 * (2^Y)^(6*5) := Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

lemma monotone_value : StrictMono (fun u : ℕ => value 3 2 (3*u)) := by
  intro u v huv
  dsimp only
  rw [cubic, cubic]
  have h3 := Nat.pow_le_pow_left huv.le 3
  have h2 := Nat.pow_le_pow_left huv.le 2
  omega

lemma total_bound (Y : ℕ) (hY : 1 ≤ Y)
    (hno : ∀ u ∈ Ico (Y^10) (2*Y^10), ¬ (value 3 2 (3*u)).Prime) :
    (∑ u ∈ Ico (Y^10) (2*Y^10), vonMangoldt (value 3 2 (3*u))) ≤ 16200 * (Y:ℝ)^8 := by
  classical
  let F := fun u => value 3 2 (3*u)
  let B := Ico (Y^10) (2*Y^10)
  let S := B.filter fun u => IsPrimePow (F u)
  have hsub : S.image F ⊆ ((Icc 1 (8*Y^6)) ×ˢ (Icc 1 (45*Y))).image
      (fun z : ℕ × ℕ => z.1^z.2) := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨hu,hpow⟩ := mem_filter.mp hu
    obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff _).mp hpow
    have hupper := (mem_Ico.mp hu).2
    have h5 := large_exponent u p k hpk hk (by
      rintro rfl
      rw [pow_one] at hpk
      exact hno u hu (show (F u).Prime from hpk ▸ hp))
    have hp8 : p ≤ 8*Y^6 := by
      by_contra! hlt
      have hx := Nat.pow_lt_pow_left hlt (by decide : 5 ≠ 0)
      exact hx.not_ge ((Nat.pow_le_pow_right hp.pos h5).trans (hpk.le.trans (block_size Y u hY hupper)))
    have hk45 : k ≤ 45*Y := by
      by_contra! hlt
      have hx := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
      exact hx.not_ge ((Nat.pow_le_pow_left hp.two_le k).trans (hpk.le.trans (block_log Y u hY hupper)))
    exact mem_image.mpr ⟨(p,k),mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos,hp8⟩,mem_Icc.mpr ⟨hk,hk45⟩⟩,hpk⟩
  have hcard : S.card ≤ (8*Y^6)*(45*Y) := by
    have h := (card_le_card hsub).trans card_image_le
    rw [card_image_of_injective _ monotone_value.injective, card_product] at h
    simpa [Nat.card_Icc] using h
  have hpt (u : ℕ) (hu : u ∈ S) : vonMangoldt (F u) ≤ 45 * (Y:ℝ) := by
    have h := block_log Y u hY (mem_Ico.mp (mem_filter.mp hu).1).2
    refine vonMangoldt_le_log.trans ((Real.log_le_log (by exact_mod_cast positive u : 0 < (F u : ℝ))
      (Nat.cast_le.mpr h)).trans ?_)
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have same : ∑ u ∈ S, vonMangoldt (F u) = ∑ u ∈ B, vonMangoldt (F u) := by
    apply sum_subset (filter_subset _ _)
    exact fun u hu hn => vonMangoldt_eq_zero_iff.mpr (fun hp => hn (mem_filter.mpr ⟨hu,hp⟩))
  refine same.ge.trans ((sum_le_card_nsmul S _ _ hpt).trans ?_)
  rw [nsmul_eq_mul]
  have hc : (S.card:ℝ) ≤ (8*(Y:ℝ)^6)*(45*Y) := by exact_mod_cast hcard
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 45*(Y:ℝ))).trans_eq (by ring)

theorem main : H1 → H2 → OMA.R_mo_463137_R1.H1 := by
  intro small large
  refine ⟨3,2,by decide,by decide,?_⟩
  by_contra hfin
  have hfinite : Set.Finite {t : ℕ | 0 < t ∧ (value 3 2 t).Prime} := Set.not_infinite.mp hfin
  obtain ⟨B,hB⟩ := hfinite.bddAbove
  obtain ⟨c,hc,hsmall⟩ := small
  have hlog : ∀ᶠ m : ℕ in atTop, 32400 / c < (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨M,hs,hl,hm,hbig⟩ := (hsmall.and ((large (c/2) (by positivity)).and
    ((eventually_gt_atTop B).and hlog))).exists
  let Y := M.factorial
  let X := Y^10
  let F := fun u => value 3 2 (3*u)
  let g := fun d : ℕ => (moebius d : ℝ) * Real.log d
  have hY : 1 ≤ Y := Nat.factorial_pos _
  have hM : M ≤ Y := Nat.self_le_factorial _
  have hX : Y ≤ X := by simpa [X] using Nat.pow_le_pow_right hY (by decide : 1 ≤ 10)
  have hno (u : ℕ) (hu : u ∈ Ico X (2*X)) : ¬ (F u).Prime := by
    have h := (mem_Ico.mp hu).1
    intro hp
    have : 3*u ≤ B := hB (show 0 < 3*u ∧ (value 3 2 (3*u)).Prime from ⟨by omega,hp⟩)
    omega
  have hmult (d : ℕ) (hd : d ∈ Icc 1 M) : d ∣ X := by
    obtain ⟨hd1,hdM⟩ := mem_Icc.mp hd
    exact (Nat.dvd_factorial hd1 hdM).trans (dvd_pow_self Y (by decide : 10 ≠ 0))
  have hbound := total_bound Y hY hno
  rw [split_block M X hmult] at hbound
  let mainTerm := -∑ d ∈ Icc 1 M, g d * (((range d).filter fun u => d ∣ F u).card / (d:ℝ))
  let tail := ∑ u ∈ Ico X (2*X), ∑ d ∈ (F u).divisors.filter (fun d => M < d), g d
  have hs' : c ≤ mainTerm := by unfold mainTerm g F; simp only [cubic]; exact hs
  have hl' : tail ≤ c / 2 * (X:ℝ) := by unfold tail g F; simp only [cubic]; exact hl
  change (X:ℝ) * mainTerm - tail ≤ 16200 * (Y:ℝ)^8 at hbound
  have hlow : c / 2 * (X:ℝ) ≤ 16200 * (Y:ℝ)^8 := by
    linarith [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) X)]
  have hy : 1 ≤ (Y:ℝ) := by exact_mod_cast hY
  have hcy : 32400 < (Y:ℝ)^2 * c := by
    apply (div_lt_iff₀ hc).mp
    exact hbig.trans_le ((Nat.cast_le.mpr hM).trans (by nlinarith))
  unfold X at hlow
  rw [Nat.cast_pow] at hlow
  have := mul_lt_mul_of_pos_right hcy (by positivity : 0 < (Y:ℝ)^8)
  linarith

end OMA.R_mo_463137_R1_H1_R1
