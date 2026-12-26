import OMAStatements.S_oeis_a349093
import Mathlib

/-!
# Signed Pell ranks for A349093

Write n(n+1) = d y² with d squarefree. The discriminant 4d lets us use
(2n+1,y) directly. For each pair of critical prime powers, the two local
signs force the exponent to be a multiple of a single least common
multiple. The y-coordinate there divides the original y-coordinate.
-/

-- Credit: @erubboli
namespace OMA.R_oeis_a349093_R2
open OMA.S_oeis_a349093 Pell
open scoped Classical

/-- The first negative hit already satisfies the positive rank constraint. -/
def H1 : Prop := ∀ m p q d : ℕ, 1 < m → p.Prime → q.Prime → p ≠ q → p ∣ m → q ∣ m →
    0 < d → Squarefree d → d ∣ primorial (m/2) → ∀ u : Solution₁ (4*(d:ℤ)),
    IsFundamental u → ∀ r s : ℕ,
    IsLeast {j : ℕ | 0 < j ∧ (u^j).x ≡ 1 [ZMOD (↑(2*p^((m-1).factorial.factorization p) : ℕ) : ℤ)]} r →
    IsLeast {j : ℕ | 0 < j ∧ (u^j).x ≡ -1 [ZMOD (↑(2*q^((m-1).factorial.factorization q) : ℕ) : ℤ)]} s →
    r ∣ s → 3^(2*s) ≤ 4*P m+1 → ¬ d * (u^s).y.natAbs^2 ∣ P m

/-- Otherwise only an odd multiple of the negative rank can work, and it
suffices to exclude the first simultaneous candidate, not all multiples. -/
def H2 : Prop := ∀ m p q d : ℕ, 1 < m → p.Prime → q.Prime → p ≠ q → p ∣ m → q ∣ m →
    0 < d → Squarefree d → d ∣ primorial (m/2) → ∀ u : Solution₁ (4*(d:ℤ)),
    IsFundamental u → ∀ r s : ℕ,
    IsLeast {j : ℕ | 0 < j ∧ (u^j).x ≡ 1 [ZMOD (↑(2*p^((m-1).factorial.factorization p) : ℕ) : ℤ)]} r →
    IsLeast {j : ℕ | 0 < j ∧ (u^j).x ≡ -1 [ZMOD (↑(2*q^((m-1).factorial.factorization q) : ℕ) : ℤ)]} s →
    ¬ r ∣ s → 3*s ≤ Nat.lcm r s → Odd (Nat.lcm r s / s) →
    3^(2*Nat.lcm r s) ≤ 4*P m+1 → ¬ d * (u^(Nat.lcm r s)).y.natAbs^2 ∣ P m

section Ranks
variable {D M : ℤ} {u : Solution₁ D}

/-- At signed hits, the mixed term in Pell multiplication vanishes
modulo M. No assumption that M is odd or prime is required. -/
lemma mul_sign (a b : Solution₁ D) {z w : ℤ} (hz : z^2 = 1) (hw : w^2 = 1)
    (ha : a.x ≡ z [ZMOD M]) (hb : b.x ≡ w [ZMOD M]) :
    (a*b).x ≡ z*w [ZMOD M] := by
  have div (c : Solution₁ D) (v : ℤ) (hv : v^2 = 1) (hc : c.x ≡ v [ZMOD M]) :
      M ∣ D * c.y^2 := by
    rw [c.prop_y]
    have h := Int.modEq_iff_dvd.mp (hc.pow 2).symm
    rwa [hv] at h
  have both : M^2 ∣ (D*(a.y*b.y))^2 := by
    rw [show (D*(a.y*b.y))^2 = (D*a.y^2)*(D*b.y^2) by ring, sq]
    exact mul_dvd_mul (div a z hz ha) (div b w hw hb)
  have zero := Int.modEq_zero_iff_dvd.mpr ((Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp both)
  rw [Solution₁.x_mul]
  simpa using (ha.mul hb).add zero

lemma plus_rank {r : ℕ}
    (least : IsLeast {i : ℕ | 0 < i ∧ (u^i).x ≡ 1 [ZMOD M]} r)
    (k : ℕ) (hit : (u^k).x ≡ 1 [ZMOD M]) : r ∣ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases z : k = 0
    · exact z ▸ dvd_zero _
    have le := least.2 (show k ∈ {i : ℕ | 0 < i ∧ (u^i).x ≡ 1 [ZMOD M]} from ⟨by omega, hit⟩)
    have smaller : (u^(k-r)).x ≡ 1 [ZMOD M] := by
      rw [pow_sub u le]
      simpa using mul_sign (u^k) (u^r)⁻¹ (by decide) (by decide) hit
        (show ((u^r)⁻¹).x ≡ 1 [ZMOD M] by rw [Solution₁.x_inv]; exact least.1.2)
    exact (Nat.dvd_sub_iff_left le (dvd_refl r)).mp (ih _ (Nat.sub_lt (by omega) least.1.1) smaller)

lemma minus_rank {s : ℕ} (away : ¬ (1:ℤ) ≡ -1 [ZMOD M])
    (least : IsLeast {i : ℕ | 0 < i ∧ (u^i).x ≡ -1 [ZMOD M]} s)
    (k : ℕ) (hit : (u^k).x ≡ -1 [ZMOD M]) : ∃ t : ℕ, k = s * (2*t+1) := by
  have hs := least.1.1
  have pos (i : ℕ) (h : (u^i).x ≡ -1 [ZMOD M]) : 0 < i := by
    by_contra! he
    rw [show i = 0 by omega, pow_zero, Solution₁.x_one] at h
    exact away h
  have twice : (u^(2*s)).x ≡ 1 [ZMOD M] := by
    rw [two_mul,pow_add]
    simpa using mul_sign (u^s) (u^s) (by decide) (by decide) least.1.2 least.1.2
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hk := pos k hit
    have le : s ≤ k := least.2 ⟨hk,hit⟩
    by_cases big : 2*s ≤ k
    · have smaller : (u^(k-2*s)).x ≡ -1 [ZMOD M] := by
        rw [pow_sub u big]
        simpa using mul_sign (u^k) (u^(2*s))⁻¹ (by decide) (by decide) hit
          (show ((u^(2*s))⁻¹).x ≡ 1 [ZMOD M] by rw [Solution₁.x_inv]; exact twice)
      obtain ⟨t,ht⟩ := ih _ (by omega) smaller
      exact ⟨t+1, by nlinarith [Nat.sub_add_cancel big]⟩
    · have reflected : (u^(2*s-k)).x ≡ -1 [ZMOD M] := by
        rw [pow_sub u (by omega)]
        simpa using mul_sign (u^(2*s)) (u^k)⁻¹ (by decide) (by decide) twice
          (show ((u^k)⁻¹).x ≡ -1 [ZMOD M] by rw [Solution₁.x_inv]; exact hit)
      have low : s ≤ 2*s-k := least.2 ⟨pos _ reflected,reflected⟩
      exact ⟨0, by omega⟩

lemma y_divides {r k : ℕ} (h : r ∣ k) : (u^r).y.natAbs ∣ (u^k).y.natAbs := by
  obtain ⟨t,rfl⟩ := h
  rw [Int.natAbs_dvd_natAbs,pow_mul]
  induction t with
  | zero => simp [Solution₁.y_one]
  | succ t ih =>
    rw [pow_succ, Solution₁.y_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

end Ranks

-- The product and simultaneous threshold criteria are from the accepted R1.
-- Credit: @perturbedmuffin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab2f37d1206daa8fafc81f8c2af5d9bc07463272/reductions/oeis-a349093.R1.lean#L15-L185 (via LTS Wiki)
private theorem nonprime_product_mul_primorial (m : ℕ) : P m * primorial m = m.factorial := by
  have hfilter : (Finset.range (m + 1)).filter Nat.Prime = (Finset.Icc 1 m).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hpm, hp⟩
      exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
    · rintro ⟨⟨_, hpm⟩, hp⟩
      exact ⟨by omega, hp⟩
  calc
    P m * primorial m = ∏ k ∈ Finset.Icc 1 m, k := by
      rw [P, primorial, hfilter]
      exact Finset.prod_filter_not_mul_prod_filter _ Nat.Prime id
    _ = m.factorial := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_id_eq_factorial]

private theorem nonprime_product_pos (m : ℕ) : 0 < P m := by
  unfold P
  exact Finset.prod_pos fun _ h ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1

private theorem nonprime_product_factorization (m p : ℕ) (hp : p.Prime) :
    (P m).factorization p = m.factorial.factorization p - if p ≤ m then 1 else 0 := by
  have hpval : (primorial m).factorization p = if p ≤ m then 1 else 0 := by
    split_ifs with hpm
    · exact Nat.factorization_eq_one_of_squarefree (squarefree_primorial m) hp
        (hp.dvd_primorial_iff.mpr hpm)
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hpm (hp.dvd_primorial_iff.mp h))
  have hv : (P m).factorization p + (primorial m).factorization p = m.factorial.factorization p := by
    rw [← nonprime_product_mul_primorial m,
      Nat.factorization_mul (nonprime_product_pos m).ne' (primorial_ne_zero m), Finsupp.add_apply]
  rw [hpval] at hv
  omega

private theorem nonprime_product_dvd {a b : ℕ} (h : a ≤ b) : P a ∣ P b := by
  unfold P
  apply Finset.prod_dvd_prod_of_subset
  intro k hk
  obtain ⟨hmem, hn⟩ := Finset.mem_filter.mp hk
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmem
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2.trans h⟩, hn⟩

private theorem nonprime_product_step (m : ℕ) :
    P (m + 1) = if (m + 1).Prime then P m else (m + 1) * P m := by
  unfold P
  have h := Finset.insert_Icc_right_eq_Icc_succ (show 1 ≤ Order.succ m by simp)
  change insert (m + 1) (Finset.Icc 1 m) = Finset.Icc 1 (m + 1) at h
  rw [← h, Finset.filter_insert]
  by_cases hp : (m + 1).Prime
  · simp [hp]
  · simp [hp, Finset.mem_filter, Finset.mem_Icc]

private theorem nonprime_product_previous (m : ℕ) (hp : ¬ m.Prime) (hm : 1 ≤ m) :
    P m = m * P (m - 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simpa [hp] using nonprime_product_step t

private theorem earlier_nonprime (m : ℕ) (hm : 1 ≤ m) :
    ∃ a ≤ m, 1 ≤ a ∧ ¬ a.Prime ∧ P m = P a := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : (m + 1).Prime
    · obtain ⟨a, ha, hp, hnp, hP⟩ := ih (by have := h.two_le; omega)
      exact ⟨a, by omega, hp, hnp, by simpa [h, hP] using nonprime_product_step m⟩
    · exact ⟨m + 1, le_rfl, hm, h, rfl⟩

private theorem strictly_first {n m : ℕ} (hm : 1 < m) (hp : ¬ m.Prime) :
    IsLeast (S n) m ↔ n ∣ P m ∧ ¬ n ∣ P (m - 1) := by
  constructor
  · intro h
    refine ⟨h.1.2.2, ?_⟩
    intro hdiv
    obtain ⟨a, ham, ha1, hpa, hP⟩ := earlier_nonprime (m - 1) (by omega)
    have hm_a := h.2 (show a ∈ S n from ⟨ha1, hpa, by rwa [← hP]⟩)
    omega
  · rintro ⟨hdiv, hnone⟩
    refine ⟨⟨by omega, hp, hdiv⟩, ?_⟩
    intro a ha
    by_contra! hlt
    exact hnone (ha.2.2.trans (nonprime_product_dvd (by omega)))

private theorem prime_lt_of_dvd_nonprime {m p : ℕ} (hm : 1 < m) (hp : p.Prime)
    (hnp : ¬ m.Prime) (hd : p ∣ m) : p ≤ m - 1 := by
  have le := Nat.le_of_dvd (by omega : 0 < m) hd
  have ne : p ≠ m := fun he ↦ hnp (he ▸ hp)
  omega

private theorem critical_exponent {m p : ℕ} (hm : 1 < m) (hp : p.Prime)
    (hnp : ¬ m.Prime) (hd : p ∣ m) :
    (P (m - 1)).factorization p + 1 = (m - 1).factorial.factorization p := by
  have hle := prime_lt_of_dvd_nonprime hm hp hnp hd
  have h1 := (hp.dvd_iff_one_le_factorization (Nat.factorial_ne_zero (m - 1))).mp
    (hp.dvd_factorial.mpr hle)
  rw [nonprime_product_factorization _ _ hp, if_pos hle]
  omega

private theorem find_critical_prime {n m : ℕ} (hn : 0 < n) (hm : 1 < m) (hp : ¬ m.Prime)
    (hdiv : n ∣ P m) (hprev : ¬ n ∣ P (m - 1)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ n ∧ p ^ ((m - 1).factorial.factorization p) ∣ n := by
  have hnot : ¬ n.factorization ≤ (P (m - 1)).factorization :=
    fun h ↦ hprev ((Nat.factorization_le_iff_dvd hn.ne' (nonprime_product_pos _).ne').mp h)
  obtain ⟨p, hpgt⟩ : ∃ p, (P (m - 1)).factorization p < n.factorization p := by
    by_contra! h
    exact hnot (fun p ↦ h p)
  have hprime : p.Prime := by
    by_contra h
    have hzero := Nat.factorization_eq_zero_of_not_prime n h
    omega
  have hle := (Nat.factorization_le_iff_dvd hn.ne' (nonprime_product_pos _).ne').mpr hdiv p
  rw [nonprime_product_previous m hp (by omega),
    Nat.factorization_mul (by omega : m ≠ 0) (nonprime_product_pos _).ne', Finsupp.add_apply] at hle
  have hmdiv : p ∣ m := by
    by_contra h
    have hzero := Nat.factorization_eq_zero_of_not_dvd h
    omega
  have hp1 := (hprime.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  refine ⟨p, hprime, hmdiv, hp1, (hprime.pow_dvd_iff_le_factorization hn.ne').mpr ?_⟩
  rw [← critical_exponent hm hprime hp hmdiv]
  omega

private theorem collision_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 < m) (hp : ¬ m.Prime) :
    (IsLeast (S n) m ∧ IsLeast (S (n + 1)) m) ↔
      (n * (n + 1) ∣ P m ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m ∧
        p ^ ((m - 1).factorial.factorization p) ∣ n ∧
        q ^ ((m - 1).factorial.factorization q) ∣ n + 1) := by
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨hda, hna⟩ := (strictly_first hm hp).mp ha
    obtain ⟨hdb, hnb⟩ := (strictly_first hm hp).mp hb
    obtain ⟨p, hpp, hpm, hpn, hpPow⟩ := find_critical_prime (by omega) hm hp hda hna
    obtain ⟨q, hqq, hqm, hqn, hqPow⟩ := find_critical_prime (by omega) hm hp hdb hnb
    have hneq : p ≠ q := by
      rintro rfl
      have he := Nat.dvd_sub hqn hpn
      rw [show n + 1 - n = 1 by omega] at he
      exact hpp.ne_one (Nat.dvd_one.mp he)
    have hcop : n.Coprime (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact ⟨hcop.mul_dvd_of_dvd_of_dvd hda hdb, p, q, hpp, hqq, hneq, hpm, hqm, hpPow, hqPow⟩
  · rintro ⟨hdiv, p, q, hpp, hqq, _, hpm, hqm, hpa, hqa⟩
    constructor
    · apply (strictly_first hm hp).mpr
      refine ⟨(dvd_mul_right n (n + 1)).trans hdiv, ?_⟩
      intro hprev
      have hle := (hpp.pow_dvd_iff_le_factorization (nonprime_product_pos _).ne').mp (hpa.trans hprev)
      rw [← critical_exponent hm hpp hp hpm] at hle
      omega
    · apply (strictly_first hm hp).mpr
      refine ⟨(dvd_mul_left (n + 1) n).trans hdiv, ?_⟩
      intro hprev
      have hle := (hqq.pow_dvd_iff_le_factorization (nonprime_product_pos _).ne').mp (hqa.trans hprev)
      rw [← critical_exponent hm hqq hp hqm] at hle
      omega

private theorem prime_dvd_product_bound {m p : ℕ} (hp : p.Prime) (hd : p ∣ P m) : 2 * p ≤ m := by
  obtain ⟨k, hk, hkd⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff id).mp hd
  obtain ⟨⟨hk1, hkm⟩, hkn⟩ := Finset.mem_filter.mp hk |>.imp_left Finset.mem_Icc.mp
  obtain ⟨s, hs⟩ := hkd
  change k = p * s at hs
  have hs2 : 2 ≤ s := by
    by_contra! h
    interval_cases s
    · simp_all
    · apply hkn
      rw [hs, mul_one]
      exact hp
  calc
    2 * p = p * 2 := Nat.mul_comm _ _
    _ ≤ p * s := Nat.mul_le_mul_left p hs2
    _ = k := hs.symm
    _ ≤ m := hkm

lemma pell_size {d m : ℕ} (hd : 0 < d) (u : Solution₁ (4*(d:ℤ))) (hu : IsFundamental u)
    (k : ℕ) (div : d * (u^k).y.natAbs^2 ∣ P m) : 3^(2*k) ≤ 4*P m+1 := by
  have ux : 3 ≤ u.x := by
    have hy : 1 ≤ u.y := hu.2.1
    have dd : 1 ≤ (d:ℤ) := by exact_mod_cast hd
    have val : 1 ≤ (d:ℤ)*u.y^2 := one_le_mul_of_one_le_of_one_le dd (one_le_pow₀ hy)
    have pos := hu.1
    by_contra! bad
    have eq : u.x = 2 := by omega
    nlinarith [u.prop_x]
  have growth (n : ℕ) : (3:ℤ)^n ≤ (u^n).x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have yy : 0 ≤ (u^n).y := by
        cases n with
        | zero => simp
        | succ n => exact (Solution₁.y_pow_succ_pos hu.x_pos hu.2.1 n).le
      rw [pow_succ,pow_succ,Solution₁.x_mul]
      have := hu.2.1
      exact (mul_le_mul ih ux (by decide) (Solution₁.x_pow_pos hu.x_pos _).le).trans
        (le_add_of_nonneg_right (by positivity))
  have bound := Nat.le_of_dvd (nonprime_product_pos m) div
  have sq : (3:ℤ)^(2*k) ≤ (u^k).x^2 := by
    rw [mul_comm 2 k, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (growth k) 2
  have upper : (d:ℤ)*(u^k).y^2 ≤ (P m:ℤ) := by
    have h : (d:ℤ)*((u^k).y.natAbs:ℤ)^2 ≤ P m := by exact_mod_cast bound
    simpa using h
  have total : (3:ℤ)^(2*k) ≤ 4*(P m:ℤ)+1 := by linarith only [sq, upper, (u^k).prop_x]
  exact_mod_cast total

lemma primorial_support {m d : ℕ} (sf : Squarefree d) (div : d ∣ P m) :
    d ∣ primorial (m/2) := by
  rw [← Nat.prod_primeFactors_of_squarefree sf]
  apply (Nat.prod_primeFactors_dvd_iff (primorial_ne_zero _)).mpr
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have bound := prime_dvd_product_bound prime ((Nat.dvd_of_mem_primeFactors hp).trans div)
  exact prime.mem_primeFactors (prime.dvd_primorial_iff.mpr (by omega)) (primorial_ne_zero _)

lemma first_hit {D M : ℤ} (u : Solution₁ D) (z : ℤ) (k : ℕ) (hk : 0 < k)
    (hit : (u^k).x ≡ z [ZMOD M]) : ∃ r, IsLeast {j : ℕ | 0 < j ∧ (u^j).x ≡ z [ZMOD M]} r := by
  have h : ∃ j : ℕ, 0 < j ∧ (u^j).x ≡ z [ZMOD M] := ⟨k,hk,hit⟩
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hj => Nat.find_min' h hj⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349093.main := by
  intro direct delayed n m hn ha hb
  have hmp : ¬ m.Prime := ha.1.2.1
  have hm : 1 < m := by
    by_contra! h
    have hm1 : m = 1 := by have := ha.1.1; omega
    have hd := hb.1.2.2
    rw [hm1, show P 1 = 1 by decide] at hd
    exact (by omega : n+1 ≠ 1) (Nat.dvd_one.mp hd)
  obtain ⟨hdiv,p,q,hp,hq,ne,pm,qm,hpa,hqb⟩ := (collision_iff hn hm hmp).mp ⟨ha,hb⟩
  obtain ⟨d,y,hd,hy,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < n*(n+1) by positivity)
  have support := primorial_support sf ((dvd_mul_left d (y^2)).trans (eq ▸ hdiv))
  have rel : (2*(n:ℤ)+1)^2 - 4*(d:ℤ)*(y:ℤ)^2 = 1 := by
    have h : (y:ℤ)^2*d = (n:ℤ)*(n+1) := by exact_mod_cast eq
    linarith only [h]
  let a := Solution₁.mk _ _ rel
  have ax : 1 < a.x := by change 1 < 2*(n:ℤ)+1; omega
  have ay : 0 < a.y := by change 0 < (y:ℤ); omega
  obtain ⟨u,hu⟩ := IsFundamental.exists_of_not_isSquare
    (Solution₁.d_pos_of_one_lt_x ax) (Solution₁.d_nonsquare_of_one_lt_x ax)
  obtain ⟨k,hk⟩ := hu.eq_pow_of_nonneg (lt_trans zero_lt_one ax) ay.le
  have pos : 0 < k := by
    by_contra! bad
    rw [hk, show k = 0 by omega, pow_zero, Solution₁.y_one] at ay
    exact lt_irrefl _ ay
  have div : d * (u^k).y.natAbs^2 ∣ P m := by
    rw [← hk]
    change d * (y:ℤ).natAbs^2 ∣ P m
    rw [Int.natAbs_natCast, mul_comm, eq]
    exact hdiv
  let A := p^((m-1).factorial.factorization p)
  let B := q^((m-1).factorial.factorization q)
  have plus : (u^k).x ≡ 1 [ZMOD (↑(2*A : ℕ) : ℤ)] := by
    rw [← hk]
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    change _ ∣ 2*(n:ℤ)+1-1
    rw [add_sub_cancel_right]
    exact_mod_cast Nat.mul_dvd_mul_left 2 hpa
  have minus : (u^k).x ≡ -1 [ZMOD (↑(2*B : ℕ) : ℤ)] := by
    rw [← hk]
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    change _ ∣ 2*(n:ℤ)+1- -1
    rw [show 2*(n:ℤ)+1- -1 = 2*(n+1) by ring]
    exact_mod_cast Nat.mul_dvd_mul_left 2 hqb
  have away : ¬ (1:ℤ) ≡ -1 [ZMOD (↑(2*B : ℕ) : ℤ)] := by
    have exp : 0 < (m-1).factorial.factorization q := by
      have := critical_exponent hm hq hmp qm
      omega
    have big : 1 < B := one_lt_pow₀ hq.one_lt exp.ne'
    intro h
    have dv := Int.modEq_iff_dvd.mp h.symm
    have nat : 2*B ∣ 2 := by norm_num at dv; exact_mod_cast dv
    have := Nat.le_of_dvd (by decide : 0 < 2) nat
    omega
  obtain ⟨r,hr⟩ := first_hit u 1 k pos plus
  obtain ⟨s,hs⟩ := first_hit u (-1) k pos minus
  have rk := plus_rank hr k plus
  obtain ⟨t,ht⟩ := minus_rank away hs k minus
  have sk : s ∣ k := ⟨_,ht⟩
  have descend (j : ℕ) (hj : j ∣ k) : d * (u^j).y.natAbs^2 ∣ P m :=
    (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (y_divides hj) _)).trans div
  by_cases rs : r ∣ s
  · have ds := descend s sk
    exact direct m p q d hm hp hq ne pm qm hd sf support u hu r s hr hs rs (pell_size hd u hu s ds) ds
  let L := Nat.lcm r s
  have sl : s ∣ L := Nat.dvd_lcm_right _ _
  have lk : L ∣ k := Nat.lcm_dvd rk sk
  have ds := descend L lk
  have sp := hs.1.1
  have lp : 0 < L := Nat.lcm_pos hr.1.1 sp
  have mul : s * (L/s) = L := Nat.mul_div_cancel' sl
  have odd : Odd (L/s) := by
    apply (show Odd (2*t+1) from ⟨t,rfl⟩).of_dvd_nat
    apply Nat.dvd_of_mul_dvd_mul_left sp
    rwa [mul,← ht]
  have lb : 3*s ≤ L := by
    have one : L/s ≠ 1 := by
      intro e
      rw [e,mul_one] at mul
      exact rs (mul.symm ▸ (Nat.dvd_lcm_left r s : r ∣ L))
    have ge : 3 ≤ L/s := by obtain ⟨z,hz⟩ := odd; omega
    rw [mul_comm 3 s]
    exact (Nat.mul_le_mul_left s ge).trans_eq mul
  exact delayed m p q d hm hp hq ne pm qm hd sf support u hu r s hr hs rs lb odd
    (pell_size hd u hu L ds) ds

end OMA.R_oeis_a349093_R2
