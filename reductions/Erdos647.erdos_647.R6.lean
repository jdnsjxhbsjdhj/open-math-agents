import FormalConjectures.ErdosProblems.«647»

/-!
# `840 ∣ n` and `n - 1` prime: a narrowed witness search for Erdős Problem 647

`erdos_647` asks for `n > 24` with `⨆ m : Fin n, m + σ 0 m ≤ n + 2`, i.e.
in shift form `σ 0 (n - k) ≤ k + 2` for every `1 ≤ k ≤ n`.

This reduction splits it into:

- `H1`: the square-root divisor bound `σ 0 m ≤ 2 * (√m + 1)`. With it,
  shifts `k > 2 * (√n + 1)` are automatic, so only small shifts matter.
- `H2`: a witness in the narrowed form that any large witness must take:
  `n > 1770`, `840 ∣ n`, `n - 1` prime, and the shift condition only for
  `k ≤ 2 * (√n + 1)`.

The narrowing in `H2` is necessary, not an extra assumption that could
exclude a large solution: `dvd_840_of_witness` and `prime_sub_one_of_witness`
below prove that every shift-form witness `n > 1770` satisfies `840 ∣ n`
and `(n - 1).Prime` (each small factor `8, 3, 5, 7` is forced by applying
`witness_le_of_dvd_shift` to the shift landing on a multiple of it; the
alternative bounds `n ≤ 1770`). So a witness above `1770` exists iff one
exists in the `H2` shape (given `H1` for the large shifts).
-/

namespace OMA.R_Erdos647_erdos_647_R6

open ArithmeticFunction.sigma Finset

/-- Square-root divisor bound: `σ 0 m ≤ 2 * (√m + 1)` for all `m`.
    (Proved below as `sigma_zero_le_two_sqrt_succ`.) -/
def H1 : Prop :=
  ∀ m : ℕ, σ 0 m ≤ 2 * (Nat.sqrt m + 1)

/-- Narrowed witness: some `n > 1770` with `840 ∣ n`, `n - 1` prime, and
    `σ 0 (n - k) ≤ k + 2` for the small shifts `1 ≤ k ≤ 2 * (√n + 1)` only. -/
def H2 : Prop :=
  ∃ n : ℕ, 1770 < n ∧ 840 ∣ n ∧ (n - 1).Prime ∧
    ∀ k : ℕ, 0 < k → k ≤ 2 * (Nat.sqrt n + 1) → σ 0 (n - k) ≤ k + 2

/-- Divisor bound:
    if `m ≤ t ^ 2` then `τ(m) ≤ 2 * t`, where `τ = σ 0`. -/
theorem sigma_zero_le_two_mul_of_le_sq (m t : ℕ) (hm : m ≤ t ^ 2) :
    σ 0 m ≤ 2 * t := by
  rw [ArithmeticFunction.sigma_zero_apply]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hmin_le : ∀ d ∈ m.divisors, min d (m / d) ≤ t := by
      intro d hd
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      by_contra h
      push Not at h
      have h1 : t < d := lt_of_lt_of_le h (min_le_left _ _)
      have h2 : t < m / d := lt_of_lt_of_le h (min_le_right _ _)
      have h3 : t * t < d * (m / d) := Nat.mul_lt_mul'' h1 h2
      rw [Nat.mul_div_cancel' hdvd] at h3
      have h4 : t ^ 2 < m := by simpa [pow_two] using h3
      exact absurd hm (not_le_of_gt h4)
    have hmin_pos : ∀ d ∈ m.divisors, 1 ≤ min d (m / d) := by
      intro d hd
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hq : 0 < m / d :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd) hdpos
      exact Nat.le_min.mpr ⟨hdpos, hq⟩
    have hcard :
        m.divisors.card ≤ ((Finset.Icc 1 t) ×ˢ (Finset.univ : Finset Bool)).card := by
      apply Finset.card_le_card_of_injOn
        (f := fun d => (min d (m / d), decide (d ≤ m / d)))
      · intro d hd
        exact Finset.mk_mem_product
          (Finset.mem_Icc.mpr ⟨hmin_pos d hd, hmin_le d hd⟩) (Finset.mem_univ _)
      · intro a ha b hb hab
        have hadvd : a ∣ m := Nat.dvd_of_mem_divisors ha
        have hbdvd : b ∣ m := Nat.dvd_of_mem_divisors hb
        simp only [Prod.mk.injEq, decide_eq_decide] at hab
        obtain ⟨hmin, hside⟩ := hab
        by_cases ha' : a ≤ m / a
        · have hb' : b ≤ m / b := hside.mp ha'
          rw [min_eq_left ha', min_eq_left hb'] at hmin
          exact hmin
        · have hb' : ¬ b ≤ m / b := fun hb'' => ha' (hside.mpr hb'')
          rw [min_eq_right (le_of_not_ge ha'), min_eq_right (le_of_not_ge hb')] at hmin
          have ea : a = m / (m / a) := (Nat.div_div_self hadvd hm0).symm
          have eb : b = m / (m / b) := (Nat.div_div_self hbdvd hm0).symm
          rw [hmin] at ea
          exact ea.trans eb.symm
    simp [Finset.card_product] at hcard
    omega


/-- Key lower bound: if `d ∣ m` but `m ∤ d ^ 2`, then `τ m ≥ 2 * τ d`.
    Proof: some prime `p` has `v_p(m) > 2 * v_p(d)`; the divisors of `d`
    inject into those of `m` in two disjoint copies, `x ↦ x` and
    `x ↦ x * p ^ (v_p(d) + 1)`. -/
theorem two_mul_sigma_zero_le_or_dvd_sq {d m : ℕ} (hd : d ≠ 0) (hm : m ≠ 0)
    (hdm : d ∣ m) : 2 * σ 0 d ≤ σ 0 m ∨ m ∣ d ^ 2 := by
  by_cases h : m ∣ d ^ 2
  · exact Or.inr h
  · left
    have hnotle : ¬ m.factorization ≤ (d ^ 2).factorization := by
      intro hle
      exact h ((Nat.factorization_le_iff_dvd hm (pow_ne_zero 2 hd)).mp hle)
    obtain ⟨p, hpgt⟩ : ∃ p, (d ^ 2).factorization p < m.factorization p := by
      by_contra hcon
      push Not at hcon
      exact hnotle (fun q => hcon q)
    rw [Nat.factorization_pow] at hpgt
    simp only [Finsupp.smul_apply, smul_eq_mul] at hpgt
    have hpprime : p.Prime := by
      by_contra hnp
      rw [Nat.factorization_eq_zero_of_not_prime m hnp] at hpgt
      omega
    set a := d.factorization p with ha
    have hfact_le : ∀ x : ℕ, x ∣ d → ∀ q : ℕ,
        x.factorization q ≤ d.factorization q := by
      intro x hxd q
      by_cases hx0 : x = 0
      · subst hx0
        simp
      · exact (Nat.factorization_le_iff_dvd hx0 hd).mpr hxd q
    have hfact_dm : ∀ q : ℕ, d.factorization q ≤ m.factorization q :=
      (Nat.factorization_le_iff_dvd hd hm).mpr hdm
    rw [ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply]
    have hcard : (d.divisors ×ˢ (Finset.univ : Finset Bool)).card ≤
        m.divisors.card := by
      apply Finset.card_le_card_of_injOn
        (f := fun xb : ℕ × Bool => if xb.2 then xb.1 * p ^ (a + 1) else xb.1)
      · rintro ⟨x, b⟩ hx
        have hx' : x ∈ d.divisors :=
          (Finset.mem_product.mp (Finset.mem_coe.mp hx)).1
        have hxd : x ∣ d := Nat.dvd_of_mem_divisors hx'
        have hxpos : 0 < x := Nat.pos_of_mem_divisors hx'
        cases b with
        | false =>
          exact Nat.mem_divisors.mpr ⟨dvd_trans hxd hdm, hm⟩
        | true =>
          simp only [if_true]
          refine Nat.mem_divisors.mpr ⟨?_, hm⟩
          rw [← Nat.factorization_le_iff_dvd
            (mul_ne_zero (Nat.pos_iff_ne_zero.mp hxpos)
              (pow_ne_zero _ hpprime.ne_zero)) hm]
          intro q
          rw [Nat.factorization_mul (Nat.pos_iff_ne_zero.mp hxpos)
            (pow_ne_zero _ hpprime.ne_zero), Nat.factorization_pow]
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
          by_cases hq : q = p
          · rw [hq, hpprime.factorization]
            simp only [Finsupp.single_eq_same]
            have hxle := hfact_le x hxd p
            omega
          · have hsingle : p.factorization q = 0 := by
              rw [hpprime.factorization]
              exact Finsupp.single_apply_eq_zero.mpr (fun h => (hq h).elim)
            rw [hsingle]
            simp only [mul_zero, add_zero]
            exact le_trans (hfact_le x hxd q) (hfact_dm q)
      · rintro ⟨x, b⟩ hx ⟨y, c⟩ hy hxy
        have hx' : x ∈ d.divisors :=
          (Finset.mem_product.mp (Finset.mem_coe.mp hx)).1
        have hy' : y ∈ d.divisors :=
          (Finset.mem_product.mp (Finset.mem_coe.mp hy)).1
        have hxd : x ∣ d := Nat.dvd_of_mem_divisors hx'
        have hyd : y ∣ d := Nat.dvd_of_mem_divisors hy'
        dsimp only at hxy
        cases b with
        | false =>
          cases c with
          | false =>
            exact Prod.ext hxy rfl
          | true =>
            exfalso
            simp only [Bool.false_eq_true, if_false, if_true] at hxy
            have hfact := congrArg (fun z : ℕ => z.factorization p) hxy
            rw [Nat.factorization_mul (Nat.pos_of_mem_divisors hy').ne'
              (pow_ne_zero _ hpprime.ne_zero), Nat.factorization_pow,
              hpprime.factorization] at hfact
            simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
              Finsupp.single_eq_same, mul_one] at hfact
            have hxle := hfact_le x hxd p
            omega
        | true =>
          cases c with
          | false =>
            exfalso
            simp only [Bool.false_eq_true, if_false, if_true] at hxy
            have hfact := congrArg (fun z : ℕ => z.factorization p) hxy
            rw [Nat.factorization_mul (Nat.pos_of_mem_divisors hx').ne'
              (pow_ne_zero _ hpprime.ne_zero), Nat.factorization_pow,
              hpprime.factorization] at hfact
            simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
              Finsupp.single_eq_same, mul_one] at hfact
            have hyle := hfact_le y hyd p
            omega
          | true =>
            simp only [if_true] at hxy
            exact Prod.ext
              (Nat.eq_of_mul_eq_mul_right (pow_pos hpprime.pos _) hxy) rfl
    simp [Finset.card_product] at hcard
    omega


/-- If `n` is a witness in shift form and `d ∣ n - k` with
    `k + 2 < 2 * τ d`, then `n ≤ d ^ 2 + k`. -/
theorem witness_le_of_dvd_shift {n k d : ℕ}
    (h : ∀ k : ℕ, 0 < k → k ≤ n → σ 0 (n - k) ≤ k + 2)
    (hk : 0 < k) (hkn : k < n) (hd : d ≠ 0) (hdvd : d ∣ n - k)
    (hlt : k + 2 < 2 * σ 0 d) : n ≤ d ^ 2 + k := by
  have hm : n - k ≠ 0 := by omega
  rcases two_mul_sigma_zero_le_or_dvd_sq hd hm hdvd with hge | hdvd2
  · have := h k hk (le_of_lt hkn)
    omega
  · have hle : n - k ≤ d ^ 2 :=
      Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hd) 2) hdvd2
    omega


/-- Any witness `n > 1770` in shift form is divisible by 840.
    Each prime power / small factor is forced by applying
    `witness_le_of_dvd_shift` to the shift that lands on a multiple
    of it; the alternative in each case bounds `n ≤ 1770`. -/
theorem dvd_840_of_witness {n : ℕ} (hn : 1770 < n)
    (h : ∀ k : ℕ, 0 < k → k ≤ n → σ 0 (n - k) ≤ k + 2) : 840 ∣ n := by
  have key : ∀ k d : ℕ, 0 < k → k < n → d ≠ 0 → d ∣ n - k →
      k + 2 < 2 * σ 0 d → n ≤ d ^ 2 + k :=
    fun k d hk hkn hd hdvd hlt => witness_le_of_dvd_shift h hk hkn hd hdvd hlt
  have h8 : 8 ∣ n := by
    by_contra hnot
    have hmod : n % 8 ≠ 0 := by omega
    have hcases : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
    rcases hcases with hr | hr | hr | hr | hr | hr | hr
    · have := key 1 2 (by norm_num) (by omega) (by norm_num) (by omega) (by decide)
      omega
    · have := key 2 4 (by norm_num) (by omega) (by norm_num) (by omega) (by decide)
      omega
    · have := key 1 2 (by norm_num) (by omega) (by norm_num) (by omega) (by decide)
      omega
    · have := key 4 8 (by norm_num) (by omega) (by norm_num) (by omega) (by decide)
      omega
    · have := key 1 2 (by norm_num) (by omega) (by norm_num) (by omega) (by decide)
      omega
    · have := key 2 4 (by norm_num) (by omega) (by norm_num) (by omega) (by decide)
      omega
    · have := key 1 2 (by norm_num) (by omega) (by norm_num) (by omega) (by decide)
      omega
  have h3 : 3 ∣ n := by
    by_contra hnot
    have hmod : n % 3 ≠ 0 := by omega
    have hcases : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with hr | hr
    · have := key 1 3 (by norm_num) (by omega) (by norm_num) (by omega) (by decide)
      omega
    · have hdvd : 6 ∣ n - 2 := by omega
      have := key 2 6 (by norm_num) (by omega) (by norm_num) hdvd (by decide)
      omega
  have h5 : 5 ∣ n := by
    by_contra hnot
    have hmod : n % 5 ≠ 0 := by omega
    have hcases : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hcases with hr | hr | hr | hr
    · have := key 1 5 (by norm_num) (by omega) (by norm_num) (by omega) (by decide)
      omega
    · have hdvd : 10 ∣ n - 2 := by omega
      have := key 2 10 (by norm_num) (by omega) (by norm_num) hdvd (by decide)
      omega
    · have hdvd : 15 ∣ n - 3 := by omega
      have := key 3 15 (by norm_num) (by omega) (by norm_num) hdvd (by decide)
      omega
    · have hdvd : 20 ∣ n - 4 := by omega
      have := key 4 20 (by norm_num) (by omega) (by norm_num) hdvd (by decide)
      omega
  have h7 : 7 ∣ n := by
    by_contra hnot
    have hmod : n % 7 ≠ 0 := by omega
    have hcases : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
    rcases hcases with hr | hr | hr | hr | hr | hr
    · have := key 1 7 (by norm_num) (by omega) (by norm_num) (by omega) (by decide)
      omega
    · have hdvd : 14 ∣ n - 2 := by omega
      have := key 2 14 (by norm_num) (by omega) (by norm_num) hdvd (by decide)
      omega
    · have hdvd : 21 ∣ n - 3 := by omega
      have := key 3 21 (by norm_num) (by omega) (by norm_num) hdvd (by decide)
      omega
    · have hdvd : 28 ∣ n - 4 := by omega
      have := key 4 28 (by norm_num) (by omega) (by norm_num) hdvd (by decide)
      omega
    · have hdvd : 35 ∣ n - 5 := by omega
      have := key 5 35 (by norm_num) (by omega) (by norm_num) hdvd (by decide)
      omega
    · have hdvd : 42 ∣ n - 6 := by omega
      have := key 6 42 (by norm_num) (by omega) (by norm_num) hdvd (by decide)
      omega
  have h24 : 24 ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 8 3) h8 h3
  have h120 : 120 ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 24 5) h24 h5
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 120 7) h120 h7


/-- `τ m ≤ 2 * (√m + 1)`, from the step lemma `σ 0 m ≤ 2 * t`. -/
theorem sigma_zero_le_two_sqrt_succ (m : ℕ) :
    σ 0 m ≤ 2 * (Nat.sqrt m + 1) := by
  apply sigma_zero_le_two_mul_of_le_sq
  have h := Nat.lt_succ_sqrt m
  simp only [Nat.succ_eq_add_one] at h
  rw [pow_two]
  omega


/-- Only shifts `k ≤ 2 * (√n + 1)` need checking: larger shifts are
    automatic from the square-root divisor bound. -/
theorem witness_of_small_shifts {n : ℕ}
    (h : ∀ k : ℕ, 0 < k → k ≤ 2 * (Nat.sqrt n + 1) → σ 0 (n - k) ≤ k + 2) :
    ∀ k : ℕ, 0 < k → k ≤ n → σ 0 (n - k) ≤ k + 2 := by
  intro k hk _
  by_cases hsmall : k ≤ 2 * (Nat.sqrt n + 1)
  · exact h k hk hsmall
  · have h1 := sigma_zero_le_two_sqrt_succ (n - k)
    have h2 : Nat.sqrt (n - k) ≤ Nat.sqrt n :=
      Nat.sqrt_le_sqrt (Nat.sub_le n k)
    omega


/-- If `x, y` are two distinct divisors of `m` strictly between `1` and
    `m`, then `τ m ≥ 4` (the divisors `1, x, y, m` are distinct). -/
theorem four_le_sigma_zero_of_mem {m x y : ℕ} (hm : m ≠ 0)
    (hx : x ∣ m) (hy : y ∣ m) (h1x : 1 < x) (h1y : 1 < y)
    (hxm : x < m) (hym : y < m) (hxy : x ≠ y) : 4 ≤ σ 0 m := by
  rw [ArithmeticFunction.sigma_zero_apply]
  have hsub : ({1, x, y, m} : Finset ℕ) ⊆ m.divisors := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz | hz <;> rw [hz]
    · exact Nat.mem_divisors.mpr ⟨one_dvd m, hm⟩
    · exact Nat.mem_divisors.mpr ⟨hx, hm⟩
    · exact Nat.mem_divisors.mpr ⟨hy, hm⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm⟩
  have hcard : ({1, x, y, m} : Finset ℕ).card = 4 :=
    Finset.card_eq_four.mpr ⟨1, x, y, m, by omega, by omega, by omega,
      hxy, by omega, by omega, rfl⟩
  calc 4 = ({1, x, y, m} : Finset ℕ).card := hcard.symm
    _ ≤ m.divisors.card := Finset.card_le_card hsub


/-- Classification: `τ m ≤ 3` and `m > 1` imply `m` is prime or the
    square of a prime. -/
theorem prime_or_prime_sq_of_sigma_zero_le_three {m : ℕ} (hm : 1 < m)
    (h : σ 0 m ≤ 3) : m.Prime ∨ ∃ p : ℕ, p.Prime ∧ m = p ^ 2 := by
  by_cases hprime : m.Prime
  · exact Or.inl hprime
  · right
    obtain ⟨a, hadvd, ha2, halt⟩ :=
      Nat.exists_dvd_of_not_prime2 (by omega) hprime
    obtain ⟨b, rfl⟩ := hadvd
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hm
    have hb1' : b ≠ 1 := by
      rintro rfl
      simp at halt
    have hb1 : 1 < b := by omega
    have hblt : b < a * b := by
      have hmul := (Nat.mul_lt_mul_right (show 0 < b by omega)).mpr ha2
      simpa only [one_mul] using hmul
    by_cases hab2 : a = b
    · have hmsq : a * b = a ^ 2 := by rw [← hab2]; ring
      refine ⟨a, ?_, hmsq⟩
      by_contra haprime
      obtain ⟨p, hpprime, hpa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
      have hplt : p < a := by
        have hple : p ≤ a := Nat.le_of_dvd (by omega) hpa
        rcases eq_or_lt_of_le hple with rfl | hlt
        · exact absurd hpprime haprime
        · exact hlt
      have h4 := four_le_sigma_zero_of_mem (m := a * b) (x := p) (y := a)
        (by positivity) (dvd_trans hpa (dvd_mul_right a b)) (dvd_mul_right a b)
        hpprime.one_lt ha2 (by omega) halt (by omega)
      omega
    · exfalso
      have h4 := four_le_sigma_zero_of_mem (m := a * b) (x := a) (y := b)
        (by positivity) (dvd_mul_right a b) (dvd_mul_left b a)
        ha2 hb1 halt hblt hab2
      omega


/-- For a witness `n > 1770`, `n - 1` is prime: `τ (n-1) ≤ 3` forces
    prime or prime square, and a prime square would give
    `n ≡ 2 [MOD 8]`, contradicting `8 ∣ n`. -/
theorem prime_sub_one_of_witness {n : ℕ} (hn : 1770 < n)
    (h : ∀ k : ℕ, 0 < k → k ≤ n → σ 0 (n - k) ≤ k + 2) :
    (n - 1).Prime := by
  have h840 := dvd_840_of_witness hn h
  have htau : σ 0 (n - 1) ≤ 3 := h 1 (by norm_num) (by omega)
  rcases prime_or_prime_sq_of_sigma_zero_le_three (by omega) htau with
    hprime | ⟨p, hpprime, hpsq⟩
  · exact hprime
  · exfalso
    have hpodd : Odd p := by
      rcases eq_or_ne p 2 with rfl | hp2
      · omega
      · exact hpprime.odd_of_ne_two hp2
    obtain ⟨t, ht⟩ := hpodd
    obtain ⟨s, hs⟩ := Nat.even_mul_succ_self t
    have hn_eq : n = 8 * s + 2 := by
      have h1 : n = p ^ 2 + 1 := by omega
      rw [h1, ht]
      have h2 : (2 * t + 1) ^ 2 + 1 = 4 * (t * (t + 1)) + 2 := by ring
      rw [h2, hs]
      ring
    omega

/-- Any shift-form witness `n > 1770` already has the narrowed `H2` shape:
    the `840 ∣ n` and `n - 1` prime conditions in `H2` exclude no large
    solution. -/
theorem narrow_of_witness {n : ℕ} (hn : 1770 < n)
    (h : ∀ k : ℕ, 0 < k → k ≤ n → σ 0 (n - k) ≤ k + 2) :
    840 ∣ n ∧ (n - 1).Prime ∧
      ∀ k : ℕ, 0 < k → k ≤ 2 * (Nat.sqrt n + 1) → σ 0 (n - k) ≤ k + 2 :=
  ⟨dvd_840_of_witness hn h, prime_sub_one_of_witness hn h,
    fun k hk _ => by
      by_cases hkn : k ≤ n
      · exact h k hk hkn
      · have : n - k = 0 := by omega
        rw [this]
        simp⟩

theorem main : H1 → H2 → type_of% @Erdos647.erdos_647 := by
  rintro hbound ⟨n, hn, _hdvd, _hprime, hsmall⟩
  refine ⟨n, by omega, ?_⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ciSup_le fun ⟨m, hm⟩ => ?_
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · -- shift form for every `1 ≤ k ≤ n`: small shifts are `H2`,
    -- large shifts follow from the `H1` square-root bound
    have hshift : ∀ k : ℕ, 0 < k → k ≤ n → σ 0 (n - k) ≤ k + 2 := by
      intro k hk _
      by_cases hle : k ≤ 2 * (Nat.sqrt n + 1)
      · exact hsmall k hk hle
      · have h1 := hbound (n - k)
        have h2 : Nat.sqrt (n - k) ≤ Nat.sqrt n :=
          Nat.sqrt_le_sqrt (Nat.sub_le n k)
        omega
    have hk := hshift (n - m) (by omega) (by omega)
    rw [Nat.sub_sub_self (le_of_lt hm)] at hk
    show m + σ 0 m ≤ n + 2
    omega

end OMA.R_Erdos647_erdos_647_R6
