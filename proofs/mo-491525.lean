import OMAStatements.S_mo_491525

namespace OMA.S_mo_491525.Proof

open OMA.S_mo_491525

/-!
## Section 1: Elementary Arithmetic, Primality, Modular Inverses, and `sumN`
-/

private lemma oddPrime_pos {p : ℕ} (hp : IsOddPrime p) : 0 < p := by
  have := hp.1; omega

private lemma oddPrime_pow_pos {p : ℕ} (hp : IsOddPrime p) (n : ℕ) : 0 < p ^ n :=
  Nat.pow_pos (oddPrime_pos hp)

private lemma oddPrime_dvd_or_gcd_one {p : ℕ} (hp : IsOddPrime p) (x : ℤ) :
    ((p : ℤ) ∣ x) ∨ Int.gcd x p = 1 := by
  have hd : Int.gcd x p ∣ p := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right x (p : ℤ))
  rcases hp.2.2 (Int.gcd x p) hd with h1 | hp'
  · exact Or.inr h1
  · left
    have hdx : ((Int.gcd x p : ℕ) : ℤ) ∣ x := Int.gcd_dvd_left x (p : ℤ)
    rw [hp'] at hdx
    exact hdx

private lemma oddPrime_gcd_one_iff {p : ℕ} (hp : IsOddPrime p) (x : ℤ) :
    Int.gcd x p = 1 ↔ ¬ ((p : ℤ) ∣ x) := by
  constructor
  · intro hg hd
    have h1 : p ∣ Int.gcd x p := Int.dvd_gcd hd (dvd_refl (p : ℤ))
    rw [hg] at h1
    have h3 : p ≤ 1 := Nat.le_of_dvd (by omega) h1
    have := hp.1; omega
  · intro hnd
    rcases oddPrime_dvd_or_gcd_one hp x with hd | hg
    · exact absurd hd hnd
    · exact hg

private lemma oddPrime_nat_gcd_one_iff {p : ℕ} (hp : IsOddPrime p) (x : ℕ) :
    Nat.gcd x p = 1 ↔ ¬ (p ∣ x) := by
  have h1 : Int.gcd (x : ℤ) (p : ℤ) = Nat.gcd x p := rfl
  have h2 : ((p : ℤ) ∣ (x : ℤ)) ↔ p ∣ x := Int.natCast_dvd_natCast
  rw [← h1, oddPrime_gcd_one_iff hp, h2]

private lemma oddPrime_dvd_mul {p : ℕ} (hp : IsOddPrime p) {x y : ℤ}
    (h : (p : ℤ) ∣ x * y) : ((p : ℤ) ∣ x) ∨ ((p : ℤ) ∣ y) := by
  rcases oddPrime_dvd_or_gcd_one hp x with hx | hgx
  · exact Or.inl hx
  · right
    have hbez := Int.gcd_eq_gcd_ab x (p : ℤ)
    rw [hgx] at hbez
    rcases h with ⟨q, hq⟩
    refine ⟨q * x.gcdA p + y * x.gcdB p, ?_⟩
    have hmul : y = (x * y) * x.gcdA p + (p : ℤ) * (y * x.gcdB p) := by
      have : (1 : ℤ) * y = (x * x.gcdA p + (p : ℤ) * x.gcdB p) * y := by
        rw [← hbez]; simp
      grind
    rw [hq] at hmul
    grind

private lemma oddPrime_not_dvd_two {p : ℕ} (hp : IsOddPrime p) : ¬ ((p : ℤ) ∣ 2) := by
  intro hd
  have h1 : p ∣ 2 := Int.natCast_dvd_natCast.mp hd
  have h2 : p ≤ 2 := Nat.le_of_dvd (by omega) h1
  have := hp.1; omega

private lemma dvd_prime_pow {p : ℕ} (hp : IsOddPrime p) :
    ∀ (n d : ℕ), d ∣ p ^ n → ∃ j : ℕ, j ≤ n ∧ d = p ^ j
  | 0, d, hd => by
    have : d = 1 := Nat.eq_one_of_dvd_one hd
    exact ⟨0, le_refl 0, this⟩
  | n + 1, d, hd => by
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨d', rfl⟩
      have hd' : d' ∣ p ^ n := by
        rcases hd with ⟨q, hq⟩
        have hpos := oddPrime_pos hp
        refine ⟨q, ?_⟩
        rw [Nat.pow_succ'] at hq
        have : p * (d' * q) = p * p ^ n := by grind
        exact Nat.eq_of_mul_eq_mul_left hpos this.symm
      obtain ⟨j, hj, rfl⟩ := dvd_prime_pow hp n d' hd'
      exact ⟨j + 1, by omega, by rw [Nat.pow_succ']⟩
    · have hcop : Nat.gcd d p = 1 := (oddPrime_nat_gcd_one_iff hp d).mpr hpd
      have hd1 : d ∣ p ^ n := by
        have hbez := Int.gcd_eq_gcd_ab (d : ℤ) (p : ℤ)
        have hg : Int.gcd (d : ℤ) (p : ℤ) = 1 := hcop
        rw [hg] at hbez
        rcases hd with ⟨q, hq⟩
        have hpn : ((d : ℤ) ∣ ((p ^ n : ℕ) : ℤ)) := by
          refine ⟨((p ^ n : ℕ) : ℤ) * Int.gcdA (d : ℤ) (p : ℤ) + (q : ℤ) * Int.gcdB (d : ℤ) (p : ℤ), ?_⟩
          have hq' : ((p ^ n : ℕ) : ℤ) * (p : ℤ) = (d : ℤ) * (q : ℤ) := by
            have : p ^ n * p = d * q := by rw [← Nat.pow_succ]; exact hq
            exact_mod_cast this
          have : (1 : ℤ) * ((p ^ n : ℕ) : ℤ) =
              ((d : ℤ) * Int.gcdA (d : ℤ) (p : ℤ) + (p : ℤ) * Int.gcdB (d : ℤ) (p : ℤ)) *
                ((p ^ n : ℕ) : ℤ) := by
            rw [← hbez]; simp
          grind
        exact Int.natCast_dvd_natCast.mp hpn
      obtain ⟨j, hj, rfl⟩ := dvd_prime_pow hp n d hd1
      exact ⟨j, by omega, rfl⟩

private lemma oddPrime_gcd_pow_one {p : ℕ} (hp : IsOddPrime p) {x : ℕ}
    (hx : Nat.gcd x p = 1) (n : ℕ) : Nat.gcd x (p ^ n) = 1 := by
  have hd : Nat.gcd x (p ^ n) ∣ p ^ n := Nat.gcd_dvd_right x (p ^ n)
  obtain ⟨j, _, hj⟩ := dvd_prime_pow hp n (Nat.gcd x (p ^ n)) hd
  cases j with
  | zero => exact hj
  | succ j' =>
    have hpx : p ∣ x := by
      have h1 : p ^ (j' + 1) ∣ x := by rw [← hj]; exact Nat.gcd_dvd_left x (p ^ n)
      exact dvd_trans ⟨p ^ j', by rw [Nat.pow_succ']⟩ h1
    exact absurd hpx ((oddPrime_nat_gcd_one_iff hp x).mp hx)

private lemma oddPrime_pow_dvd_mul_of_coprime {p : ℕ} (hp : IsOddPrime p) {x y : ℤ} {n : ℕ}
    (hx : Int.gcd x p = 1) (h : ((p ^ n : ℕ) : ℤ) ∣ x * y) : ((p ^ n : ℕ) : ℤ) ∣ y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    have hpxy : (p : ℤ) ∣ x * y := dvd_trans ⟨((p ^ n : ℕ) : ℤ), by rw [Nat.pow_succ']; push_cast; rfl⟩ h
    have hpy : (p : ℤ) ∣ y := by
      rcases oddPrime_dvd_mul hp hpxy with hpx | hpy
      · exact absurd hpx ((oddPrime_gcd_one_iff hp x).mp hx)
      · exact hpy
    rcases hpy with ⟨y', rfl⟩
    have h' : ((p ^ n : ℕ) : ℤ) ∣ x * y' := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hpos : (p : ℤ) ≠ 0 := by have := oddPrime_pos hp; omega
      have : (p : ℤ) * (x * y') = (p : ℤ) * (((p ^ n : ℕ) : ℤ) * q) := by
        rw [Nat.pow_succ'] at hq; push_cast at hq; grind
      exact Int.eq_of_mul_eq_mul_left hpos this
    rcases ih h' with ⟨q', hq'⟩
    refine ⟨q', ?_⟩
    rw [Nat.pow_succ']; push_cast; rw [hq']; grind

private lemma modInv_mul_dvd {x M : ℕ} (hM : 1 ≤ M) (hg : Nat.gcd x M = 1) :
    (M : ℤ) ∣ (x : ℤ) * (modInv x M : ℤ) - 1 := by
  have hbez := Int.gcd_eq_gcd_ab (x : ℤ) (M : ℤ)
  have hg' : Int.gcd (x : ℤ) (M : ℤ) = 1 := hg
  rw [hg'] at hbez
  have hrem_nn : 0 ≤ Int.gcdA (x : ℤ) (M : ℤ) % (M : ℤ) := Int.emod_nonneg _ (by omega)
  have hinv_eq : (modInv x M : ℤ) = Int.gcdA (x : ℤ) (M : ℤ) % (M : ℤ) := by
    simp only [modInv]
    exact Int.toNat_of_nonneg hrem_nn
  rw [hinv_eq]
  have hdiv := Int.mul_ediv_add_emod (Int.gcdA (x : ℤ) (M : ℤ)) (M : ℤ)
  refine ⟨-(Int.gcdB (x : ℤ) (M : ℤ) + (x : ℤ) * (Int.gcdA (x : ℤ) (M : ℤ) / (M : ℤ))), ?_⟩
  grind

private lemma modInv_congr_of_mul {M : ℕ} {x v w : ℤ}
    (hv : (M : ℤ) ∣ x * v - 1) (hw : (M : ℤ) ∣ x * w - 1) :
    (M : ℤ) ∣ v - w := by
  rcases hv with ⟨qv, hqv⟩
  rcases hw with ⟨qw, hqw⟩
  refine ⟨w * qv - v * qw, ?_⟩
  have : v - w = w * (x * v - 1) - v * (x * w - 1) := by grind
  rw [this, hqv, hqw]
  grind

private lemma sumN_congr {n : ℕ} {g1 g2 : ℕ → ℂ} (h : ∀ i, i < n → g1 i = g2 i) :
    sumN g1 n = sumN g2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private lemma sumN_zero (n : ℕ) : sumN (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumN, ih]

private lemma sumN_const (c : ℂ) (n : ℕ) : sumN (fun _ => c) n = (n : ℂ) * c := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    simp only [sumN, ih, Nat.cast_succ]
    ring

private lemma sumN_add (g1 g2 : ℕ → ℂ) (n : ℕ) :
    sumN (fun i => g1 i + g2 i) n = sumN g1 n + sumN g2 n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    simp only [sumN, ih]
    ring

private lemma sumN_mul_left (c : ℂ) (g : ℕ → ℂ) (n : ℕ) :
    sumN (fun i => c * g i) n = c * sumN g n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    simp only [sumN, ih]
    ring

private lemma sumN_mul_right (g : ℕ → ℂ) (c : ℂ) (n : ℕ) :
    sumN (fun i => g i * c) n = sumN g n * c := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    simp only [sumN, ih]
    ring

private lemma sumN_conj (g : ℕ → ℂ) (n : ℕ) :
    starRingEnd ℂ (sumN g n) = sumN (fun i => starRingEnd ℂ (g i)) n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    simp only [sumN, map_add, ih]

private lemma sumN_comm (g : ℕ → ℕ → ℂ) (m n : ℕ) :
    sumN (fun i => sumN (fun j => g i j) n) m = sumN (fun j => sumN (fun i => g i j) m) n := by
  induction n with
  | zero => simp [sumN, sumN_zero]
  | succ n ih =>
    simp only [sumN]
    rw [sumN_add, ih]

private lemma sumN_add_split (g : ℕ → ℂ) (m n : ℕ) :
    sumN g (m + n) = sumN g m + sumN (fun j => g (m + j)) n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [sumN, ih]
    ring

private lemma sumN_split_mul (A B : ℕ) (g : ℕ → ℂ) :
    sumN g (A * B) = sumN (fun u => sumN (fun t => g (u + A * t)) B) A := by
  induction B with
  | zero => simp [sumN, sumN_zero]
  | succ B ih =>
    rw [Nat.mul_succ, sumN_add_split, ih]
    have hcomm : sumN (fun j => g (A * B + j)) A = sumN (fun u => g (u + A * B)) A :=
      sumN_congr fun u _ => by rw [Nat.add_comm]
    rw [hcomm, ← sumN_add]
    exact sumN_congr fun u _ => rfl

private lemma sumN_shift_one {n : ℕ} (g : ℕ → ℂ) (hper : g n = g 0) :
    sumN (fun i => g (i + 1)) n = sumN g n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h1 : sumN g (1 + n) = g 0 + sumN (fun j => g (1 + j)) n := by
      rw [sumN_add_split]
      simp [sumN]
    have h2 : sumN (fun i => g (i + 1)) (n + 1) = sumN (fun j => g (1 + j)) n + g (n + 1) := by
      simp only [sumN]
      have : sumN (fun i => g (i + 1)) n = sumN (fun j => g (1 + j)) n :=
        sumN_congr fun j _ => by rw [Nat.add_comm]
      rw [this]
    have h3 : sumN g (n + 1) = sumN g (1 + n) := by rw [Nat.add_comm]
    rw [h2, hper, h3, h1]
    ring

private lemma sumN_shift {n : ℕ} (g : ℕ → ℂ) (hper : ∀ i, g (i + n) = g i) (a : ℕ) :
    sumN (fun i => g (i + a)) n = sumN g n := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hstep : sumN (fun i => g (i + (a + 1))) n = sumN (fun i => g (i + a)) n := by
      have h1 : (fun i => g (i + (a + 1))) = (fun i => (fun j => g (j + a)) (i + 1)) := by
        funext i; congr 1; omega
      rw [h1]
      exact sumN_shift_one (fun j => g (j + a)) (by
        have : n + a = a + n := by omega
        rw [this, hper a, Nat.zero_add])
    rw [hstep, ih]

private lemma sumN_eq_one_term {N u0 : ℕ} {g : ℕ → ℂ} (hu0 : u0 < N)
    (hzero : ∀ u, u < N → u ≠ u0 → g u = 0) : sumN g N = g u0 := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [sumN]
    by_cases h : u0 = N
    · subst h
      have hprev : sumN g u0 = 0 := by
        rw [sumN_congr (g2 := fun _ => 0) (fun u hu => hzero u (by omega) (by omega)), sumN_zero]
      rw [hprev, zero_add]
    · have hN0 : g N = 0 := hzero N (by omega) (fun heq => h heq.symm)
      rw [ih (by omega) (fun u hu hne => hzero u (by omega) hne), hN0, add_zero]

private lemma sumN_eq_two_terms {N u1 u2 : ℕ} {g : ℕ → ℂ}
    (hu1 : u1 < N) (hu2 : u2 < N) (hne : u1 ≠ u2)
    (hzero : ∀ u, u < N → u ≠ u1 → u ≠ u2 → g u = 0) :
    sumN g N = g u1 + g u2 := by
  let g1 : ℕ → ℂ := fun u => if u = u1 then g u1 else 0
  let g2 : ℕ → ℂ := fun u => if u = u2 then g u2 else 0
  have hsplit : sumN g N = sumN (fun u => g1 u + g2 u) N := by
    refine sumN_congr fun u hu => ?_
    dsimp only [g1, g2]
    by_cases h1 : u = u1
    · subst h1; simp [hne]
    · by_cases h2 : u = u2
      · subst h2; simp [h1]
      · simp [h1, h2, hzero u hu h1 h2]
  rw [hsplit, sumN_add]
  have s1 : sumN g1 N = g u1 := by
    have := sumN_eq_one_term (g := g1) hu1 (fun u _ h => by simp [g1, h])
    simpa [g1] using this
  have s2 : sumN g2 N = g u2 := by
    have := sumN_eq_one_term (g := g2) hu2 (fun u _ h => by simp [g2, h])
    simpa [g2] using this
  rw [s1, s2]

private lemma normSq_add_le (z1 z2 : ℂ) :
    Complex.normSq (z1 + z2) ≤ 2 * (Complex.normSq z1 + Complex.normSq z2) := by
  have h1 := Complex.normSq_add z1 z2
  have h2 := Complex.normSq_sub z1 z2
  have hnn : 0 ≤ Complex.normSq (z1 - z2) := Complex.normSq_nonneg _
  have hsum : Complex.normSq (z1 + z2) + Complex.normSq (z1 - z2) =
      2 * (Complex.normSq z1 + Complex.normSq z2) := by
    rw [h1, h2]; ring
  calc Complex.normSq (z1 + z2)
      = Complex.normSq (z1 + z2) + 0 := (add_zero _).symm
    _ ≤ Complex.normSq (z1 + z2) + Complex.normSq (z1 - z2) := add_le_add (le_refl _) hnn
    _ = 2 * (Complex.normSq z1 + Complex.normSq z2) := hsum

/-!
## Section 2: Primitive Additive Character Properties and Quadratic Gauss Sum Norm
-/

private lemma psi_neg_mul {p m : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ) (x : ℤ) :
    ψ (-x) * ψ x = 1 := by
  rw [← hψ.2.1 (-x) x, neg_add_cancel, hψ.1]

private lemma psi_ne_zero {p m : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ) (x : ℤ) :
    ψ x ≠ 0 := by
  intro h0
  have h := psi_neg_mul hψ x
  rw [h0, mul_zero] at h
  exact zero_ne_one h

private lemma psi_sub {p m : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ) (x y : ℤ) :
    ψ (x - y) = ψ x * ψ (-y) := by
  rw [sub_eq_add_neg, hψ.2.1]

private lemma psi_mul_nat {p m : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ) (x : ℤ) (n : ℕ) :
    ψ (x * (n : ℤ)) = (ψ x) ^ n := by
  induction n with
  | zero => simp [hψ.1]
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, hψ.2.1, ih, pow_succ]

private lemma psi_mul_int_of_eq_one {p m : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ)
    {x : ℤ} (hx : ψ x = 1) (k : ℤ) : ψ (x * k) = 1 := by
  induction k using Int.induction_on with
  | zero => simp [hψ.1]
  | succ n ih =>
    rw [mul_add, mul_one, hψ.2.1, ih, hx, mul_one]
  | pred n ih =>
    rw [mul_sub, mul_one, psi_sub hψ, ih, one_mul]
    have hneg := psi_neg_mul hψ x
    rw [hx, mul_one] at hneg
    exact hneg

private lemma psi_mod_eq {p m : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ) {x y : ℤ}
    (h : ((p ^ m : ℕ) : ℤ) ∣ x - y) : ψ x = ψ y := by
  rcases h with ⟨k, hk⟩
  have hx : x = y + ((p ^ m : ℕ) : ℤ) * k := by omega
  rw [hx, hψ.2.1, psi_mul_int_of_eq_one hψ hψ.2.2.1 k, mul_one]

private lemma real_pow_eq_one_imp {r : ℝ} {n : ℕ} (hr : 0 ≤ r) (hn : 1 ≤ n) (h : r ^ n = 1) :
    r = 1 := by
  have hlt_pow : ∀ (a : ℝ), 0 ≤ a → a < 1 → a ^ n < 1 := by
    intro a ha0 ha1
    have hpow_le : ∀ k : ℕ, 1 ≤ k → a ^ k ≤ a := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k' =>
          have h1 := ih (by omega)
          rw [pow_succ]
          calc a ^ (k' + 1) * a ≤ a * a := mul_le_mul_of_nonneg_right h1 ha0
            _ ≤ a * 1 := mul_le_mul_of_nonneg_left (le_of_lt ha1) ha0
            _ = a := mul_one a
    exact lt_of_le_of_lt (hpow_le n hn) ha1
  have hgt_pow : ∀ (a : ℝ), 1 < a → 1 < a ^ n := by
    intro a ha1
    have hpow_ge : ∀ k : ℕ, 1 ≤ k → a ≤ a ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k' =>
          have h1 := ih (by omega)
          have h0 : 0 ≤ a := le_trans (by norm_num) (le_of_lt ha1)
          rw [pow_succ]
          calc a = a * 1 := (mul_one a).symm
            _ ≤ a * a := mul_le_mul_of_nonneg_left (le_of_lt ha1) h0
            _ ≤ a ^ (k' + 1) * a := mul_le_mul_of_nonneg_right h1 h0
    exact lt_of_lt_of_le ha1 (hpow_ge n hn)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (hlt_pow r hr hlt) h
  · exact ne_of_gt (hgt_pow r hgt) h

private lemma psi_normSq_eq_one {p m : ℕ} (hp : IsOddPrime p) {ψ : ℤ → ℂ}
    (hψ : IsPrimAddChar p m ψ) (x : ℤ) : Complex.normSq (ψ x) = 1 := by
  have hpow : (ψ x) ^ (p ^ m) = 1 := by
    rw [← psi_mul_nat hψ x (p ^ m), mul_comm]
    exact psi_mul_int_of_eq_one hψ hψ.2.2.1 x
  have hns : (Complex.normSq (ψ x)) ^ (p ^ m) = 1 := by
    rw [← map_pow Complex.normSq, hpow, map_one]
  exact real_pow_eq_one_imp (Complex.normSq_nonneg _) (oddPrime_pow_pos hp m) hns

private lemma psi_conj {p m : ℕ} (hp : IsOddPrime p) {ψ : ℤ → ℂ}
    (hψ : IsPrimAddChar p m ψ) (x : ℤ) : starRingEnd ℂ (ψ x) = ψ (-x) := by
  have h1 : ψ x * starRingEnd ℂ (ψ x) = 1 := by
    rw [Complex.mul_conj, psi_normSq_eq_one hp hψ x]
    simp
  have h2 : ψ x * ψ (-x) = 1 := by
    rw [mul_comm]; exact psi_neg_mul hψ x
  exact mul_left_cancel₀ (psi_ne_zero hψ x) (h1.trans h2.symm)

private lemma geom_sum_eq_zero {ω : ℂ} {n : ℕ} (hne : ω ≠ 1) (hpow : ω ^ n = 1) :
    sumN (fun t => ω ^ t) n = 0 := by
  have htele : ∀ k : ℕ, (ω - 1) * sumN (fun t => ω ^ t) k = ω ^ k - 1 := by
    intro k
    induction k with
    | zero => simp [sumN]
    | succ k ih =>
      simp only [sumN]
      rw [mul_add, ih, pow_succ]
      ring
  have h0 : (ω - 1) * sumN (fun t => ω ^ t) n = 0 := by
    rw [htele n, hpow, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)

private lemma char_orthog_dvd {p m r : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ)
    (hrm : r ≤ m) {d : ℤ} (hd : ((p ^ r : ℕ) : ℤ) ∣ d) :
    sumN (fun t => ψ (((p ^ (m - r) : ℕ) : ℤ) * d * (t : ℤ))) (p ^ r) = ((p ^ r : ℕ) : ℂ) := by
  rcases hd with ⟨q, hq⟩
  have h1 : sumN (fun t => ψ (((p ^ (m - r) : ℕ) : ℤ) * d * (t : ℤ))) (p ^ r) =
      sumN (fun _ => (1 : ℂ)) (p ^ r) := by
    refine sumN_congr fun t _ => ?_
    have hmul : ((p ^ (m - r) : ℕ) : ℤ) * d * (t : ℤ) = ((p ^ m : ℕ) : ℤ) * (q * (t : ℤ)) := by
      have hexp : p ^ (m - r) * p ^ r = p ^ m := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hrm]
      have hexp' : ((p ^ (m - r) : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) := by
        exact_mod_cast hexp
      rw [hq]; grind
    rw [hmul]
    exact psi_mul_int_of_eq_one hψ hψ.2.2.1 (q * (t : ℤ))
  rw [h1, sumN_const, mul_one]

private lemma char_orthog_not_dvd {p m r : ℕ} (hp : IsOddPrime p) {ψ : ℤ → ℂ}
    (hψ : IsPrimAddChar p m ψ) (hr : 1 ≤ r) (hrm : r ≤ m) {d : ℤ}
    (hnd : ¬ (((p ^ r : ℕ) : ℤ) ∣ d)) :
    sumN (fun t => ψ (((p ^ (m - r) : ℕ) : ℤ) * d * (t : ℤ))) (p ^ r) = 0 := by
  let ω : ℂ := ψ (((p ^ (m - r) : ℕ) : ℤ) * d)
  have hsum : sumN (fun t => ψ (((p ^ (m - r) : ℕ) : ℤ) * d * (t : ℤ))) (p ^ r) =
      sumN (fun t => ω ^ t) (p ^ r) :=
    sumN_congr fun t _ => psi_mul_nat hψ _ t
  rw [hsum]
  have hpow : ω ^ (p ^ r) = 1 := by
    dsimp only [ω]
    rw [← psi_mul_nat hψ]
    have hmul : ((p ^ (m - r) : ℕ) : ℤ) * d * ((p ^ r : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) * d := by
      have hexp : p ^ (m - r) * p ^ r = p ^ m := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hrm]
      have hexp' : ((p ^ (m - r) : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) := by
        exact_mod_cast hexp
      grind
    rw [hmul]
    exact psi_mul_int_of_eq_one hψ hψ.2.2.1 d
  have hne : ω ≠ 1 := by
    intro h1
    have hg_dvd : Int.gcd d ((p ^ r : ℕ) : ℤ) ∣ p ^ r := by
      have := Int.gcd_dvd_right d ((p ^ r : ℕ) : ℤ)
      exact Int.natCast_dvd_natCast.mp this
    obtain ⟨j, hjle, hj⟩ := dvd_prime_pow hp r (Int.gcd d ((p ^ r : ℕ) : ℤ)) hg_dvd
    have hjlt : j < r := by
      by_contra hge
      have hjeq : j = r := by omega
      rw [hjeq] at hj
      have hdvd := Int.gcd_dvd_left d ((p ^ r : ℕ) : ℤ)
      rw [hj] at hdvd
      exact hnd hdvd
    have hbez := Int.gcd_eq_gcd_ab d ((p ^ r : ℕ) : ℤ)
    rw [hj] at hbez
    have heq : ((p ^ (m - 1) : ℕ) : ℤ) =
        (((p ^ (m - r) : ℕ) : ℤ) * d) * (((p ^ (r - 1 - j) : ℕ) : ℤ) * Int.gcdA d ((p ^ r : ℕ) : ℤ)) +
        ((p ^ m : ℕ) : ℤ) * (((p ^ (r - 1 - j) : ℕ) : ℤ) * Int.gcdB d ((p ^ r : ℕ) : ℤ)) := by
      have he1 : p ^ (m - 1) = p ^ (m - r) * p ^ (r - 1 - j) * p ^ j := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      have he2 : p ^ (m - r) * p ^ (r - 1 - j) * p ^ r = p ^ m * p ^ (r - 1 - j) := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      have he1' : ((p ^ (m - 1) : ℕ) : ℤ) =
          ((p ^ (m - r) : ℕ) : ℤ) * ((p ^ (r - 1 - j) : ℕ) : ℤ) * ((p ^ j : ℕ) : ℤ) := by
        exact_mod_cast he1
      have he2' : ((p ^ (m - r) : ℕ) : ℤ) * ((p ^ (r - 1 - j) : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) =
          ((p ^ m : ℕ) : ℤ) * ((p ^ (r - 1 - j) : ℕ) : ℤ) := by
        exact_mod_cast he2
      rw [he1', hbez]
      grind
    have hbad : ψ ((p ^ (m - 1) : ℕ) : ℤ) = 1 := by
      rw [heq, hψ.2.1, psi_mul_int_of_eq_one hψ h1 _, psi_mul_int_of_eq_one hψ hψ.2.2.1 _, mul_one]
    exact hψ.2.2.2 hbad
  exact geom_sum_eq_zero hne hpow

private lemma quadGaussSum_normSq {p m : ℕ} (hp : IsOddPrime p) (hm : 1 ≤ m)
    {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ) {c : ℤ} (hc : Int.gcd c p = 1) :
    Complex.normSq (quadGaussSum p m ψ c) = (p : ℝ) := by
  have hcast : ((Complex.normSq (quadGaussSum p m ψ c) : ℝ) : ℂ) = ((p : ℝ) : ℂ) := by
    rw [← Complex.mul_conj]
    simp only [quadGaussSum, sumN_conj]
    rw [← sumN_mul_right]
    have hstep1 :
        sumN (fun s => ψ (((p ^ (m - 1) : ℕ) : ℤ) * c * ((s : ℤ) * (s : ℤ))) *
          sumN (fun t => starRingEnd ℂ (ψ (((p ^ (m - 1) : ℕ) : ℤ) * c * ((t : ℤ) * (t : ℤ))))) p) p =
        sumN (fun t => sumN (fun s =>
          ψ (((p ^ (m - 1) : ℕ) : ℤ) * c * ((s : ℤ) * (s : ℤ) - (t : ℤ) * (t : ℤ)))) p) p := by
      have h1 :
          sumN (fun s => ψ (((p ^ (m - 1) : ℕ) : ℤ) * c * ((s : ℤ) * (s : ℤ))) *
            sumN (fun t => starRingEnd ℂ (ψ (((p ^ (m - 1) : ℕ) : ℤ) * c * ((t : ℤ) * (t : ℤ))))) p) p =
          sumN (fun s => sumN (fun t =>
            ψ (((p ^ (m - 1) : ℕ) : ℤ) * c * ((s : ℤ) * (s : ℤ) - (t : ℤ) * (t : ℤ)))) p) p := by
        refine sumN_congr fun s _ => ?_
        rw [← sumN_mul_left]
        refine sumN_congr fun t _ => ?_
        rw [psi_conj hp hψ, ← hψ.2.1]
        congr 1; ring
      rw [h1, sumN_comm]
    rw [hstep1]
    have hstep2 :
        sumN (fun t => sumN (fun s =>
          ψ (((p ^ (m - 1) : ℕ) : ℤ) * c * ((s : ℤ) * (s : ℤ) - (t : ℤ) * (t : ℤ)))) p) p =
        sumN (fun t => sumN (fun u =>
          ψ (((p ^ (m - 1) : ℕ) : ℤ) * c * ((u : ℤ) * (u : ℤ))) *
            ψ (((p ^ (m - 1) : ℕ) : ℤ) * (2 * c * (u : ℤ)) * (t : ℤ))) p) p := by
      refine sumN_congr fun t _ => ?_
      let g : ℕ → ℂ := fun s => ψ (((p ^ (m - 1) : ℕ) : ℤ) * c * ((s : ℤ) * (s : ℤ) - (t : ℤ) * (t : ℤ)))
      have hper : ∀ i, g (i + p) = g i := by
        intro i
        dsimp only [g]
        apply psi_mod_eq hψ
        have hexp : ((p ^ (m - 1) : ℕ) : ℤ) * (p : ℤ) = ((p ^ m : ℕ) : ℤ) := by
          have : p ^ (m - 1) * p = p ^ m := by
            rw [← Nat.pow_succ]; congr 1; omega
          exact_mod_cast this
        refine ⟨c * (2 * (i : ℤ) + (p : ℤ)), ?_⟩
        rw [Nat.cast_add]; grind
      have hsh := (sumN_shift g hper t).symm
      rw [hsh]
      refine sumN_congr fun u _ => ?_
      dsimp only [g]
      rw [← hψ.2.1]
      congr 1; rw [Nat.cast_add]; ring
    rw [hstep2, sumN_comm]
    have hstep3 :
        sumN (fun u => sumN (fun t =>
          ψ (((p ^ (m - 1) : ℕ) : ℤ) * c * ((u : ℤ) * (u : ℤ))) *
            ψ (((p ^ (m - 1) : ℕ) : ℤ) * (2 * c * (u : ℤ)) * (t : ℤ))) p) p =
        ((p : ℕ) : ℂ) := by
      have h0 : 0 < p := oddPrime_pos hp
      rw [sumN_eq_one_term h0]
      · simp only [Nat.cast_zero, mul_zero, zero_mul, hψ.1, sumN_const, mul_one]
      · intro u hu hne
        rw [sumN_mul_left]
        have hnd : ¬ (((p ^ 1 : ℕ) : ℤ) ∣ 2 * c * (u : ℤ)) := by
          rw [Nat.pow_one]
          intro hd
          rcases oddPrime_dvd_mul hp hd with h2c | hu_dvd
          · rcases oddPrime_dvd_mul hp h2c with h2 | hc_dvd
            · exact oddPrime_not_dvd_two hp h2
            · exact (oddPrime_gcd_one_iff hp c).mp hc hc_dvd
          · have hnat : p ∣ u := Int.natCast_dvd_natCast.mp hu_dvd
            rcases hnat with ⟨q, hq⟩
            cases q with
            | zero => simp at hq; exact hne hq
            | succ q' =>
              have hge : p ≤ p * (q' + 1) := by
                calc p = p * 1 := (Nat.mul_one p).symm
                  _ ≤ p * (q' + 1) := Nat.mul_le_mul_left p (by omega)
              omega
        have horth := char_orthog_not_dvd hp hψ (le_refl 1) hm hnd
        rw [Nat.pow_one] at horth
        rw [horth, mul_zero]
    rw [hstep3]
    simp
  exact Complex.ofReal_inj.mp hcast

/-!
## Section 3: Hensel Lifting and Uniqueness of Stationary Points
-/

private lemma hensel_lift_quad {p : ℕ} (hp : IsOddPrime p) {a b : ℤ}
    (ha : Int.gcd a p = 1) (hb : Int.gcd b p = 1) (hs : HasStationaryPointModP p a b) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ u : ℕ, 1 ≤ u ∧ u < p ^ n ∧ Nat.gcd u p = 1 ∧
        ((p ^ n : ℕ) : ℤ) ∣ a * ((u : ℤ) * (u : ℤ)) - b
  | 0, h => by omega
  | 1, _ => by
    rcases hs with ⟨w, hw⟩
    let u := w % p
    have hpos := oddPrime_pos hp
    have hlt : u < p := Nat.mod_lt w hpos
    have hmod_w : (p : ℤ) ∣ (w : ℤ) - (u : ℤ) := by
      refine ⟨((w / p : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod w p
      dsimp only [u]; omega
    have hdiv_u : (p : ℤ) ∣ a * ((u : ℤ) * (u : ℤ)) - b := by
      have hdiv_w : (p : ℤ) ∣ a * ((w : ℤ) * (w : ℤ)) - b := Int.dvd_of_emod_eq_zero hw
      rcases hmod_w with ⟨q1, hq1⟩
      rcases hdiv_w with ⟨q2, hq2⟩
      refine ⟨q2 - a * q1 * ((w : ℤ) + (u : ℤ)), ?_⟩
      grind
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0] at hdiv_u
      simp only [Nat.cast_zero, mul_zero, zero_sub, dvd_neg] at hdiv_u
      exact (oddPrime_gcd_one_iff hp b).mp hb hdiv_u
    have hgu : Nat.gcd u p = 1 := by
      apply (oddPrime_nat_gcd_one_iff hp u).mpr
      intro hpu
      have := Nat.le_of_dvd (by omega) hpu
      omega
    refine ⟨u, by omega, by rw [Nat.pow_one]; exact hlt, hgu, ?_⟩
    rw [Nat.pow_one]; exact hdiv_u
  | n + 2, _ => by
    obtain ⟨u, hu1, hult, hgu, hdvd⟩ := hensel_lift_quad hp ha hb hs (n + 1) (by omega)
    rcases hdvd with ⟨q, hq⟩
    have hcop2au : Int.gcd (2 * a * (u : ℤ)) p = 1 := by
      apply (oddPrime_gcd_one_iff hp _).mpr
      intro hd
      rcases oddPrime_dvd_mul hp hd with h2a | hpu
      · rcases oddPrime_dvd_mul hp h2a with h2 | hpa
        · exact oddPrime_not_dvd_two hp h2
        · exact (oddPrime_gcd_one_iff hp a).mp ha hpa
      · exact (oddPrime_nat_gcd_one_iff hp u).mp hgu (Int.natCast_dvd_natCast.mp hpu)
    have hbez := Int.gcd_eq_gcd_ab (2 * a * (u : ℤ)) (p : ℤ)
    rw [hcop2au] at hbez
    let tInt : ℤ := (-(q * Int.gcdA (2 * a * (u : ℤ)) (p : ℤ))) % (p : ℤ)
    have hppos : (0 : ℤ) < (p : ℤ) := by have := oddPrime_pos hp; omega
    have ht_nn : 0 ≤ tInt := Int.emod_nonneg _ (by omega)
    have ht_lt : tInt < (p : ℤ) := Int.emod_lt_of_pos _ hppos
    let t : ℕ := tInt.toNat
    have ht_cast : (t : ℤ) = tInt := Int.toNat_of_nonneg ht_nn
    have ht_lt_nat : t < p := by omega
    have hqt : (p : ℤ) ∣ q + 2 * a * (u : ℤ) * (t : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod (-(q * Int.gcdA (2 * a * (u : ℤ)) (p : ℤ))) (p : ℤ)
      refine ⟨q * Int.gcdB (2 * a * (u : ℤ)) (p : ℤ) -
        2 * a * (u : ℤ) * ((-(q * Int.gcdA (2 * a * (u : ℤ)) (p : ℤ))) / (p : ℤ)), ?_⟩
      rw [ht_cast]
      dsimp only [tInt] at hdiv ⊢
      grind
    let u' : ℕ := u + p ^ (n + 1) * t
    have hu'lt : u' < p ^ (n + 2) := by
      rw [Nat.pow_succ]
      have : p ^ (n + 1) * t + p ^ (n + 1) ≤ p ^ (n + 1) * p := by
        have : t + 1 ≤ p := by omega
        calc p ^ (n + 1) * t + p ^ (n + 1) = p ^ (n + 1) * (t + 1) := by ring
          _ ≤ p ^ (n + 1) * p := Nat.mul_le_mul_left _ this
      omega
    have hgu' : Nat.gcd u' p = 1 := by
      apply (oddPrime_nat_gcd_one_iff hp u').mpr
      intro hpu'
      have hpp : p ∣ p ^ (n + 1) * t := ⟨p ^ n * t, by rw [Nat.pow_succ']; ring⟩
      have hpu : p ∣ u := by
        rcases hpu' with ⟨q1, hq1⟩
        rcases hpp with ⟨q2, hq2⟩
        refine ⟨q1 - q2, ?_⟩
        dsimp only [u'] at hq1
        have : p * q2 ≤ p * q1 := by omega
        have : q2 ≤ q1 := Nat.le_of_mul_le_mul_left this (oddPrime_pos hp)
        rw [Nat.mul_sub]
        omega
      exact (oddPrime_nat_gcd_one_iff hp u).mp hgu hpu
    have hdvd' : ((p ^ (n + 2) : ℕ) : ℤ) ∣ a * ((u' : ℤ) * (u' : ℤ)) - b := by
      rcases hqt with ⟨r1, hr1⟩
      have hexp1 : ((p ^ (n + 1) : ℕ) : ℤ) * (p : ℤ) = ((p ^ (n + 2) : ℕ) : ℤ) := by
        have : p ^ (n + 1) * p = p ^ (n + 2) := (Nat.pow_succ _ _).symm
        exact_mod_cast this
      have hexp2 : ((p ^ (n + 1) : ℕ) : ℤ) * ((p ^ (n + 1) : ℕ) : ℤ) =
          ((p ^ (n + 2) : ℕ) : ℤ) * ((p ^ n : ℕ) : ℤ) := by
        have : p ^ (n + 1) * p ^ (n + 1) = p ^ (n + 2) * p ^ n := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        exact_mod_cast this
      refine ⟨r1 + a * ((t : ℤ) * (t : ℤ)) * ((p ^ n : ℕ) : ℤ), ?_⟩
      dsimp only [u']
      rw [Nat.cast_add, Nat.cast_mul]
      have h1 : a * (((u : ℤ) + ((p ^ (n + 1) : ℕ) : ℤ) * (t : ℤ)) *
          ((u : ℤ) + ((p ^ (n + 1) : ℕ) : ℤ) * (t : ℤ))) - b =
          (a * ((u : ℤ) * (u : ℤ)) - b) +
          ((p ^ (n + 1) : ℕ) : ℤ) * (2 * a * (u : ℤ) * (t : ℤ)) +
          (((p ^ (n + 1) : ℕ) : ℤ) * ((p ^ (n + 1) : ℕ) : ℤ)) * (a * ((t : ℤ) * (t : ℤ))) := by
        ring
      rw [h1, hq, hexp2]
      have h2 : ((p ^ (n + 1) : ℕ) : ℤ) * q +
          ((p ^ (n + 1) : ℕ) : ℤ) * (2 * a * (u : ℤ) * (t : ℤ)) =
          ((p ^ (n + 1) : ℕ) : ℤ) * (q + 2 * a * (u : ℤ) * (t : ℤ)) := by ring
      rw [h2, hr1]
      grind
    exact ⟨u', by omega, hu'lt, hgu', hdvd'⟩

private lemma int_mul_eq_zero_of_lt {M q x : ℤ} (hM : 0 < M)
    (hx1 : -M < x) (hx2 : x < M) (heq : x = M * q) : q = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hqle : q ≤ -1 := by omega
    have : M * q ≤ M * (-1) := Int.mul_le_mul_of_nonneg_left hqle (by omega)
    omega
  · have hqge : 1 ≤ q := by omega
    have : M * 1 ≤ M * q := Int.mul_le_mul_of_nonneg_left hqge (by omega)
    omega

private lemma int_mul_eq_one_of_bounds {M q x : ℤ} (hM : 0 < M)
    (hx1 : 0 < x) (hx2 : x < 2 * M) (heq : x = M * q) : q = 1 := by
  have hqpos : 1 ≤ q := by
    by_contra hle
    have hq0 : q ≤ 0 := by omega
    have : M * q ≤ M * 0 := Int.mul_le_mul_of_nonneg_left hq0 (by omega)
    omega
  have hqlt : q < 2 := by
    by_contra hge
    have hq2 : 2 ≤ q := by omega
    have : M * 2 ≤ M * q := Int.mul_le_mul_of_nonneg_left hq2 (by omega)
    omega
  omega

private lemma quad_solutions_mod_pow {p n : ℕ} (hp : IsOddPrime p)
    {a b : ℤ} (ha : Int.gcd a p = 1) {u0 u : ℕ}
    (hu0_pos : 1 ≤ u0) (hu0_lt : u0 < p ^ n) (hgu0 : Nat.gcd u0 p = 1)
    (hu0_sol : ((p ^ n : ℕ) : ℤ) ∣ a * ((u0 : ℤ) * (u0 : ℤ)) - b)
    (hu_lt : u < p ^ n)
    (hu_sol : ((p ^ n : ℕ) : ℤ) ∣ a * ((u : ℤ) * (u : ℤ)) - b) :
    u = u0 ∨ u = p ^ n - u0 := by
  have hdiff : ((p ^ n : ℕ) : ℤ) ∣ a * (((u : ℤ) - (u0 : ℤ)) * ((u : ℤ) + (u0 : ℤ))) := by
    rcases hu_sol with ⟨q1, hq1⟩
    rcases hu0_sol with ⟨q2, hq2⟩
    refine ⟨q1 - q2, ?_⟩
    grind
  have hprod : ((p ^ n : ℕ) : ℤ) ∣ ((u : ℤ) - (u0 : ℤ)) * ((u : ℤ) + (u0 : ℤ)) :=
    oddPrime_pow_dvd_mul_of_coprime hp ha hdiff
  have hnotboth : ¬ ((p : ℤ) ∣ (u : ℤ) - (u0 : ℤ) ∧ (p : ℤ) ∣ (u : ℤ) + (u0 : ℤ)) := by
    rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
    have h2u0 : (p : ℤ) ∣ 2 * (u0 : ℤ) := ⟨q2 - q1, by grind⟩
    rcases oddPrime_dvd_mul hp h2u0 with h2 | hpu0
    · exact oddPrime_not_dvd_two hp h2
    · exact (oddPrime_nat_gcd_one_iff hp u0).mp hgu0 (Int.natCast_dvd_natCast.mp hpu0)
  have hpn_pos : (0 : ℤ) < ((p ^ n : ℕ) : ℤ) := by have := oddPrime_pow_pos hp n; omega
  by_cases h1 : (p : ℤ) ∣ (u : ℤ) - (u0 : ℤ)
  · left
    have h2 : Int.gcd ((u : ℤ) + (u0 : ℤ)) p = 1 :=
      (oddPrime_gcd_one_iff hp _).mpr (fun h => hnotboth ⟨h1, h⟩)
    have hd : ((p ^ n : ℕ) : ℤ) ∣ (u : ℤ) - (u0 : ℤ) := by
      rw [mul_comm] at hprod
      exact oddPrime_pow_dvd_mul_of_coprime hp h2 hprod
    rcases hd with ⟨q, hq⟩
    have hq0 := int_mul_eq_zero_of_lt hpn_pos (by omega) (by omega) hq
    rw [hq0, mul_zero] at hq
    omega
  · right
    have h2 : Int.gcd ((u : ℤ) - (u0 : ℤ)) p = 1 :=
      (oddPrime_gcd_one_iff hp _).mpr h1
    have hd : ((p ^ n : ℕ) : ℤ) ∣ (u : ℤ) + (u0 : ℤ) :=
      oddPrime_pow_dvd_mul_of_coprime hp h2 hprod
    rcases hd with ⟨q, hq⟩
    have hq1 := int_mul_eq_one_of_bounds hpn_pos (by omega) (by omega) hq
    rw [hq1, mul_one] at hq
    omega

/-!
## Section 4: Even-Conductor (`m = 2r`) Stationary Phase Evaluation and Bound
-/

private lemma gcd_add_pow_mul {p r : ℕ} (hp : IsOddPrime p) (hr : 1 ≤ r) (u t : ℕ) :
    Nat.gcd (u + p ^ r * t) p = 1 ↔ Nat.gcd u p = 1 := by
  rw [oddPrime_nat_gcd_one_iff hp, oddPrime_nat_gcd_one_iff hp]
  have hpp : p ∣ p ^ r * t := by
    cases r with
    | zero => omega
    | succ r' => exact ⟨p ^ r' * t, by rw [Nat.pow_succ']; ring⟩
  constructor <;> intro hnd hd
  · exact hnd (dvd_add hd hpp)
  · apply hnd
    rcases hd with ⟨q1, hq1⟩
    rcases hpp with ⟨q2, hq2⟩
    refine ⟨q1 - q2, ?_⟩
    have : p * q2 ≤ p * q1 := by omega
    have : q2 ≤ q1 := Nat.le_of_mul_le_mul_left this (oddPrime_pos hp)
    rw [Nat.mul_sub]; omega

private lemma gcd_sub_pow {p n u : ℕ} (hp : IsOddPrime p) (hn : 1 ≤ n)
    (hult : u < p ^ n) (hgu : Nat.gcd u p = 1) :
    Nat.gcd (p ^ n - u) p = 1 := by
  rw [oddPrime_nat_gcd_one_iff hp]
  intro hd
  have hpp : p ∣ p ^ n := by
    cases n with
    | zero => omega
    | succ n' => exact ⟨p ^ n', by rw [Nat.pow_succ']⟩
  have hpu : p ∣ u := by
    rcases hd with ⟨q1, hq1⟩
    rcases hpp with ⟨q2, hq2⟩
    refine ⟨q2 - q1, ?_⟩
    have : p * q1 ≤ p * q2 := by omega
    have : q1 ≤ q2 := Nat.le_of_mul_le_mul_left this (oddPrime_pos hp)
    rw [Nat.mul_sub]; omega
  exact (oddPrime_nat_gcd_one_iff hp u).mp hgu hpu

private lemma modInv_shift_first_order {p s m : ℕ} (hp : IsOddPrime p) (hs : 1 ≤ s) (hm : m ≤ 2 * s)
    {u : ℕ} (hgu : Nat.gcd u p = 1) (t : ℕ) :
    ((p ^ m : ℕ) : ℤ) ∣
      (modInv (u + p ^ s * t) (p ^ m) : ℤ) -
        ((modInv u (p ^ m) : ℤ) - ((p ^ s : ℕ) : ℤ) * (t : ℤ) *
          ((modInv u (p ^ m) : ℤ) * (modInv u (p ^ m) : ℤ))) := by
  have hmpos : 1 ≤ p ^ m := oddPrime_pow_pos hp m
  let v : ℤ := (modInv u (p ^ m) : ℤ)
  have hv : ((p ^ m : ℕ) : ℤ) ∣ (u : ℤ) * v - 1 :=
    modInv_mul_dvd hmpos (oddPrime_gcd_pow_one hp hgu m)
  have hgu' : Nat.gcd (u + p ^ s * t) p = 1 := (gcd_add_pow_mul hp hs u t).mpr hgu
  have hw : ((p ^ m : ℕ) : ℤ) ∣
      ((u + p ^ s * t : ℕ) : ℤ) * (modInv (u + p ^ s * t) (p ^ m) : ℤ) - 1 :=
    modInv_mul_dvd hmpos (oddPrime_gcd_pow_one hp hgu' m)
  have happrox : ((p ^ m : ℕ) : ℤ) ∣
      ((u + p ^ s * t : ℕ) : ℤ) * (v - ((p ^ s : ℕ) : ℤ) * (t : ℤ) * (v * v)) - 1 := by
    rcases hv with ⟨q, hq⟩
    have hp2s : ((p ^ m : ℕ) : ℤ) ∣ ((p ^ s : ℕ) : ℤ) * ((p ^ s : ℕ) : ℤ) := by
      have hdiv : p ^ m ∣ p ^ (2 * s) := Nat.pow_dvd_pow p hm
      have h2s : p ^ (2 * s) = p ^ s * p ^ s := by rw [← Nat.pow_add]; congr 1; omega
      rw [h2s] at hdiv
      exact_mod_cast hdiv
    rcases hp2s with ⟨q2, hq2⟩
    refine ⟨q * (1 - ((p ^ s : ℕ) : ℤ) * (t : ℤ) * v) - q2 * ((t : ℤ) * (t : ℤ) * (v * v)), ?_⟩
    rw [Nat.cast_add, Nat.cast_mul]
    have hexp :
        ((u : ℤ) + ((p ^ s : ℕ) : ℤ) * (t : ℤ)) * (v - ((p ^ s : ℕ) : ℤ) * (t : ℤ) * (v * v)) - 1 =
        ((u : ℤ) * v - 1) * (1 - ((p ^ s : ℕ) : ℤ) * (t : ℤ) * v) -
        (((p ^ s : ℕ) : ℤ) * ((p ^ s : ℕ) : ℤ)) * ((t : ℤ) * (t : ℤ) * (v * v)) := by ring
    rw [hexp, hq, hq2]
    ring
  exact modInv_congr_of_mul hw happrox

private lemma stat_cond_iff_inv {p r m : ℕ} (hp : IsOddPrime p) (hrm : r ≤ m)
    {a b : ℤ} {u : ℕ} (hgu : Nat.gcd u p = 1) :
    ((p ^ r : ℕ) : ℤ) ∣ a - b * ((modInv u (p ^ m) : ℤ) * (modInv u (p ^ m) : ℤ)) ↔
    ((p ^ r : ℕ) : ℤ) ∣ a * ((u : ℤ) * (u : ℤ)) - b := by
  let v : ℤ := (modInv u (p ^ m) : ℤ)
  have huv_m : ((p ^ m : ℕ) : ℤ) ∣ (u : ℤ) * v - 1 :=
    modInv_mul_dvd (oddPrime_pow_pos hp m) (oddPrime_gcd_pow_one hp hgu m)
  have huv_r : ((p ^ r : ℕ) : ℤ) ∣ (u : ℤ) * v - 1 :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hrm)) huv_m
  rcases huv_r with ⟨q, hq⟩
  constructor
  · rintro ⟨q1, hq1⟩
    refine ⟨q1 * ((u : ℤ) * (u : ℤ)) + b * q * ((u : ℤ) * v + 1), ?_⟩
    have : a * ((u : ℤ) * (u : ℤ)) - b =
        (a - b * (v * v)) * ((u : ℤ) * (u : ℤ)) + b * ((u : ℤ) * v - 1) * ((u : ℤ) * v + 1) := by ring
    rw [this, hq1, hq]; ring
  · rintro ⟨q2, hq2⟩
    refine ⟨q2 * (v * v) - a * q * ((u : ℤ) * v + 1), ?_⟩
    have : a - b * (v * v) =
        (a * ((u : ℤ) * (u : ℤ)) - b) * (v * v) - a * ((u : ℤ) * v - 1) * ((u : ℤ) * v + 1) := by ring
    rw [this, hq2, hq]; ring

private lemma even_conductor_reduction {p k r : ℕ} (hp : IsOddPrime p)
    (hk : 1 ≤ k) (hkr : k ≤ r) {f : ℕ → ℂ} (hf : IsLocallyConst p k f)
    {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p (2 * r) ψ) (a b : ℤ) :
    kloostermanIntegral p (2 * r) f ψ a b =
      sumN (fun u =>
        if Nat.gcd u p = 1 then
          if ((p ^ r : ℕ) : ℤ) ∣ a * ((u : ℤ) * (u : ℤ)) - b then
            ((p ^ r : ℕ) : ℂ) * (f u * ψ (a * (u : ℤ) + b * (modInv u (p ^ (2 * r)) : ℤ)))
          else 0
        else 0) (p ^ r) := by
  unfold kloostermanIntegral
  have h2r : p ^ (2 * r) = p ^ r * p ^ r := by rw [← Nat.pow_add]; congr 1; omega
  rw [h2r, sumN_split_mul]
  rw [← h2r]
  refine sumN_congr fun u _ => ?_
  by_cases hgu : Nat.gcd u p = 1
  · simp only [hgu, ↓reduceIte]
    let v : ℤ := (modInv u (p ^ (2 * r)) : ℤ)
    have hinner :
        sumN (fun t =>
          if Nat.gcd (u + p ^ r * t) p = 1 then
            f (u + p ^ r * t) *
              ψ (a * ((u + p ^ r * t : ℕ) : ℤ) + b * (modInv (u + p ^ r * t) (p ^ (2 * r)) : ℤ))
          else 0) (p ^ r) =
        (f u * ψ (a * (u : ℤ) + b * v)) *
          sumN (fun t => ψ (((p ^ r : ℕ) : ℤ) * (a - b * (v * v)) * (t : ℤ))) (p ^ r) := by
      rw [← sumN_mul_left]
      refine sumN_congr fun t _ => ?_
      have hgut : Nat.gcd (u + p ^ r * t) p = 1 := (gcd_add_pow_mul hp (by omega) u t).mpr hgu
      simp only [hgut, ↓reduceIte]
      have hfu : f (u + p ^ r * t) = f u := by
        apply hf
        have hpk : p ^ k ∣ p ^ r * t := dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hkr) t
        rcases hpk with ⟨q, hq⟩
        rw [hq, Nat.add_mul_mod_self_left]
      rw [hfu, mul_assoc, ← hψ.2.1]
      congr 1
      apply psi_mod_eq hψ
      have hinv := modInv_shift_first_order (s := r) (m := 2 * r) hp (by omega) (le_refl _) hgu t
      rcases hinv with ⟨q, hq⟩
      refine ⟨b * q, ?_⟩
      dsimp only [v] at hq ⊢
      rw [Nat.cast_add, Nat.cast_mul]
      grind
    rw [hinner]
    have hiff := stat_cond_iff_inv (r := r) (m := 2 * r) hp (by omega) (a := a) (b := b) hgu
    by_cases hsol : ((p ^ r : ℕ) : ℤ) ∣ a * ((u : ℤ) * (u : ℤ)) - b
    · simp only [hsol, ↓reduceIte]
      have hsol' : ((p ^ r : ℕ) : ℤ) ∣ a - b * (v * v) := hiff.mpr hsol
      have horth := char_orthog_dvd (r := r) (m := 2 * r) hψ (by omega) hsol'
      have hsub : 2 * r - r = r := by omega
      rw [hsub] at horth
      rw [horth, mul_comm]
    · simp only [hsol, ↓reduceIte]
      have hnsol' : ¬ (((p ^ r : ℕ) : ℤ) ∣ a - b * (v * v)) := fun h => hsol (hiff.mp h)
      have horth := char_orthog_not_dvd (r := r) (m := 2 * r) hp hψ (by omega) (by omega) hnsol'
      have hsub : 2 * r - r = r := by omega
      rw [hsub] at horth
      rw [horth, mul_zero]
  · simp only [hgu, ↓reduceIte]
    rw [sumN_congr (g2 := fun _ => 0) (fun t _ => by
      have hng : ¬ (Nat.gcd (u + p ^ r * t) p = 1) := fun h => hgu ((gcd_add_pow_mul hp (by omega) u t).mp h)
      simp [hng]), sumN_zero]

private lemma phase_independent_of_lift {p r : ℕ} (hp : IsOddPrime p) (hr : 1 ≤ r)
    {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p (2 * r) ψ) {a b : ℤ}
    {u1 : ℕ} (hgu1 : Nat.gcd u1 p = 1)
    (hsol : ((p ^ r : ℕ) : ℤ) ∣ a * ((u1 : ℤ) * (u1 : ℤ)) - b) (t : ℕ) :
    ψ (a * ((u1 + p ^ r * t : ℕ) : ℤ) + b * (modInv (u1 + p ^ r * t) (p ^ (2 * r)) : ℤ)) =
      ψ (a * (u1 : ℤ) + b * (modInv u1 (p ^ (2 * r)) : ℤ)) := by
  apply psi_mod_eq hψ
  have hinv := modInv_shift_first_order (s := r) (m := 2 * r) hp hr (le_refl _) hgu1 t
  have hsol' := (stat_cond_iff_inv (r := r) (m := 2 * r) hp (by omega) (a := a) (b := b) hgu1).mpr hsol
  rcases hinv with ⟨q1, hq1⟩
  rcases hsol' with ⟨q2, hq2⟩
  have h2r : ((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) = ((p ^ (2 * r) : ℕ) : ℤ) := by
    have : p ^ r * p ^ r = p ^ (2 * r) := by rw [← Nat.pow_add]; congr 1; omega
    exact_mod_cast this
  refine ⟨b * q1 + (t : ℤ) * q2, ?_⟩
  rw [Nat.cast_add, Nat.cast_mul]
  grind

private lemma part_even_conductor {p k r : ℕ} (hp : IsOddPrime p)
    (hk : 1 ≤ k) (hkr : k ≤ r) {f : ℕ → ℂ} (hf : IsLocallyConst p k f)
    {a b : ℤ} (ha : Int.gcd a p = 1) (hb : Int.gcd b p = 1)
    {C : ℝ} (hfb : ∀ x : ℕ, Nat.gcd x p = 1 → Complex.normSq (f x) ≤ C * C)
    (ψ : ℤ → ℂ) (hψ : IsPrimAddChar p (2 * r) ψ) :
    (¬ HasStationaryPointModP p a b → kloostermanIntegral p (2 * r) f ψ a b = 0) ∧
    (HasStationaryPointModP p a b →
      ∃ u0 : ℕ, 1 ≤ u0 ∧ u0 < p ^ r ∧ Nat.gcd u0 p = 1 ∧
        (a * ((u0 : ℤ) * (u0 : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0 ∧
        kloostermanIntegral p (2 * r) f ψ a b =
          ((p ^ r : ℕ) : ℂ) *
            (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r)) : ℤ)) +
             f (p ^ (2 * r) - u0) *
               ψ (a * ((p ^ (2 * r) - u0 : ℕ) : ℤ) +
                  b * (modInv (p ^ (2 * r) - u0) (p ^ (2 * r)) : ℤ))) ∧
        Complex.normSq (kloostermanIntegral p (2 * r) f ψ a b) ≤
          4 * ((p ^ (2 * r) : ℕ) : ℝ) * (C * C)) := by
  rw [even_conductor_reduction hp hk hkr hf hψ a b]
  constructor
  · intro hns
    rw [sumN_congr (g2 := fun _ => 0) (fun u _ => by
      by_cases hgu : Nat.gcd u p = 1
      · simp only [hgu, ↓reduceIte]
        have hnd : ¬ (((p ^ r : ℕ) : ℤ) ∣ a * ((u : ℤ) * (u : ℤ)) - b) := by
          intro hd
          have hpd : (p : ℤ) ∣ a * ((u : ℤ) * (u : ℤ)) - b :=
            dvd_trans (Int.natCast_dvd_natCast.mpr (by
              have := Nat.pow_dvd_pow p (show 1 ≤ r by omega); rwa [Nat.pow_one] at this)) hd
          exact hns ⟨u, Int.emod_eq_zero_of_dvd hpd⟩
        simp only [hnd, ↓reduceIte]
      · simp only [hgu, ↓reduceIte]), sumN_zero]
  · intro hs
    obtain ⟨u0, hu0_pos, hu0_lt, hgu0, hu0_sol⟩ := hensel_lift_quad hp ha hb hs r (by omega)
    let u1 : ℕ := p ^ r - u0
    have hu1_lt : u1 < p ^ r := by omega
    have hgu1 : Nat.gcd u1 p = 1 := gcd_sub_pow hp (by omega) hu0_lt hgu0
    have hu1_sol : ((p ^ r : ℕ) : ℤ) ∣ a * ((u1 : ℤ) * (u1 : ℤ)) - b := by
      rcases hu0_sol with ⟨q, hq⟩
      refine ⟨q + a * (((p ^ r : ℕ) : ℤ) - 2 * (u0 : ℤ)), ?_⟩
      have hu1_cast : (u1 : ℤ) = ((p ^ r : ℕ) : ℤ) - (u0 : ℤ) := Nat.cast_sub (le_of_lt hu0_lt)
      rw [hu1_cast]; grind
    have hne : u0 ≠ u1 := by
      intro heq
      have h2u0 : 2 * u0 = p ^ r := by dsimp only [u1] at heq; omega
      have hodd : p ^ r % 2 = 1 := by
        have haux : ∀ n : ℕ, p ^ n % 2 = 1 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hp.2.1]
        exact haux r
      omega
    have heval :
        sumN (fun u =>
          if Nat.gcd u p = 1 then
            if ((p ^ r : ℕ) : ℤ) ∣ a * ((u : ℤ) * (u : ℤ)) - b then
              ((p ^ r : ℕ) : ℂ) * (f u * ψ (a * (u : ℤ) + b * (modInv u (p ^ (2 * r)) : ℤ)))
            else 0
          else 0) (p ^ r) =
        ((p ^ r : ℕ) : ℂ) *
          (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r)) : ℤ)) +
           f (p ^ (2 * r) - u0) *
             ψ (a * ((p ^ (2 * r) - u0 : ℕ) : ℤ) +
                b * (modInv (p ^ (2 * r) - u0) (p ^ (2 * r)) : ℤ))) := by
      rw [sumN_eq_two_terms hu0_lt hu1_lt hne]
      · simp only [hgu0, hgu1, hu0_sol, hu1_sol, ↓reduceIte]
        have hlift_eq : p ^ (2 * r) - u0 = u1 + p ^ r * (p ^ r - 1) := by
          have h2r : p ^ (2 * r) = p ^ r * p ^ r := by rw [← Nat.pow_add]; congr 1; omega
          have hpr1 : 1 ≤ p ^ r := oddPrime_pow_pos hp r
          have hle : p ^ r ≤ p ^ r * p ^ r := Nat.le_mul_of_pos_right _ hpr1
          rw [h2r, Nat.mul_sub, Nat.mul_one]
          dsimp only [u1]; omega
        have hf1 : f u1 = f (p ^ (2 * r) - u0) := by
          rw [hlift_eq]
          apply hf
          have hpk : p ^ k ∣ p ^ r * (p ^ r - 1) := dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hkr) _
          rcases hpk with ⟨q, hq⟩
          rw [hq, Nat.add_mul_mod_self_left]
        have hph1 : ψ (a * (u1 : ℤ) + b * (modInv u1 (p ^ (2 * r)) : ℤ)) =
            ψ (a * ((p ^ (2 * r) - u0 : ℕ) : ℤ) +
              b * (modInv (p ^ (2 * r) - u0) (p ^ (2 * r)) : ℤ)) := by
          rw [hlift_eq]
          exact (phase_independent_of_lift hp (by omega) hψ hgu1 hu1_sol (p ^ r - 1)).symm
        rw [hf1, hph1, mul_add]
      · intro u hu hne0 hne1
        by_cases hgu : Nat.gcd u p = 1
        · simp only [hgu, ↓reduceIte]
          have hns : ¬ (((p ^ r : ℕ) : ℤ) ∣ a * ((u : ℤ) * (u : ℤ)) - b) := by
            intro hsol
            rcases quad_solutions_mod_pow hp ha hu0_pos hu0_lt hgu0 hu0_sol hu hsol with h0 | h1
            · exact hne0 h0
            · exact hne1 h1
          simp only [hns, ↓reduceIte]
        · simp only [hgu, ↓reduceIte]
    refine ⟨u0, hu0_pos, hu0_lt, hgu0, Int.emod_eq_zero_of_dvd hu0_sol, heval, ?_⟩
    rw [heval, Complex.normSq_mul]
    have hpr_ns : Complex.normSq ((p ^ r : ℕ) : ℂ) = ((p ^ (2 * r) : ℕ) : ℝ) := by
      have hcast : ((p ^ r : ℕ) : ℂ) = (((p ^ r : ℕ) : ℝ) : ℂ) := by simp
      rw [hcast, Complex.normSq_ofReal]
      have h2r : p ^ (2 * r) = p ^ r * p ^ r := by rw [← Nat.pow_add]; congr 1; omega
      rw [h2r]; push_cast; rfl
    rw [hpr_ns]
    have hu2_lt : u0 < p ^ (2 * r) := by
      have h1 : p ^ r ≤ p ^ (2 * r) := Nat.pow_le_pow_right (oddPrime_pos hp) (by omega)
      omega
    have hgu2 : Nat.gcd (p ^ (2 * r) - u0) p = 1 := gcd_sub_pow hp (by omega) hu2_lt hgu0
    have hz1 : Complex.normSq (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r)) : ℤ))) ≤ C * C := by
      rw [Complex.normSq_mul, psi_normSq_eq_one hp hψ, mul_one]
      exact hfb u0 hgu0
    have hz2 : Complex.normSq (f (p ^ (2 * r) - u0) *
        ψ (a * ((p ^ (2 * r) - u0 : ℕ) : ℤ) + b * (modInv (p ^ (2 * r) - u0) (p ^ (2 * r)) : ℤ))) ≤ C * C := by
      rw [Complex.normSq_mul, psi_normSq_eq_one hp hψ, mul_one]
      exact hfb (p ^ (2 * r) - u0) hgu2
    have hsum_le :
        Complex.normSq (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r)) : ℤ)) +
          f (p ^ (2 * r) - u0) *
            ψ (a * ((p ^ (2 * r) - u0 : ℕ) : ℤ) + b * (modInv (p ^ (2 * r) - u0) (p ^ (2 * r)) : ℤ))) ≤
        4 * (C * C) := by
      calc Complex.normSq _
          ≤ 2 * (Complex.normSq (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r)) : ℤ))) +
                 Complex.normSq (f (p ^ (2 * r) - u0) *
                   ψ (a * ((p ^ (2 * r) - u0 : ℕ) : ℤ) +
                      b * (modInv (p ^ (2 * r) - u0) (p ^ (2 * r)) : ℤ)))) := normSq_add_le _ _
        _ ≤ 2 * (C * C + C * C) := mul_le_mul_of_nonneg_left (add_le_add hz1 hz2) (by norm_num)
        _ = 4 * (C * C) := by ring
    calc ((p ^ (2 * r) : ℕ) : ℝ) * Complex.normSq _
        ≤ ((p ^ (2 * r) : ℕ) : ℝ) * (4 * (C * C)) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
      _ = 4 * ((p ^ (2 * r) : ℕ) : ℝ) * (C * C) := by ring

/-!
## Section 5: Odd-Conductor (`m = 2r + 1`) Stationary Phase Evaluation and Bound
-/

private lemma modInv_shift_second_order {p r : ℕ} (hp : IsOddPrime p) (hr : 1 ≤ r)
    {u : ℕ} (hgu : Nat.gcd u p = 1) (s : ℕ) :
    ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣
      (modInv (u + p ^ r * s) (p ^ (2 * r + 1)) : ℤ) -
        ((modInv u (p ^ (2 * r + 1)) : ℤ) -
         ((p ^ r : ℕ) : ℤ) * (s : ℤ) * ((modInv u (p ^ (2 * r + 1)) : ℤ) * (modInv u (p ^ (2 * r + 1)) : ℤ)) +
         ((p ^ (2 * r) : ℕ) : ℤ) * ((s : ℤ) * (s : ℤ)) *
           ((modInv u (p ^ (2 * r + 1)) : ℤ) * (modInv u (p ^ (2 * r + 1)) : ℤ) * (modInv u (p ^ (2 * r + 1)) : ℤ))) := by
  have hmpos : 1 ≤ p ^ (2 * r + 1) := oddPrime_pow_pos hp (2 * r + 1)
  let v : ℤ := (modInv u (p ^ (2 * r + 1)) : ℤ)
  have hv : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣ (u : ℤ) * v - 1 :=
    modInv_mul_dvd hmpos (oddPrime_gcd_pow_one hp hgu (2 * r + 1))
  have hgu' : Nat.gcd (u + p ^ r * s) p = 1 := (gcd_add_pow_mul hp hr u s).mpr hgu
  have hw : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣
      ((u + p ^ r * s : ℕ) : ℤ) * (modInv (u + p ^ r * s) (p ^ (2 * r + 1)) : ℤ) - 1 :=
    modInv_mul_dvd hmpos (oddPrime_gcd_pow_one hp hgu' (2 * r + 1))
  have happrox : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣
      ((u + p ^ r * s : ℕ) : ℤ) *
        (v - ((p ^ r : ℕ) : ℤ) * (s : ℤ) * (v * v) +
         ((p ^ (2 * r) : ℕ) : ℤ) * ((s : ℤ) * (s : ℤ)) * (v * v * v)) - 1 := by
    rcases hv with ⟨q, hq⟩
    have h2r : ((p ^ (2 * r) : ℕ) : ℤ) = ((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) := by
      have : p ^ (2 * r) = p ^ r * p ^ r := by rw [← Nat.pow_add]; congr 1; omega
      exact_mod_cast this
    have h3r : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣
        ((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) := by
      have hdiv : p ^ (2 * r + 1) ∣ p ^ (3 * r) := Nat.pow_dvd_pow p (by omega)
      have h3 : p ^ (3 * r) = p ^ r * p ^ r * p ^ r := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [h3] at hdiv
      exact_mod_cast hdiv
    rcases h3r with ⟨q3, hq3⟩
    refine ⟨q * (1 - ((p ^ r : ℕ) : ℤ) * (s : ℤ) * v + ((p ^ (2 * r) : ℕ) : ℤ) * ((s : ℤ) * (s : ℤ)) * (v * v)) +
      q3 * ((s : ℤ) * (s : ℤ) * (s : ℤ) * (v * v * v)), ?_⟩
    rw [Nat.cast_add, Nat.cast_mul, h2r]
    have hexp :
        ((u : ℤ) + ((p ^ r : ℕ) : ℤ) * (s : ℤ)) *
          (v - ((p ^ r : ℕ) : ℤ) * (s : ℤ) * (v * v) +
           ((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) * ((s : ℤ) * (s : ℤ)) * (v * v * v)) - 1 =
        ((u : ℤ) * v - 1) *
          (1 - ((p ^ r : ℕ) : ℤ) * (s : ℤ) * v +
           ((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) * ((s : ℤ) * (s : ℤ)) * (v * v)) +
        (((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ)) *
          ((s : ℤ) * (s : ℤ) * (s : ℤ) * (v * v * v)) := by ring
    rw [hexp, hq, hq3]
    ring
  exact modInv_congr_of_mul hw happrox

private lemma odd_conductor_reduction {p k r : ℕ} (hp : IsOddPrime p)
    (hk : 1 ≤ k) (hkr : k ≤ r) {f : ℕ → ℂ} (hf : IsLocallyConst p k f)
    {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p (2 * r + 1) ψ) (a b : ℤ) :
    kloostermanIntegral p (2 * r + 1) f ψ a b =
      sumN (fun w =>
        if Nat.gcd w p = 1 then
          if ((p ^ r : ℕ) : ℤ) ∣ a * ((w : ℤ) * (w : ℤ)) - b then
            ((p ^ r : ℕ) : ℂ) *
              sumN (fun s =>
                f (w + p ^ r * s) *
                  ψ (a * ((w + p ^ r * s : ℕ) : ℤ) +
                     b * (modInv (w + p ^ r * s) (p ^ (2 * r + 1)) : ℤ))) p
          else 0
        else 0) (p ^ r) := by
  unfold kloostermanIntegral
  have hsplit1 : p ^ (2 * r + 1) = p ^ (r + 1) * p ^ r := by rw [← Nat.pow_add]; congr 1; omega
  rw [hsplit1, sumN_split_mul, ← hsplit1]
  have hmid :
      sumN (fun u => sumN (fun t =>
        if Nat.gcd (u + p ^ (r + 1) * t) p = 1 then
          f (u + p ^ (r + 1) * t) *
            ψ (a * ((u + p ^ (r + 1) * t : ℕ) : ℤ) +
               b * (modInv (u + p ^ (r + 1) * t) (p ^ (2 * r + 1)) : ℤ))
        else 0) (p ^ r)) (p ^ (r + 1)) =
      sumN (fun u =>
        if Nat.gcd u p = 1 then
          if ((p ^ r : ℕ) : ℤ) ∣ a * ((u : ℤ) * (u : ℤ)) - b then
            ((p ^ r : ℕ) : ℂ) *
              (f u * ψ (a * (u : ℤ) + b * (modInv u (p ^ (2 * r + 1)) : ℤ)))
          else 0
        else 0) (p ^ (r + 1)) := by
    refine sumN_congr fun u _ => ?_
    by_cases hgu : Nat.gcd u p = 1
    · simp only [hgu, ↓reduceIte]
      let v : ℤ := (modInv u (p ^ (2 * r + 1)) : ℤ)
      have hinner :
          sumN (fun t =>
            if Nat.gcd (u + p ^ (r + 1) * t) p = 1 then
              f (u + p ^ (r + 1) * t) *
                ψ (a * ((u + p ^ (r + 1) * t : ℕ) : ℤ) +
                   b * (modInv (u + p ^ (r + 1) * t) (p ^ (2 * r + 1)) : ℤ))
            else 0) (p ^ r) =
          (f u * ψ (a * (u : ℤ) + b * v)) *
            sumN (fun t => ψ (((p ^ (r + 1) : ℕ) : ℤ) * (a - b * (v * v)) * (t : ℤ))) (p ^ r) := by
        rw [← sumN_mul_left]
        refine sumN_congr fun t _ => ?_
        have hgut : Nat.gcd (u + p ^ (r + 1) * t) p = 1 := (gcd_add_pow_mul hp (by omega) u t).mpr hgu
        simp only [hgut, ↓reduceIte]
        have hfu : f (u + p ^ (r + 1) * t) = f u := by
          apply hf
          have hpk : p ^ k ∣ p ^ (r + 1) * t := dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) t
          rcases hpk with ⟨q, hq⟩
          rw [hq, Nat.add_mul_mod_self_left]
        rw [hfu, mul_assoc, ← hψ.2.1]
        congr 1
        apply psi_mod_eq hψ
        have hinv := modInv_shift_first_order (s := r + 1) (m := 2 * r + 1) hp (by omega) (by omega) hgu t
        rcases hinv with ⟨q, hq⟩
        refine ⟨b * q, ?_⟩
        dsimp only [v] at hq ⊢
        rw [Nat.cast_add, Nat.cast_mul]; grind
      rw [hinner]
      have hiff := stat_cond_iff_inv (r := r) (m := 2 * r + 1) hp (by omega) (a := a) (b := b) hgu
      by_cases hsol : ((p ^ r : ℕ) : ℤ) ∣ a * ((u : ℤ) * (u : ℤ)) - b
      · simp only [hsol, ↓reduceIte]
        have horth := char_orthog_dvd (r := r) (m := 2 * r + 1) hψ (by omega) (hiff.mpr hsol)
        have hsub : 2 * r + 1 - r = r + 1 := by omega
        rw [hsub] at horth
        rw [horth, mul_comm]
      · simp only [hsol, ↓reduceIte]
        have horth := char_orthog_not_dvd (r := r) (m := 2 * r + 1) hp hψ (by omega) (by omega)
          (fun h => hsol (hiff.mp h))
        have hsub : 2 * r + 1 - r = r + 1 := by omega
        rw [hsub] at horth
        rw [horth, mul_zero]
    · simp only [hgu, ↓reduceIte]
      rw [sumN_congr (g2 := fun _ => 0) (fun t _ => by
        have hng : ¬ (Nat.gcd (u + p ^ (r + 1) * t) p = 1) :=
          fun h => hgu ((gcd_add_pow_mul hp (by omega) u t).mp h)
        simp only [hng, ↓reduceIte]), sumN_zero]
  rw [hmid]
  have hsplit2 : p ^ (r + 1) = p ^ r * p := Nat.pow_succ p r
  rw [hsplit2, sumN_split_mul]
  refine sumN_congr fun w _ => ?_
  by_cases hgw : Nat.gcd w p = 1
  · simp only [hgw, ↓reduceIte]
    by_cases hsol : ((p ^ r : ℕ) : ℤ) ∣ a * ((w : ℤ) * (w : ℤ)) - b
    · simp only [hsol, ↓reduceIte]
      rw [← sumN_mul_left]
      refine sumN_congr fun s _ => ?_
      have hgws : Nat.gcd (w + p ^ r * s) p = 1 := (gcd_add_pow_mul hp (by omega) w s).mpr hgw
      have hsols : ((p ^ r : ℕ) : ℤ) ∣ a * (((w + p ^ r * s : ℕ) : ℤ) * ((w + p ^ r * s : ℕ) : ℤ)) - b := by
        rcases hsol with ⟨q, hq⟩
        refine ⟨q + a * (2 * (w : ℤ) * (s : ℤ) + ((p ^ r : ℕ) : ℤ) * ((s : ℤ) * (s : ℤ))), ?_⟩
        rw [Nat.cast_add, Nat.cast_mul]; grind
      simp only [hgws, hsols, ↓reduceIte]
    · simp only [hsol, ↓reduceIte]
      rw [sumN_congr (g2 := fun _ => 0) (fun s _ => by
        have hgws : Nat.gcd (w + p ^ r * s) p = 1 := (gcd_add_pow_mul hp (by omega) w s).mpr hgw
        have hns : ¬ (((p ^ r : ℕ) : ℤ) ∣ a * (((w + p ^ r * s : ℕ) : ℤ) * ((w + p ^ r * s : ℕ) : ℤ)) - b) := by
          intro hs'
          apply hsol
          rcases hs' with ⟨q, hq⟩
          refine ⟨q - a * (2 * (w : ℤ) * (s : ℤ) + ((p ^ r : ℕ) : ℤ) * ((s : ℤ) * (s : ℤ))), ?_⟩
          rw [Nat.cast_add, Nat.cast_mul] at hq; grind
        simp only [hgws, hns, ↓reduceIte]), sumN_zero]
  · simp only [hgw, ↓reduceIte]
    rw [sumN_congr (g2 := fun _ => 0) (fun s _ => by
      have hng : ¬ (Nat.gcd (w + p ^ r * s) p = 1) :=
        fun h => hgw ((gcd_add_pow_mul hp (by omega) w s).mp h)
      simp only [hng, ↓reduceIte]), sumN_zero]

private lemma odd_fiber_eval {p k r : ℕ} (hp : IsOddPrime p)
    (hk : 1 ≤ k) (hkr : k ≤ r) {f : ℕ → ℂ} (hf : IsLocallyConst p k f)
    {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p (2 * r + 1) ψ) {a b : ℤ}
    {u0 : ℕ} (hgu0 : Nat.gcd u0 p = 1)
    (hu0_sol : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣ a * ((u0 : ℤ) * (u0 : ℤ)) - b) :
    sumN (fun s =>
      f (u0 % p ^ r + p ^ r * s) *
        ψ (a * ((u0 % p ^ r + p ^ r * s : ℕ) : ℤ) +
           b * (modInv (u0 % p ^ r + p ^ r * s) (p ^ (2 * r + 1)) : ℤ))) p =
    f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) *
      quadGaussSum p (2 * r + 1) ψ (a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) := by
  let w := u0 % p ^ r
  let g : ℕ → ℂ := fun s =>
    f (w + p ^ r * s) *
      ψ (a * ((w + p ^ r * s : ℕ) : ℤ) +
         b * (modInv (w + p ^ r * s) (p ^ (2 * r + 1)) : ℤ))
  have hgw : Nat.gcd w p = 1 := by
    have hu0_eq : u0 = w + p ^ r * (u0 / p ^ r) := by
      dsimp only [w]; have := Nat.div_add_mod u0 (p ^ r); omega
    rw [hu0_eq] at hgu0
    exact (gcd_add_pow_mul hp (by omega) w (u0 / p ^ r)).mp hgu0
  have hsolw : ((p ^ r : ℕ) : ℤ) ∣ a * ((w : ℤ) * (w : ℤ)) - b := by
    have h1 : ((p ^ r : ℕ) : ℤ) ∣ a * ((u0 : ℤ) * (u0 : ℤ)) - b :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (by omega))) hu0_sol
    have h2 : ((p ^ r : ℕ) : ℤ) ∣ (u0 : ℤ) - (w : ℤ) := by
      refine ⟨((u0 / p ^ r : ℕ) : ℤ), ?_⟩
      dsimp only [w]; have := Nat.div_add_mod u0 (p ^ r); omega
    rcases h1 with ⟨q1, hq1⟩
    rcases h2 with ⟨q2, hq2⟩
    refine ⟨q1 - a * q2 * ((u0 : ℤ) + (w : ℤ)), ?_⟩
    grind
  have hper : ∀ s : ℕ, g (s + p) = g s := by
    intro s
    dsimp only [g]
    have harg : w + p ^ r * (s + p) = (w + p ^ r * s) + p ^ (r + 1) * 1 := by
      rw [Nat.pow_succ]; ring
    rw [harg]
    have hf_eq : f ((w + p ^ r * s) + p ^ (r + 1) * 1) = f (w + p ^ r * s) := by
      apply hf
      have hpk : p ^ k ∣ p ^ (r + 1) * 1 := dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) 1
      rcases hpk with ⟨q, hq⟩
      rw [hq, Nat.add_mul_mod_self_left]
    rw [hf_eq]
    congr 1
    apply psi_mod_eq hψ
    have hgws : Nat.gcd (w + p ^ r * s) p = 1 := (gcd_add_pow_mul hp (by omega) w s).mpr hgw
    have hinv := modInv_shift_first_order (s := r + 1) (m := 2 * r + 1) hp (by omega) (by omega) hgws 1
    have hsols : ((p ^ r : ℕ) : ℤ) ∣ a * (((w + p ^ r * s : ℕ) : ℤ) * ((w + p ^ r * s : ℕ) : ℤ)) - b := by
      rcases hsolw with ⟨q, hq⟩
      refine ⟨q + a * (2 * (w : ℤ) * (s : ℤ) + ((p ^ r : ℕ) : ℤ) * ((s : ℤ) * (s : ℤ))), ?_⟩
      rw [Nat.cast_add, Nat.cast_mul]; grind
    have hsols' := (stat_cond_iff_inv (r := r) (m := 2 * r + 1) hp (by omega) (a := a) (b := b) hgws).mpr hsols
    rcases hinv with ⟨q1, hq1⟩
    rcases hsols' with ⟨q2, hq2⟩
    have h2r1 : ((p ^ (r + 1) : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) = ((p ^ (2 * r + 1) : ℕ) : ℤ) := by
      have : p ^ (r + 1) * p ^ r = p ^ (2 * r + 1) := by rw [← Nat.pow_add]; congr 1; omega
      exact_mod_cast this
    refine ⟨b * q1 + q2, ?_⟩
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]; grind
  have hsh := (sumN_shift g hper (u0 / p ^ r)).symm
  change sumN g p = _
  rw [hsh]
  unfold quadGaussSum
  rw [← sumN_mul_left]
  refine sumN_congr fun s _ => ?_
  dsimp only [g]
  have harg : w + p ^ r * (s + u0 / p ^ r) = u0 + p ^ r * s := by
    have hdiv := Nat.div_add_mod u0 (p ^ r)
    dsimp only [w]
    calc u0 % p ^ r + p ^ r * (s + u0 / p ^ r)
        = (p ^ r * (u0 / p ^ r) + u0 % p ^ r) + p ^ r * s := by ring
      _ = u0 + p ^ r * s := by rw [hdiv]
  rw [harg]
  have hfu : f (u0 + p ^ r * s) = f u0 := by
    apply hf
    have hpk : p ^ k ∣ p ^ r * s := dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hkr) s
    rcases hpk with ⟨q, hq⟩
    rw [hq, Nat.add_mul_mod_self_left]
  rw [hfu, mul_assoc, ← hψ.2.1]
  congr 1
  apply psi_mod_eq hψ
  let v0 : ℤ := (modInv u0 (p ^ (2 * r + 1)) : ℤ)
  have hinv2 := modInv_shift_second_order (r := r) hp (by omega) hgu0 s
  have hsol_inv : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣ a - b * (v0 * v0) :=
    (stat_cond_iff_inv (r := 2 * r + 1) (m := 2 * r + 1) hp (le_refl _) (a := a) (b := b) hgu0).mpr hu0_sol
  rcases hinv2 with ⟨q1, hq1⟩
  rcases hsol_inv with ⟨q2, hq2⟩
  have hsub : 2 * r + 1 - 1 = 2 * r := by omega
  rw [hsub]
  refine ⟨b * q1 + ((p ^ r : ℕ) : ℤ) * (s : ℤ) * q2 -
    ((p ^ (2 * r) : ℕ) : ℤ) * ((s : ℤ) * (s : ℤ)) * v0 * q2, ?_⟩
  rw [Nat.cast_add, Nat.cast_mul]
  have hid :
      a * ((u0 : ℤ) + ((p ^ r : ℕ) : ℤ) * (s : ℤ)) +
        b * (modInv (u0 + p ^ r * s) (p ^ (2 * r + 1)) : ℤ) -
        (a * (u0 : ℤ) + b * v0 + ((p ^ (2 * r) : ℕ) : ℤ) * (a * v0) * ((s : ℤ) * (s : ℤ))) =
      b * ((modInv (u0 + p ^ r * s) (p ^ (2 * r + 1)) : ℤ) -
            (v0 - ((p ^ r : ℕ) : ℤ) * (s : ℤ) * (v0 * v0) +
             ((p ^ (2 * r) : ℕ) : ℤ) * ((s : ℤ) * (s : ℤ)) * (v0 * v0 * v0))) +
      ((p ^ r : ℕ) : ℤ) * (s : ℤ) * (a - b * (v0 * v0)) -
      ((p ^ (2 * r) : ℕ) : ℤ) * ((s : ℤ) * (s : ℤ)) * v0 * (a - b * (v0 * v0)) := by ring
  change a * ((u0 : ℤ) + ((p ^ r : ℕ) : ℤ) * (s : ℤ)) +
      b * (modInv (u0 + p ^ r * s) (p ^ (2 * r + 1)) : ℤ) -
      (a * (u0 : ℤ) + b * v0 + ((p ^ (2 * r) : ℕ) : ℤ) * (a * v0) * ((s : ℤ) * (s : ℤ))) = _
  rw [hid, hq1, hq2]
  ring

private lemma part_odd_conductor {p k r : ℕ} (hp : IsOddPrime p)
    (hk : 1 ≤ k) (hkr : k ≤ r) {f : ℕ → ℂ} (hf : IsLocallyConst p k f)
    {a b : ℤ} (ha : Int.gcd a p = 1) (hb : Int.gcd b p = 1)
    {C : ℝ} (hfb : ∀ x : ℕ, Nat.gcd x p = 1 → Complex.normSq (f x) ≤ C * C)
    (ψ : ℤ → ℂ) (hψ : IsPrimAddChar p (2 * r + 1) ψ) :
    (∀ c : ℤ, Int.gcd c p = 1 → Complex.normSq (quadGaussSum p (2 * r + 1) ψ c) = (p : ℝ)) ∧
    (¬ HasStationaryPointModP p a b → kloostermanIntegral p (2 * r + 1) f ψ a b = 0) ∧
    (HasStationaryPointModP p a b →
      ∃ u0 : ℕ, 1 ≤ u0 ∧ u0 < p ^ (2 * r + 1) ∧ Nat.gcd u0 p = 1 ∧
        (a * ((u0 : ℤ) * (u0 : ℤ)) - b) % ((p ^ (2 * r + 1) : ℕ) : ℤ) = 0 ∧
        kloostermanIntegral p (2 * r + 1) f ψ a b =
          ((p ^ r : ℕ) : ℂ) *
            (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) *
               quadGaussSum p (2 * r + 1) ψ (a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) +
             f (p ^ (2 * r + 1) - u0) *
               ψ (a * ((p ^ (2 * r + 1) - u0 : ℕ) : ℤ) +
                  b * (modInv (p ^ (2 * r + 1) - u0) (p ^ (2 * r + 1)) : ℤ)) *
               quadGaussSum p (2 * r + 1) ψ (-(a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)))) ∧
        Complex.normSq (kloostermanIntegral p (2 * r + 1) f ψ a b) ≤
          4 * ((p ^ (2 * r + 1) : ℕ) : ℝ) * (C * C)) := by
  refine ⟨fun c hc => quadGaussSum_normSq hp (by omega) hψ hc, ?_, ?_⟩
  · intro hns
    rw [odd_conductor_reduction hp hk hkr hf hψ a b]
    rw [sumN_congr (g2 := fun _ => 0) (fun w _ => by
      by_cases hgw : Nat.gcd w p = 1
      · simp only [hgw, ↓reduceIte]
        have hnd : ¬ (((p ^ r : ℕ) : ℤ) ∣ a * ((w : ℤ) * (w : ℤ)) - b) := by
          intro hd
          have hpd : (p : ℤ) ∣ a * ((w : ℤ) * (w : ℤ)) - b :=
            dvd_trans (Int.natCast_dvd_natCast.mpr (by
              have := Nat.pow_dvd_pow p (show 1 ≤ r by omega); rwa [Nat.pow_one] at this)) hd
          exact hns ⟨w, Int.emod_eq_zero_of_dvd hpd⟩
        simp only [hnd, ↓reduceIte]
      · simp only [hgw, ↓reduceIte]), sumN_zero]
  · intro hs
    obtain ⟨u0, hu0_pos, hu0_lt, hgu0, hu0_sol⟩ :=
      hensel_lift_quad hp ha hb hs (2 * r + 1) (by omega)
    let u1 : ℕ := p ^ (2 * r + 1) - u0
    have hgu1 : Nat.gcd u1 p = 1 := gcd_sub_pow hp (by omega) hu0_lt hgu0
    have hu1_sol : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣ a * ((u1 : ℤ) * (u1 : ℤ)) - b := by
      rcases hu0_sol with ⟨q, hq⟩
      refine ⟨q + a * (((p ^ (2 * r + 1) : ℕ) : ℤ) - 2 * (u0 : ℤ)), ?_⟩
      have hu1_cast : (u1 : ℤ) = ((p ^ (2 * r + 1) : ℕ) : ℤ) - (u0 : ℤ) :=
        Nat.cast_sub (le_of_lt hu0_lt)
      rw [hu1_cast]; grind
    let w0 : ℕ := u0 % p ^ r
    let w1 : ℕ := u1 % p ^ r
    have hw0_lt : w0 < p ^ r := Nat.mod_lt u0 (oddPrime_pow_pos hp r)
    have hw1_lt : w1 < p ^ r := Nat.mod_lt u1 (oddPrime_pow_pos hp r)
    have hgw0 : Nat.gcd w0 p = 1 := by
      have hu0_eq : u0 = w0 + p ^ r * (u0 / p ^ r) := by
        dsimp only [w0]; have := Nat.div_add_mod u0 (p ^ r); omega
      rw [hu0_eq] at hgu0
      exact (gcd_add_pow_mul hp (by omega) w0 (u0 / p ^ r)).mp hgu0
    have hgw1 : Nat.gcd w1 p = 1 := by
      have hu1_eq : u1 = w1 + p ^ r * (u1 / p ^ r) := by
        dsimp only [w1]; have := Nat.div_add_mod u1 (p ^ r); omega
      rw [hu1_eq] at hgu1
      exact (gcd_add_pow_mul hp (by omega) w1 (u1 / p ^ r)).mp hgu1
    have hw0_pos : 1 ≤ w0 := by
      cases h : w0 with
      | zero =>
        rw [h] at hgw0
        simp only [Nat.gcd_zero_left] at hgw0
        have := hp.1; omega
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hw1_eq : w1 = p ^ r - w0 := by
      have hpr_dvd : p ^ r ∣ p ^ (2 * r + 1) := Nat.pow_dvd_pow p (by omega)
      rcases hpr_dvd with ⟨Q, hQ⟩
      have hdiv0 := Nat.div_add_mod u0 (p ^ r)
      have hsub : u1 = p ^ r * (Q - 1 - u0 / p ^ r) + (p ^ r - w0) := by
        have hltQ : u0 / p ^ r < Q := by
          have : p ^ r * (u0 / p ^ r) < p ^ r * Q := by rw [← hQ]; omega
          exact Nat.lt_of_mul_lt_mul_left this
        have hsumQ : p ^ r * (Q - 1 - u0 / p ^ r) + p ^ r * (u0 / p ^ r) + p ^ r = p ^ r * Q := by
          have hqeq : (Q - 1 - u0 / p ^ r) + u0 / p ^ r + 1 = Q := by omega
          calc p ^ r * (Q - 1 - u0 / p ^ r) + p ^ r * (u0 / p ^ r) + p ^ r
              = p ^ r * ((Q - 1 - u0 / p ^ r) + u0 / p ^ r + 1) := by ring
            _ = p ^ r * Q := by rw [hqeq]
        dsimp only [u1, w0]
        rw [hQ]
        omega
      dsimp only [w1]
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hw_ne : w0 ≠ w1 := by
      intro heq
      rw [hw1_eq] at heq
      have h2w0 : 2 * w0 = p ^ r := by omega
      have hodd : p ^ r % 2 = 1 := by
        have haux : ∀ n : ℕ, p ^ n % 2 = 1 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hp.2.1]
        exact haux r
      omega
    have hw0_sol : ((p ^ r : ℕ) : ℤ) ∣ a * ((w0 : ℤ) * (w0 : ℤ)) - b := by
      have h1 : ((p ^ r : ℕ) : ℤ) ∣ a * ((u0 : ℤ) * (u0 : ℤ)) - b :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (by omega))) hu0_sol
      have h2 : ((p ^ r : ℕ) : ℤ) ∣ (u0 : ℤ) - (w0 : ℤ) := by
        refine ⟨((u0 / p ^ r : ℕ) : ℤ), ?_⟩
        dsimp only [w0]; have := Nat.div_add_mod u0 (p ^ r); omega
      rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩
      refine ⟨q1 - a * q2 * ((u0 : ℤ) + (w0 : ℤ)), ?_⟩; grind
    have hw1_sol : ((p ^ r : ℕ) : ℤ) ∣ a * ((w1 : ℤ) * (w1 : ℤ)) - b := by
      rcases hw0_sol with ⟨q, hq⟩
      refine ⟨q + a * (((p ^ r : ℕ) : ℤ) - 2 * (w0 : ℤ)), ?_⟩
      have hw1_cast : (w1 : ℤ) = ((p ^ r : ℕ) : ℤ) - (w0 : ℤ) := by
        rw [hw1_eq]; exact Nat.cast_sub (le_of_lt hw0_lt)
      rw [hw1_cast]; grind
    have hgauss_neg :
        quadGaussSum p (2 * r + 1) ψ (a * (modInv u1 (p ^ (2 * r + 1)) : ℤ)) =
        quadGaussSum p (2 * r + 1) ψ (-(a * (modInv u0 (p ^ (2 * r + 1)) : ℤ))) := by
      unfold quadGaussSum
      refine sumN_congr fun s _ => ?_
      apply psi_mod_eq hψ
      have hinv1 := modInv_mul_dvd (oddPrime_pow_pos hp (2 * r + 1)) (oddPrime_gcd_pow_one hp hgu1 (2 * r + 1))
      have hinv0 := modInv_mul_dvd (oddPrime_pow_pos hp (2 * r + 1)) (oddPrime_gcd_pow_one hp hgu0 (2 * r + 1))
      have hneg_inv : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣
          (u1 : ℤ) * (-(modInv u0 (p ^ (2 * r + 1)) : ℤ)) - 1 := by
        rcases hinv0 with ⟨q, hq⟩
        have hu1c : (u1 : ℤ) = ((p ^ (2 * r + 1) : ℕ) : ℤ) - (u0 : ℤ) :=
          Nat.cast_sub (le_of_lt hu0_lt)
        rw [hu1c]
        refine ⟨q - (modInv u0 (p ^ (2 * r + 1)) : ℤ), ?_⟩
        grind
      have hcongr := modInv_congr_of_mul hinv1 hneg_inv
      rcases hcongr with ⟨q, hq⟩
      refine ⟨((p ^ (2 * r + 1 - 1) : ℕ) : ℤ) * a * q * ((s : ℤ) * (s : ℤ)), ?_⟩
      grind
    have heval :
        kloostermanIntegral p (2 * r + 1) f ψ a b =
          ((p ^ r : ℕ) : ℂ) *
            (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) *
               quadGaussSum p (2 * r + 1) ψ (a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) +
             f u1 * ψ (a * (u1 : ℤ) + b * (modInv u1 (p ^ (2 * r + 1)) : ℤ)) *
               quadGaussSum p (2 * r + 1) ψ (-(a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)))) := by
      rw [odd_conductor_reduction hp hk hkr hf hψ a b]
      rw [sumN_eq_two_terms hw0_lt hw1_lt hw_ne]
      · simp only [hgw0, hgw1, hw0_sol, hw1_sol, ↓reduceIte]
        have hf0 := odd_fiber_eval hp hk hkr hf hψ hgu0 hu0_sol
        have hf1 := odd_fiber_eval hp hk hkr hf hψ hgu1 hu1_sol
        dsimp only [w0, w1]
        rw [hf0, hf1, hgauss_neg, mul_add]
      · intro w hw hne0 hne1
        by_cases hgw : Nat.gcd w p = 1
        · simp only [hgw, ↓reduceIte]
          have hns : ¬ (((p ^ r : ℕ) : ℤ) ∣ a * ((w : ℤ) * (w : ℤ)) - b) := by
            intro hsol
            rcases quad_solutions_mod_pow hp ha hw0_pos hw0_lt hgw0 hw0_sol hw hsol with h0 | h1
            · exact hne0 h0
            · exact hne1 (h1.trans hw1_eq.symm)
          simp only [hns, ↓reduceIte]
        · simp only [hgw, ↓reduceIte]
    refine ⟨u0, hu0_pos, hu0_lt, hgu0, Int.emod_eq_zero_of_dvd hu0_sol, heval, ?_⟩
    rw [heval, Complex.normSq_mul]
    have hpr_ns : Complex.normSq ((p ^ r : ℕ) : ℂ) = ((p ^ (2 * r) : ℕ) : ℝ) := by
      have hcast : ((p ^ r : ℕ) : ℂ) = (((p ^ r : ℕ) : ℝ) : ℂ) := by simp
      rw [hcast, Complex.normSq_ofReal]
      have h2r : p ^ (2 * r) = p ^ r * p ^ r := by rw [← Nat.pow_add]; congr 1; omega
      rw [h2r]; push_cast; rfl
    rw [hpr_ns]
    have hcop_av0 : Int.gcd (a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) p = 1 := by
      apply (oddPrime_gcd_one_iff hp _).mpr
      intro hd
      rcases oddPrime_dvd_mul hp hd with hpa | hpv
      · exact (oddPrime_gcd_one_iff hp a).mp ha hpa
      · have hinv0 := modInv_mul_dvd (oddPrime_pow_pos hp (2 * r + 1)) (oddPrime_gcd_pow_one hp hgu0 (2 * r + 1))
        have h1 : (p : ℤ) ∣ (u0 : ℤ) * (modInv u0 (p ^ (2 * r + 1)) : ℤ) - 1 :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (by
            have := Nat.pow_dvd_pow p (show 1 ≤ 2 * r + 1 by omega); rwa [Nat.pow_one] at this)) hinv0
        rcases hpv with ⟨q1, hq1⟩
        rcases h1 with ⟨q2, hq2⟩
        have hpd1 : (p : ℤ) ∣ 1 := ⟨(u0 : ℤ) * q1 - q2, by grind⟩
        have hple : p ≤ 1 := Nat.le_of_dvd (Nat.zero_lt_one) (Int.natCast_dvd_natCast.mp hpd1)
        have hp3 := hp.1
        omega
    have hcop_neg_av0 : Int.gcd (-(a * (modInv u0 (p ^ (2 * r + 1)) : ℤ))) p = 1 := by
      simpa only [Int.gcd, Int.natAbs_neg] using hcop_av0
    have hz1 : Complex.normSq (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) *
        quadGaussSum p (2 * r + 1) ψ (a * (modInv u0 (p ^ (2 * r + 1)) : ℤ))) ≤ (C * C) * (p : ℝ) := by
      rw [Complex.normSq_mul, Complex.normSq_mul, psi_normSq_eq_one hp hψ, mul_one,
          quadGaussSum_normSq hp (by omega) hψ hcop_av0]
      exact mul_le_mul_of_nonneg_right (hfb u0 hgu0) (Nat.cast_nonneg p)
    have hz2 : Complex.normSq (f u1 * ψ (a * (u1 : ℤ) + b * (modInv u1 (p ^ (2 * r + 1)) : ℤ)) *
        quadGaussSum p (2 * r + 1) ψ (-(a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)))) ≤ (C * C) * (p : ℝ) := by
      rw [Complex.normSq_mul, Complex.normSq_mul, psi_normSq_eq_one hp hψ, mul_one,
          quadGaussSum_normSq hp (by omega) hψ hcop_neg_av0]
      exact mul_le_mul_of_nonneg_right (hfb u1 hgu1) (Nat.cast_nonneg p)
    have hsum_le :
        Complex.normSq
          (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) *
             quadGaussSum p (2 * r + 1) ψ (a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) +
           f u1 * ψ (a * (u1 : ℤ) + b * (modInv u1 (p ^ (2 * r + 1)) : ℤ)) *
             quadGaussSum p (2 * r + 1) ψ (-(a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)))) ≤
        4 * ((C * C) * (p : ℝ)) := by
      calc Complex.normSq _
          ≤ 2 * (Complex.normSq (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) *
                   quadGaussSum p (2 * r + 1) ψ (a * (modInv u0 (p ^ (2 * r + 1)) : ℤ))) +
                 Complex.normSq (f u1 * ψ (a * (u1 : ℤ) + b * (modInv u1 (p ^ (2 * r + 1)) : ℤ)) *
                   quadGaussSum p (2 * r + 1) ψ (-(a * (modInv u0 (p ^ (2 * r + 1)) : ℤ))))) :=
            normSq_add_le _ _
        _ ≤ 2 * ((C * C) * (p : ℝ) + (C * C) * (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hz1 hz2) (by norm_num)
        _ = 4 * ((C * C) * (p : ℝ)) := by ring
    have hpow_split : ((p ^ (2 * r + 1) : ℕ) : ℝ) = ((p ^ (2 * r) : ℕ) : ℝ) * (p : ℝ) := by
      rw [Nat.pow_succ]; push_cast; rfl
    rw [hpow_split]
    calc ((p ^ (2 * r) : ℕ) : ℝ) * Complex.normSq _
        ≤ ((p ^ (2 * r) : ℕ) : ℝ) * (4 * ((C * C) * (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
      _ = 4 * (((p ^ (2 * r) : ℕ) : ℝ) * (p : ℝ)) * (C * C) := by ring

/-!
## Section 6: Final Assembly
-/

private theorem main_proved : type_of% @OMA.S_mo_491525.main :=
  fun _ _ _ _ _ _ _ hp hk hkr hf ha hb _ hfb =>
    ⟨part_even_conductor hp hk hkr hf ha hb hfb,
     part_odd_conductor hp hk hkr hf ha hb hfb⟩

end OMA.S_mo_491525.Proof

theorem OMA.solution : type_of% @OMA.S_mo_491525.main :=
  OMA.S_mo_491525.Proof.main_proved
