import OMAReductions.R_arxiv_2609_04980_R1
import Mathlib

/-
Reduction arxiv-2609.04980.R1.H1.R1 of Dickson's conjecture (`arxiv-2609.04980.R1.H1`)
Credit: @para1lel

Overview:
We reduce Dickson's conjecture for arbitrary admissible tuples of linear forms
`a i * t + b i` (`a i ≥ 1`) to three orthogonal analytic number theory hypotheses:
  * `H1` (known theorem, Goldston-Yildirim 2003): the W-sieved `(r + 2)`-fold pairwise-coprime
    truncated Mobius divisor sum `G(W, r + 2, R)` is eventually at least `1 / 2` for `z ≥ 4(r+2)^2`.
  * `H2` (known theorem, Bombieri-Vinogradov at level `theta = 1 / 3 < 1 / 2`): replacing the
    0-th truncated von Mangoldt factor `Lambda_R` by `Lambda` changes the correlation sum by at
    most `(1 / 8) X` eventually at scale `R = floor(X^(1 / (3(r+2))))`.
  * `H3` (open Hardy-Littlewood / parity-barrier core): replacing the remaining `r + 1` factors
    `Lambda_R` by `Lambda` in the presence of `Lambda(A 0 * u + B 0)` changes the correlation sum
    by at most `(1 / 8) X` for infinitely many `X`.

Unconditionally proved in this file:
  1. Deduplication of repeated linear forms and complete unconditional proof for `r' ≤ 1` via
     Dirichlet's theorem on primes in arithmetic progressions (`Nat.forall_exists_prime_gt_and_modEq`).
  2. Cross-determinant nonvanishing (`a i * b j ≠ a j * b i`) and full Chinese Remainder Theorem
     W-trick + shift-to-N bootstrap: for any `N` and `r' = k + 2` distinct admissible forms,
     choosing `z ≥ max(4(k+2)^2, sup a, sup |a_i b_j - a_j b_i|)` and `W = primorial z` yields
     `t_0 ≥ max N 2` such that `A i = a i * W`, `B i = a i * t_0 + b i` satisfy
     `p ∣ A i ↔ p ≤ z` (for prime `p`), `Coprime (A i) (B i)`, and `Coprime (A i * u + B i) (A j * u + B j)`
     for all `i ≠ j` and all `u : ℕ`.
  3. Exact CRT expansion of `∑_{u < X} ∏_i Lambda_R(A i * u + B i)` to `X * G(W, k + 2, R)` with
     explicit error bound `((R : ℝ) * Real.log R)^(k + 2) ≤ (1 / 16) X` eventually.
  4. Prime-power error bound: if no `u < X` makes all `A i * u + B i` prime, then
     `∑_{u < X} ∏_i Lambda(A i * u + B i) ≤ (k + 2) * (sqrt M + 1) * (log_2 M + 1) * (log M)^(k + 2) < (3 / 16) X`
     eventually.
-/

namespace OMA.R_arxiv_2609_04980_R1_H1_R1

open Filter

/- Section 1: Primorials, coprimality, deduplication, and r <= 1 via Dirichlet -/

private def primorial (z : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, p

private theorem primorial_pos (z : ℕ) : 0 < primorial z := by
  unfold primorial
  exact Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)

private theorem prime_dvd_primorial_iff {z p : ℕ} (hp : p.Prime) :
    p ∣ primorial z ↔ p ≤ z := by
  unfold primorial
  constructor
  · intro hdvd
    obtain ⟨q, hqmem, hpdvdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    rw [Finset.mem_filter, Finset.mem_range] at hqmem
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqmem.2).mp hpdvdq
    omega
  · intro hle
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private theorem coprime_of_local_admissible {r : ℕ} {a b : Fin r → ℕ}
    (hadm : ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ a i * t + b i) (i : Fin r) :
    Nat.Coprime (a i) (b i) := by
  by_contra hnc
  have hne : Nat.gcd (a i) (b i) ≠ 1 := by
    intro h1
    exact hnc h1
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a i := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hpb : p ∣ b i := hpdvd.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨t, ht⟩ := hadm p hp
  exact ht i (dvd_add (dvd_mul_of_dvd_left hpa t) hpb)

private theorem dirichlet_one {a b : ℕ} (ha : 1 ≤ a) (hcop : Nat.Coprime a b) :
    {t : ℕ | (a * t + b).Prime}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hpgt, hp, hpeq⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (a * N + b) (by omega : a ≠ 0) hcop.symm
  have hmod : p % a = b % a := hpeq
  have hpdiv := Nat.div_add_mod p a
  have hbdiv := Nat.div_add_mod b a
  have hqle : b / a ≤ p / a := by
    by_contra hlt
    push Not at hlt
    have hmul : a * (p / a) + a ≤ a * (b / a) := by
      have h1 : p / a + 1 ≤ b / a := hlt
      calc a * (p / a) + a = a * (p / a + 1) := by ring
        _ ≤ a * (b / a) := Nat.mul_le_mul_left a h1
    omega
  refine ⟨p / a - b / a, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    have hlin : a * (p / a - b / a) + b = p := by
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [hlin]
    exact hp
  · have hlin : a * (p / a - b / a) + b = p := by
      rw [Nat.mul_sub_left_distrib]
      omega
    have hgt : a * N < a * (p / a - b / a) := by omega
    exact Nat.lt_of_mul_lt_mul_left hgt

private theorem deduplicate_forms {r : ℕ} (a b : Fin r → ℕ) :
    ∃ (r' : ℕ) (a' b' : Fin r' → ℕ) (f : Fin r → Fin r'),
      Function.Injective (fun j => (a' j, b' j)) ∧
      Function.Surjective f ∧
      ∀ i, a i = a' (f i) ∧ b i = b' (f i) := by
  classical
  let S : Finset (ℕ × ℕ) := Finset.univ.image (fun i : Fin r => (a i, b i))
  have hcard : Fintype.card S = S.card := Fintype.card_coe S
  let e' : Fin S.card ≃ S := (Fin.castOrderIso hcard.symm).toEquiv.trans (Fintype.equivFin S).symm
  refine ⟨S.card, fun j => (e' j).val.1, fun j => (e' j).val.2,
    fun i => e'.symm ⟨(a i, b i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, ?_, ?_, ?_⟩
  · intro j₁ j₂ h
    have hval : (e' j₁).val = (e' j₂).val := Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact e'.injective (Subtype.ext hval)
  · intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e' j).property
    refine ⟨i, ?_⟩
    apply e'.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext hi
  · intro i
    simp [Equiv.apply_symm_apply]

/- Section 2: Cross-determinant nonvanishing and CRT W-trick -/

private theorem natAbs_sub_eq_dist (x y : ℕ) : ((x : ℤ) - (y : ℤ)).natAbs = Nat.dist x y := by
  unfold Nat.dist
  rcases le_total x y with h | h
  · have h1 : x - y = 0 := Nat.sub_eq_zero_of_le h
    rw [h1, zero_add]
    omega
  · have h1 : y - x = 0 := Nat.sub_eq_zero_of_le h
    rw [h1, add_zero]
    omega

private theorem cross_det_ne_zero {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hc₁ : Nat.Coprime a₁ b₁) (hc₂ : Nat.Coprime a₂ b₂) (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    a₁ * b₂ ≠ a₂ * b₁ := by
  intro heq
  have hd₁ : a₁ ∣ a₂ := hc₁.dvd_of_dvd_mul_right ⟨b₂, by linarith⟩
  have hd₂ : a₂ ∣ a₁ := hc₂.dvd_of_dvd_mul_right ⟨b₁, by linarith⟩
  have haeq : a₁ = a₂ := Nat.dvd_antisymm hd₁ hd₂
  subst haeq
  have hbeq : b₂ = b₁ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a₁) heq
  exact hne (Prod.ext rfl hbeq.symm)

private theorem w_trick_construction {k : ℕ} (a b : Fin (k + 2) → ℕ) (ha : ∀ i, 1 ≤ a i)
    (hinj : Function.Injective (fun i => (a i, b i)))
    (hadm : ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ a i * t + b i) (N : ℕ) :
    ∃ (z t₀ : ℕ), 4 * (k + 2) ^ 2 ≤ z ∧ N ≤ t₀ ∧
      let W := primorial z
      let A := fun i => a i * W
      let B := fun i => a i * t₀ + b i
      (∀ i, 1 ≤ A i) ∧
      (∀ i, 2 ≤ B i) ∧
      (∀ i p, p.Prime → (p ∣ A i ↔ p ≤ z)) ∧
      (∀ i, Nat.Coprime (A i) (B i)) ∧
      (∀ i j, i ≠ j → ∀ u : ℕ, Nat.Coprime (A i * u + B i) (A j * u + B j)) := by
  classical
  let zA : ℕ := Finset.univ.sup a
  let zD : ℕ := Finset.univ.sup (fun pq : Fin (k + 2) × Fin (k + 2) =>
    Nat.dist (a pq.1 * b pq.2) (a pq.2 * b pq.1))
  let z : ℕ := max (4 * (k + 2) ^ 2) (max zA zD)
  let P : Finset ℕ := (Finset.range (z + 1)).filter Nat.Prime
  let tp : ℕ → ℕ := fun p => if hp : p.Prime then Classical.choose (hadm p hp) else 0
  have htp : ∀ p ∈ P, ∀ i, ¬ p ∣ a i * tp p + b i := by
    intro p hp i
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    simpa [tp, hpr] using Classical.choose_spec (hadm p hpr) i
  have hPne : ∀ p ∈ P, p ≠ 0 := fun p hp => (Finset.mem_filter.mp hp).2.ne_zero
  have hPcop : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq
  let crt := Nat.chineseRemainderOfFinset tp id P hPne hPcop
  let W : ℕ := primorial z
  have hWpos : 0 < W := primorial_pos z
  let t₀ : ℕ := crt.val + max N 2 * W
  have ht₀N : N ≤ t₀ := by
    have h1 : N ≤ max N 2 := le_max_left _ _
    have h2 : max N 2 ≤ max N 2 * W := Nat.le_mul_of_pos_right _ hWpos
    omega
  have ht₀2 : 2 ≤ t₀ := by
    have h1 : 2 ≤ max N 2 := le_max_right _ _
    have h2 : max N 2 ≤ max N 2 * W := Nat.le_mul_of_pos_right _ hWpos
    omega
  have ht₀_avoid : ∀ p ∈ P, ∀ i, ¬ p ∣ a i * t₀ + b i := by
    intro p hp i hdvd
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hple : p ≤ z := by
      have := (Finset.mem_filter.mp hp).1
      rw [Finset.mem_range] at this
      omega
    have hpW : p ∣ W := (prime_dvd_primorial_iff hpr).mpr hple
    have hmod_t₀ : t₀ ≡ tp p [MOD p] := by
      have h1 : crt.val ≡ tp p [MOD p] := crt.property p hp
      have h2 : max N 2 * W ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpW _)
      simpa [t₀] using h1.add h2
    have hmod_lin : a i * t₀ + b i ≡ a i * tp p + b i [MOD p] :=
      (hmod_t₀.mul_left (a i)).add_right (b i)
    have hdvd_tp : p ∣ a i * tp p + b i :=
      Nat.modEq_zero_iff_dvd.mp (hmod_lin.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
    exact htp p hp i hdvd_tp
  have hcop_ab : ∀ i, Nat.Coprime (a i) (b i) := fun i => coprime_of_local_admissible hadm i
  refine ⟨z, t₀, le_max_left _ _, ht₀N, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Nat.mul_pos (ha i) hWpos
  · intro i
    dsimp only
    have h1 : 2 ≤ a i * t₀ := by
      calc 2 ≤ 1 * t₀ := by omega
        _ ≤ a i * t₀ := Nat.mul_le_mul_right t₀ (ha i)
    omega
  · intro i p hp
    constructor
    · intro hdvd
      rcases hp.dvd_mul.mp hdvd with hpa | hpW
      · have hle : p ≤ a i := Nat.le_of_dvd (ha i) hpa
        have hsup : a i ≤ zA := Finset.le_sup (f := a) (Finset.mem_univ i)
        have hza : zA ≤ z := (le_max_left zA zD).trans (le_max_right _ _)
        omega
      · exact (prime_dvd_primorial_iff hp).mp hpW
    · intro hle
      exact dvd_mul_of_dvd_right ((prime_dvd_primorial_iff hp).mpr hle) (a i)
  · intro i
    by_contra hnc
    have hne : Nat.gcd (a i * W) (a i * t₀ + b i) ≠ 1 := fun h => hnc h
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : p ∣ a i * W := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpb : p ∣ a i * t₀ + b i := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hple : p ≤ z := by
      rcases hp.dvd_mul.mp hpa with h1 | h2
      · have hle : p ≤ a i := Nat.le_of_dvd (ha i) h1
        have hsup : a i ≤ zA := Finset.le_sup (f := a) (Finset.mem_univ i)
        have hza : zA ≤ z := (le_max_left zA zD).trans (le_max_right _ _)
        omega
      · exact (prime_dvd_primorial_iff hp).mp h2
    have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    exact ht₀_avoid p hpP i hpb
  · intro i j hij u
    by_contra hnc
    have hne : Nat.gcd (a i * W * u + (a i * t₀ + b i)) (a j * W * u + (a j * t₀ + b j)) ≠ 1 :=
      fun h => hnc h
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpi : p ∣ a i * (W * u + t₀) + b i := by
      have heq : a i * W * u + (a i * t₀ + b i) = a i * (W * u + t₀) + b i := by ring
      rw [← heq]
      exact hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpj : p ∣ a j * (W * u + t₀) + b j := by
      have heq : a j * W * u + (a j * t₀ + b j) = a j * (W * u + t₀) + b j := by ring
      rw [← heq]
      exact hpdvd.trans (Nat.gcd_dvd_right _ _)
    by_cases hple : p ≤ z
    · have hpW : p ∣ W := (prime_dvd_primorial_iff hp).mpr hple
      have h1 : p ∣ a i * (W * u) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpW u) (a i)
      have h2 : a i * (W * u + t₀) + b i = a i * (W * u) + (a i * t₀ + b i) := by ring
      rw [h2] at hpi
      have hpB : p ∣ a i * t₀ + b i := (Nat.dvd_add_right h1).mp hpi
      have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
      exact ht₀_avoid p hpP i hpB
    · have hgt : z < p := by omega
      have hint : (p : ℤ) ∣ (a i : ℤ) * (b j : ℤ) - (a j : ℤ) * (b i : ℤ) := by
        have h1 : (p : ℤ) ∣ (a i : ℤ) * ((W * u + t₀ : ℕ) : ℤ) + (b i : ℤ) := by
          exact_mod_cast hpi
        have h2 : (p : ℤ) ∣ (a j : ℤ) * ((W * u + t₀ : ℕ) : ℤ) + (b j : ℤ) := by
          exact_mod_cast hpj
        have h3 : (p : ℤ) ∣
            (a i : ℤ) * ((a j : ℤ) * ((W * u + t₀ : ℕ) : ℤ) + (b j : ℤ)) -
            (a j : ℤ) * ((a i : ℤ) * ((W * u + t₀ : ℕ) : ℤ) + (b i : ℤ)) :=
          dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
        have heq :
            (a i : ℤ) * ((a j : ℤ) * ((W * u + t₀ : ℕ) : ℤ) + (b j : ℤ)) -
            (a j : ℤ) * ((a i : ℤ) * ((W * u + t₀ : ℕ) : ℤ) + (b i : ℤ)) =
            (a i : ℤ) * (b j : ℤ) - (a j : ℤ) * (b i : ℤ) := by ring
        rw [← heq]
        exact h3
      have hdist_dvd : p ∣ Nat.dist (a i * b j) (a j * b i) := by
        have hnat : ((a i : ℤ) * (b j : ℤ) - (a j : ℤ) * (b i : ℤ)).natAbs =
            Nat.dist (a i * b j) (a j * b i) := by
          rw [← natAbs_sub_eq_dist]
          simp [Nat.cast_mul]
        rw [← hnat]
        exact Int.ofNat_dvd_left.mp hint
      have hne_pair : (a i, b i) ≠ (a j, b j) := fun heq => hij (hinj heq)
      have hdet_ne : a i * b j ≠ a j * b i :=
        cross_det_ne_zero (ha i) (ha j) (hcop_ab i) (hcop_ab j) hne_pair
      have hdist_pos : 0 < Nat.dist (a i * b j) (a j * b i) :=
        Nat.dist_pos_of_ne hdet_ne
      have hple_d : p ≤ Nat.dist (a i * b j) (a j * b i) := Nat.le_of_dvd hdist_pos hdist_dvd
      have hsup : Nat.dist (a i * b j) (a j * b i) ≤ zD :=
        Finset.le_sup (f := fun pq : Fin (k + 2) × Fin (k + 2) =>
          Nat.dist (a pq.1 * b pq.2) (a pq.2 * b pq.1)) (Finset.mem_univ (i, j))
      have hzd : zD ≤ z := (le_max_right zA zD).trans (le_max_right _ _)
      omega

/- Section 3: Exact CRT expansion of truncated von Mangoldt correlation sums -/

private noncomputable def truncVM (R n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (· ≤ R),
    (ArithmeticFunction.moebius d : ℝ) * Real.log ((R : ℝ) / (d : ℝ))

private noncomputable def gySum (r z R : ℕ) : ℝ :=
  ∑ d ∈ (Fintype.piFinset (fun _ : Fin (r + 2) => Finset.Icc 1 R)).filter
    (fun d => (∀ i, Nat.Coprime (d i) (primorial z)) ∧
      ∀ i j : Fin (r + 2), i ≠ j → Nat.Coprime (d i) (d j)),
    ∏ i : Fin (r + 2),
      (ArithmeticFunction.moebius (d i) : ℝ) / (d i : ℝ) * Real.log ((R : ℝ) / (d i : ℝ))

private theorem card_range_modEq_approx (X D u₀ : ℕ) (hD : 1 ≤ D) (hu₀ : u₀ < D) :
    |(((Finset.range X).filter (fun u => u ≡ u₀ [MOD D])).card : ℝ) - (X : ℝ) / (D : ℝ)| ≤ 1 := by
  let q := X / D
  let rem := X % D
  have hX : q * D + rem = X := by
    dsimp only [q, rem]
    rw [mul_comm]
    exact Nat.div_add_mod X D
  have hrem : rem < D := Nat.mod_lt X (by omega)
  let m := if u₀ < rem then q + 1 else q
  have hcard : ((Finset.range X).filter (fun u => u ≡ u₀ [MOD D])).card = m := by
    rw [← Finset.card_range m]
    symm
    refine Finset.card_bij (fun k _ => u₀ + k * D) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      constructor
      · dsimp only [m] at hk
        split_ifs at hk with hlt
        · have hk1 : k ≤ q := by omega
          calc u₀ + k * D < rem + q * D := by nlinarith
            _ = X := by omega
        · have hk1 : k + 1 ≤ q := by omega
          calc u₀ + k * D < D + k * D := by omega
            _ = (k + 1) * D := by ring
            _ ≤ q * D := Nat.mul_le_mul_right D hk1
            _ ≤ X := by omega
      · change (u₀ + k * D) % D = u₀ % D
        rw [Nat.add_mul_mod_self_right]
    · intro k₁ _ k₂ _ heq
      have h1 : k₁ * D = k₂ * D := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < D) h1
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_range] at hu
      have hmod : u % D = u₀ := by
        have h2 : u % D = u₀ % D := hu.2
        rw [Nat.mod_eq_of_lt hu₀] at h2
        exact h2
      refine ⟨u / D, ?_, ?_⟩
      · rw [Finset.mem_range]
        dsimp only [m]
        have hu_eq : D * (u / D) + u₀ = u := by
          have := Nat.div_add_mod u D
          omega
        split_ifs with hlt
        · by_contra hge
          push Not at hge
          have h1 : (q + 1) * D ≤ (u / D) * D := Nat.mul_le_mul_right D hge
          nlinarith
        · by_contra hge
          push Not at hge
          have h1 : q * D ≤ (u / D) * D := Nat.mul_le_mul_right D hge
          nlinarith
      · have := Nat.div_add_mod u D
        nlinarith
  rw [hcard]
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hXreal : (X : ℝ) = (q : ℝ) * (D : ℝ) + (rem : ℝ) := by exact_mod_cast hX.symm
  have hdiv : (X : ℝ) / (D : ℝ) = (q : ℝ) + (rem : ℝ) / (D : ℝ) := by
    rw [hXreal, add_div, mul_div_cancel_right₀ _ hDpos.ne']
  have hrem0 : (0 : ℝ) ≤ (rem : ℝ) / (D : ℝ) := by positivity
  have hrem1 : (rem : ℝ) / (D : ℝ) ≤ 1 := by
    rw [div_le_one hDpos]
    exact_mod_cast (le_of_lt hrem)
  rw [hdiv]
  dsimp only [m]
  split_ifs
  · push_cast
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

private theorem exists_crt_residue {m : ℕ} (A B d : Fin m → ℕ)
    (hd : ∀ i, 1 ≤ d i) (hcopA : ∀ i, Nat.Coprime (d i) (A i))
    (hpw : Pairwise (fun i j => Nat.Coprime (d i) (d j))) :
    ∃ u₀ < ∏ i : Fin m, d i, ∀ u : ℕ,
      (∀ i, d i ∣ A i * u + B i) ↔ u ≡ u₀ [MOD ∏ i : Fin m, d i] := by
  have : ∀ i, NeZero (d i) := fun i => ⟨by have := hd i; omega⟩
  let sol : Fin m → ℕ := fun i =>
    (((ZMod.unitOfCoprime (A i) (hcopA i).symm)⁻¹ : (ZMod (d i))ˣ).val * (-(B i : ZMod (d i)))).val
  have hsol_iff : ∀ i u, d i ∣ A i * u + B i ↔ u ≡ sol i [MOD d i] := by
    intro i u
    have h1 : d i ∣ A i * u + B i ↔ ((A i * u + B i : ℕ) : ZMod (d i)) = 0 :=
      (ZMod.natCast_eq_zero_iff (A i * u + B i) (d i)).symm
    have h2 : u ≡ sol i [MOD d i] ↔ (u : ZMod (d i)) = (sol i : ZMod (d i)) :=
      (ZMod.natCast_eq_natCast_iff u (sol i) (d i)).symm
    rw [h1, h2]
    let unitA : (ZMod (d i))ˣ := ZMod.unitOfCoprime (A i) (hcopA i).symm
    have hunitA : (unitA : ZMod (d i)) = (A i : ZMod (d i)) := ZMod.coe_unitOfCoprime _ _
    have hsol_cast : (sol i : ZMod (d i)) = ((unitA⁻¹ : (ZMod (d i))ˣ) : ZMod (d i)) * (-(B i : ZMod (d i))) :=
      ZMod.natCast_zmod_val _
    rw [hsol_cast, Nat.cast_add, Nat.cast_mul, ← hunitA]
    constructor
    · intro h
      have h' : (unitA : ZMod (d i)) * (u : ZMod (d i)) = -(B i : ZMod (d i)) :=
        eq_neg_of_add_eq_zero_left h
      calc (u : ZMod (d i))
          = ((unitA⁻¹ : (ZMod (d i))ˣ) : ZMod (d i)) * ((unitA : ZMod (d i)) * (u : ZMod (d i))) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((unitA⁻¹ : (ZMod (d i))ˣ) : ZMod (d i)) * -(B i : ZMod (d i)) := by rw [h']
    · intro h
      rw [h, ← mul_assoc, Units.mul_inv, one_mul, neg_add_cancel]
  have hdne : ∀ i ∈ (Finset.univ : Finset (Fin m)), d i ≠ 0 := fun i _ => by have := hd i; omega
  have hpw' : Set.Pairwise ((Finset.univ : Finset (Fin m)) : Set (Fin m)) (Function.onFun Nat.Coprime d) :=
    fun i _ j _ hij => hpw hij
  let crt := Nat.chineseRemainderOfFinset sol d Finset.univ hdne hpw'
  refine ⟨crt.val, Nat.chineseRemainderOfFinset_lt_prod sol d hdne hpw', ?_⟩
  intro u
  constructor
  · intro hdvd
    have hpwZ : Set.Pairwise ((Finset.univ : Finset (Fin m)) : Set (Fin m))
        (Function.onFun IsCoprime (fun i => (d i : ℤ))) :=
      fun i _ j _ hij => Nat.isCoprime_iff_coprime.mpr (hpw hij)
    have hmodZ : ∀ i ∈ (Finset.univ : Finset (Fin m)), (d i : ℤ) ∣ (u : ℤ) - (crt.val : ℤ) := by
      intro i _
      have hu : u ≡ sol i [MOD d i] := (hsol_iff i u).mp (hdvd i)
      have hc : crt.val ≡ sol i [MOD d i] := crt.property i (Finset.mem_univ i)
      have huc : u ≡ crt.val [MOD d i] := hu.trans hc.symm
      exact Int.modEq_iff_dvd.mp ((Int.natCast_modEq_iff.mpr huc).symm)
    have hint : ((∏ i : Fin m, d i : ℕ) : ℤ) ∣ (u : ℤ) - (crt.val : ℤ) := by
      rw [Nat.cast_prod]
      exact Finset.prod_dvd_of_coprime hpwZ hmodZ
    exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hint).symm)
  · intro hmod i
    have hd_dvd : d i ∣ ∏ j : Fin m, d j := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    have hu : u ≡ crt.val [MOD d i] := hmod.of_dvd hd_dvd
    exact (hsol_iff i u).mpr (hu.trans (crt.property i (Finset.mem_univ i)))

private theorem crt_expansion_error {r z X R : ℕ} (A B : Fin (r + 2) → ℕ)
    (hR : 1 ≤ R) (hB : ∀ i, 2 ≤ B i)
    (hAp : ∀ i p, p.Prime → (p ∣ A i ↔ p ≤ z))
    (hAB : ∀ i, Nat.Coprime (A i) (B i))
    (hpw_u : ∀ i j, i ≠ j → ∀ u : ℕ, Nat.Coprime (A i * u + B i) (A j * u + B j)) :
    |∑ u ∈ Finset.range X, ∏ i : Fin (r + 2), truncVM R (A i * u + B i) -
     (X : ℝ) * gySum r z R| ≤ ((R : ℝ) * Real.log (R : ℝ)) ^ (r + 2) := by
  classical
  let box := Fintype.piFinset (fun _ : Fin (r + 2) => Finset.Icc 1 R)
  let good : (Fin (r + 2) → ℕ) → Prop :=
    fun d => (∀ i, Nat.Coprime (d i) (primorial z)) ∧
      ∀ i j : Fin (r + 2), i ≠ j → Nat.Coprime (d i) (d j)
  let w : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) * Real.log ((R : ℝ) / (d : ℝ))
  have htrunc : ∀ u i, truncVM R (A i * u + B i) =
      ∑ d ∈ Finset.Icc 1 R, if d ∣ A i * u + B i then w d else 0 := by
    intro u i
    unfold truncVM
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    have hpos : A i * u + B i ≠ 0 := by have := hB i; omega
    constructor
    · rintro ⟨⟨hdvd, _⟩, hle⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), hle⟩, hdvd⟩
    · rintro ⟨⟨_, hle⟩, hdvd⟩
      exact ⟨⟨hdvd, hpos⟩, hle⟩
  have hexpand :
      ∑ u ∈ Finset.range X, ∏ i : Fin (r + 2), truncVM R (A i * u + B i) =
      ∑ d ∈ box, (∏ i : Fin (r + 2), w (d i)) *
        (((Finset.range X).filter (fun u => ∀ i, d i ∣ A i * u + B i)).card : ℝ) := by
    calc ∑ u ∈ Finset.range X, ∏ i : Fin (r + 2), truncVM R (A i * u + B i)
        = ∑ u ∈ Finset.range X, ∏ i : Fin (r + 2),
            ∑ d ∈ Finset.Icc 1 R, if d ∣ A i * u + B i then w d else 0 := by
              refine Finset.sum_congr rfl (fun u _ => Finset.prod_congr rfl (fun i _ => htrunc u i))
      _ = ∑ u ∈ Finset.range X, ∑ d ∈ box,
            ∏ i : Fin (r + 2), if d i ∣ A i * u + B i then w (d i) else 0 := by
              refine Finset.sum_congr rfl (fun u _ => ?_)
              exact Finset.prod_univ_sum (fun _ : Fin (r + 2) => Finset.Icc 1 R)
                (fun i d => if d ∣ A i * u + B i then w d else 0)
      _ = ∑ d ∈ box, ∑ u ∈ Finset.range X,
            ∏ i : Fin (r + 2), if d i ∣ A i * u + B i then w (d i) else 0 := Finset.sum_comm
      _ = ∑ d ∈ box, (∏ i : Fin (r + 2), w (d i)) *
            (((Finset.range X).filter (fun u => ∀ i, d i ∣ A i * u + B i)).card : ℝ) := by
              refine Finset.sum_congr rfl (fun d _ => ?_)
              have hterm : ∀ u, (∏ i : Fin (r + 2), if d i ∣ A i * u + B i then w (d i) else 0) =
                  if (∀ i, d i ∣ A i * u + B i) then ∏ i : Fin (r + 2), w (d i) else 0 := by
                intro u
                by_cases hall : ∀ i, d i ∣ A i * u + B i
                · rw [if_pos hall]
                  exact Finset.prod_congr rfl (fun i _ => if_pos (hall i))
                · rw [if_neg hall]
                  push Not at hall
                  obtain ⟨i₀, hi₀⟩ := hall
                  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
              simp_rw [hterm]
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
                mul_comm]
  have hbad_zero : ∀ d ∈ box, ¬ good d →
      ((Finset.range X).filter (fun u => ∀ i, d i ∣ A i * u + B i)).card = 0 := by
    intro d _ hng
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ hall
    apply hng
    constructor
    · intro i
      by_contra hnc
      have hne : Nat.gcd (d i) (primorial z) ≠ 1 := fun h => hnc h
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hpd : p ∣ d i := hpdvd.trans (Nat.gcd_dvd_left _ _)
      have hpW : p ∣ primorial z := hpdvd.trans (Nat.gcd_dvd_right _ _)
      have hpA : p ∣ A i := (hAp i p hp).mpr ((prime_dvd_primorial_iff hp).mp hpW)
      have hpL : p ∣ A i * u + B i := hpd.trans (hall i)
      have hpB : p ∣ B i := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpA u)).mp hpL
      exact hp.not_dvd_one ((hAB i).gcd_eq_one ▸ Nat.dvd_gcd hpA hpB)
    · intro i j hij
      by_contra hnc
      have hne : Nat.gcd (d i) (d j) ≠ 1 := fun h => hnc h
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hpi : p ∣ A i * u + B i := (hpdvd.trans (Nat.gcd_dvd_left _ _)).trans (hall i)
      have hpj : p ∣ A j * u + B j := (hpdvd.trans (Nat.gcd_dvd_right _ _)).trans (hall j)
      exact hp.not_dvd_one ((hpw_u i j hij u).gcd_eq_one ▸ Nat.dvd_gcd hpi hpj)
  have hcopA_of_good : ∀ d, good d → ∀ i, Nat.Coprime (d i) (A i) := by
    intro d hg i
    by_contra hnc
    have hne : Nat.gcd (d i) (A i) ≠ 1 := fun h => hnc h
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpd : p ∣ d i := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpA : p ∣ A i := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpW : p ∣ primorial z := (prime_dvd_primorial_iff hp).mpr ((hAp i p hp).mp hpA)
    exact hp.not_dvd_one ((hg.1 i).gcd_eq_one ▸ Nat.dvd_gcd hpd hpW)
  have hgy : (X : ℝ) * gySum r z R =
      ∑ d ∈ box.filter good, (∏ i : Fin (r + 2), w (d i)) * ((X : ℝ) / ((∏ i : Fin (r + 2), d i : ℕ) : ℝ)) := by
    unfold gySum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have hprod :
        ∏ i : Fin (r + 2), (ArithmeticFunction.moebius (d i) : ℝ) / (d i : ℝ) * Real.log ((R : ℝ) / (d i : ℝ)) =
        (∏ i : Fin (r + 2), w (d i)) / ((∏ i : Fin (r + 2), d i : ℕ) : ℝ) := by
      rw [Nat.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      dsimp only [w]
      ring
    rw [hprod]
    ring
  have hsum_restrict :
      ∑ d ∈ box, (∏ i : Fin (r + 2), w (d i)) *
        (((Finset.range X).filter (fun u => ∀ i, d i ∣ A i * u + B i)).card : ℝ) =
      ∑ d ∈ box.filter good, (∏ i : Fin (r + 2), w (d i)) *
        (((Finset.range X).filter (fun u => ∀ i, d i ∣ A i * u + B i)).card : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun d hd hnd => ?_)
    have hng : ¬ good d := fun hg => hnd (Finset.mem_filter.mpr ⟨hd, hg⟩)
    rw [hbad_zero d hd hng]
    simp
  rw [hexpand, hsum_restrict, hgy, ← Finset.sum_sub_distrib]
  have hle_sum :
      |∑ d ∈ box.filter good,
          ((∏ i : Fin (r + 2), w (d i)) *
            (((Finset.range X).filter (fun u => ∀ i, d i ∣ A i * u + B i)).card : ℝ) -
           (∏ i : Fin (r + 2), w (d i)) *
            ((X : ℝ) / ((∏ i : Fin (r + 2), d i : ℕ) : ℝ)))| ≤
      ∑ d ∈ box.filter good, (Real.log (R : ℝ)) ^ (r + 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum (fun d hd => ?_)
    obtain ⟨hdbox, hgd⟩ := Finset.mem_filter.mp hd
    have hdi : ∀ i, 1 ≤ d i ∧ d i ≤ R := fun i =>
      Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hdbox) i)
    have hDpos : 1 ≤ ∏ i : Fin (r + 2), d i :=
      Finset.one_le_prod' (fun i _ => (hdi i).1)
    obtain ⟨u₀, hu₀, hiff⟩ :=
      exists_crt_residue A B d (fun i => (hdi i).1) (hcopA_of_good d hgd) hgd.2
    have hfilter_eq :
        (Finset.range X).filter (fun u => ∀ i, d i ∣ A i * u + B i) =
        (Finset.range X).filter (fun u => u ≡ u₀ [MOD ∏ i : Fin (r + 2), d i]) :=
      Finset.filter_congr (fun u _ => hiff u)
    rw [← mul_sub, abs_mul, hfilter_eq]
    have hdiff : |(((Finset.range X).filter (fun u => u ≡ u₀ [MOD ∏ i : Fin (r + 2), d i])).card : ℝ) -
        (X : ℝ) / ((∏ i : Fin (r + 2), d i : ℕ) : ℝ)| ≤ 1 :=
      card_range_modEq_approx X (∏ i : Fin (r + 2), d i) u₀ hDpos hu₀
    have hw_bound : |∏ i : Fin (r + 2), w (d i)| ≤ (Real.log (R : ℝ)) ^ (r + 2) := by
      rw [Finset.abs_prod]
      have hlogR_nonneg : 0 ≤ Real.log (R : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hR)
      calc ∏ i : Fin (r + 2), |w (d i)|
          ≤ ∏ _i : Fin (r + 2), Real.log (R : ℝ) := by
            refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => ?_)
            dsimp only [w]
            rw [abs_mul]
            have hmu : |(ArithmeticFunction.moebius (d i) : ℝ)| ≤ 1 := by
              have h1 : |ArithmeticFunction.moebius (d i)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
              exact_mod_cast h1
            have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
            have hdipos : (0 : ℝ) < (d i : ℝ) := by exact_mod_cast (by have := (hdi i).1; omega : 0 < d i)
            have hdi1 : (1 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast (hdi i).1
            have hdiR : (d i : ℝ) ≤ (R : ℝ) := by exact_mod_cast (hdi i).2
            have hdiv_ge : (1 : ℝ) ≤ (R : ℝ) / (d i : ℝ) :=
              (one_le_div hdipos).mpr hdiR
            have hdiv_le : (R : ℝ) / (d i : ℝ) ≤ (R : ℝ) :=
              div_le_self (le_of_lt hRpos) hdi1
            have hlog_nn : 0 ≤ Real.log ((R : ℝ) / (d i : ℝ)) := Real.log_nonneg hdiv_ge
            have hlog_le : Real.log ((R : ℝ) / (d i : ℝ)) ≤ Real.log (R : ℝ) :=
              Real.log_le_log (div_pos hRpos hdipos) hdiv_le
            rw [abs_of_nonneg hlog_nn]
            calc |(ArithmeticFunction.moebius (d i) : ℝ)| * Real.log ((R : ℝ) / (d i : ℝ))
                ≤ 1 * Real.log (R : ℝ) :=
                  mul_le_mul hmu hlog_le hlog_nn zero_le_one
              _ = Real.log (R : ℝ) := one_mul _
        _ = (Real.log (R : ℝ)) ^ (r + 2) := by simp
    calc |∏ i : Fin (r + 2), w (d i)| *
          |(((Finset.range X).filter (fun u => u ≡ u₀ [MOD ∏ i : Fin (r + 2), d i])).card : ℝ) -
            (X : ℝ) / ((∏ i : Fin (r + 2), d i : ℕ) : ℝ)|
        ≤ (Real.log (R : ℝ)) ^ (r + 2) * 1 :=
          mul_le_mul hw_bound hdiff (abs_nonneg _) (by positivity)
      _ = (Real.log (R : ℝ)) ^ (r + 2) := mul_one _
  refine hle_sum.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (box.filter good).card ≤ R ^ (r + 2) := by
    calc (box.filter good).card
        ≤ box.card := Finset.card_filter_le _ _
      _ = ∏ _i : Fin (r + 2), (Finset.Icc 1 R).card := Fintype.card_piFinset _
      _ = R ^ (r + 2) := by simp
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
  calc ((box.filter good).card : ℝ) * (Real.log (R : ℝ)) ^ (r + 2)
      ≤ ((R ^ (r + 2) : ℕ) : ℝ) * (Real.log (R : ℝ)) ^ (r + 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlogR_nn _)
        exact_mod_cast hcard_le
    _ = ((R : ℝ) * Real.log (R : ℝ)) ^ (r + 2) := by
        rw [Nat.cast_pow, mul_pow]

/- Section 4: Prime-power error bound on von Mangoldt correlations -/

private theorem vonMangoldt_prod_bound_of_no_all_prime {r X : ℕ} (A B : Fin (r + 2) → ℕ)
    (hA : ∀ i, 1 ≤ A i) (hB : ∀ i, 2 ≤ B i)
    (hno : ∀ u < X, ¬ ∀ i, (A i * u + B i).Prime) :
    let M := (Finset.univ.sup A) * X + (Finset.univ.sup B) + 2
    ∑ u ∈ Finset.range X, ∏ i : Fin (r + 2), ArithmeticFunction.vonMangoldt (A i * u + B i) ≤
      ((r + 2 : ℕ) : ℝ) * ((Nat.sqrt M + 1 : ℕ) : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) *
        (Real.log (M : ℝ)) ^ (r + 2) := by
  classical
  dsimp only
  set M := (Finset.univ.sup A) * X + (Finset.univ.sup B) + 2
  have hM2 : 2 ≤ M := by omega
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  let bad : Finset ℕ := (Finset.range X).filter
    (fun u => ∃ i : Fin (r + 2), IsPrimePow (A i * u + B i) ∧ ¬ (A i * u + B i).Prime)
  have hsum_eq :
      ∑ u ∈ Finset.range X, ∏ i : Fin (r + 2), ArithmeticFunction.vonMangoldt (A i * u + B i) =
      ∑ u ∈ bad, ∏ i : Fin (r + 2), ArithmeticFunction.vonMangoldt (A i * u + B i) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun u hu hnb => ?_)
    have huX : u < X := Finset.mem_range.mp hu
    have hnotall := hno u huX
    push Not at hnotall
    obtain ⟨i₀, hi₀⟩ := hnotall
    have hnotpp : ¬ IsPrimePow (A i₀ * u + B i₀) := fun hpp =>
      hnb (Finset.mem_filter.mpr ⟨hu, i₀, hpp, hi₀⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp)
  have hterm_le : ∀ u ∈ bad,
      ∏ i : Fin (r + 2), ArithmeticFunction.vonMangoldt (A i * u + B i) ≤
        (Real.log (M : ℝ)) ^ (r + 2) := by
    intro u hu
    have huX : u < X := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    calc ∏ i : Fin (r + 2), ArithmeticFunction.vonMangoldt (A i * u + B i)
        ≤ ∏ _i : Fin (r + 2), Real.log (M : ℝ) := by
          refine Finset.prod_le_prod (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) (fun i _ => ?_)
          refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
          have hpos : 0 < A i * u + B i := by have := hB i; omega
          have hleM : A i * u + B i ≤ M := by
            have h1 : A i ≤ Finset.univ.sup A := Finset.le_sup (Finset.mem_univ i)
            have h2 : B i ≤ Finset.univ.sup B := Finset.le_sup (Finset.mem_univ i)
            have h3 : A i * u ≤ (Finset.univ.sup A) * X := Nat.mul_le_mul h1 (le_of_lt huX)
            omega
          exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hleM)
      _ = (Real.log (M : ℝ)) ^ (r + 2) := by simp
  have hbad_card : bad.card ≤ (r + 2) * (Nat.sqrt M + 1) * (Nat.log 2 M + 1) := by
    let PP : Finset ℕ :=
      ((Finset.range (Nat.sqrt M + 1)) ×ˢ (Finset.range (Nat.log 2 M + 1))).image
        (fun pk => pk.1 ^ pk.2)
    have hPP_card : PP.card ≤ (Nat.sqrt M + 1) * (Nat.log 2 M + 1) := by
      calc PP.card
          ≤ ((Finset.range (Nat.sqrt M + 1)) ×ˢ (Finset.range (Nat.log 2 M + 1))).card :=
            Finset.card_image_le
        _ = (Nat.sqrt M + 1) * (Nat.log 2 M + 1) := by simp
    have hsub : bad ⊆ Finset.univ.biUnion (fun i : Fin (r + 2) =>
        (Finset.range X).filter (fun u => IsPrimePow (A i * u + B i) ∧ ¬ (A i * u + B i).Prime)) := by
      intro u hu
      obtain ⟨huX, i, hi⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨huX, hi⟩⟩
    have hper_i : ∀ i : Fin (r + 2),
        ((Finset.range X).filter (fun u => IsPrimePow (A i * u + B i) ∧ ¬ (A i * u + B i).Prime)).card ≤
          PP.card := by
      intro i
      refine Finset.card_le_card_of_injOn (fun u => A i * u + B i) ?_ ?_
      · intro u hu
        obtain ⟨huX, hpp, hnp⟩ := Finset.mem_filter.mp hu
        rw [Finset.mem_range] at huX
        obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff _).mp hpp
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk1 : k = 1 := by omega
          subst hk1
          simp only [pow_one] at hpk
          exact hnp (hpk ▸ hp)
        have hleM : A i * u + B i ≤ M := by
          have h1 : A i ≤ Finset.univ.sup A := Finset.le_sup (Finset.mem_univ i)
          have h2 : B i ≤ Finset.univ.sup B := Finset.le_sup (Finset.mem_univ i)
          have h3 : A i * u ≤ (Finset.univ.sup A) * X := Nat.mul_le_mul h1 (le_of_lt huX)
          omega
        have hp_le : p ≤ Nat.sqrt M := by
          rw [Nat.le_sqrt]
          calc p * p = p ^ 2 := (pow_two p).symm
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
            _ = A i * u + B i := hpk
            _ ≤ M := hleM
        have hk_le : k ≤ Nat.log 2 M := by
          refine Nat.le_log_of_pow_le (by norm_num) ?_
          calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
            _ = A i * u + B i := hpk
            _ ≤ M := hleM
        exact Finset.mem_image.mpr ⟨(p, k),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
          hpk⟩
      · intro u₁ _ u₂ _ heq
        dsimp only at heq
        have h1 : A i * u₁ = A i * u₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left (hA i) h1
    calc bad.card
        ≤ (Finset.univ.biUnion (fun i : Fin (r + 2) =>
            (Finset.range X).filter (fun u => IsPrimePow (A i * u + B i) ∧ ¬ (A i * u + B i).Prime))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i : Fin (r + 2),
            ((Finset.range X).filter (fun u => IsPrimePow (A i * u + B i) ∧ ¬ (A i * u + B i).Prime)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin (r + 2), PP.card := Finset.sum_le_sum (fun i _ => hper_i i)
      _ = (r + 2) * PP.card := by simp
      _ ≤ (r + 2) * ((Nat.sqrt M + 1) * (Nat.log 2 M + 1)) := Nat.mul_le_mul_left _ hPP_card
      _ = (r + 2) * (Nat.sqrt M + 1) * (Nat.log 2 M + 1) := by ring
  rw [hsum_eq]
  calc ∑ u ∈ bad, ∏ i : Fin (r + 2), ArithmeticFunction.vonMangoldt (A i * u + B i)
      ≤ ∑ _u ∈ bad, (Real.log (M : ℝ)) ^ (r + 2) := Finset.sum_le_sum hterm_le
    _ = (bad.card : ℝ) * (Real.log (M : ℝ)) ^ (r + 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((r + 2) * (Nat.sqrt M + 1) * (Nat.log 2 M + 1) : ℕ) : ℝ) * (Real.log (M : ℝ)) ^ (r + 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlogM_nn _)
        exact_mod_cast hbad_card
    _ = ((r + 2 : ℕ) : ℝ) * ((Nat.sqrt M + 1 : ℕ) : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) *
          (Real.log (M : ℝ)) ^ (r + 2) := by push_cast; ring

/- Section 5: Elementary asymptotic bounds -/

private theorem tendsto_R_atTop (r : ℕ) :
    Tendsto (fun X : ℕ => Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (r + 2) : ℝ)))) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  refine ⟨K ^ (3 * (r + 2)), fun X hX => ?_⟩
  rw [Nat.le_floor_iff (by positivity)]
  have h1 : ((K : ℝ) ^ (3 * (r + 2))) ≤ (X : ℝ) := by exact_mod_cast hX
  have h2 : ((K : ℝ) ^ (3 * (r + 2))) ^ ((1 : ℝ) / (3 * (r + 2) : ℝ)) ≤
      (X : ℝ) ^ ((1 : ℝ) / (3 * (r + 2) : ℝ)) :=
    Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h3 : ((K : ℝ) ^ (3 * (r + 2))) ^ ((1 : ℝ) / (3 * (r + 2) : ℝ)) = (K : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hne : ((3 * (r + 2) : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul : ((3 * (r + 2) : ℕ) : ℝ) * ((1 : ℝ) / (3 * (r + 2) : ℝ)) = 1 := by
      push_cast
      field_simp
    rw [hmul, Real.rpow_one]
  linarith

private theorem eventually_log_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ ε := by
  have hlo := (isLittleO_log_rpow_atTop hε).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hlo, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hnn : 0 ≤ x ^ ε := by positivity
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg hnn, one_mul] at hx
  exact hx

private theorem eventually_crt_err_le (r : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      let R := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (r + 2) : ℝ)))
      1 ≤ R ∧ ((R : ℝ) * Real.log (R : ℝ)) ^ (r + 2) ≤ (1 / 16 : ℝ) * (X : ℝ) := by
  have hlog := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_le_rpow ((1 : ℝ) / (3 * (r + 2) : ℝ)) (by positivity))
  have hR1 := (tendsto_R_atTop r).eventually (eventually_ge_atTop 1)
  filter_upwards [hlog, hR1, eventually_ge_atTop 4096] with X hlogX hR1X hX4096
  dsimp only
  refine ⟨hR1X, ?_⟩
  set R := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (r + 2) : ℝ)))
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hR_le_rpow : (R : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / (3 * (r + 2) : ℝ)) :=
    Nat.floor_le (by positivity)
  have hR_le_X : (R : ℝ) ≤ (X : ℝ) := by
    refine hR_le_rpow.trans ?_
    calc (X : ℝ) ^ ((1 : ℝ) / (3 * (r + 2) : ℝ)) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by
            rw [div_le_one (by positivity)]
            have : (1 : ℝ) ≤ 3 * ((r : ℝ) + 2) := by linarith
            simpa using this)
      _ = (X : ℝ) := Real.rpow_one _
  have hlogR_le : Real.log (R : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) hR_le_X
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR1X)
  have hprod_le : (R : ℝ) * Real.log (R : ℝ) ≤
      (X : ℝ) ^ ((1 : ℝ) / (3 * (r + 2) : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / (3 * (r + 2) : ℝ)) :=
    mul_le_mul hR_le_rpow (hlogR_le.trans hlogX) hlogR_nn (by positivity)
  have hpow : ((R : ℝ) * Real.log (R : ℝ)) ^ (r + 2) ≤ (X : ℝ) ^ ((2 : ℝ) / 3) := by
    calc ((R : ℝ) * Real.log (R : ℝ)) ^ (r + 2)
        ≤ ((X : ℝ) ^ ((1 : ℝ) / (3 * (r + 2) : ℝ)) *
            (X : ℝ) ^ ((1 : ℝ) / (3 * (r + 2) : ℝ))) ^ (r + 2) :=
          pow_le_pow_left₀ (by positivity) hprod_le _
      _ = ((X : ℝ) ^ ((2 : ℝ) / (3 * (r + 2) : ℝ))) ^ (r + 2) := by
          rw [← Real.rpow_add hXpos]
          congr 2
          ring
      _ = (X : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1
          push_cast
          field_simp
  have h16 : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := by
    have h4096 : (16 : ℝ) ^ (3 : ℕ) ≤ (X : ℝ) := by
      norm_num
      exact_mod_cast hX4096
    have h := Real.rpow_le_rpow (by positivity) h4096 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have h16eq : ((16 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hXsplit : (X : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) = (X : ℝ) := by
    rw [← Real.rpow_add hXpos]
    norm_num
  have h16mul : (X : ℝ) ^ ((2 : ℝ) / 3) * 16 ≤ (X : ℝ) := by
    calc (X : ℝ) ^ ((2 : ℝ) / 3) * 16
        ≤ (X : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left h16 (by positivity)
      _ = (X : ℝ) := hXsplit
  linarith

private theorem eventually_prime_pow_err_lt (r C₁ C₂ : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      let M := C₁ * X + C₂ + 2
      ((r + 2 : ℕ) : ℝ) * ((Nat.sqrt M + 1 : ℕ) : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) *
        (Real.log (M : ℝ)) ^ (r + 2) < (3 / 16 : ℝ) * (X : ℝ) := by
  let K : ℕ := 6 * (r + 2) * (C₁ + 1)
  let X₀ : ℕ := max (C₂ + 2) (max 10 ((16 * K) ^ 4 + 1))
  have hlog := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_le_rpow ((1 : ℝ) / (4 * (r + 3) : ℝ)) (by positivity))
  have hYlog : ∀ᶠ X : ℕ in atTop,
      Real.log (((C₁ + 1) * X : ℕ) : ℝ) ≤ (((C₁ + 1) * X : ℕ) : ℝ) ^ ((1 : ℝ) / (4 * (r + 3) : ℝ)) := by
    have hYt : Tendsto (fun X : ℕ => (C₁ + 1) * X) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨b, fun X hX => by nlinarith⟩
    exact hYt.eventually hlog
  filter_upwards [hYlog, eventually_ge_atTop X₀] with X hlogY hX
  dsimp only
  set M := C₁ * X + C₂ + 2
  set Y := (C₁ + 1) * X
  have hXgeC : C₂ + 2 ≤ X := (le_max_left _ _).trans hX
  have hXge10 : 10 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXgeK : (16 * K) ^ 4 + 1 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hMleY : M ≤ Y := by
    dsimp only [M, Y]
    nlinarith
  have hYge10 : 10 ≤ Y := by
    dsimp only [Y]
    nlinarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  have hlogY_ge1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by
    have he : Real.exp 1 ≤ (Y : ℝ) := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (3 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 3 ≤ Y)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Y : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log (Y : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hMleY)
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hsqrt_le : ((Nat.sqrt M + 1 : ℕ) : ℝ) ≤ 2 * (Y : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : (Nat.sqrt M : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : (Nat.sqrt M : ℝ) ^ 2 ≤ (Y : ℝ) := by
        have : Nat.sqrt M * Nat.sqrt M ≤ M := Nat.sqrt_le M
        have : Nat.sqrt M ^ 2 ≤ Y := by nlinarith
        exact_mod_cast this
      exact Real.le_sqrt_of_sq_le hsq
    have h2 : (1 : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hY1 (by norm_num)
    push_cast
    linarith
  have hlog2_le : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 3 * Real.log (Y : ℝ) := by
    have h2pow : (2 : ℝ) ^ (Nat.log 2 M) ≤ (Y : ℝ) := by
      have : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
      exact_mod_cast (this.trans hMleY)
    have hlog2_ineq : (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log (Y : ℝ) := by
      have := Real.log_le_log (by positivity) h2pow
      rwa [Real.log_pow] at this
    have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : (Nat.log 2 M : ℝ) ≤ 2 * Real.log (Y : ℝ) := by nlinarith
    push_cast
    linarith
  have hLHS_le :
      ((r + 2 : ℕ) : ℝ) * ((Nat.sqrt M + 1 : ℕ) : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) *
        (Real.log (M : ℝ)) ^ (r + 2) ≤
      6 * ((r + 2 : ℕ) : ℝ) * (Y : ℝ) ^ ((3 : ℝ) / 4) := by
    have hpow_log : (Real.log (Y : ℝ)) ^ (r + 3) ≤ (Y : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (Real.log (Y : ℝ)) ^ (r + 3)
          ≤ ((Y : ℝ) ^ ((1 : ℝ) / (4 * (r + 3) : ℝ))) ^ (r + 3) :=
            pow_le_pow_left₀ (by linarith) hlogY _
        _ = (Y : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1
            push_cast
            field_simp
    have hlogM_pow : (Real.log (M : ℝ)) ^ (r + 2) ≤ (Real.log (Y : ℝ)) ^ (r + 2) :=
      pow_le_pow_left₀ hlogM_nn hlogM_le _
    calc ((r + 2 : ℕ) : ℝ) * ((Nat.sqrt M + 1 : ℕ) : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) *
          (Real.log (M : ℝ)) ^ (r + 2)
        ≤ ((r + 2 : ℕ) : ℝ) * (2 * (Y : ℝ) ^ ((1 : ℝ) / 2)) * (3 * Real.log (Y : ℝ)) *
            (Real.log (Y : ℝ)) ^ (r + 2) := by
          refine mul_le_mul ?_ hlogM_pow (by positivity) (by positivity)
          refine mul_le_mul ?_ hlog2_le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = 6 * ((r + 2 : ℕ) : ℝ) * (Y : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (Y : ℝ)) ^ (r + 3) := by
          rw [pow_succ']
          ring
      _ ≤ 6 * ((r + 2 : ℕ) : ℝ) * (Y : ℝ) ^ ((1 : ℝ) / 2) * (Y : ℝ) ^ ((1 : ℝ) / 4) := by
          exact mul_le_mul_of_nonneg_left hpow_log (by positivity)
      _ = 6 * ((r + 2 : ℕ) : ℝ) * (Y : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [mul_assoc, ← Real.rpow_add hYpos]
          norm_num
  have hY34 : (Y : ℝ) ^ ((3 : ℝ) / 4) ≤ ((C₁ + 1 : ℕ) : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
    have hYcast : (Y : ℝ) = ((C₁ + 1 : ℕ) : ℝ) * (X : ℝ) := by
      dsimp only [Y]
      push_cast
      ring
    rw [hYcast, Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ((C₁ + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ ((C₁ + 1 : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ C₁ + 1)) (by norm_num)
      _ = ((C₁ + 1 : ℕ) : ℝ) := Real.rpow_one _
  have hKlt : (16 * (K : ℝ)) < (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have hlt : ((16 * K : ℝ) ^ (4 : ℕ)) < (X : ℝ) := by
      have : (16 * K) ^ 4 < X := by omega
      exact_mod_cast this
    have h1 := Real.rpow_lt_rpow (by positivity) hlt (show (0 : ℝ) < 1 / 4 by norm_num)
    have h2 : ((16 * K : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 16 * (K : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX34pos : (0 : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hXpos _
  have hXsplit : (X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) := by
    rw [← Real.rpow_add hXpos]
    norm_num
  have hKcast : (K : ℝ) = 6 * ((r + 2 : ℕ) : ℝ) * ((C₁ + 1 : ℕ) : ℝ) := by
    dsimp only [K]
    push_cast
    ring
  have hfinal : (K : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) < (1 / 16 : ℝ) * (X : ℝ) := by
    have h1 : (X : ℝ) ^ ((3 : ℝ) / 4) * (16 * (K : ℝ)) <
        (X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
      mul_lt_mul_of_pos_left hKlt hX34pos
    rw [hXsplit] at h1
    linarith
  have hstep : 6 * ((r + 2 : ℕ) : ℝ) * (Y : ℝ) ^ ((3 : ℝ) / 4) ≤ (K : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [hKcast]
    calc 6 * ((r + 2 : ℕ) : ℝ) * (Y : ℝ) ^ ((3 : ℝ) / 4)
        ≤ 6 * ((r + 2 : ℕ) : ℝ) * (((C₁ + 1 : ℕ) : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hY34 (by positivity)
      _ = 6 * ((r + 2 : ℕ) : ℝ) * ((C₁ + 1 : ℕ) : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) := by ring
  linarith

/- Section 6: Hypotheses and final assembly -/

/-- Goldston-Yildirim lower bound for the W-sieved `(r + 2)`-fold truncated Mobius divisor sum:
for `z ≥ 4 * (r + 2)^2` and primorial `W = ∏_{p ≤ z} p`, the pairwise-coprime truncated divisor
sum `∑ d, ∏ i, (μ(d i) / d i) * log(R / d i)` (over `1 ≤ d i ≤ R` coprime to `W`) is eventually
at least `1 / 2` (its exact limit is `(W / φ(W))^(r+2) * ∏_{p > z} (1 - (r+2)/p)(1 - 1/p)^{-(r+2)} ≥ 3 / 4`). -/
def H1 : Prop :=
  ∀ r z : ℕ, 4 * (r + 2) ^ 2 ≤ z →
    let W := ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, p
    ∀ᶠ R : ℕ in Filter.atTop,
      (1 / 2 : ℝ) ≤
        ∑ d ∈ (Fintype.piFinset (fun _ : Fin (r + 2) => Finset.Icc 1 R)).filter
          (fun d => (∀ i, Nat.Coprime (d i) W) ∧
            ∀ i j : Fin (r + 2), i ≠ j → Nat.Coprime (d i) (d j)),
          ∏ i : Fin (r + 2),
            (ArithmeticFunction.moebius (d i) : ℝ) / (d i : ℝ) * Real.log ((R : ℝ) / (d i : ℝ))

/-- Bombieri-Vinogradov single-prime replacement error at level `theta = 1 / 3 < 1 / 2`:
for any W-tricked pairwise-coprime `(r + 2)`-tuple `A i * u + B i`, replacing the 0-th truncated
factor `Lambda_R` by the von Mangoldt function `Lambda` changes the correlation sum by at most
`(1 / 8) * X` eventually at scale `R = floor(X^(1 / (3 * (r + 2))))`. -/
def H2 : Prop :=
  ∀ (r z : ℕ) (A B : Fin (r + 2) → ℕ), 4 * (r + 2) ^ 2 ≤ z →
    (∀ i, 1 ≤ A i) → (∀ i, 2 ≤ B i) →
    (∀ i p, p.Prime → (p ∣ A i ↔ p ≤ z)) →
    (∀ i, Nat.Coprime (A i) (B i)) →
    (∀ i j, i ≠ j → ∀ u : ℕ, Nat.Coprime (A i * u + B i) (A j * u + B j)) →
    ∀ᶠ X : ℕ in Filter.atTop,
      let R := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (r + 2) : ℝ)))
      |∑ u ∈ Finset.range X,
          ArithmeticFunction.vonMangoldt (A 0 * u + B 0) *
            ∏ i : Fin (r + 1),
              ∑ d ∈ (A i.succ * u + B i.succ).divisors.filter (· ≤ R),
                (ArithmeticFunction.moebius d : ℝ) * Real.log ((R : ℝ) / (d : ℝ)) -
       ∑ u ∈ Finset.range X,
          ∏ i : Fin (r + 2),
            ∑ d ∈ (A i * u + B i).divisors.filter (· ≤ R),
              (ArithmeticFunction.moebius d : ℝ) * Real.log ((R : ℝ) / (d : ℝ))|
        ≤ (1 / 8 : ℝ) * (X : ℝ)

/-- Higher prime-tuple correlation error (the open Hardy-Littlewood / parity-barrier core):
for any W-tricked pairwise-coprime `(r + 2)`-tuple `A i * u + B i`, replacing the remaining
`r + 1` truncated factors `Lambda_R` by `Lambda` in the presence of `Lambda(A 0 * u + B 0)`
changes the correlation sum by at most `(1 / 8) * X` for infinitely many `X` at scale
`R = floor(X^(1 / (3 * (r + 2))))`. -/
def H3 : Prop :=
  ∀ (r z : ℕ) (A B : Fin (r + 2) → ℕ), 4 * (r + 2) ^ 2 ≤ z →
    (∀ i, 1 ≤ A i) → (∀ i, 2 ≤ B i) →
    (∀ i p, p.Prime → (p ∣ A i ↔ p ≤ z)) →
    (∀ i, Nat.Coprime (A i) (B i)) →
    (∀ i j, i ≠ j → ∀ u : ℕ, Nat.Coprime (A i * u + B i) (A j * u + B j)) →
    ∃ᶠ X : ℕ in Filter.atTop,
      let R := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (r + 2) : ℝ)))
      |∑ u ∈ Finset.range X,
          ∏ i : Fin (r + 2), ArithmeticFunction.vonMangoldt (A i * u + B i) -
       ∑ u ∈ Finset.range X,
          ArithmeticFunction.vonMangoldt (A 0 * u + B 0) *
            ∏ i : Fin (r + 1),
              ∑ d ∈ (A i.succ * u + B i.succ).divisors.filter (· ≤ R),
                (ArithmeticFunction.moebius d : ℝ) * Real.log ((R : ℝ) / (d : ℝ))|
        ≤ (1 / 8 : ℝ) * (X : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2609_04980_R1.H1 := by
  intro hGY hBV hCorr r a b ha hadm
  obtain ⟨r', a', b', f, hinj, hsurj, hfab⟩ := deduplicate_forms a b
  have ha' : ∀ j, 1 ≤ a' j := by
    intro j
    obtain ⟨i, rfl⟩ := hsurj j
    rw [← (hfab i).1]
    exact ha i
  have hadm' : ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ j, ¬ p ∣ a' j * t + b' j := by
    intro p hp
    obtain ⟨t, ht⟩ := hadm p hp
    refine ⟨t, fun j => ?_⟩
    obtain ⟨i, rfl⟩ := hsurj j
    rw [← (hfab i).1, ← (hfab i).2]
    exact ht i
  have hset_eq : {t : ℕ | ∀ i, (a i * t + b i).Prime} =
      {t : ℕ | ∀ j, (a' j * t + b' j).Prime} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h j
      obtain ⟨i, rfl⟩ := hsurj j
      rw [← (hfab i).1, ← (hfab i).2]
      exact h i
    · intro h i
      rw [(hfab i).1, (hfab i).2]
      exact h (f i)
  rw [hset_eq]
  match r' with
  | 0 =>
    have heq0 : {t : ℕ | ∀ j : Fin 0, (a' j * t + b' j).Prime} = Set.univ := by
      ext t
      simp
    rw [heq0]
    exact Set.infinite_univ
  | 1 =>
    have hcop := coprime_of_local_admissible hadm' 0
    convert dirichlet_one (ha' 0) hcop using 1
    ext t
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => h 0, fun h j => by fin_cases j; exact h⟩
  | k + 2 =>
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨z, t₀, hz, ht₀N, hA, hB, hAp, hAB, hpw_u⟩ :=
      w_trick_construction a' b' ha' hinj hadm' (N + 1)
    let W := primorial z
    let A := fun i => a' i * W
    let B := fun i => a' i * t₀ + b' i
    have h1_ev : ∀ᶠ X : ℕ in atTop,
        (1 / 2 : ℝ) ≤ gySum k z (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (k + 2) : ℝ)))) :=
      (tendsto_R_atTop k).eventually (hGY k z hz)
    have hcrt_ev := eventually_crt_err_le k
    have h2_ev := hBV k z A B hz hA hB hAp hAB hpw_u
    have hpp_ev := eventually_prime_pow_err_lt k (Finset.univ.sup A) (Finset.univ.sup B)
    have h3_fr := hCorr k z A B hz hA hB hAp hAB hpw_u
    have hall_ev : ∀ᶠ X : ℕ in atTop,
        (1 / 2 : ℝ) ≤ gySum k z (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (k + 2) : ℝ)))) ∧
        (1 ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (k + 2) : ℝ))) ∧
          ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (k + 2) : ℝ))) : ℝ) *
            Real.log (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (k + 2) : ℝ))) : ℝ)) ^ (k + 2) ≤
            (1 / 16 : ℝ) * (X : ℝ)) ∧
        |∑ u ∈ Finset.range X,
            ArithmeticFunction.vonMangoldt (A 0 * u + B 0) *
              ∏ i : Fin (k + 1), truncVM (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (k + 2) : ℝ))))
                (A i.succ * u + B i.succ) -
         ∑ u ∈ Finset.range X,
            ∏ i : Fin (k + 2), truncVM (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (k + 2) : ℝ))))
              (A i * u + B i)| ≤ (1 / 8 : ℝ) * (X : ℝ) ∧
        ((k + 2 : ℕ) : ℝ) *
          ((Nat.sqrt ((Finset.univ.sup A) * X + (Finset.univ.sup B) + 2) + 1 : ℕ) : ℝ) *
          ((Nat.log 2 ((Finset.univ.sup A) * X + (Finset.univ.sup B) + 2) + 1 : ℕ) : ℝ) *
          (Real.log (((Finset.univ.sup A) * X + (Finset.univ.sup B) + 2 : ℕ) : ℝ)) ^ (k + 2) <
          (3 / 16 : ℝ) * (X : ℝ) := by
      filter_upwards [h1_ev, hcrt_ev, h2_ev, hpp_ev] with X h1 hcrt h2 hpp
      exact ⟨h1, hcrt, h2, hpp⟩
    have hboth : ∃ᶠ X : ℕ in atTop,
        ((1 / 2 : ℝ) ≤ gySum k z (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (k + 2) : ℝ)))) ∧
         (1 ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (k + 2) : ℝ))) ∧
           ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (k + 2) : ℝ))) : ℝ) *
             Real.log (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (k + 2) : ℝ))) : ℝ)) ^ (k + 2) ≤
             (1 / 16 : ℝ) * (X : ℝ)) ∧
         |∑ u ∈ Finset.range X,
             ArithmeticFunction.vonMangoldt (A 0 * u + B 0) *
               ∏ i : Fin (k + 1), truncVM (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (k + 2) : ℝ))))
                 (A i.succ * u + B i.succ) -
          ∑ u ∈ Finset.range X,
             ∏ i : Fin (k + 2), truncVM (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (k + 2) : ℝ))))
               (A i * u + B i)| ≤ (1 / 8 : ℝ) * (X : ℝ) ∧
         ((k + 2 : ℕ) : ℝ) *
           ((Nat.sqrt ((Finset.univ.sup A) * X + (Finset.univ.sup B) + 2) + 1 : ℕ) : ℝ) *
           ((Nat.log 2 ((Finset.univ.sup A) * X + (Finset.univ.sup B) + 2) + 1 : ℕ) : ℝ) *
           (Real.log (((Finset.univ.sup A) * X + (Finset.univ.sup B) + 2 : ℕ) : ℝ)) ^ (k + 2) <
           (3 / 16 : ℝ) * (X : ℝ)) ∧
        |∑ u ∈ Finset.range X,
            ∏ i : Fin (k + 2), ArithmeticFunction.vonMangoldt (A i * u + B i) -
         ∑ u ∈ Finset.range X,
            ArithmeticFunction.vonMangoldt (A 0 * u + B 0) *
              ∏ i : Fin (k + 1), truncVM (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (k + 2) : ℝ))))
                (A i.succ * u + B i.succ)| ≤ (1 / 8 : ℝ) * (X : ℝ) :=
      h3_fr.and_eventually hall_ev |>.mono (fun _ h => ⟨h.2, h.1⟩)
    obtain ⟨X, ⟨h1, ⟨hR1, hcrt_bd⟩, h2, hpp⟩, h3⟩ := hboth.exists
    set R := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (3 * (k + 2) : ℝ)))
    have hcrt_err := crt_expansion_error (X := X) A B hR1 hB hAp hAB hpw_u
    have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
    have hmain_ge : (1 / 2 : ℝ) * (X : ℝ) ≤ (X : ℝ) * gySum k z R := by
      nlinarith
    have hLR_ge : (7 / 16 : ℝ) * (X : ℝ) ≤
        ∑ u ∈ Finset.range X, ∏ i : Fin (k + 2), truncVM R (A i * u + B i) := by
      have hsub := (abs_le.mp hcrt_err).1
      linarith
    have hBV_ge : (5 / 16 : ℝ) * (X : ℝ) ≤
        ∑ u ∈ Finset.range X,
          ArithmeticFunction.vonMangoldt (A 0 * u + B 0) *
            ∏ i : Fin (k + 1), truncVM R (A i.succ * u + B i.succ) := by
      have hsub := (abs_le.mp h2).1
      linarith
    have hL_ge : (3 / 16 : ℝ) * (X : ℝ) ≤
        ∑ u ∈ Finset.range X, ∏ i : Fin (k + 2), ArithmeticFunction.vonMangoldt (A i * u + B i) := by
      have hsub := (abs_le.mp h3).1
      linarith
    have hex_u : ∃ u < X, ∀ i, (A i * u + B i).Prime := by
      by_contra hno
      have hno' : ∀ u < X, ¬ ∀ i, (A i * u + B i).Prime := fun u hu hall => hno ⟨u, hu, hall⟩
      have hupp := vonMangoldt_prod_bound_of_no_all_prime A B hA hB hno'
      linarith
    obtain ⟨u, _, hu_prime⟩ := hex_u
    refine ⟨W * u + t₀, ?_, by omega⟩
    intro i
    have heq : a' i * (W * u + t₀) + b' i = A i * u + B i := by
      dsimp only [A, B]
      ring
    rw [heq]
    exact hu_prime i

end OMA.R_arxiv_2609_04980_R1_H1_R1
