import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1

/-!
# Transferring a shifted-prime estimate to Carmichael numbers

Write A = 0.4736 (1 - β). We separate the prime supply at a single scale B
from the product-one bound in the group of units modulo L. Neither input
counts products of primes. We choose B so that x = B ^ ((B ^ δ) ^ 2).
The number of factors we can afford is then of order B ^ (2δ), while the
number lost in forming a product congruent to one is at most B ^ δ.

The Korselt and maximal-subset arguments are adapted from the sibling
Harman reduction (Erdos1057.erdos_1057.variants.harman_lower_bound.R2,
@mijuny). Here we count by recovering a subset from a Carmichael number
and an auxiliary subset, and derive the required binomial ratio uniformly
in β and ε.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H2_R1

open Finset Filter Real

/-- Analytic input to the AGP construction at Harman's level. There are
many primes of the form k d + 1 with d dividing L, for a common multiplier
k and a modulus L with small reduced totient. -/
def H1 : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 →
    (∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c * x / Real.log x ^ C ≤
        (({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧
          ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ β}.ncard : ℕ) : ℝ)) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ B : ℝ in atTop,
      ∃ (k L : ℕ) (P : Finset ℕ), 0 < L ∧ k.Coprime L ∧
        (ArithmeticFunction.carmichael L : ℝ) * (1 + Real.log L) ≤ B ^ δ ∧
        B ^ ((0.4736 : ℝ) * (1 - β) - δ) ≤ (P.card : ℝ) ∧
        ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ B ∧ p.Coprime L ∧
          p ≡ 1 [MOD k] ∧ p - 1 ∣ k * L

/-- A weak form of the van Emde Boas–Kruyswijk bound for units modulo L.
The elements of S may have repeated residues. -/
def H2 : Prop :=
  ∀ (L : ℕ) (S : Finset ℕ), 0 < L → (∀ p ∈ S, p.Coprime L) →
    (ArithmeticFunction.carmichael L : ℝ) * (1 + Real.log L) < (S.card : ℝ) →
    ∃ I ⊆ S, I.Nonempty ∧ (∏ p ∈ I, p) ≡ 1 [MOD L]

lemma product_carmichael {S : Finset ℕ} {M : ℕ} (two : 1 < S.card)
    (prime : ∀ p ∈ S, p.Prime) (divides : ∀ p ∈ S, p - 1 ∣ M)
    (oneMod : (∏ p ∈ S, p) ≡ 1 [MOD M]) : IsCarmichael (∏ p ∈ S, p) := by
  let N := ∏ p ∈ S, p
  have pos : 0 < N := Finset.prod_pos (fun p hp => (prime p hp).pos)
  obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.mp two
  have dp : p ∣ N := Finset.dvd_prod_of_mem _ hp
  have dq : q ∣ N := Finset.dvd_prod_of_mem _ hq
  have big : 1 < N := (prime p hp).one_lt.trans_le (Nat.le_of_dvd pos dp)
  have composite : ¬ N.Prime := by
    intro hn
    exact ne (((Nat.prime_dvd_prime_iff_eq (prime p hp) hn).mp dp).trans
      ((Nat.prime_dvd_prime_iff_eq (prime q hq) hn).mp dq).symm)
  have modDvd : M ∣ N - 1 := (Nat.modEq_iff_dvd' (show 1 ≤ N by omega)).mp oneMod.symm
  intro b hb cop
  refine ⟨?_, composite, big⟩
  unfold Nat.ProbablePrime
  apply Finset.prod_primes_dvd _ (fun r hr => (prime r hr).prime)
  intro r hr
  have : Fact r.Prime := ⟨prime r hr⟩
  have dr : r ∣ N := Finset.dvd_prod_of_mem _ hr
  have nz : (b : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact (prime r hr).not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd dr h)
  obtain ⟨j, hj⟩ := (divides r hr).trans modDvd
  change r ∣ b ^ (N - 1) - 1
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hb), Nat.cast_pow,
    hj, pow_mul, ZMod.pow_card_sub_one_eq_one nz, one_pow, Nat.cast_one, sub_self]

lemma decompose_subset {A P : Finset ℕ} {M n t : ℕ} (sub : A ⊆ P)
    (size : A.card = t) (hnt : n ≤ t)
    (extract : ∀ S ⊆ P, n < S.card → ∃ I ⊆ S, I.Nonempty ∧ (∏ p ∈ I, p) ≡ 1 [MOD M]) :
    ∃ I D : Finset ℕ, I ⊆ P ∧ t - n ≤ I.card ∧ I.card ≤ t ∧
      (∏ p ∈ I, p) ≡ 1 [MOD M] ∧ D ⊆ P ∧ D.card = n ∧ I ∪ D = A := by
  classical
  let F := A.powerset.filter (fun I => (∏ p ∈ I, p) ≡ 1 [MOD M])
  have empty : ∅ ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset A), ?_⟩
    simpa only [prod_empty] using (show 1 ≡ 1 [MOD M] from rfl)
  obtain ⟨I, hi, hmax⟩ := exists_max_image F card ⟨∅, empty⟩
  obtain ⟨subA, one⟩ := mem_filter.mp hi
  have ia := mem_powerset.mp subA
  have small : (A \ I).card ≤ n := by
    by_contra! large
    obtain ⟨J, hj, hjpos, oneJ⟩ := extract (A \ I) (sdiff_subset.trans sub) large
    have dis : Disjoint I J := disjoint_left.mpr (fun x hx hxj =>
      (mem_sdiff.mp (hj hxj)).2 hx)
    have together : I ∪ J ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset ia (hj.trans sdiff_subset)), ?_⟩
      rw [prod_union dis]
      simpa only [one_mul] using one.mul oneJ
    have bigger := hmax (I ∪ J) together
    rw [card_union_of_disjoint dis] at bigger
    have nonzero := card_pos.mpr hjpos
    omega
  obtain ⟨D, rest, da, dsize⟩ := exists_subsuperset_card_eq
    (show A \ I ⊆ A from sdiff_subset) small (by omega)
  have ilo := card_sdiff_of_subset ia
  have ihi := card_le_card ia
  refine ⟨I, D, ia.trans sub, by omega, by omega, one, da.trans sub, dsize, ?_⟩
  apply Subset.antisymm (union_subset ia da)
  intro a ha
  by_cases h : a ∈ I
  · exact mem_union.mpr (Or.inl h)
  · exact mem_union.mpr (Or.inr (rest (mem_sdiff.mpr ⟨ha, h⟩)))

/-- Each t-subset can be recovered by adjoining an n-subset to the prime
factors of a Carmichael number at most x. -/
lemma cover_bound (blocks : H2) (P : Finset ℕ) (k L n t : ℕ) (B x : ℝ)
    (hL : 0 < L) (hk : k.Coprime L) (hB : 1 ≤ B) (cap : B ^ t ≤ x)
    (ht : n + 2 ≤ t)
    (small : (ArithmeticFunction.carmichael L : ℝ) * (1 + Real.log L) < (n : ℝ) + 1)
    (primes : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ B ∧ p.Coprime L ∧
      p ≡ 1 [MOD k] ∧ p - 1 ∣ k * L) :
    (P.card.choose t : ℝ) ≤ Erdos1057.carmichaelCounting x * (P.card.choose n : ℝ) := by
  classical
  have extract : ∀ S ⊆ P, n < S.card →
      ∃ I ⊆ S, I.Nonempty ∧ (∏ p ∈ I, p) ≡ 1 [MOD k * L] := by
    intro S hs hn
    obtain ⟨I, hi, ne, one⟩ := blocks L S hL (fun p hp => (primes p (hs hp)).2.2.1)
      (small.trans_le (by exact_mod_cast (show n + 1 ≤ S.card from hn)))
    refine ⟨I, hi, ne, (Nat.modEq_and_modEq_iff_modEq_mul hk).mp ⟨?_, one⟩⟩
    simpa only [prod_const_one] using
      (Nat.ModEq.prod (s := I) (f := fun p => p) (g := fun _ => 1)
        (fun p hp => (primes p (hs (hi hp))).2.2.2.1))
  let C := {m : ℕ | IsCarmichael m ∧ (m : ℝ) ≤ x}
  have fin : C.Finite := (Set.finite_Iic ⌊x⌋₊).subset (fun _ h => Nat.le_floor h.2)
  let pairs := fin.toFinset ×ˢ P.powersetCard n
  let recover := fun z : ℕ × Finset ℕ => z.1.primeFactors ∪ z.2
  have cover : P.powersetCard t ⊆ pairs.image recover := by
    intro A ha
    obtain ⟨sub, size⟩ := mem_powersetCard.mp ha
    obtain ⟨I, D, ip, lo, hi, one, dp, dsize, un⟩ :=
      decompose_subset sub size (by omega : n ≤ t) extract
    have prime : ∀ p ∈ I, p.Prime := fun p hp => (primes p (ip hp)).1
    have car := product_carmichael (by omega : 1 < I.card) prime
      (fun p hp => (primes p (ip hp)).2.2.2.2) one
    have le : ((∏ p ∈ I, p : ℕ) : ℝ) ≤ x := by
      rw [Nat.cast_prod]
      calc
        _ ≤ ∏ _p ∈ I, B := prod_le_prod (fun _ _ => by positivity)
          (fun p hp => (primes p (ip hp)).2.1)
        _ = B ^ I.card := by simp
        _ ≤ B ^ t := pow_le_pow_right₀ hB hi
        _ ≤ x := cap
    refine mem_image.mpr ⟨(∏ p ∈ I, p, D), mem_product.mpr
      ⟨fin.mem_toFinset.mpr ⟨car, le⟩, mem_powersetCard.mpr ⟨dp, dsize⟩⟩, ?_⟩
    change (∏ p ∈ I, p).primeFactors ∪ D = A
    rwa [Nat.primeFactors_prod prime]
  have count := (card_le_card cover).trans (card_image_le (s := pairs) (f := recover))
  simp only [pairs, card_product, card_powersetCard, ← Set.ncard_eq_toFinset_card C fin] at count
  change (P.card.choose t : ℝ) ≤ (C.ncard : ℝ) * (P.card.choose n : ℝ)
  exact_mod_cast count

/-- Each step in the ratio of binomial coefficients gains a factor q. -/
lemma choose_growth (N n t : ℕ) (q : ℝ) (hq : 0 ≤ q) (hnt : n ≤ t)
    (size : (t : ℝ) * (q + 1) ≤ (N : ℝ)) :
    q ^ (t - n) * (N.choose n : ℝ) ≤ (N.choose t : ℝ) := by
  induction t, hnt using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have prev := ih ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ i)) (by positivity : 0 ≤ q + 1)).trans size)
    have step : q * ((i : ℝ) + 1) ≤ ((N - i : ℕ) : ℝ) := by
      push_cast at size
      have ile : i ≤ N := by
        exact_mod_cast (show (i : ℝ) ≤ N by nlinarith)
      rw [Nat.cast_sub ile]
      linarith
    rw [Nat.succ_sub hi, pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left prev hq).trans ?_
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (i : ℝ) + 1)
    calc
      _ = (N.choose i : ℝ) * (q * ((i : ℝ) + 1)) := by ring
      _ ≤ (N.choose i : ℝ) * ((N - i : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left step (by positivity)
      _ = (N.choose (i + 1) : ℝ) * ((i : ℝ) + 1) := by
        exact_mod_cast (Nat.choose_succ_right_eq N i).symm

/-- Rounding both lengths costs at most δ in the final exponent. -/
lemma lengths (y A δ ε : ℝ) (hy : 3 ≤ y) (hd : 2 ≤ δ * y)
    (ha : 0 ≤ A - 4 * δ) (hu : A - 4 * δ ≤ 1) (he : 5 * δ ≤ ε) :
    ⌊y⌋₊ + 2 ≤ ⌊y ^ 2⌋₊ ∧
    y ^ 2 * (A - ε) ≤ (A - 4 * δ) * ((⌊y ^ 2⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) := by
  have ny := Nat.floor_le (show 0 ≤ y by linarith)
  have ty := Nat.lt_floor_add_one (y ^ 2)
  have ht : ⌊y⌋₊ + 2 ≤ ⌊y ^ 2⌋₊ := by
    exact_mod_cast (show (⌊y⌋₊ : ℝ) + 2 ≤ (⌊y ^ 2⌋₊ : ℝ) by nlinarith)
  refine ⟨ht, ?_⟩
  rw [Nat.cast_sub (by omega : ⌊y⌋₊ ≤ ⌊y ^ 2⌋₊)]
  have loss : y + 1 ≤ δ * y ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ y by linarith)]
  calc
    _ ≤ (A - 4 * δ) * y ^ 2 - δ * y ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right he (sq_nonneg y)]
    _ ≤ (A - 4 * δ) * (y ^ 2 - (y + 1)) := by
      linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ y + 1 by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) ha

/-- At the prime scale B, we may take q = B ^ (A - 4δ) in the binomial
estimate. Two powers of B ^ δ pay for the length and one absorbs a factor 2. -/
lemma scale_bound (blocks : H2) (B A δ ε : ℝ) (k L : ℕ) (P : Finset ℕ)
    (hB : 1 ≤ B) (hy : 3 ≤ B ^ δ) (hd : 2 ≤ δ * B ^ δ)
    (ha : 0 ≤ A - 4 * δ) (hu : A - 4 * δ ≤ 1) (he : 5 * δ ≤ ε)
    (hL : 0 < L) (hk : k.Coprime L)
    (small : (ArithmeticFunction.carmichael L : ℝ) * (1 + Real.log L) ≤ B ^ δ)
    (many : B ^ (A - δ) ≤ (P.card : ℝ))
    (primes : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ B ∧ p.Coprime L ∧
      p ≡ 1 [MOD k] ∧ p - 1 ∣ k * L) :
    (B ^ ((B ^ δ) ^ 2)) ^ (A - ε) ≤ Erdos1057.carmichaelCounting (B ^ ((B ^ δ) ^ 2)) := by
  let y := B ^ δ
  let n := ⌊y⌋₊
  let t := ⌊y ^ 2⌋₊
  let q := B ^ (A - 4 * δ)
  have bp : 0 < B := by linarith
  have hq : 1 ≤ q := Real.one_le_rpow hB ha
  have ht : (t : ℝ) ≤ y ^ 2 := Nat.floor_le (sq_nonneg y)
  obtain ⟨gap, gain⟩ := lengths y A δ ε hy hd ha hu he
  have size : (t : ℝ) * (q + 1) ≤ (P.card : ℝ) := by
    calc
      _ ≤ y ^ 2 * (y * q) := by
        apply mul_le_mul ht _ (by linarith) (sq_nonneg y)
        change 3 ≤ y at hy
        nlinarith
      _ = B ^ (A - δ) := by
        unfold y q
        rw [sq, ← Real.rpow_add bp, ← Real.rpow_add bp, ← Real.rpow_add bp]
        congr 1
        ring
      _ ≤ _ := many
  have nt : n ≤ t := by omega
  have tp : t ≤ P.card := by
    exact_mod_cast (show (t : ℝ) ≤ P.card from le_trans
      (le_mul_of_one_le_right (Nat.cast_nonneg t) (by linarith : 1 ≤ q + 1)) size)
  have pos : 0 < (P.card.choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (nt.trans tp)
  have cap : B ^ t ≤ B ^ (y ^ 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hB ht
  have cover := cover_bound blocks P k L n t B (B ^ (y ^ 2)) hL hk hB cap gap
    (small.trans_lt (Nat.lt_floor_add_one y)) primes
  calc
    _ = B ^ (y ^ 2 * (A - ε)) := (Real.rpow_mul bp.le _ _).symm
    _ ≤ B ^ ((A - 4 * δ) * ((t - n : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hB gain
    _ = q ^ (t - n) := Real.rpow_mul_natCast bp.le _ _
    _ ≤ _ := le_of_mul_le_mul_right
      ((choose_growth P.card n t q (by linarith) nt size).trans cover) pos

/-- Varying the real prime cutoff covers a whole tail of the real line. -/
lemma change_scale (δ : ℝ) (hδ : 0 < δ) (U : ℝ → Prop)
    (h : ∀ᶠ B : ℝ in atTop, U (B ^ ((B ^ δ) ^ 2))) : ∀ᶠ x : ℝ in atTop, U x := by
  let f : ℝ → ℝ := fun B => B ^ ((B ^ δ) ^ 2)
  obtain ⟨M, hm⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and h)
  have one : 1 ≤ M := (hm M le_rfl).1
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (f M)] with x hx low
  have cont : ContinuousOn f (Set.Icc M x) := by
    have inner : Continuous (fun B : ℝ => B ^ δ) :=
      continuous_id.rpow_const (fun _ => Or.inr hδ.le)
    exact continuousOn_id.rpow (inner.pow 2).continuousOn
      (fun z hz => Or.inl (show z ≠ 0 by linarith [hz.1]))
  have high : x ≤ f x := Real.self_le_rpow_of_one_le (one.trans hx)
    (one_le_pow₀ (Real.one_le_rpow (one.trans hx) hδ.le))
  obtain ⟨B, hb, e⟩ := intermediate_value_Icc hx cont (show x ∈ Set.Icc (f M) (f x)
    from ⟨low, high⟩)
  rw [← e]
  exact (hm B hb.1).2

theorem main : H1 → H2 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1.H2 := by
  intro supply blocks β hβ hβ' smooth ε hε
  let A : ℝ := 0.4736 * (1 - β)
  have a : 0 < A := mul_pos (by norm_num) (by linarith)
  have b : A ≤ 1 := by unfold A; linarith
  let δ := min A ε / 5
  have hδ : 0 < δ := by unfold δ; positivity
  have ha : 0 ≤ A - 4 * δ := by unfold δ; linarith [min_le_left A ε]
  have hu : A - 4 * δ ≤ 1 := by linarith
  have he : 5 * δ ≤ ε := by unfold δ; linarith [min_le_right A ε]
  apply change_scale δ hδ (fun x => x ^ (A - ε) ≤ Erdos1057.carmichaelCounting x)
  filter_upwards [supply β hβ hβ' smooth δ hδ, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 3),
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (2 / δ))] with B h hB hy hd
  obtain ⟨k, L, P, hL, hk, small, many, primes⟩ := h
  exact scale_bound blocks B A δ ε k L P hB hy ((div_le_iff₀' hδ).mp hd)
    ha hu he hL hk small many primes

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H2_R1
