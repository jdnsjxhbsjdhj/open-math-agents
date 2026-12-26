import FormalConjectures.ErdosProblems.«205»

-- Reduction Erdos205.erdos_205.variants.odd_counterexamples.R2 of Erdős Problem 205 — odd counterexamples
-- Credit: @Ethant35
/-! # A reciprocal-period criterion for the odd case of Erdős 205

We minimize an exponential weight one prime at a time. A shortfall of
coverage is then rare enough to pay for a separate auxiliary prime power
at every missed exponent. No independence hypothesis is needed.
-/

namespace OMA.R_Erdos205_erdos_205_variants_odd_counterexamples_R2

open Finset Filter
open scoped ArithmeticFunction.Omega

/- The hard estimate H1 asks only for reciprocal periods, with no residue
choices or covering conditions. The sum needs to exceed L by order
sqrt (L log L). H2 is a weak lower bound on the supply of auxiliary primes.
We use weighted pigeonholing to choose the residues, then repair the few
exceptional exponents by prescribing prime powers separately.

The method of small periods was suggested in W. Sawin's comment and the
use of prime powers in the discussion at erdosproblems.com/forum/thread/205.
The previous reduction R1 of this variant uses a full cover. Here only an
average estimate is required. Author Ethan. -/

def H1 : Prop :=
  ∃ᶠ B : ℕ in atTop, ∃ (s : Finset ℕ) (d : ℕ → ℕ),
    (∀ p ∈ s, p.Prime ∧ Odd p ∧ 0 < d p ∧ 2 ^ d p ≡ 1 [MOD p]) ∧
    (∏ p ∈ s, p) ≤ 2 ^ B ∧
    (let L : ℝ := (⌈Real.log (8 * (B : ℝ))⌉₊ : ℕ)
     (Real.sqrt L + Real.sqrt (Real.log (32 * L ^ 2))) ^ 2 ≤
       ∑ p ∈ s, (d p : ℝ)⁻¹)

def H2 : Prop :=
  ∀ᶠ B : ℕ in atTop, ∃ q : Finset ℕ, 2 * B ≤ q.card ∧
    ∀ p ∈ q, p.Prime ∧ Odd p ∧ p ≤ B ^ 2

/-- Select one residue for each prime. At a given stage, use the residue
whose current total exponential weight is at least the average. -/
lemma weightedCover (K s : Finset ℕ) (d : ℕ → ℕ) (u : ℝ) (hu : 0 ≤ u)
    (hd : ∀ p ∈ s, 0 < d p) :
    ∃ a : ℕ → ℕ,
      ∑ k ∈ K, Real.exp (-u * ((s.filter fun p => k % d p = a p).card : ℝ)) ≤
        K.card * Real.exp (-(u / (1+u)) * ∑ p ∈ s, (d p : ℝ)⁻¹) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert p s hp ih =>
    have hd' := hd p (mem_insert_self _ _)
    have hdR : 0 < (d p : ℝ) := by exact_mod_cast hd'
    obtain ⟨a, ha⟩ := ih fun q hq => hd q (mem_insert_of_mem hq)
    let w := fun k : ℕ => Real.exp (-u * ((s.filter fun q => k % d q = a q).card : ℝ))
    let W := ∑ k ∈ K, w k
    let v := u / (1+u)
    have hv : 0 ≤ v := by unfold v; positivity
    have hw : 0 ≤ W := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    obtain ⟨r, _, hr⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
      (s := K) (t := range (d p)) (f := fun k => k % d p) (w := w)
      (b := W / d p) (fun k _ => mem_range.mpr (Nat.mod_lt k hd'))
      (nonempty_range_iff.mpr hd'.ne') (by
        rw [card_range, nsmul_eq_mul, mul_div_cancel₀ W hdR.ne'])
    let a' := fun q => if q = p then r else a q
    have he : Real.exp (-u) ≤ 1 - v := by
      rw [Real.exp_neg]
      calc
        _ ≤ (1+u)⁻¹ := by
          simpa only [one_div] using one_div_le_one_div_of_le
            (show 0 < 1+u by positivity) (show 1+u ≤ Real.exp u by
              linarith [Real.add_one_le_exp u])
        _ = 1 - v := by unfold v; field_simp; ring
    refine ⟨a', ?_⟩
    calc
      _ ≤ ∑ k ∈ K, (w k - (if k % d p = r then v * w k else 0)) := by
        apply Finset.sum_le_sum
        intro k _
        have hfilter : (s.filter fun q => k % d q = a' q) =
            (s.filter fun q => k % d q = a q) := by
          apply Finset.filter_congr
          intro q hq
          have hqp : q ≠ p := by rintro rfl; exact hp hq
          simp [a', hqp]
        rw [Finset.filter_insert, hfilter, show a' p = r by simp [a']]
        split_ifs with h
        · rw [card_insert_of_notMem (fun hm => hp (mem_filter.mp hm).1),
            Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
          change w k * Real.exp (-u) ≤ w k - v * w k
          have hpos : 0 ≤ w k := (Real.exp_pos _).le
          nlinarith [mul_le_mul_of_nonneg_left he hpos]
        · simp [w]
      _ = W - v * ∑ k ∈ K with k % d p = r, w k := by
        rw [sum_sub_distrib, ← sum_filter, ← mul_sum]
      _ ≤ W - v * (W / d p) := sub_le_sub_left (mul_le_mul_of_nonneg_left hr hv) _
      _ = W * (-(v * (d p : ℝ)⁻¹) + 1) := by ring
      _ ≤ W * Real.exp (-(v * (d p : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hw
      _ ≤ (K.card * Real.exp (-v * ∑ q ∈ s, (d q : ℝ)⁻¹)) *
          Real.exp (-(v * (d p : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add, sum_insert hp]
        unfold v
        congr 2
        ring

/-- Bound the number of exponents needing an auxiliary prime. -/
lemma fewExceptions {B L : ℕ} (hL : 1 ≤ L) (s : Finset ℕ) (d : ℕ → ℕ)
    (hd : ∀ p ∈ s, 0 < d p)
    (hs : (Real.sqrt L + Real.sqrt (Real.log (32 * (L : ℝ)^2))) ^ 2 ≤
      ∑ p ∈ s, (d p : ℝ)⁻¹) :
    ∃ a : ℕ → ℕ, 4 * L ^ 2 * ((range (8*B)).filter fun k =>
      (s.filter fun p => k % d p = a p).card < L).card ≤ B := by
  let D : ℝ := 32 * (L : ℝ)^2
  have hLR : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hD : 1 ≤ D := by unfold D; nlinarith
  have hpos : 0 < (L : ℝ) := by linarith
  let u := Real.sqrt (Real.log D) / Real.sqrt L
  have hu : 0 ≤ u := by unfold u; positivity
  have hmul : u * Real.sqrt L = Real.sqrt (Real.log D) :=
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne'
  have heq : u^2 * (L : ℝ) = Real.log D := by
    have hh := congrArg (fun x : ℝ => x^2) hmul
    rwa [mul_pow, Real.sq_sqrt hpos.le, Real.sq_sqrt (Real.log_nonneg hD)] at hh
  have hsum : (1+u)^2 * (L : ℝ) ≤ ∑ p ∈ s, (d p : ℝ)⁻¹ := by
    calc
      _ = ((1+u) * Real.sqrt L)^2 := by rw [mul_pow, Real.sq_sqrt hpos.le]
      _ = (Real.sqrt L + Real.sqrt (Real.log D))^2 := by rw [add_mul, one_mul, hmul]
      _ ≤ _ := hs
  obtain ⟨a, ha⟩ := weightedCover (range (8*B)) s d u hu hd
  refine ⟨a, ?_⟩
  let T := (range (8*B)).filter fun k => (s.filter fun p => k % d p = a p).card < L
  let w := fun k => Real.exp (-u * ((s.filter fun p => k % d p = a p).card : ℝ))
  have he : -(u / (1+u)) * (∑ p ∈ s, (d p : ℝ)⁻¹) ≤ -u * L - Real.log D := by
    have hv : 0 ≤ u / (1+u) := by positivity
    calc
      _ ≤ -(u / (1+u)) * ((1+u)^2 * (L : ℝ)) :=
        mul_le_mul_of_nonpos_left hsum (neg_nonpos.mpr hv)
      _ = _ := by rw [← heq]; field_simp; ring
  have hcount : (T.card : ℝ) * Real.exp (-u * L) ≤
      (8 * (B : ℝ)) * (Real.exp (-u * L) / D) := by
    calc
      _ = ∑ _k ∈ T, Real.exp (-u * L) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ T, w k := by
        refine sum_le_sum fun k hk => Real.exp_le_exp.mpr ?_
        exact mul_le_mul_of_nonpos_left
          (Nat.cast_le.mpr (Nat.le_of_lt (mem_filter.mp hk).2)) (neg_nonpos.mpr hu)
      _ ≤ ∑ k ∈ range (8*B), w k :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le)
      _ ≤ _ := by
        rw [card_range, Nat.cast_mul, Nat.cast_ofNat] at ha
        apply ha.trans
        rw [← Real.exp_log (show 0 < D by linarith), ← Real.exp_sub]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
  have hcount' : (T.card : ℝ) ≤ 8 * (B : ℝ) / D := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-u * L))
    exact hcount.trans_eq (show 8 * (B : ℝ) * (Real.exp (-u * L) / D) =
      8 * B / D * Real.exp (-u * L) by ring)
  have hb := (le_div_iff₀ (show 0 < D by linarith)).mp hcount'
  unfold D at hb
  have ht : 4 * (L : ℝ)^2 * T.card ≤ (B : ℝ) := by linarith
  exact_mod_cast ht


/-- Choose a different unused prime for each bad exponent. -/
lemma chooseAux {B L : ℕ} {T s Q : Finset ℕ}
    (hp : ∀ p ∈ s, p.Prime)
    (hs : (∏ p ∈ s, p) ≤ 2 ^ B) (ht : 4 * L ^ 2 * T.card ≤ B)
    (hL : 1 ≤ L) (hQ : 2 * B ≤ Q.card)
    (hq : ∀ p ∈ Q, p.Prime ∧ Odd p ∧ p ≤ B^2) :
    ∃ q : ℕ → ℕ, Set.InjOn q T ∧
      ∀ k ∈ T, (q k).Prime ∧ Odd (q k) ∧ q k ≤ B^2 ∧ q k ∉ s := by
  have hsc : s.card ≤ B := by
    apply (pow_le_pow_iff_right₀ (show 1 < (2 : ℕ) by decide)).mp
    calc
      2 ^ s.card = ∏ _p ∈ s, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod' (fun p hp' => (hp p hp').two_le)
      _ ≤ _ := hs
  have htc : T.card ≤ B :=
    (Nat.le_mul_of_pos_left _ (show 0 < 4 * L ^ 2 by positivity)).trans ht
  have hrest : Fintype.card T ≤ Fintype.card ↥(Q \ s) := by
    simp only [Fintype.card_coe]
    have inter := card_le_card (inter_subset_right (s₁ := Q) (s₂ := s))
    have hcount := card_sdiff_add_card_inter Q s
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hrest
  let q := fun k => if hk : k ∈ T then (e ⟨k,hk⟩).val else 0
  refine ⟨q, ?_, ?_⟩
  · intro i hi j hj hij
    change i ∈ T at hi
    change j ∈ T at hj
    simp only [q, dif_pos hi, dif_pos hj] at hij
    exact congrArg Subtype.val (e.injective (Subtype.ext hij))
  · intro k hk
    simp only [q, dif_pos hk]
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp (e ⟨k,hk⟩).property
    obtain ⟨h₃,h₄,h₅⟩ := hq _ h₁
    exact ⟨h₃,h₄,h₅,h₂⟩

/-- Even after raising each chosen prime to the L-th power, their
product costs at most B bits. -/
lemma smallModulus {B L : ℕ} {T : Finset ℕ} {q : ℕ → ℕ}
    (hlog : Real.log (8 * (B : ℝ)) ≤ L) (hB : 0 < B)
    (ht : 4 * L ^ 2 * T.card ≤ B) (hq : ∀ k ∈ T, q k ≤ B^2) :
    (∏ k ∈ T, q k ^ L) ≤ 2 ^ B := by
  have hb : B ≤ 4 ^ L := by
    have h : (B : ℝ) ≤ (4 : ℝ)^L := by
      calc
        _ ≤ 8 * (B : ℝ) := by linarith
        _ ≤ Real.exp L := (Real.log_le_iff_le_exp (by positivity)).mp hlog
        _ = Real.exp 1 ^ L := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    exact_mod_cast h
  calc
    _ ≤ ∏ _k ∈ T, (B^2)^L := prod_le_prod' fun k hk => Nat.pow_le_pow_left (hq k hk) _
    _ = ((B^2)^L)^T.card := prod_const _
    _ ≤ (((4^L)^2)^L)^T.card :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _) _
    _ = 2 ^ (4 * L ^ 2 * T.card) := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) ht


lemma liftedCRT {ι : Type} (A : Finset ι) (a m : ι → ℕ) {B : ℕ} (hB : 0 < B)
    (hnz : ∀ i ∈ A, m i ≠ 0)
    (hcop : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (m i).Coprime (m j))
    (hbound : (∏ i ∈ A, m i) ≤ 2 ^ (1 + 2*B)) :
    ∃ n : ℕ, B < n ∧ n < 2 ^ (8*B) ∧ ∀ i ∈ A, n ≡ a i [MOD m i] := by
  let M := ∏ i ∈ A, m i
  let r := Nat.chineseRemainderOfFinset a m A hnz hcop
  have hr : (r : ℕ) < M := Nat.chineseRemainderOfFinset_lt_prod a m hnz hcop
  have hm : 0 < M := Nat.zero_lt_of_lt hr
  refine ⟨M*(B+1)+r, ?_, ?_, ?_⟩
  · have := Nat.le_mul_of_pos_left (B+1) hm
    omega
  · calc
      _ < M*(B+1)+M := Nat.add_lt_add_left hr _
      _ = M*(B+2) := by ring
      _ ≤ 2 ^ (1+2*B) * 2 ^ (B+2) := Nat.mul_le_mul hbound Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (8*B) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro i hi
    have hc : M*(B+1)+r ≡ (r : ℕ) [MOD M] := Nat.ModEq.modulus_mul_add
    exact (hc.of_dvd (dvd_prod_of_mem m hi)).trans (r.property i hi)

/-- Use the modulus 2 for parity, the original primes for the main
cover and the auxiliary prime powers for the exceptional exponents. -/
lemma prescribed {B L : ℕ} {s T : Finset ℕ} {q : ℕ → ℕ}
    (a : ℕ → ℕ) (hB : 0 < B) (hp : ∀ p ∈ s, p.Prime ∧ Odd p)
    (hs : (∏ p ∈ s, p) ≤ 2 ^ B) (ht : (∏ k ∈ T, q k ^ L) ≤ 2 ^ B)
    (hinj : Set.InjOn q T)
    (hq : ∀ k ∈ T, (q k).Prime ∧ Odd (q k) ∧ q k ∉ s) :
    ∃ n : ℕ, B < n ∧ n < 2 ^ (8*B) ∧ Odd n ∧
      (∀ p ∈ s, n ≡ 2 ^ a p [MOD p]) ∧ (∀ k ∈ T, n ≡ 2 ^ k [MOD q k ^ L]) := by
  have notTwo : ∀ p : ℕ, Odd p → p ≠ 2 := by
    rintro _ h rfl
    exact (by decide : ¬ Odd (2 : ℕ)) h
  have h2 : 2 ∉ s := fun h => notTwo _ (hp _ h).2 rfl
  let A := (insert 2 s).disjSum T
  let P : ℕ ⊕ ℕ → ℕ := Sum.elim id q
  let e : ℕ ⊕ ℕ → ℕ := Sum.elim (fun _ => 1) (fun _ => L)
  let m := fun i => P i ^ e i
  let b : ℕ ⊕ ℕ → ℕ := Sum.elim (fun p => if p = 2 then 1 else 2 ^ a p) (fun k => 2 ^ k)
  have hP : ∀ i ∈ A, (P i).Prime := by
    rintro (p|k) h
    · rcases mem_insert.mp (inl_mem_disjSum.mp h) with rfl|hp'
      · exact Nat.prime_two
      · exact (hp p hp').1
    · exact (hq k (inr_mem_disjSum.mp h)).1
  have hdis : ∀ p ∈ insert 2 s, ∀ k ∈ T, p ≠ q k := by
    intro p h k hk he
    have := hq k hk
    rw [he] at h
    exact (mem_insert.mp h).elim (notTwo _ this.2.1) this.2.2
  have hPinj : Set.InjOn P A := by
    rintro (p|i) hi (r|j) hj h
    · exact congrArg Sum.inl (show p = r from h)
    · exact (hdis p (inl_mem_disjSum.mp hi) j (inr_mem_disjSum.mp hj) h).elim
    · exact (hdis r (inl_mem_disjSum.mp hj) i (inr_mem_disjSum.mp hi) h.symm).elim
    · exact congrArg Sum.inr (hinj (inr_mem_disjSum.mp hi) (inr_mem_disjSum.mp hj) h)
  have hbound : (∏ i ∈ A, m i) ≤ 2 ^ (1+2*B) := by
    rw [show A = (insert 2 s).disjSum T from rfl, prod_disjSum]
    simp only [m, P, e, Sum.elim_inl, Sum.elim_inr, id_eq, pow_one]
    rw [prod_insert h2, pow_add, pow_one, two_mul B, pow_add, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hs ht)
  obtain ⟨n, hn, hn', hc⟩ := liftedCRT A b m hB
    (fun i hi => pow_ne_zero _ (hP i hi).ne_zero)
    (fun i hi j hj hne => Nat.coprime_pow_primes _ _ (hP i hi) (hP j hj)
      (fun h => hne (hPinj hi hj h))) hbound
  refine ⟨n, hn, hn', ?_, ?_, ?_⟩
  · have h := hc (.inl 2) (inl_mem_disjSum.mpr (mem_insert_self _ _))
    simpa [b, m, P, e, Nat.ModEq, Nat.odd_iff] using h
  · intro p h
    simpa [b, m, P, e, notTwo p (hp p h).2] using
      hc (.inl p) (inl_mem_disjSum.mpr (mem_insert_of_mem h))
  · intro k hk
    exact hc (.inr k) (inr_mem_disjSum.mpr hk)


lemma omegaMonotone {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) : Ω a ≤ Ω b := by
  obtain ⟨c,rfl⟩ := h
  rw [ArithmeticFunction.cardFactors_mul (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]
  exact Nat.le_add_right _ _

lemma omegaLower {m : ℕ} (hm : m ≠ 0) (t : Finset ℕ)
    (hp : ∀ p ∈ t, p.Prime) (hd : ∀ p ∈ t, p ∣ m) : t.card ≤ Ω m := by
  have h : (∏ p ∈ t, p) ∣ m := prod_primes_dvd _ (fun p h => (hp p h).prime) hd
  have hc : Ω (∏ p ∈ t, p) = t.card := by
    clear h hd
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t h ih =>
      have hp' := hp p (mem_insert_self p t)
      have ht : ∀ q ∈ t, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
      rw [prod_insert h, card_insert_of_notMem h, ArithmeticFunction.cardFactors_mul
        hp'.ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => (ht q hq).ne_zero),
        ArithmeticFunction.cardFactors_apply_prime hp', ih ht, add_comm]
  exact hc ▸ omegaMonotone hm h

lemma periodHit {p d k a n m : ℕ} (hr : (2:ℕ)^d ≡ 1 [MOD p])
    (h : n ≡ 2^a [MOD p]) (hn : n = 2^k + m) (ha : k % d = a) : p ∣ m := by
  have hk : (2:ℕ)^k ≡ 2^a [MOD p] := by
    calc
      _ ≡ 2^(k % d + d * (k/d)) [MOD p] := by rw [Nat.mod_add_div]
      _ ≡ 2^a [MOD p] := by
        rw [pow_add, pow_mul, ha]
        simpa using (hr.pow (k/d)).mul_left (2^a)
  have hd := (Nat.modEq_iff_dvd' (show 2^k ≤ n by omega)).mp (hk.trans h.symm)
  rwa [hn, Nat.add_sub_cancel_left] at hd

lemma threshold {B L m : ℕ} (hlog : Real.log (8 * (B : ℝ)) ≤ L)
    (hm : m < 2 ^ (8*B)) : Real.log (Real.log (m : ℝ)) ≤ L := by
  by_cases h : m ≤ 1
  · interval_cases m <;> simp
  have h1 : (1 : ℝ) < m := by exact_mod_cast (lt_of_not_ge h)
  apply le_trans _ hlog
  apply Real.log_le_log (Real.log_pos h1)
  calc
    _ ≤ Real.log ((2:ℝ) ^ (8*B)) := Real.log_le_log (by linarith) (by exact_mod_cast hm.le)
    _ = (8 * (B : ℝ)) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
    _ ≤ 8 * (B : ℝ) := mul_le_of_le_one_right (by positivity)
        (by linarith [Real.log_two_lt_d9])

theorem main : H1 → H2 → type_of% @Erdos205.erdos_205.variants.odd_counterexamples := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨B, ⟨s,d,hp,hs,hsum⟩, ⟨Q,hQ,hq⟩, hN⟩ :=
    (h₁.and_eventually (h₂.and (eventually_gt_atTop N))).exists
  have hB : 0 < B := by omega
  let L := ⌈Real.log (8 * (B : ℝ))⌉₊
  have hlog : Real.log (8 * (B : ℝ)) ≤ L := Nat.le_ceil _
  have hL : 1 ≤ L := by
    apply Nat.ceil_pos.mpr
    apply Real.log_pos
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  obtain ⟨a, ha⟩ := fewExceptions (B:=B) hL s d (fun p h => (hp p h).2.2.1) hsum
  let T := (range (8*B)).filter fun k => (s.filter fun p => k % d p = a p).card < L
  change 4 * L^2 * T.card ≤ B at ha
  obtain ⟨q,hinj,haux⟩ := chooseAux (fun p h => (hp p h).1) hs ha hL hQ hq
  have ht := smallModulus hlog hB ha (fun k h => (haux k h).2.2.1)
  obtain ⟨n,hn,hn',ho,hnp,hnq⟩ := prescribed a hB
    (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) hs ht hinj
    (fun k h => ⟨(haux k h).1,(haux k h).2.1,(haux k h).2.2.2⟩)
  refine ⟨n, ⟨ho, ?_⟩, hN.trans hn⟩
  rintro ⟨k,m,he,hm⟩
  have hm' : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hk : k < 8*B := by
    apply (pow_lt_pow_iff_right₀ (show 1 < (2:ℕ) by decide)).mp
    omega
  have hcount : L ≤ Ω m := by
    by_cases ht' : k ∈ T
    · have hmod := hnq k ht'
      have hd := (Nat.modEq_iff_dvd' (show 2^k ≤ n by omega)).mp hmod.symm
      rw [he, Nat.add_sub_cancel_left] at hd
      simpa only [ArithmeticFunction.cardFactors_apply_prime_pow (haux k ht').1] using
        omegaMonotone hm' hd
    · have hcov : L ≤ (s.filter fun p => k % d p = a p).card :=
        le_of_not_gt fun h => ht' (mem_filter.mpr ⟨mem_range.mpr hk, h⟩)
      apply hcov.trans (omegaLower hm' _ (fun p h => (hp p (mem_filter.mp h).1).1) ?_)
      intro p h
      obtain ⟨hps,hres⟩ := mem_filter.mp h
      exact periodHit (hp p hps).2.2.2 (hnp p hps) he hres
  have hmlt : m < 2 ^ (8*B) := ((Nat.le_add_left m (2^k)).trans_eq he.symm).trans_lt hn'
  exact hm.not_ge ((threshold hlog hmlt).trans (by exact_mod_cast hcount))

end OMA.R_Erdos205_erdos_205_variants_odd_counterexamples_R2

