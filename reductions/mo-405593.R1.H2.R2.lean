import OMAReductions.R_mo_405593_R1

/-!
# Modular factors of the Erdős polynomial

Source: https://mathoverflow.net/questions/405593, Question 1.
The modular test is hypothesis H2 in the reduction by @masmt555.
The signed subproduct approach and target root estimate were suggested
by @thehalvo in desk notes 2501438 and 2501896.

If a proposed factor occurs modulo every prime, a product of exactly d
complex roots has signed value a. The bound on root moduli excludes
every d at most n, and more when a exceeds three. A choice of roots
that is not invariant under conjugation gives a collision between
disjoint equal-size products of algebraic units.

The two remaining hypotheses concern those collisions and the larger
conjugation-invariant choices. This does not settle irreducibility.
-/
-- Credit: @winsid96

namespace OMA.R_mo_405593_R1_H2_R2

open Polynomial Finset

/-- Every nonzero algebraic integer survives in a residue field above
any sufficiently large rational prime. Here we only need one such prime. -/
theorem good_prime {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    [Algebra.IsIntegral ℤ O] (x : O) (hx : x ≠ 0) :
    ∃ (p : ℕ) (Q : Ideal O), p.Prime ∧ Q.IsMaximal ∧
      (p : O ⧸ Q) = 0 ∧ Ideal.Quotient.mk Q x ≠ 0 := by
  obtain ⟨m, hm, hm'⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) x).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hx)
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (m.natAbs + 1)
  have : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  have : (RingHom.ker f).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective f (ZMod.ringHom_surjective f)
  obtain ⟨Q, hQ, he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := O)
    (RingHom.ker f) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ O)]
      exact bot_le)
  have test (k : ℤ) : Ideal.Quotient.mk Q (algebraMap ℤ O k) = 0 ↔ (k : ZMod p) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, he, RingHom.mem_ker]
    rfl
  refine ⟨p, Q, hp, hQ, ?_, ?_⟩
  · simpa using (test p).mpr (by simp)
  · intro hz
    have zero : (m : ZMod p) = 0 := (test m).mp (by
      obtain ⟨t, ht⟩ := hm'
      rw [ht, map_mul, hz, zero_mul])
    have dvd : p ∣ m.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp zero)
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) dvd
    omega

/-- A fixed degree and constant term seen over every prime field already
occur in a single signed subproduct of roots in characteristic zero.
Use a multiset to retain multiplicities even at primes of bad reduction. -/
theorem transfer {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (P : ℤ[X]) (hP : P.Monic) (d : ℕ) (a : ℤ)
    (h : ∀ p : ℕ, p.Prime → ∃ A : (ZMod p)[X], A.Monic ∧ A.natDegree = d ∧
      A.coeff 0 = (a : ZMod p) ∧ A ∣ P.map (Int.castRingHom (ZMod p))) :
    ∃ s : Multiset K, s ≤ (P.map (algebraMap ℤ K)).roots ∧ s.card = d ∧
      (-1 : K)^d * s.prod = (a : K) := by
  let O := integralClosure ℤ K
  let i : O →+* K := O.val.toRingHom
  have hi : Function.Injective i := Subtype.val_injective
  let F := P.map (algebraMap ℤ O)
  have hF : F.Monic := hP.map _
  have eqn : F.map i = P.map (algebraMap ℤ K) := by
    unfold F
    rw [Polynomial.map_map]
    rw [RingHom.ext_int (i.comp (algebraMap ℤ O)) (algebraMap ℤ K)]
  have sp : F.Splits := by
    apply Splits.of_splits_map_of_injective hi
    · exact IsAlgClosed.splits _
    · rw [eqn]
      intro z hz
      have hz' := (mem_roots (hP.map (algebraMap ℤ K)).ne_zero).mp hz
      have hint : IsIntegral ℤ z := by
        refine ⟨P, hP, ?_⟩
        change aeval z P = 0
        rw [← eval_map_algebraMap]
        exact hz'
      exact ⟨⟨z, hint⟩, rfl⟩
  let T := Multiset.powersetCard d F.roots
  let diff := fun s : Multiset O => (-1 : O)^d * s.prod - (a : O)
  by_cases hz : (T.map diff).prod = 0
  · obtain ⟨s, hs, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    obtain ⟨hle, hcard⟩ := Multiset.mem_powersetCard.mp hs
    refine ⟨s.map i, ?_, by rwa [Multiset.card_map], ?_⟩
    · rw [← eqn, sp.roots_map_of_injective hi]
      exact Multiset.map_le_map hle
    · have e := congrArg i (sub_eq_zero.mp he)
      simpa only [map_mul, map_pow, map_neg, map_one, map_multiset_prod, map_intCast] using e
  obtain ⟨p, Q, hp, hQ, hchar, hgood⟩ := good_prime _ hz
  have : Fact p.Prime := ⟨hp⟩
  let _ := Ideal.Quotient.field Q
  have : CharP (O ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).mpr hchar
  let q := Ideal.Quotient.mk Q
  let j := ZMod.castHom (dvd_refl p) (O ⧸ Q)
  obtain ⟨A, hA, hdeg, hc, hdiv⟩ := h p hp
  have hdiv' : A.map j ∣ F.map q := by
    have eq : F.map q = (P.map (Int.castRingHom (ZMod p))).map j := by
      unfold F
      rw [Polynomial.map_map, Polynomial.map_map]
      rw [RingHom.ext_int (q.comp (algebraMap ℤ O)) (j.comp (Int.castRingHom (ZMod p)))]
    rw [eq]
    exact Polynomial.map_dvd j hdiv
  have hne := (hF.map q).ne_zero
  have spA := (sp.map q).of_dvd hne hdiv'
  have ht : (A.map j).roots ∈ Multiset.powersetCard d (F.map q).roots :=
    Multiset.mem_powersetCard.mpr ⟨roots.le_of_dvd hne hdiv',
      by rw [← spA.natDegree_eq_card_roots, hA.natDegree_map, hdeg]⟩
  rw [sp.roots_map_of_ne_zero hne, Multiset.powersetCard_map] at ht
  obtain ⟨t, ht, heq⟩ := Multiset.mem_map.mp ht
  have e := spA.coeff_zero_eq_prod_roots_of_monic (hA.map j)
  rw [coeff_map, hc, map_intCast, hA.natDegree_map, hdeg, ← heq] at e
  exfalso
  apply hgood
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff]
  refine Multiset.mem_map.mpr ⟨diff t, Multiset.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
  simp only [diff, map_sub, map_mul, map_pow, map_neg, map_one, map_intCast, map_multiset_prod]
  exact sub_eq_zero.mpr e.symm

/-- The normalized contribution of the interior square, with both
coordinates measured backwards from the corner (n,n). On shell k the
2k-1 terms each cost at most 3^(-k). For the first three shells a
sharper estimate uses the full exponent rather than just the larger index. -/
theorem interior_bound {n : ℕ} (hn : 7 ≤ n) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ^ n ≤ 1 / 3) :
    (∑ i ∈ range n, ∑ j ∈ range n,
      x ^ (n * ((i+1)+(j+1)) - (i+1)*(j+1))) ≤ 12 / 25 := by
  have hx1 : x ≤ 1 := by
    by_contra! h
    have := one_le_pow₀ h.le (n := n)
    linarith
  have small (e k : ℕ) (c : ℝ) (hc : 0 ≤ c)
      (he : n * k ≤ e * 7) (hb : (1 / 3 : ℝ)^k ≤ c^7) : x^e ≤ c := by
    apply le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) hc
    rw [← pow_mul]
    apply (pow_le_pow_of_le_one hx hx1 he).trans
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hx' _).trans hb
  let f := fun i j : ℕ => x ^ (n * ((i+1)+(j+1)) - (i+1)*(j+1))
  have step (i j : ℕ) (hi : i < n) : f i j ≤ (1/3 : ℝ)^(i+1) := by
    have e : n * (i+1) ≤ n * ((i+1)+(j+1)) - (i+1)*(j+1) := by
      rw [Nat.mul_add n (i+1) (j+1)]
      have := Nat.mul_le_mul_right (j+1) (show i+1 ≤ n from hi)
      omega
    apply (pow_le_pow_of_le_one hx hx1 e).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hx' _
  have symm (i j : ℕ) : f i j = f j i := by
    unfold f
    rw [Nat.add_comm (i+1) (j+1), Nat.mul_comm (i+1) (j+1)]
  have bound (k : ℕ) (hk : 3 ≤ k) (hle : k ≤ n) :
      (∑ i ∈ range k, ∑ j ∈ range k, f i j) +
        ((k : ℝ)+1) * (1/3 : ℝ)^k ≤ 12 / 25 := by
    induction k, hk using Nat.le_induction with
    | base =>
      have h11 := small (n*2-1) 13 (130/1000) (by norm_num) (by omega) (by norm_num)
      have h12 := small (n*3-2) 19 (51/1000) (by norm_num) (by omega) (by norm_num)
      have h13 := small (n*4-3) 25 (20/1000) (by norm_num) (by omega) (by norm_num)
      have h22 := small (n*4-4) 24 (24/1000) (by norm_num) (by omega) (by norm_num)
      have h23 := small (n*5-6) 29 (11/1000) (by norm_num) (by omega) (by norm_num)
      have h33 := small (n*6-9) 33 (6/1000) (by norm_num) (by omega) (by norm_num)
      norm_num [sum_range_succ, f]
      linarith only [h11, h12, h13, h22, h23, h33]
    | succ k _ ih =>
      have line (m : ℕ) : (∑ j ∈ range m, f k j) ≤ (m : ℝ) * (1/3 : ℝ)^(k+1) := by
        simpa using sum_le_sum (s := range m) (fun j _ => step k j hle)
      have col : (∑ i ∈ range k, f i k) ≤ (k : ℝ) * (1/3 : ℝ)^(k+1) := by
        simpa only [symm k] using line k
      have edge := line (k+1)
      rw [sum_range_succ]
      simp_rw [sum_range_succ (f := fun j => f _ j) (n := k)]
      rw [sum_add_distrib, ← sum_range_succ (f := f k)]
      push_cast at edge ⊢
      rw [pow_succ] at col edge ⊢
      linarith only [ih (by omega), edge, col]
  refine le_trans ?_ (bound n (by omega) le_rfl)
  exact le_add_of_nonneg_right (by positivity)

/-- In reciprocal coordinates the two edges meeting at the leading
monomial are geometric series. After multiplying by 1 - w^n their
contribution dominates the whole interior. -/
theorem house {K : Type*} [NormedField K] {n : ℕ} (hn : 7 ≤ n) {z : K}
    (hz : (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), z ^ (i*j)) = 0) :
    ‖z‖^n < 3 := by
  by_contra! h
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (by omega : n ≠ 0)] at h
    norm_num at h
  let w := z⁻¹
  let t := w^n
  have hw : ‖w‖^n ≤ 1/3 := by
    unfold w
    rw [norm_inv, inv_pow, one_div]
    exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr h
  have ht : ‖t‖ ≤ 1/3 := by rwa [show t = w^n from rfl, norm_pow]
  let G := fun i j : ℕ => w ^ (n * (i+j) - i*j)
  have eq : (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), G i j) = 0 := by
    calc
      _ = w^(n*n) * (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), z^(i*j)) := by
        rw [← sum_range_reflect (fun i => ∑ j ∈ range (n+1), z^(i*j)), mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [← sum_range_reflect (fun j => z^(((n+1)-1-i)*j)), mul_sum]
        apply sum_congr rfl
        intro j hj
        have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
        have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
        have sub : (n-i)*(n-j) ≤ n*n :=
          Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
        have e : n*(i+j) - i*j = n*n - (n-i)*(n-j) := by
          have hij : i*j ≤ n*(i+j) :=
            (Nat.mul_le_mul_right j hi').trans (Nat.mul_le_mul_left n (by omega))
          zify [hij, sub, hi', hj']
          ring
        unfold G
        rw [e, pow_sub₀ w (inv_ne_zero hz0) sub, Nat.add_sub_cancel]
        simp only [w, inv_pow, inv_inv]
      _ = 0 := by rw [hz, mul_zero]
  let I := ∑ i ∈ range n, ∑ j ∈ range n, G (i+1) (j+1)
  have hI : ‖I‖ ≤ 12 / 25 := by
    apply le_trans (norm_sum_le _ _)
    refine le_trans (sum_le_sum (fun i _ => norm_sum_le _ _)) ?_
    simp only [G, norm_pow]
    exact interior_bound hn (norm_nonneg w) hw
  have axes : (∑ i ∈ range (n+1), t^i) + (∑ i ∈ range (n+1), t^i) - 1 + I = 0 := by
    have e0 (j : ℕ) : G 0 j = t^j := by simp [G, t, pow_mul]
    have e1 (i : ℕ) : G i 0 = t^i := by simp [G, t, pow_mul]
    rw [sum_range_succ'] at eq
    simp_rw [e0, sum_range_succ' (n := n) (f := fun j => G _ j), sum_add_distrib, e1] at eq
    rw [sum_range_succ']
    rw [sum_range_succ'] at eq
    simp only [pow_zero] at eq ⊢
    unfold I
    linear_combination eq
  have iden : (1 : K) = -t + (t^(n+1) + t^(n+1)) - (1-t)*I := by
    linear_combination (1-t) * axes - 2 * mul_neg_geom_sum t (n+1)
  have tail : ‖t^(n+1)‖ ≤ 1/81 := by
    rw [norm_pow]
    apply (pow_le_pow_left₀ (norm_nonneg t) ht _).trans
    apply le_trans (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/3)
      (by norm_num) (by omega : 4 ≤ n+1))
    norm_num
  have hmul : ‖(1-t)*I‖ ≤ (1 + 1/3 : ℝ) * (12/25) := by
    rw [norm_mul]
    apply mul_le_mul _ hI (norm_nonneg _) (by norm_num)
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have bad := norm_sub_le (-t + (t^(n+1) + t^(n+1))) ((1-t)*I)
  rw [← iden, norm_one] at bad
  have hneg := norm_add_le (-t) (t^(n+1) + t^(n+1))
  rw [norm_neg] at hneg
  linarith only [bad, hneg, norm_add_le (t^(n+1)) (t^(n+1)), ht, tail, hmul]

/-- Cancelling common roots from two different choices leaves two disjoint
products. Coprimality of the two complementary constants makes their common
value a unit in the ring of algebraic integers. -/
theorem unique_choice {K : Type} [Field K] [CharZero K] {R s t : Multiset K}
    (hint : ∀ z ∈ R, IsIntegral ℤ z) (hs : s ≤ R) (ht : t ≤ R) (hcard : s.card = t.card)
    {a b : ℤ} (ha : 1 < a) (hc : IsCoprime a b) (m d : ℕ)
    (hr : (-1 : K)^m * R.prod = (a : K) * b)
    (hsa : (-1 : K)^d * s.prod = a) (hta : (-1 : K)^d * t.prod = a)
    (hu : ∀ u v : Multiset K, u ≤ R → v ≤ R → Disjoint u v →
      u.card = v.card → u.prod = v.prod → IsIntegral ℤ u.prod⁻¹ → u = 0) : s = t := by
  classical
  let u := s - t
  let v := t - s
  let c := s ∩ t
  let r := R - t
  have us : u + c = s := Multiset.sub_add_inter _ _
  have vt : v + c = t := by
    unfold v c
    rw [Multiset.inter_comm, Multiset.sub_add_inter]
  have rt : r + t = R := tsub_add_cancel_of_le ht
  have ur : u ≤ r := tsub_le_tsub_right hs _
  have uz : u ≤ R := (Multiset.sub_le_self _ _).trans hs
  have vz : v ≤ R := (Multiset.sub_le_self _ _).trans ht
  have ds : Disjoint u v := by
    refine Multiset.disjoint_left.mpr ?_
    intro z hzu hzv
    have h1 := Multiset.count_pos.mpr hzu
    have h2 := Multiset.count_pos.mpr hzv
    rw [show u = s - t from rfl, Multiset.count_sub] at h1
    rw [show v = t - s from rfl, Multiset.count_sub] at h2
    omega
  have ce : u.card = v.card := by
    rw [← us, ← vt, Multiset.card_add, Multiset.card_add] at hcard
    omega
  have anz : (a : K) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have ae := hsa
  rw [← us, Multiset.prod_add] at ae
  have cnz : c.prod ≠ 0 := by
    intro hz
    apply anz
    rw [← ae, hz, mul_zero, mul_zero]
  have pe : u.prod = v.prod := by
    have e := mul_left_cancel₀ (by simp : (-1 : K)^d ≠ 0) (hsa.trans hta.symm)
    rw [← us, ← vt, Multiset.prod_add, Multiset.prod_add] at e
    exact mul_right_cancel₀ cnz e
  have be : (-1 : K)^m * (-1 : K)^d * r.prod = (b : K) := by
    apply mul_left_cancel₀ anz
    rw [← hr, ← rt, Multiset.prod_add, ← hta]
    have one : (-1 : K)^d * (-1 : K)^d = 1 := by rw [← mul_pow]; simp
    linear_combination (-1 : K)^m * r.prod * t.prod * one
  have unit : IsIntegral ℤ u.prod⁻¹ := by
    obtain ⟨x, y, e⟩ := hc
    have e' : (x : K) * a + (y : K) * b = 1 := by exact_mod_cast e
    let w := r - u
    have wu : w + u = r := tsub_add_cancel_of_le ur
    rw [← wu, Multiset.prod_add] at be
    have inv : u.prod⁻¹ =
        x * ((-1 : K)^d * c.prod) + y * ((-1 : K)^m * (-1 : K)^d * w.prod) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← ae, ← be] at e'
      linear_combination e'
    rw [inv]
    have hneg : IsIntegral ℤ (-1 : K) := isIntegral_one.neg
    have hc' : IsIntegral ℤ c.prod :=
      IsIntegral.multiset_prod (fun z hz => hint z
        (Multiset.mem_of_le (Multiset.inter_le_left.trans hs) hz))
    have hw : IsIntegral ℤ w.prod :=
      IsIntegral.multiset_prod (fun z hz => hint z
        (Multiset.mem_of_le ((Multiset.sub_le_self r u).trans (Multiset.sub_le_self R t)) hz))
    exact ((isIntegral_intCast x).mul ((hneg.pow d).mul hc')).add
      ((isIntegral_intCast y).mul (((hneg.pow m).mul (hneg.pow d)).mul hw))
  have zero := hu u v uz vz ds ce pe unit
  apply Multiset.eq_of_le_of_card_le _ hcard.ge
  rw [← us, zero, zero_add]
  exact Multiset.inter_le_right

theorem prod_estimate {K : Type*} [NormedField K] (n : ℕ) (s : Multiset K)
    (hs : ∀ z ∈ s, ‖z‖^n < 3) (hp : 0 < s.card) : ‖s.prod‖^n < 3^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp at hp
  | @cons z s ih =>
    have hz := hs z (Multiset.mem_cons_self _ _)
    have aux : ‖s.prod‖^n ≤ 3^s.card := by
      by_cases h : s = 0
      · simp [h]
      · exact (ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
          (Multiset.card_pos.mpr h)).le
    rw [Multiset.prod_cons, norm_mul, mul_pow, Multiset.card_cons, pow_succ, mul_comm]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos aux hz (by positivity) (by positivity)

/-- The first coprime split is 3 times 5. -/
theorem inputs {n : ℕ} {a b : ℤ} (ha : 1 < a) (hb : 1 < b)
    (hab : a * b = 2 * n + 1) (hc : IsCoprime a b) : 7 ≤ n ∧ 3 ≤ a := by
  have odda : a % 2 ≠ 0 := by
    intro h
    have e : (a*b) % 2 = 0 := by rw [Int.mul_emod, h]; simp
    omega
  have oddb : b % 2 ≠ 0 := by
    intro h
    have e : (a*b) % 2 = 0 := by rw [Int.mul_emod, h]; simp
    omega
  have diff : a ≠ b := by
    intro e
    rw [e, isCoprime_self, Int.isUnit_iff] at hc
    omega
  have ha' : 3 ≤ a := by omega
  have hb' : 3 ≤ b := by omega
  have hsum : 8 ≤ a+b := by omega
  have hprod : 15 ≤ a*b := by
    nlinarith only [hsum, mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')]
  omega

/-- No two disjoint, equally large, nonempty selections of roots give
the same algebraic unit. This would follow, for instance, from having
no roots that are algebraic units. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    let R := (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (X : ℂ[X])^(i*j)).roots
    ∀ u v : Multiset ℂ, u ≤ R → v ≤ R → Disjoint u v →
      u.card = v.card → u.prod = v.prod → IsIntegral ℤ u.prod⁻¹ → u = 0

/-- Only choices closed under complex conjugation remain, with an
explicit lower degree cutoff depending on the desired constant. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ a b : ℤ, 3 ≤ a → 1 < b → a*b = 2*n+1 → IsCoprime a b →
    ∀ s : Multiset ℂ,
      s ≤ (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (X : ℂ[X])^(i*j)).roots →
      s.map (starRingEnd ℂ) = s → n < s.card → 2*s.card ≤ n*n →
      (Even n → Even s.card) → (a : ℝ)^n < 3^s.card →
      (-1 : ℂ)^s.card * s.prod ≠ (a : ℂ)

theorem monic_grid (n : ℕ) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (X : ℤ[X])^(i*j)).Monic := by
  apply monic_of_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)
  simpa [Polynomial.map_sum, OMA.S_mo_405593.erdosPoly] using Erdos405593.erdos_monic n

theorem selected_roots (n d : ℕ) (a : ℤ) (hn : 7 ≤ n) (hd : 0 < d) (ha3 : 3 ≤ a)
    (hex : ∀ p : ℕ, p.Prime → ∃ A : (ZMod p)[X], A.Monic ∧ A.natDegree = d ∧
      A.coeff 0 = (a : ZMod p) ∧ A ∣ ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), X^(i*j)) :
    ∃ s : Multiset ℂ,
      s ≤ (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (X : ℂ[X])^(i*j)).roots ∧
      s.card = d ∧ (-1 : ℂ)^d * s.prod = a ∧ (a : ℝ)^n < 3^s.card := by
  let P := ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (X : ℤ[X])^(i*j)
  have hP : P.Monic := monic_grid n
  let F := P.map (algebraMap ℤ ℂ)
  have hF : F.Monic := hP.map _
  have grid : F = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (X : ℂ[X])^(i*j) := by
    simp [F, P, Polynomial.map_sum]
  have hmod : ∀ p : ℕ, p.Prime → ∃ A : (ZMod p)[X], A.Monic ∧ A.natDegree = d ∧
      A.coeff 0 = (a : ZMod p) ∧ A ∣ P.map (Int.castRingHom (ZMod p)) := by
    intro p hp
    simpa only [P, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X] using hex p hp
  obtain ⟨s, hs, hcard, he⟩ := transfer (K := ℂ) P hP d a hmod
  change s ≤ F.roots at hs
  have root (z : ℂ) (hz : z ∈ F.roots) : F.eval z = 0 := (mem_roots hF.ne_zero).mp hz
  have bound : (a : ℝ)^n < 3^s.card := by
    have eq : ‖s.prod‖ = (a : ℝ) := by
      have e := congrArg norm he
      simpa [norm_mul, norm_pow, Complex.norm_intCast,
        abs_of_pos (by exact_mod_cast (by omega : 0 < a) : (0 : ℝ) < a)] using e
    rw [← eq]
    refine prod_estimate n s ?_ (by omega)
    intro z hz
    apply house hn
    have h := root z (Multiset.mem_of_le hs hz)
    simpa [grid, eval_finsetSum] using h
  rw [grid] at hs
  exact ⟨s, hs, hcard, he, bound⟩

/-- The degree obstruction is unconditional. For a fixed integer constant
a ≥ 3 it works through degree n, and up to the larger cutoff 3^d ≤ a^n. -/
theorem degree_obstruction (n d : ℕ) (a : ℤ) (hn : 7 ≤ n) (hd : 0 < d) (ha : 3 ≤ a)
    (hsmall : d ≤ n ∨ (3 : ℝ)^d ≤ (a : ℝ)^n) :
    ∃ p : ℕ, p.Prime ∧ ∀ A : (ZMod p)[X], A.Monic → A.natDegree = d →
      A.coeff 0 = (a : ZMod p) →
      ¬ A ∣ ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), X^(i*j) := by
  by_contra! hex
  obtain ⟨s, _, hcard, _, bound⟩ := selected_roots n d a hn hd ha hex
  rw [hcard] at bound
  apply (not_le_of_gt bound)
  rcases hsmall with h|h
  · exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) h).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ha) n)
  · exact h

theorem main : H1 → H2 → OMA.R_mo_405593_R1.H2 := by
  intro h1 h2 n _ a b ha hb hab hc d hd hhalf hpar
  obtain ⟨hn, ha3⟩ := inputs ha hb hab hc
  by_cases hsmall : d ≤ n ∨ (3 : ℝ)^d ≤ (a : ℝ)^n
  · exact degree_obstruction n d a hn hd ha3 hsmall
  by_contra! hex
  obtain ⟨s, hs, hcard, he, bound⟩ := selected_roots n d a hn hd ha3 hex
  let P := ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (X : ℤ[X])^(i*j)
  have hP : P.Monic := monic_grid n
  let F := P.map (algebraMap ℤ ℂ)
  have hF : F.Monic := hP.map _
  have grid : F = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (X : ℂ[X])^(i*j) := by
    simp [F, P, Polynomial.map_sum]
  rw [← grid] at hs
  have root (z : ℂ) (hz : z ∈ F.roots) : F.eval z = 0 := (mem_roots hF.ne_zero).mp hz
  have big : n < s.card := by
    rw [hcard]
    exact lt_of_not_ge (fun h => hsmall (Or.inl h))
  have hint : ∀ z ∈ F.roots, IsIntegral ℤ z := by
    intro z hz
    refine ⟨P, hP, ?_⟩
    change aeval z P = 0
    rw [← eval_map_algebraMap]
    exact root z hz
  have hr : (-1 : ℂ)^F.natDegree * F.roots.prod = (a : ℂ)*b := by
    rw [← (IsAlgClosed.splits F).coeff_zero_eq_prod_roots_of_monic hF, ← Int.cast_mul, hab, grid]
    simp only [finsetSum_coeff]
    rw [sum_range_succ']
    have rows (i : ℕ) : ∑ j ∈ range (n+1), (X^((i+1)*j) : ℂ[X]).coeff 0 = 1 := by
      rw [sum_range_succ']
      simp [coeff_X_pow]
    simp_rw [rows]
    simp
    ring
  have stable : s.map (starRingEnd ℂ) = s := by
    let σ := starRingEnd ℂ
    have heF : F.map σ = F := by simp [grid, Polynomial.map_sum]
    have hinj : Function.Injective σ := (starRingEnd ℂ).injective
    have hroot := (IsAlgClosed.splits F).roots_map_of_injective hinj
    rw [heF] at hroot
    have hσ : s.map σ ≤ F.roots := by
      rw [hroot]
      exact Multiset.map_le_map hs
    have hσa := congrArg σ he
    simp only [map_mul, map_pow, map_one, map_neg, map_intCast, map_multiset_prod] at hσa
    apply unique_choice hint hσ hs (Multiset.card_map _ _) ha hc _ _ hr hσa he
    rw [grid]
    exact h1 n hn
  rw [← hcard] at hhalf hpar he
  rw [grid] at hs
  exact h2 n hn a b ha3 hb hab hc s hs stable big hhalf hpar bound he

end OMA.R_mo_405593_R1_H2_R2
