import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Smith's corank-zero density theorem for all nonzero quadratic twists to three
structural components:
1. `H1`: Square-class invariance of the 2-primary Selmer group `selmerTwoInf`.
2. `H2`: Finite-depth exhaustion of corank-zero squarefree twists (Smith's higher-descent
   Markov chain lower bound).
3. `H3`: Parity lower bound of 1/2 on squarefree twists of positive 2-primary Selmer corank
   (2-parity theorem and root-number equidistribution).

In `main`, we prove via Mobius inversion and dominated convergence that squarefree integers
have a limiting density `L` satisfying `L * ∑' b, 1 / b^2 = 1`, establish exact
square-saturation for any square-class invariant predicate with a squarefree limiting
density, and squeeze the squarefree corank-zero density to `1/2` from `H2` and `H3`.
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1_H3_R1_H1_R1

open EllipticCurveRank Finset Filter WeierstrassCurve CategoryTheory ContinuousCohomology TopRep
open scoped Topology Classical

private noncomputable def primaryTwoRep (W : Affine ℚ) : TopRep ℤ (Field.absoluteGaloisGroup ℚ) :=
  let V := W.galoisRepresentation
  letI : DiscreteTopology V.V := ⟨rfl⟩
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  of <| ContRepresentation.ofMonoidHom
    (MonoidHom.mk ⟨fun σ ↦ ⟨Ideal.primaryComponent.map I (V.ρ σ).toLinearMap,
      continuous_of_discreteTopology⟩,
      (by ext P; change V.ρ 1 P.1 = P.1; simp)⟩
      (fun σ τ ↦ by ext P; change V.ρ (σ * τ) P.1 = V.ρ σ (V.ρ τ P.1); simp))

/-- The preimage of the Tate-Shafarevich subgroup in the first cohomology of the geometric
2-primary torsion. -/
private noncomputable def selmerTwoInf (W : Affine ℚ) :
    AddSubgroup (continuousCohomology 1 (primaryTwoRep W)) :=
  let V := W.galoisRepresentation
  letI : DiscreteTopology V.V := ⟨rfl⟩
  let K := Ideal.primaryComponent V.V (Ideal.span {(2 : ℤ)})
  let rep := primaryTwoRep W
  let idG := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
  let inc : res idG rep ⟶ V :=
    ConcreteCategory.ofHom (C := TopRep ℤ _)
      ⟨⟨K.subtype, continuous_subtype_val⟩, fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩
  let φ : continuousCohomology 1 rep →+ continuousCohomology 1 V :=
    (map idG inc 1).hom.toAddMonoidHom
  W.tateShafarevich.comap φ

/-- At every positive depth, the Selmer group contains the indicated number of cyclic factors. -/
private def hasCorankAtLeast (r : ℕ) (W : Affine ℚ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ f : (Fin r → ZMod (2 ^ k)) →+ selmerTwoInf W, Function.Injective f

/-- The 2-primary Selmer group admits no embedding of ZMod (2^k). -/
private def killedAtDepth (k : ℕ) (W : Affine ℚ) : Prop :=
  ¬ ∃ f : (Fin 1 → ZMod (2 ^ k)) →+ selmerTwoInf W, Function.Injective f

private lemma sq_dvd_sq_mul_iff {d b a : ℕ} (ha : Squarefree a) :
    d ^ 2 ∣ b ^ 2 * a ↔ d ∣ b := by
  constructor
  · intro h
    by_cases hb : b = 0
    · simp [hb]
    by_cases hd : d = 0
    · subst hd
      have h0 : b ^ 2 * a = 0 := zero_dvd_iff.mp (by simpa using h)
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact absurd (by nlinarith) hb
      · exact absurd h2 ha.ne_zero
    set g := Nat.gcd d b
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero hd)
    obtain ⟨d', hd'⟩ := Nat.gcd_dvd_left d b
    obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right d b
    have hcop : Nat.Coprime d' b' := by
      have h1 : g * Nat.gcd d' b' = g := by
        calc
          g * Nat.gcd d' b' = Nat.gcd (g * d') (g * b') := (Nat.gcd_mul_left g d' b').symm
          _ = g := by rw [← hd', ← hb']
      exact Nat.eq_of_mul_eq_mul_left hgpos (by simpa using h1)
    have hmul : g ^ 2 * d' ^ 2 ∣ g ^ 2 * (b' ^ 2 * a) := by
      have h1 : d ^ 2 = g ^ 2 * d' ^ 2 := by rw [hd', mul_pow]
      have h2 : b ^ 2 * a = g ^ 2 * (b' ^ 2 * a) := by rw [hb', mul_pow, mul_assoc]
      rwa [← h1, ← h2]
    have hd2 : d' ^ 2 ∣ b' ^ 2 * a := (Nat.mul_dvd_mul_iff_left (pow_pos hgpos 2)).mp hmul
    have hda : d' ^ 2 ∣ a := (hcop.pow 2 2).dvd_of_dvd_mul_left hd2
    have hunit : IsUnit d' := ha d' (by simpa [sq] using hda)
    have hd1 : d' = 1 := Nat.isUnit_iff.mp hunit
    rw [hd', hd1, mul_one]
    exact Nat.gcd_dvd_right d b
  · rintro ⟨k, rfl⟩
    refine ⟨k ^ 2 * a, ?_⟩
    ring

private lemma signed_squarefree {d : ℤ} (hd : d ≠ 0) :
    ∃ (a : ℤ) (b : ℕ), a ≠ 0 ∧ 0 < b ∧ (b : ℤ) ^ 2 * a = d ∧ Squarefree a := by
  obtain ⟨a, b, ha, hb, hex, hs⟩ := Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr hd)
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hab : (b : ℤ) ^ 2 * (a : ℤ) = (d.natAbs : ℤ) := by exact_mod_cast hex
  rw [Int.natCast_natAbs] at hab
  by_cases h : 0 ≤ d
  · exact ⟨a, b, ha', hb, by simpa [abs_of_nonneg h] using hab, Int.squarefree_natCast.mpr hs⟩
  · refine ⟨-(a : ℤ), b, neg_ne_zero.mpr ha', hb, ?_, ?_⟩
    · rw [mul_neg, hab, abs_of_neg (lt_of_not_ge h), neg_neg]
    · apply Int.squarefree_natAbs.mp
      simpa using hs

private lemma finite_twistIndexLE (H : ℕ) : (RatEllipticCurve.twistIndexLE H).Finite :=
  (Set.finite_Icc (-(H : ℤ)) (H : ℤ)).subset fun _ hd ↦ abs_le.mp hd.2

private lemma sum_moebius_sq_dvd {n H : ℕ} (hn1 : 1 ≤ n) (hnH : n ≤ H) :
    (∑ d ∈ (Icc 1 H).filter (fun d ↦ d ^ 2 ∣ n), (ArithmeticFunction.moebius d : ℝ)) =
      if Squarefree n then 1 else 0 := by
  obtain ⟨a, b, ha, hb, hab, hsa⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < n)
  have hfilt : (Icc 1 H).filter (fun d ↦ d ^ 2 ∣ n) = b.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hd⟩
      rw [← hab] at hd
      exact ⟨(sq_dvd_sq_mul_iff hsa).mp hd, hb.ne'⟩
    · rintro ⟨hd, _⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hb
      have hdb : d ≤ b := Nat.le_of_dvd hb hd
      have hb2 : b ≤ b ^ 2 := by simpa [sq] using Nat.le_mul_of_pos_right b hb
      have hbH : b ≤ H := hb2.trans ((Nat.le_mul_of_pos_right _ ha).trans (hab ▸ hnH))
      refine ⟨⟨hdpos, hdb.trans hbH⟩, ?_⟩
      rw [← hab]
      exact (sq_dvd_sq_mul_iff hsa).mpr hd
  rw [hfilt]
  have hsum : (∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℤ)) =
      (1 : ArithmeticFunction ℤ) b := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
  have hsumR : (∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      ((1 : ArithmeticFunction ℤ) b : ℝ) := by
    exact_mod_cast hsum
  rw [hsumR]
  by_cases hb1 : b = 1
  · subst hb1
    have hsqn : Squarefree n := by simpa [← hab] using hsa
    simp [hsqn]
  · have hnsqn : ¬ Squarefree n := by
      intro hsqn
      have hbdvd : b * b ∣ n := ⟨a, by rw [← hab]; ring⟩
      exact hb1 (Nat.isUnit_iff.mp (hsqn b hbdvd))
    simp [hb1, hnsqn]

private lemma card_filter_sq_dvd (H d : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 H).filter (fun n ↦ d ^ 2 ∣ n)).card = H / d ^ 2 := by
  have hd2pos : 0 < d ^ 2 := pow_pos (by omega : 0 < d) 2
  have heq : (Icc 1 H).filter (fun n ↦ d ^ 2 ∣ n) =
      (Icc 1 (H / d ^ 2)).image (fun k ↦ d ^ 2 * k) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hn1, hnH⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this
        omega
      · exact (Nat.le_div_iff_mul_le hd2pos).mpr (by simpa [Nat.mul_comm] using hnH)
    · rintro ⟨k, ⟨hk1, hkH⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
      · exact Nat.mul_pos hd2pos (by omega)
      · exact (Nat.mul_comm (d ^ 2) k).trans_le ((Nat.le_div_iff_mul_le hd2pos).mp hkH)
  rw [heq, card_image_of_injective _ (mul_right_injective₀ hd2pos.ne')]
  simp

private lemma abs_moebius_le_one (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]

private lemma tendsto_div_sq_div_self (d : ℕ) (hd : 0 < d) :
    Tendsto (fun H : ℕ ↦ ((H / d ^ 2 : ℕ) : ℝ) / (H : ℝ)) atTop (𝓝 (1 / (d : ℝ) ^ 2)) := by
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun H : ℕ ↦ 1 / (d : ℝ) ^ 2 - 1 / (H : ℝ))
    (h := fun _ : ℕ ↦ 1 / (d : ℝ) ^ 2) ?_ tendsto_const_nhds ?_ ?_
  · have h0 : Tendsto (fun H : ℕ ↦ (1 : ℝ) / (H : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  · filter_upwards [eventually_ge_atTop 1] with H hH
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hrem : H < (H / d ^ 2 + 1) * d ^ 2 := by
      have h1 := Nat.div_add_mod H (d ^ 2)
      have h2 := Nat.mod_lt H (pow_pos hd 2)
      nlinarith
    have hremR : (H : ℝ) ≤ (((H / d ^ 2 : ℕ) : ℝ) + 1) * (d : ℝ) ^ 2 := by
      exact_mod_cast hrem.le
    rw [sub_le_iff_le_add]
    have h1 : 1 / (d : ℝ) ^ 2 ≤ (((H / d ^ 2 : ℕ) : ℝ) + 1) / (H : ℝ) := by
      rw [div_le_div_iff₀ hd2 hHpos]
      linarith
    have h2 : (((H / d ^ 2 : ℕ) : ℝ) + 1) / (H : ℝ) =
        ((H / d ^ 2 : ℕ) : ℝ) / (H : ℝ) + 1 / (H : ℝ) := add_div _ _ _
    linarith
  · filter_upwards [eventually_ge_atTop 1] with H hH
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hle : ((H / d ^ 2 : ℕ) : ℝ) * (d : ℝ) ^ 2 ≤ (H : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self H (d ^ 2)
    rw [div_le_div_iff₀ hHpos hd2]
    linarith

private lemma exists_sqf_density :
    ∃ L : ℝ, Tendsto (fun H : ℕ ↦ ((((Icc 1 H).filter Squarefree).card : ℝ) / (H : ℝ)))
      atTop (𝓝 L) := by
  let g (H d : ℕ) : ℝ :=
    if d = 0 then 0 else (ArithmeticFunction.moebius d : ℝ) * ((H / d ^ 2 : ℕ) : ℝ) / (H : ℝ)
  let L : ℝ := ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
  refine ⟨L, ?_⟩
  have hdom : Summable (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  have hbound : ∀ H d : ℕ, ‖g H d‖ ≤ 1 / (d : ℝ) ^ 2 := by
    intro H d
    by_cases hd0 : d = 0
    · simp [g, hd0]
    by_cases hH0 : H = 0
    · simp only [g, hH0, Nat.zero_div, Nat.cast_zero, mul_zero, div_zero, ite_self, norm_zero]
      positivity
    have hdpos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hH0
    simp only [g, hd0, ↓reduceIte, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (H / d ^ 2)), abs_of_pos hHpos]
    have h1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
    have h2 : ((H / d ^ 2 : ℕ) : ℝ) / (H : ℝ) ≤ 1 / (d : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hHpos hdpos]
      have hle : ((H / d ^ 2 : ℕ) : ℝ) * (d : ℝ) ^ 2 ≤ (H : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self H (d ^ 2)
      linarith
    calc
      |(ArithmeticFunction.moebius d : ℝ)| * ((H / d ^ 2 : ℕ) : ℝ) / (H : ℝ)
          = |(ArithmeticFunction.moebius d : ℝ)| * (((H / d ^ 2 : ℕ) : ℝ) / (H : ℝ)) := by
            ring
      _ ≤ 1 * (1 / (d : ℝ) ^ 2) := by
            gcongr
      _ = 1 / (d : ℝ) ^ 2 := one_mul _
  have hlim : ∀ d : ℕ, Tendsto (fun H : ℕ ↦ g H d) atTop
      (𝓝 ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)) := by
    intro d
    by_cases hd0 : d = 0
    · subst hd0
      simp [g]
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have h1 := (tendsto_div_sq_div_self d hdpos).const_mul (ArithmeticFunction.moebius d : ℝ)
    convert h1 using 1
    · ext H
      simp [g, hd0, mul_div_assoc]
    · ring
  have htsum := tendsto_tsum_of_dominated_convergence hdom hlim (Eventually.of_forall hbound)
  refine htsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with H hH
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hfin : ∑' d : ℕ, g H d = ∑ d ∈ Icc 1 H, g H d := by
    refine tsum_eq_sum fun d hd ↦ ?_
    by_cases hd0 : d = 0
    · simp [g, hd0]
    have hdgt : H < d := by
      simp only [mem_Icc, not_and, not_le] at hd
      exact hd (Nat.pos_of_ne_zero hd0)
    have hdiv0 : H / d ^ 2 = 0 := Nat.div_eq_of_lt (by nlinarith)
    simp [g, hd0, hdiv0]
  rw [hfin]
  have hmob : ((((Icc 1 H).filter Squarefree).card : ℝ)) =
      ∑ d ∈ Icc 1 H, (ArithmeticFunction.moebius d : ℝ) * ((H / d ^ 2 : ℕ) : ℝ) := by
    calc
      ((((Icc 1 H).filter Squarefree).card : ℝ))
          = ∑ n ∈ Icc 1 H, if Squarefree n then (1 : ℝ) else 0 := by
            simp [Finset.sum_boole]
      _ = ∑ n ∈ Icc 1 H,
            ∑ d ∈ (Icc 1 H).filter (fun d ↦ d ^ 2 ∣ n), (ArithmeticFunction.moebius d : ℝ) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            exact (sum_moebius_sq_dvd (mem_Icc.mp hn).1 (mem_Icc.mp hn).2).symm
      _ = ∑ n ∈ Icc 1 H,
            ∑ d ∈ Icc 1 H, if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.sum_filter]
      _ = ∑ d ∈ Icc 1 H,
            ∑ n ∈ Icc 1 H, if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 :=
            Finset.sum_comm
      _ = ∑ d ∈ Icc 1 H,
            (((Icc 1 H).filter (fun n ↦ d ^ 2 ∣ n)).card : ℝ) *
              (ArithmeticFunction.moebius d : ℝ) := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ d ∈ Icc 1 H, (ArithmeticFunction.moebius d : ℝ) * ((H / d ^ 2 : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            rw [card_filter_sq_dvd H d (mem_Icc.mp hd).1, mul_comm]
  rw [hmob, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := by have := (mem_Icc.mp hd).1; omega
  simp [g, hd0]

private lemma sqf_twist_ncard (H : ℕ) :
    ({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d}.ncard) =
      2 * ((Icc 1 H).filter Squarefree).card := by
  let P : Set ℤ := (fun n : ℕ ↦ (n : ℤ)) '' ((↑((Icc 1 H).filter Squarefree) : Set ℕ))
  let N : Set ℤ := (fun n : ℕ ↦ -(n : ℤ)) '' ((↑((Icc 1 H).filter Squarefree) : Set ℕ))
  have heq : {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d} = P ∪ N := by
    ext d
    simp only [Set.mem_ofPred_eq, RatEllipticCurve.twistIndexLE, Set.mem_union, P, N,
      Set.mem_image, Finset.mem_coe, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hd0, hdH⟩, hsq⟩
      have hdabs_pos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd0
      have hdabs_le : d.natAbs ≤ H := by
        rw [← Int.natCast_natAbs] at hdH
        exact_mod_cast hdH
      have hsq_nat : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hsq
      rcases lt_or_gt_of_ne hd0 with hlt | hgt
      · right
        refine ⟨d.natAbs, ⟨⟨hdabs_pos, hdabs_le⟩, hsq_nat⟩, ?_⟩
        omega
      · left
        refine ⟨d.natAbs, ⟨⟨hdabs_pos, hdabs_le⟩, hsq_nat⟩, ?_⟩
        omega
    · rintro (⟨n, ⟨⟨hn1, hnH⟩, hsq⟩, rfl⟩ | ⟨n, ⟨⟨hn1, hnH⟩, hsq⟩, rfl⟩)
      · refine ⟨⟨by omega, ?_⟩, Int.squarefree_natCast.mpr hsq⟩
        rw [abs_of_nonneg (by omega)]
        exact_mod_cast hnH
      · refine ⟨⟨by omega, ?_⟩, ?_⟩
        · rw [abs_neg, abs_of_nonneg (by omega)]
          exact_mod_cast hnH
        · exact Int.squarefree_natAbs.mp (by simpa using hsq)
  have hdisj : Disjoint P N := Set.disjoint_left.mpr (by
    rintro _ ⟨n, hn, rfl⟩ ⟨m, hm, hnm⟩
    have hn1 : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
    have hm1 : 1 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
    have hnm' : -(m : ℤ) = (n : ℤ) := hnm
    omega)
  have hPfin : P.Finite := ((Icc 1 H).filter Squarefree).finite_toSet.image _
  have hNfin : N.Finite := ((Icc 1 H).filter Squarefree).finite_toSet.image _
  rw [heq, Set.ncard_union_eq hdisj hPfin hNfin]
  have hPcard : P.ncard = ((Icc 1 H).filter Squarefree).card := by
    dsimp only [P]
    rw [Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset]
  have hNcard : N.ncard = ((Icc 1 H).filter Squarefree).card := by
    have hinj : Function.Injective (fun n : ℕ ↦ -(n : ℤ)) := fun a b hab ↦ by
      have hab' : -(a : ℤ) = -(b : ℤ) := hab
      omega
    dsimp only [N]
    rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  rw [hPcard, hNcard]
  ring

private lemma square_partition_ncard (T : ℤ → Prop)
    (hinvar : ∀ (d : ℤ) (b : ℕ), d ≠ 0 → 0 < b → (T ((b : ℤ) ^ 2 * d) ↔ T d)) (H : ℕ) :
    ({d ∈ RatEllipticCurve.twistIndexLE H | T d}.ncard) =
      ∑ b ∈ Icc 1 H, ({a ∈ RatEllipticCurve.twistIndexLE (H / b ^ 2) | Squarefree a ∧ T a}.ncard) := by
  let A (m : ℕ) : Set ℤ := {a ∈ RatEllipticCurve.twistIndexLE m | Squarefree a ∧ T a}
  let f (b : ℕ) : Set ℤ := (fun a : ℤ ↦ (b : ℤ) ^ 2 * a) '' A (H / b ^ 2)
  have hcov : {d ∈ RatEllipticCurve.twistIndexLE H | T d} = ⋃ b ∈ (↑(Icc 1 H) : Set ℕ), f b := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, mem_Icc, f, Set.mem_image, A]
    constructor
    · rintro ⟨⟨hd0, hdH⟩, hTd⟩
      obtain ⟨a, b, ha0, hbpos, hba, hsqa⟩ := signed_squarefree hd0
      have hdabs : d.natAbs ≤ H := by
        rw [← Int.natCast_natAbs] at hdH
        exact_mod_cast hdH
      have heqabs : d.natAbs = b ^ 2 * a.natAbs := by
        rw [← hba, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have haabs : 0 < a.natAbs := Int.natAbs_pos.mpr ha0
      have hb2pos : 0 < b ^ 2 := pow_pos hbpos 2
      have hbH : b ≤ H := by
        have h1 : b ≤ b ^ 2 := by simpa [sq] using Nat.le_mul_of_pos_right b hbpos
        have h2 : b ^ 2 ≤ b ^ 2 * a.natAbs := Nat.le_mul_of_pos_right _ haabs
        omega
      have haH : |a| ≤ ((H / b ^ 2 : ℕ) : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (Nat.le_div_iff_mul_le hb2pos).mpr
          (by rw [Nat.mul_comm, ← heqabs]; exact hdabs)
      refine ⟨b, ⟨hbpos, hbH⟩, a, ⟨⟨ha0, haH⟩, hsqa, ?_⟩, hba⟩
      exact (hinvar a b ha0 hbpos).mp (hba.symm ▸ hTd)
    · rintro ⟨b, ⟨hb1, _⟩, a, ⟨⟨ha0, haH⟩, _, hTa⟩, rfl⟩
      have hbpos : 0 < b := hb1
      have hb2pos : 0 < b ^ 2 := pow_pos hbpos 2
      have hne : (b : ℤ) ^ 2 * a ≠ 0 := mul_ne_zero (pow_ne_zero 2 (by omega)) ha0
      have habs : |(b : ℤ) ^ 2 * a| ≤ (H : ℤ) := by
        rw [abs_mul, abs_pow, abs_of_nonneg (by omega : (0 : ℤ) ≤ b)]
        have haabs : a.natAbs ≤ H / b ^ 2 := by
          rw [← Int.natCast_natAbs] at haH
          exact_mod_cast haH
        have hmul : b ^ 2 * a.natAbs ≤ H :=
          (Nat.mul_le_mul_left (b ^ 2) haabs).trans (by
            simpa [Nat.mul_comm] using Nat.div_mul_le_self H (b ^ 2))
        rw [← Int.natCast_natAbs]
        exact_mod_cast hmul
      exact ⟨⟨hne, habs⟩, (hinvar a b ha0 hbpos).mpr hTa⟩
  have hdisj : Set.PairwiseDisjoint (↑(Icc 1 H) : Set ℕ) f := by
    intro b₁ hb₁ b₂ hb₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a₁, ⟨⟨ha₁0, _⟩, hsq₁, _⟩, rfl⟩ ⟨a₂, ⟨⟨ha₂0, _⟩, hsq₂, _⟩, hEq⟩
    have h1 : b₁ ^ 2 * a₁.natAbs = b₂ ^ 2 * a₂.natAbs := by
      have := congrArg Int.natAbs hEq
      simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this.symm
    have hsq1' : Squarefree a₁.natAbs := Int.squarefree_natAbs.mpr hsq₁
    have hsq2' : Squarefree a₂.natAbs := Int.squarefree_natAbs.mpr hsq₂
    have h12 : b₁ ∣ b₂ := (sq_dvd_sq_mul_iff hsq2').mp ⟨a₁.natAbs, h1.symm⟩
    have h21 : b₂ ∣ b₁ := (sq_dvd_sq_mul_iff hsq1').mp ⟨a₂.natAbs, h1⟩
    exact hne (Nat.dvd_antisymm h12 h21)
  have hfin : ∀ b ∈ (↑(Icc 1 H) : Set ℕ), (f b).Finite := fun b _ ↦
    ((finite_twistIndexLE (H / b ^ 2)).subset fun _ h ↦ h.1).image _
  rw [hcov]
  have hncard_biUnion : ∀ (s : Finset ℕ),
      Set.PairwiseDisjoint (↑s : Set ℕ) f →
      (∀ b ∈ s, (f b).Finite) →
      (⋃ b ∈ (↑s : Set ℕ), f b).ncard = ∑ b ∈ s, (f b).ncard := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | insert a s ha ih =>
      intro hpd hfs
      rw [Finset.coe_insert] at hpd
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
      have hdisj_a : Disjoint (f a) (⋃ b ∈ (↑s : Set ℕ), f b) :=
        Set.disjoint_iUnion₂_right.mpr fun b hb ↦
          hpd (Set.mem_insert a _) (Set.mem_insert_of_mem a hb) (fun h ↦ ha (h ▸ hb))
      have hfin_s : (⋃ b ∈ (↑s : Set ℕ), f b).Finite :=
        s.finite_toSet.biUnion fun b hb ↦ hfs b (Finset.mem_insert_of_mem hb)
      rw [Set.ncard_union_eq hdisj_a (hfs a (Finset.mem_insert_self a s)) hfin_s]
      rw [ih (hpd.subset (Set.subset_insert a _)) fun b hb ↦ hfs b (Finset.mem_insert_of_mem hb)]
  rw [hncard_biUnion (Icc 1 H) hdisj (fun b hb ↦ hfin b hb)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb0 : (b : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by have := (mem_Icc.mp hb).1; omega)
  exact Set.ncard_image_of_injective _ (mul_right_injective₀ hb0)

private lemma square_saturation_density (T : ℤ → Prop)
    (hinvar : ∀ (d : ℤ) (b : ℕ), d ≠ 0 → 0 < b → (T ((b : ℤ) ^ 2 * d) ↔ T d))
    {β : ℝ}
    (hsqf : Tendsto (fun H : ℕ ↦
      (({a ∈ RatEllipticCurve.twistIndexLE H | Squarefree a ∧ T a}.ncard : ℝ) / (2 * (H : ℝ))))
      atTop (𝓝 β)) :
    Tendsto (fun H : ℕ ↦
      (({d ∈ RatEllipticCurve.twistIndexLE H | T d}.ncard : ℝ) / (2 * (H : ℝ))))
      atTop (𝓝 (β * ∑' b : ℕ, (1 : ℝ) / (b : ℝ) ^ 2)) := by
  let S (m : ℕ) : ℕ := ({a ∈ RatEllipticCurve.twistIndexLE m | Squarefree a ∧ T a}.ncard)
  let h (H b : ℕ) : ℝ := if b = 0 then 0 else (S (H / b ^ 2) : ℝ) / (2 * (H : ℝ))
  have hdom : Summable (fun b : ℕ ↦ (1 : ℝ) / (b : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  have hScard : ∀ m : ℕ, S m ≤ 2 * m := fun m ↦
    (Set.ncard_le_ncard (fun _ hx ↦ hx.1) (finite_twistIndexLE m)).trans_eq
      (RatEllipticCurve.ncard_twistIndexLE m)
  have hbound : ∀ H b : ℕ, ‖h H b‖ ≤ 1 / (b : ℝ) ^ 2 := by
    intro H b
    by_cases hb0 : b = 0
    · simp [h, hb0]
    by_cases hH0 : H = 0
    · simp only [h, hH0, Nat.cast_zero, mul_zero, div_zero, ite_self, norm_zero]
      positivity
    have hb2 : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hH0
    simp only [h, hb0, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ (S (H / b ^ 2) : ℝ) / (2 * (H : ℝ)))]
    have h1 : (S (H / b ^ 2) : ℝ) ≤ 2 * ((H / b ^ 2 : ℕ) : ℝ) := by exact_mod_cast hScard (H / b ^ 2)
    have h2 : ((H / b ^ 2 : ℕ) : ℝ) * (b : ℝ) ^ 2 ≤ (H : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self H (b ^ 2)
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * (H : ℝ)) hb2]
    nlinarith
  have hlim : ∀ b : ℕ, Tendsto (fun H : ℕ ↦ h H b) atTop (𝓝 (β * (1 / (b : ℝ) ^ 2))) := by
    intro b
    by_cases hb0 : b = 0
    · subst hb0
      simp [h]
    have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
    have hdiv_top : Tendsto (fun H : ℕ ↦ H / b ^ 2) atTop atTop :=
      Nat.tendsto_div_const_atTop (pow_ne_zero 2 hb0)
    have h1 := hsqf.comp hdiv_top
    have h2 := tendsto_div_sq_div_self b hbpos
    have hmul := h1.mul h2
    refine hmul.congr' ?_
    filter_upwards [hdiv_top.eventually_ge_atTop 1, eventually_ge_atTop 1] with H hHb hH
    have hHbpos : (0 : ℝ) < ((H / b ^ 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < H / b ^ 2 by omega)
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    simp only [Function.comp_apply, h, hb0, ↓reduceIte, S]
    field_simp [hHbpos.ne', hHpos.ne']
  have htsum := tendsto_tsum_of_dominated_convergence hdom hlim (Eventually.of_forall hbound)
  rw [tsum_mul_left] at htsum
  refine htsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with H hH
  have hfin : ∑' b : ℕ, h H b = ∑ b ∈ Icc 1 H, h H b := by
    refine tsum_eq_sum fun b hb ↦ ?_
    by_cases hb0 : b = 0
    · simp [h, hb0]
    have hbgt : H < b := by
      simp only [mem_Icc, not_and, not_le] at hb
      exact hb (Nat.pos_of_ne_zero hb0)
    have hdiv0 : H / b ^ 2 = 0 := Nat.div_eq_of_lt (by nlinarith)
    have hS0 : S 0 = 0 := by
      have := hScard 0
      omega
    simp [h, hb0, hdiv0, hS0]
  rw [hfin, square_partition_ncard T hinvar H, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb0 : b ≠ 0 := by have := (mem_Icc.mp hb).1; omega
  simp [h, hb0, S]

private lemma hasCorankAtLeast_of_addEquiv {W₁ W₂ : Affine ℚ}
    (e : selmerTwoInf W₁ ≃+ selmerTwoInf W₂) (r : ℕ) :
    hasCorankAtLeast r W₁ ↔ hasCorankAtLeast r W₂ := by
  constructor
  · intro h k hk
    obtain ⟨f, hf⟩ := h k hk
    exact ⟨e.toAddMonoidHom.comp f, e.injective.comp hf⟩
  · intro h k hk
    obtain ⟨f, hf⟩ := h k hk
    exact ⟨e.symm.toAddMonoidHom.comp f, e.symm.injective.comp hf⟩

/-- Square-class invariance of the 2-primary Selmer group under nonzero square scaling. -/
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (d : ℤ) (b : ℕ), d ≠ 0 → 0 < b →
    Nonempty (selmerTwoInf (E.quadraticTwist ((b : ℤ) ^ 2 * d)) ≃+
      selmerTwoInf (E.quadraticTwist d))

/-- Finite-depth exhaustion of corank-zero squarefree twists. -/
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (ε : ℝ), 0 < ε →
    ∃ k : ℕ, 0 < k ∧
      ∀ᶠ H : ℕ in atTop,
        1 / 2 - ε ≤
          (({d ∈ RatEllipticCurve.twistIndexLE H |
            Squarefree d ∧ killedAtDepth k (E.quadraticTwist d)}.ncard : ℝ) /
           ({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d}.ncard : ℝ))

/-- Parity lower bound on positive-corank squarefree twists. -/
def H3 : Prop :=
  ∀ (E : RatEllipticCurve) (ε : ℝ), 0 < ε →
    ∀ᶠ H : ℕ in atTop,
      1 / 2 - ε ≤
        (({d ∈ RatEllipticCurve.twistIndexLE H |
          Squarefree d ∧ hasCorankAtLeast 1 (E.quadraticTwist d)}.ncard : ℝ) /
         ({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d}.ncard : ℝ))

theorem main : H1 → H2 → H3 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1_H3_R1.H1 := by
  intro hinv hexh hpar E
  obtain ⟨L, hL⟩ := exists_sqf_density
  have hSqfLim : Tendsto (fun H : ℕ ↦
      (({a ∈ RatEllipticCurve.twistIndexLE H | Squarefree a}.ncard : ℝ) / (2 * (H : ℝ))))
      atTop (𝓝 L) := by
    refine hL.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with H hH
    rw [sqf_twist_ncard H]
    push_cast
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    field_simp [hHpos.ne']
  have hLmul : L * ∑' b : ℕ, (1 : ℝ) / (b : ℝ) ^ 2 = 1 := by
    have h1 := square_saturation_density (fun _ ↦ True) (fun _ _ _ _ ↦ Iff.rfl) (by
      simpa using hSqfLim)
    have h2 : Tendsto (fun H : ℕ ↦
        (({d ∈ RatEllipticCurve.twistIndexLE H | True}.ncard : ℝ) / (2 * (H : ℝ))))
        atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with H hH
      have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
      have heqT : {d ∈ RatEllipticCurve.twistIndexLE H | True} = RatEllipticCurve.twistIndexLE H := by
        ext; simp
      rw [heqT, RatEllipticCurve.ncard_twistIndexLE]
      push_cast
      field_simp [hHpos.ne']
    exact tendsto_nhds_unique h1 h2
  have hSqfRatio : Tendsto (fun H : ℕ ↦
      (({d ∈ RatEllipticCurve.twistIndexLE H |
        Squarefree d ∧ ¬ hasCorankAtLeast 1 (E.quadraticTwist d)}.ncard : ℝ) /
       ({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d}.ncard : ℝ)))
      atTop (𝓝 (1 / 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk, hlow⟩ := hexh E (ε / 2) (by linarith)
    have hhigh := hpar E (ε / 2) (by linarith)
    have hev := (hlow.and hhigh).and (eventually_ge_atTop 1)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun H hH ↦ ?_⟩
    obtain ⟨⟨h1, h2⟩, hH1⟩ := hN H hH
    set S := {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d}
    set Z := {d ∈ RatEllipticCurve.twistIndexLE H |
      Squarefree d ∧ ¬ hasCorankAtLeast 1 (E.quadraticTwist d)}
    set P := {d ∈ RatEllipticCurve.twistIndexLE H |
      Squarefree d ∧ hasCorankAtLeast 1 (E.quadraticTwist d)}
    set K := {d ∈ RatEllipticCurve.twistIndexLE H |
      Squarefree d ∧ killedAtDepth k (E.quadraticTwist d)}
    have hSfin : S.Finite := (finite_twistIndexLE H).subset fun _ hd ↦ hd.1
    have hSpos : (0 : ℝ) < (S.ncard : ℝ) := by
      have hmem : (1 : ℤ) ∈ S := by
        refine ⟨⟨by decide, ?_⟩, squarefree_one⟩
        simpa using (show (1 : ℤ) ≤ (H : ℤ) by exact_mod_cast hH1)
      have hpos : 0 < S.ncard := (Set.ncard_pos hSfin).mpr ⟨1, hmem⟩
      exact_mod_cast hpos
    have hKZ : K.ncard ≤ Z.ncard := by
      refine Set.ncard_le_ncard (fun d hd ↦ ⟨hd.1, hd.2.1, fun hc ↦ hd.2.2 (hc k hk)⟩)
        (hSfin.subset fun _ hd ↦ ⟨hd.1, hd.2.1⟩)
    have hZP : Z.ncard + P.ncard = S.ncard := by
      have hunion : Z ∪ P = S := by
        ext d
        simp only [Z, P, S, Set.mem_union, Set.mem_ofPred_eq]
        tauto
      have hdisj : Disjoint Z P := Set.disjoint_left.mpr fun _ hz hp ↦ hz.2.2 hp.2.2
      rw [← Set.ncard_union_eq hdisj (hSfin.subset fun _ hd ↦ ⟨hd.1, hd.2.1⟩)
        (hSfin.subset fun _ hd ↦ ⟨hd.1, hd.2.1⟩), hunion]
    have hKZ_div : (K.ncard : ℝ) / (S.ncard : ℝ) ≤ (Z.ncard : ℝ) / (S.ncard : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hKZ) hSpos.le
    have hZP_div : (Z.ncard : ℝ) / (S.ncard : ℝ) + (P.ncard : ℝ) / (S.ncard : ℝ) = 1 := by
      rw [← add_div]
      have hcast : (Z.ncard : ℝ) + (P.ncard : ℝ) = (S.ncard : ℝ) := by exact_mod_cast hZP
      rw [hcast, div_self hSpos.ne']
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hSqfHalfL : Tendsto (fun H : ℕ ↦
      (({a ∈ RatEllipticCurve.twistIndexLE H |
        Squarefree a ∧ ¬ hasCorankAtLeast 1 (E.quadraticTwist a)}.ncard : ℝ) / (2 * (H : ℝ))))
      atTop (𝓝 ((1 / 2) * L)) := by
    have hmul := hSqfRatio.mul hSqfLim
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with H hH
    have hSpos : (0 : ℝ) < ({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d}.ncard : ℝ) := by
      have hSfin : ({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d}).Finite :=
        (finite_twistIndexLE H).subset fun _ hd ↦ hd.1
      have hmem : (1 : ℤ) ∈ {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d} := by
        refine ⟨⟨by decide, ?_⟩, squarefree_one⟩
        simpa using (show (1 : ℤ) ≤ (H : ℤ) by exact_mod_cast hH)
      exact_mod_cast (Set.ncard_pos hSfin).mpr ⟨1, hmem⟩
    field_simp [hSpos.ne']
  have hTinv : ∀ (d : ℤ) (b : ℕ), d ≠ 0 → 0 < b →
      (¬ hasCorankAtLeast 1 (E.quadraticTwist ((b : ℤ) ^ 2 * d)) ↔
        ¬ hasCorankAtLeast 1 (E.quadraticTwist d)) := by
    intro d b hd hb
    obtain ⟨e⟩ := hinv E d b hd hb
    exact not_congr (hasCorankAtLeast_of_addEquiv e 1)
  have hFull := square_saturation_density
    (fun d ↦ ¬ hasCorankAtLeast 1 (E.quadraticTwist d)) hTinv hSqfHalfL
  have hval : (1 / 2 : ℝ) * L * ∑' b : ℕ, (1 : ℝ) / (b : ℝ) ^ 2 = 1 / 2 := by
    rw [mul_assoc, hLmul, mul_one]
  rw [hval] at hFull
  change Tendsto (fun H : ℕ ↦
    (({d ∈ RatEllipticCurve.twistIndexLE H |
      ¬ hasCorankAtLeast 1 (E.quadraticTwist d)}.ncard : ℝ) /
     (RatEllipticCurve.twistIndexLE H).ncard)) atTop (𝓝 (1 / 2))
  refine hFull.congr fun H ↦ ?_
  rw [RatEllipticCurve.ncard_twistIndexLE H]
  push_cast
  rfl

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1_H3_R1_H1_R1
