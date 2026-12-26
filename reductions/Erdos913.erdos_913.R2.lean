import FormalConjectures.ErdosProblems.«913»

-- Reduction Erdos913.erdos_913.R2 of Erdős Problem 913
-- Credit: @Ethant35
/-!
# Two signed divisor estimates for adjacent integers with distinct exponents

Take m = 16 a² b³, with a ≡ 17 and b ≡ 43 modulo 56. If a, b and either
neighbor of m are prime powers, the four prime exponents in the product
are pairwise distinct. This uses both signs and permits higher prime powers.

The weights are normalized von Mangoldt Dirichlet sums. The iterated filter
first sends the upper cutoff to infinity and then the real parameter to 1
from above. For each fixed divisor d coprime to 56, the unit group map
(u,v) ↦ u² v³ has uniform fibers. This gives the exact limiting weight
1 / (φ(56)² φ(d)) for each sign, independently of the lower cutoff T.
The negative Möbius log sum through d = 3 therefore contributes log 3 / φ(56)²
across the two signs. The estimates below concern the signed remainder.
They are open hypotheses. The large divisor estimate retains the parity difficulty.
-/

namespace OMA.R_Erdos913_erdos_913_R2

open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
open ArithmeticFunction.vonMangoldt

/-- The signed contribution for 3 < d and d³ ≤ min(a,b) is eventually nonpositive. -/
def H1 : Prop :=
  ∀ T : ℕ,
    ∀ᶠ z : ℝ × ℕ in ((𝓝[>] (1 : ℝ)).curry atTop),
      let w (a : ℕ) := (z.1 - 1) * (vonMangoldt a / (a : ℝ) ^ z.1)
      let P := (Ico T z.2).filter (fun a : ℕ => (a : ZMod 56) = 17)
      let Q := (Ico T z.2).filter (fun b : ℕ => (b : ZMod 56) = 43)
      let shift (s : Bool) (a b : ℕ) :=
        if s then 16 * a ^ 2 * b ^ 3 + 1 else 16 * a ^ 2 * b ^ 3 - 1
      (∑ s : Bool, ∑ a ∈ P, ∑ b ∈ Q, w a * w b *
        ∑ d ∈ (shift s a b).divisors with 3 < d ∧ d ^ 3 ≤ min a b, (μ d : ℝ) * Real.log d)
        ≤ 0

/-- The complementary contribution is below 1 / φ(56)² frequently in the iterated filter. -/
def H2 : Prop :=
  ∀ T : ℕ,
    ∃ᶠ z : ℝ × ℕ in ((𝓝[>] (1 : ℝ)).curry atTop),
      let w (a : ℕ) := (z.1 - 1) * (vonMangoldt a / (a : ℝ) ^ z.1)
      let P := (Ico T z.2).filter (fun a : ℕ => (a : ZMod 56) = 17)
      let Q := (Ico T z.2).filter (fun b : ℕ => (b : ZMod 56) = 43)
      let shift (s : Bool) (a b : ℕ) :=
        if s then 16 * a ^ 2 * b ^ 3 + 1 else 16 * a ^ 2 * b ^ 3 - 1
      (∑ s : Bool, ∑ a ∈ P, ∑ b ∈ Q, w a * w b *
        ∑ d ∈ (shift s a b).divisors with 3 < d ∧ min a b < d ^ 3, (μ d : ℝ) * Real.log d)
        < 1 / (Nat.totient 56 : ℝ) ^ 2

lemma iterated_limit {α β : Type} {l : Filter α} {m : Filter β}
    {f : α × β → ℝ} {g : α → ℝ} {c : ℝ}
    (hin : ∀ᶠ a in l, Tendsto (fun b => f (a,b)) m (𝓝 (g a)))
    (hout : Tendsto g l (𝓝 c)) :
    Tendsto f (l.curry m) (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_curry_iff]
  filter_upwards [hin, Metric.tendsto_nhds.mp hout (ε/2) (by positivity)] with a ha hca
  filter_upwards [Metric.tendsto_nhds.mp ha (ε/2) (by positivity)] with b hb
  exact lt_of_le_of_lt (dist_triangle _ (g a) _) (by linarith)

-- Adapted from the real-axis calculation in Michael Stoll, Mathlib,
-- NumberTheory/LSeries/PrimesInAP.lean, LSeries_residueClass_lower_bound (Apache 2.0).
lemma residue_formula {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => residueClass a n / (n : ℝ) ^ s)
      ((LFunctionResidueClassAux a s).re + (q.totient : ℝ)⁻¹ / (s - 1)) := by
  have h : LSeriesSummable (fun k : ℕ => (residueClass a k : ℂ)) (s : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re <|
      (abscissaOfAbsConv_residueClass_le_one a).trans_lt (by norm_cast)
  have ht : Summable (fun n : ℕ => residueClass a n / (n : ℝ) ^ s) := by
    apply Complex.summable_ofReal.mp
    apply (show Summable (LSeries.term (fun k : ℕ => (residueClass a k : ℂ)) (s : ℂ)) from h).congr
    intro n
    simp only [LSeries.term, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
    split_ifs with hn
    · simp [hn]
    · rfl
  convert ht.hasSum using 1
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg _),
    Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_sub,
    Complex.ofReal_one]
  simp_rw [← LFunctionResidueClassAux_real ha hs,
    eqOn_LFunctionResidueClassAux ha (show (s : ℂ) ∈ {z : ℂ | 1 < z.re} from hs),
    sub_add_cancel, LSeries, LSeries.term]
  refine tsum_congr (fun n => ?_)
  split_ifs with hn
  · simp [hn]
  · rfl

lemma abel_full {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun z : ℝ × ℕ => ∑ i ∈ range z.2,
      (z.1 - 1) * (residueClass a i / (i : ℝ) ^ z.1))
      ((𝓝[>] (1 : ℝ)).curry atTop) (𝓝 (1 / (q.totient : ℝ))) := by
  have hgt : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s := self_mem_nhdsWithin
  have hs : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1)
      (𝓝[{z : ℂ | 1 ≤ z.re}] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hgt.mono (fun _ h => le_of_lt h)⟩
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (1 : ℝ))
      (Complex.continuous_ofReal.tendsto (1 : ℝ))
  have ha' := (continuousOn_LFunctionResidueClassAux a).continuousWithinAt
    (show (1 : ℂ) ∈ {z : ℂ | 1 ≤ z.re} from by simp)
  have hr : Tendsto (fun s : ℝ => (LFunctionResidueClassAux a s).re) (𝓝[>] 1)
      (𝓝 (LFunctionResidueClassAux a 1).re) :=
    (Complex.continuous_re.tendsto _).comp (ha'.tendsto.comp hs)
  have hz : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (a := (1 : ℝ)) (s := Set.Ioi (1 : ℝ)) tendsto_id).sub
      (tendsto_const_nhds (x := (1 : ℝ))))
  refine iterated_limit (g := fun s : ℝ => (s-1) * (LFunctionResidueClassAux a s).re +
      1 / (q.totient : ℝ)) ?_ ?_
  · filter_upwards [hgt] with s hs
    have he := ((residue_formula ha hs).mul_left (s-1)).tendsto_sum_nat
    rw [mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hs.ne'), ← one_div] at he
    exact he
  · simpa only [zero_mul, zero_add] using (hz.mul hr).add
      (tendsto_const_nhds (x := (1 / (q.totient : ℝ))))

lemma abel_interval {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (T : ℕ) :
    Tendsto (fun z : ℝ × ℕ =>
      ∑ i ∈ (Ico T z.2).filter (fun i : ℕ => (i : ZMod q) = a),
        (z.1 - 1) * (vonMangoldt i / (i : ℝ) ^ z.1))
      ((𝓝[>] (1 : ℝ)).curry atTop) (𝓝 (1 / (q.totient : ℝ))) := by
  have he (i : ℕ) : Tendsto (fun s : ℝ => (s-1) * (residueClass a i / (i : ℝ) ^ s))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    by_cases h : i = 0
    · subst i
      simp
    · have hi : (i : ℝ) ≠ 0 := by exact_mod_cast h
      have hc : ContinuousAt (fun s : ℝ => (s-1) * (residueClass a i / (i : ℝ) ^ s)) 1 :=
        (continuousAt_id.sub continuousAt_const).mul (continuousAt_const.div
          (Real.continuousAt_const_rpow hi) (by simpa using hi))
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (1 : ℝ)) hc.tendsto
  have hsmall : Tendsto (fun z : ℝ × ℕ => ∑ i ∈ range T,
      (z.1 - 1) * (residueClass a i / (i : ℝ) ^ z.1))
      ((𝓝[>] (1 : ℝ)).curry atTop) (𝓝 0) := by
    have hf : Tendsto (fun z : ℝ × ℕ => z.1) ((𝓝[>] (1 : ℝ)).curry atTop) (𝓝[>] 1) := by
      apply tendsto_iff_forall_eventually_mem.mpr
      intro s hs
      rw [eventually_curry_iff]
      exact Filter.Eventually.mono (Filter.eventually_mem_set.mpr hs) (fun _ hx => .of_forall (fun _ => hx))
    simpa only [sum_const_zero, Function.comp_apply] using
      (tendsto_finsetSum (range T) (fun i _ => (he i).comp hf))
  have hh := (abel_full ha).sub hsmall
  rw [sub_zero] at hh
  apply hh.congr'
  rw [Filter.EventuallyEq, eventually_curry_iff]
  filter_upwards with s
  filter_upwards [eventually_ge_atTop T] with X hX
  rw [← sum_range_add_sum_Ico _ hX, add_sub_cancel_left, sum_filter]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs <;> simp

lemma joint_limit {d : ℕ} [NeZero d] (hd : d.Coprime 56) (u : (ZMod d)ˣ)
    (a : ZMod 56) (ha : IsUnit a) (T : ℕ) :
    Tendsto (fun z : ℝ × ℕ =>
      ∑ i ∈ ((Ico T z.2).filter (fun i : ℕ => (i : ZMod 56) = a)).filter
          (fun i : ℕ => (i : ZMod d) = u.val),
        (z.1 - 1) * (vonMangoldt i / (i : ℝ) ^ z.1))
      ((𝓝[>] (1 : ℝ)).curry atTop)
      (𝓝 (1 / ((Nat.totient 56 : ℝ) * d.totient))) := by
  let e := ZMod.chineseRemainder hd.symm
  have hu : IsUnit (e.symm (a,u.val)) := (Prod.isUnit_iff.mpr ⟨ha,u.isUnit⟩).map e.symm
  have h := abel_interval hu T
  rw [Nat.totient_mul hd.symm, Nat.cast_mul] at h
  apply h.congr'
  refine .of_forall (fun z => sum_congr ?_ (fun _ _ => rfl))
  ext i
  simp only [mem_filter]
  have hi : (i : ZMod (56 * d)) = e.symm (a,u.val) ↔
      (i : ZMod 56) = a ∧ (i : ZMod d) = u.val := by
    rw [← e.injective.eq_iff, e.apply_symm_apply, map_natCast]
    exact Prod.ext_iff
  rw [hi, and_assoc]

/-- Changing variables to (uv,v) turns the unit equation into a linear one in v. -/
lemma fibre_size {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (c r : G) :
    (∑ a : G, ∑ b : G, if c * a ^ 2 * b ^ 3 = r then (1 : ℝ) else 0) =
      Fintype.card G := by
  calc
    _ = ∑ b : G, ∑ a : G, if c * a ^ 2 * b ^ 3 = r then (1 : ℝ) else 0 := sum_comm
    _ = ∑ b : G, ∑ x : G, if c * x ^ 2 * b = r then (1 : ℝ) else 0 := by
      refine sum_congr rfl (fun b _ => Fintype.sum_equiv (Equiv.mulRight b) _ _ ?_)
      intro a
      have he : c * a ^ 2 * b ^ 3 = c * (a*b)^2 * b := by
        rw [mul_pow, pow_succ b 2]
        ac_rfl
      change _ = if c * (a*b)^2 * b = r then (1 : ℝ) else 0
      rw [he]
    _ = ∑ x : G, ∑ b : G, if c * x ^ 2 * b = r then (1 : ℝ) else 0 := sum_comm
    _ = ∑ _x : G, (1 : ℝ) := by
      refine sum_congr rfl (fun x _ => ?_)
      calc
        _ = ∑ z : G, if z = r then (1 : ℝ) else 0 :=
          Fintype.sum_equiv (Equiv.mulLeft (c*x^2)) _ _ (fun _ => rfl)
        _ = _ := by simp
    _ = _ := by simp

lemma group_units {d : ℕ} [NeZero d] (P : Finset ℕ) (w : ℕ → ℝ)
    (f : ZMod d → ℝ) (hf : ∀ x, ¬ IsUnit x → f x = 0) :
    (∑ i ∈ P, w i * f i) =
      ∑ u : (ZMod d)ˣ, (∑ i ∈ P.filter (fun i : ℕ => (i : ZMod d) = u.val), w i) * f u := by
  simp_rw [sum_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  by_cases h : IsUnit (i : ZMod d)
  · obtain ⟨u, hu⟩ := h
    rw [sum_eq_single u]
    · simp [hu]
    · intro v _ hv
      have hne : (i : ZMod d) ≠ v.val := fun h => hv (Units.ext (h.symm.trans hu.symm))
      simp [hne]
    · simp
  · rw [hf _ h, mul_zero]
    symm
    refine sum_eq_zero (fun v _ => ?_)
    have hne : (i : ZMod d) ≠ v.val := fun he => h (he.symm ▸ v.isUnit)
    simp [hne]

lemma unit_sum {d : ℕ} [NeZero d] (P Q : Finset ℕ) (w : ℕ → ℝ)
    (c r : (ZMod d)ˣ) :
    (∑ i ∈ P, ∑ j ∈ Q, if c.val * (i : ZMod d) ^ 2 * (j : ZMod d) ^ 3 = r.val
        then w i * w j else 0) =
    ∑ u : (ZMod d)ˣ, ∑ v : (ZMod d)ˣ, (if c * u ^ 2 * v ^ 3 = r then (1 : ℝ) else 0) *
      ((∑ i ∈ P.filter (fun i : ℕ => (i : ZMod d) = u.val), w i) *
       (∑ j ∈ Q.filter (fun j : ℕ => (j : ZMod d) = v.val), w j)) := by
  let delta (x y : ZMod d) : ℝ := if c.val * x ^ 2 * y ^ 3 = r.val then 1 else 0
  have hu (x y : ZMod d) (he : c.val * x ^ 2 * y ^ 3 = r.val) : IsUnit x ∧ IsUnit y := by
    have hh : IsUnit (c.val * x ^ 2 * y ^ 3) := he.symm ▸ r.isUnit
    simp only [IsUnit.mul_iff, isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0),
      isUnit_pow_iff (by decide : (3 : ℕ) ≠ 0)] at hh
    exact ⟨hh.1.2, hh.2⟩
  let F (x : ZMod d) := ∑ j ∈ Q, w j * delta x j
  have he (x : ZMod d) (hx : ¬ IsUnit x) : F x = 0 := by
    refine sum_eq_zero (fun j _ => ?_)
    simp [delta, show c.val * x ^ 2 * (j : ZMod d) ^ 3 ≠ r.val from fun h => hx (hu _ _ h).1]
  calc
    _ = ∑ i ∈ P, w i * F i := by
      refine sum_congr rfl (fun i hi => ?_)
      unfold F
      rw [mul_sum]
      refine sum_congr rfl (fun j hj => ?_)
      unfold delta
      split_ifs <;> simp
    _ = _ := by
      rw [group_units P w F he]
      refine sum_congr rfl (fun u _ => ?_)
      unfold F
      have hdelta (y : ZMod d) (hy : ¬ IsUnit y) : delta u.val y = 0 := by
        exact if_neg (fun h => hy (hu _ _ h).2)
      rw [group_units Q w (delta u.val) hdelta, mul_sum]
      refine sum_congr rfl (fun v _ => ?_)
      have hd : delta u.val v.val = if c * u ^ 2 * v ^ 3 = r then 1 else 0 := by
        simp only [delta, ← Units.val_pow_eq_pow_val, ← Units.val_mul, Units.val_inj]
      rw [hd]
      ring

lemma unit17 : IsUnit (17 : ZMod 56) := by
  simpa using (ZMod.isUnit_iff_coprime 17 56).mpr (by decide)

lemma unit43 : IsUnit (43 : ZMod 56) := by
  simpa using (ZMod.isUnit_iff_coprime 43 56).mpr (by decide)

lemma centre {a b : ℕ} (ha : (a : ZMod 56) = 17) (hb : (b : ZMod 56) = 43) :
    1 < 16 * a ^ 2 * b ^ 3 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact (by decide : (0 : ZMod 56) ≠ 17) (by simpa using ha)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact (by decide : (0 : ZMod 56) ≠ 43) (by simpa using hb)
  have h1 : 0 < a ^ 2 * b ^ 3 := by positivity
  rw [mul_assoc]
  omega

lemma shift_residue {a b : ℕ} (ha : (a : ZMod 56) = 17) (hb : (b : ZMod 56) = 43)
    (s : Bool) :
    let t : ℕ := if s then 16 * a ^ 2 * b ^ 3 + 1 else 16 * a ^ 2 * b ^ 3 - 1
    (t : ZMod 56) = if s then 33 else 31 := by
  have hc := centre ha hb
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hc.le, Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ha, hb] <;> decide

lemma shift_coprime {a b : ℕ} (ha : (a : ZMod 56) = 17) (hb : (b : ZMod 56) = 43)
    (s : Bool) :
    let t : ℕ := if s then 16 * a ^ 2 * b ^ 3 + 1 else 16 * a ^ 2 * b ^ 3 - 1
    t.Coprime 56 := by
  rw [← ZMod.isUnit_iff_coprime, shift_residue ha hb s]
  cases s
  · simpa using (ZMod.isUnit_iff_coprime 31 56).mpr (by decide)
  · simpa using (ZMod.isUnit_iff_coprime 33 56).mpr (by decide)

lemma unit_limit {d : ℕ} [NeZero d] (hd : d.Coprime 56) (T : ℕ) (c r : (ZMod d)ˣ) :
    let w (z : ℝ × ℕ) (a : ℕ) := (z.1 - 1) * (vonMangoldt a / (a : ℝ) ^ z.1)
    let P (z : ℝ × ℕ) := (Ico T z.2).filter (fun a : ℕ => (a : ZMod 56) = 17)
    let Q (z : ℝ × ℕ) := (Ico T z.2).filter (fun b : ℕ => (b : ZMod 56) = 43)
    Tendsto (fun z => ∑ a ∈ P z, ∑ b ∈ Q z,
        if c.val * (a : ZMod d) ^ 2 * (b : ZMod d) ^ 3 = r.val then w z a * w z b else 0)
      ((𝓝[>] (1 : ℝ)).curry atTop) (𝓝 (1 / ((Nat.totient 56 : ℝ) ^ 2 * d.totient))) := by
  intro w P Q
  let t := 1 / ((Nat.totient 56 : ℝ) * d.totient)
  have hsum :
      (∑ u : (ZMod d)ˣ, ∑ v : (ZMod d)ˣ,
        (if c * u ^ 2 * v ^ 3 = r then (1 : ℝ) else 0) * (t*t)) =
        1 / ((Nat.totient 56 : ℝ) ^ 2 * d.totient) := by
    simp_rw [← sum_mul]
    rw [fibre_size c r, ZMod.card_units_eq_totient]
    have hd0 : (d.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
    have h56 : (Nat.totient 56 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (by decide : 0 < 56)).ne'
    unfold t
    field_simp
  rw [← hsum]
  simp_rw [unit_sum _ _ _ c r]
  refine tendsto_finsetSum univ (fun u _ => tendsto_finsetSum univ (fun v _ => ?_))
  exact tendsto_const_nhds.mul
    ((joint_limit hd u 17 unit17 T).mul (joint_limit hd v 43 unit43 T))

/-- Compute both fixed-divisor densities, one sign at a time. -/
lemma divisor_limit {d : ℕ} [NeZero d] (hd : d.Coprime 56) (T : ℕ) (s : Bool) :
    let w (z : ℝ × ℕ) (a : ℕ) := (z.1 - 1) * (vonMangoldt a / (a : ℝ) ^ z.1)
    let P (z : ℝ × ℕ) := (Ico T z.2).filter (fun a : ℕ => (a : ZMod 56) = 17)
    let Q (z : ℝ × ℕ) := (Ico T z.2).filter (fun b : ℕ => (b : ZMod 56) = 43)
    let shift (a b : ℕ) := if s then 16 * a ^ 2 * b ^ 3 + 1 else 16 * a ^ 2 * b ^ 3 - 1
    Tendsto (fun z => ∑ a ∈ P z, ∑ b ∈ Q z, if d ∣ shift a b then w z a * w z b else 0)
      ((𝓝[>] (1 : ℝ)).curry atTop) (𝓝 (1 / ((Nat.totient 56 : ℝ) ^ 2 * d.totient))) := by
  intro w P Q shift
  have hc : Nat.Coprime 16 d := by
    rw [show 16 = 2 ^ 4 from rfl, Nat.coprime_pow_left_iff (by decide)]
    exact Nat.Coprime.of_dvd_left (by decide : 2 ∣ 56) hd.symm
  let c := ZMod.unitOfCoprime 16 hc
  let r : (ZMod d)ˣ := if s then -1 else 1
  apply (unit_limit hd T c r).congr'
  refine .of_forall (fun z => sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => ?_)))
  have hn := centre (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have he : d ∣ shift a b ↔ c.val * (a : ZMod d) ^ 2 * (b : ZMod d) ^ 3 = r.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    cases s <;> simp only [shift, Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hn.le,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, c, r,
      ZMod.coe_unitOfCoprime, Units.val_neg, Units.val_one, sub_eq_zero, add_eq_zero_iff_eq_neg]
  simp only [he, w]

set_option maxRecDepth 2000 in
lemma power_residue (x : ℕ) {e : ℕ}
    (h : ((x : ZMod 56) ^ e = 17 ∨ (x : ZMod 56) ^ e = 31 ∨ (x : ZMod 56) ^ e = 33)) :
    ¬ 2 ∣ e ∧ ¬ 3 ∣ e := by
  have h2 : ∀ u : ZMod 56, u ^ 2 ≠ 17 ∧ u ^ 2 ≠ 31 ∧ u ^ 2 ≠ 33 := by decide
  have h3 : ∀ u : ZMod 56, u ^ 3 ≠ 17 ∧ u ^ 3 ≠ 31 ∧ u ^ 3 ≠ 33 := by decide
  constructor
  · rintro ⟨k, rfl⟩
    rw [mul_comm 2, pow_mul] at h
    exact h.elim (h2 _).1 (fun hh => hh.elim (h2 _).2.1 (h2 _).2.2)
  · rintro ⟨k, rfl⟩
    rw [mul_comm 3, pow_mul] at h
    exact h.elim (h3 _).1 (fun hh => hh.elim (h3 _).2.1 (h3 _).2.2)

lemma separate_bases {p q i j : ℕ} (hp : (p : ZMod 56) ^ i = 17)
    (hq : (q : ZMod 56) ^ j = 43) (hi : ¬ 2 ∣ i) : p ≠ q := by
  rintro rfl
  have hh : (17 : ZMod 56) ^ j = 43 ^ i := by
    rw [← hp, ← hq, ← pow_mul, ← pow_mul, mul_comm]
  obtain ⟨v,hv⟩ := (Nat.not_even_iff_odd.mp (fun he => hi he.two_dvd))
  rw [hv, pow_succ, pow_mul, show (43 : ZMod 56)^2 = 1 from by decide, one_pow, one_mul] at hh
  have hm := congrArg (ZMod.castHom (by decide : 8 ∣ 56) (ZMod 8)) hh
  rw [map_pow, map_ofNat, map_ofNat, show (17 : ZMod 8) = 1 from by decide, one_pow] at hm
  exact (by decide : (1 : ZMod 8) ≠ 43) hm

lemma distinct_four {p q r i j k : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (_hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hi2 : ¬2 ∣ i) (hi3 : ¬3 ∣ i) (hk2 : ¬2 ∣ k) (hk3 : ¬3 ∣ k)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    let m := 2^4 * p^(i*2) * q^(j*3) * r^k
    Set.InjOn m.factorization m.primeFactors := by
  intro m
  have hf : m.factorization = Finsupp.single 2 4 + Finsupp.single p (i*2) +
      Finsupp.single q (j*3) + Finsupp.single r k := by
    have hpp := hp.pos
    have hqp := hq.pos
    have hrp := hr.pos
    unfold m
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity), Nat.prime_two.factorization_pow,
      hp.factorization_pow, hq.factorization_pow, hr.factorization_pow]
  have hs : m.primeFactors = {2,p,q,r} := by
    have hpp := hp.pos
    have hqp := hq.pos
    have hrp := hr.pos
    unfold m
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
      Nat.primeFactors_prime_pow (by omega) hp,
      Nat.primeFactors_prime_pow (by omega) hq, Nat.primeFactors_prime_pow hk.ne' hr]
    ext x
    simp only [mem_union, mem_singleton, mem_insert]
    tauto
  rw [hf, hs]
  intro x hx y hy h
  simp only [Finset.mem_coe, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp_all only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, if_true,
      Ne.symm hp2, Ne.symm hq2, Ne.symm hr2,
      Ne.symm hpq, Ne.symm hpr, Ne.symm hqr, if_false, add_zero, zero_add] <;> omega

/-- A prime-power neighbor gives a witness whose size grows with a. -/
lemma shift_transfer {a b : ℕ} (ha : (a : ZMod 56) = 17) (hb : (b : ZMod 56) = 43)
    (s : Bool) (hpa : IsPrimePow a) (hpb : IsPrimePow b)
    (ht : IsPrimePow (if s then 16 * a ^ 2 * b ^ 3 + 1 else 16 * a ^ 2 * b ^ 3 - 1)) :
    ∃ n : ℕ, a ≤ n + 1 ∧
      Set.InjOn (n * (n+1)).factorization (n * (n+1)).primeFactors := by
  let x := 16 * a ^ 2 * b ^ 3
  let t := if s then x + 1 else x - 1
  have hx : 1 < x := centre ha hb
  obtain ⟨p,i,hp,hi,hpi⟩ := (isPrimePow_nat_iff a).mp hpa
  obtain ⟨q,j,hq,hj,hqj⟩ := (isPrimePow_nat_iff b).mp hpb
  obtain ⟨r,k,hr,hk,hrk⟩ := (isPrimePow_nat_iff t).mp ht
  have hpa' : (p : ZMod 56)^i = 17 := by rwa [← Nat.cast_pow, hpi]
  have hqb' : (q : ZMod 56)^j = 43 := by rwa [← Nat.cast_pow, hqj]
  have hrt : (r : ZMod 56)^k = 31 ∨ (r : ZMod 56)^k = 33 := by
    rw [← Nat.cast_pow, hrk]
    have hh : (t : ZMod 56) = if s then 33 else 31 := shift_residue ha hb s
    rw [hh]
    cases s <;> simp
  obtain ⟨hi2,hi3⟩ := power_residue p (Or.inl hpa')
  obtain ⟨hk2,hk3⟩ := power_residue r (Or.inr hrt)
  have hpq := separate_bases hpa' hqb' hi2
  have hpd : p ∣ a := hpi ▸ dvd_pow_self p hi.ne'
  have hqd : q ∣ b := hqj ▸ dvd_pow_self q hj.ne'
  have hrd : r ∣ t := hrk ▸ dvd_pow_self r hk.ne'
  have hp2 : p ≠ 2 := by
    have hu := (ZMod.isUnit_iff_coprime a 56).mp (ha.symm ▸ unit17)
    exact (Nat.coprime_primes hp Nat.prime_two).mp
      (Nat.Coprime.of_dvd hpd (by decide : 2 ∣ 56) hu)
  have hq2 : q ≠ 2 := by
    have hu := (ZMod.isUnit_iff_coprime b 56).mp (hb.symm ▸ unit43)
    exact (Nat.coprime_primes hq Nat.prime_two).mp
      (Nat.Coprime.of_dvd hqd (by decide : 2 ∣ 56) hu)
  have hr2 : r ≠ 2 := (Nat.coprime_primes hr Nat.prime_two).mp
    (Nat.Coprime.of_dvd hrd (by decide : 2 ∣ 56) (shift_coprime ha hb s))
  have hxt : x.Coprime t := by
    unfold t
    split
    · simp
    · exact (Nat.coprime_self_sub_right hx.le).mpr (Nat.coprime_one_right _)
  have hax : a ∣ x := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self a (by decide : (2 : ℕ) ≠ 0)) _) _
  have hbx : b ∣ x := dvd_mul_of_dvd_right (dvd_pow_self b (by decide : (3 : ℕ) ≠ 0)) _
  have hpr : p ≠ r := (Nat.coprime_primes hp hr).mp (Nat.Coprime.of_dvd (hpd.trans hax) hrd hxt)
  have hqr : q ≠ r := (Nat.coprime_primes hq hr).mp (Nat.Coprime.of_dvd (hqd.trans hbx) hrd hxt)
  have hgood : Set.InjOn (x * t).factorization (x * t).primeFactors := by
    have he : x * t = 2^4 * p^(i*2) * q^(j*3) * r^k := by
      rw [pow_mul, pow_mul q, hpi, hqj, hrk]
      rfl
    rw [he]
    exact distinct_four hp hq hr hi hj hk hi2 hi3 hk2 hk3 hp2 hq2 hr2 hpq hpr hqr
  have hle := Nat.le_of_dvd (show 0 < x by omega) hax
  cases s
  · refine ⟨x-1, by omega, ?_⟩
    rw [Nat.sub_add_cancel hx.le, mul_comm (x-1)]
    exact hgood
  · exact ⟨x, by omega, hgood⟩

-- Weighted two-variable adaptation of the divisor split in the following lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/reductions/PrimesAndPerfectSquares.infinite_prime_sq_add_one.R2.lean#L20-L44 (via LTS Wiki)
lemma short_identity (D t : ℕ) (ht : 0 < t) (hc : t.Coprime 56) :
    (∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime 56),
      if d ∣ t then -((μ d : ℝ) * Real.log d) else 0) =
      vonMangoldt t + ∑ d ∈ t.divisors with D < d, (μ d : ℝ) * Real.log d := by
  have hs : ((Icc 1 D).filter (fun d => d.Coprime 56)).filter (fun d => d ∣ t) =
      t.divisors.filter (fun d => d ≤ D) := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2, ht.ne'⟩, h.1.1.2⟩,
      fun h => ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1.1 ht, h.2⟩, Nat.Coprime.of_dvd_left h.1.1 hc⟩, h.1.1⟩⟩
  rw [← sum_filter, hs, sum_neg_distrib]
  have hh := sum_filter_add_sum_filter_not t.divisors (fun d => d ≤ D)
    (fun d => (μ d : ℝ) * Real.log d)
  simp only [not_le] at hh
  have he : (∑ d ∈ t.divisors, (μ d : ℝ) * Real.log d) = -vonMangoldt t :=
    sum_moebius_mul_log_eq
  linarith

lemma double_split (P Q : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ) (D : ℕ)
    (hf : ∀ a ∈ P, ∀ b ∈ Q, 0 < f a b ∧ (f a b).Coprime 56) :
    (∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime 56), -((μ d : ℝ) * Real.log d) *
      ∑ a ∈ P, ∑ b ∈ Q, if d ∣ f a b then w a * w b else 0) =
    ∑ a ∈ P, ∑ b ∈ Q, w a * w b *
      (vonMangoldt (f a b) + ∑ d ∈ (f a b).divisors with D < d, (μ d : ℝ) * Real.log d) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun a ha => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun b hb => ?_)
  obtain ⟨ht,hc⟩ := hf a ha b hb
  rw [← short_identity D (f a b) ht hc, mul_sum]
  refine sum_congr rfl (fun d _ => ?_)
  split_ifs <;> ring

lemma mass_three :
    1 < (∑ d ∈ (Icc 1 3).filter (fun d : ℕ => d.Coprime 56),
      -((μ d : ℝ) * Real.log d) / (d.totient : ℝ)) +
        (∑ d ∈ (Icc 1 3).filter (fun d : ℕ => d.Coprime 56),
      -((μ d : ℝ) * Real.log d) / (d.totient : ℝ)) := by
  have he : (Icc 1 3).filter (fun d : ℕ => d.Coprime 56) = {1,3} := by decide
  rw [he, sum_insert (by decide : (1:ℕ) ∉ ({3} : Finset ℕ)), sum_singleton]
  have hm : μ 3 = -1 := moebius_apply_prime (by decide)
  have ht : Nat.totient 3 = 2 := by decide
  norm_num [hm, ht]
  linarith [Real.log_three_gt_d9]

lemma complementary (t a b : ℕ) :
    (∑ d ∈ t.divisors with 3 < d, (μ d : ℝ) * Real.log d) =
    (∑ d ∈ t.divisors with 3 < d ∧ d ^ 3 ≤ min a b, (μ d : ℝ) * Real.log d) +
    (∑ d ∈ t.divisors with 3 < d ∧ min a b < d ^ 3, (μ d : ℝ) * Real.log d) := by
  have h := sum_filter_add_sum_filter_not (t.divisors.filter (fun d => 3 < d))
    (fun d => d ^ 3 ≤ min a b) (fun d => (μ d : ℝ) * Real.log d)
  simpa only [filter_filter, not_le] using h.symm

lemma full_tail (h1 : H1) (h2 : H2) (T : ℕ) :
    ∃ᶠ z : ℝ × ℕ in ((𝓝[>] (1 : ℝ)).curry atTop),
      let w (a : ℕ) := (z.1 - 1) * (vonMangoldt a / (a : ℝ) ^ z.1)
      let P := (Ico T z.2).filter (fun a : ℕ => (a : ZMod 56) = 17)
      let Q := (Ico T z.2).filter (fun b : ℕ => (b : ZMod 56) = 43)
      let shift (s : Bool) (a b : ℕ) :=
        if s then 16 * a ^ 2 * b ^ 3 + 1 else 16 * a ^ 2 * b ^ 3 - 1
      (∑ s : Bool, ∑ a ∈ P, ∑ b ∈ Q, w a * w b *
        ∑ d ∈ (shift s a b).divisors with 3 < d, (μ d : ℝ) * Real.log d)
        < 1 / (Nat.totient 56 : ℝ) ^ 2 := by
  refine ((h2 T).and_eventually (h1 T)).mono ?_
  rintro z ⟨hbig, hsmall⟩
  dsimp only at hsmall hbig ⊢
  have hsum := add_lt_add_of_le_of_lt hsmall hbig
  rw [zero_add] at hsum
  refine lt_of_eq_of_lt ?_ hsum
  simp_rw [← sum_add_distrib]
  refine sum_congr rfl (fun s _ => sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_)))
  rw [← mul_add, ← complementary]

/-- Any fixed cutoff with sufficient mass gives a uniform lower bound for each fixed T. -/
lemma short_large (D T : ℕ) (hD :
    let mass := ∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime 56),
      -((μ d : ℝ) * Real.log d) / (d.totient : ℝ)
    1 < mass + mass) :
    ∀ᶠ z : ℝ × ℕ in ((𝓝[>] (1 : ℝ)).curry atTop),
      let w (a : ℕ) := (z.1 - 1) * (vonMangoldt a / (a : ℝ) ^ z.1)
      let P := (Ico T z.2).filter (fun a : ℕ => (a : ZMod 56) = 17)
      let Q := (Ico T z.2).filter (fun b : ℕ => (b : ZMod 56) = 43)
      let shift (s : Bool) (a b : ℕ) :=
        if s then 16 * a ^ 2 * b ^ 3 + 1 else 16 * a ^ 2 * b ^ 3 - 1
      1 / (Nat.totient 56 : ℝ) ^ 2 <
        ∑ s : Bool, ∑ a ∈ P, ∑ b ∈ Q, w a * w b *
          (vonMangoldt (shift s a b) +
            ∑ d ∈ (shift s a b).divisors with D < d, (μ d : ℝ) * Real.log d) := by
  let w (z : ℝ × ℕ) (a : ℕ) := (z.1 - 1) * (vonMangoldt a / (a : ℝ) ^ z.1)
  let P (z : ℝ × ℕ) := (Ico T z.2).filter (fun a : ℕ => (a : ZMod 56) = 17)
  let Q (z : ℝ × ℕ) := (Ico T z.2).filter (fun b : ℕ => (b : ZMod 56) = 43)
  let shift (s : Bool) (a b : ℕ) :=
    if s then 16 * a ^ 2 * b ^ 3 + 1 else 16 * a ^ 2 * b ^ 3 - 1
  let J := (Icc 1 D).filter (fun d => d.Coprime 56)
  let mass := ∑ d ∈ J, -((μ d : ℝ) * Real.log d) / (d.totient : ℝ)
  let R := (Nat.totient 56 : ℝ) ^ 2
  let F (s : Bool) (z : ℝ × ℕ) := ∑ d ∈ J, -((μ d : ℝ) * Real.log d) *
    ∑ a ∈ P z, ∑ b ∈ Q z, if d ∣ shift s a b then w z a * w z b else 0
  have hlim (s : Bool) : Tendsto (F s) ((𝓝[>] (1 : ℝ)).curry atTop) (𝓝 (mass / R)) := by
    unfold mass F
    rw [sum_div]
    refine tendsto_finsetSum J (fun d hd => ?_)
    have hpos : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    let _ : NeZero d := ⟨by omega⟩
    have he : -((μ d : ℝ) * Real.log d) / (d.totient : ℝ) / R =
        -((μ d : ℝ) * Real.log d) * (1 / ((Nat.totient 56 : ℝ)^2 * d.totient)) := by
      unfold R
      ring
    rw [he]
    exact tendsto_const_nhds.mul (divisor_limit (mem_filter.mp hd).2 T s)
  have hR : 0 < R := by
    have hh : 0 < (Nat.totient 56 : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by decide : 0 < 56)
    exact sq_pos_of_pos hh
  have hlarge : 1 / R < mass / R + mass / R := by
    rw [← add_div, div_lt_div_iff_of_pos_right hR]
    exact hD
  filter_upwards [((hlim true).add (hlim false)).eventually_const_lt hlarge] with z hz
  have hsplit (s : Bool) := double_split (P z) (Q z) (w z) (shift s) D (by
    intro a ha b hb
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    have h := centre h1 h2
    refine ⟨?_, shift_coprime h1 h2 s⟩
    unfold shift
    split <;> omega)
  change 1 / R < F true z + F false z at hz
  unfold F J at hz
  rw [hsplit true, hsplit false] at hz
  dsimp only
  rw [Fintype.sum_bool]
  exact hz

theorem main : H1 → H2 → type_of% @Erdos913.erdos_913 := by
  intro h1 h2
  apply Set.infinite_iff_exists_gt.mpr
  intro M
  let T := M + 2
  obtain ⟨z, ht, hs⟩ := ((full_tail h1 h2 T).and_eventually
    (short_large 3 T mass_three)).exists
  by_contra hnone
  apply (not_lt_of_ge ht.le)
  refine lt_of_lt_of_eq hs ?_
  let w (a : ℕ) := (z.1 - 1) * (vonMangoldt a / (a : ℝ) ^ z.1)
  let P := (Ico T z.2).filter (fun a : ℕ => (a : ZMod 56) = 17)
  let Q := (Ico T z.2).filter (fun b : ℕ => (b : ZMod 56) = 43)
  let shift (s : Bool) (a b : ℕ) :=
    if s then 16 * a ^ 2 * b ^ 3 + 1 else 16 * a ^ 2 * b ^ 3 - 1
  refine sum_congr rfl (fun s _ => sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => ?_)))
  have hz : w a * w b * vonMangoldt (shift s a b) = 0 := by
    by_cases hpa : IsPrimePow a
    · by_cases hpb : IsPrimePow b
      · have he : ¬ IsPrimePow (shift s a b) := by
          intro he
          obtain ⟨n, hn, hg⟩ :=
            shift_transfer (mem_filter.mp ha).2 (mem_filter.mp hb).2 s hpa hpb he
          have hma : M + 2 ≤ a := (mem_Ico.mp (mem_filter.mp ha).1).1
          exact hnone ⟨n, hg, by omega⟩
        rw [vonMangoldt_eq_zero_iff.mpr he, mul_zero]
      · simp [w, vonMangoldt_eq_zero_iff.mpr hpb]
    · simp [w, vonMangoldt_eq_zero_iff.mpr hpa]
  rw [mul_add]
  exact (congrArg (fun x => x + _) hz).trans (zero_add _)

end OMA.R_Erdos913_erdos_913_R2
