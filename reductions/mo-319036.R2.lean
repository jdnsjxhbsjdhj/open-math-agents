import OMAStatements.S_mo_319036

/-!
# Integral powers via a finite search over rational similarity classes

A monic factor of the characteristic polynomial of a root has small coefficients
even if the root itself has unbounded entries. A rational decomposition into
cyclic summands then gives a small integral representative of the root up to
rational conjugation. This works in every dimension, including for singular
matrices.

Two algorithmic questions remain. H1 asks for a rational similarity test with
a witness. H2 asks for an integral representative under the centralizer of a
given integral matrix M, for a rational matrix X satisfying X^k = M. Each
input exponent comes from a finite computable search. One never needs a bound
on entries of an integral root in the original coordinates.

Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
SPDX-License-Identifier: Apache-2.0
Source: https://mathoverflow.net/questions/319036
-/

namespace OMA.R_mo_319036_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/112032
-- Credit: @UlteriorAI, mo-319036.R1, Apache-2.0.
-- The following lemmas through bounded_decision reproduce the prime exponent
-- bound and finite search from R1. The namespace has changed. François Brunault
-- suggested the Mahler measure argument in the MathOverflow discussion.
open Polynomial

variable {n : ℕ}

/-- Frobenius for commuting matrices turns nilpotence into an entrywise divisibility test. -/
private theorem mod_prime_period (A : Matrix (Fin n) (Fin n) ℤ) {p d : ℕ}
    (hp : p.Prime) (hn : n ≤ p) (h : (A ^ d - A) ^ n = 0) (i j : Fin n) :
    (p : ℤ) ∣ (((A ^ p) ^ d - A ^ p) i j) := by
  let : Nonempty (Fin n) := ⟨i⟩
  let : Fact p.Prime := ⟨hp⟩
  let f := (Int.castRingHom (ZMod p)).mapMatrix (m := Fin n)
  have hzero := congrArg f (pow_eq_zero_of_le hn h)
  simp only [map_pow, map_sub, map_zero] at hzero
  rw [sub_pow_char_of_commute p ((Commute.refl (f A)).pow_left d),
    pow_right_comm (f A) d p] at hzero
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have heq : f ((A ^ p) ^ d - A ^ p) = 0 := by simpa only [map_pow, map_sub] using hzero
  exact congrFun (congrFun heq i) j

/-- Cayley–Hamilton accounts for all Jordan blocks, including blocks at zero. -/
private theorem nilpotent_of_spectral_period (A : Matrix (Fin n) (Fin n) ℤ)
    (hn : 0 < n) (d : ℕ)
    (h : ∀ z ∈ spectrum ℂ ((Int.castRingHom ℂ).mapMatrix A), z ^ d = z) :
    (A ^ d - A) ^ n = 0 := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let f := (Int.castRingHom ℂ).mapMatrix (m := Fin n)
  let B := (f A) ^ d - f A
  have hspec : ∀ z ∈ spectrum ℂ B, z = 0 := by
    have hmap := spectrum.map_polynomial_aeval_of_nonempty (f A) (X ^ d - X : ℂ[X])
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (f A))
    simp only [map_sub, map_pow, aeval_X, eval_sub, eval_pow, eval_X] at hmap
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hmap.le hz
    exact sub_eq_zero.mpr (h x hx)
  have hroots : B.charpoly.roots = Multiset.replicate n 0 := by
    have hc : B.charpoly.roots.card = n := by
      rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, B.charpoly_natDegree_eq_dim,
        Fintype.card_fin]
    refine (Multiset.eq_replicate_card.mpr ?_).trans (congrArg (fun m => Multiset.replicate m 0) hc)
    exact fun z hz => hspec z (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hz))
  have hchar : B.charpoly = X ^ n := by
    simpa [hroots] using (IsAlgClosed.splits B.charpoly).eq_prod_roots_of_monic B.charpoly_monic
  have hzero := B.aeval_self_charpoly
  rw [hchar, map_pow, aeval_X] at hzero
  apply Matrix.map_injective (Int.castRingHom ℂ).injective_int
  change f ((A ^ d - A) ^ n) = f 0
  simpa only [map_pow, map_sub, map_zero] using hzero

private theorem measure_le_of_spectrum (A : Matrix (Fin n) (Fin n) ℤ)
    {b : ℝ} (hb : 1 ≤ b)
    (h : ∀ z ∈ spectrum ℂ ((Int.castRingHom ℂ).mapMatrix A), ‖z‖ ≤ b) :
    (A.charpoly.map (Int.castRingHom ℂ)).mahlerMeasure ≤ b ^ n := by
  let B := (Int.castRingHom ℂ).mapMatrix A
  have hc : B.charpoly = A.charpoly.map (Int.castRingHom ℂ) := A.charpoly_map _
  rw [← hc, mahlerMeasure_eq_leadingCoeff_mul_prod_roots, B.charpoly_monic.leadingCoeff,
    norm_one, one_mul]
  have hprod (s : Multiset ℂ) (hs : ∀ x ∈ s, ‖x‖ ≤ b) :
      (s.map (fun x => max 1 ‖x‖)).prod ≤ b ^ s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      refine mul_le_mul (max_le hb (hs x (Multiset.mem_cons_self ..)))
        (ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))) ?_ (by linarith)
      apply Multiset.prod_nonneg
      simp
  have he := hprod B.charpoly.roots fun z hz => h z (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hz))
  simpa only [← (IsAlgClosed.splits _).natDegree_eq_card_roots, B.charpoly_natDegree_eq_dim,
    Fintype.card_fin] using he

/-- For all integral matrices of a given dimension, either a dimension-dependent
polynomial in the matrix is nilpotent or some eigenvalue grows at a uniform rate. -/
private theorem uniform_alternative (n : ℕ) (hn : 0 < n) :
    ∃ d t : ℕ, 1 < d ∧ ∀ A : Matrix (Fin n) (Fin n) ℤ,
      (A ^ d - A) ^ n = 0 ∨
        ∃ z ∈ spectrum ℂ ((Int.castRingHom ℂ).mapMatrix A), 1 < ‖z‖ ∧ 2 ≤ ‖z‖ ^ t := by
  classical
  let P : Set ℤ[X] := {q | q.natDegree ≤ n ∧ (q.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (2 : ℝ) ^ n}
  have hf : P.Finite := by
    simpa [P] using Polynomial.finite_mahlerMeasure_le n ((2 : NNReal) ^ n)
  let S : Set ℂ := ⋃ q ∈ P, {z | z ∈ q.aroots ℂ}
  have hs : S.Finite := hf.biUnion fun q _ => (q.aroots ℂ).finite_toSet
  have htime (z : ℂ) : ∃ k : ℕ, 1 < ‖z‖ → 2 ≤ ‖z‖ ^ k := by
    by_cases h : 1 < ‖z‖
    · obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h).eventually_ge_atTop 2).exists
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun hz => (h hz).elim⟩
  choose time htime using htime
  let t := hs.toFinset.sup time + 1
  let l := (hs.toFinset.sup orderOf).factorial
  refine ⟨l + 1, t, Nat.lt_succ_of_le (Nat.factorial_pos _), ?_⟩
  intro A
  let B := (Int.castRingHom ℂ).mapMatrix A
  have hroot {z : ℂ} (hz : z ∈ spectrum ℂ B) : z ∈ A.charpoly.aroots ℂ := by
    change z ∈ (A.charpoly.map (Int.castRingHom ℂ)).roots
    rw [← A.charpoly_map]
    exact (mem_roots B.charpoly_monic.ne_zero).mpr (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz)
  by_cases htwo : ∀ z ∈ spectrum ℂ B, ‖z‖ ≤ 2
  · have hP : A.charpoly ∈ P := ⟨by simp [A.charpoly_natDegree_eq_dim], measure_le_of_spectrum A (by norm_num) htwo⟩
    have hS {z : ℂ} (hz : z ∈ spectrum ℂ B) : z ∈ hs.toFinset := by
      apply hs.mem_toFinset.mpr
      exact Set.mem_iUnion.mpr ⟨A.charpoly, Set.mem_iUnion.mpr ⟨hP, hroot hz⟩⟩
    by_cases hone : ∀ z ∈ spectrum ℂ B, ‖z‖ ≤ 1
    · left
      have hm : (A.charpoly.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
        exact le_antisymm (by simpa using measure_le_of_spectrum A le_rfl hone)
          (Polynomial.one_le_mahlerMeasure_of_ne_zero A.charpoly_monic.ne_zero)
      apply nilpotent_of_spectral_period A hn
      intro z hz
      by_cases hz0 : z = 0
      · simp [hz0]
      have hfin := isOfFinOrder_iff_pow_eq_one.mpr
        (Polynomial.pow_eq_one_of_mahlerMeasure_eq_one hm hz0 (hroot hz))
      have hdvd : orderOf z ∣ l := Nat.dvd_factorial hfin.orderOf_pos (Finset.le_sup (hS hz))
      rw [pow_succ, orderOf_dvd_iff_pow_eq_one.mp hdvd, one_mul]
    · push Not at hone
      obtain ⟨z, hz, hg⟩ := hone
      exact Or.inr ⟨z, hz, hg, (htime z hg).trans
        (pow_le_pow_right₀ hg.le (Nat.le_succ_of_le (Finset.le_sup (hS hz))))⟩
  · push Not at htwo
    obtain ⟨z, hz, hg⟩ := htwo
    have hg' : 1 < ‖z‖ := by linarith
    exact Or.inr ⟨z, hz, hg', hg.le.trans (le_self_pow₀ hg'.le (Nat.succ_ne_zero _))⟩

private theorem spectrum_bound (M : Matrix (Fin n) (Fin n) ℤ) {b : ℕ}
    (hb : ∀ i j, (M i j).natAbs ≤ b) {z : ℂ}
    (hz : z ∈ spectrum ℂ ((Int.castRingHom ℂ).mapMatrix M)) : ‖z‖ ≤ (((n + 1) * b : ℕ) : ℝ) := by
  let B := (Int.castRingHom ℂ).mapMatrix M
  have hentry (i j : Fin n) : ‖B i j‖ ≤ (b : ℝ) := by
    change ‖((M i j : ℤ) : ℂ)‖ ≤ (b : ℝ)
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hb i j
  have he : Module.End.HasEigenvalue B.toLin' z :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr (by simpa only [Matrix.spectrum_toLin'] using hz)
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball he
  rw [Metric.mem_closedBall, dist_eq_norm] at hk
  let s := Finset.univ.erase k
  have hsum : ∑ j ∈ s, ‖B k j‖ ≤ (n : ℝ) * b := calc
    _ ≤ ∑ _j ∈ s, (b : ℝ) := Finset.sum_le_sum (fun j _ => hentry k j)
    _ = (s.card : ℝ) * b := by simp
    _ ≤ (n : ℝ) * b := by
      gcongr
      exact_mod_cast (show s.card ≤ n by simpa using s.card_le_univ)
  push_cast
  linarith [norm_sub_norm_le z (B k k), hentry k k, hk.trans hsum]

private theorem entry_pow_bound (M : Matrix (Fin n) (Fin n) ℤ) {b : ℕ}
    (hb : ∀ i j, (M i j).natAbs ≤ b) (k : ℕ) (i j : Fin n) :
    ((M ^ k) i j).natAbs ≤ (n * b + 1) ^ k := by
  induction k generalizing i j with
  | zero => by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc
      _ ≤ ∑ a, ((M ^ k) i a * M a j).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _a : Fin n, (n * b + 1) ^ k * b := by
        apply Finset.sum_le_sum
        intro a _
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (ih i a) (hb a j)
      _ = n * ((n * b + 1) ^ k * b) := by simp
      _ = (n * b + 1) ^ k * (n * b) := by ring
      _ ≤ (n * b + 1) ^ (k + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem computable_height (n : ℕ) :
    ∃ H : (Fin n → Fin n → ℤ) → ℕ, Computable H ∧ ∀ M i j, (M i j).natAbs ≤ H M := by
  let a (i j : Fin n) (M : Fin n → Fin n → ℤ) := Encodable.encode (M i j)
  have ha (i j : Fin n) : Computable (a i j) := Computable.encode.comp
    (Computable.fin_app.comp (Computable.fin_app.comp Computable.id (Computable.const i))
      (Computable.const j))
  have hsum {ι : Type} (s : Finset ι) (f : ι → (Fin n → Fin n → ℤ) → ℕ)
      (hf : ∀ i, Computable (f i)) : Computable (fun M => ∑ i ∈ s, f i M) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (Computable.const (α := Fin n → Fin n → ℤ) 0)
    | insert i s hi ih => simpa [hi] using Primrec.nat_add.to_comp.comp (hf i) ih
  refine ⟨fun M => ∑ i, ∑ j, a i j M, hsum _ _ (fun i => hsum _ _ (ha i)), ?_⟩
  intro M i j
  have habs (x : ℤ) : x.natAbs ≤ Encodable.encode x := by
    cases x with
    | ofNat m => change m ≤ 2 * m; omega
    | negSucc m => change m + 1 ≤ 2 * m + 1; omega
  exact (habs (M i j)).trans <| (Finset.single_le_sum (f := fun u => a i u M)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans <| Finset.single_le_sum
    (f := fun v => ∑ u, a v u M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem prime_root_of_power {S : Type*} [Monoid S] (A : S) (k : ℕ) (hk : 1 < k) :
    ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ ∃ B : S, B ^ p = A ^ k := by
  refine ⟨k.minFac, Nat.minFac_prime (by omega), Nat.minFac_le (by omega), ?_⟩
  obtain ⟨m, hm⟩ := Nat.minFac_dvd k
  exact ⟨A ^ m, by rw [← pow_mul, Nat.mul_comm m, ← hm]⟩

/-- Every power matrix has a prime exponent witness below a computable input bound.
The bound is computable for each dimension, as in the original question. -/
theorem exists_computable_prime_bound (n : ℕ) (hn : 0 < n) :
    ∃ K : (Fin n → Fin n → ℤ) → ℕ, Computable K ∧ ∀ M,
      S_mo_319036.IsPow n M ↔ ∃ p ≤ K M, p.Prime ∧
        ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ p = Matrix.of M := by
  obtain ⟨d, t, hd, halt⟩ := uniform_alternative n hn
  obtain ⟨H, hH, hentry⟩ := computable_height n
  let K (M : Fin n → Fin n → ℤ) := d + n + t * ((n + 1) * H M) + (n * H M + 1) ^ d + H M
  have hpow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
  have hrow := Primrec.nat_mul.to_comp.comp (Computable.const (n + 1)) hH
  have hgrowthBound := Primrec.nat_mul.to_comp.comp (Computable.const t) hrow
  have hbase := Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const n) hH) (Computable.const 1)
  have hperiodBound := hpow.comp hbase (Computable.const d)
  have hK : Computable K := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.const (d + n)) hgrowthBound) hperiodBound) hH
  refine ⟨K, hK, fun M => ⟨?_, ?_⟩⟩
  · rintro ⟨k, hk, B, hB⟩
    obtain ⟨p, hp, _, A, hA⟩ := prime_root_of_power B k hk
    replace hA := hA.trans hB
    by_cases hsmall : p ≤ K M
    · exact ⟨p, hsmall, hp, A, hA⟩
    have hlarge : d + n + t * ((n + 1) * H M) + (n * H M + 1) ^ d + H M < p :=
      Nat.lt_of_not_ge hsmall
    have hM (i j : Fin n) : ((Matrix.of M) i j).natAbs ≤ H M := hentry M i j
    rcases halt A with hnil | ⟨z, hz, hg, hgrowth⟩
    · have hperiod : (Matrix.of M) ^ d = Matrix.of M := by
        apply sub_eq_zero.mp
        ext i j
        by_contra he
        have hdiv := mod_prime_period A hp (by omega) hnil i j
        rw [hA] at hdiv
        have hlow := Int.natAbs_le_of_dvd_ne_zero hdiv he
        rw [Int.natAbs_natCast] at hlow
        have hu := (Int.natAbs_sub_le (((Matrix.of M) ^ d) i j) ((Matrix.of M) i j)).trans
          (Nat.add_le_add (entry_pow_bound (Matrix.of M) hM d i j) (hM i j))
        change p ≤ ((((Matrix.of M) ^ d) i j) - ((Matrix.of M) i j)).natAbs at hlow
        omega
      obtain ⟨q, hq, hqd, C, hC⟩ := prime_root_of_power (Matrix.of M) d hd
      exact ⟨q, by dsimp [K]; omega, hq, C, hC.trans hperiod⟩
    · let r := (n + 1) * H M
      have hzM : z ^ p ∈ spectrum ℂ ((Int.castRingHom ℂ).mapMatrix (Matrix.of M)) := by
        rw [← hA, map_pow]
        exact spectrum.pow_mem_pow _ p hz
      have hupper : ‖z‖ ^ p ≤ (r : ℝ) := by
        rw [← norm_pow]
        exact spectrum_bound (Matrix.of M) hM hzM
      have hlower : (2 : ℝ) ^ r ≤ ‖z‖ ^ p := calc
        _ ≤ (‖z‖ ^ t) ^ r := pow_le_pow_left₀ (by norm_num) hgrowth r
        _ = ‖z‖ ^ (t * r) := (pow_mul ..).symm
        _ ≤ ‖z‖ ^ p := pow_le_pow_right₀ hg.le (by dsimp [r]; omega)
      have hpowr : (r : ℝ) < 2 ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r))
      exact (hpowr.not_ge (hlower.trans hupper)).elim
  · rintro ⟨p, _, hp, A, hA⟩
    exact ⟨p, hp.one_lt, A, hA⟩

private theorem bounded_decision {α : Type} [Primcodable α] {P : α → Prop} {Q : α × ℕ → Prop}
    {b : α → ℕ} (hP : ComputablePred P) (hQ : ComputablePred Q) (hb : Computable b) :
    ComputablePred (fun x => P x ∨ ∃ j < b x, Q (x, j)) := by
  classical
  let step (x : α) (u : ℕ × Bool) := u.2 || decide (Q (x, u.1))
  have hc : Computable₂ step := (Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
    (hQ.decide.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂
  let test (x : α) := Nat.rec (motive := fun _ => Bool) (decide (P x)) (fun j v => step x (j, v))
  have ht : Computable (fun x => test x (b x)) := Computable.nat_rec hb hP.decide hc
  have htest (x : α) (k : ℕ) : test x k = true ↔ P x ∨ ∃ j < k, Q (x, j) := by
    induction k with
    | zero => simp [test]
    | succ k ih =>
      change ((test x k) || decide (Q (x, k))) = true ↔ _
      rw [Bool.or_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ((hp | ⟨j, hj, hq⟩) | hq)
        · exact Or.inl hp
        · exact Or.inr ⟨j, by omega, hq⟩
        · exact Or.inr ⟨k, by omega, hq⟩
      · rintro (hp | ⟨j, hj, hq⟩)
        · exact Or.inl (Or.inl hp)
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
          · exact Or.inl (Or.inr ⟨j, h, hq⟩)
          · exact Or.inr hq
  exact ComputablePred.computable_iff.mpr ⟨_, ht, funext fun x => propext (htest x _).symm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326389
-- Credit: @marksbuild, Apache-2.0. The coefficient argument for the characteristic
-- polynomial is adapted here to all its integral divisors.

/-- Every integral factor inherits the Mahler bound. The cofactor is a nonzero
integral polynomial, so that its Mahler measure is at least one. -/
theorem factor_coeff_bound (A : Matrix (Fin n) (Fin n) ℤ) {b k : ℕ} (hk : 0 < k)
    (hb : ∀ i j, ((A ^ k) i j).natAbs ≤ b)
    {f : ℤ[X]} (hf : f ∣ A.charpoly) (t : ℕ) :
    (f.coeff t).natAbs ≤ 2 ^ n * ((n + 1) * b + 1) ^ n := by
  let r := (n + 1) * b + 1
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by dsimp [r]; omega)
  have he := measure_le_of_spectrum A hr (by
    intro z hz
    by_cases hz1 : ‖z‖ ≤ 1
    · exact hz1.trans hr
    have hz' := spectrum.pow_mem_pow _ k hz
    rw [← map_pow] at hz'
    have h := spectrum_bound _ hb hz'
    rw [norm_pow] at h
    exact (le_self_pow₀ (le_of_not_ge hz1) hk.ne').trans (h.trans
      (by exact_mod_cast Nat.le_succ ((n + 1) * b))))
  let p := f.map (Int.castRingHom ℂ)
  have hdeg : p.natDegree ≤ n :=
    natDegree_map_le.trans <| (natDegree_le_of_dvd hf A.charpoly_monic.ne_zero).trans
      (by simp)
  have hmeasure : p.mahlerMeasure ≤ (r : ℝ)^n := by
    obtain ⟨g, hg⟩ := hf
    have hne : g ≠ 0 := by
      intro hz
      exact A.charpoly_monic.ne_zero (by rw [hg, hz, mul_zero])
    rw [hg, Polynomial.map_mul, mahlerMeasure_mul] at he
    exact (le_mul_of_one_le_right (mahlerMeasure_nonneg _)
      (one_le_mahlerMeasure_of_ne_zero hne)).trans he
  have hc := p.norm_coeff_le_choose_mul_mahlerMeasure t
  have hl : ‖p.coeff t‖ = ((f.coeff t).natAbs : ℝ) := by
    simp only [p, coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hl] at hc
  have hu := hc.trans (mul_le_mul_of_nonneg_left hmeasure (Nat.cast_nonneg _))
  have hu' : (f.coeff t).natAbs ≤ p.natDegree.choose t * r ^ n := by exact_mod_cast hu
  exact hu'.trans (Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hdeg)))

section Search

variable {α β : Type} [Primcodable α] [Primcodable β]

private theorem pullback {P : β → Prop} {f : α → β}
    (hp : ComputablePred P) (hf : Computable f) :
    ComputablePred (fun x => P (f x)) := by
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hp
  exact ComputablePred.computable_iff.mpr ⟨_, hg.comp hf, rfl⟩

private theorem below {Q : α × ℕ → Prop} {b : α → ℕ}
    (hq : ComputablePred Q) (hb : Computable b) :
    ComputablePred (fun x => ∃ i < b x, Q (x,i)) := by
  have hfalse : ComputablePred (fun _ : α => False) :=
    ComputablePred.computable_iff.mpr ⟨_, Computable.const false, by simp⟩
  exact (bounded_decision hfalse hq hb).of_eq (by simp)

private theorem matrix_coordinates {f : α → Fin n → Fin n → ℤ}
    (h : ∀ i j, Primrec (fun x => f x i j)) : Primrec f := by
  apply Primrec.fin_curry.mpr
  apply Primrec₂.swap
  apply Primrec.fin_curry₁.mpr
  intro i
  exact Primrec.fin_curry.mpr (Primrec₂.swap (Primrec.fin_curry₁.mpr (h i)))

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326389
-- Credit: @marksbuild, Apache-2.0. This variant of finiteBox works for any
-- total computable predicate. Its coordinates are bounded by their natural codes.

/-- Search a finite box by adding one coordinate at a time. -/
private theorem finite_matrix_box (s : Finset (Fin n × Fin n)) {b : α → ℕ}
    (hb : Computable b) (hpos : ∀ x, 0 < b x)
    {P : α × (Fin n → Fin n → ℤ) → Prop} (hp : ComputablePred P) :
    ComputablePred (fun x => ∃ f : Fin n → Fin n → ℤ,
      (∀ i j, Encodable.encode (f i j) < b x ∧ ((i,j) ∉ s → f i j = 0)) ∧
      P (x,f)) := by
  induction s using Finset.induction_on generalizing α with
  | empty =>
    apply (pullback hp (Computable.id.pair (Computable.const 0))).of_eq
    intro x
    constructor
    · intro h
      refine ⟨0, fun _ _ => ⟨?_, fun _ => rfl⟩, h⟩
      exact hpos x
    · rintro ⟨f,hf,h⟩
      have hz : f = 0 := funext fun i => funext fun j => (hf i j).2 (by simp)
      rwa [hz] at h
  | @insert p s _ ih =>
    let changeAt (z : ℤ) (f : Fin n → Fin n → ℤ) (i j : Fin n) :=
      if (i,j) = p then z else f i j
    let Q (w : (α × ℕ) × (Fin n → Fin n → ℤ)) :=
      P (w.1.1, changeAt (Denumerable.ofNat ℤ w.1.2) w.2)
    have hc : Primrec (fun w : (α × ℕ) × (Fin n → Fin n → ℤ) =>
        changeAt (Denumerable.ofNat ℤ w.1.2) w.2) := by
      apply matrix_coordinates
      intro i j
      by_cases e : (i,j) = p
      · simp only [changeAt, if_pos e]
        exact (Primrec.ofNat ℤ).comp (Primrec.snd.comp Primrec.fst)
      · simp only [changeAt, if_neg e]
        exact Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.snd (.const i)) (.const j)
    have hq : ComputablePred Q :=
      pullback hp ((Computable.fst.comp Computable.fst).pair hc.to_comp)
    have hs := ih (hb.comp (Computable.fst (β := ℕ))) (fun x => hpos x.1) hq
    apply (below hs hb).of_eq
    intro x
    constructor
    · rintro ⟨a,ha,f,hf,h⟩
      refine ⟨changeAt (Denumerable.ofNat ℤ a) f,?_,h⟩
      intro i j
      by_cases e : (i,j) = p
      · simp only [changeAt, if_pos e, Denumerable.encode_ofNat]
        exact ⟨ha,fun h => (h (Finset.mem_insert.mpr (Or.inl e))).elim⟩
      · simp only [changeAt,if_neg e]
        exact ⟨(hf i j).1,fun h => (hf i j).2 (fun h' => h (Finset.mem_insert_of_mem h'))⟩
    · rintro ⟨f,hf,h⟩
      refine ⟨Encodable.encode (f p.1 p.2),(hf _ _).1,changeAt 0 f,?_,?_⟩
      · intro i j
        by_cases e : (i,j) = p
        · simp only [changeAt,if_pos e]
          exact ⟨hpos x,fun _ => trivial⟩
        · simp only [changeAt,if_neg e]
          exact ⟨(hf i j).1, fun h => (hf i j).2 (by simp [e,h])⟩
      · have he : changeAt (f p.1 p.2) (changeAt 0 f) = f := by
          funext i j
          by_cases e : (i,j) = p
          · subst p
            simp [changeAt]
          · simp [changeAt,e]
        simpa only [Q, Denumerable.ofNat_encode, he] using h

end Search

/-!
# A rational conjugate controlled by integral factors of the characteristic polynomial

Apply the torsion structure theorem over ℚ[X]. On each cyclic summand the
matrix of multiplication by X in a power basis is a companion matrix.
The modulus of that summand divides the characteristic polynomial after
extending scalars. Gauss's lemma then gives the required integral entries.
-/

namespace RationalBlocks
open Polynomial Module

theorem lift_factor {F : ℤ[X]} (hF : F.Monic) {p : ℚ[X]} (hp : p.Monic)
    (hd : p ∣ F.map (algebraMap ℤ ℚ)) :
    ∃ q : ℤ[X], q ∣ F ∧ q.map (algebraMap ℤ ℚ) = p := by
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hF hd
  rw [hp.leadingCoeff, C_1, mul_one] at hq
  refine ⟨q, ?_, hq⟩
  have hqm : q.Monic := by
    apply Polynomial.monic_of_injective (IsFractionRing.injective ℤ ℚ)
    rw [hq]
    exact hp
  exact hF.dvd_of_fraction_map_dvd_fraction_map (K := ℚ) hqm (by rwa [hq])

theorem companion_entry {F : ℤ[X]} (hF : F.Monic) {p : ℚ[X]} (hp : p ≠ 0)
    (hd : p ∣ F.map (algebraMap ℤ ℚ)) :
    let b := AdjoinRoot.powerBasis hp
    ∀ i j : Fin b.dim, ∃ z : ℤ, b.basis.repr (b.gen * b.basis j) i = (z : ℚ) ∧
      (z.natAbs ≤ 1 ∨ ∃ f : ℤ[X], f ∣ F ∧ ∃ t : ℕ, z.natAbs = (f.coeff t).natAbs) := by
  intro b i j
  have hdiv : minpoly ℚ b.gen ∣ F.map (algebraMap ℤ ℚ) := by
    change minpoly ℚ (AdjoinRoot.powerBasis hp).gen ∣ _
    rw [AdjoinRoot.minpoly_powerBasis_gen hp]
    rw [Associated.dvd_iff_dvd_left
      (show Associated (p * C p.leadingCoeff⁻¹) p from by
        rw [associated_mul_isUnit_left_iff]
        exact isUnit_C.mpr (inv_ne_zero <| leadingCoeff_ne_zero.mpr hp).isUnit)]
    exact hd
  obtain ⟨q,hq,he⟩ := lift_factor hF (minpoly.monic b.isIntegral_gen) hdiv
  change ∃ z : ℤ, b.basis.repr (b.gen * b.basis j) i = (z : ℚ) ∧ _
  rw [← Algebra.leftMulMatrix_eq_repr_mul b.basis b.gen, b.leftMulMatrix, Matrix.of_apply,
    b.minpolyGen_eq, ← he, coeff_map]
  split_ifs
  · exact ⟨-q.coeff i, by simp, Or.inr ⟨q,hq,i,by simp⟩⟩
  · exact ⟨1, by simp, Or.inl le_rfl⟩
  · exact ⟨0, by simp, Or.inl (by decide)⟩

theorem module_decomposition (T : Module.End ℚ (Fin n → ℚ))
    {F : ℤ[X]} (ha : aeval T (F.map (algebraMap ℤ ℚ)) = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℚ[X])
      (E : (Fin n → ℚ) ≃ₗ[ℚ] ((i : ι) → AdjoinRoot (p i))),
      (∀ i, p i ≠ 0) ∧ (∀ i, p i ∣ F.map (algebraMap ℤ ℚ)) ∧
      ∀ v i, E (T v) i = AdjoinRoot.root (p i) * E v i := by
  classical
  obtain ⟨ι, fi, q, hq, e, ⟨L⟩⟩ :=
    Module.equiv_directSum_of_isTorsion
      (AEval.isTorsion_of_finiteDimensional ℚ (Fin n → ℚ) T)
  let p := fun i => q i ^ e i
  let D (i : ι) := ℚ[X] ⧸ (Ideal.span {p i} : Ideal ℚ[X])
  let U : AEval ℚ (Fin n → ℚ) T ≃ₗ[ℚ[X]] ((i : ι) → D i) :=
    L.trans (DirectSum.linearEquivFunOnFintype ℚ[X] ι D)
  let E : (Fin n → ℚ) ≃ₗ[ℚ] ((i : ι) → AdjoinRoot (p i)) :=
    (AEval.of ℚ (Fin n → ℚ) T).trans (U.restrictScalars ℚ)
  refine ⟨ι,fi,p,E,fun i => pow_ne_zero _ (hq i).ne_zero,?_,?_⟩
  · let w := fun i => (1 : D i)
    have hw : F.map (algebraMap ℤ ℚ) • w = 0 := by
      obtain ⟨v,hv⟩ := U.surjective w
      rw [← hv, ← map_smul, ← map_zero U]
      congr 1
      apply (AEval.of ℚ (Fin n → ℚ) T).symm.injective
      rw [AEval.of_symm_smul, ha, zero_smul, map_zero]
    intro i
    have h := congrFun hw i
    change AdjoinRoot.mk (p i) (F.map (algebraMap ℤ ℚ)) * 1 = 0 at h
    exact AdjoinRoot.mk_eq_zero.mp (by simpa using h)
  · intro v i
    change U (AEval.of ℚ (Fin n → ℚ) T (T • v)) i = _
    rw [← AEval.X_smul_of T, map_smul]
    rfl

theorem normal_basis (T : Module.End ℚ (Fin n → ℚ))
    {F : ℤ[X]} (hF : F.Monic) (ha : aeval T (F.map (algebraMap ℤ ℚ)) = 0) :
    ∃ b : Basis (Fin n) ℚ (Fin n → ℚ),
      ∀ i j, ∃ z : ℤ, b.repr (T (b j)) i = (z : ℚ) ∧
        (z.natAbs ≤ 1 ∨ ∃ f : ℤ[X], f ∣ F ∧ ∃ t : ℕ, z.natAbs = (f.coeff t).natAbs) := by
  classical
  obtain ⟨ι,fi,p,E,hp,hd,hE⟩ := module_decomposition T ha
  let d (i : ι) := (AdjoinRoot.powerBasis (hp i)).dim
  let bases (i : ι) : Basis (Fin (d i)) ℚ (AdjoinRoot (p i)) :=
    (AdjoinRoot.powerBasis (hp i)).basis
  let b := (Pi.basis bases).map E.symm
  have hc : Fintype.card (Σ i : ι, Fin (d i)) = n := by
    rw [← Module.finrank_eq_card_basis b]
    simp
  let σ := Fintype.equivFinOfCardEq hc
  refine ⟨b.reindex σ, ?_⟩
  suffices he : ∀ i j, ∃ z : ℤ, b.repr (T (b j)) i = (z : ℚ) ∧
      (z.natAbs ≤ 1 ∨ ∃ f : ℤ[X], f ∣ F ∧ ∃ t : ℕ, z.natAbs = (f.coeff t).natAbs) by
    intro i j
    rw [Basis.reindex_apply, Basis.repr_reindex, Finsupp.mapDomain_equiv_apply]
    exact he (σ.symm i) (σ.symm j)
  rintro ⟨i,s⟩ ⟨j,t⟩
  simp only [b, Basis.map_apply, Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, Pi.basis_repr, hE, LinearEquiv.apply_symm_apply, Pi.basis_apply]
  by_cases hij : i = j
  · subst j
    rw [Pi.single_eq_same]
    exact companion_entry hF (hp i) (hd i) s t
  · rw [Pi.single_eq_of_ne hij, mul_zero, map_zero, Finsupp.zero_apply]
    exact ⟨0,by simp,Or.inl (by decide)⟩

theorem integral_similarity (A : Matrix (Fin n) (Fin n) ℤ) :
    ∃ (B : Matrix (Fin n) (Fin n) ℤ) (u : (Matrix (Fin n) (Fin n) ℚ)ˣ),
      u.val * (Int.castRingHom ℚ).mapMatrix B * (u⁻¹).val = (Int.castRingHom ℚ).mapMatrix A ∧
      ∀ i j, (B i j).natAbs ≤ 1 ∨
        ∃ f : ℤ[X], f ∣ A.charpoly ∧ ∃ t : ℕ, (B i j).natAbs = (f.coeff t).natAbs := by
  classical
  let M := (Int.castRingHom ℚ).mapMatrix A
  let T := Matrix.toLin' M
  have ha : aeval T (A.charpoly.map (algebraMap ℤ ℚ)) = 0 := by
    have he : M.charpoly = A.charpoly.map (algebraMap ℤ ℚ) := A.charpoly_map _
    rw [← he]
    change aeval (Matrix.toLinAlgEquiv' M) M.charpoly = 0
    rw [aeval_algHom_apply, M.aeval_self_charpoly, map_zero]
  obtain ⟨b,hb⟩ := normal_basis T A.charpoly_monic ha
  choose a h using hb
  let B := Matrix.of a
  have hB : (Int.castRingHom ℚ).mapMatrix B = LinearMap.toMatrix b b T := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact (h i j).1.symm
  let s := Pi.basisFun ℚ (Fin n)
  let u : (Matrix (Fin n) (Fin n) ℚ)ˣ :=
    ⟨s.toMatrix b, b.toMatrix s, s.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip s⟩
  refine ⟨B,u,?_,fun i j => (h i j).2⟩
  rw [hB]
  change s.toMatrix b * LinearMap.toMatrix b b T * b.toMatrix s = M
  rw [basis_toMatrix_mul_linearMap_toMatrix, linearMap_toMatrix_mul_basis_toMatrix]
  simp [s,T,LinearMap.toMatrix_eq_toMatrix']

end RationalBlocks

theorem conjugate_pow (u : (Matrix (Fin n) (Fin n) ℚ)ˣ)
    (B : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    (u.val * B * (u⁻¹).val) ^ k = u.val * B ^ k * (u⁻¹).val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp [mul_assoc]

/-- Suppose a change of basis v identifies the k-th power of B with M. Every
other such change of basis is g * v for a rational unit g commuting with M. -/
theorem centralizer_orbit {v : (Matrix (Fin n) (Fin n) ℚ)ˣ}
    {B M : Matrix (Fin n) (Fin n) ℚ} {k : ℕ}
    (hv : v.val * B ^ k * (v⁻¹).val = M) :
    (∃ u : (Matrix (Fin n) (Fin n) ℚ)ˣ, u.val * B ^ k * (u⁻¹).val = M ∧
      ∀ i j, ∃ z : ℤ, (u.val * B * (u⁻¹).val) i j = (z : ℚ)) ↔
    (∃ g : (Matrix (Fin n) (Fin n) ℚ)ˣ, Commute (g.val) M ∧
      ∀ i j, ∃ z : ℤ, (g.val * (v.val * B * (v⁻¹).val) * (g⁻¹).val) i j = (z : ℚ)) := by
  constructor
  · rintro ⟨u, hu, hi⟩
    refine ⟨u * v⁻¹, ?_, ?_⟩
    · change _ * M = M * _
      calc
        _ = u.val * B ^ k * (v⁻¹).val := by rw [← hv]; simp [mul_assoc]
        _ = _ := by rw [← hu]; simp [mul_assoc]
    · simpa [mul_assoc] using hi
  · rintro ⟨g, hg, hi⟩
    refine ⟨g * v, ?_, ?_⟩
    · calc
        _ = g.val * (v.val * B ^ k * (v⁻¹).val) * (g⁻¹).val := by simp [mul_assoc]
        _ = M := by rw [hv, hg.eq]; simp [mul_assoc]
    · simpa [mul_assoc] using hi

/-- An integral point in the specified orbit gives a root in the original
lattice. Entrywise integrality suffices even at singular matrices. -/
theorem integral_root_of_orbit (M B : Matrix (Fin n) (Fin n) ℤ) {k : ℕ}
    {u : (Matrix (Fin n) (Fin n) ℚ)ˣ}
    (hu : u.val * ((Int.castRingHom ℚ).mapMatrix B) ^ k * (u⁻¹).val =
      (Int.castRingHom ℚ).mapMatrix M)
    (hi : ∀ i j, ∃ z : ℤ,
      (u.val * (Int.castRingHom ℚ).mapMatrix B * (u⁻¹).val) i j = (z : ℚ)) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ k = M := by
  choose a ha using hi
  let A := Matrix.of a
  have he : (Int.castRingHom ℚ).mapMatrix A =
      u.val * (Int.castRingHom ℚ).mapMatrix B * (u⁻¹).val := by
    ext i j
    exact (ha i j).symm
  refine ⟨A, ?_⟩
  apply Matrix.map_injective (Int.castRingHom ℚ).injective_int
  change (Int.castRingHom ℚ).mapMatrix (A ^ k) = (Int.castRingHom ℚ).mapMatrix M
  rw [map_pow, he, conjugate_pow, hu]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-319036.R1.H2.R1.lean
-- Credit: @marksbuild, Apache-2.0.
-- The section through primMatrixPow reproduces the integer matrix arithmetic
-- from that reduction, with n already in scope.
section
open Matrix Encodable

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem separateSigns {f : α → ℤ} :
    Primrec f ↔ ∃ u v : α → ℕ, Primrec u ∧ Primrec v ∧ ∀ x, f x = (u x : ℤ) - v x := by
  constructor
  · intro hf
    let a (x : α) := encode (f x)
    have ha : Primrec a := Primrec.encode.comp hf
    have hc := Primrec.eq.comp (Primrec.nat_mod.comp ha (.const 2)) (.const 0)
    have hh := Primrec.nat_div.comp ha (.const 2)
    refine ⟨_,_, Primrec.ite hc hh (.const 0),
      Primrec.ite hc (.const 0) (Primrec.nat_add.comp hh (.const 1)), ?_⟩
    intro x
    have aux (z : ℤ) :
        z = ↑(if encode z % 2 = 0 then encode z / 2 else 0 : ℕ) -
          ↑(if encode z % 2 = 0 then 0 else encode z / 2 + 1 : ℕ) := by
      cases z with
      | ofNat m =>
        change (m : ℤ) = ↑(if 2*m%2=0 then 2*m/2 else 0 : ℕ) -
          ↑(if 2*m%2=0 then 0 else 2*m/2+1 : ℕ)
        split_ifs <;> omega
      | negSucc m =>
        change Int.negSucc m = ↑(if (2*m+1)%2=0 then (2*m+1)/2 else 0 : ℕ) -
          ↑(if (2*m+1)%2=0 then 0 else (2*m+1)/2+1 : ℕ)
        split_ifs <;> omega
    exact aux (f x)
  · rintro ⟨u,v,hu,hv,he⟩
    apply Primrec.encode_iff.mp
    apply (Primrec.ite (Primrec.nat_le.comp hv hu)
      (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hu hv))
      (Primrec.nat_sub.comp (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hv hu))
        (.const 1))).of_eq
    intro x
    have h := he x
    cases hf : f x with
    | ofNat m =>
      rw [hf] at h
      change (m : ℤ) = (u x : ℤ) - v x at h
      change _ = 2*m
      split <;> omega
    | negSucc m =>
      change _ = 2*m+1
      split <;> omega

theorem signedAdd {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x + g x) := by
  obtain ⟨a,b,ha,hb,h⟩ := separateSigns.mp hf
  obtain ⟨c,d,hc,hd,k⟩ := separateSigns.mp hg
  refine separateSigns.mpr ⟨_,_,Primrec.nat_add.comp ha hc,Primrec.nat_add.comp hb hd,?_⟩
  intro x
  rw [h, k]
  push_cast
  ring

theorem signedMul {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x * g x) := by
  obtain ⟨a,b,ha,hb,h⟩ := separateSigns.mp hf
  obtain ⟨c,d,hc,hd,k⟩ := separateSigns.mp hg
  refine separateSigns.mpr ⟨_,_,
    Primrec.nat_add.comp (Primrec.nat_mul.comp ha hc) (Primrec.nat_mul.comp hb hd),
    Primrec.nat_add.comp (Primrec.nat_mul.comp ha hd) (Primrec.nat_mul.comp hb hc),?_⟩
  intro x
  rw [h, k]
  push_cast
  ring

theorem coordinatewise {f : α → Fin n → β} (h : ∀ i, Primrec (fun x => f x i)) : Primrec f :=
  Primrec.fin_curry.mpr (Primrec₂.swap (Primrec.fin_curry₁.mpr h))

theorem evalTwo {f : α → Fin n → Fin n → β} (h : Primrec f) (i j : Fin n) :
    Primrec (fun x => f x i j) :=
  Primrec.fin_app.comp (Primrec.fin_app.comp h (.const i)) (.const j)

theorem primMatrixMul {f g : α → Fin n → Fin n → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x i j => (Matrix.of (f x) * Matrix.of (g x)) i j) := by
  apply coordinatewise
  intro i
  apply coordinatewise
  intro j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hs (s : Finset (Fin n)) : Primrec (fun x => ∑ k ∈ s, f x i k * g x k j) := by
    induction s using Finset.induction_on with
    | empty => simpa using Primrec.const (α := α) (0 : ℤ)
    | insert k s hk ih =>
      simpa only [Finset.sum_insert hk] using
        signedAdd (signedMul (evalTwo hf i k) (evalTwo hg k j)) ih
  exact hs Finset.univ

theorem primMatrixPow {f : α → Fin n → Fin n → ℤ} {k : α → ℕ}
    (hf : Primrec f) (hk : Primrec k) :
    Primrec (fun x i j => (Matrix.of (f x) ^ k x) i j) := by
  let step (x : α) (a : Fin n → Fin n → ℤ) (i j : Fin n) :=
    (Matrix.of a * Matrix.of (f x)) i j
  have hc : Primrec₂ step := (primMatrixMul Primrec.snd (hf.comp Primrec.fst)).to₂
  let u := fun (i j : Fin n) => (1 : Matrix (Fin n) (Fin n) ℤ) i j
  apply (Primrec.nat_iterate hk (.const u) hc).of_eq
  intro x
  generalize k x = m
  induction m with
  | zero => simp [u]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    rfl

end

/-- On integral input matrices M and C, find a rational conjugator v taking
C to M, or certify that none exists by outputting d = 0. The conjugator is
scaled to be integral and its inverse is given by an integral numerator and
the positive common denominator d. This test involves no lattice constraints. -/
def H1 : Prop := ∀ (n : ℕ), 0 < n →
    ∃ T : ((Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ)) →
        (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ) × ℕ,
      Computable T ∧ ∀ x,
        let M := (Int.castRingHom ℚ).mapMatrix (Matrix.of x.1)
        let C := (Int.castRingHom ℚ).mapMatrix (Matrix.of x.2)
        let U := (Int.castRingHom ℚ).mapMatrix (Matrix.of (T x).1)
        let V := (Int.castRingHom ℚ).mapMatrix (Matrix.of (T x).2.1)
        let d := (T x).2.2
        (∀ v : (Matrix (Fin n) (Fin n) ℚ)ˣ, v.val * C * (v⁻¹).val = M → 0 < d) ∧
        (0 < d → ∃ v : (Matrix (Fin n) (Fin n) ℚ)ˣ,
          v.val * C * (v⁻¹).val = M ∧ v.val = U ∧ (v⁻¹).val = (d : ℚ)⁻¹ • V)

/-- For a specified rational k-th root X of M, test for an integral point in
its rational centralizer orbit. The centralizer is taken at M. The predicate
rejects invalid inputs. -/
def H2 : Prop := ∀ (n : ℕ), 0 < n → ComputablePred
    (fun x : ((Fin n → Fin n → ℤ) × ℕ) × ((Fin n → Fin n → ℤ) × ℕ) =>
      let M := (Int.castRingHom ℚ).mapMatrix (Matrix.of x.1.1)
      let X := (x.2.2 : ℚ)⁻¹ • (Int.castRingHom ℚ).mapMatrix (Matrix.of x.2.1)
      1 < x.1.2 ∧ 0 < x.2.2 ∧ X ^ x.1.2 = M ∧
        ∃ g : (Matrix (Fin n) (Fin n) ℚ)ˣ, Commute (g.val) M ∧
          ∀ i j, ∃ z : ℤ, (g.val * X * (g⁻¹).val) i j = (z : ℚ))

theorem computable_matrix_mul {α : Type} [Primcodable α]
    {f g : α → Fin n → Fin n → ℤ} (hf : Computable f) (hg : Computable g) :
    Computable (fun x i j => (Matrix.of (f x) * Matrix.of (g x)) i j) :=
  by exact ((primMatrixMul (Primrec.fst (α := Fin n → Fin n → ℤ) (β := Fin n → Fin n → ℤ))
    Primrec.snd).to_comp.comp (hf.pair hg)).of_eq (fun _ => rfl)

/-- Given B and k, first find a conjugator v identifying B^k with M. Then
the problem is precisely the centralizer orbit test at X = v B v⁻¹. -/
theorem orbit_decision (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 0 < n) : ComputablePred
    (fun x : ((Fin n → Fin n → ℤ) × ℕ) × (Fin n → Fin n → ℤ) =>
      let M := (Int.castRingHom ℚ).mapMatrix (Matrix.of x.1.1)
      let B := (Int.castRingHom ℚ).mapMatrix (Matrix.of x.2)
      1 < x.1.2 ∧ ∃ u : (Matrix (Fin n) (Fin n) ℚ)ˣ,
        u.val * B ^ x.1.2 * (u⁻¹).val = M ∧
        ∀ i j, ∃ z : ℤ, (u.val * B * (u⁻¹).val) i j = (z : ℚ)) := by
  obtain ⟨T,hT,ht⟩ := h₁ n hn
  let F := Fin n → Fin n → ℤ
  let Y := (F × ℕ) × F
  let C (x : Y) (i j : Fin n) := (Matrix.of x.2 ^ x.1.2) i j
  have hc : Computable C :=
    (primMatrixPow Primrec.snd (Primrec.snd.comp Primrec.fst)).to_comp
  let t (x : Y) := T (x.1.1, C x)
  have htc : Computable t :=
    hT.comp ((Computable.fst.comp Computable.fst).pair hc)
  let S (x : Y) := Matrix.of (t x).1 * Matrix.of x.2 * Matrix.of (t x).2.1
  have hs : Computable (fun (x : Y) i j => S x i j) :=
    computable_matrix_mul (computable_matrix_mul (Computable.fst.comp htc) Computable.snd)
      (Computable.fst.comp (Computable.snd.comp htc))
  apply (pullback (h₂ n hn) (Computable.fst.pair
    (hs.pair (Computable.snd.comp (Computable.snd.comp htc))))).of_eq
  intro x
  let M := (Int.castRingHom ℚ).mapMatrix (Matrix.of x.1.1)
  let B := (Int.castRingHom ℚ).mapMatrix (Matrix.of x.2)
  let d := (t x).2.2
  let X := (d : ℚ)⁻¹ • (Int.castRingHom ℚ).mapMatrix (S x)
  change (1 < x.1.2 ∧ 0 < d ∧ X ^ x.1.2 = M ∧
      ∃ g : (Matrix (Fin n) (Fin n) ℚ)ˣ, Commute (g.val) M ∧
        ∀ i j, ∃ z : ℤ, (g.val * X * (g⁻¹).val) i j = (z : ℚ)) ↔
    (1 < x.1.2 ∧ ∃ u : (Matrix (Fin n) (Fin n) ℚ)ˣ,
      u.val * B ^ x.1.2 * (u⁻¹).val = M ∧
      ∀ i j, ∃ z : ℤ, (u.val * B * (u⁻¹).val) i j = (z : ℚ))
  have he : (Int.castRingHom ℚ).mapMatrix (Matrix.of (C x)) = B ^ x.1.2 := by
    exact map_pow ((Int.castRingHom ℚ).mapMatrix) (Matrix.of x.2) x.1.2
  obtain ⟨hf,hr⟩ := ht (x.1.1,C x)
  change (∀ v : (Matrix (Fin n) (Fin n) ℚ)ˣ,
    v.val * (Int.castRingHom ℚ).mapMatrix (Matrix.of (C x)) * (v⁻¹).val = M → 0 < d) at hf
  change (0 < d → ∃ v : (Matrix (Fin n) (Fin n) ℚ)ˣ,
    v.val * (Int.castRingHom ℚ).mapMatrix (Matrix.of (C x)) * (v⁻¹).val = M ∧
    v.val = (Int.castRingHom ℚ).mapMatrix (Matrix.of (t x).1) ∧
    (v⁻¹).val = (d : ℚ)⁻¹ • (Int.castRingHom ℚ).mapMatrix (Matrix.of (t x).2.1)) at hr
  rw [he] at hf hr
  apply and_congr_right
  intro _
  by_cases hd : 0 < d
  · obtain ⟨v,hv,hu,hw⟩ := hr hd
    have hx : X = v.val * B * (v⁻¹).val := by
      dsimp only [X,S,B]
      rw [map_mul,map_mul,hu,hw,mul_smul_comm]
    rw [hx, conjugate_pow, hv, centralizer_orbit hv]
    simp only [hd, true_and]
  · exact ⟨fun h => (hd h.1).elim, fun ⟨u,hu,_⟩ => (hd (hf u hu)).elim⟩

/-- A bound on the code of every entry in at least one representative.
It is uniform over the positive exponents with the same input height. -/
theorem bounded_orbit (A : Matrix (Fin n) (Fin n) ℤ)
    {b k : ℕ} (hk : 0 < k) (hb : ∀ i j, ((A ^ k) i j).natAbs ≤ b) :
    ∃ (B : Matrix (Fin n) (Fin n) ℤ) (u : (Matrix (Fin n) (Fin n) ℚ)ˣ),
      (∀ i j, Encodable.encode (B i j) <
        2 * (2 ^ n * ((n + 1) * b + 1) ^ n + 1) + 1) ∧
      u.val * ((Int.castRingHom ℚ).mapMatrix B) ^ k * (u⁻¹).val =
        (Int.castRingHom ℚ).mapMatrix (A ^ k) ∧
      ∀ i j, ∃ z : ℤ, (u.val * (Int.castRingHom ℚ).mapMatrix B * (u⁻¹).val) i j = (z : ℚ) := by
  obtain ⟨B, u, hu, hs⟩ := RationalBlocks.integral_similarity A
  refine ⟨B, u, ?_, ?_, ?_⟩
  · intro i j
    have hcode (z : ℤ) : Encodable.encode z ≤ 2 * z.natAbs := by
      cases z with
      | ofNat m => exact le_rfl
      | negSucc m => change 2 * m + 1 ≤ 2 * (m + 1); omega
    have := hcode (B i j)
    rcases hs i j with h|⟨f,hf,t,he⟩
    · omega
    · have h := factor_coeff_bound A hk hb hf t
      omega
  · rw [← conjugate_pow, hu, map_pow]
  · intro i j
    rw [hu]
    exact ⟨A i j, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_319036.main := by
  intro h₁ h₂ n hn
  obtain ⟨K, hK, hcrit⟩ := exists_computable_prime_bound n hn
  obtain ⟨H, hH, hentry⟩ := computable_height n
  let R (M : Fin n → Fin n → ℤ) :=
    2 * (2 ^ n * ((n + 1) * H M + 1) ^ n + 1) + 1
  have hR : Computable R := by
    have hpow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
      (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
    have hbase := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const (n + 1)) hH) (Computable.const 1)
    have hinner := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const (2 ^ n)) (hpow.comp hbase (.const n)))
      (Computable.const 1)
    exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hinner) (Computable.const 1)
  have hbox := finite_matrix_box Finset.univ (hR.comp (Computable.fst (β := ℕ)))
    (by intro x; dsimp [R]; omega) (orbit_decision h₁ h₂ n hn)
  apply (below hbox (Primrec.nat_add.to_comp.comp hK (Computable.const 1))).of_eq
  intro M
  constructor
  · rintro ⟨k, _, f, _, hk, u, hu, hi⟩
    exact ⟨k, hk, integral_root_of_orbit (Matrix.of M) (Matrix.of f) hu hi⟩
  · intro h
    obtain ⟨k, hle, hp, A, hA⟩ := (hcrit M).mp h
    have hb : ∀ i j, ((A ^ k) i j).natAbs ≤ H M := by
      rw [hA]
      exact hentry M
    obtain ⟨B,u,hsize,hu,hi⟩ := bounded_orbit A hp.pos hb
    rw [hA] at hu
    exact ⟨k, Nat.lt_succ_of_le hle, fun i j => B i j,
      fun i j => ⟨hsize i j, fun hem => (hem (Finset.mem_univ _)).elim⟩,
      hp.one_lt, u, hu, hi⟩

end OMA.R_mo_319036_R2
