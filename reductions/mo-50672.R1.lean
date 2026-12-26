import OMAStatements.S_mo_50672
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_50672

namespace OMA.R_mo_50672_R1

section

variable {p : ℕ} [Fact p.Prime]
variable (h : MvPolynomial (Fin 2) (ZMod p))
variable (z : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p))

private theorem value_fr (n : ℕ) :
    MvPolynomial.aeval ![z.1 ^ (p ^ n), z.2 ^ (p ^ n)] h =
      (MvPolynomial.aeval ![z.1, z.2] h) ^ (p ^ n) := by
  have hc : (iterateFrobenius (AlgebraicClosure (ZMod p)) p n).comp
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) := by
    apply RingHom.ext
    intro a
    simp [iterateFrobenius_def, ← map_pow, ZMod.pow_card_pow]
  simp only [MvPolynomial.aeval_def]
  have he := MvPolynomial.eval₂_comp_left
    (iterateFrobenius (AlgebraicClosure (ZMod p)) p n)
    (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) ![z.1, z.2] h
  rw [hc] at he
  have hg :
      (⇑(iterateFrobenius (AlgebraicClosure (ZMod p)) p n) ∘ ![z.1, z.2]) =
        ![z.1 ^ (p ^ n), z.2 ^ (p ^ n)] := by
    funext i
    fin_cases i <;> rfl
  rw [hg] at he
  exact he.symm

private theorem grid_fr_iff (d n : ℕ) :
    ((z.1 ^ (p ^ n)) ^ (p ^ d) = z.1 ^ (p ^ n) ∧
      (z.2 ^ (p ^ n)) ^ (p ^ d) = z.2 ^ (p ^ n)) ↔
      (z.1 ^ (p ^ d) = z.1 ∧ z.2 ^ (p ^ d) = z.2) := by
  have comm (a : AlgebraicClosure (ZMod p)) :
      (a ^ (p ^ n)) ^ (p ^ d) = (a ^ (p ^ d)) ^ (p ^ n) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [comm, comm]
  exact and_congr (iterateFrobenius_inj (AlgebraicClosure (ZMod p)) p n).eq_iff
    (iterateFrobenius_inj (AlgebraicClosure (ZMod p)) p n).eq_iff

private theorem value_subst (f g : MvPolynomial (Fin 2) (ZMod p)) :
    MvPolynomial.aeval ![z.1, z.2] (h.eval₂ MvPolynomial.C ![f,g]) =
      MvPolynomial.aeval ![MvPolynomial.aeval ![z.1, z.2] f,
        MvPolynomial.aeval ![z.1, z.2] g] h := by
  simp only [MvPolynomial.aeval_def]
  rw [← MvPolynomial.eval₂_assoc]
  congr 1
  funext i
  fin_cases i <;> rfl

end

open MvPolynomial MonomialOrder
open scoped MonomialOrder

section

private theorem finite_quotient (p : ℕ) [Fact p.Prime]
    (f : Fin 2 → MvPolynomial (Fin 2) (ZMod p)) (q : ℕ)
    (hq : ∀ i, (f i).totalDegree < q) :
    Finite (MvPolynomial (Fin 2) (ZMod p) ⧸ Ideal.span (Set.range (fun i => X i ^ q - f i))) := by
  classical
  let R := MvPolynomial (Fin 2) (ZMod p)
  let b : Fin 2 → R := fun i => X i ^ q - f i
  let I : Ideal R := Ideal.span (Set.range b)
  let m : MonomialOrder (Fin 2) := degLex
  change Finite (R ⧸ I)
  have hdeg (i : Fin 2) : m.degree (b i) = Finsupp.single i q := by
    change degLex.degree (X i ^ q - f i) = _
    rw [X_pow_eq_monomial, degLex.degree_sub_of_lt]
    · simp [degLex.degree_monomial]
    · rw [degLex.degree_monomial, if_neg one_ne_zero, degLex_lt_iff, Finsupp.DegLex.lt_iff]
      exact Or.inl (by simpa [degree_degLexDegree, Finsupp.degree_single] using hq i)
  have hunit (i : Fin 2) : IsUnit (m.leadingCoeff (b i)) := by
    have hc : (f i).coeff (Finsupp.single i q) = 0 := by
      by_contra hn
      have he := le_totalDegree (mem_support_iff.mpr hn)
      change (Finsupp.single i q).degree ≤ (f i).totalDegree at he
      rw [Finsupp.degree_single] at he
      exact (not_le_of_gt (hq i)) he
    rw [MonomialOrder.leadingCoeff, hdeg]
    change IsUnit (coeff (Finsupp.single i q) (X i ^ q - f i))
    rw [X_pow_eq_monomial, coeff_sub, coeff_monomial, if_pos rfl, hc, sub_zero]
    exact isUnit_one
  let T := restrictDegree (Fin 2) (ZMod p) (q - 1)
  let : Finite T := Module.finite_of_finite (ZMod p)
  apply Finite.of_surjective (fun r : T => Ideal.Quotient.mk I r.val)
  intro x
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, r, he, _, hr⟩ := m.div_set (B := Set.range b) (by
    rintro _ ⟨i, rfl⟩
    exact hunit i) P
  have hrT : r ∈ T := by
    apply (mem_restrictDegree (Fin 2) r _).mpr
    intro s hs i
    have hl := hr s hs (b i) ⟨i, rfl⟩
    rw [hdeg, Finsupp.single_le_iff] at hl
    omega
  have ha : Finsupp.linearCombination R (fun v : Set.range b => (v : R)) a ∈ I :=
    (Finsupp.mem_span_iff_linearCombination R (Set.range b) _).mpr ⟨a, rfl⟩
  refine ⟨⟨r, hrT⟩, ?_⟩
  change Ideal.Quotient.mk I r = Ideal.Quotient.mk I P
  rw [he, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]

private theorem finite_solutions (p : ℕ) [Fact p.Prime]
    (f : Fin 2 → MvPolynomial (Fin 2) (ZMod p)) (q : ℕ)
    (hq : ∀ i, (f i).totalDegree < q) :
    {z : Fin 2 → AlgebraicClosure (ZMod p) | ∀ i, MvPolynomial.aeval z (f i) = z i ^ q}.Finite := by
  classical
  let K := AlgebraicClosure (ZMod p)
  let R := MvPolynomial (Fin 2) (ZMod p)
  let b : Fin 2 → R := fun i => X i ^ q - f i
  let I : Ideal R := Ideal.span (Set.range b)
  let : Finite (R ⧸ I) := finite_quotient p f q hq
  have bounds (i : Fin 2) : ∃ P : Polynomial K, P ≠ 0 ∧
      ∀ z : Fin 2 → K, (∀ j, MvPolynomial.aeval z (f j) = z j ^ q) →
        P.IsRoot (z i) := by
    obtain ⟨a, c, hac, he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => (Ideal.Quotient.mk I (X i)) ^ n)
    refine ⟨Polynomial.X ^ a - Polynomial.X ^ c, ?_, ?_⟩
    · intro e
      have ec := congrArg (fun P : Polynomial K => P.coeff a) (sub_eq_zero.mp e)
      simp [Polynomial.coeff_X_pow, hac] at ec
    · intro z hz
      let ev := (MvPolynomial.aeval (R := ZMod p) z).toRingHom
      have hker : I ≤ RingHom.ker ev := by
        apply Ideal.span_le.mpr
        rintro _ ⟨j, rfl⟩
        change (MvPolynomial.aeval z) (X j ^ q - f j) = 0
        simp [hz]
      let e := Ideal.Quotient.lift I ev (fun u hu => hker hu)
      have hez := congrArg e he
      simp only [map_pow, e] at hez
      change (MvPolynomial.aeval z (X i)) ^ a = (MvPolynomial.aeval z (X i)) ^ c at hez
      simpa [Polynomial.IsRoot, sub_eq_zero] using hez
  choose P hP hroot using bounds
  exact (Set.Finite.pi' (fun i => Polynomial.finite_setOfPred_isRoot (hP i))).subset
    (fun z hz i => hroot i z hz)


private theorem eventually_finite_plane (p : ℕ) [Fact p.Prime]
    (f g : MvPolynomial (Fin 2) (ZMod p)) :
    ∃ N : ℕ, ∀ n ≥ N,
      {z : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p) |
        (MvPolynomial.aeval ![z.1,z.2] f, MvPolynomial.aeval ![z.1,z.2] g) =
          (z.1 ^ (p ^ n), z.2 ^ (p ^ n))}.Finite := by
  let N := max f.totalDegree g.totalDegree
  refine ⟨N, fun n hn => ?_⟩
  have hq : N < p ^ n := hn.trans_lt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  have hd (i : Fin 2) : ((![f,g] : Fin 2 → _) i).totalDegree < p ^ n := by
    fin_cases i
    · exact (le_max_left _ _).trans_lt hq
    · exact (le_max_right _ _).trans_lt hq
  have hf := finite_solutions p ![f,g] (p ^ n) hd
  apply Set.Finite.of_injOn (f := fun z => ![z.1,z.2]) ?_ ?_ hf
  · intro z hz i
    fin_cases i
    · exact congrArg Prod.fst hz
    · exact congrArg Prod.snd hz
  · intro z _ w _ he
    exact Prod.ext (congrFun he 0) (congrFun he 1)

end

private theorem rational_shift_one (a : ℕ → ℚ) (num den : Polynomial ℚ)
    (h : den.toPowerSeries * PowerSeries.mk a = num.toPowerSeries) :
    ∃ r : Polynomial ℚ,
      den.toPowerSeries * PowerSeries.mk (fun n => a (n + 1)) = r.toPowerSeries := by
  let T := PowerSeries.mk (fun n => a (n + 1))
  have hsplit : PowerSeries.mk a = PowerSeries.X * T + PowerSeries.C (a 0) := by
    simpa only [PowerSeries.coeff_mk, PowerSeries.constantCoeff_mk, T] using
      PowerSeries.eq_X_mul_shift_add_const (PowerSeries.mk a)
  let P := num - den * Polynomial.C (a 0)
  have he : (P : PowerSeries ℚ) = PowerSeries.X * ((den : PowerSeries ℚ) * T) := by
    change (den : PowerSeries ℚ) * PowerSeries.mk a = (num : PowerSeries ℚ) at h
    rw [hsplit, mul_add] at h
    change ((num - den * Polynomial.C (a 0) : Polynomial ℚ) : PowerSeries ℚ) = _
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, ← h]
    ring
  have h0 : P.coeff 0 = 0 := by
    rw [← Polynomial.coeff_coe, he, PowerSeries.coeff_zero_X_mul]
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr h0
  rw [hr, Polynomial.coe_mul, Polynomial.coe_X] at he
  exact ⟨r, (mul_left_cancel₀ PowerSeries.X_ne_zero he).symm⟩

private theorem rational_shift (a : ℕ → ℚ) (num den : Polynomial ℚ)
    (h : den.toPowerSeries * PowerSeries.mk a = num.toPowerSeries) (k : ℕ) :
    ∃ r : Polynomial ℚ,
      den.toPowerSeries * PowerSeries.mk (fun n => a (k + n)) = r.toPowerSeries := by
  induction k with
  | zero => exact ⟨num, by simpa only [Nat.zero_add] using h⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨r', hr'⟩ := rational_shift_one (fun n => a (k + n)) r den hr
    have hn : (fun n => a (k + (n + 1))) = (fun n => a (k + 1 + n)) := by
      funext n
      congr 1
      omega
    exact ⟨r', by simpa only [Nat.succ_eq_add_one, hn] using hr'⟩

-- A principal open set in the target over which the plane map has finite fibers.
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (f g : MvPolynomial (Fin 2) (ZMod p)),
  let K := AlgebraicClosure (ZMod p)
  let v := fun (h : MvPolynomial (Fin 2) (ZMod p)) (z : K × K) =>
    MvPolynomial.aeval ![z.1, z.2] h
  ∃ h : MvPolynomial (Fin 2) (ZMod p), h ≠ 0 ∧
    ∀ y, v h y ≠ 0 → {z | (v f z, v g z) = y}.Finite

-- Only finitely many fibers contain a curve component of a fixed plane curve.
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (f g h : MvPolynomial (Fin 2) (ZMod p)), h ≠ 0 →
  let K := AlgebraicClosure (ZMod p)
  let v := fun (h : MvPolynomial (Fin 2) (ZMod p)) (z : K × K) =>
    MvPolynomial.aeval ![z.1, z.2] h
  {y | ¬ {z | v h z = 0 ∧ (v f z, v g z) = y}.Finite}.Finite

-- The graph correspondence on a constructible domain with quasi-finite second projection.
-- Shuddhodan, arXiv 1901.02827v3, Theorem 1.0.3(2).
-- The truth assignments of the tests give disjoint locally closed strata.
-- Their disjoint union is the domain, and the target is the affine plane.
-- Finite geometric closed fibers imply quasi-finiteness for this finite type map.
-- The geometric points over the Frobenius graph are exactly the sets below.
def H3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (f g : MvPolynomial (Fin 2) (ZMod p)),
  let K := AlgebraicClosure (ZMod p)
  let v := fun (h : MvPolynomial (Fin 2) (ZMod p)) (z : K × K) =>
    MvPolynomial.aeval ![z.1, z.2] h
  ∀ (r : ℕ) (t : Fin r → MvPolynomial (Fin 2) (ZMod p)) (b : (Fin r → Prop) → Prop),
    let S := {z | b (fun i => v (t i) z = 0)}
    let fix := fun n => {z ∈ S | (v f z, v g z) = (z.1 ^ (p ^ n), z.2 ^ (p ^ n))}
    (∀ y, {z ∈ S | (v f z, v g z) = y}.Finite) →
    ∃ start : ℕ,
      ∃ numerator denominator : Polynomial ℚ, denominator.coeff 0 ≠ 0 ∧
        denominator.toPowerSeries * PowerSeries.mk (fun n => ((fix (start + n)).ncard : ℚ)) =
          numerator.toPowerSeries

-- Every finite set of geometric points lies in a finite field grid.
def H4 : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (S : Set (AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p))), S.Finite →
  ∃ d : ℕ, let E := {z : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p) |
    z.1 ^ (p ^ d) = z.1 ∧ z.2 ^ (p ^ d) = z.2}
  S ⊆ E ∧ E.Finite

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_50672.main := by
  intro h1 h2 h3 h4 p hp f g
  let K := AlgebraicClosure (ZMod p)
  let v := fun (h : MvPolynomial (Fin 2) (ZMod p)) (z : K × K) =>
    MvPolynomial.aeval ![z.1, z.2] h
  let F := f.map (Int.castRingHom (ZMod p))
  let G := g.map (Int.castRingHom (ZMod p))
  let m := fun z => (v F z, v G z)
  obtain ⟨h, hn, hopen⟩ := h1 p F G
  let C := {z | v h z = 0}
  let bad := {y | ¬ (C ∩ m ⁻¹' {y}).Finite}
  obtain ⟨d, hd, hE⟩ := h4 p bad (h2 p F G h hn)
  let E := {z : K × K | z.1 ^ (p ^ d) = z.1 ∧ z.2 ^ (p ^ d) = z.2}
  let S := ((Cᶜ ∩ m ⁻¹' Cᶜ) ∪ ((C ∩ Eᶜ) ∩ m ⁻¹' Eᶜ)) ∪ E
  let pull := fun (a : MvPolynomial (Fin 2) (ZMod p)) => a.eval₂ MvPolynomial.C ![F,G]
  let a : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.X 0 ^ (p ^ d) - MvPolynomial.X 0
  let c : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.X 1 ^ (p ^ d) - MvPolynomial.X 1
  let t : Fin 6 → MvPolynomial (Fin 2) (ZMod p) := ![h, pull h, a, c, pull a, pull c]
  let b : (Fin 6 → Prop) → Prop := fun q =>
    ((¬ q 0 ∧ ¬ q 1) ∨ ((q 0 ∧ ¬ (q 2 ∧ q 3)) ∧ ¬ (q 4 ∧ q 5))) ∨ (q 2 ∧ q 3)
  have hS : {z | b (fun i => v (t i) z = 0)} = S := by
    ext z
    have hpull (q : MvPolynomial (Fin 2) (ZMod p)) : v (pull q) z = v q (m z) :=
      value_subst q z F G
    have ha (w : K × K) : v a w = w.1 ^ (p ^ d) - w.1 := by
      simp [v, a]
    have hc (w : K × K) : v c w = w.2 ^ (p ^ d) - w.2 := by
      simp [v, c]
    change (((¬ v h z = 0 ∧ ¬ v (pull h) z = 0) ∨
      ((v h z = 0 ∧ ¬ (v a z = 0 ∧ v c z = 0)) ∧
        ¬ (v (pull a) z = 0 ∧ v (pull c) z = 0))) ∨
        (v a z = 0 ∧ v c z = 0)) ↔ z ∈ S
    simp only [hpull, ha, hc, sub_eq_zero, S, C, E, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  have hfib (y : K × K) : (S ∩ m ⁻¹' {y}).Finite := by
    have hA : ((Cᶜ ∩ m ⁻¹' Cᶜ) ∩ m ⁻¹' {y}).Finite := by
      by_cases hy : y ∈ C
      · apply Set.finite_empty.subset
        intro z hz
        have heq : m z = y := hz.2
        exact hz.1.2 (heq ▸ hy)
      · exact (hopen y hy).subset Set.inter_subset_right
    have hB : (((C ∩ Eᶜ) ∩ m ⁻¹' Eᶜ) ∩ m ⁻¹' {y}).Finite := by
      by_cases hy : y ∈ E
      · apply Set.finite_empty.subset
        intro z hz
        have heq : m z = y := hz.2
        exact hz.1.2 (heq ▸ hy)
      · have hb : (C ∩ m ⁻¹' {y}).Finite := by
          by_contra hf
          exact hy (hd hf)
        exact hb.subset fun _ hz => ⟨hz.1.1.1, hz.2⟩
    simpa only [S, Set.union_inter_distrib_right] using
      (hA.union hB).union (hE.inter_of_left (m ⁻¹' {y}))
  have hfull (n : ℕ) :
      {z | m z = (z.1 ^ (p ^ n), z.2 ^ (p ^ n))} = quasiFixedPoints p f g n := by
    ext z
    have hcast : (algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)) =
        Int.castRingHom K := Subsingleton.elim _ _
    have hf : v F z = f.eval₂ (Int.castRingHom K) ![z.1,z.2] := by
      simp [F, v, MvPolynomial.aeval_def, hcast]
    have hg : v G z = g.eval₂ (Int.castRingHom K) ![z.1,z.2] := by
      simp [G, v, MvPolynomial.aeval_def, hcast]
    let w := (z.1 ^ (p ^ n), z.2 ^ (p ^ n))
    change m z = w ↔ _
    simp only [m, w, Prod.ext_iff, hf, hg]
    rfl
  have heq (n : ℕ) :
      {z ∈ S | m z = (z.1 ^ (p ^ n), z.2 ^ (p ^ n))} = quasiFixedPoints p f g n := by
    rw [← hfull n]
    ext z
    let w := (z.1 ^ (p ^ n), z.2 ^ (p ^ n))
    change (z ∈ S ∧ m z = w) ↔ m z = w
    refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
    by_cases he : z ∈ E
    · exact Or.inr he
    by_cases hc : z ∈ C
    · refine Or.inl (Or.inr ⟨⟨hc, he⟩, fun hy => he ?_⟩)
      have hw : w ∈ E := hz ▸ hy
      exact (grid_fr_iff z d n).mp hw
    · refine Or.inl (Or.inl ⟨hc, fun hy => hc ?_⟩)
      have hw : v h w = 0 := hz ▸ hy
      rw [show v h w = (v h z) ^ (p ^ n) from value_fr h z n] at hw
      exact eq_zero_of_pow_eq_zero hw
  have hh := h3 p F G 6 t b
  change (∀ y, ({z | b (fun i => v (t i) z = 0)} ∩ m ⁻¹' {y}).Finite) →
    ∃ start : ℕ,
      ∃ numerator denominator : Polynomial ℚ, denominator.coeff 0 ≠ 0 ∧
        denominator.toPowerSeries * PowerSeries.mk (fun n =>
          (({z ∈ {a | b (fun i => v (t i) a = 0)} |
            m z = (z.1 ^ (p ^ (start + n)), z.2 ^ (p ^ (start + n)))}).ncard : ℚ)) =
          numerator.toPowerSeries at hh
  rw [hS] at hh
  obtain ⟨N, hf⟩ := eventually_finite_plane p F G
  obtain ⟨start, num, den, hc, he⟩ := hh hfib
  have hr : den.toPowerSeries * PowerSeries.mk
      (fun n => ((quasiFixedPoints p f g (start + n)).ncard : ℚ)) = num.toPowerSeries := by
    simpa only [heq] using he
  obtain ⟨r, hr'⟩ := rational_shift
    (fun n => ((quasiFixedPoints p f g (start + n)).ncard : ℚ)) num den hr N
  have hs : N ≤ start + N := by omega
  refine ⟨start + N, ?_, r, den, hc, ?_⟩
  · intro n hn
    rw [← hfull n]
    exact hf n (hs.trans hn)
  · simpa only [Nat.add_assoc] using hr'

end OMA.R_mo_50672_R1
