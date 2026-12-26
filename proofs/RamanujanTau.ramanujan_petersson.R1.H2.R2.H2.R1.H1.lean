import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1

/-!
# Proof of `RamanujanTau.ramanujan_petersson.R1.H2.R2.H2.R1.H1`

Evaluates the exact singular Weierstrass cubic contribution (`4 * A ^ 3 + 27 * B ^ 2 = 0`) to the
10th homogeneous Chebyshev sum over any finite field `K` of cardinality `q = p ^ (m + 1)` with
prime `p ≥ 5`:
1. Since `2 ≠ 0` and `3 ≠ 0` in `K`, the map `t ↦ (-3 * t ^ 2, 2 * t ^ 3)` bijects `K` onto
   `{(A, B) ∈ K × K | 4 * A ^ 3 + 27 * B ^ 2 = 0}`.
2. For `t = 0`, `s ↦ (s ^ 2, s ^ 3)` bijects `K` onto `{(x, y) | y ^ 2 = x ^ 3}`, so `a = 0` and
   the summand is `-q ^ 5`.
3. For each of the `q - 1` nonzero `t ∈ K`, `x ^ 3 - 3 * t ^ 2 * x + 2 * t ^ 3 = (x - t) ^ 2 * (x + 2 * t)`
   gives one affine point at `x = t` and a bijection `s ↦ (s ^ 2 - 2 * t, s * (s ^ 2 - 3 * t))`
   from `{s ∈ K | s ^ 2 ≠ 3 * t}` onto the points with `x ≠ t`. Since `{s ∈ K | s ^ 2 = 3 * t}`
   has cardinality `0` or `2`, `a ∈ {1, -1}`, so every even power of `a` equals `1`, giving
   `Wsing = -q ^ 5 + (q - 1) * (1 - 9 * q + 28 * q ^ 2 - 35 * q ^ 3 + 15 * q ^ 4 - q ^ 5)`.
-/

namespace OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H1

open Finset

private lemma prime_cast_ne_zero {p m r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : r ≠ p)
    {K : Type} [Field K] [Fintype K] (hcard : Fintype.card K = p ^ (m + 1)) :
    (r : K) ≠ 0 := by
  intro h0
  have hnsmul : r • (1 : K) = 0 := by simpa only [nsmul_eq_mul, mul_one] using h0
  have hdvd_r : addOrderOf (1 : K) ∣ r := addOrderOf_dvd_of_nsmul_eq_zero hnsmul
  have hdvd_card : addOrderOf (1 : K) ∣ Fintype.card K := addOrderOf_dvd_card
  have hne1 : addOrderOf (1 : K) ≠ 1 := by
    intro h1
    have h1m := addOrderOf_nsmul_eq_zero (1 : K)
    rw [h1, one_nsmul] at h1m
    exact one_ne_zero h1m
  have heq : addOrderOf (1 : K) = r := (hr.eq_one_or_self_of_dvd _ hdvd_r).resolve_left hne1
  rw [heq, hcard] at hdvd_card
  have hrp : r ∣ p := hr.dvd_of_dvd_pow hdvd_card
  exact hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hrp)

private lemma cusp_card {K : Type} [Field K] [Fintype K] [DecidableEq K] :
    ((Finset.univ : Finset (K × K)).filter
      (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + (0 : K) * xy.1 + (0 : K))).card = Fintype.card K := by
  symm
  refine Finset.card_bij (fun (s : K) _ => (s ^ 2, s ^ 3)) ?_ ?_ ?_
  · intro s _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    ring
  · intro s1 _ s2 _ h
    have h2 : s1 ^ 2 = s2 ^ 2 := congrArg Prod.fst h
    have h3 : s1 ^ 3 = s2 ^ 3 := congrArg Prod.snd h
    by_cases hs1 : s1 = 0
    · subst hs1
      have : s2 ^ 2 = 0 := by simpa using h2.symm
      exact (sq_eq_zero_iff.mp this).symm
    · have hsq_ne : s1 ^ 2 ≠ 0 := pow_ne_zero 2 hs1
      have hmul : s1 * s1 ^ 2 = s2 * s1 ^ 2 := by
        calc s1 * s1 ^ 2 = s1 ^ 3 := by ring
          _ = s2 ^ 3 := h3
          _ = s2 * s2 ^ 2 := by ring
          _ = s2 * s1 ^ 2 := by rw [h2]
      exact mul_right_cancel₀ hsq_ne hmul
  · intro xy hxy
    have heq : xy.2 ^ 2 = xy.1 ^ 3 := by
      have h := (Finset.mem_filter.mp hxy).2
      simpa only [zero_mul, add_zero] using h
    by_cases hx : xy.1 = 0
    · refine ⟨0, Finset.mem_univ _, ?_⟩
      have hy : xy.2 = 0 := sq_eq_zero_iff.mp (by simpa [hx] using heq)
      ext <;> simp [hx, hy]
    · refine ⟨xy.2 / xy.1, Finset.mem_univ _, ?_⟩
      ext
      · dsimp only
        field_simp [hx]
        exact heq
      · dsimp only
        field_simp [hx]
        calc xy.2 ^ 3 = xy.2 * xy.2 ^ 2 := by ring
          _ = xy.2 * xy.1 ^ 3 := by rw [heq]

private lemma node_card {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {t : K} (ht : t ≠ 0) :
    let N := ((Finset.univ : Finset (K × K)).filter
      (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + (-(3 : K) * t ^ 2) * xy.1 + (2 : K) * t ^ 3)).card
    N = Fintype.card K + 1 ∨ N + 1 = Fintype.card K := by
  intro N
  set P := (Finset.univ : Finset (K × K)).filter
    (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + (-(3 : K) * t ^ 2) * xy.1 + (2 : K) * t ^ 3)
  set P0 := P.filter (fun xy => xy.1 = t)
  set P1 := P.filter (fun xy => xy.1 ≠ t)
  have hP_split : P0.card + P1.card = P.card := by
    have hdisj : Disjoint P0 P1 := by
      refine Finset.disjoint_left.mpr fun xy h0 h1 => ?_
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
    have hunion : P0 ∪ P1 = P := by
      ext xy
      simp only [P0, P1, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hP0 : P0.card = 1 := by
    have heq : P0 = {(t, (0 : K))} := by
      ext ⟨x, y⟩
      simp only [P0, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hcurve, rfl⟩
        refine ⟨rfl, sq_eq_zero_iff.mp ?_⟩
        rw [hcurve]
        ring
      · rintro ⟨rfl, rfl⟩
        exact ⟨by ring, rfl⟩
    rw [heq, Finset.card_singleton]
  set Sgood := (Finset.univ : Finset K).filter (fun s => s ^ 2 ≠ (3 : K) * t)
  set Sbad := (Finset.univ : Finset K).filter (fun s => s ^ 2 = (3 : K) * t)
  have hP1 : P1.card = Sgood.card := by
    symm
    refine Finset.card_bij
      (fun (s : K) _ => (s ^ 2 - (2 : K) * t, s * (s ^ 2 - (3 : K) * t))) ?_ ?_ ?_
    · intro s hs
      have hne : s ^ 2 ≠ (3 : K) * t := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ring⟩, ?_⟩
      intro heq
      apply hne
      linear_combination heq
    · intro s1 hs1 s2 hs2 h
      have hne1 : s1 ^ 2 - (3 : K) * t ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hs1).2
      have hfst : s1 ^ 2 - (2 : K) * t = s2 ^ 2 - (2 : K) * t := congrArg Prod.fst h
      have hsnd : s1 * (s1 ^ 2 - (3 : K) * t) = s2 * (s2 ^ 2 - (3 : K) * t) := congrArg Prod.snd h
      have hsq : s1 ^ 2 - (3 : K) * t = s2 ^ 2 - (3 : K) * t := by linear_combination hfst
      rw [← hsq] at hsnd
      exact mul_right_cancel₀ hne1 hsnd
    · intro xy hxy
      obtain ⟨hxyP, hne⟩ := Finset.mem_filter.mp hxy
      have hcurve : xy.2 ^ 2 = (xy.1 - t) ^ 2 * (xy.1 + (2 : K) * t) := by
        have h := (Finset.mem_filter.mp hxyP).2
        linear_combination h
      have hxt : xy.1 - t ≠ 0 := sub_ne_zero.mpr hne
      set s := xy.2 / (xy.1 - t)
      have hs_sq : s ^ 2 = xy.1 + (2 : K) * t := by
        dsimp only [s]
        field_simp [hxt]
        linear_combination hcurve
      refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro hbad
        apply hne
        linear_combination hbad - hs_sq
      · ext
        · dsimp only
          linear_combination hs_sq
        · dsimp only [s]
          have hsub : (xy.2 / (xy.1 - t)) ^ 2 - (3 : K) * t = xy.1 - t := by
            linear_combination hs_sq
          rw [hsub]
          field_simp [hxt]
  have hS_split : Sgood.card + Sbad.card = Fintype.card K := by
    have hdisj : Disjoint Sgood Sbad := by
      refine Finset.disjoint_left.mpr fun s hg hb => ?_
      exact (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hb).2
    have hunion : Sgood ∪ Sbad = Finset.univ := by
      ext s
      simp only [Sgood, Sbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  by_cases hbad_ne : Sbad.Nonempty
  · obtain ⟨s0, hs0⟩ := hbad_ne
    have hs0_eq : s0 ^ 2 = (3 : K) * t := (Finset.mem_filter.mp hs0).2
    have hs0_ne : s0 ≠ 0 := by
      intro h0
      rw [h0] at hs0_eq
      have : (3 : K) * t = 0 := by simpa using hs0_eq.symm
      exact mul_ne_zero h3 ht this
    have hne_neg : s0 ≠ -s0 := by
      intro heq
      have : (2 : K) * s0 = 0 := by linear_combination heq
      exact mul_ne_zero h2 hs0_ne this
    have hSbad_eq : Sbad = {s0, -s0} := by
      ext s
      simp only [Sbad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [← hs0_eq, sq_eq_sq_iff_eq_or_eq_neg]
    have hSbad_card : Sbad.card = 2 := by
      rw [hSbad_eq, Finset.card_pair hne_neg]
    right
    change P.card + 1 = Fintype.card K
    omega
  · have hSbad_card : Sbad.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hbad_ne)
    left
    change P.card = Fintype.card K + 1
    omega

theorem prove_H1 : OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1.H1 := by
  intro p hp hp5 m K _ _ hcard
  let := Classical.decEq K
  have hp' : p.Prime := Nat.prime_iff.mpr hp
  have h2 : (2 : K) ≠ 0 := prime_cast_ne_zero hp' Nat.prime_two (by omega) hcard
  have h3 : (3 : K) ≠ 0 := prime_cast_ne_zero hp' Nat.prime_three (by omega) hcard
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = (3 : K) * (3 : K) * (3 : K) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero h3 h3) h3
  set q : ℤ := (p ^ (m + 1) : ℤ)
  set F : K × K → ℤ := fun AB =>
    let a : ℤ := q -
      (((Finset.univ : Finset (K × K)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + AB.1 * xy.1 + AB.2)).card : ℤ)
    a ^ 10 - 9 * q * a ^ 8 + 28 * q ^ 2 * a ^ 6 - 35 * q ^ 3 * a ^ 4 +
      15 * q ^ 4 * a ^ 2 - q ^ 5
  change ∑ AB ∈ (Finset.univ : Finset (K × K)).filter
      (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 = 0), F AB =
    -q ^ 5 + (q - 1) * (1 - 9 * q + 28 * q ^ 2 - 35 * q ^ 3 + 15 * q ^ 4 - q ^ 5)
  have hbij :
      ∑ AB ∈ (Finset.univ : Finset (K × K)).filter
          (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 = 0), F AB =
        ∑ t : K, F (-(3 : K) * t ^ 2, (2 : K) * t ^ 3) := by
    symm
    refine Finset.sum_bij (fun (t : K) _ => (-(3 : K) * t ^ 2, (2 : K) * t ^ 3))
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ring
    · intro t1 _ t2 _ h
      have hfst : -(3 : K) * t1 ^ 2 = -(3 : K) * t2 ^ 2 := congrArg Prod.fst h
      have hsnd : (2 : K) * t1 ^ 3 = (2 : K) * t2 ^ 3 := congrArg Prod.snd h
      have hsq : t1 ^ 2 = t2 ^ 2 := mul_left_cancel₀ (neg_ne_zero.mpr h3) hfst
      have hcb : t1 ^ 3 = t2 ^ 3 := mul_left_cancel₀ h2 hsnd
      by_cases ht1 : t1 = 0
      · subst ht1
        have : t2 ^ 2 = 0 := by simpa using hsq.symm
        exact (sq_eq_zero_iff.mp this).symm
      · have hsq_ne : t1 ^ 2 ≠ 0 := pow_ne_zero 2 ht1
        have hmul : t1 * t1 ^ 2 = t2 * t1 ^ 2 := by
          calc t1 * t1 ^ 2 = t1 ^ 3 := by ring
            _ = t2 ^ 3 := hcb
            _ = t2 * t2 ^ 2 := by ring
            _ = t2 * t1 ^ 2 := by rw [hsq]
        exact mul_right_cancel₀ hsq_ne hmul
    · intro AB hAB
      have hsing : (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 = 0 := (Finset.mem_filter.mp hAB).2
      by_cases hA : AB.1 = 0
      · refine ⟨0, Finset.mem_univ _, ?_⟩
        have hB2 : (27 : K) * AB.2 ^ 2 = 0 := by simpa [hA] using hsing
        have hB : AB.2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hB2).resolve_left h27)
        ext <;> simp [hA, hB]
      · refine ⟨-(3 : K) * AB.2 / ((2 : K) * AB.1), Finset.mem_univ _, ?_⟩
        ext
        · dsimp only
          field_simp [h2, hA]
          linear_combination -hsing
        · dsimp only
          field_simp [h2, hA]
          linear_combination -AB.2 * hsing
  rw [hbij, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K))]
  have h0 : F (-(3 : K) * (0 : K) ^ 2, (2 : K) * (0 : K) ^ 3) = -q ^ 5 := by
    simp only [F, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero]
    have hcusp : ((Finset.univ : Finset (K × K)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + (0 : K) * xy.1 + (0 : K))).card = Fintype.card K :=
      cusp_card
    rw [hcusp, hcard]
    have hq : ((p ^ (m + 1) : ℕ) : ℤ) = q := by simp [q]
    rw [hq]
    ring
  have hnz : ∀ t ∈ (Finset.univ : Finset K).erase 0,
      F (-(3 : K) * t ^ 2, (2 : K) * t ^ 3) =
        1 - 9 * q + 28 * q ^ 2 - 35 * q ^ 3 + 15 * q ^ 4 - q ^ 5 := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have hnc := node_card h2 h3 ht0
    dsimp only [F]
    have hq : ((Fintype.card K : ℕ) : ℤ) = q := by rw [hcard]; simp [q]
    rcases hnc with hplus | hminus
    · have ha : q - ((((Finset.univ : Finset (K × K)).filter
          (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + (-(3 : K) * t ^ 2) * xy.1 + (2 : K) * t ^ 3)).card : ℕ) : ℤ) = -1 := by
        rw [hplus]; push_cast; rw [hq]; ring
      rw [ha]; ring
    · have ha : q - ((((Finset.univ : Finset (K × K)).filter
          (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + (-(3 : K) * t ^ 2) * xy.1 + (2 : K) * t ^ 3)).card : ℕ) : ℤ) = 1 := by
        have hcast : ((((Finset.univ : Finset (K × K)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + (-(3 : K) * t ^ 2) * xy.1 + (2 : K) * t ^ 3)).card : ℕ) : ℤ) + 1 = q := by
          rw [← hq]; exact_mod_cast hminus
        linarith
      rw [ha]; ring
  rw [h0, Finset.sum_congr rfl hnz, Finset.sum_const, nsmul_eq_mul]
  have hcard_erase : (((Finset.univ : Finset K).erase 0).card : ℤ) = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ, hcard]
    have hpos : 1 ≤ p ^ (m + 1) := Nat.one_le_pow _ _ hp'.pos
    rw [Nat.cast_sub hpos]
    simp [q]
  rw [hcard_erase]

end OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1.H1 :=
  OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H1.prove_H1
