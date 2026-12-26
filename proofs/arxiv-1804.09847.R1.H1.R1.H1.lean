import OMAReductions.R_arxiv_1804_09847_R1_H1_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.Arxiv180409847Weil

open Classical in
private noncomputable def quadChar (F : Type*) [Field F] [Fintype F] (u : F) : ℤ :=
  if u = 0 then 0 else if IsSquare u then 1 else -1

section Part1

open OMA.S_arxiv_1804_09847 Polynomial

private lemma mem_monicOfDegree_iff {K : Type} [Field K] [Fintype K] {m : ℕ} {P : K[X]} :
    P ∈ monicOfDegree K m ↔ P.Monic ∧ P.natDegree = m := by
  classical
  refine ⟨fun hP => ?_, fun h => OMA.R_arxiv_1804_09847_R1.mem_monicOfDegree h.1 h.2⟩
  rcases Finset.mem_image.1 hP with ⟨c, -, rfl⟩
  have hlt : (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).degree < (X ^ m : K[X]).degree := by
    rw [degree_X_pow, degree_lt_iff_coeff_zero]
    intro j hj
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ => by rw [coeff_C_mul_X_pow, if_neg (by omega)]
  exact ⟨(monic_X_pow m).add_of_left hlt, by
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]⟩

private lemma pow_pow_eq_self {R : Type*} [Monoid R] {a : R} {q : ℕ} (ha : a ^ q = a) (m : ℕ) :
    a ^ (q ^ m) = a := by
  induction m with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, ha]

private lemma two_ne_zero_of_odd_card (L : Type*) [Field L] [Fintype L]
    (hL : Odd (Fintype.card L)) : (2 : L) ≠ 0 := by
  intro h2
  have hdvd : addOrderOf (1 : L) ∣ 2 :=
    addOrderOf_dvd_of_nsmul_eq_zero (by simpa [nsmul_eq_mul] using h2)
  have hne1 : addOrderOf (1 : L) ≠ 1 := fun h => by
    have h0 := addOrderOf_nsmul_eq_zero (1 : L)
    rw [h, one_nsmul] at h0
    exact one_ne_zero h0
  have hord : addOrderOf (1 : L) = 2 :=
    (Nat.dvd_prime Nat.prime_two).1 hdvd |>.resolve_left hne1
  have h2dvd : 2 ∣ Fintype.card L := hord ▸ addOrderOf_dvd_card
  rcases hL with ⟨k, hk⟩
  omega

private lemma quadChar_eq_pow_half (L : Type*) [Field L] [Fintype L]
    (hL : Odd (Fintype.card L)) {v : L} (hv : v ≠ 0) :
    v ^ ((Fintype.card L - 1) / 2) = (quadChar L v : L) := by
  classical
  set n := Fintype.card L with hn_def
  set r := (n - 1) / 2
  have hn_gt : 1 < n := Fintype.one_lt_card
  have h2mul : 2 * r = n - 1 := by rcases hL with ⟨k, hk⟩; omega
  have hpos : 0 < r := by rcases hL with ⟨k, hk⟩; omega
  unfold quadChar
  rw [if_neg hv]
  split_ifs with hsq
  · rcases hsq with ⟨w, rfl⟩
    have hw : w ≠ 0 := fun h => hv (by simp [h])
    rw [← sq, ← pow_mul, h2mul]
    simpa [hn_def] using FiniteField.pow_card_sub_one_eq_one w hw
  · have hsq1 : (v ^ r) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, h2mul]
      simpa [hn_def] using FiniteField.pow_card_sub_one_eq_one v hv
    rcases sq_eq_one_iff.1 hsq1 with h1 | hneg1
    · exfalso
      let u : Lˣ := Units.mk0 v hv
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 (hg u)
      have hpow : g ^ (z * (r : ℤ)) = 1 := by
        rw [zpow_mul, hz, zpow_natCast]
        ext
        simpa [u] using h1
      have hord : orderOf g = n - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      have hdvd : (orderOf g : ℤ) ∣ z * (r : ℤ) := orderOf_dvd_iff_zpow_eq_one.2 hpow
      rw [hord, ← h2mul, Nat.cast_mul, Nat.cast_ofNat] at hdvd
      obtain ⟨t, rfl⟩ := Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.2 hpos.ne') hdvd
      refine hsq ⟨((g ^ t : Lˣ) : L), ?_⟩
      have hu : u = g ^ t * g ^ t := by rw [← hz, two_mul, zpow_add]
      simpa [u] using congrArg (fun x : Lˣ => (x : L)) hu
    · simpa using hneg1

private lemma geom_sum_odd_props {a : ℕ} (ha : Odd a) (m : ℕ) :
    (a ^ m - 1) / 2 = ((a - 1) / 2) * (∑ j ∈ Finset.range m, a ^ j) ∧
    (∑ j ∈ Finset.range m, a ^ j) % 2 = m % 2 := by
  have ha1 : 1 ≤ a := by rcases ha with ⟨k, rfl⟩; omega
  have h2a : 2 ∣ a - 1 := by rcases ha with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hgeom : a ^ m - 1 = (a - 1) * ∑ j ∈ Finset.range m, a ^ j := by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih]
      have h1 : 1 ≤ a ^ r := Nat.one_le_pow r a ha1
      have h2 : a ^ r ≤ a * a ^ r := Nat.le_mul_of_pos_left _ (by omega)
      have h3 : (a - 1) * a ^ r = a * a ^ r - a ^ r := by rw [Nat.sub_mul, one_mul]
      rw [h3, pow_succ']
      omega
  refine ⟨by rw [hgeom, mul_comm (a - 1), Nat.mul_div_assoc _ h2a, mul_comm], ?_⟩
  clear hgeom
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    rcases ha.pow (n := r) with ⟨t, ht⟩
    omega

private lemma chi_of_monic_irreducible {K : Type} [Field K] (D P : K[X])
    (hPm : P.Monic) (hPi : Irreducible P) : chi D P = residueSymbol D P := by
  classical
  unfold chi
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hPi, hPm.normalize_eq_self,
    Multiset.map_singleton, Multiset.prod_singleton]

private lemma card_adjoinRoot {K : Type} [Field K] [Fintype K] {P : K[X]}
    (hPm : P.Monic) [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] :
    Fintype.card (AdjoinRoot P) = (Fintype.card K) ^ P.natDegree := by
  rw [Module.card_eq_pow_finrank (K := K) (V := AdjoinRoot P),
    (AdjoinRoot.powerBasis' hPm).finrank, AdjoinRoot.powerBasis'_dim]

open Classical in
private theorem prime_sum_eq_field_sum
    (K : Type) [Field K] [Fintype K] (hq : Fintype.card K % 4 = 1)
    (D : K[X]) (hD_monic : D.Monic) (hD_sqf : Squarefree D) (hD_deg : 0 < D.natDegree)
    (k : ℕ) (hk : 0 < k) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (f : F[X]),
      Fintype.card F = (Fintype.card K) ^ k ∧
      f.Monic ∧ Squarefree f ∧ f.natDegree = D.natDegree ∧
      (∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)) =
        ∑ x : F, (quadChar F (f.eval x) : ℝ) := by
  let _ := hD_deg
  set q := Fintype.card K with hq_def
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hq_odd : Odd q := ⟨q / 2, by omega⟩
  have hqk_gt : 1 < q ^ k := one_lt_pow₀ hq_gt hk.ne'
  set p := ringChar K
  have : CharP K p := ringChar.charP K
  obtain ⟨r, hp_prime, hr⟩ := FiniteField.card K p
  have : Fact p.Prime := ⟨hp_prime⟩
  have hq_eq : q = p ^ (r : ℕ) := by simpa [hq_def] using hr
  have hq_zero : (q : K) = 0 := by
    rw [hq_eq, Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow r.ne_zero]
  set g : K[X] := X ^ (q ^ k) - X with hg_def
  have hlt_g : (X : K[X]).degree < (X ^ (q ^ k) : K[X]).degree := by
    rw [degree_X, degree_X_pow]
    exact_mod_cast hqk_gt
  have hg_monic : g.Monic := (monic_X_pow (q ^ k)).sub_of_left hlt_g
  have hg_deg : g.natDegree = q ^ k := by
    rw [hg_def, sub_eq_add_neg,
      natDegree_add_eq_left_of_degree_lt (by rwa [degree_neg]), natDegree_X_pow]
  have hg_ne : g ≠ 0 := hg_monic.ne_zero
  have hg_deriv : g.derivative = -1 := by
    rw [hg_def, derivative_sub, derivative_X_pow, derivative_X]
    have hqk_zero : ((q ^ k : ℕ) : K) = 0 := by rw [Nat.cast_pow, hq_zero, zero_pow hk.ne']
    simp [hqk_zero]
  have hg_sep : g.Separable := ⟨0, -1, by simp [hg_deriv]⟩
  let F : Type := g.SplittingField
  have : Finite F := Module.finite_of_finite K
  let : Fintype F := Fintype.ofFinite F
  have hF_pow : ∀ x : F, x ^ (q ^ k) = x := by
    have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
    have hqk_eq : q ^ k = p ^ ((r : ℕ) * k) := by rw [hq_eq, pow_mul]
    let S : IntermediateField K F :=
      { carrier := {x : F | x ^ (q ^ k) = x}
        mul_mem' := fun ha hb => by show (_ * _) ^ _ = _; rw [mul_pow, ha, hb]
        one_mem' := one_pow _
        add_mem' := fun ha hb => by
          show (_ + _) ^ _ = _; rw [hqk_eq, add_pow_char_pow, ← hqk_eq, ha, hb]
        zero_mem' := zero_pow (by positivity)
        algebraMap_mem' := fun c => by
          show (algebraMap K F c) ^ _ = _
          rw [← map_pow, pow_pow_eq_self (FiniteField.pow_card c) k]
        inv_mem' := fun {a} ha => by change a⁻¹ ^ (q ^ k) = a⁻¹; rw [inv_pow, ha] }
    have hS_top : S.toSubalgebra = ⊤ := by
      rw [eq_top_iff, ← SplittingField.adjoin_rootSet (f := g), Algebra.adjoin_le_iff]
      intro a ha
      rw [Polynomial.mem_rootSet_of_ne hg_ne] at ha
      exact sub_eq_zero.1 (by simpa [hg_def, map_sub, map_pow] using ha)
    intro x
    have hx : x ∈ S.toSubalgebra := by rw [hS_top]; trivial
    exact hx
  have hgF_ne : g.map (algebraMap K F) ≠ 0 := (hg_monic.map _).ne_zero
  have hgF_splits : (g.map (algebraMap K F)).Splits := SplittingField.splits g
  have hgF_sep : (g.map (algebraMap K F)).Separable := hg_sep.map
  have hgF_roots_univ : (g.map (algebraMap K F)).roots.toFinset = Finset.univ := by
    ext x
    simp only [Multiset.mem_toFinset, mem_roots hgF_ne, IsRoot.def, Finset.mem_univ, iff_true]
    simp [hg_def, hF_pow x]
  have hF_card : Fintype.card F = q ^ k := by
    calc
      Fintype.card F = (g.map (algebraMap K F)).roots.toFinset.card := by
        rw [hgF_roots_univ]; rfl
      _ = (g.map (algebraMap K F)).roots.card :=
        Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hgF_sep)
      _ = (g.map (algebraMap K F)).natDegree :=
        (Polynomial.Splits.natDegree_eq_card_roots hgF_splits).symm
      _ = q ^ k := by rw [hg_monic.natDegree_map, hg_deg]
  have hF_finrank : Module.finrank K F = k :=
    Nat.pow_right_injective hq_gt <| by
      dsimp only
      rw [← hF_card, Module.card_eq_pow_finrank (K := K) (V := F)]
  have hF_odd : Odd (Fintype.card F) := hF_card ▸ hq_odd.pow
  set f : F[X] := D.map (algebraMap K F) with hf_def
  refine ⟨F, inferInstance, inferInstance, f, hF_card, hD_monic.map _,
    (PerfectField.separable_iff_squarefree.2 hD_sqf).map.squarefree,
    hD_monic.natDegree_map _, ?_⟩
  have hmin_mem : ∀ x : F,
      minpoly K x ∈ k.divisors.biUnion (fun d => (monicOfDegree K d).filter Irreducible) := by
    intro x
    have hx_int : IsIntegral K x := IsIntegral.of_finite K x
    have hd_dvd : (minpoly K x).natDegree ∣ k := by
      have h2 := Module.finrank_mul_finrank K (IntermediateField.adjoin K {x}) F
      rw [IntermediateField.adjoin.finrank hx_int, hF_finrank] at h2
      exact ⟨_, h2.symm⟩
    refine Finset.mem_biUnion.2 ⟨_, Nat.mem_divisors.2 ⟨hd_dvd, hk.ne'⟩, Finset.mem_filter.2
      ⟨mem_monicOfDegree_iff.2 ⟨minpoly.monic hx_int, rfl⟩, minpoly.irreducible hx_int⟩⟩
  have hdisj : Set.PairwiseDisjoint (k.divisors : Set ℕ)
      (fun d => (monicOfDegree K d).filter Irreducible) := by
    intro d1 _ d2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    rw [Finset.mem_filter, mem_monicOfDegree_iff] at hP1 hP2
    exact hne (hP1.1.2.symm.trans hP2.1.2)
  have hfiber_card : ∀ d ∈ k.divisors, ∀ P ∈ (monicOfDegree K d).filter Irreducible,
      (Finset.univ.filter (fun x : F => minpoly K x = P)).card = d := by
    intro d hd P hP
    rw [Finset.mem_filter, mem_monicOfDegree_iff] at hP
    rcases hP with ⟨⟨hPm, hPd⟩, hPi⟩
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.1 hd
    have hP_dvd_g : P ∣ g := by
      have : Fact (Irreducible P) := ⟨hPi⟩
      have : Module.Finite K (AdjoinRoot P) := hPm.finite_adjoinRoot
      have : Finite (AdjoinRoot P) := Module.finite_of_finite K
      let : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P)
      have hcard_L : Fintype.card (AdjoinRoot P) = q ^ d := by
        simpa [hPd, hq_def] using card_adjoinRoot hPm
      have hα_d : (AdjoinRoot.root P) ^ (q ^ d) = AdjoinRoot.root P := by
        simpa [hcard_L] using FiniteField.pow_card (AdjoinRoot.root P)
      rcases hd_dvd with ⟨m, rfl⟩
      have hα_k : (AdjoinRoot.root P) ^ (q ^ (d * m)) = AdjoinRoot.root P := by
        rw [pow_mul]; exact pow_pow_eq_self hα_d m
      rw [← AdjoinRoot.mk_eq_zero, hg_def, map_sub, map_pow, AdjoinRoot.mk_X, hα_k, sub_self]
    have hPF_dvd : P.map (algebraMap K F) ∣ g.map (algebraMap K F) :=
      Polynomial.map_dvd _ hP_dvd_g
    have hPF_ne : P.map (algebraMap K F) ≠ 0 := (hPm.map _).ne_zero
    have hset : Finset.univ.filter (fun x : F => minpoly K x = P) =
        (P.map (algebraMap K F)).roots.toFinset := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
        mem_roots hPF_ne, IsRoot.def]
      rw [eval_map, ← aeval_def]
      exact ⟨fun hx => hx ▸ minpoly.aeval K x,
        fun hx => (minpoly.eq_of_irreducible_of_monic hPi hx hPm).symm⟩
    rw [hset, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hgF_sep.of_dvd hPF_dvd)),
      ← Polynomial.Splits.natDegree_eq_card_roots (hgF_splits.of_dvd hgF_ne hPF_dvd),
      hPm.natDegree_map, hPd]
  have hchar_eq : ∀ d ∈ k.divisors, ∀ P ∈ (monicOfDegree K d).filter Irreducible,
      ∀ x : F, minpoly K x = P → (chi D P : ℝ) ^ (k / d) = (quadChar F (f.eval x) : ℝ) := by
    intro d hd P hP x hx
    rw [Finset.mem_filter, mem_monicOfDegree_iff] at hP
    rcases hP with ⟨⟨hPm, hPd⟩, hPi⟩
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.1 hd
    rw [chi_of_monic_irreducible D P hPm hPi, hf_def, eval_map, ← aeval_def]
    norm_cast
    by_cases hPD : P ∣ D
    · have hkd_pos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hd_dvd)
        (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hd_dvd; omega)
      have haeval : aeval x D = 0 := by
        rcases hPD with ⟨Q, rfl⟩
        rw [map_mul, ← hx, minpoly.aeval K x, zero_mul]
      simp [residueSymbol, quadChar, hPD, haeval, zero_pow hkd_pos.ne']
    · have hu_ne : aeval x D ≠ 0 := fun h0 => hPD (hx ▸ minpoly.dvd K x h0)
      have : Fact (Irreducible P) := ⟨hPi⟩
      have : Module.Finite K (AdjoinRoot P) := hPm.finite_adjoinRoot
      have : Finite (AdjoinRoot P) := Module.finite_of_finite K
      let : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P)
      have hL_card : Fintype.card (AdjoinRoot P) = q ^ d := by
        simpa [hPd, hq_def] using card_adjoinRoot hPm
      set w : AdjoinRoot P := AdjoinRoot.mk P D
      have hw_ne : w ≠ 0 := fun h0 => hPD (AdjoinRoot.mk_eq_zero.1 h0)
      have hsq_iff : IsSquare w ↔ ∃ g0 : K[X], P ∣ g0 ^ 2 - D := by
        constructor
        · rintro ⟨y, hy⟩
          obtain ⟨g0, rfl⟩ := AdjoinRoot.mk_surjective y
          exact ⟨g0, AdjoinRoot.mk_eq_zero.1 (by rw [map_sub, map_pow, sq, ← hy, sub_self])⟩
        · rintro ⟨g0, hg0⟩
          have h0 := AdjoinRoot.mk_eq_zero.2 hg0
          rw [map_sub, map_pow, sq, sub_eq_zero] at h0
          exact ⟨AdjoinRoot.mk P g0, h0.symm⟩
      have hqL : quadChar (AdjoinRoot P) w = residueSymbol D P := by
        unfold quadChar residueSymbol
        simp only [if_neg hw_ne, if_neg hPD, hsq_iff]
      have heulerL : w ^ ((q ^ d - 1) / 2) = (residueSymbol D P : AdjoinRoot P) := by
        rw [← hL_card, ← hqL]
        exact quadChar_eq_pow_half (AdjoinRoot P) (hL_card ▸ hq_odd.pow) hw_ne
      have hxP : P.eval₂ (algebraMap K F) x = 0 := by
        rw [← aeval_def, ← hx]; exact minpoly.aeval K x
      let φ : AdjoinRoot P →+* F := AdjoinRoot.lift (algebraMap K F) x hxP
      have hpow_d : (aeval x D) ^ ((q ^ d - 1) / 2) = (residueSymbol D P : F) := by
        have h1 := congrArg φ heulerL
        rw [map_pow, map_intCast] at h1
        simpa [φ, w, AdjoinRoot.lift_mk, ← aeval_def] using h1
      set m := k / d
      have hdm : d * m = k := Nat.mul_div_cancel' hd_dvd
      obtain ⟨hdiv, hmod⟩ := geom_sum_odd_props (a := q ^ d) hq_odd.pow m
      have hres_pm : residueSymbol D P = 1 ∨ residueSymbol D P = -1 := by
        unfold residueSymbol; rw [if_neg hPD]; split_ifs <;> simp
      have hpow_k : (aeval x D) ^ ((q ^ k - 1) / 2) = ((residueSymbol D P ^ m : ℤ) : F) := by
        rw [← hdm, pow_mul, hdiv, pow_mul, hpow_d]
        rcases hres_pm with h1 | hneg1
        · simp [h1]
        · rw [hneg1]
          push_cast
          rw [neg_one_pow_eq_pow_mod_two, hmod, ← neg_one_pow_eq_pow_mod_two]
      have hcast_eq : ((residueSymbol D P ^ m : ℤ) : F) = (quadChar F (aeval x D) : F) :=
        hpow_k.symm.trans (by rw [← hF_card]; exact quadChar_eq_pow_half F hF_odd hu_ne)
      have ha_pm : residueSymbol D P ^ m = 1 ∨ residueSymbol D P ^ m = -1 := by
        rcases hres_pm with h1 | hneg1
        · left; simp [h1]
        · rw [hneg1]; exact neg_one_pow_eq_or ℤ m
      have hb_pm : quadChar F (aeval x D) = 1 ∨ quadChar F (aeval x D) = -1 := by
        unfold quadChar; rw [if_neg hu_ne]; split_ifs <;> simp
      have h1ne : (1 : F) ≠ -1 := fun h => two_ne_zero_of_odd_card F hF_odd <| by
        have h0 : (1 : F) + 1 = 0 := by rw [← sub_neg_eq_add, sub_eq_zero]; exact h
        simpa [one_add_one_eq_two] using h0
      rcases ha_pm with ha | ha <;> rcases hb_pm with hb | hb
      · rw [ha, hb]
      · rw [ha, hb] at hcast_eq; simp at hcast_eq; exact absurd hcast_eq h1ne
      · rw [ha, hb] at hcast_eq; simp at hcast_eq; exact absurd hcast_eq.symm h1ne
      · rw [ha, hb]
  symm
  calc
    ∑ x : F, (quadChar F (f.eval x) : ℝ)
        = ∑ P ∈ k.divisors.biUnion (fun d => (monicOfDegree K d).filter Irreducible),
            ∑ x ∈ Finset.univ.filter (fun x : F => minpoly K x = P),
              (quadChar F (f.eval x) : ℝ) :=
          (Finset.sum_fiberwise_of_maps_to (fun x _ => hmin_mem x) _).symm
    _ = ∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          ∑ x ∈ Finset.univ.filter (fun x : F => minpoly K x = P),
            (quadChar F (f.eval x) : ℝ) := Finset.sum_biUnion hdisj
    _ = ∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d) := by
        refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun P hP => ?_
        have hconst : ∀ x ∈ Finset.univ.filter (fun x : F => minpoly K x = P),
            (quadChar F (f.eval x) : ℝ) = (chi D P : ℝ) ^ (k / d) := fun x hx =>
          (hchar_eq d hd P hP x (Finset.mem_filter.1 hx).2).symm
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfiber_card d hd P hP, nsmul_eq_mul]

end Part1

section Part2

open Polynomial Finset
open scoped BigOperators

private lemma card_prime_pow (F : Type*) [Field F] [Fintype F] :
    ∃ (p m : ℕ), p.Prime ∧ CharP F p ∧ Fintype.card F = p ^ m ∧ 0 < m := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have : CharP F p := hp
  have hp_prime : p.Prime := CharP.char_is_prime F p
  obtain ⟨n, _, hn⟩ := FiniteField.card F p
  exact ⟨p, n, hp_prime, hp, by simpa using hn, n.pos⟩

private lemma add_pow_card {F : Type*} [Field F] [Fintype F] (a b : F[X]) :
    (a + b) ^ Fintype.card F = a ^ Fintype.card F + b ^ Fintype.card F := by
  obtain ⟨p, m, hp, hchar, hcard, _⟩ := card_prime_pow F
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := hchar
  rw [hcard]
  exact add_pow_char_pow (p := p) a b m

private lemma hasseDeriv_natDegree_le {R : Type*} [CommRing R] (r : ℕ) (p : R[X]) :
    (hasseDeriv r p).natDegree ≤ p.natDegree - r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [hasseDeriv_coeff]
  have hgt : p.natDegree < n + r := by omega
  rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

private lemma hasseDeriv_eq_zero_of_natDegree_lt {R : Type*} [CommRing R] {r : ℕ} {p : R[X]}
    (h : p.natDegree < r) : hasseDeriv r p = 0 := by
  ext n
  rw [hasseDeriv_coeff, coeff_zero, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma choose_mul_card_eq_zero {F : Type*} [Field F] [Fintype F]
    (j r : ℕ) (hr0 : 0 < r) (hrQ : r < Fintype.card F) :
    ((j * Fintype.card F).choose r : F) = 0 := by
  set Q := Fintype.card F
  by_cases hj : j = 0
  · subst hj
    simp [Nat.choose_eq_zero_of_lt hr0]
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
  have h1 : ((X + 1 : F[X]) ^ (j * Q)).coeff r = ((j * Q).choose r : F) := by
    rw [add_pow]
    simp only [one_pow, mul_one, finsetSum_coeff, coeff_mul_natCast, coeff_X_pow]
    rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hkr
      simp [Ne.symm hkr]
    · intro hr_not
      exfalso
      apply hr_not
      rw [Finset.mem_range]
      have : Q ≤ j * Q := Nat.le_mul_of_pos_left Q hj1
      omega
  have h2 : (X + 1 : F[X]) ^ (j * Q) = (X ^ Q + 1 : F[X]) ^ j := by
    rw [mul_comm, pow_mul, add_pow_card, one_pow]
  have h3 : ((X ^ Q + 1 : F[X]) ^ j).coeff r = 0 := by
    rw [add_pow]
    simp only [one_pow, mul_one, finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    rw [← pow_mul, mul_comm Q i, coeff_mul_natCast, coeff_X_pow]
    split_ifs with heq
    · exfalso
      have : r % Q = 0 := by rw [heq]; simp
      rw [Nat.mod_eq_of_lt hrQ] at this
      omega
    · simp
  rw [← h1, h2, h3]

private lemma hasseDeriv_X_pow_mul_card {F : Type*} [Field F] [Fintype F]
    (j r : ℕ) (hr0 : 0 < r) (hrQ : r < Fintype.card F) :
    hasseDeriv r (X ^ (j * Fintype.card F) : F[X]) = 0 := by
  ext n
  rw [hasseDeriv_coeff, coeff_zero, coeff_X_pow]
  split_ifs with heq
  · rw [heq, choose_mul_card_eq_zero j r hr0 hrQ, zero_mul]
  · simp

private lemma hasseDeriv_mul_X_pow_card {F : Type*} [Field F] [Fintype F]
    (p : F[X]) (j r : ℕ) (hrQ : r < Fintype.card F) :
    hasseDeriv r (p * X ^ (j * Fintype.card F)) = hasseDeriv r p * X ^ (j * Fintype.card F) := by
  rw [hasseDeriv_mul, Finset.sum_eq_single (r, 0)]
  · simp
  · intro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hb0 : 0 < b := by
      by_contra hb
      have hb' : b = 0 := by omega
      have ha' : a = r := by omega
      exact hne (Prod.ext ha' hb')
    have hbQ : b < Fintype.card F := by omega
    rw [hasseDeriv_X_pow_mul_card j b hb0 hbQ, mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero r))

private noncomputable def shiftPoly {F : Type*} [CommRing F] : F[X] →+* (F[X])[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) (X + Polynomial.C X)

private lemma shiftPoly_coeff {F : Type*} [CommRing F] (g : F[X]) (r : ℕ) :
    (shiftPoly g).coeff r = hasseDeriv r g := by
  induction g using Polynomial.induction_on' generalizing r with
  | add p q hp hq =>
    rw [map_add, coeff_add, map_add, hp, hq]
  | monomial n a =>
    rw [shiftPoly, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
      RingHom.comp_apply]
    rw [add_pow]
    simp only [Finset.mul_sum, finsetSum_coeff]
    rw [Polynomial.C_mul_X_pow_eq_monomial, hasseDeriv_monomial]
    have hterm : ∀ k : ℕ,
        (C (C a) * (X ^ k * (C X : (F[X])[X]) ^ (n - k) * ((n.choose k : ℕ) : (F[X])[X]))).coeff r =
          if k = r then (n.choose k : F) • (C a * X ^ (n - k)) else 0 := by
      intro k
      have heq : C (C a) * (X ^ k * (C X : (F[X])[X]) ^ (n - k) * ((n.choose k : ℕ) : (F[X])[X])) =
          C ((n.choose k : F) • (C a * X ^ (n - k))) * X ^ k := by
        rw [Algebra.smul_def, ← C_pow]
        simp only [C_mul, map_natCast]
        ring
      rw [heq, coeff_C_mul_X_pow]
      by_cases hkr : k = r
      · simp [hkr]
      · simp [hkr, Ne.symm hkr]
    simp_rw [hterm]
    by_cases hrn : r ≤ n
    · rw [Finset.sum_eq_single r]
      · simp [← Polynomial.C_mul_X_pow_eq_monomial, Algebra.smul_def]
        ring
      · intro k _ hkr
        simp [hkr]
      · intro hr_not
        exfalso
        exact hr_not (Finset.mem_range.mpr (by omega))
    · have h0 : ∀ k ∈ Finset.range (n + 1),
          (if k = r then (n.choose k : F) • (C a * X ^ (n - k)) else 0) = 0 := by
        intro k hk
        rw [Finset.mem_range] at hk
        simp [show k ≠ r by omega]
      rw [Finset.sum_eq_zero h0, Nat.choose_eq_zero_of_lt (by omega)]
      simp

private lemma shiftPoly_natDegree_le {F : Type*} [CommRing F] (g : F[X]) :
    (shiftPoly g).natDegree ≤ g.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro r hr
  rw [shiftPoly_coeff]
  exact hasseDeriv_eq_zero_of_natDegree_lt hr

private lemma hasseDeriv_pow_decomp {F : Type*} [CommRing F] [IsDomain F]
    (f : F[X]) (E r : ℕ) (hrE : r ≤ E) :
    ∃ U : F[X], U.natDegree ≤ r * (f.natDegree - 1) ∧
      f ^ r * hasseDeriv r (f ^ E) = f ^ E * U := by
  set d := f.natDegree
  set H : (F[X])[X] := shiftPoly f - C f
  have hH0 : H.coeff 0 = 0 := by
    simp [H, shiftPoly_coeff]
  have hHdeg : H.natDegree ≤ d := by
    calc H.natDegree ≤ max (shiftPoly f).natDegree (C f).natDegree := natDegree_sub_le _ _
      _ ≤ max d 0 := max_le_max (shiftPoly_natDegree_le f) (by simp)
      _ = d := by omega
  have hHpow_zero : ∀ s m : ℕ, m < s → (H ^ s).coeff m = 0 := by
    intro s
    induction s with
    | zero => intro m hm; omega
    | succ s ih =>
      intro m hm
      rw [pow_succ, coeff_mul]
      apply Finset.sum_eq_zero
      intro ⟨a, b⟩ hab
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      by_cases hb : b = 0
      · rw [hb, hH0, mul_zero]
      · rw [ih a (by omega), zero_mul]
  have hHpow_deg : ∀ s : ℕ, (H ^ s).natDegree ≤ s * d := by
    intro s
    calc (H ^ s).natDegree ≤ s * H.natDegree := natDegree_pow_le
      _ ≤ s * d := Nat.mul_le_mul_left s hHdeg
  have hHpow_coeff_deg : ∀ s m : ℕ, ((H ^ s).coeff m).natDegree ≤ s * d - m := by
    intro s
    induction s with
    | zero =>
      intro m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [pow_zero, coeff_one, if_neg hm]; simp
    | succ s ih =>
      intro m
      rw [pow_succ, coeff_mul]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro ⟨a, b⟩ hab
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      by_cases hb0 : b = 0
      · simp [hb0, hH0]
      by_cases ha_hi : s * d < a
      · have : (H ^ s).coeff a = 0 :=
          coeff_eq_zero_of_natDegree_lt ((hHpow_deg s).trans_lt ha_hi)
        simp [this]
      by_cases hb_hi : d < b
      · have : H.coeff b = 0 :=
          coeff_eq_zero_of_natDegree_lt (hHdeg.trans_lt hb_hi)
        simp [this]
      have hHb : H.coeff b = hasseDeriv b f := by
        simp [H, coeff_C, hb0, shiftPoly_coeff]
      rw [hHb]
      calc ((H ^ s).coeff a * hasseDeriv b f).natDegree
          ≤ ((H ^ s).coeff a).natDegree + (hasseDeriv b f).natDegree := natDegree_mul_le
        _ ≤ (s * d - a) + (d - b) := Nat.add_le_add (ih a) (hasseDeriv_natDegree_le b f)
        _ = (s + 1) * d - m := by
          have : a ≤ s * d := not_lt.mp ha_hi
          have : b ≤ d := not_lt.mp hb_hi
          have : a + b = m := hab
          rw [add_mul, one_mul]
          omega
  have hshift_pow : shiftPoly (f ^ E) = (H + C f) ^ E := by
    rw [map_pow]
    congr 1
    simp [H]
  have hderiv : hasseDeriv r (f ^ E) =
      ∑ s ∈ Finset.range (r + 1), (E.choose s : F) • (f ^ (E - s) * (H ^ s).coeff r) := by
    rw [← shiftPoly_coeff, hshift_pow, add_pow, finsetSum_coeff]
    have hsplit : Finset.range (E + 1) =
        Finset.range (r + 1) ∪ (Finset.range (E + 1) \ Finset.range (r + 1)) := by
      ext s
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
      omega
    rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
    have htail : ∑ s ∈ Finset.range (E + 1) \ Finset.range (r + 1),
        (H ^ s * C f ^ (E - s) * ↑(E.choose s)).coeff r = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hs
      rw [← C_pow, coeff_mul_natCast, coeff_mul_C, hHpow_zero s r (by omega), zero_mul, zero_mul]
    rw [htail, add_zero]
    apply Finset.sum_congr rfl
    intro s _
    rw [← C_pow, coeff_mul_natCast, coeff_mul_C, Algebra.smul_def, Polynomial.algebraMap_eq,
      C_eq_natCast]
    ring
  refine ⟨∑ s ∈ Finset.range (r + 1), (E.choose s : F) • (f ^ (r - s) * (H ^ s).coeff r), ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro s hs
    rw [Finset.mem_range] at hs
    refine (natDegree_smul_le _ _).trans ?_
    by_cases hsd : s * d < r
    · have : (H ^ s).coeff r = 0 :=
        coeff_eq_zero_of_natDegree_lt ((hHpow_deg s).trans_lt hsd)
      simp [this]
    · calc (f ^ (r - s) * (H ^ s).coeff r).natDegree
          ≤ (f ^ (r - s)).natDegree + ((H ^ s).coeff r).natDegree := natDegree_mul_le
        _ ≤ (r - s) * d + (s * d - r) := Nat.add_le_add natDegree_pow_le (hHpow_coeff_deg s r)
        _ ≤ r * (d - 1) := by
          rcases Nat.eq_zero_or_pos d with hd0 | hdpos
          · rw [hd0] at hsd ⊢
            simp at hsd ⊢
          · have hsle : s ≤ r := by omega
            have h1 : (r - s) * d + s * d = r * d := by
              rw [← add_mul, Nat.sub_add_cancel hsle]
            have h2 : r ≤ s * d := not_lt.mp hsd
            have h3 : r * d = r * (d - 1) + r := by
              conv_lhs => rw [show d = (d - 1) + 1 by omega]
              rw [mul_add, mul_one]
            omega
  · rw [hderiv, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_range] at hs
    rw [mul_smul_comm, mul_smul_comm]
    congr 1
    have hpow : f ^ r * f ^ (E - s) = f ^ E * f ^ (r - s) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [← mul_assoc, hpow, mul_assoc]

private lemma rootMultiplicity_ge_of_hasseDeriv_zero {F : Type*} [Field F]
    {P : F[X]} (hP : P ≠ 0) (x : F) (M : ℕ)
    (h : ∀ r < M, (hasseDeriv r P).eval x = 0) :
    M ≤ P.rootMultiplicity x := by
  have hdvd : X ^ M ∣ taylor x P := by
    rw [Polynomial.X_pow_dvd_iff]
    intro r hr
    rw [taylor_coeff]
    exact h r hr
  obtain ⟨R, hR⟩ := hdvd
  have hPeq : P = (X - C x) ^ M * R.comp (X - C x) := by
    have h1 : (taylor x P).comp (X - C x) = P := by
      rw [Polynomial.taylor_apply, Polynomial.comp_assoc]
      simp [sub_add_cancel]
    rw [← h1, hR, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [Polynomial.le_rootMultiplicity_iff hP]
  exact ⟨R.comp (X - C x), hPeq⟩

private lemma card_roots_mul_le_natDegree {F : Type*} [Field F] [DecidableEq F]
    {P : F[X]} (S : Finset F) (M : ℕ)
    (h : ∀ x ∈ S, M ≤ P.rootMultiplicity x) :
    M * S.card ≤ P.natDegree := by
  have h1 : M * S.card = ∑ _x ∈ S, M := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ _x ∈ S, M ≤ ∑ x ∈ S, P.roots.count x := by
    apply Finset.sum_le_sum
    intro x hx
    rw [Polynomial.count_roots]
    exact h x hx
  have h3 : ∑ x ∈ S, P.roots.count x ≤ P.roots.card := by
    have hsub : S.val.bind (fun x => Multiset.replicate (P.roots.count x) x) ≤ P.roots := by
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a ∈ S
      · have hcount : Multiset.count a (S.val.bind (fun x => Multiset.replicate (P.roots.count x) x)) =
            P.roots.count a := by
          rw [Multiset.count_bind]
          change (∑ x ∈ S, Multiset.count a (Multiset.replicate (P.roots.count x) x)) = _
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba
            simp [Multiset.count_replicate, hba]
          · intro hna
            exact absurd ha hna
        rw [hcount]
      · have hcount : Multiset.count a (S.val.bind (fun x => Multiset.replicate (P.roots.count x) x)) = 0 := by
          rw [Multiset.count_bind]
          change (∑ x ∈ S, Multiset.count a (Multiset.replicate (P.roots.count x) x)) = 0
          apply Finset.sum_eq_zero
          intro b hb
          have hba : b ≠ a := fun heq => ha (heq ▸ hb)
          simp [Multiset.count_replicate, hba]
        rw [hcount]
        exact Nat.zero_le _
    have hcard := Multiset.card_le_card hsub
    simpa [Multiset.card_bind] using hcard
  exact (h1.trans_le (h2.trans h3)).trans (Polynomial.card_roots' P)

private lemma pow_card_eq_sum {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    f ^ Fintype.card F =
      ∑ r ∈ Finset.range (f.natDegree + 1), C (f.coeff r) * X ^ (r * Fintype.card F) := by
  set Q := Fintype.card F
  have hsum : f = ∑ r ∈ Finset.range (f.natDegree + 1), C (f.coeff r) * X ^ r :=
    Polynomial.as_sum_range_C_mul_X_pow f
  conv_lhs => rw [hsum]
  have hpow_sum : ∀ (S : Finset ℕ) (g : ℕ → F[X]),
      (∑ r ∈ S, g r) ^ Q = ∑ r ∈ S, (g r) ^ Q := by
    intro S g
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact zero_pow (Fintype.card_ne_zero)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_pow_card, ih, Finset.sum_insert ha]
  rw [hpow_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_pow, ← C_pow, FiniteField.pow_card, ← pow_mul]

private lemma block_coeff_eq {F : Type*} [CommRing F] {Q N : ℕ}
    (p : ℕ → F[X]) (hp : ∀ s < N, (p s).natDegree < Q) (s : ℕ) (hs : s < N) (r : ℕ) (hr : r < Q) :
    (∑ t ∈ Finset.range N, p t * X ^ (t * Q)).coeff (s * Q + r) = (p s).coeff r := by
  rw [finsetSum_coeff, Finset.sum_eq_single s]
  · rw [add_comm, coeff_mul_X_pow]
  · intro t ht hts
    rw [Finset.mem_range] at ht
    by_cases hle : t * Q ≤ s * Q + r
    · have hlt : t < s := by
        by_contra hge
        have : s + 1 ≤ t := by omega
        have : (s + 1) * Q ≤ t * Q := Nat.mul_le_mul_right Q this
        rw [add_mul, one_mul] at this
        omega
      have hdiff : Q ≤ s * Q + r - t * Q := by
        have : (t + 1) * Q ≤ s * Q := Nat.mul_le_mul_right Q (by omega)
        rw [add_mul, one_mul] at this
        omega
      have hrewrite : s * Q + r = (s * Q + r - t * Q) + t * Q := by omega
      rw [hrewrite, coeff_mul_X_pow]
      exact coeff_eq_zero_of_natDegree_lt ((hp t ht).trans_le hdiff)
    · rw [coeff_mul_X_pow']
      exact if_neg hle
  · intro hnot
    exact absurd (Finset.mem_range.mpr hs) hnot

private lemma block_eq_of_sum_eq {F : Type*} [CommRing F] {Q N : ℕ}
    (p q : ℕ → F[X]) (hp : ∀ s < N, (p s).natDegree < Q) (hq : ∀ s < N, (q s).natDegree < Q)
    (heq : ∑ t ∈ Finset.range N, p t * X ^ (t * Q) = ∑ t ∈ Finset.range N, q t * X ^ (t * Q)) :
    ∀ s < N, p s = q s := by
  intro s hs
  ext r
  by_cases hr : r < Q
  · rw [← block_coeff_eq p hp s hs r hr, heq, block_coeff_eq q hq s hs r hr]
  · rw [coeff_eq_zero_of_natDegree_lt ((hp s hs).trans_le (not_lt.mp hr)),
      coeff_eq_zero_of_natDegree_lt ((hq s hs).trans_le (not_lt.mp hr))]

private lemma stepanov_nonzero {F : Type*} [Field F] [Fintype F]
    (hQ_odd : Odd (Fintype.card F))
    (f : F[X]) (hf_sqf : Squarefree f) (hf_deg : 0 < f.natDegree)
    {K L : ℕ} (hK : 0 < K) (hKL_bound : 2 * K + f.natDegree - 2 < Fintype.card F)
    (a b : Fin L → F[X]) (ha_deg : ∀ j, (a j).natDegree < K) (hb_deg : ∀ j, (b j).natDegree < K)
    (hne : (∃ j, a j ≠ 0) ∨ (∃ j, b j ≠ 0)) :
    (∑ j : Fin L, a j * X ^ (j.1 * Fintype.card F)) +
      (∑ j : Fin L, b j * X ^ (j.1 * Fintype.card F)) * f ^ ((Fintype.card F - 1) / 2) ≠ 0 := by
  classical
  set Q := Fintype.card F
  set d := f.natDegree
  have hQpos : 0 < Q := Fintype.card_pos
  have hf0 : f ≠ 0 := fun h => by subst h; simp [d] at hf_deg
  set A : F[X] := ∑ j : Fin L, a j * X ^ (j.1 * Q)
  set B : F[X] := ∑ j : Fin L, b j * X ^ (j.1 * Q)
  intro hzero
  have hA_sum : A = ∑ t ∈ Finset.range L, (if h : t < L then a ⟨t, h⟩ else 0) * X ^ (t * Q) := by
    symm
    rw [← Fin.sum_univ_eq_sum_range (fun t => (if h : t < L then a ⟨t, h⟩ else 0) * X ^ (t * Q))]
    apply Finset.sum_congr rfl
    intro j _
    simp [j.2]
  have hB_sum : B = ∑ t ∈ Finset.range L, (if h : t < L then b ⟨t, h⟩ else 0) * X ^ (t * Q) := by
    symm
    rw [← Fin.sum_univ_eq_sum_range (fun t => (if h : t < L then b ⟨t, h⟩ else 0) * X ^ (t * Q))]
    apply Finset.sum_congr rfl
    intro j _
    simp [j.2]
  have hKltQ : K ≤ Q := by omega
  have hB_ne : ∃ j, b j ≠ 0 := by
    rcases hne with ⟨j₀, hj₀⟩ | hb
    · by_contra hall
      push Not at hall
      have hB0 : B = 0 := Finset.sum_eq_zero (fun j _ => by simp [hall j])
      have hA0 : A = 0 := by simpa [hB0] using hzero
      have hzero_sum : (∑ t ∈ Finset.range L, (0 : F[X]) * X ^ (t * Q)) = 0 := by simp
      have hblocks := block_eq_of_sum_eq
        (fun t => if h : t < L then a ⟨t, h⟩ else 0) (fun _ => 0)
        (fun t ht => by simp only [ht, dite_true]; exact (ha_deg ⟨t, ht⟩).trans_le hKltQ)
        (fun _ _ => by simp [hQpos])
        (hA_sum.symm.trans (hA0.trans hzero_sum.symm))
      have := hblocks j₀.1 j₀.2
      simp only [j₀.2, dite_true] at this
      exact hj₀ this
    · exact hb
  have hB_poly_ne : B ≠ 0 := by
    intro hB0
    obtain ⟨j₀, hj₀⟩ := hB_ne
    have hzero_sum : (∑ t ∈ Finset.range L, (0 : F[X]) * X ^ (t * Q)) = 0 := by simp
    have hblocks := block_eq_of_sum_eq
      (fun t => if h : t < L then b ⟨t, h⟩ else 0) (fun _ => 0)
      (fun t ht => by simp only [ht, dite_true]; exact (hb_deg ⟨t, ht⟩).trans_le hKltQ)
      (fun _ _ => by simp [hQpos])
      (hB_sum.symm.trans (hB0.trans hzero_sum.symm))
    have := hblocks j₀.1 j₀.2
    simp only [j₀.2, dite_true] at this
    exact hj₀ this
  have hA_eq : A = -(B * f ^ ((Q - 1) / 2)) := eq_neg_of_add_eq_zero_left hzero
  have hA_poly_ne : A ≠ 0 := by
    rw [hA_eq, neg_ne_zero]
    exact mul_ne_zero hB_poly_ne (pow_ne_zero _ hf0)
  have hA_ne : ∃ j, a j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hA_poly_ne (Finset.sum_eq_zero (fun j _ => by simp [hall j]))
  have hmain : f * A ^ 2 = B ^ 2 * f ^ Q := by
    rw [hA_eq, neg_sq, mul_pow, ← pow_mul]
    obtain ⟨m, hm⟩ := hQ_odd
    have hexp : (Q - 1) / 2 * 2 + 1 = Q := by omega
    have hpow : f ^ ((Q - 1) / 2 * 2) * f = f ^ Q := by
      rw [← pow_succ, hexp]
    calc f * (B ^ 2 * f ^ ((Q - 1) / 2 * 2))
        = B ^ 2 * (f ^ ((Q - 1) / 2 * 2) * f) := by ring
      _ = B ^ 2 * f ^ Q := by rw [hpow]
  let Sa := Finset.univ.filter (fun j : Fin L => a j ≠ 0)
  let Sb := Finset.univ.filter (fun j : Fin L => b j ≠ 0)
  have hSa_ne : Sa.Nonempty := by
    obtain ⟨j, hj⟩ := hA_ne; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hSb_ne : Sb.Nonempty := by
    obtain ⟨j, hj⟩ := hB_ne; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let i0 : Fin L := Sa.max' hSa_ne
  let j0 : Fin L := Sb.max' hSb_ne
  have hi0_ne : a i0 ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem Sa hSa_ne)).2
  have hj0_ne : b j0 ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem Sb hSb_ne)).2
  have hi0_max : ∀ j : Fin L, i0 < j → a j = 0 := by
    intro j hj
    by_contra hne'
    have hmem : j ∈ Sa := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
    exact not_le_of_gt hj (Finset.le_max' Sa j hmem)
  have hj0_max : ∀ j : Fin L, j0 < j → b j = 0 := by
    intro j hj
    by_contra hne'
    have hmem : j ∈ Sb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
    exact not_le_of_gt hj (Finset.le_max' Sb j hmem)
  set N := max (2 * L) (2 * L + d + 1)
  let P_blk : ℕ → F[X] := fun s =>
    f * ∑ u : Fin L, ∑ v : Fin L, if u.1 + v.1 = s then a u * a v else 0
  let Q_blk : ℕ → F[X] := fun s =>
    ∑ r ∈ Finset.range (d + 1), ∑ u : Fin L, ∑ v : Fin L,
      if r + u.1 + v.1 = s then C (f.coeff r) * b u * b v else 0
  have hP_deg : ∀ s < N, (P_blk s).natDegree < Q := by
    intro s _
    have hsum_deg : (∑ u : Fin L, ∑ v : Fin L, if u.1 + v.1 = s then a u * a v else 0).natDegree ≤
        2 * K - 2 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro u _
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro v _
      split_ifs
      · have h1 := ha_deg u
        have h2 := ha_deg v
        exact natDegree_mul_le.trans (by omega)
      · simp
    calc (P_blk s).natDegree
        ≤ d + (∑ u : Fin L, ∑ v : Fin L, if u.1 + v.1 = s then a u * a v else 0).natDegree :=
          natDegree_mul_le
      _ ≤ d + (2 * K - 2) := Nat.add_le_add_left hsum_deg d
      _ < Q := by omega
  have hQ_deg : ∀ s < N, (Q_blk s).natDegree < Q := by
    intro s _
    have hdeg : (Q_blk s).natDegree ≤ 2 * K - 2 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro r _
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro u _
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro v _
      split_ifs
      · have h1 := hb_deg u
        have h2 := hb_deg v
        calc (C (f.coeff r) * b u * b v).natDegree
            ≤ (C (f.coeff r) * b u).natDegree + (b v).natDegree := natDegree_mul_le
          _ ≤ (b u).natDegree + (b v).natDegree :=
              Nat.add_le_add_right (natDegree_C_mul_le (f.coeff r) (b u)) _
          _ ≤ 2 * K - 2 := by omega
      · simp
    exact hdeg.trans_lt (by omega)
  have hLHS_blk : f * A ^ 2 = ∑ s ∈ Finset.range N, P_blk s * X ^ (s * Q) := by
    have h1 : f * A ^ 2 =
        ∑ u : Fin L, ∑ v : Fin L, f * (a u * a v) * X ^ ((u.1 + v.1) * Q) := by
      simp only [A, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      rw [add_mul, pow_add]; ring
    have h2 : (∑ s ∈ Finset.range N, P_blk s * X ^ (s * Q)) =
        ∑ s ∈ Finset.range N, ∑ u : Fin L, ∑ v : Fin L,
          (if u.1 + v.1 = s then f * (a u * a v) * X ^ (s * Q) else 0) := by
      apply Finset.sum_congr rfl; intro s _
      simp only [P_blk, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      split_ifs <;> ring
    rw [h1, h2]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.sum_eq_single (u.1 + v.1)]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  have hRHS_blk : B ^ 2 * f ^ Q = ∑ s ∈ Finset.range N, Q_blk s * X ^ (s * Q) := by
    have h1 : B ^ 2 * f ^ Q =
        ∑ r ∈ Finset.range (d + 1), ∑ u : Fin L, ∑ v : Fin L,
          (C (f.coeff r) * b u * b v) * X ^ ((r + u.1 + v.1) * Q) := by
      rw [pow_card_eq_sum f]
      simp only [B, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      rw [add_mul, add_mul, pow_add, pow_add]; ring
    have h2 : (∑ s ∈ Finset.range N, Q_blk s * X ^ (s * Q)) =
        ∑ s ∈ Finset.range N, ∑ r ∈ Finset.range (d + 1), ∑ u : Fin L, ∑ v : Fin L,
          (if r + u.1 + v.1 = s then (C (f.coeff r) * b u * b v) * X ^ (s * Q) else 0) := by
      apply Finset.sum_congr rfl; intro s _
      simp only [Q_blk, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      split_ifs <;> simp
    rw [h1, h2]
    conv_rhs =>
      rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r hr
    rw [Finset.mem_range] at hr
    conv_rhs =>
      rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    conv_rhs =>
      rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.sum_eq_single (r + u.1 + v.1)]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  have hblk_eq : ∀ s < N, P_blk s = Q_blk s :=
    block_eq_of_sum_eq P_blk Q_blk hP_deg hQ_deg (hLHS_blk.symm.trans (hmain.trans hRHS_blk))
  have hP_top : P_blk (2 * i0.1) = f * (a i0) ^ 2 := by
    simp only [P_blk, sq]
    congr 1
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single i0]
      · simp [two_mul]
      · intro v _ hv
        split_ifs with heq
        · exfalso; exact hv (Fin.ext (by omega))
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ i0) hnot
    · intro u _ hu
      apply Finset.sum_eq_zero
      intro v _
      split_ifs with heq
      · by_cases hgt : i0 < u
        · simp [hi0_max u hgt]
        · have hvgt : i0 < v := by
            show i0.1 < v.1
            have hu_le : u.1 ≤ i0.1 := not_lt.mp hgt
            have hu_ne : u.1 ≠ i0.1 := fun h => hu (Fin.ext h)
            omega
          simp [hi0_max v hvgt]
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ i0) hnot
  have hP_gt : ∀ s, 2 * i0.1 < s → P_blk s = 0 := by
    intro s hs
    simp only [P_blk]
    have h0 : (∑ u : Fin L, ∑ v : Fin L, if u.1 + v.1 = s then a u * a v else 0) = 0 := by
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v _
      split_ifs with heq
      · by_cases hgt : i0 < u
        · simp [hi0_max u hgt]
        · have hvgt : i0 < v := by
            show i0.1 < v.1
            have : u.1 ≤ i0.1 := not_lt.mp hgt
            omega
          simp [hi0_max v hvgt]
      · rfl
    rw [h0, mul_zero]
  have hQ_top : Q_blk (d + 2 * j0.1) = C f.leadingCoeff * (b j0) ^ 2 := by
    simp only [Q_blk, sq]
    rw [Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single j0]
      · rw [Finset.sum_eq_single j0]
        · rw [if_pos (by omega)]
          rw [Polynomial.leadingCoeff, mul_assoc]
        · intro v _ hv
          split_ifs with heq
          · exfalso; exact hv (Fin.ext (by omega))
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ j0) hnot
      · intro u _ hu
        apply Finset.sum_eq_zero; intro v _
        split_ifs with heq
        · by_cases hgt : j0 < u
          · simp [hj0_max u hgt]
          · have hvgt : j0 < v := by
              show j0.1 < v.1
              have hu_le : u.1 ≤ j0.1 := not_lt.mp hgt
              have hu_ne : u.1 ≠ j0.1 := fun h => hu (Fin.ext h)
              omega
            simp [hj0_max v hvgt]
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ j0) hnot
    · intro r hr hrd
      rw [Finset.mem_range] at hr
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v _
      split_ifs with heq
      · by_cases hgt : j0 < u
        · simp [hj0_max u hgt]
        · have hvgt : j0 < v := by
            show j0.1 < v.1
            have : u.1 ≤ j0.1 := not_lt.mp hgt
            omega
          simp [hj0_max v hvgt]
      · rfl
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
  have hQ_gt : ∀ s, d + 2 * j0.1 < s → Q_blk s = 0 := by
    intro s hs
    simp only [Q_blk]
    apply Finset.sum_eq_zero; intro r hr
    rw [Finset.mem_range] at hr
    apply Finset.sum_eq_zero; intro u _
    apply Finset.sum_eq_zero; intro v _
    split_ifs with heq
    · by_cases hgt : j0 < u
      · simp [hj0_max u hgt]
      · have hvgt : j0 < v := by
          show j0.1 < v.1
          have : u.1 ≤ j0.1 := not_lt.mp hgt
          omega
        simp [hj0_max v hvgt]
    · rfl
  have htop_eq : 2 * i0.1 = d + 2 * j0.1 := by
    have hPne : P_blk (2 * i0.1) ≠ 0 := by
      rw [hP_top]; exact mul_ne_zero hf0 (pow_ne_zero 2 hi0_ne)
    have hQne : Q_blk (d + 2 * j0.1) ≠ 0 := by
      rw [hQ_top]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf0))
        (pow_ne_zero 2 hj0_ne)
    have hle1 : 2 * i0.1 ≤ d + 2 * j0.1 := by
      by_contra hlt
      have := hblk_eq (2 * i0.1) (by omega)
      rw [hQ_gt _ (not_le.mp hlt)] at this
      exact hPne this
    have hle2 : d + 2 * j0.1 ≤ 2 * i0.1 := by
      by_contra hlt
      have := hblk_eq (d + 2 * j0.1) (by omega)
      rw [hP_gt _ (not_le.mp hlt)] at this
      exact hQne this.symm
    omega
  have hkey : f * (a i0) ^ 2 = C f.leadingCoeff * (b j0) ^ 2 := by
    have h1 := hblk_eq (2 * i0.1) (by omega)
    rw [hP_top, htop_eq, hQ_top] at h1
    exact h1
  have hf_not_unit : ¬ IsUnit f := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨π, hπ_irred, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_not_unit hf0
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irred
  have hπ2_ndvd : ¬ π ^ 2 ∣ f := by
    intro h2
    rw [sq] at h2
    exact hπ_irred.not_isUnit (hf_sqf π h2)
  have hfin_f : FiniteMultiplicity π f := FiniteMultiplicity.of_prime_left hπ_prime hf0
  have hfin_a : FiniteMultiplicity π (a i0) := FiniteMultiplicity.of_prime_left hπ_prime hi0_ne
  have hfin_b : FiniteMultiplicity π (b j0) := FiniteMultiplicity.of_prime_left hπ_prime hj0_ne
  have hm_f : multiplicity π f = 1 := by
    apply le_antisymm
    · by_contra hgt
      have h2le : (2 : ℕ∞) ≤ emultiplicity π f := by
        rw [hfin_f.emultiplicity_eq_multiplicity]
        exact_mod_cast (show 2 ≤ multiplicity π f by omega)
      exact hπ2_ndvd (pow_dvd_of_le_emultiplicity h2le)
    · have h1le : (1 : ℕ∞) ≤ emultiplicity π f :=
        le_emultiplicity_of_pow_dvd (by simpa using hπ_dvd)
      rw [hfin_f.emultiplicity_eq_multiplicity] at h1le
      exact_mod_cast h1le
  have hem_lc : emultiplicity π (C f.leadingCoeff) = 0 := by
    apply emultiplicity_eq_zero.mpr
    intro hdvd
    have hu : IsUnit (C f.leadingCoeff) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf0))
    exact hπ_irred.not_isUnit (isUnit_of_dvd_unit hdvd hu)
  have hem_eq := congrArg (emultiplicity π) hkey
  rw [emultiplicity_mul hπ_prime, emultiplicity_mul hπ_prime,
    emultiplicity_pow hπ_prime, emultiplicity_pow hπ_prime,
    hfin_f.emultiplicity_eq_multiplicity, hm_f, hem_lc, zero_add,
    hfin_a.emultiplicity_eq_multiplicity, hfin_b.emultiplicity_eq_multiplicity] at hem_eq
  norm_cast at hem_eq
  omega

private lemma param_finrank_ineq {Q d : ℕ} (hd : 0 < d) (hQ : 64 * d ^ 2 < Q) :
    let M := Nat.sqrt Q
    let L := M / 2 + 2 * d + 2
    let K := Q / 3
    (∑ r : Fin M, (K + L - 1 + r.1 * (d - 1))) < L * K + L * K := by
  intro M L K
  have hQ64 : 64 < Q := by nlinarith
  have hM2_le : M * M ≤ Q := Nat.sqrt_le Q
  have hM_ge : 8 * d ≤ M := by
    rw [Nat.le_sqrt]
    nlinarith
  have hsum_bound : (∑ r : Fin M, (K + L - 1 + r.1 * (d - 1))) ≤
      M * (K + L - 1) + M * M * (d - 1) / 2 := by
    have h1 : (∑ r : Fin M, (K + L - 1 + r.1 * (d - 1))) =
        M * (K + L - 1) + (∑ r : Fin M, r.1) * (d - 1) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, ← Finset.sum_mul]
    rw [h1]
    have htri : (∑ r : Fin M, r.1) * 2 ≤ M * M := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id_mul_two]
      exact Nat.mul_le_mul_left M (Nat.sub_le M 1)
    have htri2 : (∑ r : Fin M, r.1) * (d - 1) ≤ M * M * (d - 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc (∑ r : Fin M, r.1) * (d - 1) * 2
          = ((∑ r : Fin M, r.1) * 2) * (d - 1) := by ring
        _ ≤ (M * M) * (d - 1) := Nat.mul_le_mul_right (d - 1) htri
    omega
  have h2L_sub_M : 4 * d + 3 ≤ 2 * L - M := by dsimp [L]; omega
  have h2L_le : 2 * L ≤ M + 4 * d + 4 := by dsimp [L]; omega
  have h3K_ge : Q - 2 ≤ 3 * K := by dsimp [K]; omega
  have hM_mul_2L : 2 * (M * L) ≤ M * M + (4 * d + 4) * M := by
    calc 2 * (M * L) = M * (2 * L) := by ring
      _ ≤ M * (M + 4 * d + 4) := Nat.mul_le_mul_left M h2L_le
      _ = M * M + (4 * d + 4) * M := by ring
  have h4d4M : (4 * d + 4) * M ≤ Q := by
    have h1 : 4 * d + 4 ≤ 8 * d := by omega
    calc (4 * d + 4) * M ≤ (8 * d) * M := Nat.mul_le_mul_right M h1
      _ ≤ M * M := Nat.mul_le_mul_right M hM_ge
      _ ≤ Q := hM2_le
  have hmd : M * M + M * M * (d - 1) = M * M * d := by
    cases d with
    | zero => omega
    | succ d' => simp [Nat.mul_succ, add_comm]
  have h_lhs_le : 2 * (M * L) + M * M * (d - 1) ≤ (d + 1) * Q := by
    have h1 : M * M * d ≤ Q * d := Nat.mul_le_mul_right d hM2_le
    nlinarith
  have h3rhs : (4 * d + 3) * (Q - 2) ≤ 3 * (K * (2 * L - M)) := by
    calc (4 * d + 3) * (Q - 2)
        ≤ (4 * d + 3) * (3 * K) := Nat.mul_le_mul_left _ h3K_ge
      _ = 3 * (K * (4 * d + 3)) := by ring
      _ ≤ 3 * (K * (2 * L - M)) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left K h2L_sub_M)
  have hstrict : 3 * ((d + 1) * Q) < 2 * ((4 * d + 3) * (Q - 2)) := by
    have hQ2 : Q = (Q - 2) + 2 := by omega
    nlinarith
  have hdiff_lt : 2 * (M * L) + M * M * (d - 1) < 2 * (K * (2 * L - M)) := by
    nlinarith
  have hdiv : 2 * (M * M * (d - 1) / 2) ≤ M * M * (d - 1) := Nat.mul_div_le _ 2
  have hM1 : M * (K + L - 1) ≤ M * K + M * L := by
    calc M * (K + L - 1) ≤ M * (K + L) := Nat.mul_le_mul_left M (by omega)
      _ = M * K + M * L := Nat.mul_add M K L
  have hM_le_2L : M ≤ 2 * L := by dsimp [L]; omega
  have h2K_expand : 2 * (M * K) + 2 * (K * (2 * L - M)) = 2 * (L * K + L * K) := by
    have hsub : M + (2 * L - M) = 2 * L := Nat.add_sub_of_le hM_le_2L
    calc 2 * (M * K) + 2 * (K * (2 * L - M))
        = 2 * K * (M + (2 * L - M)) := by ring
      _ = 2 * K * (2 * L) := by rw [hsub]
      _ = 2 * (L * K + L * K) := by ring
  omega

private lemma real_bound_of_nat_bound {Q d M S : ℕ}
    (hd : 0 < d) (hM8 : 8 ≤ M) (hsqrt : Real.sqrt Q < (M : ℝ) + 1)
    (hMS : M * S ≤ (M / 2 + 2 * d + 2) * Q + d * ((Q - 1) / 2)) :
    (S : ℝ) ≤ (Q : ℝ) / 2 + 6 * (d : ℝ) * Real.sqrt Q := by
  have hMS_R : (M : ℝ) * (S : ℝ) ≤ ((M : ℝ) / 2 + 2 * (d : ℝ) + 2 + (d : ℝ) / 2) * (Q : ℝ) := by
    have hnat : ((M * S : ℕ) : ℝ) ≤ (((M / 2 + 2 * d + 2) * Q + d * ((Q - 1) / 2) : ℕ) : ℝ) := by
      exact_mod_cast hMS
    push_cast at hnat
    have hdivM : ((M / 2 : ℕ) : ℝ) * 2 ≤ (M : ℝ) := by
      exact_mod_cast (Nat.div_mul_le_self M 2)
    have hdivQ : (((Q - 1) / 2 : ℕ) : ℝ) * 2 ≤ (Q : ℝ) := by
      have : (Q - 1) / 2 * 2 ≤ Q := by omega
      exact_mod_cast this
    nlinarith [show (0 : ℝ) ≤ (Q : ℝ) by positivity, show (0 : ℝ) ≤ (d : ℝ) by positivity]
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h89 : (8 / 9 : ℝ) * Real.sqrt Q ≤ (M : ℝ) := by
    have hM8R : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM8
    linarith
  have hQ_over_M : (Q : ℝ) ≤ (9 / 8 : ℝ) * (M : ℝ) * Real.sqrt Q := by
    have hsq : (Q : ℝ) = Real.sqrt Q * Real.sqrt Q := (Real.mul_self_sqrt (Nat.cast_nonneg Q)).symm
    nlinarith [Real.sqrt_nonneg (Q : ℝ)]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hfinal : (M : ℝ) * (S : ℝ) ≤ (M : ℝ) * ((Q : ℝ) / 2 + 6 * (d : ℝ) * Real.sqrt Q) := by
    calc (M : ℝ) * (S : ℝ)
        ≤ ((M : ℝ) / 2 + (5 / 2 : ℝ) * (d : ℝ) + 2) * (Q : ℝ) := by linarith
      _ = (M : ℝ) * ((Q : ℝ) / 2) + ((5 / 2 : ℝ) * (d : ℝ) + 2) * (Q : ℝ) := by ring
      _ ≤ (M : ℝ) * ((Q : ℝ) / 2) +
            ((5 / 2 : ℝ) * (d : ℝ) + 2) * ((9 / 8 : ℝ) * (M : ℝ) * Real.sqrt Q) := by
          gcongr
      _ ≤ (M : ℝ) * ((Q : ℝ) / 2 + 6 * (d : ℝ) * Real.sqrt Q) := by
          have hcoef : ((5 / 2 : ℝ) * (d : ℝ) + 2) * (9 / 8 : ℝ) ≤ 6 * (d : ℝ) := by linarith
          nlinarith [Real.sqrt_nonneg (Q : ℝ)]
  exact le_of_mul_le_mul_left hfinal hM_posR

private lemma card_pos_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hQ_odd : Odd (Fintype.card F))
    (f : F[X]) (hf_sqf : Squarefree f) (hf_deg : 0 < f.natDegree) :
    ((Finset.univ.filter (fun x : F => quadChar F (f.eval x) = 1)).card : ℝ) ≤
      (Fintype.card F : ℝ) / 2 + 6 * (f.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  set Q := Fintype.card F
  set d := f.natDegree
  set Spos := Finset.univ.filter (fun x : F => quadChar F (f.eval x) = 1)
  by_cases hsmall : Q ≤ 64 * d ^ 2
  · have hS_le : (Spos.card : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (Finset.card_le_univ Spos)
    have hsqQ : Real.sqrt Q * Real.sqrt Q = (Q : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg Q)
    have hQ_le : (Q : ℝ) ≤ 8 * (d : ℝ) * Real.sqrt Q := by
      have hsmallR : (Q : ℝ) ≤ 64 * (d : ℝ) ^ 2 := by exact_mod_cast hsmall
      have hsq_le : Real.sqrt Q ≤ 8 * (d : ℝ) := by
        nlinarith [Real.sqrt_nonneg (Q : ℝ), show (0 : ℝ) ≤ (d : ℝ) by positivity]
      nlinarith [Real.sqrt_nonneg (Q : ℝ)]
    have hsqrt_ge : (Q : ℝ) ≤ (Q : ℝ) / 2 + 6 * (d : ℝ) * Real.sqrt Q := by
      nlinarith [Real.sqrt_nonneg (Q : ℝ), show (0 : ℝ) ≤ (d : ℝ) by positivity]
    exact hS_le.trans hsqrt_ge
  push Not at hsmall
  have hQ_gt64 : 64 < Q := by
    have : 1 ≤ d ^ 2 := by nlinarith
    omega
  set E := (Q - 1) / 2
  set M := Nat.sqrt Q
  set L := M / 2 + 2 * d + 2
  set K := Q / 3
  have hM_ge : 8 * d ≤ M := by
    rw [Nat.le_sqrt]
    nlinarith
  have hM_ge8 : 8 ≤ M := by omega
  have hsqrt_lt_M1 : Real.sqrt Q < (M : ℝ) + 1 := by
    have hsq : Q < (M + 1) * (M + 1) := Nat.lt_succ_sqrt Q
    have hsqR : (Q : ℝ) < ((M : ℝ) + 1) ^ 2 := by
      have : (Q : ℝ) < ((M + 1) * (M + 1) : ℕ) := by exact_mod_cast hsq
      push_cast at this; nlinarith
    nlinarith [Real.sqrt_nonneg (Q : ℝ), Real.sq_sqrt (Nat.cast_nonneg Q)]
  have hM_lt_E : M ≤ E := by
    have h1 : M * M ≤ Q := Nat.sqrt_le Q
    have h2 : 8 * M ≤ M * M := Nat.mul_le_mul_right M hM_ge8
    omega
  have hM_lt_Q : M < Q := by omega
  have hK_pos : 0 < K := by omega
  have hKL_bound : 2 * K + d - 2 < Q := by
    have : d < M := by omega
    have : M * M ≤ Q := Nat.sqrt_le Q
    omega
  have hL_pos : 0 < L := by omega
  have hU_exists : ∀ i : ℕ, ∃ U : F[X],
      (i ≤ E → U.natDegree ≤ i * (d - 1) ∧ f ^ i * hasseDeriv i (f ^ E) = f ^ E * U) := by
    intro i
    by_cases hi : i ≤ E
    · obtain ⟨U, hU1, hU2⟩ := hasseDeriv_pow_decomp f E i hi
      exact ⟨U, fun _ => ⟨hU1, hU2⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose U hU_spec using hU_exists
  let mkPoly : (Fin K → F) →ₗ[F] F[X] :=
    { toFun := fun c => ∑ i : Fin K, C (c i) * X ^ i.1
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun α c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, mul_assoc,
          ← Finset.mul_sum, Algebra.smul_def, Polynomial.algebraMap_eq] }
  have hmkPoly_deg : ∀ c : Fin K → F, (mkPoly c).natDegree < K := by
    intro c
    have hle : (mkPoly c).natDegree ≤ K - 1 := by
      dsimp only [mkPoly, LinearMap.coe_mk, AddHom.coe_mk]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_X_pow_le (c i) i.1).trans (by omega)
    omega
  have hmkPoly_inj : Function.Injective mkPoly := by
    intro c₁ c₂ heq
    funext i
    have hc := congrArg (fun p : F[X] => p.coeff i.1) heq
    simp only [mkPoly, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at hc
    · simpa using hc
    · intro j _ hj; simp [Ne.symm (Fin.val_injective.ne hj)]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
    · intro j _ hj; simp [Ne.symm (Fin.val_injective.ne hj)]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  let Qr : (r : Fin M) → ((Fin L → Fin K → F) × (Fin L → Fin K → F)) →ₗ[F] F[X] := fun r =>
    { toFun := fun ab =>
        f ^ r.1 * (∑ j : Fin L, hasseDeriv r.1 (mkPoly (ab.1 j)) * X ^ j.1) +
        ∑ j : Fin L, (∑ i ∈ Finset.range (r.1 + 1),
          hasseDeriv (r.1 - i) (mkPoly (ab.2 j)) * f ^ (r.1 - i) * U i) * X ^ j.1
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul,
          Finset.sum_add_distrib, mul_add]
        abel
      map_smul' := fun α x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
          smul_mul_assoc, ← Finset.smul_sum, mul_smul_comm, smul_add] }
  let bound : Fin M → ℕ := fun r => K + L - 1 + r.1 * (d - 1)
  have hQr_deg : ∀ (r : Fin M) (ab : (Fin L → Fin K → F) × (Fin L → Fin K → F)),
      (Qr r ab).natDegree < bound r := by
    intro r ab
    have hbound_pos : 0 < bound r := by dsimp [bound]; omega
    refine (natDegree_add_le _ _).trans_lt ?_
    rw [max_lt_iff]
    constructor
    · by_cases hrK : K - 1 < r.1
      · have hzero_sum : (∑ j : Fin L, hasseDeriv r.1 (mkPoly (ab.1 j)) * X ^ j.1) = 0 := by
          apply Finset.sum_eq_zero; intro j _
          have h2 := hmkPoly_deg (ab.1 j)
          rw [hasseDeriv_eq_zero_of_natDegree_lt (by omega), zero_mul]
        rw [hzero_sum, mul_zero, natDegree_zero]
        exact hbound_pos
      · have hsum : (∑ j : Fin L, hasseDeriv r.1 (mkPoly (ab.1 j)) * X ^ j.1).natDegree ≤
            (K - 1 - r.1) + (L - 1) := by
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro j _
          have h1 := hasseDeriv_natDegree_le r.1 (mkPoly (ab.1 j))
          have h2 := hmkPoly_deg (ab.1 j)
          calc (hasseDeriv r.1 (mkPoly (ab.1 j)) * X ^ j.1).natDegree
              ≤ (hasseDeriv r.1 (mkPoly (ab.1 j))).natDegree + (X ^ j.1 : F[X]).natDegree :=
                natDegree_mul_le
            _ ≤ (K - 1 - r.1) + (L - 1) := by
                rw [natDegree_X_pow]
                have := j.2
                omega
        calc (f ^ r.1 * ∑ j : Fin L, hasseDeriv r.1 (mkPoly (ab.1 j)) * X ^ j.1).natDegree
            ≤ (f ^ r.1).natDegree +
                (∑ j : Fin L, hasseDeriv r.1 (mkPoly (ab.1 j)) * X ^ j.1).natDegree :=
              natDegree_mul_le
          _ ≤ r.1 * d + ((K - 1 - r.1) + (L - 1)) := Nat.add_le_add natDegree_pow_le hsum
          _ < bound r := by
            dsimp [bound]
            have hmul : r.1 * d = r.1 * (d - 1) + r.1 := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel hf_deg]
            omega
    · have hle : (∑ j : Fin L, (∑ i ∈ Finset.range (r.1 + 1),
            hasseDeriv (r.1 - i) (mkPoly (ab.2 j)) * f ^ (r.1 - i) * U i) * X ^ j.1).natDegree ≤
          bound r - 1 := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro j _
        rw [Finset.sum_mul]
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases hri : K - 1 < r.1 - i
        · have h2 := hmkPoly_deg (ab.2 j)
          rw [hasseDeriv_eq_zero_of_natDegree_lt (by omega), zero_mul, zero_mul, zero_mul,
            natDegree_zero]
          exact Nat.zero_le _
        · have h1 := hasseDeriv_natDegree_le (r.1 - i) (mkPoly (ab.2 j))
          have h2 := hmkPoly_deg (ab.2 j)
          have hiE : i ≤ E := by have := r.2; omega
          have h3 := (hU_spec i hiE).1
          have hp : (f ^ (r.1 - i)).natDegree ≤ (r.1 - i) * d := natDegree_pow_le
          have hmul1 : (r.1 - i) * d = (r.1 - i) * (d - 1) + (r.1 - i) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega]
            rw [mul_add, mul_one]
          have hmul2 : (r.1 - i) * (d - 1) + i * (d - 1) = r.1 * (d - 1) := by
            rw [← add_mul, Nat.sub_add_cancel (by omega)]
          have hdeg_step :
              (hasseDeriv (r.1 - i) (mkPoly (ab.2 j)) * f ^ (r.1 - i) * U i * X ^ j.1).natDegree ≤
                (hasseDeriv (r.1 - i) (mkPoly (ab.2 j))).natDegree + (f ^ (r.1 - i)).natDegree +
                  (U i).natDegree + j.1 := by
            calc (hasseDeriv (r.1 - i) (mkPoly (ab.2 j)) * f ^ (r.1 - i) * U i * X ^ j.1).natDegree
                ≤ (hasseDeriv (r.1 - i) (mkPoly (ab.2 j)) * f ^ (r.1 - i) * U i).natDegree +
                    (X ^ j.1 : F[X]).natDegree := natDegree_mul_le
              _ ≤ (hasseDeriv (r.1 - i) (mkPoly (ab.2 j)) * f ^ (r.1 - i)).natDegree +
                    (U i).natDegree + j.1 := by
                  rw [natDegree_X_pow]; exact Nat.add_le_add_right natDegree_mul_le _
              _ ≤ _ := by
                  have := natDegree_mul_le (p := hasseDeriv (r.1 - i) (mkPoly (ab.2 j)))
                    (q := f ^ (r.1 - i))
                  omega
          have hj2 := j.2
          dsimp [bound]
          omega
      omega
  let Φ : ((Fin L → Fin K → F) × (Fin L → Fin K → F)) →ₗ[F]
      ((r : Fin M) → Fin (bound r) → F) :=
    { toFun := fun ab r k => (Qr r ab).coeff k.1
      map_add' := fun x y => by ext r k; simp [map_add]
      map_smul' := fun α x => by ext r k; simp [map_smul] }
  have hfinrank_lt : Module.finrank F ((r : Fin M) → Fin (bound r) → F) <
      Module.finrank F ((Fin L → Fin K → F) × (Fin L → Fin K → F)) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact param_finrank_ineq hf_deg hsmall
  have hnot_inj : ¬ Function.Injective Φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨ab, hab_ne, hab_ker⟩ : ∃ ab, ab ≠ 0 ∧ Φ ab = 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ab hab
    by_contra hne
    exact hall ab hne hab
  let aP : Fin L → F[X] := fun j => mkPoly (ab.1 j)
  let bP : Fin L → F[X] := fun j => mkPoly (ab.2 j)
  have hab_poly_ne : (∃ j, aP j ≠ 0) ∨ (∃ j, bP j ≠ 0) := by
    by_contra hall
    push Not at hall
    apply hab_ne
    ext j k
    · have h1 : mkPoly (ab.1 j) = mkPoly 0 := by rw [map_zero]; exact hall.1 j
      exact congrFun (hmkPoly_inj h1) k
    · have h2 : mkPoly (ab.2 j) = mkPoly 0 := by rw [map_zero]; exact hall.2 j
      exact congrFun (hmkPoly_inj h2) k
  set P : F[X] := (∑ j : Fin L, aP j * X ^ (j.1 * Q)) +
      (∑ j : Fin L, bP j * X ^ (j.1 * Q)) * f ^ E
  have hP_ne : P ≠ 0 :=
    stepanov_nonzero hQ_odd f hf_sqf hf_deg hK_pos hKL_bound aP bP
      (fun j => hmkPoly_deg (ab.1 j)) (fun j => hmkPoly_deg (ab.2 j)) hab_poly_ne
  have hQr_zero : ∀ r : Fin M, Qr r ab = 0 := by
    intro r
    ext k
    by_cases hk : k < bound r
    · have := congrFun (congrFun hab_ker r) ⟨k, hk⟩
      simpa [Φ] using this
    · exact coeff_eq_zero_of_natDegree_lt ((hQr_deg r ab).trans_le (not_lt.mp hk))
  have hvanish : ∀ x ∈ Spos, ∀ r < M, (hasseDeriv r P).eval x = 0 := by
    intro x hx r hr
    have hx_char : quadChar F (f.eval x) = 1 := (Finset.mem_filter.mp hx).2
    have hfx_ne : f.eval x ≠ 0 := by
      intro h0; simp [quadChar, h0] at hx_char
    have hfx_sq : IsSquare (f.eval x) := by
      unfold quadChar at hx_char
      rw [if_neg hfx_ne] at hx_char
      split_ifs at hx_char with hsq
      · exact hsq
    have hchar_ne2 : ringChar F ≠ 2 := by
      obtain ⟨p, m, hp, hchar, hcard, hm⟩ := card_prime_pow F
      have : CharP F p := hchar
      rw [CharP.ringChar_of_prime_eq_zero hp (CharP.cast_eq_zero F p)]
      intro hp2
      subst hp2
      obtain ⟨t, ht⟩ := hQ_odd
      have h2dvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
      rw [← hcard] at h2dvd
      omega
    have hfx_pow : (f.eval x) ^ E = 1 := by
      have hE_eq : E = Q / 2 := by
        obtain ⟨t, ht⟩ := hQ_odd
        dsimp [E]; omega
      rw [hE_eq]
      exact (FiniteField.isSquare_iff hchar_ne2 hfx_ne).mp hfx_sq
    have hx_powQ : ∀ j : ℕ, x ^ (j * Q) = x ^ j := by
      intro j
      rw [mul_comm, pow_mul, FiniteField.pow_card]
    have hderiv_P : hasseDeriv r P =
        (∑ j : Fin L, hasseDeriv r (aP j) * X ^ (j.1 * Q)) +
        ∑ j : Fin L, (∑ i ∈ Finset.range (r + 1),
          hasseDeriv (r - i) (bP j) * hasseDeriv i (f ^ E)) * X ^ (j.1 * Q) := by
      simp only [P, map_add, Finset.sum_mul, map_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro j _
        exact hasseDeriv_mul_X_pow_card (aP j) j.1 r (hr.trans hM_lt_Q)
      · apply Finset.sum_congr rfl; intro j _
        rw [show bP j * X ^ (j.1 * Q) * f ^ E = (bP j * f ^ E) * X ^ (j.1 * Q) by ring,
          hasseDeriv_mul_X_pow_card _ j.1 r (hr.trans hM_lt_Q), ← Finset.sum_mul]
        congr 1
        rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v =>
          hasseDeriv u (bP j) * hasseDeriv v (f ^ E))]
        rw [← Finset.sum_range_reflect (fun i => hasseDeriv (r - i) (bP j) * hasseDeriv i (f ^ E)) (r + 1)]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have h1 : r + 1 - 1 - i = r - i := by omega
        have h2 : r - (r - i) = i := by omega
        rw [h1, h2]
    have hmul_eval : (f.eval x) ^ r * (hasseDeriv r P).eval x = (Qr ⟨r, hr⟩ ab).eval x := by
      rw [hderiv_P, eval_add, eval_finsetSum, eval_finsetSum, mul_add]
      dsimp only [Qr, LinearMap.coe_mk, AddHom.coe_mk]
      rw [eval_add, eval_mul, eval_pow, eval_finsetSum, eval_finsetSum]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl; intro j _
        simp only [eval_mul, eval_pow, eval_X, hx_powQ]
        rfl
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        simp only [eval_mul, eval_pow, eval_X, hx_powQ, eval_finsetSum]
        rw [← mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i hi
        rw [Finset.mem_range] at hi
        have hiE : i ≤ E := by omega
        have hUi := congrArg (Polynomial.eval x) (hU_spec i hiE).2
        simp only [eval_mul, eval_pow] at hUi
        rw [hfx_pow, one_mul] at hUi
        have hpow_split : (f.eval x) ^ r = (f.eval x) ^ (r - i) * (f.eval x) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow_split]
        calc (f.eval x) ^ (r - i) * (f.eval x) ^ i *
              ((hasseDeriv (r - i) (bP j)).eval x * (hasseDeriv i (f ^ E)).eval x)
            = (hasseDeriv (r - i) (bP j)).eval x * (f.eval x) ^ (r - i) *
                ((f.eval x) ^ i * (hasseDeriv i (f ^ E)).eval x) := by ring
          _ = (hasseDeriv (r - i) (bP j)).eval x * (f.eval x) ^ (r - i) *
                (U i).eval x := by rw [hUi]
    rw [hQr_zero ⟨r, hr⟩, eval_zero] at hmul_eval
    exact (mul_eq_zero.mp hmul_eval).resolve_left (pow_ne_zero r hfx_ne)
  have hroot_le : M * Spos.card ≤ P.natDegree :=
    card_roots_mul_le_natDegree Spos M
      (fun x hx => rootMultiplicity_ge_of_hasseDeriv_zero hP_ne x M (hvanish x hx))
  have hP_deg : P.natDegree ≤ (L - 1) * Q + K + d * E := by
    have hA_deg : (∑ j : Fin L, aP j * X ^ (j.1 * Q)).natDegree ≤ (L - 1) * Q + K := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      have h1 := hmkPoly_deg (ab.1 j)
      have hj : j.1 ≤ L - 1 := by omega
      calc (aP j * X ^ (j.1 * Q)).natDegree
          ≤ (aP j).natDegree + (X ^ (j.1 * Q) : F[X]).natDegree := natDegree_mul_le
        _ = (aP j).natDegree + j.1 * Q := by rw [natDegree_X_pow]
        _ ≤ K + (L - 1) * Q := Nat.add_le_add h1.le (Nat.mul_le_mul_right Q hj)
        _ = (L - 1) * Q + K := by ring
    have hB_deg : (∑ j : Fin L, bP j * X ^ (j.1 * Q)).natDegree ≤ (L - 1) * Q + K := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      have h1 := hmkPoly_deg (ab.2 j)
      have hj : j.1 ≤ L - 1 := by omega
      calc (bP j * X ^ (j.1 * Q)).natDegree
          ≤ (bP j).natDegree + (X ^ (j.1 * Q) : F[X]).natDegree := natDegree_mul_le
        _ = (bP j).natDegree + j.1 * Q := by rw [natDegree_X_pow]
        _ ≤ K + (L - 1) * Q := Nat.add_le_add h1.le (Nat.mul_le_mul_right Q hj)
        _ = (L - 1) * Q + K := by ring
    calc P.natDegree
        ≤ max (∑ j : Fin L, aP j * X ^ (j.1 * Q)).natDegree
            ((∑ j : Fin L, bP j * X ^ (j.1 * Q)) * f ^ E).natDegree := natDegree_add_le _ _
      _ ≤ (L - 1) * Q + K + d * E := by
        rw [max_le_iff]
        constructor
        · omega
        · calc ((∑ j : Fin L, bP j * X ^ (j.1 * Q)) * f ^ E).natDegree
              ≤ (∑ j : Fin L, bP j * X ^ (j.1 * Q)).natDegree + (f ^ E).natDegree :=
                natDegree_mul_le
            _ ≤ ((L - 1) * Q + K) + E * d := Nat.add_le_add hB_deg natDegree_pow_le
            _ = (L - 1) * Q + K + d * E := by ring
  have hMS_le : M * Spos.card ≤ L * Q + d * E := by
    have hKQ : K ≤ Q := by dsimp [K]; omega
    have h1 : (L - 1) * Q + K ≤ L * Q := by
      calc (L - 1) * Q + K ≤ (L - 1) * Q + Q := Nat.add_le_add_left hKQ _
        _ = (L - 1 + 1) * Q := by ring
        _ = L * Q := by rw [Nat.sub_add_cancel hL_pos]
    omega
  exact real_bound_of_nat_bound hf_deg hM_ge8 hsqrt_lt_M1 hMS_le

private lemma exists_nonsquare {F : Type*} [Field F] [Fintype F]
    (hQ_odd : Odd (Fintype.card F)) : ∃ c : F, c ≠ 0 ∧ ¬ IsSquare c := by
  have hchar_ne2 : ringChar F ≠ 2 := by
    obtain ⟨p, m, hp, hchar, hcard, hm⟩ := card_prime_pow F
    have : CharP F p := hchar
    rw [CharP.ringChar_of_prime_eq_zero hp (CharP.cast_eq_zero F p)]
    intro hp2
    subst hp2
    obtain ⟨t, ht⟩ := hQ_odd
    have h2dvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    rw [← hcard] at h2dvd
    omega
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare hchar_ne2
  refine ⟨c, ?_, hc⟩
  intro h0
  subst h0
  exact hc ⟨0, by simp⟩

private theorem stepanov_weil_bound
    (F : Type*) [Field F] [Fintype F] (hQ : Odd (Fintype.card F))
    (f : F[X]) (hf_sqf : Squarefree f) (hf_deg : 0 < f.natDegree) :
    |(∑ x : F, (quadChar F (f.eval x) : ℝ))| ≤
      13 * (f.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  set Q := Fintype.card F
  set d := f.natDegree
  set Spos := Finset.univ.filter (fun x : F => quadChar F (f.eval x) = 1)
  set Sneg := Finset.univ.filter (fun x : F => quadChar F (f.eval x) = -1)
  set Szero := Finset.univ.filter (fun x : F => quadChar F (f.eval x) = 0)
  have hchar_ne2 : ringChar F ≠ 2 := by
    obtain ⟨p, m, hp, hchar, hcard, hm⟩ := card_prime_pow F
    have : CharP F p := hchar
    rw [CharP.ringChar_of_prime_eq_zero hp (CharP.cast_eq_zero F p)]
    intro hp2
    subst hp2
    obtain ⟨t, ht⟩ := hQ
    have h2dvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    rw [← hcard] at h2dvd
    omega
  have hsum_eq : (∑ x : F, (quadChar F (f.eval x) : ℝ)) = (Spos.card : ℝ) - (Sneg.card : ℝ) := by
    have hpart : ∀ x : F, (quadChar F (f.eval x) : ℝ) =
        (if quadChar F (f.eval x) = 1 then (1 : ℝ) else 0) -
        (if quadChar F (f.eval x) = -1 then (1 : ℝ) else 0) := by
      intro x
      unfold quadChar
      by_cases h1 : f.eval x = 0
      · simp [h1]
      · by_cases h2 : IsSquare (f.eval x)
        · simp [h1, h2]
        · simp [h1, h2]
    simp_rw [hpart, Finset.sum_sub_distrib, Finset.sum_boole]
    rfl
  have hcard_sum : Spos.card + Sneg.card + Szero.card = Q := by
    have hdisj1 : Disjoint Spos Sneg :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hdisj2 : Disjoint (Spos ∪ Sneg) Szero := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Spos, Sneg, Szero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx1 hx2
      omega
    have huniv : Spos ∪ Sneg ∪ Szero = Finset.univ := by
      ext x
      simp only [Spos, Sneg, Szero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      unfold quadChar
      split_ifs <;> omega
    calc Spos.card + Sneg.card + Szero.card
        = (Spos ∪ Sneg).card + Szero.card := by rw [Finset.card_union_of_disjoint hdisj1]
      _ = (Spos ∪ Sneg ∪ Szero).card := (Finset.card_union_of_disjoint hdisj2).symm
      _ = Q := by rw [huniv, Finset.card_univ]
  have hSzero_le : Szero.card ≤ d := by
    have hf0 : f ≠ 0 := fun h => by subst h; simp [d] at hf_deg
    have hsub : Szero ⊆ f.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
      have h0 : quadChar F (f.eval x) = 0 := (Finset.mem_filter.mp hx).2
      change f.eval x = 0
      by_contra hne
      simp only [quadChar, if_neg hne] at h0
      by_cases hsq : IsSquare (f.eval x)
      · rw [if_pos hsq] at h0; norm_num at h0
      · rw [if_neg hsq] at h0; norm_num at h0
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))
  have hpos_le : (Spos.card : ℝ) ≤ (Q : ℝ) / 2 + 6 * (d : ℝ) * Real.sqrt Q :=
    card_pos_le hQ f hf_sqf hf_deg
  obtain ⟨c, hc_ne, hc_nsq⟩ := exists_nonsquare hQ
  set g : F[X] := C c * f
  have hg_sqf : Squarefree g := by
    have hu : IsUnit (C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc_ne)
    exact (associated_unit_mul_left f (C c) hu).squarefree_iff.mpr hf_sqf
  have hg_deg : g.natDegree = d := Polynomial.natDegree_C_mul hc_ne
  have hneg_eq : Sneg = Finset.univ.filter (fun x : F => quadChar F (g.eval x) = 1) := by
    ext x
    simp only [Sneg, g, Finset.mem_filter, Finset.mem_univ, true_and, eval_mul, eval_C]
    by_cases hfx : f.eval x = 0
    · simp [quadChar, hfx]
    · have hcfx : c * f.eval x ≠ 0 := mul_ne_zero hc_ne hfx
      have hc_pow : c ^ (Q / 2) = -1 := by
        have hsq : (c ^ (Q / 2)) ^ 2 = 1 := by
          rw [← pow_mul]
          obtain ⟨t, ht⟩ := hQ
          have : Q / 2 * 2 = Q - 1 := by omega
          rw [this]
          exact FiniteField.pow_card_sub_one_eq_one c hc_ne
        have hne1 : c ^ (Q / 2) ≠ 1 := fun h => hc_nsq ((FiniteField.isSquare_iff hchar_ne2 hc_ne).mpr h)
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · exact absurd h1 hne1
        · exact hm1
      have hiff : IsSquare (c * f.eval x) ↔ ¬ IsSquare (f.eval x) := by
        rw [FiniteField.isSquare_iff hchar_ne2 hcfx, FiniteField.isSquare_iff hchar_ne2 hfx,
          mul_pow, hc_pow]
        have hsq : ((f.eval x) ^ (Q / 2)) ^ 2 = 1 := by
          rw [← pow_mul]
          obtain ⟨t, ht⟩ := hQ
          have : Q / 2 * 2 = Q - 1 := by omega
          rw [this]
          exact FiniteField.pow_card_sub_one_eq_one _ hfx
        have hne_neg1 : (-1 : F) ≠ 1 := by
          intro heq
          have h2 : ((2 : ℕ) : F) = 0 := by
            have h11 : (1 : F) + 1 = 0 := by
              calc (1 : F) + 1 = -1 + 1 := by rw [heq]
                _ = 0 := neg_add_cancel 1
            simpa only [Nat.cast_ofNat, one_add_one_eq_two] using h11
          have h2dvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp h2
          obtain ⟨p, _, hp, hchar, _, _⟩ := card_prime_pow F
          have : CharP F p := hchar
          have hrp : ringChar F = p := CharP.ringChar_of_prime_eq_zero hp (CharP.cast_eq_zero F p)
          rw [hrp] at h2dvd hchar_ne2
          have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2dvd
          exact hchar_ne2 this
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · rw [h1]; simp [hne_neg1]
        · rw [hm1]; simp [hne_neg1]
      unfold quadChar
      rw [if_neg hfx, if_neg hcfx]
      by_cases hsq : IsSquare (f.eval x)
      · have hnsq : ¬ IsSquare (c * f.eval x) := fun h => (hiff.mp h) hsq
        simp [hsq, hnsq]
      · have hsq2 : IsSquare (c * f.eval x) := hiff.mpr hsq
        simp [hsq, hsq2]
  have hneg_le : (Sneg.card : ℝ) ≤ (Q : ℝ) / 2 + 6 * (d : ℝ) * Real.sqrt Q := by
    rw [hneg_eq]
    simpa [hg_deg] using card_pos_le hQ g hg_sqf (by omega)
  have hcard_R : (Spos.card : ℝ) + (Sneg.card : ℝ) + (Szero.card : ℝ) = (Q : ℝ) := by
    exact_mod_cast hcard_sum
  have hSzero_R : (Szero.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hSzero_le
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt Q := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg Q)]
    have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
    linarith
  rw [hsum_eq, abs_le]
  constructor
  · nlinarith [show (0 : ℝ) ≤ (Szero.card : ℝ) by positivity, show (0 : ℝ) ≤ (d : ℝ) by positivity]
  · nlinarith [show (0 : ℝ) ≤ (Szero.card : ℝ) by positivity, show (0 : ℝ) ≤ (d : ℝ) by positivity]

end Part2

end OMA.Arxiv180409847Weil

theorem OMA.solution : OMA.R_arxiv_1804_09847_R1_H1_R1.H1 := by
  intro K _ _ hq
  refine ⟨13, fun D hDm hDs hDd k hk => ?_⟩
  obtain ⟨F, _, _, f, hFcard, _, hfsqf, hfdeg, hsum⟩ :=
    OMA.Arxiv180409847Weil.prime_sum_eq_field_sum K hq D hDm hDs hDd k hk
  rw [hsum]
  have hq_odd : Odd (Fintype.card K) := ⟨Fintype.card K / 2, by omega⟩
  have hF_odd : Odd (Fintype.card F) := hFcard ▸ hq_odd.pow
  have hbound := OMA.Arxiv180409847Weil.stepanov_weil_bound F hF_odd f hfsqf (hfdeg ▸ hDd)
  have hsqrt : Real.sqrt (Fintype.card F) = Real.sqrt (Fintype.card K) ^ k := by
    rw [hFcard, Nat.cast_pow, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
      ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa only [hfdeg, hsqrt] using hbound
