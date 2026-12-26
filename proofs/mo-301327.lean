import OMAStatements.S_mo_301327
import Mathlib

open Polynomial OMA.S_mo_301327

universe u v

private lemma nontrivial_of_monic_deg {R : Type u} [CommRing R] {P : Polynomial R}
    (hP : P.Monic) (hd : 1 ≤ P.natDegree) : Nontrivial R := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have : P = 0 := Subsingleton.elim P 0
  rw [this, Polynomial.natDegree_zero] at hd
  omega

private lemma mul_modByMonic_eq_zero {R : Type u} [CommRing R] {P : Polynomial R}
    (hP : P.Monic) (q : Polynomial R) : (P * q) %ₘ P = 0 := by
  rw [Polynomial.modByMonic_eq_zero_iff_dvd hP]
  exact dvd_mul_right P q

private lemma add_modByMonic_eq_add {R : Type u} [CommRing R] [Nontrivial R] {P : Polynomial R}
    (_hP : P.Monic) (a b : Polynomial R) :
    (a + b) %ₘ P = a %ₘ P + b %ₘ P :=
  Polynomial.add_modByMonic a b

private lemma keel_ker_mem_cond {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Nontrivial R]
    (iStar : R →+* S) {P : Polynomial R} (hP : P.Monic)
    (hproj : ∀ r : R, iStar r = 0 → r * P.coeff 0 = 0)
    (f : Polynomial R) (hf : f ∈ keelIdeal iStar P) :
    (f %ₘ P).coeff 0 = 0 ∧ (f %ₘ P).map iStar = 0 := by
  let J : Ideal (Polynomial R) := {
    carrier := {g | (g %ₘ P).coeff 0 = 0 ∧ (g %ₘ P).map iStar = 0}
    zero_mem' := by simp [Polynomial.zero_modByMonic]
    add_mem' := by
      intro a b ha hb
      change ((a + b) %ₘ P).coeff 0 = 0 ∧ ((a + b) %ₘ P).map iStar = 0
      rw [add_modByMonic_eq_add hP a b]
      exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
    smul_mem' := by
      intro a b hb
      change ((a * b) %ₘ P).coeff 0 = 0 ∧ ((a * b) %ₘ P).map iStar = 0
      have hb' : (a * b) %ₘ P = (a * (b %ₘ P)) %ₘ P := by
        have heq : a * b = P * (a * (b /ₘ P)) + a * (b %ₘ P) := by
          calc a * b = a * (b %ₘ P + P * (b /ₘ P)) := by rw [Polynomial.modByMonic_add_div b P]
            _ = P * (a * (b /ₘ P)) + a * (b %ₘ P) := by ring
        rw [heq, add_modByMonic_eq_add hP, mul_modByMonic_eq_zero hP, zero_add]
      rw [hb']
      set g := a * (b %ₘ P)
      have hg0 : g.coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, show g = a * (b %ₘ P) from rfl,
          Polynomial.eval_mul, ← Polynomial.coeff_zero_eq_eval_zero a,
          ← Polynomial.coeff_zero_eq_eval_zero (b %ₘ P), hb.1, mul_zero]
      have hgm : g.map iStar = 0 := by
        simp [g, Polynomial.map_mul, hb.2]
      have hmodm : (g %ₘ P).map iStar = 0 := by
        rw [Polynomial.map_modByMonic iStar hP, hgm, Polynomial.zero_modByMonic]
      have hdivm : (g /ₘ P).map iStar = 0 := by
        rw [Polynomial.map_divByMonic iStar hP, hgm, Polynomial.zero_divByMonic]
      have hq0 : iStar ((g /ₘ P).coeff 0) = 0 := by
        have := congr_arg (fun p => p.coeff 0) hdivm
        simpa [Polynomial.coeff_map] using this
      have hdecomp := congr_arg (fun p => p.coeff 0) (Polynomial.modByMonic_add_div g P)
      have hcoeff : g.coeff 0 = (g %ₘ P).coeff 0 + P.coeff 0 * (g /ₘ P).coeff 0 := by
        simpa [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_add, Polynomial.eval_mul] using hdecomp.symm
      have hprod0 : P.coeff 0 * (g /ₘ P).coeff 0 = 0 := by
        rw [mul_comm]; exact hproj _ hq0
      have hr0 : (g %ₘ P).coeff 0 = 0 := by
        rw [hg0, hprod0, add_zero] at hcoeff
        exact hcoeff.symm
      exact ⟨hr0, hmodm⟩
  }
  have hle : keelIdeal iStar P ≤ J := by
    apply Ideal.span_le.mpr
    intro g hg
    rcases hg with hgP | ⟨r, hr, rfl⟩
    · rw [hgP]
      change (P %ₘ P).coeff 0 = 0 ∧ (P %ₘ P).map iStar = 0
      rw [Polynomial.modByMonic_self hP]
      simp
    · change ((Polynomial.X * Polynomial.C r) %ₘ P).coeff 0 = 0 ∧
        ((Polynomial.X * Polynomial.C r) %ₘ P).map iStar = 0
      set g := Polynomial.X * Polynomial.C r
      have hg0 : g.coeff 0 = 0 := by simp [g]
      have hgm : g.map iStar = 0 := by simp [g, hr]
      have hmodm : (g %ₘ P).map iStar = 0 := by
        rw [Polynomial.map_modByMonic iStar hP, hgm, Polynomial.zero_modByMonic]
      have hdivm : (g /ₘ P).map iStar = 0 := by
        rw [Polynomial.map_divByMonic iStar hP, hgm, Polynomial.zero_divByMonic]
      have hq0 : iStar ((g /ₘ P).coeff 0) = 0 := by
        have := congr_arg (fun p => p.coeff 0) hdivm
        simpa [Polynomial.coeff_map] using this
      have hdecomp := congr_arg (fun p => p.coeff 0) (Polynomial.modByMonic_add_div g P)
      have hcoeff : g.coeff 0 = (g %ₘ P).coeff 0 + P.coeff 0 * (g /ₘ P).coeff 0 := by
        simpa [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_add, Polynomial.eval_mul] using hdecomp.symm
      have hprod0 : P.coeff 0 * (g /ₘ P).coeff 0 = 0 := by
        rw [mul_comm]; exact hproj _ hq0
      have hr0 : (g %ₘ P).coeff 0 = 0 := by
        rw [hg0, hprod0, add_zero] at hcoeff
        exact hcoeff.symm
      exact ⟨hr0, hmodm⟩
  exact hle hf

private lemma keel_raw_eq_zero_imp_mem {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Nontrivial R]
    (iStar : R →+* S) {P : Polynomial R} (hP : P.Monic)
    (f : Polynomial R) (hf : keelRawMap iStar P f = 0) :
    f ∈ keelIdeal iStar P := by
  set r := f %ₘ P
  have hr0 : r.coeff 0 = 0 := congr_arg Prod.fst hf
  have hri : ∀ j : Fin (P.natDegree - 1), iStar (r.coeff (j.val + 1)) = 0 := fun j =>
    congr_fun (congr_arg Prod.snd hf) j
  have hr_deg : r.degree < P.degree := Polynomial.degree_modByMonic_lt f hP
  have hr_eq : r = ∑ k ∈ Finset.range P.natDegree, Polynomial.C (r.coeff k) * Polynomial.X ^ k := by
    ext m
    rw [Polynomial.finset_sum_coeff]
    by_cases hm : m < P.natDegree
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hkm]
      · intro hm'
        exact absurd (Finset.mem_range.mpr hm) hm'
    · rw [Finset.sum_eq_zero]
      · apply Polynomial.coeff_eq_zero_of_degree_lt
        calc r.degree < P.degree := hr_deg
          _ = (P.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hP.ne_zero
          _ ≤ (m : WithBot ℕ) := WithBot.coe_le_coe.mpr (le_of_not_gt hm)
      · intro k hk
        have hkm : m ≠ k := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hk) (le_of_not_gt hm))
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hkm]
  have hr_mem : r ∈ keelIdeal iStar P := by
    rw [hr_eq]
    refine Ideal.sum_mem _ fun k hk => ?_
    by_cases hk0 : k = 0
    · subst hk0; simp [hr0]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hj : j < P.natDegree - 1 := by
        have := Finset.mem_range.mp hk
        omega
      have hker : iStar (r.coeff (j + 1)) = 0 := hri ⟨j, hj⟩
      have hgen : Polynomial.X * Polynomial.C (r.coeff (j + 1)) ∈ keelIdeal iStar P :=
        Ideal.subset_span (Or.inr ⟨r.coeff (j + 1), hker, rfl⟩)
      have heq : Polynomial.C (r.coeff (j + 1)) * Polynomial.X ^ (j + 1) =
          Polynomial.X ^ j * (Polynomial.X * Polynomial.C (r.coeff (j + 1))) := by
        rw [pow_succ]; ring
      rw [heq]
      exact Ideal.mul_mem_left _ _ hgen
  have hP_mem : P ∈ keelIdeal iStar P := Ideal.subset_span (Or.inl rfl)
  have hf_eq : f = r + P * (f /ₘ P) := (Polynomial.modByMonic_add_div f P).symm
  rw [hf_eq]
  exact Ideal.add_mem _ hr_mem (Ideal.mul_mem_right _ _ hP_mem)

private lemma poly_sub_const_dvd_X {R : Type u} [CommRing R] (P : Polynomial R) :
    ∃ Q : Polynomial R, P - Polynomial.C (P.coeff 0) = Polynomial.X * Q := by
  have hroot : (P - Polynomial.C (P.coeff 0)).IsRoot 0 := by
    simp [Polynomial.IsRoot.def, Polynomial.coeff_zero_eq_eval_zero]
  have hdvd : Polynomial.X - Polynomial.C 0 ∣ P - Polynomial.C (P.coeff 0) :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  rw [map_zero, sub_zero] at hdvd
  exact hdvd

private lemma truncInt_nontrivial (n : ℕ) (hn : 0 < n) : Nontrivial (TruncInt n) :=
  nontrivial_of_ne (Ideal.Quotient.mk _ (1 : Polynomial ℤ)) 0 fun h => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    rcases h with ⟨q, hq⟩
    have hc := congr_arg (fun p => p.coeff 0) hq
    simp [Polynomial.coeff_X_pow_mul', hn.not_ge, hn.ne] at hc

private lemma trunc_gen_pow_ne_zero (n k : ℕ) (hk : k < n) :
    truncGen n ^ k ≠ 0 := by
  intro h
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ n}) (Polynomial.X ^ k) = 0 at h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  rcases h with ⟨q, hq⟩
  have hc := congr_arg (fun p => p.coeff k) hq
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul', hk.not_ge] at hc

private lemma trunc_gen_pow_eq_zero (n : ℕ) :
    truncGen n ^ n = 0 := by
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ n}) (Polynomial.X ^ n) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private lemma p2Pt_proj (r : TruncInt 3) (hr : p2PtPullback r = 0) :
    r * p2PtPoly.coeff 0 = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hf0 : f.coeff 0 = 0 := by
    change p2PtPullback (Ideal.Quotient.mk _ f) = 0 at hr
    simpa [p2PtPullback, Polynomial.coeff_zero_eq_eval_zero] using hr
  obtain ⟨q, hq⟩ := poly_sub_const_dvd_X f
  rw [hf0, map_zero, sub_zero] at hq
  have hpoly0 : p2PtPoly.coeff 0 = truncGen 3 ^ 2 := by
    rw [p2PtPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by norm_num),
      zero_add, Polynomial.coeff_C_zero]
  rw [hpoly0, hq]
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3})
    (Polynomial.X * q * Polynomial.X ^ 2) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨q, by ring⟩

private lemma p3Line_proj (r : TruncInt 4) (hr : p3LinePullback r = 0) :
    r * p3LinePoly.coeff 0 = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  change p3LinePullback (Ideal.Quotient.mk _ f) = 0 at hr
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2}) f = 0 at hr
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hr
  rcases hr with ⟨q, hq⟩
  have hpoly0 : p3LinePoly.coeff 0 = truncGen 4 ^ 2 := by
    rw [p3LinePoly, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      if_neg (by norm_num), zero_add, Polynomial.coeff_mul_X_zero, zero_add, Polynomial.coeff_C_zero]
  rw [hpoly0, hq]
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 4})
    (Polynomial.X ^ 2 * q * Polynomial.X ^ 2) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨q, by ring⟩

private lemma keel_pullback_inj {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Nontrivial R]
    (iStar : R →+* S) {P : Polynomial R} (hP : P.Monic) (hd : 1 ≤ P.natDegree)
    (hproj : ∀ r : R, iStar r = 0 → r * P.coeff 0 = 0) :
    Function.Injective (keelPullback iStar P) := by
  intro a b hab
  have hzero : keelPullback iStar P (a - b) = 0 := by rw [map_sub, hab, sub_self]
  change Submodule.Quotient.mk (p := keelIdeal iStar P) (Polynomial.C (a - b)) = 0 at hzero
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  have hcond := (keel_ker_mem_cond iStar hP hproj _ hzero).1
  have hdegC : (Polynomial.C (a - b)).degree < P.degree := by
    have hPpos : 0 < P.degree := by
      rw [Polynomial.degree_eq_natDegree hP.ne_zero]
      exact WithBot.coe_lt_coe.mpr hd
    exact lt_of_le_of_lt Polynomial.degree_C_le hPpos
  rw [(Polynomial.modByMonic_eq_self_iff hP).mpr hdegC, Polynomial.coeff_C_zero] at hcond
  exact sub_eq_zero.mp hcond

theorem OMA.solution : type_of% @OMA.S_mo_301327.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: pullback injectivity iff projection formula
    intro R S _ _ iStar P hP hd
    haveI : Nontrivial R := nontrivial_of_monic_deg hP hd
    constructor
    · intro hinj r hr
      apply hinj
      rw [map_zero]
      change Ideal.Quotient.mk (keelIdeal iStar P) (Polynomial.C (r * P.coeff 0)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨Q, hQ⟩ := poly_sub_const_dvd_X P
      have h1 : P * Polynomial.C r ∈ keelIdeal iStar P :=
        Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))
      have h2 : Q * (Polynomial.X * Polynomial.C r) ∈ keelIdeal iStar P :=
        Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨r, hr, rfl⟩))
      have heq : Polynomial.C (r * P.coeff 0) =
          P * Polynomial.C r - Q * (Polynomial.X * Polynomial.C r) := by
        calc Polynomial.C (r * P.coeff 0) = Polynomial.C (P.coeff 0) * Polynomial.C r := by
              rw [mul_comm, map_mul]
          _ = (P - Polynomial.X * Q) * Polynomial.C r := by
              rw [← hQ]; ring
          _ = P * Polynomial.C r - Q * (Polynomial.X * Polynomial.C r) := by ring
      rw [heq]
      exact Ideal.sub_mem _ h1 h2
    · exact keel_pullback_inj iStar hP hd
  · -- Part 2: Keel direct-sum splitting
    intro R S _ _ iStar P hsurj hP hd hproj
    haveI : Nontrivial R := nontrivial_of_monic_deg hP hd
    have hPpos : 0 < P.degree := by
      rw [Polynomial.degree_eq_natDegree hP.ne_zero]
      exact WithBot.coe_lt_coe.mpr hd
    let rawAdd : Polynomial R →+ R × (Fin (P.natDegree - 1) → S) := {
      toFun := keelRawMap iStar P
      map_zero' := by
        simp [keelRawMap, Polynomial.zero_modByMonic]
        rfl
      map_add' := by
        intro a b
        have hadd : (a + b) %ₘ P = a %ₘ P + b %ₘ P := add_modByMonic_eq_add hP a b
        ext
        · simp [keelRawMap, hadd]
        · simp [keelRawMap, hadd]
    }
    have hker : ∀ f ∈ keelIdeal iStar P, rawAdd f = 0 := by
      intro f hf
      have hc := keel_ker_mem_cond iStar hP hproj f hf
      ext
      · exact hc.1
      · rename_i j
        change iStar ((f %ₘ P).coeff (j.val + 1)) = 0
        have := congr_arg (fun p => p.coeff (j.val + 1)) hc.2
        simpa [Polynomial.coeff_map] using this
    let φ : KeelAlg iStar P →+ R × (Fin (P.natDegree - 1) → S) :=
      QuotientAddGroup.lift (keelIdeal iStar P).toAddSubgroup rawAdd hker
    refine ⟨φ, fun f => rfl, ⟨?_, ?_⟩, ?_⟩
    · -- Injective
      intro x y hxy
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hdiff : φ (Ideal.Quotient.mk (keelIdeal iStar P) (f - g)) = 0 := by
        change φ (Ideal.Quotient.mk _ f - Ideal.Quotient.mk _ g) = 0
        rw [map_sub, hxy, sub_self]
      have hmem : f - g ∈ keelIdeal iStar P := keel_raw_eq_zero_imp_mem iStar hP (f - g) hdiff
      exact Ideal.Quotient.eq.mpr hmem
    · -- Surjective
      intro ⟨a0, s⟩
      choose lift hl using fun j : Fin (P.natDegree - 1) => hsurj (s j)
      let f : Polynomial R :=
        Polynomial.C a0 + ∑ j : Fin (P.natDegree - 1), Polynomial.C (lift j) * Polynomial.X ^ (j.val + 1)
      have hf_deg : f.degree < P.degree := by
        rw [Polynomial.degree_eq_natDegree hP.ne_zero]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hd)
        · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
          have hsup : ∀ (s : Finset (Fin (P.natDegree - 1))),
              (∀ j ∈ s, (Polynomial.C (lift j) * Polynomial.X ^ (j.val + 1)).degree < (P.natDegree : WithBot ℕ)) →
              s.sup (fun j => (Polynomial.C (lift j) * Polynomial.X ^ (j.val + 1)).degree) < (P.natDegree : WithBot ℕ) := by
            intro s hs
            induction s using Finset.induction with
            | empty => exact WithBot.bot_lt_coe P.natDegree
            | @insert a t _ ih =>
              rw [Finset.sup_insert]
              exact max_lt (hs a (Finset.mem_insert_self a t)) (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
          apply hsup
          intro j _
          calc (Polynomial.C (lift j) * Polynomial.X ^ (j.val + 1)).degree
              ≤ (Polynomial.C (lift j)).degree + (Polynomial.X ^ (j.val + 1)).degree :=
                Polynomial.degree_mul_le _ _
            _ ≤ 0 + ((j.val + 1 : ℕ) : WithBot ℕ) :=
                add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le _)
            _ = ((j.val + 1 : ℕ) : WithBot ℕ) := zero_add _
            _ < (P.natDegree : WithBot ℕ) :=
              WithBot.coe_lt_coe.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.isLt 1) (Nat.sub_add_cancel hd).le)
      have hf_mod : f %ₘ P = f := (Polynomial.modByMonic_eq_self_iff hP).mpr hf_deg
      refine ⟨Ideal.Quotient.mk _ f, ?_⟩
      change keelRawMap iStar P f = (a0, s)
      simp only [keelRawMap, hf_mod]
      ext
      · simp [f, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · rename_i j
        simp only [f, Polynomial.coeff_add, Polynomial.coeff_C, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte, zero_add, Polynomial.finset_sum_coeff,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single j]
        · simp [hl j]
        · intro k _ hkj
          have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
          simp [hne, hne.symm]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
    · -- R-linearity
      intro r x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      change keelRawMap iStar P (Polynomial.C r * f) =
        (r * (keelRawMap iStar P f).1, fun j => iStar r * (keelRawMap iStar P f).2 j)
      have hmul : (Polynomial.C r * f) %ₘ P = Polynomial.C r * (f %ₘ P) := by
        have h1 : Polynomial.C r * f = P * (Polynomial.C r * (f /ₘ P)) + Polynomial.C r * (f %ₘ P) := by
          calc Polynomial.C r * f = Polynomial.C r * (f %ₘ P + P * (f /ₘ P)) := by
                rw [Polynomial.modByMonic_add_div f P]
            _ = P * (Polynomial.C r * (f /ₘ P)) + Polynomial.C r * (f %ₘ P) := by ring
        rw [h1, add_modByMonic_eq_add hP, mul_modByMonic_eq_zero hP, zero_add]
        have hdeg : (Polynomial.C r * (f %ₘ P)).degree < P.degree :=
          calc (Polynomial.C r * (f %ₘ P)).degree
              ≤ (Polynomial.C r).degree + (f %ₘ P).degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + (f %ₘ P).degree := add_le_add Polynomial.degree_C_le le_rfl
            _ = (f %ₘ P).degree := zero_add _
            _ < P.degree := Polynomial.degree_modByMonic_lt f hP
        exact (Polynomial.modByMonic_eq_self_iff hP).mpr hdeg
      ext
      · simp [keelRawMap, hmul, Polynomial.coeff_C_mul]
      · rename_i j
        simp [keelRawMap, hmul, Polynomial.coeff_C_mul, map_mul]
  · -- Part 3: Blow-up of P^2 at a point
    dsimp only
    haveI : Nontrivial (TruncInt 3) := truncInt_nontrivial 3 (by norm_num)
    have hP_monic : p2PtPoly.Monic := by
      rw [p2PtPoly]
      exact Polynomial.monic_X_pow_add_C _ (by norm_num)
    have hP_deg : p2PtPoly.natDegree = 2 := by
      rw [p2PtPoly]
      exact Polynomial.natDegree_X_pow_add_C
    have hproj : ∀ r : TruncInt 3, p2PtPullback r = 0 → r * p2PtPoly.coeff 0 = 0 := p2Pt_proj
    have hHT : keelPullback p2PtPullback p2PtPoly (truncGen 3) *
        Ideal.Quotient.mk (keelIdeal p2PtPullback p2PtPoly) Polynomial.X = 0 := by
      have hker : p2PtPullback (truncGen 3) = 0 := by
        simp [p2PtPullback, truncGen]
      have hmem : Polynomial.X * Polynomial.C (truncGen 3) ∈ keelIdeal p2PtPullback p2PtPoly :=
        Ideal.subset_span (Or.inr ⟨truncGen 3, hker, rfl⟩)
      change Ideal.Quotient.mk _ (Polynomial.C (truncGen 3) * Polynomial.X) = 0
      rw [mul_comm (Polynomial.C (truncGen 3)) Polynomial.X, Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    have hT2 : (Ideal.Quotient.mk (keelIdeal p2PtPullback p2PtPoly) Polynomial.X) ^ 2 =
        -(keelPullback p2PtPullback p2PtPoly (truncGen 3)) ^ 2 := by
      have hmem : p2PtPoly ∈ keelIdeal p2PtPullback p2PtPoly := Ideal.subset_span (Or.inl rfl)
      have h0 : Ideal.Quotient.mk (keelIdeal p2PtPullback p2PtPoly) p2PtPoly = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      have h0' : (Ideal.Quotient.mk (keelIdeal p2PtPullback p2PtPoly) Polynomial.X) ^ 2 +
          (keelPullback p2PtPullback p2PtPoly (truncGen 3)) ^ 2 = 0 := by
        have hp : Ideal.Quotient.mk (keelIdeal p2PtPullback p2PtPoly) p2PtPoly =
            (Ideal.Quotient.mk (keelIdeal p2PtPullback p2PtPoly) Polynomial.X) ^ 2 +
            (keelPullback p2PtPullback p2PtPoly (truncGen 3)) ^ 2 := by
          unfold p2PtPoly keelPullback
          rw [map_add, map_pow, RingHom.comp_apply, map_pow, map_pow]
        rwa [← hp]
      exact eq_neg_of_add_eq_zero_left h0'
    have hinj : Function.Injective (keelPullback p2PtPullback p2PtPoly) :=
      keel_pullback_inj p2PtPullback hP_monic (by omega) hproj
    refine ⟨hproj, ?_, hHT, hT2⟩
    intro h0
    have : truncGen 3 ^ 2 = 0 := hinj (by rw [map_pow, map_zero]; exact h0)
    exact trunc_gen_pow_ne_zero 3 2 (by norm_num) this
  · -- Part 4: Blow-up of a line in P^3
    dsimp only
    haveI : Nontrivial (TruncInt 4) := truncInt_nontrivial 4 (by norm_num)
    have hP_monic : p3LinePoly.Monic := by
      unfold p3LinePoly
      have hdeg : (Polynomial.C (2 * truncGen 4) * Polynomial.X +
          Polynomial.C (truncGen 4 ^ 2)).degree < (2 : WithBot ℕ) := by
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · calc (Polynomial.C (2 * truncGen 4) * Polynomial.X).degree
              ≤ (Polynomial.C (2 * truncGen 4)).degree + (Polynomial.X : Polynomial (TruncInt 4)).degree :=
                Polynomial.degree_mul_le _ _
            _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
            _ < 2 := by norm_num
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
      rw [add_assoc]
      exact Polynomial.monic_X_pow_add (by simpa [Polynomial.degree_X_pow] using hdeg)
    have hP_deg : p3LinePoly.natDegree = 2 := by
      unfold p3LinePoly
      have hdeg : (Polynomial.C (2 * truncGen 4) * Polynomial.X +
          Polynomial.C (truncGen 4 ^ 2)).degree < ((Polynomial.X : Polynomial (TruncInt 4)) ^ 2).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · calc (Polynomial.C (2 * truncGen 4) * Polynomial.X).degree
              ≤ (Polynomial.C (2 * truncGen 4)).degree + (Polynomial.X : Polynomial (TruncInt 4)).degree :=
                Polynomial.degree_mul_le _ _
            _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
            _ < 2 := by norm_num
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
      rw [add_assoc, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_X_pow]
    have hproj : ∀ r : TruncInt 4, p3LinePullback r = 0 → r * p3LinePoly.coeff 0 = 0 := p3Line_proj
    have : (keelIdeal p3LinePullback p3LinePoly).IsTwoSided :=
      ⟨fun b ha => mul_comm b _ ▸ Ideal.mul_mem_left _ _ ha⟩
    set h := keelPullback p3LinePullback p3LinePoly (truncGen 4)
    set t := Ideal.Quotient.mk (keelIdeal p3LinePullback p3LinePoly) Polynomial.X
    have hH2T : h ^ 2 * t = 0 := by
      have hker : p3LinePullback (truncGen 4 ^ 2) = 0 := by
        change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2}) (Polynomial.X ^ 2) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      have hmem : Polynomial.X * Polynomial.C (truncGen 4 ^ 2) ∈ keelIdeal p3LinePullback p3LinePoly :=
        Ideal.subset_span (Or.inr ⟨truncGen 4 ^ 2, hker, rfl⟩)
      have heq : h ^ 2 * t = Ideal.Quotient.mk (keelIdeal p3LinePullback p3LinePoly)
          (Polynomial.X * Polynomial.C (truncGen 4 ^ 2)) := by
        change (Ideal.Quotient.mk (keelIdeal p3LinePullback p3LinePoly) (Polynomial.C (truncGen 4))) ^ 2 *
          Ideal.Quotient.mk (keelIdeal p3LinePullback p3LinePoly) Polynomial.X = _
        rw [← map_pow, ← map_mul, ← map_pow]
        congr 1; exact mul_comm _ _
      rw [heq]
      change Submodule.Quotient.mk (p := keelIdeal p3LinePullback p3LinePoly)
        (Polynomial.X * Polynomial.C (truncGen 4 ^ 2)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact hmem
    have hrel : t ^ 2 + 2 * h * t + h ^ 2 = 0 := by
      have hmem : p3LinePoly ∈ keelIdeal p3LinePullback p3LinePoly := Ideal.subset_span (Or.inl rfl)
      have h0 : Ideal.Quotient.mk (keelIdeal p3LinePullback p3LinePoly) p3LinePoly = 0 := by
        change Submodule.Quotient.mk (p := keelIdeal p3LinePullback p3LinePoly) p3LinePoly = 0
        exact (Submodule.Quotient.mk_eq_zero _).mpr hmem
      let qmk := Ideal.Quotient.mk (keelIdeal p3LinePullback p3LinePoly)
      have hp : qmk p3LinePoly = t ^ 2 + 2 * h * t + h ^ 2 := by
        have hpoly_eq : p3LinePoly = Polynomial.X ^ 2 +
            (2 : Polynomial (TruncInt 4)) * Polynomial.C (truncGen 4) * Polynomial.X +
            Polynomial.C (truncGen 4) ^ 2 := by
          unfold p3LinePoly
          rw [map_mul, map_ofNat, map_pow]
        have hq : qmk p3LinePoly = qmk (Polynomial.X ^ 2 +
            (2 : Polynomial (TruncInt 4)) * Polynomial.C (truncGen 4) * Polynomial.X +
            Polynomial.C (truncGen 4) ^ 2) := congrArg qmk hpoly_eq
        rw [hq, map_add, map_add, map_pow, map_mul, map_mul, map_ofNat, map_pow]
        rfl
      rw [← hp, h0]
    have hT2 : t ^ 2 = -(2 * h * t + h ^ 2) := by
      have : t ^ 2 + (2 * h * t + h ^ 2) = 0 := by linear_combination hrel
      exact eq_neg_of_add_eq_zero_left this
    have hHT2 : h * t ^ 2 = -h ^ 3 := by
      calc h * t ^ 2 = h * (-(2 * h * t + h ^ 2)) := by rw [hT2]
        _ = -2 * (h ^ 2 * t) - h ^ 3 := by ring
        _ = -h ^ 3 := by rw [hH2T]; ring
    have hT3 : t ^ 3 = 2 * h ^ 3 := by
      calc t ^ 3 = t * t ^ 2 := by ring
        _ = t * (-(2 * h * t + h ^ 2)) := by rw [hT2]
        _ = -2 * (h * t ^ 2) - h ^ 2 * t := by ring
        _ = -2 * (-h ^ 3) - 0 := by rw [hHT2, hH2T]
        _ = 2 * h ^ 3 := by ring
    have hinj : Function.Injective (keelPullback p3LinePullback p3LinePoly) :=
      keel_pullback_inj p3LinePullback hP_monic (by omega) hproj
    refine ⟨hproj, ?_, hH2T, hHT2, hT3⟩
    intro h0
    have : truncGen 4 ^ 3 = 0 := hinj (by rw [map_pow, map_zero]; exact h0)
    exact trunc_gen_pow_ne_zero 4 3 (by norm_num) this
  · -- Part 5: Truncated Segre-Chern inversion
    intro R _ n c hc
    obtain ⟨q, hq⟩ := poly_sub_const_dvd_X c
    rw [hc, map_one] at hq
    have hc_eq : c = 1 - (-Polynomial.X * q) := by
      calc c = 1 + Polynomial.X * q := eq_add_of_sub_eq' hq
        _ = 1 - (-Polynomial.X * q) := by ring
    let sPoly : Polynomial R := ∑ k ∈ Finset.range n, (-Polynomial.X * q) ^ k
    let s : Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ n} :=
      Ideal.Quotient.mk _ sPoly
    have hs : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ n}) c * s = 1 := by
      change Ideal.Quotient.mk _ (c * sPoly) = Ideal.Quotient.mk _ 1
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have hgeom : c * sPoly = 1 - (-Polynomial.X * q) ^ n := by
        rw [hc_eq, mul_comm, geom_sum_mul_neg]
      rw [hgeom]
      refine ⟨-((-q) ^ n), ?_⟩
      have : (-Polynomial.X * q) ^ n = Polynomial.X ^ n * (-q) ^ n := by
        rw [show -Polynomial.X * q = Polynomial.X * (-q) by ring, mul_pow]
      rw [this]; ring
    refine ⟨s, hs, ?_⟩
    intro s' hs'
    calc s' = s' * 1 := (mul_one s').symm
      _ = s' * (Ideal.Quotient.mk _ c * s) := by rw [hs]
      _ = (Ideal.Quotient.mk _ c * s') * s := by ring
      _ = 1 * s := by rw [hs']
      _ = s := one_mul s
