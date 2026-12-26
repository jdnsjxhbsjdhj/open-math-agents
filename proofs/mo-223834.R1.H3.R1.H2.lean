import OMAReductions.R_mo_223834_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_223834 Polynomial

namespace OMA.P_mo_223834_R1_H3_R1_H2

private lemma sum_pow_zmod_eq_zero (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : n ≤ p - 2) :
    ∑ j : ZMod p, j ^ n = 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [Finset.sum_const, ZMod.card]
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = Fintype.card (ZMod p)ˣ := by
      rw [← Nat.card_eq_fintype_card]
      exact orderOf_eq_card_of_forall_mem_zpowers hg
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    have hgn : (g : ZMod p) ^ n ≠ 1 := by
      intro h1
      have hgu : g ^ n = 1 := by
        apply Units.ext
        simpa [Units.val_pow_eq_pow_val] using h1
      have hdvd : p - 1 ∣ n := by
        rw [← hcard, ← hord]
        exact orderOf_dvd_of_pow_eq_one hgu
      have hle : p - 1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
      omega
    have hmul : (g : ZMod p) ^ n * ∑ j : ZMod p, j ^ n = ∑ j : ZMod p, j ^ n := by
      rw [Finset.mul_sum]
      have heq : ∑ j : ZMod p, (g : ZMod p) ^ n * j ^ n =
          ∑ j : ZMod p, ((g : ZMod p) * j) ^ n := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow]
      rw [heq]
      exact Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) (Units.ne_zero g))
        (fun j => ((g : ZMod p) * j) ^ n) (fun j => j ^ n) (fun _ => rfl)
    have hsub : ((g : ZMod p) ^ n - 1) * ∑ j : ZMod p, j ^ n = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgn)

private lemma prod_X_sub_C_dvd_of_roots {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → K) (hinj : Set.InjOn g s) (f : K[X])
    (hroot : ∀ i ∈ s, f.eval (g i) = 0) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (g i))) ∣ f := by
  induction s using Finset.induction generalizing f with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_root : f.IsRoot (g a) := hroot a (Finset.mem_insert_self a s)
    obtain ⟨h, hf⟩ := Polynomial.dvd_iff_isRoot.mpr ha_root
    have hroot' : ∀ i ∈ s, h.eval (g i) = 0 := by
      intro i hi
      have h0 : f.eval (g i) = 0 := hroot i (Finset.mem_insert_of_mem hi)
      rw [hf, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      have hne : g i - g a ≠ 0 := by
        intro hsub
        have heq : g i = g a := sub_eq_zero.mp hsub
        have hia : i = a := hinj (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) heq
        exact ha (hia ▸ hi)
      exact (mul_eq_zero.mp h0).resolve_left hne
    have hinj' : Set.InjOn g s := hinj.mono (Finset.subset_insert a s)
    obtain ⟨k, hk⟩ := ih hinj' h hroot'
    exact ⟨k, by rw [hf, hk, mul_assoc]⟩

private lemma eq_of_monic_dvd_of_natDegree_eq {K : Type*} [Field K] {f g : K[X]}
    (hf : f.Monic) (hg : g.Monic) (hdvd : f ∣ g) (hdeg : f.natDegree = g.natDegree) :
    f = g := by
  obtain ⟨r, hr⟩ := hdvd
  have hgne : g ≠ 0 := hg.ne_zero
  have hfne : f ≠ 0 := hf.ne_zero
  have hrne : r ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hr
    exact hgne hr
  have hdeg_r : r.natDegree = 0 := by
    have hadd := Polynomial.natDegree_mul hfne hrne
    rw [← hr, hdeg] at hadd
    omega
  have hr_lc : r.leadingCoeff = 1 := by
    have hlc := Polynomial.leadingCoeff_mul f r
    rw [← hr, hg.leadingCoeff, hf.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hr_one : r = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_r]
    have hcoeff : r.coeff 0 = r.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg_r]
    rw [hcoeff, hr_lc, map_one]
  rw [hr, hr_one, mul_one]

private noncomputable def charExp (p q : ℕ) (z : ZMod q) (x : ZMod q) : ℕ :=
  if h : ∃ e < p, z ^ e = x ^ ((q - 1) / p) then Nat.find h else 0

private noncomputable def ind (p q : ℕ) (z : ZMod q) (x : ZMod q) : ZMod p :=
  (charExp p q z x : ZMod p)

private lemma z_pow_mod {p q : ℕ} {z : ZMod q}
    (hz : IsPrimitiveRoot z p) (e : ℕ) :
    z ^ (e % p) = z ^ e := by
  conv_rhs => rw [← Nat.div_add_mod e p]
  rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, one_mul]

private lemma sum_fin_val_zmod {p : ℕ} [hp : Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (f : ZMod p → M) :
    ∑ r : Fin p, f (r.val : ZMod p) = ∑ j : ZMod p, f j := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine Finset.sum_bij (fun (r : Fin p) _ => (r.val : ZMod p))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro r₁ _ r₂ _ h
    have hv1 : ((r₁.val : ZMod p)).val = r₁.val := ZMod.val_natCast_of_lt r₁.isLt
    have hv2 : ((r₂.val : ZMod p)).val = r₂.val := ZMod.val_natCast_of_lt r₂.isLt
    exact Fin.ext (by rw [← hv1, ← hv2, h])
  · intro j _
    exact ⟨⟨j.val, ZMod.val_lt j⟩, Finset.mem_univ _, ZMod.natCast_zmod_val j⟩

private lemma prod_X_sub_z_pow {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {z : ZMod q} (hz : IsPrimitiveRoot z p) :
    ∏ r : Fin p, (Polynomial.X - Polynomial.C (z ^ (r : ℕ))) = Polynomial.X ^ p - 1 := by
  have hp_pos : 0 < p := hp.out.pos
  have hinj : Set.InjOn (fun r : Fin p => z ^ (r : ℕ)) (Finset.univ : Finset (Fin p)) := by
    intro r₁ _ r₂ _ h
    exact Fin.ext (hz.pow_inj r₁.isLt r₂.isLt h)
  have hdvd : (∏ r : Fin p, (Polynomial.X - Polynomial.C (z ^ (r : ℕ)))) ∣
      (Polynomial.X ^ p - 1 : (ZMod q)[X]) := by
    refine prod_X_sub_C_dvd_of_roots Finset.univ (fun r : Fin p => z ^ (r : ℕ)) hinj _ ?_
    intro r _
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow, sub_self]
  have hmon1 : (∏ r : Fin p, (Polynomial.X - Polynomial.C (z ^ (r : ℕ)))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C _)
  have hmon2 : (Polynomial.X ^ p - 1 : (ZMod q)[X]).Monic :=
    Polynomial.monic_X_pow_sub_C 1 hp.out.ne_zero
  have hdeg1 : (∏ r : Fin p, (Polynomial.X - Polynomial.C (z ^ (r : ℕ)))).natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hdeg2 : (Polynomial.X ^ p - 1 : (ZMod q)[X]).natDegree = p := by
    simpa only [map_one] using Polynomial.natDegree_X_pow_sub_C (n := p) (r := (1 : ZMod q))
  exact eq_of_monic_dvd_of_natDegree_eq hmon1 hmon2 hdvd (hdeg1.trans hdeg2.symm)

private lemma exists_charExp {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    {x : ZMod q} (hx : x ≠ 0) :
    ∃ e < p, z ^ e = x ^ ((q - 1) / p) := by
  have hpow : (x ^ ((q - 1) / p)) ^ p = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hdvd]
    exact ZMod.pow_card_sub_one_eq_one hx
  have hev := congrArg (Polynomial.eval (x ^ ((q - 1) / p))) (prod_X_sub_z_pow hz)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_one, hpow, sub_self] at hev
  obtain ⟨r, _, hr⟩ := Finset.prod_eq_zero_iff.mp hev
  exact ⟨r.val, r.isLt, (sub_eq_zero.mp hr).symm⟩

private lemma z_pow_charExp {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    {x : ZMod q} (hx : x ≠ 0) :
    z ^ charExp p q z x = x ^ ((q - 1) / p) := by
  have h := exists_charExp hdvd hz hx
  unfold charExp
  rw [dif_pos h]
  exact (Nat.find_spec h).2

private lemma charExp_lt {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    {x : ZMod q} (hx : x ≠ 0) :
    charExp p q z x < p := by
  have h := exists_charExp hdvd hz hx
  unfold charExp
  rw [dif_pos h]
  exact (Nat.find_spec h).1

private lemma charExp_eq_of_pow {p q : ℕ} [_hp : Fact p.Prime] [hq : Fact q.Prime]
    {z : ZMod q} (hz : IsPrimitiveRoot z p) {x : ZMod q} {e : ℕ}
    (he : e < p) (hpow : z ^ e = x ^ ((q - 1) / p)) :
    charExp p q z x = e := by
  have hex : ∃ e' < p, z ^ e' = x ^ ((q - 1) / p) := ⟨e, he, hpow⟩
  unfold charExp
  rw [dif_pos hex]
  have hspec := Nat.find_spec hex
  exact hz.pow_inj hspec.1 he (hspec.2.trans hpow.symm)

private lemma ind_eq_of_pow {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {z : ZMod q} (hz : IsPrimitiveRoot z p) {x : ZMod q} {e : ℕ}
    (hpow : z ^ e = x ^ ((q - 1) / p)) :
    ind p q z x = (e : ZMod p) := by
  have hmod : z ^ (e % p) = x ^ ((q - 1) / p) := by
    rw [← hpow]
    exact z_pow_mod hz e
  have hce : charExp p q z x = e % p :=
    charExp_eq_of_pow hz (Nat.mod_lt e hp.out.pos) hmod
  unfold ind
  rw [hce, ZMod.natCast_mod]

private lemma ind_one {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {z : ZMod q} (hz : IsPrimitiveRoot z p) :
    ind p q z 1 = 0 := by
  have h := ind_eq_of_pow hz (x := (1 : ZMod q)) (e := 0) (by simp)
  simpa using h

private lemma ind_mul {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    {x y : ZMod q} (hx : x ≠ 0) (hy : y ≠ 0) :
    ind p q z (x * y) = ind p q z x + ind p q z y := by
  have hpow : z ^ (charExp p q z x + charExp p q z y) = (x * y) ^ ((q - 1) / p) := by
    rw [pow_add, mul_pow, z_pow_charExp hdvd hz hx, z_pow_charExp hdvd hz hy]
  have h := ind_eq_of_pow hz hpow
  simpa [ind, Nat.cast_add] using h

private lemma ind_neg_one {p q : ℕ} [hp : Fact p.Prime] (hp_odd : Odd p)
    [hq : Fact q.Prime] (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p) :
    ind p q z (-1) = 0 := by
  have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hp_odd; have := hp.out.two_le; omega
  have hq_ge : 4 ≤ q := by
    have hle : p ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.out.one_lt) hdvd
    omega
  have hq_odd : Odd q := hq.out.odd_of_ne_two (by omega)
  have h2_qm1 : 2 ∣ q - 1 := by obtain ⟨k, hk⟩ := hq_odd; exact ⟨k, by omega⟩
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    obtain ⟨k, hk⟩ := hp_odd
    omega
  have h2_div : 2 ∣ (q - 1) / p := by
    have h2mul : 2 ∣ p * ((q - 1) / p) := by rwa [Nat.mul_div_cancel' hdvd]
    exact hcop.dvd_of_dvd_mul_left h2mul
  obtain ⟨t, ht⟩ := h2_div
  have hpow : z ^ 0 = (-1 : ZMod q) ^ ((q - 1) / p) := by
    rw [pow_zero, ht, pow_mul]
    norm_num
  simpa using ind_eq_of_pow hz hpow

private lemma ind_neg {p q : ℕ} [hp : Fact p.Prime] (hp_odd : Odd p)
    [hq : Fact q.Prime] (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    {x : ZMod q} (hx : x ≠ 0) :
    ind p q z (-x) = ind p q z x := by
  rw [show -x = (-1) * x by ring, ind_mul hdvd hz (by norm_num) hx,
    ind_neg_one hp_odd hdvd hz, zero_add]

private lemma ind_inv {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    {x : ZMod q} (hx : x ≠ 0) :
    ind p q z x⁻¹ = -ind p q z x := by
  have h := ind_mul hdvd hz hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, ind_one hz] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma ind_pow {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    {x : ZMod q} (hx : x ≠ 0) (n : ℕ) :
    ind p q z (x ^ n) = (n : ZMod p) * ind p q z x := by
  induction n with
  | zero => simp [ind_one hz]
  | succ n ih =>
    rw [pow_succ, ind_mul hdvd hz (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

private lemma ind_prod {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    {ι : Type*} (s : Finset ι) (f : ι → ZMod q) (hf : ∀ i ∈ s, f i ≠ 0) :
    ind p q z (∏ i ∈ s, f i) = ∑ i ∈ s, ind p q z (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ind_one hz]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [ind_mul hdvd hz ha0 hs0, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private def fiber (p q : ℕ) [Fact q.Prime] (z : ZMod q) (r : Fin p) : Finset (ZMod q) :=
  (Finset.univ.erase (0 : ZMod q)).filter (fun x => x ^ ((q - 1) / p) = z ^ (r : ℕ))

private lemma fiber_card_and_prod {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p) :
    (∀ r : Fin p, (fiber p q z r).card = (q - 1) / p) ∧
    (∀ r : Fin p, ∏ x ∈ fiber p q z r, (1 - x) = 1 - z ^ (r : ℕ)) := by
  set m := (q - 1) / p
  have hm_pos : 0 < m := by
    have hqm : 0 < q - 1 := Nat.sub_pos_of_lt hq.out.one_lt
    exact Nat.div_pos (Nat.le_of_dvd hqm hdvd) hp.out.pos
  have hdvd_poly : ∀ r : Fin p,
      (∏ x ∈ fiber p q z r, (Polynomial.X - Polynomial.C x)) ∣
        (Polynomial.X ^ m - Polynomial.C (z ^ (r : ℕ))) := by
    intro r
    refine prod_X_sub_C_dvd_of_roots (fiber p q z r) id (Set.injOn_id _) _ ?_
    intro x hx
    simp only [fiber, Finset.mem_filter] at hx
    simp only [id, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      m, hx.2, sub_self]
  have hcard_le : ∀ r : Fin p, (fiber p q z r).card ≤ m := by
    intro r
    have hmon1 : (∏ x ∈ fiber p q z r, (Polynomial.X - Polynomial.C x)).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)
    have hmon2 : (Polynomial.X ^ m - Polynomial.C (z ^ (r : ℕ))).Monic :=
      Polynomial.monic_X_pow_sub_C _ hm_pos.ne'
    have hdeg1 : (∏ x ∈ fiber p q z r, (Polynomial.X - Polynomial.C x)).natDegree =
        (fiber p q z r).card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)]
      simp
    have hdeg2 : (Polynomial.X ^ m - Polynomial.C (z ^ (r : ℕ))).natDegree = m :=
      Polynomial.natDegree_X_pow_sub_C
    rw [← hdeg1, ← hdeg2]
    exact Polynomial.natDegree_le_of_dvd (hdvd_poly r) hmon2.ne_zero
  have hsum_card : ∑ r : Fin p, (fiber p q z r).card = ∑ _r : Fin p, m := by
    have hpart : (Finset.univ.erase (0 : ZMod q)) =
        Finset.univ.biUnion (fun r : Fin p => fiber p q z r) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, fiber,
        Finset.mem_filter, true_and]
      constructor
      · intro hx
        obtain ⟨e, he, hpow⟩ := exists_charExp hdvd hz hx
        exact ⟨⟨e, he⟩, hx, hpow.symm⟩
      · rintro ⟨_, hx, _⟩
        exact hx
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin p)) (fiber p q z) := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [fiber, Finset.mem_filter] at hx1 hx2
      apply hne
      exact Fin.ext (hz.pow_inj r₁.isLt r₂.isLt (hx1.2.symm.trans hx2.2))
    have hcard_eq : (Finset.univ.erase (0 : ZMod q)).card =
        ∑ r : Fin p, (fiber p q z r).card := by
      rw [hpart, Finset.card_biUnion hdisj]
    rw [← hcard_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
      Nat.div_mul_cancel hdvd]
  have hcard_eq : ∀ r : Fin p, (fiber p q z r).card = m := by
    intro r
    by_contra hne
    have hlt : (fiber p q z r).card < m := lt_of_le_of_ne (hcard_le r) hne
    have hsum_lt : ∑ s : Fin p, (fiber p q z s).card < ∑ _s : Fin p, m :=
      Finset.sum_lt_sum (fun s _ => hcard_le s) ⟨r, Finset.mem_univ r, hlt⟩
    omega
  refine ⟨hcard_eq, fun r => ?_⟩
  have hmon1 : (∏ x ∈ fiber p q z r, (Polynomial.X - Polynomial.C x)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)
  have hmon2 : (Polynomial.X ^ m - Polynomial.C (z ^ (r : ℕ))).Monic :=
    Polynomial.monic_X_pow_sub_C _ hm_pos.ne'
  have hdeg1 : (∏ x ∈ fiber p q z r, (Polynomial.X - Polynomial.C x)).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)]
    simp [hcard_eq r]
  have hdeg2 : (Polynomial.X ^ m - Polynomial.C (z ^ (r : ℕ))).natDegree = m :=
    Polynomial.natDegree_X_pow_sub_C
  have hpoly : ∏ x ∈ fiber p q z r, (Polynomial.X - Polynomial.C x) =
      Polynomial.X ^ m - Polynomial.C (z ^ (r : ℕ)) :=
    eq_of_monic_dvd_of_natDegree_eq hmon1 hmon2 (hdvd_poly r) (hdeg1.trans hdeg2.symm)
  have hev := congrArg (Polynomial.eval (1 : ZMod q)) hpoly
  simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_pow, one_pow] using hev

private lemma ind_eq_on_fiber {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {z : ZMod q} (hz : IsPrimitiveRoot z p) {r : Fin p} {x : ZMod q}
    (hx : x ∈ fiber p q z r) :
    ind p q z x = (r.val : ZMod p) := by
  simp only [fiber, Finset.mem_filter] at hx
  exact ind_eq_of_pow hz hx.2.symm

private lemma sum_erase_zero_eq_sum_fibers {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    {M : Type*} [AddCommMonoid M] (f : ZMod q → M) :
    ∑ x ∈ Finset.univ.erase (0 : ZMod q), f x =
      ∑ r : Fin p, ∑ x ∈ fiber p q z r, f x := by
  have hpart : (Finset.univ.erase (0 : ZMod q)) =
      Finset.univ.biUnion (fun r : Fin p => fiber p q z r) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, fiber,
      Finset.mem_filter, true_and]
    constructor
    · intro hx
      obtain ⟨e, he, hpow⟩ := exists_charExp hdvd hz hx
      exact ⟨⟨e, he⟩, hx, hpow.symm⟩
    · rintro ⟨_, hx, _⟩
      exact hx
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin p)) (fiber p q z) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [fiber, Finset.mem_filter] at hx1 hx2
    apply hne
    exact Fin.ext (hz.pow_inj r₁.isLt r₂.isLt (hx1.2.symm.trans hx2.2))
  rw [hpart, Finset.sum_biUnion hdisj]

private def Uset (q : ℕ) [Fact q.Prime] : Finset (ZMod q) :=
  (Finset.univ.erase (0 : ZMod q)).erase 1

private lemma mem_Uset {q : ℕ} [Fact q.Prime] {x : ZMod q} : x ∈ Uset q ↔ x ≠ 0 ∧ x ≠ 1 := by
  simp [Uset, and_comm]

private lemma sum_Uset_add_mul_ind_pow {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    (C v : ZMod p) {n : ℕ} (hn : n ≤ p - 2) :
    ∑ y ∈ Uset q, (C + v * ind p q z y) ^ n = -C ^ n := by
  have h1mem : (1 : ZMod q) ∈ Finset.univ.erase (0 : ZMod q) :=
    Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
  have hsplit : ∑ y ∈ Uset q, (C + v * ind p q z y) ^ n + (C + v * ind p q z 1) ^ n =
      ∑ y ∈ Finset.univ.erase (0 : ZMod q), (C + v * ind p q z y) ^ n :=
    Finset.sum_erase_add _ _ h1mem
  have hzero : ∑ y ∈ Finset.univ.erase (0 : ZMod q), (C + v * ind p q z y) ^ n = 0 := by
    rw [sum_erase_zero_eq_sum_fibers hdvd hz]
    have hfc := (fiber_card_and_prod hdvd hz).1
    have hinner : ∀ r : Fin p,
        ∑ y ∈ fiber p q z r, (C + v * ind p q z y) ^ n =
          (((q - 1) / p : ℕ) : ZMod p) * (C + v * (r.val : ZMod p)) ^ n := by
      intro r
      have hcongr : ∑ y ∈ fiber p q z r, (C + v * ind p q z y) ^ n =
          ∑ _y ∈ fiber p q z r, (C + v * (r.val : ZMod p)) ^ n :=
        Finset.sum_congr rfl (fun y hy => by rw [ind_eq_on_fiber hz hy])
      rw [hcongr, Finset.sum_const, hfc r, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    have hsum_zmod : ∑ r : Fin p, (C + v * (r.val : ZMod p)) ^ n = 0 := by
      rw [sum_fin_val_zmod (fun j => (C + v * j) ^ n)]
      by_cases hv : v = 0
      · subst hv
        simp [Finset.sum_const, ZMod.card]
      · have hbij : ∑ j : ZMod p, (C + v * j) ^ n = ∑ j : ZMod p, j ^ n :=
          Fintype.sum_equiv ((Equiv.mulLeft₀ v hv).trans (Equiv.addLeft C))
            (fun j => (C + v * j) ^ n) (fun j => j ^ n) (fun _ => rfl)
        rw [hbij]
        exact sum_pow_zmod_eq_zero p hn
    rw [hsum_zmod, mul_zero]
  rw [ind_one hz, mul_zero, add_zero, hzero] at hsplit
  exact eq_neg_of_add_eq_zero_left hsplit

private def Tset (q : ℕ) [Fact q.Prime] : Finset (ZMod q × ZMod q × ZMod q) :=
  Finset.univ.filter (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧ t.1 + t.2.1 + t.2.2 = 1)

private lemma bijection_1 {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    (u v : ZMod p) (n : ℕ) :
    ∑ t ∈ Tset q, ind p q z t.2.2 * (u * ind p q z t.1 + v * ind p q z t.2.1) ^ n =
      ∑ x ∈ Uset q, ∑ y ∈ Uset q,
        ind p q z (1 - y) * (u * ind p q z x + v * ind p q z (1 - x) + (u + v) * ind p q z y) ^ n := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Tset q) (fun t => t.2.2 ≠ 1)
    (fun t => ind p q z t.2.2 * (u * ind p q z t.1 + v * ind p q z t.2.1) ^ n)).symm
  have hzero : ∑ t ∈ (Tset q).filter (fun t => ¬ t.2.2 ≠ 1),
      ind p q z t.2.2 * (u * ind p q z t.1 + v * ind p q z t.2.1) ^ n = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    simp only [Finset.mem_filter, not_not] at ht
    rw [ht.2, ind_one hz, zero_mul]
  rw [hsplit, hzero, add_zero, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (xy : ZMod q × ZMod q) _ =>
      (xy.1 * xy.2, (1 - xy.1) * xy.2, 1 - xy.2)) ?_ ?_ ?_ ?_
  · intro xy hxy
    rw [Finset.mem_product, mem_Uset, mem_Uset] at hxy
    obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := hxy
    have h1x : 1 - xy.1 ≠ 0 := sub_ne_zero.mpr hx1.symm
    have h1y : 1 - xy.2 ≠ 0 := sub_ne_zero.mpr hy1.symm
    simp only [Finset.mem_filter, Tset, Finset.mem_univ, true_and]
    refine ⟨⟨mul_ne_zero hx0 hy0, mul_ne_zero h1x hy0, h1y, by ring⟩, ?_⟩
    intro h
    apply hy0
    have : xy.2 = 0 := by linear_combination -h
    exact this
  · intro xy₁ hxy₁ xy₂ hxy₂ heq
    simp only [Prod.mk.injEq] at heq
    have hy : xy₁.2 = xy₂.2 := by linear_combination -heq.2.2
    rw [Finset.mem_product, mem_Uset, mem_Uset] at hxy₁
    have hx : xy₁.1 = xy₂.1 := mul_right_cancel₀ hxy₁.2.1 (by rw [heq.1, hy])
    exact Prod.ext hx hy
  · intro t ht
    simp only [Finset.mem_filter, Tset, Finset.mem_univ, true_and] at ht
    obtain ⟨⟨ht1, ht2, ht3, hsum⟩, ht3_ne1⟩ := ht
    have h12 : t.1 + t.2.1 = 1 - t.2.2 := by linear_combination hsum
    have h12_ne0 : t.1 + t.2.1 ≠ 0 := by
      rw [h12]; exact sub_ne_zero.mpr ht3_ne1.symm
    have h12_ne1 : t.1 + t.2.1 ≠ 1 := by
      rw [h12]; intro h; apply ht3; linear_combination -h
    refine ⟨(t.1 * (t.1 + t.2.1)⁻¹, t.1 + t.2.1), ?_, ?_⟩
    · rw [Finset.mem_product, mem_Uset, mem_Uset]
      refine ⟨⟨mul_ne_zero ht1 (inv_ne_zero h12_ne0), ?_⟩, h12_ne0, h12_ne1⟩
      intro h
      have hmul := congrArg (· * (t.1 + t.2.1)) h
      rw [mul_assoc, inv_mul_cancel₀ h12_ne0, mul_one, one_mul] at hmul
      apply ht2
      linear_combination -hmul
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [mul_assoc, inv_mul_cancel₀ h12_ne0, mul_one]
      · have : (1 - t.1 * (t.1 + t.2.1)⁻¹) * (t.1 + t.2.1) =
            (t.1 + t.2.1) - t.1 * ((t.1 + t.2.1)⁻¹ * (t.1 + t.2.1)) := by ring
        rw [this, inv_mul_cancel₀ h12_ne0, mul_one]
        ring
      · linear_combination -hsum
  · intro xy hxy
    rw [Finset.mem_product, mem_Uset, mem_Uset] at hxy
    obtain ⟨⟨hx0, hx1⟩, ⟨hy0, _⟩⟩ := hxy
    have h1x : 1 - xy.1 ≠ 0 := sub_ne_zero.mpr hx1.symm
    rw [ind_mul hdvd hz hx0 hy0, ind_mul hdvd hz h1x hy0]
    congr 2
    ring

private lemma bijection_2 {p q : ℕ} [hp : Fact p.Prime] (hp_odd : Odd p)
    [hq : Fact q.Prime] (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    (u v : ZMod p) {n : ℕ} (hn : n ≤ p - 3) :
    ∑ t ∈ Tset q, ind p q z t.2.2 * (u * ind p q z t.1 + v * ind p q z t.2.1) ^ n =
      ∑ x ∈ Uset q, ∑ y ∈ Uset q,
        (ind p q z (1 - x) + ind p q z (1 - y)) *
          (u * ind p q z x + v * ind p q z (1 - x) + v * ind p q z y) ^ n := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Tset q) (fun t => t.1 ≠ 1)
    (fun t => ind p q z t.2.2 * (u * ind p q z t.1 + v * ind p q z t.2.1) ^ n)).symm
  have hzero : ∑ t ∈ (Tset q).filter (fun t => ¬ t.1 ≠ 1),
      ind p q z t.2.2 * (u * ind p q z t.1 + v * ind p q z t.2.1) ^ n = 0 := by
    have hbij : ∑ t ∈ (Tset q).filter (fun t => ¬ t.1 ≠ 1),
        ind p q z t.2.2 * (u * ind p q z t.1 + v * ind p q z t.2.1) ^ n =
        ∑ s ∈ Finset.univ.erase (0 : ZMod q), v ^ n * ind p q z s ^ (n + 1) := by
      refine Finset.sum_bij (fun t _ => t.2.1) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Tset, Finset.mem_univ, true_and] at ht
        exact Finset.mem_erase.mpr ⟨ht.1.2.1, Finset.mem_univ _⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter, Tset, Finset.mem_univ, true_and, not_not] at ht₁ ht₂
        refine Prod.ext (ht₁.2.trans ht₂.2.symm) (Prod.ext heq ?_)
        linear_combination ht₁.1.2.2.2 - ht₂.1.2.2.2 - (ht₁.2 - ht₂.2) - heq
      · intro s hs
        have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
        refine ⟨(1, s, -s), ?_, rfl⟩
        simp only [Finset.mem_filter, Tset, Finset.mem_univ, true_and, not_not]
        exact ⟨⟨one_ne_zero, hs0, neg_ne_zero.mpr hs0, by ring⟩, trivial⟩
      · intro t ht
        simp only [Finset.mem_filter, Tset, Finset.mem_univ, true_and, not_not] at ht
        have hr : t.2.2 = -t.2.1 := by linear_combination ht.1.2.2.2 - ht.2
        rw [ht.2, hr, ind_one hz, mul_zero, zero_add, ind_neg hp_odd hdvd hz ht.1.2.1, mul_pow]
        ring
    rw [hbij, ← Finset.mul_sum, sum_erase_zero_eq_sum_fibers hdvd hz]
    have hfc := (fiber_card_and_prod hdvd hz).1
    have hinner : ∀ r : Fin p,
        ∑ s ∈ fiber p q z r, ind p q z s ^ (n + 1) =
          (((q - 1) / p : ℕ) : ZMod p) * (r.val : ZMod p) ^ (n + 1) := by
      intro r
      have hcongr : ∑ s ∈ fiber p q z r, ind p q z s ^ (n + 1) =
          ∑ _s ∈ fiber p q z r, (r.val : ZMod p) ^ (n + 1) :=
        Finset.sum_congr rfl (fun s hs => by rw [ind_eq_on_fiber hz hs])
      rw [hcongr, Finset.sum_const, hfc r, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    have hsum0 : ∑ r : Fin p, (r.val : ZMod p) ^ (n + 1) = 0 := by
      have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hp_odd; have := hp.out.two_le; omega
      rw [sum_fin_val_zmod (fun j => j ^ (n + 1))]
      exact sum_pow_zmod_eq_zero p (by omega)
    rw [hsum0, mul_zero, mul_zero]
  rw [hsplit, hzero, add_zero, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (xy : ZMod q × ZMod q) _ =>
      (xy.1, (1 - xy.1) * xy.2, (1 - xy.1) * (1 - xy.2))) ?_ ?_ ?_ ?_
  · intro xy hxy
    rw [Finset.mem_product, mem_Uset, mem_Uset] at hxy
    obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := hxy
    have h1x : 1 - xy.1 ≠ 0 := sub_ne_zero.mpr hx1.symm
    have h1y : 1 - xy.2 ≠ 0 := sub_ne_zero.mpr hy1.symm
    simp only [Finset.mem_filter, Tset, Finset.mem_univ, true_and]
    exact ⟨⟨hx0, mul_ne_zero h1x hy0, mul_ne_zero h1x h1y, by ring⟩, hx1⟩
  · intro xy₁ hxy₁ xy₂ hxy₂ heq
    simp only [Prod.mk.injEq] at heq
    rw [Finset.mem_product, mem_Uset, mem_Uset] at hxy₁
    have h1x : 1 - xy₁.1 ≠ 0 := sub_ne_zero.mpr hxy₁.1.2.symm
    have hy : xy₁.2 = xy₂.2 := mul_left_cancel₀ h1x (by rw [heq.2.1, heq.1])
    exact Prod.ext heq.1 hy
  · intro t ht
    simp only [Finset.mem_filter, Tset, Finset.mem_univ, true_and] at ht
    obtain ⟨⟨ht1, ht2, ht3, hsum⟩, ht1_ne1⟩ := ht
    have h1t : 1 - t.1 ≠ 0 := sub_ne_zero.mpr ht1_ne1.symm
    refine ⟨(t.1, (1 - t.1)⁻¹ * t.2.1), ?_, ?_⟩
    · rw [Finset.mem_product, mem_Uset, mem_Uset]
      refine ⟨⟨ht1, ht1_ne1⟩, mul_ne_zero (inv_ne_zero h1t) ht2, ?_⟩
      intro h
      have hmul := congrArg ((1 - t.1) * ·) h
      rw [← mul_assoc, mul_inv_cancel₀ h1t, one_mul, mul_one] at hmul
      apply ht3
      linear_combination hsum - hmul
    · refine Prod.ext rfl (Prod.ext ?_ ?_)
      · rw [← mul_assoc, mul_inv_cancel₀ h1t, one_mul]
      · have : (1 - t.1) * (1 - (1 - t.1)⁻¹ * t.2.1) =
            (1 - t.1) - ((1 - t.1) * (1 - t.1)⁻¹) * t.2.1 := by ring
        rw [this, mul_inv_cancel₀ h1t, one_mul]
        linear_combination -hsum
  · intro xy hxy
    rw [Finset.mem_product, mem_Uset, mem_Uset] at hxy
    obtain ⟨⟨_, hx1⟩, ⟨hy0, hy1⟩⟩ := hxy
    have h1x : 1 - xy.1 ≠ 0 := sub_ne_zero.mpr hx1.symm
    have h1y : 1 - xy.2 ≠ 0 := sub_ne_zero.mpr hy1.symm
    rw [ind_mul hdvd hz h1x h1y, ind_mul hdvd hz h1x hy0]
    congr 2
    ring

private noncomputable def momentA (p q : ℕ) [Fact q.Prime] (z : ZMod q) (u v : ZMod p) (m : ℕ) : ZMod p :=
  ∑ x ∈ Uset q, (u * ind p q z x + v * ind p q z (1 - x)) ^ m

private noncomputable def momentD (p q : ℕ) [Fact q.Prime] (z : ZMod q) (j : ℕ) : ZMod p :=
  ∑ y ∈ Uset q, ind p q z (1 - y) * ind p q z y ^ j

private lemma moment_identity_1 {p q : ℕ} [hp : Fact p.Prime] (hp_odd : Odd p)
    [hq : Fact q.Prime] (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    (u v : ZMod p) {n : ℕ} (hn : n ≤ p - 3) :
    ∑ x ∈ Uset q, ind p q z (1 - x) * (u * ind p q z x + v * ind p q z (1 - x)) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ZMod p) * momentA p q z u v (n - j) * momentD p q z j *
          (v ^ j - (u + v) ^ j) := by
  have heq := (bijection_1 hdvd hz u v n).symm.trans (bijection_2 hp_odd hdvd hz u v hn)
  have hsplit2 :
      ∑ x ∈ Uset q, ∑ y ∈ Uset q,
        (ind p q z (1 - x) + ind p q z (1 - y)) *
          (u * ind p q z x + v * ind p q z (1 - x) + v * ind p q z y) ^ n =
      (∑ x ∈ Uset q, ind p q z (1 - x) *
        ∑ y ∈ Uset q, (u * ind p q z x + v * ind p q z (1 - x) + v * ind p q z y) ^ n) +
      (∑ x ∈ Uset q, ∑ y ∈ Uset q,
        ind p q z (1 - y) * (u * ind p q z x + v * ind p q z (1 - x) + v * ind p q z y) ^ n) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit2] at heq
  have hinner : ∀ x ∈ Uset q,
      ∑ y ∈ Uset q, (u * ind p q z x + v * ind p q z (1 - x) + v * ind p q z y) ^ n =
        -(u * ind p q z x + v * ind p q z (1 - x)) ^ n := by
    intro x _
    exact sum_Uset_add_mul_ind_pow hdvd hz (u * ind p q z x + v * ind p q z (1 - x)) v (by omega)
  have hfirst :
      ∑ x ∈ Uset q, ind p q z (1 - x) *
        ∑ y ∈ Uset q, (u * ind p q z x + v * ind p q z (1 - x) + v * ind p q z y) ^ n =
      -∑ x ∈ Uset q, ind p q z (1 - x) * (u * ind p q z x + v * ind p q z (1 - x)) ^ n := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hinner x hx, mul_neg]
  rw [hfirst] at heq
  have hdiff :
      ∑ x ∈ Uset q, ind p q z (1 - x) * (u * ind p q z x + v * ind p q z (1 - x)) ^ n =
      (∑ x ∈ Uset q, ∑ y ∈ Uset q,
        ind p q z (1 - y) * (u * ind p q z x + v * ind p q z (1 - x) + v * ind p q z y) ^ n) -
      (∑ x ∈ Uset q, ∑ y ∈ Uset q,
        ind p q z (1 - y) *
          (u * ind p q z x + v * ind p q z (1 - x) + (u + v) * ind p q z y) ^ n) := by
    linear_combination heq
  have hexpand : ∀ w : ZMod p,
      ∑ x ∈ Uset q, ∑ y ∈ Uset q,
        ind p q z (1 - y) * (u * ind p q z x + v * ind p q z (1 - x) + w * ind p q z y) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ZMod p) * momentA p q z u v (n - j) * momentD p q z j * w ^ j := by
    intro w
    have hstep : ∀ x ∈ Uset q,
        ∑ y ∈ Uset q,
          ind p q z (1 - y) * (u * ind p q z x + v * ind p q z (1 - x) + w * ind p q z y) ^ n =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ZMod p) * (u * ind p q z x + v * ind p q z (1 - x)) ^ (n - j) *
            momentD p q z j * w ^ j := by
      intro x _
      have hpow : ∀ y ∈ Uset q,
          ind p q z (1 - y) *
            (u * ind p q z x + v * ind p q z (1 - x) + w * ind p q z y) ^ n =
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ZMod p) * (u * ind p q z x + v * ind p q z (1 - x)) ^ (n - j) *
              (ind p q z (1 - y) * ind p q z y ^ j) * w ^ j := by
        intro y _
        rw [add_comm (u * ind p q z x + v * ind p q z (1 - x)) (w * ind p q z y),
          add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow]
        ring
      rw [Finset.sum_congr rfl hpow, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [momentD, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [momentA, Finset.mul_sum, Finset.sum_mul]
  rw [hdiff, hexpand v, hexpand (u + v), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma momentA_symm {p q : ℕ} [Fact q.Prime] (z : ZMod q) (u v : ZMod p) (m : ℕ) :
    momentA p q z v u m = momentA p q z u v m := by
  unfold momentA
  refine Finset.sum_bij (fun x _ => 1 - x) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_Uset] at hx ⊢
    exact ⟨sub_ne_zero.mpr hx.2.symm, fun h => hx.1 (by linear_combination -h)⟩
  · intro x₁ _ x₂ _ h
    linear_combination -h
  · intro y hy
    rw [mem_Uset] at hy
    refine ⟨1 - y, ?_, by ring⟩
    rw [mem_Uset]
    exact ⟨sub_ne_zero.mpr hy.2.symm, fun h => hy.1 (by linear_combination -h)⟩
  · intro x _
    have h1 : 1 - (1 - x) = x := by ring
    rw [h1, add_comm]

private lemma moment_recurrence {p q : ℕ} [hp : Fact p.Prime] (hp_odd : Odd p)
    [hq : Fact q.Prime] (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    (a : ZMod p) {n : ℕ} (hn : n ≤ p - 3) :
    momentA p q z 1 a (n + 1) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ZMod p) * momentA p q z 1 a (n - j) *
          (momentD p q z j * (1 + a ^ (j + 1) - (1 + a) ^ (j + 1))) := by
  have h1 := moment_identity_1 hp_odd hdvd hz 1 a hn
  have h2 := moment_identity_1 hp_odd hdvd hz a 1 hn
  have h2_lhs :
      ∑ x ∈ Uset q, ind p q z (1 - x) * (a * ind p q z x + 1 * ind p q z (1 - x)) ^ n =
      ∑ x ∈ Uset q, ind p q z x * (1 * ind p q z x + a * ind p q z (1 - x)) ^ n := by
    refine Finset.sum_bij (fun x _ => 1 - x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_Uset] at hx ⊢
      exact ⟨sub_ne_zero.mpr hx.2.symm, fun h => hx.1 (by linear_combination -h)⟩
    · intro x₁ _ x₂ _ h; linear_combination -h
    · intro y hy
      rw [mem_Uset] at hy
      refine ⟨1 - y, ?_, by ring⟩
      rw [mem_Uset]
      exact ⟨sub_ne_zero.mpr hy.2.symm, fun h => hy.1 (by linear_combination -h)⟩
    · intro x _
      have h1x : 1 - (1 - x) = x := by ring
      rw [h1x, add_comm]
  rw [h2_lhs] at h2
  have h2_rhs :
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ZMod p) * momentA p q z a 1 (n - j) * momentD p q z j *
          ((1 : ZMod p) ^ j - (a + 1) ^ j) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ZMod p) * momentA p q z 1 a (n - j) * momentD p q z j *
          (1 - (1 + a) ^ j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [momentA_symm, one_pow, add_comm a 1]
  rw [h2_rhs] at h2
  have hcomb :
      momentA p q z 1 a (n + 1) =
        (∑ x ∈ Uset q, ind p q z x * (1 * ind p q z x + a * ind p q z (1 - x)) ^ n) +
        a * (∑ x ∈ Uset q, ind p q z (1 - x) * (1 * ind p q z x + a * ind p q z (1 - x)) ^ n) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    unfold momentA
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pow_succ']
    ring
  rw [hcomb, h2, h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ', pow_succ']
  ring

private lemma momentD_eq_sum_z_pow {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    {m : ℕ} (hm : 1 ≤ m) :
    momentD p q z m =
      ∑ r ∈ Finset.Icc 1 (p - 1), (r : ZMod p) ^ m * ind p q z (1 - z ^ r) := by
  have h1mem : (1 : ZMod q) ∈ Finset.univ.erase (0 : ZMod q) :=
    Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
  have hU_to_erase :
      momentD p q z m =
        ∑ y ∈ Finset.univ.erase (0 : ZMod q), ind p q z (1 - y) * ind p q z y ^ m := by
    unfold momentD
    have h := Finset.sum_erase_add (Finset.univ.erase (0 : ZMod q))
      (fun y => ind p q z (1 - y) * ind p q z y ^ m) h1mem
    rw [ind_one hz, zero_pow (by omega), mul_zero, add_zero] at h
    simpa only [Uset] using h
  rw [hU_to_erase, sum_erase_zero_eq_sum_fibers hdvd hz]
  have hfiber_prod := (fiber_card_and_prod hdvd hz).2
  have hterm : ∀ r : Fin p,
      ∑ y ∈ fiber p q z r, ind p q z (1 - y) * ind p q z y ^ m =
        if r.val = 0 then 0 else (r.val : ZMod p) ^ m * ind p q z (1 - z ^ r.val) := by
    intro r
    split_ifs with hr0
    · refine Finset.sum_eq_zero fun y hy => ?_
      rw [ind_eq_on_fiber hz hy, hr0, Nat.cast_zero, zero_pow (by omega), mul_zero]
    · have hcongr : ∑ y ∈ fiber p q z r, ind p q z (1 - y) * ind p q z y ^ m =
          (r.val : ZMod p) ^ m * ∑ y ∈ fiber p q z r, ind p q z (1 - y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [ind_eq_on_fiber hz hy, mul_comm]
      rw [hcongr]
      congr 1
      have hne0 : ∀ y ∈ fiber p q z r, 1 - y ≠ 0 := by
        intro y hy h0
        have hy1 : y = 1 := (sub_eq_zero.mp h0).symm
        simp only [fiber, Finset.mem_filter] at hy
        rw [hy1, one_pow] at hy
        have heq : z ^ r.val = z ^ 0 := hy.2.symm.trans (pow_zero z).symm
        exact hr0 (hz.pow_inj r.isLt hp.out.pos heq)
      rw [← ind_prod hdvd hz (fiber p q z r) (fun y => 1 - y) hne0, hfiber_prod r]
  simp_rw [hterm]
  have hsum_fin :
      ∑ r : Fin p, (if r.val = 0 then (0 : ZMod p)
        else (r.val : ZMod p) ^ m * ind p q z (1 - z ^ r.val)) =
      ∑ r ∈ (Finset.univ : Finset (Fin p)).filter (fun r : Fin p => r.val ≠ 0),
        (r.val : ZMod p) ^ m * ind p q z (1 - z ^ r.val) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp_all
  rw [hsum_fin]
  refine Finset.sum_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Finset.mem_Icc]
    have := r.isLt
    omega
  · intro r₁ _ r₂ _ h
    exact Fin.ext h
  · intro b hb
    rw [Finset.mem_Icc] at hb
    refine ⟨⟨b, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro r _
    rfl

private lemma two_mul_ind_unit_eq_momentD {p q i : ℕ} [hp : Fact p.Prime] (hp_odd : Odd p)
    [hq : Fact q.Prime] (hdvd : p ∣ q - 1) {z : ZMod q} (hz : IsPrimitiveRoot z p)
    (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ p - 3) :
    2 * ind p q z
      ((Finset.Icc 1 ((p - 1) / 2)).prod fun c =>
        let d := (c * ((p + 1) / 2)) % p
        (z ^ d - (z ^ d)⁻¹) ^ (c ^ (p - 1 - 2 * i))) =
    momentD p q z (p - 2 * i - 1) := by
  have hp5 : 5 ≤ p := by omega
  have hodd_half : 2 * ((p + 1) / 2) = p + 1 := by
    obtain ⟨t, ht⟩ := hp_odd
    omega
  have hhalf_lt : (p - 1) / 2 < p := by omega
  have hz0 : z ≠ 0 := hz.ne_zero hp.out.ne_zero
  have hfactor_ne0 : ∀ c ∈ Finset.Icc 1 ((p - 1) / 2),
      let d := (c * ((p + 1) / 2)) % p
      z ^ d - (z ^ d)⁻¹ ≠ 0 := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    dsimp only
    intro h0
    have heq : z ^ ((c * ((p + 1) / 2)) % p) = (z ^ ((c * ((p + 1) / 2)) % p))⁻¹ :=
      sub_eq_zero.mp h0
    have hzd0 : z ^ ((c * ((p + 1) / 2)) % p) ≠ 0 := pow_ne_zero _ hz0
    have h2 : z ^ (2 * ((c * ((p + 1) / 2)) % p)) = 1 := by
      rw [mul_comm, pow_mul, sq]
      calc z ^ ((c * ((p + 1) / 2)) % p) * z ^ ((c * ((p + 1) / 2)) % p)
          = z ^ ((c * ((p + 1) / 2)) % p) * (z ^ ((c * ((p + 1) / 2)) % p))⁻¹ := by
            conv_lhs => rhs; rw [heq]
        _ = 1 := mul_inv_cancel₀ hzd0
    have hmod : (2 * ((c * ((p + 1) / 2)) % p)) % p = c := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show 2 * (c * ((p + 1) / 2)) =
          c * (2 * ((p + 1) / 2)) by ring, hodd_half, mul_add, mul_one,
          Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hzc : z ^ c = 1 := by
      rw [← hmod, z_pow_mod hz (2 * ((c * ((p + 1) / 2)) % p)), h2]
    have hce : c = 0 := hz.pow_inj (by omega) hp.out.pos (by simpa using hzc)
    omega
  have hprod_ne0 : ∀ c ∈ Finset.Icc 1 ((p - 1) / 2),
      ((let d := (c * ((p + 1) / 2)) % p
        (z ^ d - (z ^ d)⁻¹) ^ (c ^ (p - 1 - 2 * i))) : ZMod q) ≠ 0 := by
    intro c hc
    exact pow_ne_zero _ (hfactor_ne0 c hc)
  rw [ind_prod hdvd hz _ _ hprod_ne0, Finset.mul_sum, momentD_eq_sum_z_pow hdvd hz (by omega)]
  have hsplit_Icc : Finset.Icc 1 (p - 1) =
      Finset.Icc 1 ((p - 1) / 2) ∪ Finset.Icc ((p - 1) / 2 + 1) (p - 1) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj_Icc : Disjoint (Finset.Icc 1 ((p - 1) / 2)) (Finset.Icc ((p - 1) / 2 + 1) (p - 1)) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    rw [Finset.mem_Icc] at h1 h2
    omega
  rw [hsplit_Icc, Finset.sum_union hdisj_Icc]
  have hupper :
      ∑ r ∈ Finset.Icc ((p - 1) / 2 + 1) (p - 1),
        (r : ZMod p) ^ (p - 2 * i - 1) * ind p q z (1 - z ^ r) =
      ∑ c ∈ Finset.Icc 1 ((p - 1) / 2),
        ((p - c : ℕ) : ZMod p) ^ (p - 2 * i - 1) * ind p q z (1 - z ^ (p - c)) := by
    symm
    refine Finset.sum_bij (fun c _ => p - c) ?_ ?_ ?_ ?_
    · intro c hc; rw [Finset.mem_Icc] at hc ⊢; omega
    · intro c₁ hc₁ c₂ hc₂ h; rw [Finset.mem_Icc] at hc₁ hc₂; omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      refine ⟨p - r, ?_, by omega⟩
      rw [Finset.mem_Icc]
      omega
    · intro c _; rfl
  rw [hupper, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mem_Icc] at hc
  dsimp only
  set d := (c * ((p + 1) / 2)) % p
  have hzd0 : z ^ d ≠ 0 := pow_ne_zero _ hz0
  have hzc0 : z ^ c ≠ 0 := pow_ne_zero _ hz0
  have h1zc0 : 1 - z ^ c ≠ 0 := by
    intro h0
    have hzc : z ^ c = 1 := (sub_eq_zero.mp h0).symm
    have : c = 0 := hz.pow_inj (by omega) hp.out.pos (by simpa using hzc)
    omega
  have hz2d : z ^ (2 * d) = z ^ c := by
    have hmod : (2 * d) % p = c := by
      simp only [d]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show 2 * (c * ((p + 1) / 2)) =
          c * (2 * ((p + 1) / 2)) by ring, hodd_half, mul_add, mul_one,
          Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [← z_pow_mod hz (2 * d), hmod]
  have halg1 : z ^ d - (z ^ d)⁻¹ = -(z ^ d)⁻¹ * (1 - z ^ c) := by
    have hmul : z ^ d * (z ^ d - (z ^ d)⁻¹) = z ^ d * (-(z ^ d)⁻¹ * (1 - z ^ c)) := by
      have hsq : z ^ d * z ^ d = z ^ (2 * d) := by rw [← pow_add, two_mul]
      calc z ^ d * (z ^ d - (z ^ d)⁻¹)
          = z ^ d * z ^ d - z ^ d * (z ^ d)⁻¹ := by ring
        _ = z ^ c - 1 := by rw [hsq, hz2d, mul_inv_cancel₀ hzd0]
        _ = -(1 - z ^ c) := by ring
        _ = -(z ^ d * (z ^ d)⁻¹) * (1 - z ^ c) := by rw [mul_inv_cancel₀ hzd0]; ring
        _ = z ^ d * (-(z ^ d)⁻¹ * (1 - z ^ c)) := by ring
    exact mul_left_cancel₀ hzd0 hmul
  have hind1 : ind p q z (z ^ d - (z ^ d)⁻¹) =
      ind p q z (1 - z ^ c) - (d : ZMod p) * ind p q z z := by
    rw [halg1, ind_mul hdvd hz (neg_ne_zero.mpr (inv_ne_zero hzd0)) h1zc0,
      ind_neg hp_odd hdvd hz (inv_ne_zero hzd0), ind_inv hdvd hz hzd0, ind_pow hdvd hz hz0 d]
    ring
  have halg2 : 1 - z ^ (p - c) = -(z ^ c)⁻¹ * (1 - z ^ c) := by
    have hmul : z ^ c * (1 - z ^ (p - c)) = z ^ c * (-(z ^ c)⁻¹ * (1 - z ^ c)) := by
      have hp_eq : z ^ c * z ^ (p - c) = 1 := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : c ≤ p), hz.pow_eq_one]
      calc z ^ c * (1 - z ^ (p - c))
          = z ^ c - z ^ c * z ^ (p - c) := by ring
        _ = z ^ c - 1 := by rw [hp_eq]
        _ = -(1 - z ^ c) := by ring
        _ = -(z ^ c * (z ^ c)⁻¹) * (1 - z ^ c) := by rw [mul_inv_cancel₀ hzc0]; ring
        _ = z ^ c * (-(z ^ c)⁻¹ * (1 - z ^ c)) := by ring
    exact mul_left_cancel₀ hzc0 hmul
  have hind2 : ind p q z (1 - z ^ (p - c)) =
      ind p q z (1 - z ^ c) - (c : ZMod p) * ind p q z z := by
    rw [halg2, ind_mul hdvd hz (neg_ne_zero.mpr (inv_ne_zero hzc0)) h1zc0,
      ind_neg hp_odd hdvd hz (inv_ne_zero hzc0), ind_inv hdvd hz hzc0, ind_pow hdvd hz hz0 c]
    ring
  have h2d_zmod : (2 : ZMod p) * (d : ZMod p) = (c : ZMod p) := by
    have h2d_eq : (2 * d : ℕ) % p = c := by
      simp only [d]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show 2 * (c * ((p + 1) / 2)) =
          c * (2 * ((p + 1) / 2)) by ring, hodd_half, mul_add, mul_one,
          Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    calc (2 : ZMod p) * (d : ZMod p)
        = ((2 * d : ℕ) : ZMod p) := by push_cast; ring
      _ = (((2 * d) % p : ℕ) : ZMod p) := (ZMod.natCast_mod (2 * d) p).symm
      _ = (c : ZMod p) := by rw [h2d_eq]
  have heven : Even (p - 2 * i - 1) := by
    obtain ⟨t, ht⟩ := hp_odd
    exact ⟨t - i, by omega⟩
  have hpc_pow : ((p - c : ℕ) : ZMod p) ^ (p - 2 * i - 1) = (c : ZMod p) ^ (p - 2 * i - 1) := by
    rw [Nat.cast_sub (by omega : c ≤ p), ZMod.natCast_self, zero_sub]
    exact heven.neg_pow (c : ZMod p)
  have hexp_eq : p - 1 - 2 * i = p - 2 * i - 1 := by omega
  rw [ind_pow hdvd hz (hfactor_ne0 c (Finset.mem_Icc.mpr hc)), Nat.cast_pow, hexp_eq,
    hind1, hind2, hpc_pow]
  calc 2 * ((c : ZMod p) ^ (p - 2 * i - 1) * (ind p q z (1 - z ^ c) - (d : ZMod p) * ind p q z z))
      = (c : ZMod p) ^ (p - 2 * i - 1) *
          (2 * ind p q z (1 - z ^ c) - (2 * (d : ZMod p)) * ind p q z z) := by ring
    _ = (c : ZMod p) ^ (p - 2 * i - 1) *
          (2 * ind p q z (1 - z ^ c) - (c : ZMod p) * ind p q z z) := by rw [h2d_zmod]
    _ = (c : ZMod p) ^ (p - 2 * i - 1) * ind p q z (1 - z ^ c) +
          (c : ZMod p) ^ (p - 2 * i - 1) * (ind p q z (1 - z ^ c) - (c : ZMod p) * ind p q z z) := by
        ring

private lemma coeff_eval₂_sum_X_pow {ι : Type*} (s : Finset ι) (e : ι → ℕ) (m : ℕ) :
    PowerSeries.coeff m
      ((∑ x ∈ s, (Polynomial.X : ℤ[X]) ^ (e x)).eval₂
        (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ)) =
      ((∑ x ∈ s, ((e x : ℕ) : ℤ) ^ m : ℤ) : ℚ) / (m.factorial : ℚ) := by
  have hev :
      (∑ x ∈ s, (Polynomial.X : ℤ[X]) ^ (e x)).eval₂
        (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ) =
      ∑ x ∈ s, PowerSeries.rescale (e x : ℚ) (PowerSeries.exp ℚ) := by
    rw [Polynomial.eval₂_finsetSum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.eval₂_X_pow, PowerSeries.exp_pow_eq_rescale_exp (A := ℚ)]
  rw [hev, map_sum]
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self,
    RingHom.id_apply, mul_one_div, ← Finset.sum_div]
  congr 1
  push_cast
  rfl

private lemma coeff_deriv_eval₂_sum_X_pow {ι : Type*} (s : Finset ι) (e : ι → ℕ) (m : ℕ) :
    PowerSeries.coeff m
      (PowerSeries.derivative ℚ
        ((∑ x ∈ s, (Polynomial.X : ℤ[X]) ^ (e x)).eval₂
          (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ))) =
      ((∑ x ∈ s, ((e x : ℕ) : ℤ) ^ (m + 1) : ℤ) : ℚ) / (m.factorial : ℚ) := by
  rw [PowerSeries.coeff_derivative, coeff_eval₂_sum_X_pow, Nat.factorial_succ]
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  push_cast
  field_simp

private lemma ell_recurrence {ι : Type*} (s : Finset ι) (e : ι → ℕ) (hs : s.Nonempty) (n : ℕ) :
    let F := (∑ x ∈ s, (Polynomial.X : ℤ[X]) ^ (e x)).eval₂
      (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ)
    let G := PowerSeries.derivative ℚ F * F⁻¹
    let a_int : ℕ → ℤ := fun m => ∑ x ∈ s, ((e x : ℕ) : ℤ) ^ m
    let ℓ : ℕ → ℚ := fun m => (m.factorial : ℚ) * PowerSeries.coeff m G
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * (a_int (n - j) : ℚ) * ℓ j =
      (a_int (n + 1) : ℚ) := by
  intro F G a_int ℓ
  have hF0 : PowerSeries.constantCoeff F ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_eval₂_sum_X_pow]
    simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one, Int.cast_natCast, Nat.cast_ne_zero]
    exact hs.card_pos.ne'
  have hGF : G * F = PowerSeries.derivative ℚ F := by
    dsimp only [G]
    rw [mul_assoc, PowerSeries.inv_mul_cancel F hF0, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff n) hGF
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_deriv_eval₂_sum_X_pow] at hcoeff
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := congrArg ((n.factorial : ℚ) * ·) hcoeff
  rw [Finset.mul_sum, mul_div_cancel₀ _ hnf] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnjf : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hchoose : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  dsimp only [ℓ, a_int]
  rw [coeff_eval₂_sum_X_pow]
  field_simp
  rw [← hchoose]
  ring

private lemma cast_a_int_eq_momentA {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hdvd : p ∣ q - 1) (z : ZMod q) (a : ℕ) (m : ℕ) :
    ((∑ x ∈ Finset.Icc 2 (q - 1),
        ((charExp p q z (x : ZMod q) + a * charExp p q z (1 - (x : ZMod q)) : ℕ) : ℤ) ^ m : ℤ) :
      ZMod p) =
    momentA p q z 1 (a : ZMod p) m := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hq3 : 3 ≤ q := by
    have hle : p ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.out.one_lt) hdvd
    omega
  push_cast
  unfold momentA
  refine Finset.sum_bij (fun x _ => (x : ZMod q)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_Icc] at hx
    rw [mem_Uset]
    constructor
    · intro h0
      have hd : q ∣ x := (ZMod.natCast_eq_zero_iff x q).mp h0
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
    · intro h1
      have hsub : ((x - 1 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub (by omega : 1 ≤ x), h1, Nat.cast_one, sub_self]
      have hd : q ∣ x - 1 := (ZMod.natCast_eq_zero_iff (x - 1) q).mp hsub
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_Icc] at hx₁ hx₂
    have hv1 : ((x₁ : ZMod q)).val = x₁ := ZMod.val_natCast_of_lt (by omega)
    have hv2 : ((x₂ : ZMod q)).val = x₂ := ZMod.val_natCast_of_lt (by omega)
    rw [← hv1, ← hv2, heq]
  · intro y hy
    rw [mem_Uset] at hy
    have hlt : y.val < q := ZMod.val_lt y
    have hv0 : y.val ≠ 0 := fun h => hy.1 (by rw [← ZMod.natCast_zmod_val y, h, Nat.cast_zero])
    have hv1 : y.val ≠ 1 := fun h => hy.2 (by rw [← ZMod.natCast_zmod_val y, h, Nat.cast_one])
    refine ⟨y.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ZMod.natCast_zmod_val y⟩
  · intro x _
    simp only [ind, one_mul]

private lemma not_dvd_num_of_scaled_int {p c k : ℕ} (hp : p.Prime)
    (hc : ¬ p ∣ c) {r : ℚ} {b : ℤ}
    (hscale : (c : ℚ) ^ k * r = (b : ℚ)) (hb : ¬ (p : ℤ) ∣ b) :
    ¬ (p : ℤ) ∣ r.num := by
  intro hd
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hQ : (c : ℚ) ^ k * (r.num : ℚ) = (b : ℚ) * (r.den : ℚ) := by
    have h1 := hscale
    rw [← Rat.num_div_den r] at h1
    field_simp at h1
    linarith
  have hZ : (c : ℤ) ^ k * r.num = b * (r.den : ℤ) := by exact_mod_cast hQ
  have hN : c ^ k * r.num.natAbs = b.natAbs * r.den := by
    have := congrArg Int.natAbs hZ
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
  have hden_dvd : r.den ∣ c ^ k := by
    have hdvd_prod : r.den ∣ c ^ k * r.num.natAbs := ⟨b.natAbs, by rw [hN, mul_comm]⟩
    exact r.reduced.symm.dvd_of_dvd_mul_right hdvd_prod
  have hp_ndvd_ck : ¬ p ∣ c ^ k := fun h => hc (hp.dvd_of_dvd_pow h)
  have hp_ndvd_den : ¬ p ∣ r.den := fun h => hp_ndvd_ck (h.trans hden_dvd)
  have hp_dvd_prod : (p : ℤ) ∣ b * (r.den : ℤ) := by
    rw [← hZ]
    exact dvd_mul_of_dvd_right hd _
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd hp_dvd_prod with hpb | hpden
  · exact hb hpb
  · exact hp_ndvd_den (Int.ofNat_dvd.mp hpden)

end OMA.P_mo_223834_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_223834_R1_H3_R1.H2 := by
  intro p hp hp_odd i hi1 hi2 q hq_prime hdvd z hz a ha hfa hunit
  have : Fact q.Prime := ⟨hq_prime⟩
  dsimp only
  have hp5 : 5 ≤ p := by omega
  have hq5 : 5 ≤ q := by
    have hle : p ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq_prime.one_lt) hdvd
    omega
  let e : ℕ → ℕ := fun x =>
    OMA.P_mo_223834_R1_H3_R1_H2.charExp p q z (x : ZMod q) +
      a * OMA.P_mo_223834_R1_H3_R1_H2.charExp p q z (1 - (x : ZMod q))
  let g : ℤ[X] := ∑ x ∈ Finset.Icc 2 (q - 1), Polynomial.X ^ (e x)
  let F : PowerSeries ℚ := g.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ)
  let G : PowerSeries ℚ := PowerSeries.derivative ℚ F * F⁻¹
  let a_int : ℕ → ℤ := fun m => ∑ x ∈ Finset.Icc 2 (q - 1), ((e x : ℕ) : ℤ) ^ m
  let ℓ : ℕ → ℚ := fun m => (m.factorial : ℚ) * PowerSeries.coeff m G
  let L : ℕ → ZMod p := fun k =>
    OMA.P_mo_223834_R1_H3_R1_H2.momentD p q z (k - 1) *
      (1 + (a : ZMod p) ^ k - ((a + 1 : ℕ) : ZMod p) ^ k)
  let qm2 : ℕ := q - 2
  have hs_ne : (Finset.Icc 2 (q - 1)).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩⟩
  have ha0 : a_int 0 = (qm2 : ℤ) := by
    simp only [a_int, pow_zero, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, qm2]
    have : q - 1 + 1 - 2 = q - 2 := by omega
    rw [this]
  have hqm2_ndvd : ¬ p ∣ qm2 := by
    intro hpc
    have h1 : p ∣ (q - 1) - (q - 2) := Nat.dvd_sub hdvd hpc
    rw [show q - 1 - (q - 2) = 1 by omega] at h1
    exact hp.out.not_dvd_one h1
  have hqm2_ne0 : (qm2 : ZMod p) ≠ 0 := by
    intro h0
    exact hqm2_ndvd ((ZMod.natCast_eq_zero_iff qm2 p).mp h0)
  have hcast_a : ∀ m : ℕ, (a_int m : ZMod p) =
      OMA.P_mo_223834_R1_H3_R1_H2.momentA p q z 1 (a : ZMod p) m :=
    fun m => OMA.P_mo_223834_R1_H3_R1_H2.cast_a_int_eq_momentA hdvd z a m
  have hA0 : OMA.P_mo_223834_R1_H3_R1_H2.momentA p q z 1 (a : ZMod p) 0 = (qm2 : ZMod p) := by
    rw [← hcast_a 0, ha0, Int.cast_natCast]
  have hscale_all : ∀ n : ℕ, n ≤ p - 3 →
      ∃ b : ℤ, (qm2 : ℚ) ^ (n + 1) * ℓ n = (b : ℚ) ∧
        (b : ZMod p) = (qm2 : ZMod p) ^ (n + 1) * L (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      let b_prev : ∀ j < n, ℤ := fun j hj =>
        Classical.choose (ih j hj (by omega))
      have hb_spec : ∀ (j : ℕ) (hj : j < n),
          (qm2 : ℚ) ^ (j + 1) * ℓ j = (b_prev j hj : ℚ) ∧
            (b_prev j hj : ZMod p) = (qm2 : ZMod p) ^ (j + 1) * L (j + 1) :=
        fun j hj => Classical.choose_spec (ih j hj (by omega))
      let b : ℤ := (qm2 : ℤ) ^ n * a_int (n + 1) -
        ∑ j ∈ (Finset.range n).attach,
          (n.choose j.1 : ℤ) * a_int (n - j.1) * (qm2 : ℤ) ^ (n - 1 - j.1) *
            b_prev j.1 (Finset.mem_range.mp j.2)
      refine ⟨b, ?_, ?_⟩
      · have hrec := OMA.P_mo_223834_R1_H3_R1_H2.ell_recurrence
          (Finset.Icc 2 (q - 1)) e hs_ne n
        change ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℚ) * (a_int (n - j) : ℚ) * ℓ j = (a_int (n + 1) : ℚ) at hrec
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul,
          ha0, Int.cast_natCast] at hrec
        have hstep : (qm2 : ℚ) * ℓ n =
            (a_int (n + 1) : ℚ) -
              ∑ j ∈ Finset.range n, (n.choose j : ℚ) * (a_int (n - j) : ℚ) * ℓ j := by
          linarith
        have hmul := congrArg ((qm2 : ℚ) ^ n * ·) hstep
        have hlhs : (qm2 : ℚ) ^ n * ((qm2 : ℚ) * ℓ n) = (qm2 : ℚ) ^ (n + 1) * ℓ n := by
          rw [pow_succ]; ring
        rw [hlhs, mul_sub, Finset.mul_sum] at hmul
        rw [hmul]
        simp only [b, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sum]
        congr 1
        rw [← Finset.sum_attach (Finset.range n)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.1 < n := Finset.mem_range.mp j.2
        have hexp : (qm2 : ℚ) ^ n = (qm2 : ℚ) ^ (n - 1 - j.1) * (qm2 : ℚ) ^ (j.1 + 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [← (hb_spec j.1 hj).1, hexp]
        ring
      · simp only [b, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sum]
        have hsum_eq :
            ∑ j ∈ (Finset.range n).attach,
              (n.choose j.1 : ZMod p) * (a_int (n - j.1) : ZMod p) *
                (qm2 : ZMod p) ^ (n - 1 - j.1) * (b_prev j.1 (Finset.mem_range.mp j.2) : ZMod p) =
            (qm2 : ZMod p) ^ n *
              ∑ j ∈ Finset.range n,
                (n.choose j : ZMod p) *
                  OMA.P_mo_223834_R1_H3_R1_H2.momentA p q z 1 (a : ZMod p) (n - j) *
                  L (j + 1) := by
          rw [Finset.mul_sum, ← Finset.sum_attach (Finset.range n)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : j.1 < n := Finset.mem_range.mp j.2
          have hexp : (qm2 : ZMod p) ^ n =
              (qm2 : ZMod p) ^ (n - 1 - j.1) * (qm2 : ZMod p) ^ (j.1 + 1) := by
            rw [← pow_add]
            congr 1
            omega
          rw [(hb_spec j.1 hj).2, hcast_a (n - j.1), hexp]
          ring
        rw [hsum_eq, hcast_a (n + 1), ← mul_sub]
        have hmom := OMA.P_mo_223834_R1_H3_R1_H2.moment_recurrence hp_odd hdvd hz (a : ZMod p) hn
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul, hA0] at hmom
        have hL_eq : ∀ j : ℕ,
            OMA.P_mo_223834_R1_H3_R1_H2.momentD p q z j *
              (1 + (a : ZMod p) ^ (j + 1) - (1 + (a : ZMod p)) ^ (j + 1)) = L (j + 1) := by
          intro j
          simp only [L, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_comm (a : ZMod p) 1]
        simp_rw [hL_eq] at hmom
        have hdiff :
            OMA.P_mo_223834_R1_H3_R1_H2.momentA p q z 1 (a : ZMod p) (n + 1) -
              ∑ j ∈ Finset.range n,
                (n.choose j : ZMod p) *
                  OMA.P_mo_223834_R1_H3_R1_H2.momentA p q z 1 (a : ZMod p) (n - j) * L (j + 1) =
            (qm2 : ZMod p) * L (n + 1) := by
          rw [hmom, add_sub_cancel_left]
        rw [hdiff, pow_succ]
        ring
  set k := p - 2 * i
  have hk_ge : 3 ≤ k := by omega
  have hkm1_le : k - 1 ≤ p - 3 := by omega
  obtain ⟨b, hb_scale, hb_mod⟩ := hscale_all (k - 1) hkm1_le
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hb_scale hb_mod
  have hD_ne0 : OMA.P_mo_223834_R1_H3_R1_H2.momentD p q z (k - 1) ≠ 0 := by
    rw [← OMA.P_mo_223834_R1_H3_R1_H2.two_mul_ind_unit_eq_momentD hp_odd hdvd hz hi1 hi2]
    have h2_ne0 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
      omega
    have hind_ne0 :
        OMA.P_mo_223834_R1_H3_R1_H2.ind p q z
          ((Finset.Icc 1 ((p - 1) / 2)).prod fun c =>
            let d := (c * ((p + 1) / 2)) % p
            (z ^ d - (z ^ d)⁻¹) ^ (c ^ (p - 1 - 2 * i))) ≠ 0 := by
      intro hind0
      set U := (Finset.Icc 1 ((p - 1) / 2)).prod fun c =>
        let d := (c * ((p + 1) / 2)) % p
        (z ^ d - (z ^ d)⁻¹) ^ (c ^ (p - 1 - 2 * i))
      have hU0 : U ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro c hc
        rw [Finset.mem_Icc] at hc
        apply pow_ne_zero
        intro h0
        have heq : z ^ ((c * ((p + 1) / 2)) % p) = (z ^ ((c * ((p + 1) / 2)) % p))⁻¹ :=
          sub_eq_zero.mp h0
        have hzd0 : z ^ ((c * ((p + 1) / 2)) % p) ≠ 0 :=
          pow_ne_zero _ (hz.ne_zero hp.out.ne_zero)
        have hodd_half : 2 * ((p + 1) / 2) = p + 1 := by
          obtain ⟨t, ht⟩ := hp_odd; omega
        have h2 : z ^ (2 * ((c * ((p + 1) / 2)) % p)) = 1 := by
          rw [mul_comm, pow_mul, sq]
          calc z ^ ((c * ((p + 1) / 2)) % p) * z ^ ((c * ((p + 1) / 2)) % p)
              = z ^ ((c * ((p + 1) / 2)) % p) * (z ^ ((c * ((p + 1) / 2)) % p))⁻¹ := by
                conv_lhs => rhs; rw [heq]
            _ = 1 := mul_inv_cancel₀ hzd0
        have hmod : (2 * ((c * ((p + 1) / 2)) % p)) % p = c := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show 2 * (c * ((p + 1) / 2)) =
              c * (2 * ((p + 1) / 2)) by ring, hodd_half, mul_add, mul_one,
              Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
          exact Nat.mod_eq_of_lt (by omega)
        have hzc : z ^ c = 1 := by
          rw [← hmod, OMA.P_mo_223834_R1_H3_R1_H2.z_pow_mod hz (2 * ((c * ((p + 1) / 2)) % p)), h2]
        have hce : c = 0 := hz.pow_inj (by omega) hp.out.pos (by simpa using hzc)
        omega
      have hce_lt : OMA.P_mo_223834_R1_H3_R1_H2.charExp p q z U < p :=
        OMA.P_mo_223834_R1_H3_R1_H2.charExp_lt hdvd hz hU0
      have hdvd_ce : p ∣ OMA.P_mo_223834_R1_H3_R1_H2.charExp p q z U :=
        (ZMod.natCast_eq_zero_iff _ p).mp hind0
      have hce0 : OMA.P_mo_223834_R1_H3_R1_H2.charExp p q z U = 0 := by
        by_contra hne
        exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) hce_lt hdvd_ce
      have hU_pow : U ^ ((q - 1) / p) = 1 := by
        rw [← OMA.P_mo_223834_R1_H3_R1_H2.z_pow_charExp hdvd hz hU0, hce0, pow_zero]
      exact hunit hU_pow
    exact mul_ne_zero h2_ne0 hind_ne0
  have hL_ne0 : L k ≠ 0 := mul_ne_zero hD_ne0 hfa
  have hb_ne0 : (b : ZMod p) ≠ 0 := by
    rw [hb_mod]
    exact mul_ne_zero (pow_ne_zero k hqm2_ne0) hL_ne0
  have hb_ndvd : ¬ (p : ℤ) ∣ b := by
    intro hd
    exact hb_ne0 ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hd)
  change ¬ (p : ℤ) ∣ (ℓ (k - 1)).num
  exact OMA.P_mo_223834_R1_H3_R1_H2.not_dvd_num_of_scaled_int hp.out hqm2_ndvd hb_scale hb_ndvd
