import OMAStatements.S_mo_386733
import Mathlib

open OMA.S_mo_386733

private lemma segre_coeff_inj {k : Type*} [CommRing k] (p : MvPolynomial (Fin 4) k)
    (hdeg : ∀ d ∈ p.support, d 0 = 0 ∨ d 3 = 0) (hp0 : segreMap k p = 0) : p = 0 := by
  by_contra hne
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hne
  have hcd : MvPolynomial.coeff d p ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  let target : Fin 4 →₀ ℕ :=
    Finsupp.single 0 (d 0 + d 1) + Finsupp.single 1 (d 2 + d 3) +
    Finsupp.single 2 (d 0 + d 2) + Finsupp.single 3 (d 1 + d 3)
  have hmon_eq : ∀ e : Fin 4 →₀ ℕ,
      segreMap k (MvPolynomial.monomial e (MvPolynomial.coeff e p)) =
      MvPolynomial.monomial
        (Finsupp.single 0 (e 0 + e 1) + Finsupp.single 1 (e 2 + e 3) +
         Finsupp.single 2 (e 0 + e 2) + Finsupp.single 3 (e 1 + e 3))
        (MvPolynomial.coeff e p) := by
    intro e
    unfold segreMap
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2), add_zero, zero_add]
    simp only [mul_pow, pow_add]; ring
  have hval : MvPolynomial.coeff target (segreMap k p) = MvPolynomial.coeff d p := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single d]
    · rw [hmon_eq d, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro e he hed
      rw [hmon_eq e, MvPolynomial.coeff_monomial, if_neg]
      intro heq
      have h0 := congrFun (congrArg DFunLike.coe heq) 0
      have h1 := congrFun (congrArg DFunLike.coe heq) 1
      have h2 := congrFun (congrArg DFunLike.coe heq) 2
      have h3 := congrFun (congrArg DFunLike.coe heq) 3
      simp only [target, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
        Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2), add_zero, zero_add] at h0 h1 h2 h3
      have hd03 := hdeg d hd
      have he03 := hdeg e he
      apply hed; apply Finsupp.ext; intro i; fin_cases i
      · change e 0 = d 0; omega
      · change e 1 = d 1; omega
      · change e 2 = d 2; omega
      · change e 3 = d 3; omega
    · intro hnot; exact absurd hd hnot
  rw [hp0, MvPolynomial.coeff_zero] at hval
  exact hcd hval.symm

theorem OMA.solution : type_of% @OMA.S_mo_386733.main := by
  refine ⟨?_, ?_⟩
  · intro k _
    have hred : ∀ p : MvPolynomial (Fin 4) k,
        ∃ q : MvPolynomial (Fin 4) k,
          (∀ d ∈ q.support, d 0 = 0 ∨ d 3 = 0) ∧ p - q ∈ Ideal.span {segrePoly k} := by
      intro p
      have hmon : ∀ (d : Fin 4 →₀ ℕ) (c : k),
          ∃ q : MvPolynomial (Fin 4) k,
            (∀ e ∈ q.support, e 0 = 0 ∨ e 3 = 0) ∧ MvPolynomial.monomial d c - q ∈ Ideal.span {segrePoly k} := by
        intro d c
        set m := min (d 0) (d 3)
        let e : Fin 4 →₀ ℕ :=
          Finsupp.single 0 (d 0 - m) + Finsupp.single 1 (d 1 + m) +
          Finsupp.single 2 (d 2 + m) + Finsupp.single 3 (d 3 - m)
        have hpow : ∀ t : ℕ,
            (MvPolynomial.X 0 * MvPolynomial.X 3 : MvPolynomial (Fin 4) k) ^ t -
              (MvPolynomial.X 1 * MvPolynomial.X 2) ^ t ∈ Ideal.span {segrePoly k} := by
          intro t; induction t with
          | zero => simp
          | succ t ih =>
            have hstep : (MvPolynomial.X 0 * MvPolynomial.X 3 : MvPolynomial (Fin 4) k) ^ (t + 1) -
                (MvPolynomial.X 1 * MvPolynomial.X 2) ^ (t + 1) =
                (MvPolynomial.X 0 * MvPolynomial.X 3) ^ t * segrePoly k +
                (MvPolynomial.X 1 * MvPolynomial.X 2) *
                  ((MvPolynomial.X 0 * MvPolynomial.X 3) ^ t - (MvPolynomial.X 1 * MvPolynomial.X 2) ^ t) := by
              unfold segrePoly; rw [pow_succ, pow_succ]; ring
            rw [hstep]
            exact (Ideal.span {segrePoly k}).add_mem
              (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
              (Ideal.mul_mem_left _ _ ih)
        refine ⟨MvPolynomial.monomial e c, ?_, ?_⟩
        · intro f hf
          have hfe : f = e := by
            by_contra hne
            have := MvPolynomial.mem_support_iff.mp hf
            rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)] at this
            exact this rfl
          rw [hfe]
          simp only [e, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
            Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2), add_zero, zero_add]
          omega
        · have hdiff : MvPolynomial.monomial d c - MvPolynomial.monomial e c =
              (MvPolynomial.C c * MvPolynomial.X 0 ^ (d 0 - m) * MvPolynomial.X 1 ^ d 1 *
                MvPolynomial.X 2 ^ d 2 * MvPolynomial.X 3 ^ (d 3 - m)) *
                ((MvPolynomial.X 0 * MvPolynomial.X 3) ^ m - (MvPolynomial.X 1 * MvPolynomial.X 2) ^ m) := by
            rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
              Finsupp.prod_fintype _ _ (fun _ => by simp),
              Finsupp.prod_fintype _ _ (fun _ => by simp),
              Fin.prod_univ_four, Fin.prod_univ_four]
            simp only [e, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
              Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
              Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2), add_zero, zero_add]
            have h0 : d 0 = (d 0 - m) + m := by omega
            have h3 : d 3 = (d 3 - m) + m := by omega
            conv_lhs => rw [h0, h3]
            simp only [Nat.add_sub_cancel, pow_add, mul_pow]; ring
          rw [hdiff]
          exact Ideal.mul_mem_left _ _ (hpow m)
      rw [p.as_sum]
      induction p.support using Finset.induction_on with
      | empty => exact ⟨0, by simp, by simp⟩
      | insert d s hd ih =>
        obtain ⟨q1, hq1, h1⟩ := hmon d (MvPolynomial.coeff d p)
        obtain ⟨q2, hq2, h2⟩ := ih
        refine ⟨q1 + q2, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_union.mp (Finsupp.support_add he) with he1 | he2
          · exact hq1 e he1
          · exact hq2 e he2
        · rw [Finset.sum_insert hd,
            show MvPolynomial.monomial d (MvPolynomial.coeff d p) +
                ∑ x ∈ s, MvPolynomial.monomial x (MvPolynomial.coeff x p) - (q1 + q2) =
              (MvPolynomial.monomial d (MvPolynomial.coeff d p) - q1) +
                (∑ x ∈ s, MvPolynomial.monomial x (MvPolynomial.coeff x p) - q2) by ring]
          exact (Ideal.span {segrePoly k}).add_mem h1 h2
    have hle : Ideal.span {segrePoly k} ≤ RingHom.ker (segreMap k).toRingHom :=
      Ideal.span_le.mpr (by rintro _ rfl; simp [RingHom.mem_ker, segreMap, segrePoly]; ring)
    apply le_antisymm
    · intro p hp
      obtain ⟨q, hq, hdiff⟩ := hred p
      have hq0_map : segreMap k q = 0 := by
        have hmem : segreMap k (p - q) = 0 := hle hdiff
        have hp0 : segreMap k p = 0 := hp
        rw [map_sub, hp0, zero_sub, neg_eq_zero] at hmem
        exact hmem
      have hq0 : q = 0 := segre_coeff_inj q hq hq0_map
      rw [hq0, sub_zero] at hdiff
      exact hdiff
    · exact hle
  · intro k _
    refine ⟨?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp [RingHom.mem_ker, tcMap, tcQuad] <;> ring
    · intro a ha
      rw [Fin.sum_univ_four] at ha
      simp only [map_add, map_mul, tcMap, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at ha
      have hcm : ∀ (r s r' s' : ℕ),
          MvPolynomial.coeff (Finsupp.single (0 : Fin 2) r + Finsupp.single 1 s)
            (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) r' + Finsupp.single 1 s') (1 : k)) =
            if r' = r ∧ s' = s then 1 else 0 := by
        intro r s r' s'
        rw [MvPolynomial.coeff_monomial]
        have hiff : Finsupp.single (0 : Fin 2) r' + Finsupp.single 1 s' =
            Finsupp.single 0 r + Finsupp.single 1 s ↔ r' = r ∧ s' = s := by
          constructor
          · intro h
            have h0 := congrFun (congrArg DFunLike.coe h) 0
            have h1 := congrFun (congrArg DFunLike.coe h) 1
            simpa [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] using And.intro h0 h1
          · rintro ⟨rfl, rfl⟩; rfl
        split_ifs
        · rfl
        · exact absurd (hiff.mp ‹_›) ‹_›
        · exact absurd (hiff.mpr ‹_›) ‹_›
        · rfl
      have hlin : ∀ (r s : ℕ),
          a 0 * (if 3 = r ∧ 0 = s then 1 else 0) +
          a 1 * (if 2 = r ∧ 1 = s then 1 else 0) +
          a 2 * (if 1 = r ∧ 2 = s then 1 else 0) +
          a 3 * (if 0 = r ∧ 3 = s then 1 else 0) = 0 := by
        intro r s
        have hm : ∀ (c : k) (i j : ℕ),
            MvPolynomial.C c * MvPolynomial.monomial (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) (1 : k) =
            MvPolynomial.C c * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) := by
          intro c i j
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
          simp [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        have hrhs : MvPolynomial.C (a 0) * MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 0) (1 : k) +
            MvPolynomial.C (a 1) * MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1) (1 : k) +
            MvPolynomial.C (a 2) * MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2) (1 : k) +
            MvPolynomial.C (a 3) * MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 3) (1 : k) = 0 := by
          rw [hm (a 0) 3 0, hm (a 1) 2 1, hm (a 2) 1 2, hm (a 3) 0 3]
          simp only [pow_zero, mul_one, pow_one, one_mul]
          exact ha
        have h' := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) r + Finsupp.single 1 s)) hrhs
        simpa only [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, hcm] using h'
      have h0 : a 0 = 0 := by simpa using hlin 3 0
      have h1 : a 1 = 0 := by simpa using hlin 2 1
      have h2 : a 2 = 0 := by simpa using hlin 1 2
      have h3 : a 3 = 0 := by simpa using hlin 0 3
      funext i; fin_cases i <;> assumption
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_three] at hc
      have hev : ∀ p : Fin 4 → k,
          c 0 * (p 0 * p 2 - p 1 ^ 2) + c 1 * (p 0 * p 3 - p 1 * p 2) +
            c 2 * (p 1 * p 3 - p 2 ^ 2) = 0 := by
        intro p
        have h := congrArg (MvPolynomial.eval p) hc
        simpa [tcQuad, map_add, map_sub, map_mul, map_pow, smul_eq_mul] using h
      have h0 : c 0 = 0 := by
        have h := hev ![0, 1, 0, 0]
        simpa using h
      have h2 : c 2 = 0 := by
        have h := hev ![0, 0, 1, 0]
        simpa using h
      have h1 : c 1 = 0 := by
        have h := hev ![1, 0, 0, 1]
        simp [h0, h2] at h; exact h
      intro i; fin_cases i <;> [exact h0; exact h1; exact h2]
