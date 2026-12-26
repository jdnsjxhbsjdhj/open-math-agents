import OMAStatements.S_mo_319903
import Mathlib

open OMA.S_mo_319903

namespace OMAMo319903Proof

private noncomputable def mon2 (m j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (m - j) + Finsupp.single 1 j

private lemma mon2_apply_0 (m j : ℕ) : mon2 m j 0 = m - j := by simp [mon2]
private lemma mon2_apply_1 (m j : ℕ) : mon2 m j 1 = j := by simp [mon2]

private lemma deg_eq_sum (s : Fin 2 →₀ ℕ) : Finsupp.degree s = s 0 + s 1 := by
  change s.sum (fun _ n => n) = s 0 + s 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma mon2_deg (m j : ℕ) (hj : j ≤ m) : Finsupp.degree (mon2 m j) = m := by
  rw [deg_eq_sum, mon2_apply_0, mon2_apply_1]; omega

private lemma isHom_deg_sum {K : Type} [Field K] {m : ℕ} {P : MvPolynomial (Fin 2) K}
    (hP : MvPolynomial.IsHomogeneous P m) {s : Fin 2 →₀ ℕ} (hs : MvPolynomial.coeff s P ≠ 0) :
    s 0 + s 1 = m := by
  have h := hP hs
  rw [Finsupp.weight_apply] at h
  simp [Finsupp.sum_fintype, Fin.sum_univ_two] at h
  exact h

private lemma mon2_eq_of_sum {s : Fin 2 →₀ ℕ} {m : ℕ} (hs : s 0 + s 1 = m) :
    s = mon2 m (s 1) := by
  ext i; fin_cases i
  · simp [mon2]; omega
  · simp [mon2]

private lemma monomial_mon2 {K : Type} [Field K] (m j : ℕ) :
    MvPolynomial.monomial (mon2 m j) (1 : K) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - j) * MvPolynomial.X 1 ^ j := by
  rw [mon2, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [Finsupp.prod_single_index]

private lemma coeff_mon2_X0_pow {K : Type} [Field K] (m : ℕ) (c : K) :
    (c • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m).coeff (mon2 m 0) = c := by
  rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m = MvPolynomial.monomial (mon2 m 0) 1 by
    rw [monomial_mon2]; simp, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos rfl,
    smul_eq_mul, mul_one]

private lemma hom_coeff_eq {K : Type} [Field K] {m : ℕ} {P : MvPolynomial (Fin 2) K}
    (hP : MvPolynomial.IsHomogeneous P m) :
    P = ∑ j ∈ Finset.range (m + 1),
      P.coeff (mon2 m j) • ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - j) * MvPolynomial.X 1 ^ j) := by
  have hdeg : ∀ s ∈ P.support, s 0 + s 1 = m := fun s hs => by
    have := hP (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  have heq : P = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s) := P.as_sum
  conv_lhs => rw [heq]
  have hsub : P.support ⊆ (Finset.range (m + 1)).image (mon2 m) := by
    intro s hs
    have hd := hdeg s hs
    refine Finset.mem_image.mpr ⟨s 1, Finset.mem_range.mpr (by omega), (mon2_eq_of_sum hd).symm⟩
  rw [Finset.sum_subset hsub (fun s _ hs => by
    rw [MvPolynomial.notMem_support_iff.mp hs, MvPolynomial.monomial_zero])]
  rw [Finset.sum_image (fun i hi j hj hij => by
    have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hij
    simpa [mon2] using this)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← monomial_mon2, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private noncomputable def hom_fin_equiv {K : Type} [Field K] (m : ℕ) :
    homDegSub K m ≃ₗ[K] (Fin (m + 1) → K) :=
  { toFun := fun P j => P.val.coeff (mon2 m j.val)
    invFun := fun f => ⟨∑ j : Fin (m + 1),
        f j • ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - j.val) * MvPolynomial.X 1 ^ j.val), by
      refine Finset.sum_induction _ (fun Q => MvPolynomial.IsHomogeneous Q m)
        (fun _ _ ha hb => ha.add hb) (MvPolynomial.isHomogeneous_zero (Fin 2) K m) fun j _ => ?_
      rw [← monomial_mon2, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      exact MvPolynomial.isHomogeneous_monomial (f j) (mon2_deg m j.val (by omega))⟩
    map_add' := fun P Q => by ext j; simp
    map_smul' := fun c P => by ext j; simp
    left_inv := fun P => Subtype.ext <| by
      dsimp only
      rw [Fin.sum_univ_eq_sum_range (fun j => P.val.coeff (mon2 m j) •
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - j) * MvPolynomial.X 1 ^ j)) (m + 1)]
      exact (hom_coeff_eq P.prop).symm
    right_inv := fun f => by
      funext j
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [← monomial_mon2, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
      · intro i _ hij
        rw [← monomial_mon2, MvPolynomial.coeff_monomial, if_neg, mul_zero]
        intro heq
        have := congr_arg (fun g : Fin 2 →₀ ℕ => g 1) heq
        simp [mon2] at this
        exact hij (Fin.ext this)
      · intro h; exact absurd (Finset.mem_univ j) h }

private lemma hom_finrank {K : Type} [Field K] (m : ℕ) :
    Module.finrank K (homDegSub K m) = m + 1 := by
  rw [(hom_fin_equiv (K := K) m).finrank_eq, Module.finrank_fin_fun]

private lemma sl2_vandermonde_extract {K : Type} [Field K] [CharZero K] {V : Type}
    [AddCommGroup V] [Module K V] {W : Submodule K V} (M : ℕ) (v : Fin (M + 1) → V)
    (hmem : ∀ t : K, ∑ k : Fin (M + 1), t ^ k.val • v k ∈ W) :
    ∀ k : Fin (M + 1), v k ∈ W := by
  let t : Fin (M + 1) → K := fun i => (i.val : K)
  have ht_inj : Function.Injective t := fun i j hij =>
    Fin.ext (Nat.cast_injective hij)
  let A : Matrix (Fin (M + 1)) (Fin (M + 1)) K := Matrix.vandermonde t
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i < j := (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr (fun heq => ne_of_lt hij (ht_inj heq.symm))
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  intro k
  have hcomb : ∑ i : Fin (M + 1), (A⁻¹ k i) • (∑ j : Fin (M + 1), t i ^ j.val • v j) = v k := by
    calc ∑ i : Fin (M + 1), (A⁻¹ k i) • (∑ j : Fin (M + 1), t i ^ j.val • v j)
        = ∑ i : Fin (M + 1), ∑ j : Fin (M + 1), (A⁻¹ k i * A i j) • v j :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]; rfl
      _ = ∑ j : Fin (M + 1), (∑ i : Fin (M + 1), A⁻¹ k i * A i j) • v j := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_smul).symm
      _ = ∑ j : Fin (M + 1), ((A⁻¹ * A) k j) • v j := rfl
      _ = ∑ j : Fin (M + 1), (if k = j then (1 : K) else 0) • v j := by
          rw [hinv]; exact Finset.sum_congr rfl fun j _ => by simp [Matrix.one_apply]
      _ = v k := by simp
  rw [← hcomb]
  exact W.sum_mem fun i _ => W.smul_mem _ (hmem (t i))

private lemma veronese_part {K : Type} [Field K] [CharZero K] (d : ℕ) (hd : 1 ≤ d) :
    (∀ P : MvPolynomial (Fin 2) K, P ∈ (veroneseAlgHom K d).range ↔ ∀ s ∈ P.support, d ∣ s 0 + s 1) ∧
    (∀ g : SLn K 2, ∀ P ∈ (veroneseAlgHom K d).range, sl2PolyAlgHom g P ∈ (veroneseAlgHom K d).range) ∧
    iSupIndep (fun n : ℕ => homDegSub K (n * d)) ∧
    (⨆ n : ℕ, homDegSub K (n * d)) = (veroneseAlgHom K d).range.toSubmodule ∧
    (∀ n : ℕ, Module.finrank K (homDegSub K (n * d)) = n * d + 1 ∧
      (Nontrivial (homDegSub K (n * d)) ∧
        ∀ W : Submodule K (homDegSub K (n * d)),
          (∀ g : SLn K 2, ∀ v ∈ W, symRep K (n * d) g v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∀ P : homDegSub K (n * d),
        (∀ t : K, sl2PolyAlgHom ⟨!![1, t; 0, 1], by rw [Matrix.det_fin_two]; simp⟩ P.val = P.val) ↔
        ∃ c : K, P.val = c • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (n * d))) := by
  have hchar : ∀ P : MvPolynomial (Fin 2) K,
      P ∈ (veroneseAlgHom K d).range ↔ ∀ s ∈ P.support, d ∣ s 0 + s 1 := by
    intro P; constructor
    · rintro ⟨Q, rfl⟩
      rw [Q.as_sum, map_sum]
      intro s hs
      have hterm : ∀ t ∈ Q.support, ∀ r ∈ (veroneseAlgHom K d (MvPolynomial.monomial t (Q.coeff t))).support,
          d ∣ r 0 + r 1 := by
        intro t _ r hr
        have hhom : MvPolynomial.IsHomogeneous
            (veroneseAlgHom K d (MvPolynomial.monomial t (Q.coeff t))) ((∑ j : Fin (d + 1), t j) * d) := by
          unfold veroneseAlgHom
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
          have hprod' : ∀ S : Finset (Fin (d + 1)),
              MvPolynomial.IsHomogeneous
                (∏ j ∈ S, (veroneseAlgHom K d (MvPolynomial.X j)) ^ t j)
                (∑ j ∈ S, t j * d) := by
            intro S; classical
            induction S using Finset.induction_on with
            | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 2) K
            | insert a S ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha]
              have ha_hom : MvPolynomial.IsHomogeneous (veroneseAlgHom K d (MvPolynomial.X a)) d := by
                simp only [veroneseAlgHom, MvPolynomial.aeval_X]
                rw [← monomial_mon2]
                exact MvPolynomial.isHomogeneous_monomial 1 (mon2_deg d a.val (by omega))
              simpa [mul_comm] using (ha_hom.pow (t a)).mul ih
          have hp := hprod' Finset.univ
          rw [← Finset.sum_mul] at hp
          rw [← MvPolynomial.smul_eq_C_mul]
          intro u hu
          rw [MvPolynomial.coeff_smul] at hu
          have hu' : MvPolynomial.coeff t Q •
              MvPolynomial.coeff u (∏ j : Fin (d + 1), (veroneseAlgHom K d (MvPolynomial.X j)) ^ t j) ≠ 0 := by
            simpa [veroneseAlgHom] using hu
          exact hp (right_ne_zero_of_smul hu')
        have hdeg := hhom (MvPolynomial.mem_support_iff.mp hr)
        refine ⟨∑ j : Fin (d + 1), t j, ?_⟩
        have hdeg' : r 0 + r 1 = (∑ j : Fin (d + 1), t j) * d := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hdeg
        rw [hdeg', mul_comm]
      have hsup := MvPolynomial.support_sum (f := fun t => veroneseAlgHom K d (MvPolynomial.monomial t (Q.coeff t))) hs
      obtain ⟨t, ht, hrt⟩ := Finset.mem_biUnion.mp hsup
      exact hterm t ht s hrt
    · intro hdiv
      rw [P.as_sum]
      refine Subalgebra.sum_mem _ fun s hs => ?_
      obtain ⟨n, hn⟩ := hdiv s hs
      have hsum : s 0 + s 1 = n * d := by rw [hn, mul_comm]
      have hmon : ∀ (m : ℕ) (a b : ℕ), a + b = m * d →
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ a * MvPolynomial.X 1 ^ b ∈
            (veroneseAlgHom K d).range := by
        intro m; induction m with
        | zero =>
          intro a b hab
          have ha : a = 0 := by omega
          have hb : b = 0 := by omega
          subst ha; subst hb; simp
        | succ m ih =>
          intro a b hab
          have hab' : a + b = d + m * d := by linarith
          let j : ℕ := min b d
          have hj_le : j ≤ d := min_le_right b d
          have hdj_le : d - j ≤ a := by omega
          have hj_b : j ≤ b := min_le_left b d
          have hsplit : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ a * MvPolynomial.X 1 ^ b =
              (MvPolynomial.X 0 ^ (d - j) * MvPolynomial.X 1 ^ j) *
              (MvPolynomial.X 0 ^ (a - (d - j)) * MvPolynomial.X 1 ^ (b - j)) := by
            rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
            congr 2 <;> omega
          rw [hsplit]
          refine Subalgebra.mul_mem _ ⟨MvPolynomial.X ⟨j, by omega⟩, by simp [veroneseAlgHom]⟩ ?_
          exact ih _ _ (by omega)
      have heq : MvPolynomial.monomial s (P.coeff s) =
          MvPolynomial.C (P.coeff s) * ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ s 0 * MvPolynomial.X 1 ^ s 1) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      rw [heq]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hmon n (s 0) (s 1) hsum)
  have hinv : ∀ g : SLn K 2, ∀ P ∈ (veroneseAlgHom K d).range,
      sl2PolyAlgHom g P ∈ (veroneseAlgHom K d).range := by
    intro g P hP
    rw [hchar] at hP ⊢
    rw [P.as_sum, map_sum]
    intro r hr
    obtain ⟨s, hs, hrs⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hr)
    obtain ⟨n, hn⟩ := hP s hs
    have hhom : MvPolynomial.IsHomogeneous (MvPolynomial.monomial s (P.coeff s)) (n * d) :=
      MvPolynomial.isHomogeneous_monomial (P.coeff s) (by rw [deg_eq_sum, hn, mul_comm])
    have hsl : MvPolynomial.IsHomogeneous (sl2PolyAlgHom g (MvPolynomial.monomial s (P.coeff s))) (n * d) :=
      (symRep K (n * d) g ⟨MvPolynomial.monomial s (P.coeff s), hhom⟩).prop
    exact ⟨n, by rw [isHom_deg_sum hsl (MvPolynomial.mem_support_iff.mp hrs), mul_comm]⟩
  have hindep : iSupIndep (fun n : ℕ => homDegSub K (n * d)) := by
    rw [iSupIndep_def]
    intro n
    rw [Submodule.disjoint_def]
    intro P hPn hPother
    have hzero : ∀ Q ∈ ⨆ (m : ℕ) (_ : m ≠ n), homDegSub K (m * d),
        ∀ s ∈ Q.support, s 0 + s 1 ≠ n * d := by
      intro Q hQ
      refine Submodule.iSup_induction' (fun m => ⨆ (_ : m ≠ n), homDegSub K (m * d)) ?_ ?_ ?_ hQ
      · intro m R hR
        refine Submodule.iSup_induction' (fun (_ : m ≠ n) => homDegSub K (m * d)) ?_ ?_ ?_ hR
        · intro hmn S hS s hs heq
          have hdeg : s 0 + s 1 = m * d := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
              hS (MvPolynomial.mem_support_iff.mp hs)
          have : m * d = n * d := hdeg.symm.trans heq
          exact hmn (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) this)
        · intro s hs; simp at hs
        · intro A B _ _ hA hB s hs
          rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
          · exact hA s h
          · exact hB s h
      · intro s hs; simp at hs
      · intro A B _ _ hA hB s hs
        rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
        · exact hA s h
        · exact hB s h
    ext s
    by_contra hc
    have hs : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hc
    have hdeg : s 0 + s 1 = n * d := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hPn (MvPolynomial.mem_support_iff.mp hs)
    exact hzero P hPother s hs hdeg
  have hsup : (⨆ n : ℕ, homDegSub K (n * d)) = (veroneseAlgHom K d).range.toSubmodule := by
    apply le_antisymm
    · refine iSup_le fun n P hP => ?_
      change P ∈ (veroneseAlgHom K d).range
      rw [hchar]; intro s hs
      have hdeg : s 0 + s 1 = n * d := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
          hP (MvPolynomial.mem_support_iff.mp hs)
      exact ⟨n, by rw [hdeg, mul_comm]⟩
    · intro P hP
      change P ∈ (veroneseAlgHom K d).range at hP
      rw [hchar] at hP
      rw [P.as_sum]
      refine Submodule.sum_mem _ fun s hs => ?_
      obtain ⟨n, hn⟩ := hP s hs
      have hhom : MvPolynomial.monomial s (P.coeff s) ∈ homDegSub K (n * d) :=
        MvPolynomial.isHomogeneous_monomial (P.coeff s) (by rw [deg_eq_sum, hn, mul_comm])
      exact Submodule.mem_iSup_of_mem n hhom
  have hrep : ∀ n : ℕ, Module.finrank K (homDegSub K (n * d)) = n * d + 1 ∧
      (Nontrivial (homDegSub K (n * d)) ∧
        ∀ W : Submodule K (homDegSub K (n * d)),
          (∀ g : SLn K 2, ∀ v ∈ W, symRep K (n * d) g v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∀ P : homDegSub K (n * d),
        (∀ t : K, sl2PolyAlgHom ⟨!![1, t; 0, 1], by rw [Matrix.det_fin_two]; simp⟩ P.val = P.val) ↔
        ∃ c : K, P.val = c • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (n * d)) := by
    intro n
    set M := n * d
    have hdim : Module.finrank K (homDegSub K M) = M + 1 := hom_finrank M
    let unip (t : K) : SLn K 2 := ⟨!![1, t; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
    let weyl : SLn K 2 := ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two]; simp⟩
    have hunip_act : ∀ (t : K) (P : homDegSub K M),
        sl2PolyAlgHom (unip t) P.val =
          ∑ k ∈ Finset.range (M + 1), t ^ k •
            (∑ j ∈ Finset.range (M + 1),
              if k ≤ j then (P.val.coeff (mon2 M j) * (j.choose k : K)) •
                ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (M - (j - k)) * MvPolynomial.X 1 ^ (j - k))
              else 0) := by
      intro t P
      conv_lhs => rw [hom_coeff_eq P.prop]
      rw [map_sum]
      have hterm : ∀ j ∈ Finset.range (M + 1),
          sl2PolyAlgHom (unip t) (P.val.coeff (mon2 M j) •
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (M - j) * MvPolynomial.X 1 ^ j)) =
          ∑ k ∈ Finset.range (M + 1), t ^ k •
            (if k ≤ j then (P.val.coeff (mon2 M j) * (j.choose k : K)) •
              ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (M - (j - k)) * MvPolynomial.X 1 ^ (j - k))
            else 0) := by
        intro j hj
        have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [map_smul, map_mul, map_pow, map_pow]
        have hx0 : sl2PolyAlgHom (unip t) (MvPolynomial.X 0) = MvPolynomial.X 0 := by
          simp [sl2PolyAlgHom, unip]
        have hx1 : sl2PolyAlgHom (unip t) (MvPolynomial.X 1) =
            t • MvPolynomial.X 0 + MvPolynomial.X 1 := by
          simp [sl2PolyAlgHom, unip]
        rw [hx0, hx1, add_pow]
        rw [Finset.mul_sum, Finset.smul_sum]
        symm
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjM)) (fun k _ hk => by
          have : ¬ k ≤ j := by simp [Finset.mem_range] at hk; omega
          simp [this])]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [if_pos hkj, smul_pow, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
          MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
        simp only [map_mul, map_pow]
        have hexp : M - j + k = M - (j - k) := by omega
        calc MvPolynomial.C t ^ k *
              (MvPolynomial.C (P.val.coeff (mon2 M j)) * MvPolynomial.C (j.choose k : K) *
                (MvPolynomial.X 0 ^ (M - (j - k)) * MvPolynomial.X 1 ^ (j - k)))
            = MvPolynomial.C t ^ k *
              (MvPolynomial.C (P.val.coeff (mon2 M j)) * MvPolynomial.C (j.choose k : K) *
                (MvPolynomial.X 0 ^ (M - j + k) * MvPolynomial.X 1 ^ (j - k))) := by rw [hexp]
          _ = MvPolynomial.C (P.val.coeff (mon2 M j)) *
              (MvPolynomial.X 0 ^ (M - j) *
                (MvPolynomial.X 1 ^ (j - k) * (MvPolynomial.C t ^ k *
                  (MvPolynomial.X 0 ^ k * (j.choose k : MvPolynomial (Fin 2) K))))) := by
                rw [pow_add, ← map_natCast (MvPolynomial.C (σ := Fin 2) (R := K))]; ring
          _ = _ := by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.smul_sum).symm
    have hX0_mem : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ M ∈ homDegSub K M := by
      have : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ M = MvPolynomial.monomial (mon2 M 0) 1 := by
        rw [monomial_mon2]; simp
      rw [this]; exact MvPolynomial.isHomogeneous_monomial 1 (mon2_deg M 0 (by omega))
    have hmon_mem : ∀ j : ℕ, j ≤ M →
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (M - j) * MvPolynomial.X 1 ^ j ∈ homDegSub K M := by
      intro j hj; rw [← monomial_mon2]
      exact MvPolynomial.isHomogeneous_monomial 1 (mon2_deg M j hj)
    have hnt : Nontrivial (homDegSub K M) :=
      ⟨⟨⟨_, hX0_mem⟩, 0, fun heq => by
        have := congr_arg (fun Q : homDegSub K M => Q.val.coeff (mon2 M 0)) heq
        change ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ M).coeff (mon2 M 0) = 0 at this
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ M = MvPolynomial.monomial (mon2 M 0) 1 by
          rw [monomial_mon2]; simp, MvPolynomial.coeff_monomial, if_pos rfl] at this
        exact one_ne_zero this⟩⟩
    have hcoeff_poly : ∀ (P : homDegSub K M) (k : Fin (M + 1)),
        MvPolynomial.IsHomogeneous (∑ j ∈ Finset.range (M + 1),
          if k.val ≤ j then (P.val.coeff (mon2 M j) * (j.choose k.val : K)) •
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (M - (j - k.val)) * MvPolynomial.X 1 ^ (j - k.val))
          else 0) M := fun P k =>
      Finset.sum_induction _ (fun Q => MvPolynomial.IsHomogeneous Q M)
        (fun _ _ ha hb => ha.add hb) (MvPolynomial.isHomogeneous_zero (Fin 2) K M) fun j hj => by
          split_ifs with hkj
          · have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact (homDegSub K M).smul_mem _ (hmon_mem (j - k.val) (by omega))
          · exact MvPolynomial.isHomogeneous_zero (Fin 2) K M
    have hirrep : ∀ W : Submodule K (homDegSub K M),
        (∀ g : SLn K 2, ∀ v ∈ W, symRep K M g v ∈ W) → W = ⊥ ∨ W = ⊤ := by
      intro W hWinv
      classical
      by_cases hW : W = ⊥
      · exact Or.inl hW
      · right
        have hex : ∃ P ∈ W, P ≠ 0 := by
          by_contra hall; push Not at hall
          exact hW (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot K).mpr (hall x hx))
        obtain ⟨P, hPW, hPne⟩ := hex
        let S : Finset ℕ := (Finset.range (M + 1)).filter fun j => P.val.coeff (mon2 M j) ≠ 0
        have hSne : S.Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hPne; apply Subtype.ext
          rw [hom_coeff_eq P.prop]
          refine Finset.sum_eq_zero fun j hj => ?_
          have h0 : P.val.coeff (mon2 M j) = 0 := by
            by_contra hc
            have : j ∈ S := Finset.mem_filter.mpr ⟨hj, hc⟩
            rw [hempty] at this; exact absurd this (Finset.notMem_empty j)
          rw [h0, zero_smul]
        let jmax : ℕ := S.max' hSne
        have hjmax_mem : jmax ∈ S := Finset.max'_mem S hSne
        have hjmax_le : jmax ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjmax_mem).1)
        have hjmax_ne : P.val.coeff (mon2 M jmax) ≠ 0 := (Finset.mem_filter.mp hjmax_mem).2
        let v (k : Fin (M + 1)) : homDegSub K M :=
          ⟨∑ j ∈ Finset.range (M + 1),
            if k.val ≤ j then (P.val.coeff (mon2 M j) * (j.choose k.val : K)) •
              ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (M - (j - k.val)) * MvPolynomial.X 1 ^ (j - k.val))
            else 0, hcoeff_poly P k⟩
        have hv_mem : ∀ k : Fin (M + 1), v k ∈ W := sl2_vandermonde_extract M v fun t => by
          have heq : ∑ k : Fin (M + 1), t ^ k.val • v k = symRep K M (unip t) P := by
            apply Subtype.ext
            rw [AddSubmonoidClass.coe_finsetSum]
            simp only [SetLike.val_smul, v]
            rw [Fin.sum_univ_eq_sum_range (fun k => t ^ k •
              ∑ j ∈ Finset.range (M + 1),
                if k ≤ j then (P.val.coeff (mon2 M j) * (j.choose k : K)) •
                  ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (M - (j - k)) * MvPolynomial.X 1 ^ (j - k))
                else 0) (M + 1)]
            exact (hunip_act t P).symm
          rw [heq]; exact hWinv (unip t) P hPW
        have hX0_W : (⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ M, hX0_mem⟩ : homDegSub K M) ∈ W := by
          have hvk := hv_mem ⟨jmax, by omega⟩
          have hv_eq : v ⟨jmax, by omega⟩ =
              P.val.coeff (mon2 M jmax) • ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ M, hX0_mem⟩ := by
            apply Subtype.ext
            change ∑ j ∈ Finset.range (M + 1), _ = _
            rw [Finset.sum_eq_single jmax]
            · simp
            · intro j hj hjj
              split_ifs with hle
              · have hgt : jmax < j := lt_of_le_of_ne hle (Ne.symm hjj)
                have h0 : P.val.coeff (mon2 M j) = 0 := by
                  by_contra hc
                  exact not_le_of_gt hgt (Finset.le_max' S j (Finset.mem_filter.mpr ⟨hj, hc⟩))
                simp [h0]
              · rfl
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          rw [hv_eq] at hvk
          simpa [hjmax_ne] using W.smul_mem (P.val.coeff (mon2 M jmax))⁻¹ hvk
        have hX1_mem : (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ M ∈ homDegSub K M := by
          simpa using hmon_mem M le_rfl
        have hX1_W : (⟨(MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ M, hX1_mem⟩ : homDegSub K M) ∈ W := by
          have h := hWinv weyl _ hX0_W
          have heq : symRep K M weyl ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ M, hX0_mem⟩ =
              ⟨(MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ M, hX1_mem⟩ := by
            apply Subtype.ext; simp [symRep, sl2PolyAlgHom, weyl]
          rw [heq] at h; exact h
        let w (k : Fin (M + 1)) : homDegSub K M :=
          ⟨(M.choose k.val : K) • ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ k.val * MvPolynomial.X 1 ^ (M - k.val)),
            (homDegSub K M).smul_mem _ (by
              have := hmon_mem (M - k.val) (by omega)
              rwa [show M - (M - k.val) = k.val by omega] at this)⟩
        have hw_mem : ∀ k : Fin (M + 1), w k ∈ W := sl2_vandermonde_extract M w fun t => by
          have heq : ∑ k : Fin (M + 1), t ^ k.val • w k =
              symRep K M (unip t) ⟨(MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ M, hX1_mem⟩ := by
            apply Subtype.ext
            rw [AddSubmonoidClass.coe_finsetSum]
            simp only [SetLike.val_smul, w]
            change _ = sl2PolyAlgHom (unip t) (MvPolynomial.X 1 ^ M)
            rw [map_pow, show sl2PolyAlgHom (unip t) (MvPolynomial.X 1) =
              t • MvPolynomial.X 0 + MvPolynomial.X 1 by simp [sl2PolyAlgHom, unip],
              add_pow, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_pow, smul_smul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
            simp only [map_mul, map_pow, map_natCast]; ring
          rw [heq]; exact hWinv (unip t) _ hX1_W
        rw [Submodule.eq_top_iff']; intro Q
        have hQ : Q = ∑ j : Fin (M + 1), Q.val.coeff (mon2 M j.val) •
            ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (M - j.val) * MvPolynomial.X 1 ^ j.val,
              hmon_mem j.val (by omega)⟩ := by
          apply Subtype.ext
          rw [AddSubmonoidClass.coe_finsetSum]
          simp only [SetLike.val_smul]
          rw [Fin.sum_univ_eq_sum_range (fun j => Q.val.coeff (mon2 M j) •
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (M - j) * MvPolynomial.X 1 ^ j)) (M + 1)]
          exact hom_coeff_eq Q.prop
        rw [hQ]
        refine W.sum_mem fun j _ => W.smul_mem _ ?_
        have hch_ne : (M.choose (M - j.val) : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hwk := W.smul_mem (M.choose (M - j.val) : K)⁻¹ (hw_mem ⟨M - j.val, by omega⟩)
        have heq : (M.choose (M - j.val) : K)⁻¹ • w ⟨M - j.val, by omega⟩ =
            ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (M - j.val) * MvPolynomial.X 1 ^ j.val,
              hmon_mem j.val (by omega)⟩ := by
          apply Subtype.ext
          change (M.choose (M - j.val) : K)⁻¹ • ((M.choose (M - j.val) : K) • _) = _
          rw [smul_smul, inv_mul_cancel₀ hch_ne, one_smul, show M - (M - j.val) = j.val by omega]
        rw [heq] at hwk; exact hwk
    have hhwv : ∀ P : homDegSub K M,
        (∀ t : K, sl2PolyAlgHom (unip t) P.val = P.val) ↔
        ∃ c : K, P.val = c • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ M := by
      intro P; constructor
      · intro hfix
        let v (k : Fin (M + 1)) : homDegSub K M :=
          ⟨∑ j ∈ Finset.range (M + 1),
            if k.val ≤ j then (P.val.coeff (mon2 M j) * (j.choose k.val : K)) •
              ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (M - (j - k.val)) * MvPolynomial.X 1 ^ (j - k.val))
            else 0, hcoeff_poly P k⟩
        have hv_eq : ∀ k : Fin (M + 1), k.val ≠ 0 → v k = 0 := by
          have hall : ∀ k : Fin (M + 1), v k = if k.val = 0 then P else 0 := by
            let t : Fin (M + 1) → K := fun i => (i.val : K)
            have ht_inj : Function.Injective t := fun i j hij => Fin.ext (Nat.cast_injective hij)
            let A : Matrix (Fin (M + 1)) (Fin (M + 1)) K := Matrix.vandermonde t
            have hdet : IsUnit A.det := by
              rw [isUnit_iff_ne_zero, Matrix.det_vandermonde]
              refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
                sub_ne_zero.mpr (fun heq => ne_of_lt (Finset.mem_Ioi.mp hj) (ht_inj heq.symm))
            let δ (k : Fin (M + 1)) : homDegSub K M := v k - (if k.val = 0 then P else 0)
            have hsum0 : ∀ i : Fin (M + 1), ∑ k : Fin (M + 1), A i k • δ k = 0 := by
              intro i
              have h1 : ∑ k : Fin (M + 1), A i k • v k = P := by
                apply Subtype.ext
                rw [AddSubmonoidClass.coe_finsetSum]
                simp only [SetLike.val_smul, A, Matrix.vandermonde_apply, t, v]
                rw [Fin.sum_univ_eq_sum_range (fun k => (i.val : K) ^ k •
                  ∑ j ∈ Finset.range (M + 1),
                    if k ≤ j then (P.val.coeff (mon2 M j) * (j.choose k : K)) •
                      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (M - (j - k)) * MvPolynomial.X 1 ^ (j - k))
                    else 0) (M + 1)]
                exact (hunip_act (t i) P).symm.trans (hfix (t i))
              have h2 : ∑ k : Fin (M + 1), A i k • (if k.val = 0 then P else 0) = P := by
                rw [Finset.sum_eq_single ⟨0, by omega⟩]
                · simp [A]
                · intro k _ hk; rw [if_neg (fun h => hk (Fin.ext h)), smul_zero]
                · intro h; exact absurd (Finset.mem_univ _) h
              simp only [δ, smul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
            have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
            intro k
            have h0 : δ k = 0 := by
              calc δ k = ∑ j : Fin (M + 1), ((A⁻¹ * A) k j) • δ j := by
                      rw [hinv]; simp [Matrix.one_apply]
                _ = ∑ i : Fin (M + 1), A⁻¹ k i • (∑ j : Fin (M + 1), A i j • δ j) := by
                      simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
                      rw [Finset.sum_comm]
                _ = 0 := by simp [hsum0]
            exact sub_eq_zero.mp h0
          intro k hk; simpa [hk] using hall k
        have hc0 : ∀ j : ℕ, 1 ≤ j → j ≤ M → P.val.coeff (mon2 M j) = 0 := by
          intro j hj1 hjM
          classical
          by_contra hc
          let S : Finset ℕ := (Finset.range (M + 1)).filter fun r => P.val.coeff (mon2 M r) ≠ 0
          have hSne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩⟩
          let jm := S.max' hSne
          have hjm_ge : 1 ≤ jm := le_trans hj1 (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩))
          have hjm_le : jm ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hSne)).1)
          have hjm_ne : P.val.coeff (mon2 M jm) ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
          have hv0 := congr_arg Subtype.val (hv_eq ⟨jm, Nat.lt_succ_of_le hjm_le⟩ (by dsimp only; omega))
          have hval : (v ⟨jm, Nat.lt_succ_of_le hjm_le⟩).val =
              P.val.coeff (mon2 M jm) • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ M := by
            change ∑ r ∈ Finset.range (M + 1), _ = _
            rw [Finset.sum_eq_single jm]
            · simp
            · intro r hr hrj
              split_ifs with hle
              · have hgt : jm < r := lt_of_le_of_ne hle (Ne.symm hrj)
                have h0 : P.val.coeff (mon2 M r) = 0 := by
                  by_contra hrc; exact not_le_of_gt hgt (Finset.le_max' S r (Finset.mem_filter.mpr ⟨hr, hrc⟩))
                simp [h0]
              · rfl
            · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm_le)) h
          rw [hval] at hv0
          have hcf := congr_arg (fun Q : MvPolynomial (Fin 2) K => Q.coeff (mon2 M 0)) hv0
          rw [coeff_mon2_X0_pow, ZeroMemClass.coe_zero, MvPolynomial.coeff_zero] at hcf
          exact hjm_ne hcf
        refine ⟨P.val.coeff (mon2 M 0), ?_⟩
        rw [hom_coeff_eq P.prop, Finset.sum_eq_single 0]
        · rw [Nat.sub_zero, pow_zero, mul_one, coeff_mon2_X0_pow]
        · intro j hj hj0
          rw [hc0 j (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), zero_smul]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rintro ⟨c, hc⟩ t
        rw [hc, map_smul, map_pow]
        simp [sl2PolyAlgHom, unip]
    exact ⟨hdim, ⟨hnt, hirrep⟩, hhwv⟩
  exact ⟨hchar, hinv, hindep, hsup, hrep⟩

private lemma pderiv_mon2 {K : Type} [Field K] (m j : ℕ) (hm : j ≤ m) :
    MvPolynomial.pderiv 0 ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - j) * MvPolynomial.X 1 ^ j) =
      ((m - j : ℕ) : K) • ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - j - 1) * MvPolynomial.X 1 ^ j) ∧
    MvPolynomial.pderiv 1 ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - j) * MvPolynomial.X 1 ^ j) =
      (j : K) • ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - j) * MvPolynomial.X 1 ^ (j - 1)) := by
  constructor
  · rw [Derivation.leibniz, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp [MvPolynomial.smul_eq_C_mul]; ring
  · rw [Derivation.leibniz, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp [MvPolynomial.smul_eq_C_mul]; ring

private lemma sl21_relations {K : Type} [Field K] :
    (sl21E02.comp sl21E20 + sl21E20.comp sl21E02 = (sl21H1 : SuperPoly K →ₗ[K] SuperPoly K) + sl21H2) ∧
    (sl21E12.comp sl21E21 + sl21E21.comp sl21E12 = (sl21H2 : SuperPoly K →ₗ[K] SuperPoly K)) ∧
    (sl21E02.comp sl21E21 + sl21E21.comp sl21E02 = (sl21E01 : SuperPoly K →ₗ[K] SuperPoly K)) ∧
    (sl21E12.comp sl21E20 + sl21E20.comp sl21E12 = (sl21E10 : SuperPoly K →ₗ[K] SuperPoly K)) ∧
    (sl21E01.comp sl21E10 - sl21E10.comp sl21E01 = (sl21H1 : SuperPoly K →ₗ[K] SuperPoly K)) ∧
    (sl21H1.comp sl21E01 - sl21E01.comp sl21H1 = (2 : K) • (sl21E01 : SuperPoly K →ₗ[K] SuperPoly K)) ∧
    (sl21H1.comp sl21E10 - sl21E10.comp sl21H1 = (-2 : K) • (sl21E10 : SuperPoly K →ₗ[K] SuperPoly K)) ∧
    (sl21E02 : SuperPoly K →ₗ[K] SuperPoly K).comp sl21E02 = 0 ∧
    (sl21E02 : SuperPoly K →ₗ[K] SuperPoly K).comp sl21E12 + sl21E12.comp sl21E02 = 0 ∧
    (sl21E20 : SuperPoly K →ₗ[K] SuperPoly K).comp sl21E20 = 0 ∧
    (sl21E20 : SuperPoly K →ₗ[K] SuperPoly K).comp sl21E21 + sl21E21.comp sl21E20 = 0 := by
  have hcomm : ∀ (P : MvPolynomial (Fin 2) K),
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 P) =
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 P) := by
    intro P; induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      fin_cases i <;>
        simp [Derivation.leibniz, MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
          MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), hp] <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply LinearMap.ext; rintro ⟨P, Q⟩; apply Prod.ext <;>
      simp [sl21E01, sl21E10, sl21H1, sl21H2, sl21E02, sl21E12, sl21E20, sl21E21,
        Derivation.leibniz, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        hcomm, two_smul, MvPolynomial.smul_eq_C_mul] <;> ring)

private lemma super_part {K : Type} [Field K] [CharZero K] (d : ℕ) (hd : 1 ≤ d) :
    (∀ T ∈ ({sl21E01, sl21E10, sl21H1, sl21H2, sl21E02, sl21E12, sl21E20, sl21E21} :
        Set (SuperPoly K →ₗ[K] SuperPoly K)),
      (∀ m : ℕ, ∀ v ∈ superSymSub K m, T v ∈ superSymSub K m) ∧
      (∀ v ∈ superVeronese K d, T v ∈ superVeronese K d)) ∧
    iSupIndep (fun n : ℕ => superSymSub K (n * d)) ∧
    (⨆ n : ℕ, superSymSub K (n * d)) = superVeronese K d ∧
    (∀ m : ℕ, Module.finrank K (superSymSub K m) = (if m = 0 then 1 else 2 * m + 1) ∧
      (Nontrivial (superSymSub K m) ∧
        ∀ W : Submodule K (superSymSub K m),
          (∀ T ∈ ({sl21E01, sl21E10, sl21H1, sl21H2, sl21E02, sl21E12, sl21E20, sl21E21} :
              Set (SuperPoly K →ₗ[K] SuperPoly K)),
            ∀ v ∈ W, T v.val ∈ W.map (superSymSub K m).subtype) →
          W = ⊥ ∨ W = ⊤) ∧
      (∀ v : superSymSub K m,
        (sl21E01 v.val = 0 ∧ sl21E02 v.val = 0 ∧ sl21E12 v.val = 0) ↔
        ∃ c : K, v.val = (c • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m, 0))) := by
  have hpderiv_deg : ∀ (i : Fin 2) (m : ℕ) (P : MvPolynomial (Fin 2) K),
      MvPolynomial.IsHomogeneous P m →
      (if m = 0 then MvPolynomial.pderiv i P = 0 else MvPolynomial.IsHomogeneous (MvPolynomial.pderiv i P) (m - 1)) := by
    intro i m P hP
    rw [hom_coeff_eq hP, map_sum]
    split_ifs with hm
    · subst hm; simp
    · refine Finset.sum_induction _ (fun Q => MvPolynomial.IsHomogeneous Q (m - 1))
        (fun _ _ ha hb => ha.add hb) (MvPolynomial.isHomogeneous_zero (Fin 2) K (m - 1)) fun j hj => ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Derivation.map_smul]
      have hd0 := pderiv_mon2 (K := K) m j hj_le
      fin_cases i
      · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hd0.1]
        by_cases hjm : j = m
        · subst hjm; simp; exact MvPolynomial.isHomogeneous_zero (Fin 2) K (j - 1)
        · have : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - j - 1) * MvPolynomial.X 1 ^ j =
              MvPolynomial.monomial (mon2 (m - 1) j) 1 := by
            rw [monomial_mon2]; congr 2; omega
          rw [this, smul_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          exact MvPolynomial.isHomogeneous_monomial _ (mon2_deg (m - 1) j (by omega))
      · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hd0.2]
        by_cases hj0 : j = 0
        · subst hj0; simp; exact MvPolynomial.isHomogeneous_zero (Fin 2) K (m - 1)
        · have : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - j) * MvPolynomial.X 1 ^ (j - 1) =
              MvPolynomial.monomial (mon2 (m - 1) (j - 1)) 1 := by
            rw [monomial_mon2]; congr 2; omega
          rw [this, smul_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          exact MvPolynomial.isHomogeneous_monomial _ (mon2_deg (m - 1) (j - 1) (by omega))
  have hmulX_deg : ∀ (i : Fin 2) (m : ℕ) (P : MvPolynomial (Fin 2) K),
      MvPolynomial.IsHomogeneous P m → MvPolynomial.IsHomogeneous (MvPolynomial.X i * P) (m + 1) := by
    intro i m P hP
    have hx := MvPolynomial.isHomogeneous_X K i
    have := hx.mul hP
    rwa [add_comm] at this
  have hXpd_deg : ∀ (i j : Fin 2) (m : ℕ) (P : MvPolynomial (Fin 2) K),
      MvPolynomial.IsHomogeneous P m →
      MvPolynomial.IsHomogeneous (MvPolynomial.X i * MvPolynomial.pderiv j P) m := by
    intro i j m P hP
    have h := hpderiv_deg j m P hP
    split_ifs at h with hm
    · subst hm; rw [h, mul_zero]; exact MvPolynomial.isHomogeneous_zero (Fin 2) K 0
    · have := hmulX_deg i (m - 1) _ h
      rwa [Nat.sub_add_cancel (by omega)] at this
  have hpres_sym : ∀ T ∈ ({sl21E01, sl21E10, sl21H1, sl21H2, sl21E02, sl21E12, sl21E20, sl21E21} :
        Set (SuperPoly K →ₗ[K] SuperPoly K)),
      ∀ m : ℕ, ∀ v ∈ superSymSub K m, T v ∈ superSymSub K m := by
    intro T hT m ⟨P, Q⟩ ⟨hP, hQ⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨hXpd_deg 0 1 m P hP, ?_⟩
      split_ifs at hQ ⊢ with hm
      · dsimp only at hQ; change (MvPolynomial.X 0 * MvPolynomial.pderiv 1 Q) = 0; rw [hQ]; simp
      · exact hXpd_deg 0 1 (m - 1) Q hQ
    · refine ⟨hXpd_deg 1 0 m P hP, ?_⟩
      split_ifs at hQ ⊢ with hm
      · dsimp only at hQ; change (MvPolynomial.X 1 * MvPolynomial.pderiv 0 Q) = 0; rw [hQ]; simp
      · exact hXpd_deg 1 0 (m - 1) Q hQ
    · refine ⟨(hXpd_deg 0 0 m P hP).sub (hXpd_deg 1 1 m P hP), ?_⟩
      split_ifs at hQ ⊢ with hm
      · dsimp only at hQ; change (MvPolynomial.X 0 * MvPolynomial.pderiv 0 Q - MvPolynomial.X 1 * MvPolynomial.pderiv 1 Q) = 0; rw [hQ]; simp
      · exact (hXpd_deg 0 0 (m - 1) Q hQ).sub (hXpd_deg 1 1 (m - 1) Q hQ)
    · refine ⟨hXpd_deg 1 1 m P hP, ?_⟩
      split_ifs at hQ ⊢ with hm
      · dsimp only at hQ; change (MvPolynomial.X 1 * MvPolynomial.pderiv 1 Q + Q) = 0; rw [hQ]; simp
      · exact (hXpd_deg 1 1 (m - 1) Q hQ).add hQ
    · refine ⟨?_, by split_ifs <;> simp [sl21E02, MvPolynomial.isHomogeneous_zero]⟩
      split_ifs at hQ with hm
      · dsimp only at hQ; change MvPolynomial.IsHomogeneous (MvPolynomial.X 0 * Q) m
        rw [hQ, mul_zero]; exact MvPolynomial.isHomogeneous_zero (Fin 2) K m
      · have := hmulX_deg 0 (m - 1) Q hQ; rwa [Nat.sub_add_cancel (by omega)] at this
    · refine ⟨?_, by split_ifs <;> simp [sl21E12, MvPolynomial.isHomogeneous_zero]⟩
      split_ifs at hQ with hm
      · dsimp only at hQ; change MvPolynomial.IsHomogeneous (MvPolynomial.X 1 * Q) m
        rw [hQ, mul_zero]; exact MvPolynomial.isHomogeneous_zero (Fin 2) K m
      · have := hmulX_deg 1 (m - 1) Q hQ; rwa [Nat.sub_add_cancel (by omega)] at this
    · exact ⟨MvPolynomial.isHomogeneous_zero (Fin 2) K m, hpderiv_deg 0 m P hP⟩
    · exact ⟨MvPolynomial.isHomogeneous_zero (Fin 2) K m, hpderiv_deg 1 m P hP⟩
  have hsup : (⨆ n : ℕ, superSymSub K (n * d)) = superVeronese K d := by
    apply le_antisymm
    · refine iSup_le fun n ⟨P, Q⟩ ⟨hP, hQ⟩ => ⟨?_, ?_⟩
      · intro s hs; exact ⟨n, by
          rw [isHom_deg_sum hP (MvPolynomial.mem_support_iff.mp hs), mul_comm]⟩
      · intro s hs
        split_ifs at hQ with hm
        · rw [hQ] at hs; simp at hs
        · refine ⟨n, ?_⟩
          have hdeg : s 0 + s 1 = n * d - 1 := isHom_deg_sum hQ (MvPolynomial.mem_support_iff.mp hs)
          have hnd_pos : 1 ≤ n * d := Nat.pos_of_ne_zero hm
          rw [hdeg, Nat.sub_add_cancel hnd_pos, mul_comm]
    · rintro ⟨P, Q⟩ ⟨hP, hQ⟩
      have hPmem : (P, (0 : MvPolynomial (Fin 2) K)) ∈ ⨆ n : ℕ, superSymSub K (n * d) := by
        rw [show (P, (0 : MvPolynomial (Fin 2) K)) = ∑ s ∈ P.support, (MvPolynomial.monomial s (P.coeff s), 0) by
          apply Prod.ext
          · rw [Prod.fst_sum]; exact P.as_sum
          · rw [Prod.snd_sum]; simp]
        refine Submodule.sum_mem _ fun s hs => ?_
        obtain ⟨n, hn⟩ := hP s hs
        refine Submodule.mem_iSup_of_mem n ⟨MvPolynomial.isHomogeneous_monomial _ (by
          rw [deg_eq_sum, hn, mul_comm]), ?_⟩
        split_ifs; rfl; exact MvPolynomial.isHomogeneous_zero (Fin 2) K _
      have hQmem : ((0 : MvPolynomial (Fin 2) K), Q) ∈ ⨆ n : ℕ, superSymSub K (n * d) := by
        rw [show ((0 : MvPolynomial (Fin 2) K), Q) = ∑ s ∈ Q.support, (0, MvPolynomial.monomial s (Q.coeff s)) by
          apply Prod.ext
          · rw [Prod.fst_sum]; simp
          · rw [Prod.snd_sum]; exact Q.as_sum]
        refine Submodule.sum_mem _ fun s hs => ?_
        obtain ⟨n, hn⟩ := hQ s hs
        have hn1 : 1 ≤ n := by by_contra h0; simp [show n = 0 by omega] at hn
        have hnd1 : 1 ≤ n * d := Nat.mul_pos hn1 hd
        refine Submodule.mem_iSup_of_mem n ⟨MvPolynomial.isHomogeneous_zero (Fin 2) K _, ?_⟩
        split_ifs with hm
        · omega
        · exact MvPolynomial.isHomogeneous_monomial _ (by rw [deg_eq_sum]; have : n * d = d * n := mul_comm n d; omega)
      have heq : (P, Q) = (P, 0) + (0, Q) := by apply Prod.ext <;> simp
      rw [heq]; exact Submodule.add_mem _ hPmem hQmem
  have hpres_ver : ∀ T ∈ ({sl21E01, sl21E10, sl21H1, sl21H2, sl21E02, sl21E12, sl21E20, sl21E21} :
        Set (SuperPoly K →ₗ[K] SuperPoly K)),
      ∀ v ∈ superVeronese K d, T v ∈ superVeronese K d := by
    intro T hT v hv
    rw [← hsup] at hv ⊢
    refine Submodule.iSup_induction' (fun n => superSymSub K (n * d)) ?_ ?_ ?_ hv
    · intro n w hw; exact Submodule.mem_iSup_of_mem n (hpres_sym T hT (n * d) w hw)
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  have hindep : iSupIndep (fun n : ℕ => superSymSub K (n * d)) := by
    rw [iSupIndep_def]; intro n; rw [Submodule.disjoint_def]
    rintro ⟨P, Q⟩ ⟨hP, hQ⟩ hother
    have hkill : ∀ v ∈ ⨆ (m : ℕ) (_ : m ≠ n), superSymSub K (m * d),
        (∀ s ∈ v.1.support, s 0 + s 1 ≠ n * d) ∧ (∀ s ∈ v.2.support, s 0 + s 1 + 1 ≠ n * d) := by
      intro v hv
      refine Submodule.iSup_induction' (fun m => ⨆ (_ : m ≠ n), superSymSub K (m * d)) ?_ ?_ ?_ hv
      · intro m w hw
        refine Submodule.iSup_induction' (fun (_ : m ≠ n) => superSymSub K (m * d)) ?_ ?_ ?_ hw
        · intro hmn ⟨A, B⟩ ⟨hA, hB⟩
          refine ⟨fun s hs heq => ?_, fun s hs heq => ?_⟩
          · have : s 0 + s 1 = m * d := isHom_deg_sum hA (MvPolynomial.mem_support_iff.mp hs)
            exact hmn (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (this.symm.trans heq))
          · split_ifs at hB with hm
            · rw [hB] at hs; simp at hs
            · have : s 0 + s 1 = m * d - 1 := isHom_deg_sum hB (MvPolynomial.mem_support_iff.mp hs)
              exact hmn (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega))
        · exact ⟨by simp, by simp⟩
        · intro a b _ _ ha hb
          exact ⟨fun s hs => (Finset.mem_union.mp (MvPolynomial.support_add hs)).elim (ha.1 s) (hb.1 s),
                 fun s hs => (Finset.mem_union.mp (MvPolynomial.support_add hs)).elim (ha.2 s) (hb.2 s)⟩
      · exact ⟨by simp, by simp⟩
      · intro a b _ _ ha hb
        exact ⟨fun s hs => (Finset.mem_union.mp (MvPolynomial.support_add hs)).elim (ha.1 s) (hb.1 s),
               fun s hs => (Finset.mem_union.mp (MvPolynomial.support_add hs)).elim (ha.2 s) (hb.2 s)⟩
    have hk := hkill (P, Q) hother
    apply Prod.ext
    · ext s; by_contra hc
      exact hk.1 s (MvPolynomial.mem_support_iff.mpr hc) (isHom_deg_sum hP hc)
    · split_ifs at hQ with hm
      · exact hQ
      · ext s; by_contra hc
        have : s 0 + s 1 = n * d - 1 := isHom_deg_sum hQ hc
        exact hk.2 s (MvPolynomial.mem_support_iff.mpr hc) (by omega)
  have hsuper_m : ∀ m : ℕ, Module.finrank K (superSymSub K m) = (if m = 0 then 1 else 2 * m + 1) ∧
      (Nontrivial (superSymSub K m) ∧
        ∀ W : Submodule K (superSymSub K m),
          (∀ T ∈ ({sl21E01, sl21E10, sl21H1, sl21H2, sl21E02, sl21E12, sl21E20, sl21E21} :
              Set (SuperPoly K →ₗ[K] SuperPoly K)),
            ∀ v ∈ W, T v.val ∈ W.map (superSymSub K m).subtype) →
          W = ⊥ ∨ W = ⊤) ∧
      (∀ v : superSymSub K m,
        (sl21E01 v.val = 0 ∧ sl21E02 v.val = 0 ∧ sl21E12 v.val = 0) ↔
        ∃ c : K, v.val = (c • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m, 0)) := by
    intro m
    have hX0m : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m, (0 : MvPolynomial (Fin 2) K)) ∈
        superSymSub K m :=
      ⟨by rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m = MvPolynomial.monomial (mon2 m 0) 1 by
            rw [monomial_mon2]; simp]
          exact MvPolynomial.isHomogeneous_monomial 1 (mon2_deg m 0 (by omega)),
       by split_ifs <;> simp [MvPolynomial.isHomogeneous_zero]⟩
    have hnt : Nontrivial (superSymSub K m) :=
      ⟨⟨⟨_, hX0m⟩, 0, fun heq => by
        have := congr_arg (fun v : superSymSub K m => v.val.1.coeff (mon2 m 0)) heq
        dsimp only at this
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m = MvPolynomial.monomial (mon2 m 0) 1 by
          rw [monomial_mon2]; simp, MvPolynomial.coeff_monomial, if_pos rfl] at this
        exact one_ne_zero this⟩⟩
    have he01_kill : ∀ (P : MvPolynomial (Fin 2) K), MvPolynomial.IsHomogeneous P m →
        MvPolynomial.X 0 * MvPolynomial.pderiv 1 P = 0 →
        ∃ c : K, P = c • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m := by
      intro P hP h0
      have hpd : MvPolynomial.pderiv 1 P = 0 :=
        (mul_eq_zero.mp h0).resolve_left (MvPolynomial.X_ne_zero 0)
      rw [hom_coeff_eq hP, map_sum] at hpd
      refine ⟨P.coeff (mon2 m 0), ?_⟩
      rw [hom_coeff_eq hP, Finset.sum_eq_single 0]
      · rw [Nat.sub_zero, pow_zero, mul_one, coeff_mon2_X0_pow]
      · intro j hj hj0
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcf := congr_arg (fun Q : MvPolynomial (Fin 2) K => Q.coeff (mon2 (m - 1) (j - 1))) hpd
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single j] at hcf
        · rw [Derivation.map_smul, (pderiv_mon2 m j hj_le).2, smul_smul,
            show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - j) * MvPolynomial.X 1 ^ (j - 1) =
              MvPolynomial.monomial (mon2 (m - 1) (j - 1)) 1 by rw [monomial_mon2]; congr 2; omega,
            MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.coeff_monomial, if_pos rfl] at hcf
          have hj_ne : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr hj0
          rw [(mul_eq_zero.mp hcf).resolve_right hj_ne, zero_smul]
        · intro r hr hrj
          have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [Derivation.map_smul, (pderiv_mon2 m r hr_le).2, smul_smul]
          by_cases hr0 : r = 0
          · subst hr0; simp
          · rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - r) * MvPolynomial.X 1 ^ (r - 1) =
                MvPolynomial.monomial (mon2 (m - 1) (r - 1)) 1 by rw [monomial_mon2]; congr 2; omega,
              MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.coeff_monomial, if_neg]
            intro heq
            have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq
            simp [mon2] at this; omega
        · intro h; exact absurd hj h
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hhwv : ∀ v : superSymSub K m,
        (sl21E01 v.val = 0 ∧ sl21E02 v.val = 0 ∧ sl21E12 v.val = 0) ↔
        ∃ c : K, v.val = (c • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m, 0) := by
      rintro ⟨⟨P, Q⟩, hP, hQ⟩; constructor
      · rintro ⟨he01, he02, _⟩
        have hQ0 : Q = 0 := by
          have := congr_arg Prod.fst he02
          exact (mul_eq_zero.mp this).resolve_left (MvPolynomial.X_ne_zero 0)
        have hP0 := congr_arg Prod.fst he01
        obtain ⟨c, hc⟩ := he01_kill P hP hP0
        exact ⟨c, Prod.ext hc hQ0⟩
      · rintro ⟨c, hc⟩
        have hPeq : P = c • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m := congr_arg Prod.fst hc
        have hQeq : Q = 0 := congr_arg Prod.snd hc
        subst hPeq; subst hQeq
        refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ rfl, Prod.ext ?_ rfl⟩ <;>
          simp [sl21E01, sl21E02, sl21E12, MvPolynomial.pderiv_pow,
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hdim : Module.finrank K (superSymSub K m) = if m = 0 then 1 else 2 * m + 1 := by
      by_cases hm : m = 0
      · subst hm
        rw [if_pos rfl]
        let e : superSymSub K 0 ≃ₗ[K] homDegSub K 0 :=
          { toFun := fun v => ⟨v.val.1, v.prop.1⟩
            invFun := fun P => ⟨(P.val, 0), P.prop, by simp⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun ⟨⟨P, Q⟩, _, hQ⟩ => Subtype.ext (Prod.ext rfl (by simpa using hQ.symm))
            right_inv := fun _ => rfl }
        rw [e.finrank_eq, hom_finrank 0]
      · rw [if_neg hm]
        let e : superSymSub K m ≃ₗ[K] homDegSub K m × homDegSub K (m - 1) :=
          { toFun := fun v => (⟨v.val.1, v.prop.1⟩, ⟨v.val.2, by
              have := v.prop.2; rw [if_neg hm] at this; exact this⟩)
            invFun := fun pq => ⟨(pq.1.val, pq.2.val), pq.1.prop, by
              rw [if_neg hm]; exact pq.2.prop⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        haveI : Module.Finite K (homDegSub K m) := Module.Finite.equiv (hom_fin_equiv m).symm
        haveI : Module.Finite K (homDegSub K (m - 1)) := Module.Finite.equiv (hom_fin_equiv (m - 1)).symm
        rw [e.finrank_eq, Module.finrank_prod, hom_finrank m, hom_finrank (m - 1)]
        omega
    have hirrep : ∀ W : Submodule K (superSymSub K m),
        (∀ T ∈ ({sl21E01, sl21E10, sl21H1, sl21H2, sl21E02, sl21E12, sl21E20, sl21E21} :
            Set (SuperPoly K →ₗ[K] SuperPoly K)),
          ∀ v ∈ W, T v.val ∈ W.map (superSymSub K m).subtype) →
        W = ⊥ ∨ W = ⊤ := by
      intro W hWinv
      classical
      by_cases hW : W = ⊥
      · exact Or.inl hW
      · right
        have hlift : ∀ (T : SuperPoly K →ₗ[K] SuperPoly K)
              (hT : T ∈ ({sl21E01, sl21E10, sl21H1, sl21H2, sl21E02, sl21E12, sl21E20, sl21E21} :
                Set (SuperPoly K →ₗ[K] SuperPoly K))),
            ∀ v : superSymSub K m, v ∈ W → (⟨T v.val, hpres_sym T hT m v.val v.prop⟩ : superSymSub K m) ∈ W := by
          intro T hT v hv
          obtain ⟨w, hw, heq⟩ := hWinv T hT v hv
          have : w = ⟨T v.val, hpres_sym T hT m v.val v.prop⟩ := Subtype.ext heq
          rwa [← this]
        have hex : ∃ v ∈ W, v ≠ 0 := by
          by_contra hall; push Not at hall
          exact hW (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot K).mpr (hall x hx))
        obtain ⟨⟨⟨P, Q⟩, hP, hQ⟩, hvW, hvne⟩ := hex
        -- Step 1: produce a nonzero purely even element (P', 0) ∈ W
        have heven : ∃ (P' : MvPolynomial (Fin 2) K) (hP' : MvPolynomial.IsHomogeneous P' m), P' ≠ 0 ∧
            (⟨(P', 0), hP', by split_ifs <;> simp [MvPolynomial.isHomogeneous_zero]⟩ : superSymSub K m) ∈ W := by
          by_cases hQ0 : Q = 0
          · subst hQ0
            refine ⟨P, hP, fun h0 => hvne (Subtype.ext (Prod.ext h0 rfl)), hvW⟩
          · have h1 := hlift sl21E02 (by simp) ⟨(P, Q), hP, hQ⟩ hvW
            have hX0Q_ne : MvPolynomial.X 0 * Q ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero 0) hQ0
            have hX0Q_hom : MvPolynomial.IsHomogeneous (MvPolynomial.X 0 * Q) m :=
              (hpres_sym sl21E02 (by simp) m (P, Q) ⟨hP, hQ⟩).1
            exact ⟨MvPolynomial.X 0 * Q, hX0Q_hom, hX0Q_ne, h1⟩
        obtain ⟨P', hP'hom, hP'ne, hP'W⟩ := heven
        -- Step 2: climb via e01 to (X₀^m, 0) ∈ W
        have hclimb : ∀ k : ℕ, ∀ (R : MvPolynomial (Fin 2) K) (hR : MvPolynomial.IsHomogeneous R m),
            R ≠ 0 →
            (∀ j : ℕ, k < j → j ≤ m → R.coeff (mon2 m j) = 0) →
            (⟨(R, 0), hR, by split_ifs <;> simp [MvPolynomial.isHomogeneous_zero]⟩ : superSymSub K m) ∈ W →
            (⟨((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m, 0), hX0m⟩ : superSymSub K m) ∈ W := by
          intro k; induction k with
          | zero =>
            intro R hR hRne hmax hRW
            have hReq : R = R.coeff (mon2 m 0) • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m := by
              rw [hom_coeff_eq hR, Finset.sum_eq_single 0]
              · rw [Nat.sub_zero, pow_zero, mul_one, coeff_mon2_X0_pow]
              · intro j hj hj0; rw [hmax j (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), zero_smul]
              · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
            set c0 : K := R.coeff (mon2 m 0)
            have hcne : c0 ≠ 0 := fun h0 => hRne (by rw [hReq, h0, zero_smul])
            have hs := W.smul_mem c0⁻¹ hRW
            convert hs using 1; apply Subtype.ext; apply Prod.ext
            · change (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m = c0⁻¹ • R
              rw [hReq, smul_smul, inv_mul_cancel₀ hcne, one_smul]
            · simp
          | succ k ih =>
            intro R hR hRne hmax hRW
            by_cases hck : R.coeff (mon2 m (k + 1)) = 0
            · exact ih R hR hRne (fun j hj hjM => by
                by_cases h : j = k + 1; subst h; exact hck; exact hmax j (by omega) hjM) hRW
            · have hk1_le : k + 1 ≤ m := by
                by_contra hgt
                have := isHom_deg_sum hR hck
                simp [mon2] at this; omega
              let R' := MvPolynomial.X 0 * MvPolynomial.pderiv 1 R
              have hR'W : (⟨(R', 0), (hpres_sym sl21E01 (by simp) m (R, 0) ⟨hR, by split_ifs <;> simp [MvPolynomial.isHomogeneous_zero]⟩).1,
                  by split_ifs <;> simp [MvPolynomial.isHomogeneous_zero]⟩ : superSymSub K m) ∈ W := by
                have := hlift sl21E01 (by simp) ⟨(R, 0), hR, by split_ifs <;> simp [MvPolynomial.isHomogeneous_zero]⟩ hRW
                convert this using 1; apply Subtype.ext; apply Prod.ext <;> simp [sl21E01, R']
              have hR'_eq : R' = ∑ j ∈ Finset.range (m + 1),
                  (R.coeff (mon2 m j) * (j : K)) •
                    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - (j - 1)) * MvPolynomial.X 1 ^ (j - 1)) := by
                change MvPolynomial.X 0 * MvPolynomial.pderiv 1 R = _
                conv_lhs => rw [hom_coeff_eq hR]
                rw [map_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j hj => ?_
                have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                rw [Derivation.map_smul, (pderiv_mon2 m j hj_le).2, smul_smul, mul_smul_comm]
                by_cases hj0 : j = 0
                · subst hj0; simp
                · congr 1
                  rw [← mul_assoc, ← pow_succ', show m - j + 1 = m - (j - 1) by omega]
              have hR'_cf : R'.coeff (mon2 m k) = R.coeff (mon2 m (k + 1)) * ((k + 1 : ℕ) : K) := by
                rw [hR'_eq, MvPolynomial.coeff_sum, Finset.sum_eq_single (k + 1)]
                · rw [show m - (k + 1 - 1) = m - k by omega, show k + 1 - 1 = k by omega,
                    ← monomial_mon2, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
                    MvPolynomial.coeff_monomial, if_pos rfl]
                · intro j hj hjk
                  by_cases hj0 : j = 0
                  · subst hj0; simp
                  · rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - (j - 1)) * MvPolynomial.X 1 ^ (j - 1) =
                        MvPolynomial.monomial (mon2 m (j - 1)) 1 by rw [monomial_mon2],
                      MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.coeff_monomial, if_neg]
                    intro heq
                    have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq
                    simp [mon2] at this; omega
                · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
              have hR'ne : R' ≠ 0 := fun h0 => by
                rw [h0, MvPolynomial.coeff_zero] at hR'_cf
                exact mul_ne_zero hck (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) hR'_cf.symm
              have hR'max : ∀ j : ℕ, k < j → j ≤ m → R'.coeff (mon2 m j) = 0 := by
                intro j hjk hjM
                rw [hR'_eq, MvPolynomial.coeff_sum]
                refine Finset.sum_eq_zero fun r hr => ?_
                by_cases hr0 : r = 0
                · subst hr0; simp
                · rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - (r - 1)) * MvPolynomial.X 1 ^ (r - 1) =
                      MvPolynomial.monomial (mon2 m (r - 1)) 1 by rw [monomial_mon2],
                    MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.coeff_monomial]
                  split_ifs with heq
                  · have hreq : r - 1 = j := by
                      have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq
                      simpa [mon2] using this
                    rw [hmax r (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), zero_mul]
                  · rfl
              exact ih R' (hpres_sym sl21E01 (by simp) m (R, 0) ⟨hR, by split_ifs <;> simp [MvPolynomial.isHomogeneous_zero]⟩).1 hR'ne hR'max hR'W
        have hX0_W := hclimb m P' hP'hom hP'ne (fun j hj hjM => absurd hj (not_lt_of_ge hjM)) hP'W
        -- Step 3: descend via e10 to get all even basis elements (X₀^{m-j} X₁^j, 0) ∈ W
        have heven_basis : ∀ j : ℕ, ∀ hj : j ≤ m,
            (⟨((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - j) * MvPolynomial.X 1 ^ j, 0),
              by rw [← monomial_mon2]; exact MvPolynomial.isHomogeneous_monomial 1 (mon2_deg m j hj),
              by split_ifs <;> simp [MvPolynomial.isHomogeneous_zero]⟩ : superSymSub K m) ∈ W := by
          intro j; induction j with
          | zero => intro _; simpa using hX0_W
          | succ j ih =>
            intro hj
            have hstep := hlift sl21E10 (by simp) _ (ih (by omega))
            have hne : ((m - j : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hs := W.smul_mem ((m - j : ℕ) : K)⁻¹ hstep
            convert hs using 1; apply Subtype.ext; apply Prod.ext
            · simp only [sl21E10, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, Prod.smul_fst,
                (pderiv_mon2 m j (by omega)).1, mul_smul_comm, smul_smul, inv_mul_cancel₀ hne, one_smul]
              rw [← mul_assoc, mul_comm (MvPolynomial.X 1 : MvPolynomial (Fin 2) K), mul_assoc, ← pow_succ']
              congr 2 <;> omega
            · simp [sl21E10]
        -- Step 4: if m ≥ 1, apply e20 to (X₀^m, 0) to get (0, X₀^{m-1}) and descend via e10
        rw [Submodule.eq_top_iff']
        rintro ⟨⟨R, S⟩, hR, hS⟩
        have hR_in : (⟨(R, 0), hR, by split_ifs <;> simp [MvPolynomial.isHomogeneous_zero]⟩ : superSymSub K m) ∈ W := by
          have heq : (⟨(R, 0), hR, by split_ifs <;> simp [MvPolynomial.isHomogeneous_zero]⟩ : superSymSub K m) =
              ∑ j : Fin (m + 1), R.coeff (mon2 m j.val) •
                ⟨((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - j.val) * MvPolynomial.X 1 ^ j.val, 0),
                  by rw [← monomial_mon2]; exact MvPolynomial.isHomogeneous_monomial 1 (mon2_deg m j.val (by omega)),
                  by split_ifs <;> simp [MvPolynomial.isHomogeneous_zero]⟩ := by
            apply Subtype.ext; apply Prod.ext
            · rw [AddSubmonoidClass.coe_finsetSum, Prod.fst_sum]
              simp only [SetLike.val_smul, Prod.smul_fst]
              rw [Fin.sum_univ_eq_sum_range (fun j => R.coeff (mon2 m j) •
                ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - j) * MvPolynomial.X 1 ^ j)) (m + 1)]
              exact hom_coeff_eq hR
            · rw [AddSubmonoidClass.coe_finsetSum, Prod.snd_sum]; simp
          rw [heq]
          exact W.sum_mem fun j _ => W.smul_mem _ (heven_basis j.val (by omega))
        by_cases hm : m = 0
        · subst hm; have hS0 : S = 0 := by simpa using hS
          subst hS0; exact hR_in
        · have hodd_0 : (⟨(0, (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - 1)),
              MvPolynomial.isHomogeneous_zero (Fin 2) K m, by
                rw [if_neg hm, show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - 1) =
                  MvPolynomial.monomial (mon2 (m - 1) 0) 1 by rw [monomial_mon2]; simp]
                exact MvPolynomial.isHomogeneous_monomial 1 (mon2_deg (m - 1) 0 (by omega))⟩ :
              superSymSub K m) ∈ W := by
            have hstep := hlift sl21E20 (by simp) _ hX0_W
            have hne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
            have hs := W.smul_mem (m : K)⁻¹ hstep
            convert hs using 1; apply Subtype.ext; apply Prod.ext
            · simp [sl21E20]
            · simp only [sl21E20, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, Prod.smul_snd,
                MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
              rw [MvPolynomial.smul_eq_C_mul, ← map_natCast (MvPolynomial.C (σ := Fin 2) (R := K)),
                ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
          have hodd_basis : ∀ j : ℕ, ∀ hj : j ≤ m - 1,
              (⟨(0, (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - 1 - j) * MvPolynomial.X 1 ^ j),
                MvPolynomial.isHomogeneous_zero (Fin 2) K m, by
                  rw [if_neg hm, ← monomial_mon2]
                  exact MvPolynomial.isHomogeneous_monomial 1 (mon2_deg (m - 1) j hj)⟩ :
                superSymSub K m) ∈ W := by
            intro j; induction j with
            | zero => intro _; simpa using hodd_0
            | succ j ih =>
              intro hj
              have hstep := hlift sl21E10 (by simp) _ (ih (by omega))
              have hne : ((m - 1 - j : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hs := W.smul_mem ((m - 1 - j : ℕ) : K)⁻¹ hstep
              convert hs using 1; apply Subtype.ext; apply Prod.ext
              · simp [sl21E10]
              · simp only [sl21E10, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, Prod.smul_snd,
                  (pderiv_mon2 (m - 1) j (by omega)).1, mul_smul_comm, smul_smul, inv_mul_cancel₀ hne, one_smul]
                rw [← mul_assoc, mul_comm (MvPolynomial.X 1 : MvPolynomial (Fin 2) K), mul_assoc, ← pow_succ']
                congr 2 <;> omega
          have hShom : MvPolynomial.IsHomogeneous S (m - 1) := by simpa [hm] using hS
          have hS_in : (⟨(0, S), MvPolynomial.isHomogeneous_zero (Fin 2) K m, hS⟩ : superSymSub K m) ∈ W := by
            have heq : (⟨(0, S), MvPolynomial.isHomogeneous_zero (Fin 2) K m, hS⟩ : superSymSub K m) =
                ∑ j : Fin (m - 1 + 1), S.coeff (mon2 (m - 1) j.val) •
                  ⟨(0, (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - 1 - j.val) * MvPolynomial.X 1 ^ j.val),
                    MvPolynomial.isHomogeneous_zero (Fin 2) K m, by
                      rw [if_neg hm, ← monomial_mon2]
                      exact MvPolynomial.isHomogeneous_monomial 1 (mon2_deg (m - 1) j.val (by omega))⟩ := by
              apply Subtype.ext; apply Prod.ext
              · rw [AddSubmonoidClass.coe_finsetSum, Prod.fst_sum]; simp
              · rw [AddSubmonoidClass.coe_finsetSum, Prod.snd_sum]
                simp only [SetLike.val_smul, Prod.smul_snd]
                rw [Fin.sum_univ_eq_sum_range (fun j => S.coeff (mon2 (m - 1) j) •
                  ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m - 1 - j) * MvPolynomial.X 1 ^ j)) (m - 1 + 1)]
                exact hom_coeff_eq hShom
            rw [heq]
            exact W.sum_mem fun j _ => W.smul_mem _ (hodd_basis j.val (by omega))
          have hadd : (⟨(R, S), hR, hS⟩ : superSymSub K m) =
              ⟨(R, 0), hR, by split_ifs <;> simp [MvPolynomial.isHomogeneous_zero]⟩ +
              ⟨(0, S), MvPolynomial.isHomogeneous_zero (Fin 2) K m, hS⟩ := by
            apply Subtype.ext; apply Prod.ext <;> simp
          rw [hadd]; exact W.add_mem hR_in hS_in
    exact ⟨hdim, ⟨hnt, hirrep⟩, hhwv⟩
  exact ⟨fun T hT => ⟨hpres_sym T hT, hpres_ver T hT⟩, hindep, hsup, hsuper_m⟩

end OMAMo319903Proof

theorem OMA.solution : type_of% @OMA.S_mo_319903.main := by
  intro K _ _ d hd
  obtain ⟨h1, h2, h3, h4, h5⟩ := OMAMo319903Proof.veronese_part (K := K) d hd
  obtain ⟨s1, s2, s3, s4⟩ := OMAMo319903Proof.super_part (K := K) d hd
  exact ⟨⟨h1, h2, h3, h4, h5⟩, OMAMo319903Proof.sl21_relations, s1, s2, s3, s4⟩
