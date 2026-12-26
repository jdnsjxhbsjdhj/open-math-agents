import OMAStatements.S_mo_353584
import Mathlib

namespace Mo353584Proof

open OMA.S_mo_353584 MvPolynomial
open scoped BigOperators

/-! ### Section 1: Homogeneous polynomials, Euler identities, and `GL₄(ℂ)` transport -/

private abbrev Poly3 : Type := MvPolynomial (Fin 3) ℂ

private lemma pderiv_comm_poly {σ : Type*} [DecidableEq σ] (i j : σ) (F : MvPolynomial σ ℂ) :
    pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext m
    simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply, hij, Ne.symm hij,
      ↓reduceIte, add_zero]
    rw [add_right_comm]
    ring

private lemma homog_sum_eq {σ : Type*} [Fintype σ] {F : MvPolynomial σ ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) {m : σ →₀ ℕ} (hm : coeff m F ≠ 0) :
    (∑ i : σ, m i) = d := by
  have hd := hF hm
  simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at hd
  rw [← hd]
  symm
  refine Finset.sum_subset (Finset.subset_univ m.support) fun i _ hi => ?_
  exact Finsupp.notMem_support_iff.mp hi

private lemma isHomogeneous_neg' {σ : Type*} {F : MvPolynomial σ ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) : (-F).IsHomogeneous d := by
  simpa using hF.C_mul (-1 : ℂ)

private lemma isHomogeneous_sub' {σ : Type*} {F G : MvPolynomial σ ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d) : (F - G).IsHomogeneous d := by
  simpa [sub_eq_add_neg] using hF.add (isHomogeneous_neg' hG)

private lemma isHomogeneous_pderiv {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hd : 1 ≤ d) (i : σ) :
    (pderiv i F).IsHomogeneous (d - 1) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have hne : coeff (m + Finsupp.single i 1) F ≠ 0 := fun h => by simp [h] at hm
  have hsum := hF hne
  simp only [Finsupp.weight_apply] at hsum ⊢
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (by simp)] at hsum
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hsum ⊢
  omega

private lemma euler_first {F : Poly4} {d : ℕ} (hF : F.IsHomogeneous d) (p : Fin 4 → ℂ) :
    (∑ i : Fin 4, eval p (pderiv i F) * p i) = (d : ℂ) * eval p F := by
  have hpoly : (∑ i : Fin 4, pderiv i F * X i) = C (d : ℂ) * F := by
    ext m
    simp only [coeff_sum, coeff_C_mul]
    have hterm : ∀ i : Fin 4, coeff m (pderiv i F * X i) = (m i : ℂ) * coeff m F := by
      intro i
      rw [mul_comm, coeff_X_mul']
      split_ifs with hmi
      · have h1 : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)
        have hsub : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
          ext j
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte]; omega
          · simp [Ne.symm hji]
        have hval_nat : (m - Finsupp.single i 1 : Fin 4 →₀ ℕ) i + 1 = m i := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        have hval : (((m - Finsupp.single i 1 : Fin 4 →₀ ℕ) i : ℂ) + 1) = (m i : ℂ) := by
          exact_mod_cast hval_nat
        rw [coeff_pderiv, hsub, hval]
        ring
      · have h0 : m i = 0 := Finsupp.notMem_support_iff.mp hmi
        simp [h0]
    simp_rw [hterm, ← Finset.sum_mul]
    by_cases hm : coeff m F = 0
    · simp [hm]
    · have hcast : (∑ i : Fin 4, (m i : ℂ)) = (d : ℂ) := by
        exact_mod_cast homog_sum_eq hF hm
      rw [hcast]
  have := congr_arg (eval p) hpoly
  simpa [map_sum, map_mul] using this

private lemma euler_second {F : Poly4} {d : ℕ} (hF : F.IsHomogeneous d) (hd : 1 ≤ d)
    (p : Fin 4 → ℂ) (j : Fin 4) :
    (∑ i : Fin 4, eval p (pderiv i (pderiv j F)) * p i) =
      ((d - 1 : ℕ) : ℂ) * eval p (pderiv j F) :=
  euler_first (isHomogeneous_pderiv hF hd j) p

private lemma homogeneous_of_mul_eq {σ : Type*} {A B G : MvPolynomial σ ℂ} {n : ℕ}
    (hG : G.IsHomogeneous n) (hG0 : G ≠ 0) (hAB : A * B = G) :
    A.IsHomogeneous A.totalDegree ∧ B.IsHomogeneous B.totalDegree ∧
      A.totalDegree + B.totalDegree = n := by
  classical
  have hA0 : A ≠ 0 := fun h => hG0 (by simp [← hAB, h])
  have hB0 : B ≠ 0 := fun h => hG0 (by simp [← hAB, h])
  have hcomp_of_ne : ∀ {F : MvPolynomial σ ℂ} {p q : ℕ},
      F.IsHomogeneous q → p ≠ q → homogeneousComponent p F = 0 := fun hFq hpq => by
    rw [homogeneousComponent_of_mem hFq, if_neg hpq]
  have hcomp_top : ∀ F : MvPolynomial σ ℂ, F ≠ 0 → homogeneousComponent F.totalDegree F ≠ 0 := by
    intro F hF0 h0
    have hsupp : F.support.Nonempty := support_nonempty.mpr hF0
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup F.support hsupp (fun s => s.sum fun _ e => e)
    have hdeg : Finsupp.degree m = F.totalDegree := by
      rw [totalDegree, hmax, Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
      simp
    have hc := congr_arg (coeff m) h0
    rw [coeff_homogeneousComponent, if_pos hdeg, coeff_zero] at hc
    exact mem_support_iff.mp hm hc
  let dA := A.totalDegree
  let dB := B.totalDegree
  have hcomp_mul_top :
      homogeneousComponent (dA + dB) (A * B) =
        homogeneousComponent dA A * homogeneousComponent dB B := by
    have hmul : A * B = (∑ i ∈ Finset.range (dA + 1), homogeneousComponent i A) *
        (∑ j ∈ Finset.range (dB + 1), homogeneousComponent j B) := by
      rw [sum_homogeneousComponent, sum_homogeneousComponent]
    rw [hmul, Finset.sum_mul_sum, map_sum, Finset.sum_eq_single dA]
    · rw [map_sum, Finset.sum_eq_single dB]
      · exact homogeneousComponent_eq_self ((homogeneousComponent_isHomogeneous dA A).mul
          (homogeneousComponent_isHomogeneous dB B))
      · intro j hj hjne
        have hjlt : j < dB := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjne
        exact hcomp_of_ne ((homogeneousComponent_isHomogeneous dA A).mul
          (homogeneousComponent_isHomogeneous j B)) (by omega)
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self dB)) h
    · intro i hi hine
      have hilt : i < dA := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hine
      rw [map_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ dB := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact hcomp_of_ne ((homogeneousComponent_isHomogeneous i A).mul
        (homogeneousComponent_isHomogeneous j B)) (by omega)
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self dA)) h
  have hsum_deg : dA + dB = n := by
    by_contra hne
    have h1 : homogeneousComponent (dA + dB) G = 0 := hcomp_of_ne hG hne
    rw [← hAB, hcomp_mul_top] at h1
    exact mul_ne_zero (hcomp_top A hA0) (hcomp_top B hB0) h1
  let exA : ∃ k, homogeneousComponent k A ≠ 0 := ⟨dA, hcomp_top A hA0⟩
  let exB : ∃ k, homogeneousComponent k B ≠ 0 := ⟨dB, hcomp_top B hB0⟩
  let a0 := Nat.find exA
  let b0 := Nat.find exB
  have ha0 : homogeneousComponent a0 A ≠ 0 := Nat.find_spec exA
  have hb0 : homogeneousComponent b0 B ≠ 0 := Nat.find_spec exB
  have ha0_le : a0 ≤ dA := Nat.find_min' exA (hcomp_top A hA0)
  have hb0_le : b0 ≤ dB := Nat.find_min' exB (hcomp_top B hB0)
  have hminA : ∀ i < a0, homogeneousComponent i A = 0 :=
    fun i hi => not_not.mp (Nat.find_min exA hi)
  have hminB : ∀ j < b0, homogeneousComponent j B = 0 :=
    fun j hj => not_not.mp (Nat.find_min exB hj)
  have hcomp_mul_bot :
      homogeneousComponent (a0 + b0) (A * B) =
        homogeneousComponent a0 A * homogeneousComponent b0 B := by
    have hmul : A * B = (∑ i ∈ Finset.range (dA + 1), homogeneousComponent i A) *
        (∑ j ∈ Finset.range (dB + 1), homogeneousComponent j B) := by
      rw [sum_homogeneousComponent, sum_homogeneousComponent]
    rw [hmul, Finset.sum_mul_sum, map_sum, Finset.sum_eq_single a0]
    · rw [map_sum, Finset.sum_eq_single b0]
      · exact homogeneousComponent_eq_self ((homogeneousComponent_isHomogeneous a0 A).mul
          (homogeneousComponent_isHomogeneous b0 B))
      · intro j _ hjne
        rcases lt_trichotomy j b0 with hjlt | rfl | hjgt
        · rw [hminB j hjlt, mul_zero, map_zero]
        · exact absurd rfl hjne
        · exact hcomp_of_ne ((homogeneousComponent_isHomogeneous a0 A).mul
            (homogeneousComponent_isHomogeneous j B)) (by omega)
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hb0_le)) h
    · intro i _ hine
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases lt_trichotomy i a0 with hilt | rfl | higt
      · rw [hminA i hilt, zero_mul, map_zero]
      · exact absurd rfl hine
      · by_cases hjlt : j < b0
        · rw [hminB j hjlt, mul_zero, map_zero]
        · exact hcomp_of_ne ((homogeneousComponent_isHomogeneous i A).mul
            (homogeneousComponent_isHomogeneous j B)) (by omega)
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha0_le)) h
  have hbot_eq : a0 + b0 = n := by
    by_contra hne
    have h1 : homogeneousComponent (a0 + b0) G = 0 := hcomp_of_ne hG hne
    rw [← hAB, hcomp_mul_bot] at h1
    exact mul_ne_zero ha0 hb0 h1
  have ha_eq : a0 = dA := by omega
  have hb_eq : b0 = dB := by omega
  have hAhom : A.IsHomogeneous dA := by
    have hAeq : A = homogeneousComponent dA A := by
      have hs := (sum_homogeneousComponent A).symm
      rw [Finset.sum_eq_single dA
        (fun i hi hine => hminA i (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega))
        (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self dA)) h)] at hs
      exact hs
    conv_lhs => rw [hAeq]
    exact homogeneousComponent_isHomogeneous dA A
  have hBhom : B.IsHomogeneous dB := by
    have hBeq : B = homogeneousComponent dB B := by
      have hs := (sum_homogeneousComponent B).symm
      rw [Finset.sum_eq_single dB
        (fun j hj hjne => hminB j (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega))
        (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self dB)) h)] at hs
      exact hs
    conv_lhs => rw [hBeq]
    exact homogeneousComponent_isHomogeneous dB B
  exact ⟨hAhom, hBhom, hsum_deg⟩

private noncomputable def linPull (M : Matrix (Fin 4) (Fin 4) ℂ) : Poly4 →ₐ[ℂ] Poly4 :=
  aeval (fun i : Fin 4 => ∑ j : Fin 4, C (M i j) * X j)

private lemma eval_linPull (M : Matrix (Fin 4) (Fin 4) ℂ) (F : Poly4) (p : Fin 4 → ℂ) :
    eval p (linPull M F) = eval (M.mulVec p) F := by
  revert F
  suffices h : (aeval p).comp (linPull M) = aeval (M.mulVec p) from
    fun F => AlgHom.congr_fun h F
  apply algHom_ext
  intro i
  simp [linPull, Matrix.mulVec, dotProduct]

private lemma linPull_comp (M N : Matrix (Fin 4) (Fin 4) ℂ) (F : Poly4) :
    linPull N (linPull M F) = linPull (M * N) F := by
  revert F
  suffices h : (linPull N).comp (linPull M) = linPull (M * N) from
    fun F => AlgHom.congr_fun h F
  apply algHom_ext
  intro i
  simp only [AlgHom.comp_apply, linPull, aeval_X, map_sum, map_mul, aeval_C,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, algebraMap_eq]

private lemma linPull_one (F : Poly4) : linPull 1 F = F := by
  revert F
  suffices h : linPull 1 = AlgHom.id ℂ Poly4 from fun F => AlgHom.congr_fun h F
  apply algHom_ext
  intro i
  simp [linPull, Matrix.one_apply]

private lemma isHomogeneous_linPull (M : Matrix (Fin 4) (Fin 4) ℂ) {F : Poly4} {d : ℕ}
    (hF : F.IsHomogeneous d) : (linPull M F).IsHomogeneous d := by
  have hlin : ∀ i : Fin 4, (∑ j : Fin 4, C (M i j) * (X j : Poly4)).IsHomogeneous 1 :=
    fun i => IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X (M i j) j
  rw [linPull, aeval_def, algebraMap_eq]
  simpa only [one_mul] using
    hF.eval₂ (C : ℂ →+* Poly4) _ (fun r => isHomogeneous_C (Fin 4) r) hlin

private lemma pderiv_linPull (M : Matrix (Fin 4) (Fin 4) ℂ) (F : Poly4) (k : Fin 4) :
    pderiv k (linPull M F) = ∑ i : Fin 4, C (M i k) * linPull M (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [linPull]
  | add f g hf hg =>
    simp only [map_add, hf, hg, mul_add, Finset.sum_add_distrib]
  | mul_X f i₀ hf =>
    simp only [map_mul, pderiv_mul, hf]
    have hXi : linPull M (X i₀) = ∑ j : Fin 4, C (M i₀ j) * X j := by simp [linPull]
    have hdXi : pderiv k (linPull M (X i₀)) = C (M i₀ k) := by
      rw [hXi, map_sum]
      simp [Pi.single_apply]
    rw [hdXi]
    simp only [Finset.sum_mul, pderiv_X, Pi.single_apply, mul_add, map_add, map_mul]
    have hsplit :
        (∑ x : Fin 4, C (M x k) * (linPull M f * linPull M (if i₀ = x then 1 else 0))) =
          C (M i₀ k) * linPull M f := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [Finset.sum_add_distrib, hsplit]
    have h1 : (∑ x : Fin 4, C (M x k) * linPull M (pderiv x f) * linPull M (X i₀)) =
        ∑ x : Fin 4, C (M x k) * (linPull M (pderiv x f) * linPull M (X i₀)) :=
      Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
    have h2 : linPull M f * C (M i₀ k) = C (M i₀ k) * linPull M f := mul_comm _ _
    rw [h1, h2]

private lemma pderiv_pderiv_linPull (M : Matrix (Fin 4) (Fin 4) ℂ) (F : Poly4) (k l : Fin 4) :
    pderiv k (pderiv l (linPull M F)) =
      ∑ i : Fin 4, ∑ j : Fin 4, C (M i l) * (C (M j k) * linPull M (pderiv j (pderiv i F))) := by
  rw [pderiv_linPull, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_C_mul, pderiv_linPull, Finset.mul_sum]

private noncomputable def linEquivOfInv (T N : Matrix (Fin 4) (Fin 4) ℂ) (hTN : T * N = 1)
    (hNT : N * T = 1) : Poly4 ≃+* Poly4 :=
  RingEquiv.ofRingHom (linPull N).toRingHom (linPull T).toRingHom
    (RingHom.ext fun F => by simp [linPull_comp, hTN, linPull_one])
    (RingHom.ext fun F => by simp [linPull_comp, hNT, linPull_one])

private lemma node_transport (T N : Matrix (Fin 4) (Fin 4) ℂ) (hTN : T * N = 1)
    (hNT : N * T = 1) (F G : Poly4) (p : Fin 4 → ℂ)
    (hnode : IsNodeOfIntersection (linPull T F) (linPull T G) p) :
    IsNodeOfIntersection F G (T.mulVec p) := by
  rcases hnode with ⟨hp0, hFp, hGp, hrank_pos, hrank_dep, hhess⟩
  have hmulNT : ∀ v, N.mulVec (T.mulVec v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, hNT, Matrix.one_mulVec]
  have hmulTN : ∀ v, T.mulVec (N.mulVec v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, hTN, Matrix.one_mulVec]
  have hTp0 : T.mulVec p ≠ 0 := fun h => hp0 (by simpa [h] using (hmulNT p).symm)
  have hgrad : ∀ (H : Poly4) (k : Fin 4),
      eval p (pderiv k (linPull T H)) =
        ∑ i : Fin 4, T i k * eval (T.mulVec p) (pderiv i H) := fun H k => by
    simp [pderiv_linPull, eval_linPull]
  have hgrad_inv : ∀ (H : Poly4) (r : Fin 4),
      eval (T.mulVec p) (pderiv r H) =
        ∑ k : Fin 4, N k r * eval p (pderiv k (linPull T H)) := fun H r => by
    simp_rw [hgrad, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have : ∀ i : Fin 4, (∑ k : Fin 4, N k r * T i k) = (T * N) i r := fun i => by
      simp [Matrix.mul_apply, mul_comm]
    simp_rw [← Finset.sum_mul, this, hTN, Matrix.one_apply]
    simp
  have hdir : ∀ (H : Poly4) (v : Fin 4 → ℂ),
      (∑ k : Fin 4, eval p (pderiv k (linPull T H)) * v k) =
        ∑ i : Fin 4, eval (T.mulVec p) (pderiv i H) * (T.mulVec v) i := fun H v => by
    simp_rw [hgrad, Finset.sum_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hmem : ∀ v : Fin 4 → ℂ,
      v ∈ TangentConeAt F G (T.mulVec p) ↔ N.mulVec v ∈ TangentConeAt (linPull T F) (linPull T G) p := by
    intro v
    dsimp only [TangentConeAt]
    simp only [Set.mem_ofPred_eq, hdir, hmulTN]
  refine ⟨hTp0, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← eval_linPull]
  · rwa [← eval_linPull]
  · rcases hrank_pos with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      by_contra hall; push Not at hall
      exact hk (by simp [hgrad, hall])
    · right
      by_contra hall; push Not at hall
      exact hk (by simp [hgrad, hall])
  · rcases hrank_dep with ⟨a, b, hab, hdep⟩
    refine ⟨a, b, hab, fun r => ?_⟩
    rw [hgrad_inv F r, hgrad_inv G r, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := hdep k
    calc a * (N k r * eval p (pderiv k (linPull T F))) +
          b * (N k r * eval p (pderiv k (linPull T G)))
        = N k r * (a * eval p (pderiv k (linPull T F)) +
            b * eval p (pderiv k (linPull T G))) := by ring
      _ = 0 := by rw [hk, mul_zero]
  · intro a b hab hdep v hv hall
    have hdep' : ∀ k : Fin 4,
        a * eval p (pderiv k (linPull T F)) + b * eval p (pderiv k (linPull T G)) = 0 := by
      intro k
      rw [hgrad F k, hgrad G k, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi := hdep i
      calc a * (T i k * eval (T.mulVec p) (pderiv i F)) +
            b * (T i k * eval (T.mulVec p) (pderiv i G))
          = T i k * (a * eval (T.mulVec p) (pderiv i F) +
              b * eval (T.mulVec p) (pderiv i G)) := by ring
        _ = 0 := by rw [hi, mul_zero]
    have hbilin : ∀ (H : Poly4) (u w : Fin 4 → ℂ),
        (∑ k : Fin 4, ∑ l : Fin 4,
          eval p (pderiv k (pderiv l (linPull T H))) * u k * w l) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          eval (T.mulVec p) (pderiv i (pderiv j H)) * (T.mulVec u) i * (T.mulVec w) j := by
      intro H u w
      have hterm : ∀ k l : Fin 4,
          eval p (pderiv k (pderiv l (linPull T H))) * u k * w l =
            ∑ i : Fin 4, ∑ j : Fin 4,
              eval (T.mulVec p) (pderiv i (pderiv j H)) * (T i k * u k) * (T j l * w l) := by
        intro k l
        simp only [pderiv_pderiv_linPull, map_sum, map_mul, eval_C, eval_linPull,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [hterm]
      trans (∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        eval (T.mulVec p) (pderiv i (pderiv j H)) * (T i k * u k) * (T j l * w l))
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        change ∑ k : Fin 4, ∑ l : Fin 4,
            eval (T.mulVec p) (pderiv i (pderiv j H)) * (T i k * u k) * (T j l * w l) =
          eval (T.mulVec p) (pderiv i (pderiv j H)) * (∑ k : Fin 4, T i k * u k) *
            (∑ l : Fin 4, T j l * w l)
        symm
        rw [Finset.mul_sum]
        conv_lhs => arg 2; ext l; rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
    have hv' : N.mulVec v ∈ TangentConeAt (linPull T F) (linPull T G) p := (hmem v).mp hv
    obtain ⟨c, hc⟩ := hhess a b hab hdep' (N.mulVec v) hv' (fun w hw => by
      have hTw : T.mulVec w ∈ TangentConeAt F G (T.mulVec p) := by
        rw [hmem, hmulNT]; exact hw
      have h1 := hbilin F (N.mulVec v) w
      have h2 := hbilin G (N.mulVec v) w
      rw [hmulTN] at h1 h2
      have hsplit : ∀ (f g : Fin 4 → Fin 4 → ℂ),
          (∑ k : Fin 4, ∑ l : Fin 4, (a * f k l + b * g k l)) =
            a * (∑ k : Fin 4, ∑ l : Fin 4, f k l) +
            b * (∑ k : Fin 4, ∑ l : Fin 4, g k l) := fun f g => by
        simp [Finset.mul_sum, Finset.sum_add_distrib]
      have hlhs :
          (∑ k : Fin 4, ∑ l : Fin 4,
            (a * eval p (pderiv k (pderiv l (linPull T F))) +
              b * eval p (pderiv k (pderiv l (linPull T G)))) * (N.mulVec v) k * w l) =
          (∑ i : Fin 4, ∑ j : Fin 4,
            (a * eval (T.mulVec p) (pderiv i (pderiv j F)) +
              b * eval (T.mulVec p) (pderiv i (pderiv j G))) * v i * (T.mulVec w) j) := by
        simp_rw [add_mul, mul_assoc]
        rw [hsplit, hsplit]
        simp_rw [← mul_assoc]
        rw [h1, h2]
      rw [hlhs]
      exact hall (T.mulVec w) hTw)
    refine ⟨c, ?_⟩
    have := congr_arg T.mulVec hc
    rw [hmulTN, Matrix.mulVec_smul] at this
    exact this

/-! ### Section 2: Irreducibility and non-divisibility of the normalized cubic -/

private noncomputable def e1 : Fin 4 → ℂ := ![1, 0, 0, 0]
private noncomputable def e2 : Fin 4 → ℂ := ![0, 1, 0, 0]
private noncomputable def e3 : Fin 4 → ℂ := ![0, 0, 1, 0]
private noncomputable def e4 : Fin 4 → ℂ := ![1, 1, 1, 0]

private noncomputable def e3_1 : Fin 3 → ℂ := ![1, 0, 0]
private noncomputable def e3_2 : Fin 3 → ℂ := ![0, 1, 0]
private noncomputable def e3_3 : Fin 3 → ℂ := ![0, 0, 1]

private noncomputable def lift3 : Poly3 →ₐ[ℂ] Poly4 :=
  aeval (fun i : Fin 3 => X i.castSucc)

private lemma isHomogeneous_lift3 {P : Poly3} {k : ℕ} (hP : P.IsHomogeneous k) :
    (lift3 P).IsHomogeneous k := by
  rw [lift3, aeval_def, algebraMap_eq]
  simpa only [one_mul] using
    hP.eval₂ (C : ℂ →+* Poly4) (fun i : Fin 3 => (X i.castSucc : Poly4))
      (fun r => isHomogeneous_C (Fin 4) r) (fun i => isHomogeneous_X ℂ i.castSucc)

private lemma eval_lift3 (P : Poly3) (p : Fin 4 → ℂ) :
    eval p (lift3 P) = eval (fun i : Fin 3 => p i.castSucc) P := by
  revert P
  suffices h : (aeval p).comp lift3 = aeval (fun i : Fin 3 => p i.castSucc) from
    fun P => AlgHom.congr_fun h P
  apply algHom_ext
  intro i; simp [lift3]

private lemma pderiv_lift3_castSucc (P : Poly3) (i : Fin 3) :
    pderiv i.castSucc (lift3 P) = lift3 (pderiv i P) := by
  have hinj : Function.Injective (Fin.castSucc : Fin 3 → Fin 4) := Fin.castSucc_injective 3
  have heq : lift3 = rename Fin.castSucc := by apply algHom_ext; intro j; simp [lift3]
  simp [heq, pderiv_rename hinj]

private lemma pderiv_lift3_last (P : Poly3) :
    pderiv (3 : Fin 4) (lift3 P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [lift3]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i hf =>
    have hne : (i.castSucc : Fin 4) ≠ 3 := by fin_cases i <;> intro h <;> cases h
    rw [map_mul, pderiv_mul, hf]
    have hx : lift3 (X i) = X i.castSucc := aeval_X _ i
    rw [hx, pderiv_X_of_ne hne]; simp

private noncomputable def toWPoly : Poly4 →ₐ[ℂ] Polynomial Poly3 :=
  aeval (Fin.snoc (fun i : Fin 3 => Polynomial.C (X i : Poly3)) Polynomial.X)

private lemma toWPoly_lift3 (P : Poly3) : toWPoly (lift3 P) = Polynomial.C P := by
  revert P
  suffices h : toWPoly.comp lift3 = Polynomial.CAlgHom from fun P => AlgHom.congr_fun h P
  apply algHom_ext
  intro i
  simp [toWPoly, lift3, Fin.snoc_castSucc]

private lemma toWPoly_X3 : toWPoly (X 3) = Polynomial.X := by
  rw [show (3 : Fin 4) = Fin.last 3 from rfl, toWPoly, aeval_X, Fin.snoc_last]

private lemma toWPoly_homog1 {A : Poly4} (hA : A.IsHomogeneous 1) :
    ∃ (c : ℂ) (A0 : Poly3), A0.IsHomogeneous 1 ∧
      toWPoly A = Polynomial.C (C c) * Polynomial.X + Polynomial.C A0 := by
  let rhs : Poly4 := C (coeff (Finsupp.single 3 1) A) * X 3 +
    lift3 (∑ i : Fin 3, C (coeff (Finsupp.single i.castSucc 1) A) * X i)
  have hdecomp : A = rhs := by
    ext m
    by_cases hm : (∑ j : Fin 4, m j) = 1
    · have hex : ∃ j : Fin 4, m = Finsupp.single j 1 := by
        obtain ⟨j, hj⟩ : ∃ j : Fin 4, m j = 1 := by
          have hs := hm; simp only [Fin.sum_univ_four] at hs
          by_cases h0 : m 0 = 1; · exact ⟨0, h0⟩
          by_cases h1 : m 1 = 1; · exact ⟨1, h1⟩
          by_cases h2 : m 2 = 1; · exact ⟨2, h2⟩
          exact ⟨3, by omega⟩
        refine ⟨j, ?_⟩
        ext k
        simp only [Fin.sum_univ_four] at hm
        fin_cases j <;> fin_cases k <;> simp_all <;> omega
      rcases hex with ⟨j, rfl⟩
      have hcX : ∀ a b : Fin 4, coeff (Finsupp.single a 1) (X b : Poly4) =
          if a = b then 1 else 0 := fun a b => by
        rw [X, coeff_monomial]
        by_cases hab : a = b
        · subst hab; simp
        · rw [if_neg hab, if_neg]
          intro h; exact hab (by
            by_contra hne
            have := congr_arg (fun f => f a) h
            simp [Ne.symm hne] at this)
      have hrhs_eq : rhs = C (coeff (Finsupp.single 3 1) A) * X 3 +
          (C (coeff (Finsupp.single 0 1) A) * X 0 +
            C (coeff (Finsupp.single 1 1) A) * X 1 +
            C (coeff (Finsupp.single 2 1) A) * X 2) := by
        simp [rhs, lift3, Fin.sum_univ_three]
      rw [hrhs_eq]
      fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        simp [coeff_add, coeff_C_mul, hcX]
    · have hA0 : coeff m A = 0 := by
        by_contra hne; exact hm (homog_sum_eq hA hne)
      have hrhs_hom : rhs.IsHomogeneous 1 :=
        (isHomogeneous_C_mul_X _ 3).add (isHomogeneous_lift3
          (IsHomogeneous.sum _ _ 1 fun i _ => isHomogeneous_C_mul_X _ i))
      have hrhs0 : coeff m rhs = 0 := by
        by_contra hne; exact hm (homog_sum_eq hrhs_hom hne)
      rw [hA0, hrhs0]
  refine ⟨coeff (Finsupp.single 3 1) A,
    ∑ i : Fin 3, C (coeff (Finsupp.single i.castSucc 1) A) * X i,
    IsHomogeneous.sum _ _ 1 fun i _ => isHomogeneous_C_mul_X _ i, ?_⟩
  conv_lhs => rw [hdecomp]
  have hC : ∀ r : ℂ, toWPoly (C r) = Polynomial.C (C r) := fun r => by simp [toWPoly]
  simp only [rhs, map_add, map_mul, hC, toWPoly_X3, toWPoly_lift3]

private lemma toWPoly_monomial (m : Fin 4 →₀ ℕ) (c : ℂ) :
    toWPoly (monomial m c) =
      Polynomial.C (C c * ∏ i : Fin 3, (X i : Poly3) ^ m i.castSucc) *
        Polynomial.X ^ (m 3) := by
  rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_prod, Fin.prod_univ_castSucc]
  have hC : toWPoly (C c) = Polynomial.C (C c) := by simp [toWPoly]
  have hlast : toWPoly ((X (Fin.last 3) : Poly4) ^ m (Fin.last 3)) =
      (Polynomial.X : Polynomial Poly3) ^ m 3 := by
    rw [map_pow]; change toWPoly (X 3) ^ m 3 = _; rw [toWPoly_X3]
  have hprod : (∏ i : Fin 3, toWPoly ((X i.castSucc : Poly4) ^ m i.castSucc)) =
      Polynomial.C (∏ i : Fin 3, (X i : Poly3) ^ m i.castSucc) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [toWPoly, Fin.snoc_castSucc]
  rw [hC, hprod, hlast, ← mul_assoc, ← Polynomial.C_mul]

private lemma toWPoly_deg_le (B : Poly4) :
    (toWPoly B).natDegree ≤ B.totalDegree := by
  classical
  conv_lhs => rw [B.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_)
  rw [toWPoly_monomial]
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have hle : m 3 ≤ m.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 3)
  rw [totalDegree]
  exact hle.trans (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) hm)

private lemma toWPoly_homog2 {B : Poly4} (hB : B.IsHomogeneous 2) :
    ∃ (c : ℂ) (B1 B0 : Poly3),
      toWPoly B = Polynomial.C (C c) * Polynomial.X ^ 2 +
        Polynomial.C B1 * Polynomial.X + Polynomial.C B0 := by
  let p := toWPoly B
  have hdeg : p.natDegree ≤ 2 := (toWPoly_deg_le B).trans hB.totalDegree_le
  have hp : p = Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
    ext n
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · have h0 : p.coeff (n + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
  have hc2 : p.coeff 2 = C (coeff (Finsupp.single 3 2) B) := by
    classical
    change (toWPoly B).coeff 2 = C (coeff (Finsupp.single 3 2) B)
    conv_lhs => rw [B.as_sum, map_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ m ∈ B.support,
        (toWPoly (monomial m (coeff m B))).coeff 2 =
          if m = Finsupp.single 3 2 then C (coeff m B) else 0 := by
      intro m hm
      have hsum : (∑ j : Fin 4, m j) = 2 := homog_sum_eq hB (mem_support_iff.mp hm)
      rw [toWPoly_monomial, Polynomial.coeff_C_mul_X_pow]
      by_cases hm3 : m 3 = 2
      · have hmeq : m = Finsupp.single 3 2 := by
          ext j
          simp only [Fin.sum_univ_four] at hsum
          fin_cases j <;> simp <;> omega
        subst hmeq
        have hprod1 : (∏ i : Fin 3, (X i : Poly3) ^ (Finsupp.single (3 : Fin 4) 2) i.castSucc) = 1 :=
          Finset.prod_eq_one fun i _ => by
            have h0 : (Finsupp.single (3 : Fin 4) 2) i.castSucc = 0 := by fin_cases i <;> simp
            rw [h0, pow_zero]
        rw [hprod1, mul_one, if_pos hm3.symm, if_pos rfl]
      · have hmne : m ≠ Finsupp.single 3 2 := fun h => hm3 (by simp [h])
        simp [Ne.symm hm3, hmne]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : Finsupp.single 3 2 ∈ B.support
    · rw [Finset.sum_eq_single (Finsupp.single 3 2)
        (fun m _ hm => if_neg hm) (fun h => absurd hmem h), if_pos rfl]
    · rw [Finset.sum_eq_zero (fun m hm => if_neg (fun heq : m = Finsupp.single 3 2 => hmem (heq ▸ hm))),
        notMem_support_iff.mp hmem, map_zero]
  exact ⟨coeff (Finsupp.single 3 2) B, p.coeff 1, p.coeff 0, by simpa [hc2] using hp⟩

private noncomputable def linForm3 (u : Fin 3 → ℂ) : Poly3 :=
  C (u 0) * X 0 + C (u 1) * X 1 + C (u 2) * X 2

private lemma linForm3_isHomogeneous (u : Fin 3 → ℂ) : (linForm3 u).IsHomogeneous 1 :=
  ((isHomogeneous_C_mul_X (u 0) 0).add (isHomogeneous_C_mul_X (u 1) 1)).add
    (isHomogeneous_C_mul_X (u 2) 2)

private lemma linForm3_inj {u v : Fin 3 → ℂ} (h : linForm3 u = linForm3 v) : u = v := by
  ext i
  have hi := congr_arg (eval (Pi.single i (1 : ℂ))) h
  fin_cases i <;> simpa [linForm3, Pi.single_apply] using hi

private noncomputable def mkGtilde (G0 Q : Poly3) (u : Fin 3 → ℂ) : Poly4 :=
  lift3 G0 + X 3 * lift3 Q + X 3 ^ 2 * lift3 (linForm3 u) + X 3 ^ 3

private lemma mkGtilde_isHomogeneous {G0 Q : Poly3} (hG0 : G0.IsHomogeneous 3)
    (hQ : Q.IsHomogeneous 2) (u : Fin 3 → ℂ) :
    (mkGtilde G0 Q u).IsHomogeneous 3 := by
  have h1 : (lift3 G0).IsHomogeneous 3 := isHomogeneous_lift3 hG0
  have h2 : (X 3 * lift3 Q).IsHomogeneous 3 :=
    (isHomogeneous_X ℂ (3 : Fin 4)).mul (isHomogeneous_lift3 hQ)
  have h3 : (X 3 ^ 2 * lift3 (linForm3 u)).IsHomogeneous 3 :=
    (isHomogeneous_X_pow (3 : Fin 4) 2).mul (isHomogeneous_lift3 (linForm3_isHomogeneous u))
  have h4 : ((X 3 : Poly4) ^ 3).IsHomogeneous 3 := isHomogeneous_X_pow (3 : Fin 4) 3
  exact ((h1.add h2).add h3).add h4

private lemma mkGtilde_coeff_w3 (G0 Q : Poly3) (u : Fin 3 → ℂ) :
    coeff (Finsupp.single 3 3) (mkGtilde G0 Q u) = 1 := by
  have hdeg : ∀ (P : Poly3) (k : ℕ), k < 3 →
      coeff (Finsupp.single 3 3) (X 3 ^ k * lift3 P) = 0 := by
    intro P k hk
    classical
    rw [P.as_sum, map_sum, Finset.mul_sum, coeff_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hmon : (X 3 : Poly4) ^ k * lift3 (monomial m (coeff m P)) =
        monomial (Finsupp.single 3 k + m.mapDomain Fin.castSucc) (coeff m P) := by
      have hl : lift3 (monomial m (coeff m P)) =
          monomial (m.mapDomain Fin.castSucc) (coeff m P) := by
        have heq : lift3 = rename Fin.castSucc := by apply algHom_ext; intro j; simp [lift3]
        rw [heq, rename_monomial]
      rw [hl, X_pow_eq_monomial, monomial_mul, one_mul]
    rw [hmon, coeff_monomial, if_neg]
    intro heq
    have h3 := congr_arg (fun f => f 3) heq
    have hmap0 : (m.mapDomain Fin.castSucc) 3 = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨i, hi⟩; fin_cases i <;> cases hi
    simp [hmap0] at h3
    omega
  have h0 : coeff (Finsupp.single 3 3) (lift3 G0) = 0 := by
    simpa using hdeg G0 0 (by omega)
  have h1 : coeff (Finsupp.single 3 3) (X 3 * lift3 Q) = 0 := by
    simpa using hdeg Q 1 (by omega)
  have h2 : coeff (Finsupp.single 3 3) (X 3 ^ 2 * lift3 (linForm3 u)) = 0 :=
    hdeg (linForm3 u) 2 (by omega)
  have h3 : coeff (Finsupp.single 3 3) ((X 3 : Poly4) ^ 3) = 1 := by
    rw [X_pow_eq_monomial, coeff_monomial, if_pos rfl]
  simp [mkGtilde, h0, h1, h2, h3]

private lemma mkGtilde_ne_zero (G0 Q : Poly3) (u : Fin 3 → ℂ) :
    mkGtilde G0 Q u ≠ 0 := fun h => by
  have := mkGtilde_coeff_w3 G0 Q u
  simp [h] at this

private lemma not_sq_dvd_G0 {G0 : Poly3} (hG0 : G0.IsHomogeneous 3) (hG0_ne : G0 ≠ 0)
    (heval : ∀ k : Fin 3, eval (![e3_1, e3_2, e3_3] k) G0 = 0)
    (hgrad : ∀ k : Fin 3, ∃ i : Fin 3, eval (![e3_1, e3_2, e3_3] k) (pderiv i G0) ≠ 0)
    {P : Poly3} (hP : P.IsHomogeneous 1) (hP0 : P ≠ 0) :
    ¬ (P ^ 2 ∣ G0) := by
  rintro ⟨R, hR⟩
  have hP2 : (P ^ 2).totalDegree = 2 := by
    rw [sq]; exact (hP.mul hP).totalDegree (mul_ne_zero hP0 hP0)
  obtain ⟨_, hRhom, hsum⟩ := homogeneous_of_mul_eq hG0 hG0_ne hR.symm
  have hRdeg : R.totalDegree = 1 := by omega
  rw [hRdeg] at hRhom
  have hR0_at : ∀ k : Fin 3, eval (![e3_1, e3_2, e3_3] k) R = 0 := by
    intro k
    have hPp : eval (![e3_1, e3_2, e3_3] k) P ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ := hgrad k
      apply hi
      rw [hR, pderiv_mul, pderiv_pow]
      simp [h0]
    have h0 := heval k
    rw [hR, map_mul, map_pow] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hPp)
  have hReq : R = linForm3 (fun i => coeff (Finsupp.single i 1) R) := by
    ext m
    by_cases hm : (∑ i : Fin 3, m i) = 1
    · have hex : m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 ∨ m = Finsupp.single 2 1 := by
        simp only [Fin.sum_univ_three] at hm
        by_cases h0 : m 0 = 1
        · left; ext j; fin_cases j <;> simp <;> omega
        by_cases h1 : m 1 = 1
        · right; left; ext j; fin_cases j <;> simp <;> omega
        · right; right; ext j; fin_cases j <;> simp <;> omega
      have hcX : ∀ a b : Fin 3, coeff (Finsupp.single a 1) (X b : Poly3) =
          if a = b then 1 else 0 := fun a b => by
        rw [X, coeff_monomial]
        by_cases hab : a = b
        · subst hab; simp
        · rw [if_neg hab, if_neg]
          intro h; exact hab (by
            by_contra hne
            have := congr_arg (fun f => f a) h
            simp [Ne.symm hne] at this)
      rcases hex with rfl | rfl | rfl
      · simp only [linForm3, coeff_add, coeff_C_mul, hcX]; simp
      · simp only [linForm3, coeff_add, coeff_C_mul, hcX]; simp
      · simp only [linForm3, coeff_add, coeff_C_mul, hcX]; simp
    · have h1 : coeff m R = 0 := by by_contra hne; exact hm (homog_sum_eq hRhom hne)
      have h2 : coeff m (linForm3 (fun i => coeff (Finsupp.single i 1) R)) = 0 := by
        by_contra hne; exact hm (homog_sum_eq (linForm3_isHomogeneous _) hne)
      rw [h1, h2]
  have hRzero : R = 0 := by
    have h0 : coeff (Finsupp.single 0 1) R = 0 := by
      have := hR0_at 0; rw [hReq] at this; simpa [linForm3, e3_1] using this
    have h1 : coeff (Finsupp.single 1 1) R = 0 := by
      have := hR0_at 1; rw [hReq] at this; simpa [linForm3, e3_2] using this
    have h2 : coeff (Finsupp.single 2 1) R = 0 := by
      have := hR0_at 2; rw [hReq] at this; simpa [linForm3, e3_3] using this
    rw [hReq]; simp [linForm3, h0, h1, h2]
  exact hG0_ne (by simp [hR, hRzero])

private lemma totalDegree_unit_eq_zero {σ : Type*} {u : MvPolynomial σ ℂ} (hu : IsUnit u) :
    u.totalDegree = 0 := by
  rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
  obtain ⟨_, _, hs⟩ := homogeneous_of_mul_eq (isHomogeneous_one σ ℂ) one_ne_zero hv
  omega

private lemma finite_reducible_mkGtilde {G0 Q : Poly3} (hG0 : G0.IsHomogeneous 3)
    (hG0_ne : G0 ≠ 0) (hQ : Q.IsHomogeneous 2)
    (heval : ∀ k : Fin 3, eval (![e3_1, e3_2, e3_3] k) G0 = 0)
    (hgrad : ∀ k : Fin 3, ∃ i : Fin 3, eval (![e3_1, e3_2, e3_3] k) (pderiv i G0) ≠ 0) :
    Set.Finite {u : Fin 3 → ℂ | ¬ Irreducible (mkGtilde G0 Q u)} := by
  classical
  let rel (P : Poly3) (u : Fin 3 → ℂ) : Prop :=
    P.IsHomogeneous 1 ∧ P ≠ 0 ∧ P ∣ G0 ∧
      ∃ ζ : ℂ, ζ ≠ 0 ∧
        (C ζ * P) ^ 2 * linForm3 u = (C ζ * P) ^ 3 + (C ζ * P) * Q - G0
  have huniq : ∀ P : Poly3, ∀ u₁ u₂ : Fin 3 → ℂ, rel P u₁ → rel P u₂ → u₁ = u₂ := by
    intro P u₁ u₂ ⟨hP1, hP0, ⟨H0, hH0⟩, ζ₁, hζ₁, heq₁⟩ ⟨_, _, _, ζ₂, hζ₂, heq₂⟩
    have hdvd : ∀ (ζ : ℂ) (u : Fin 3 → ℂ),
        (C ζ * P) ^ 2 * linForm3 u = (C ζ * P) ^ 3 + (C ζ * P) * Q - G0 →
        P ∣ (C ζ * Q - H0) := by
      intro ζ u heq
      refine ⟨C ζ ^ 2 * linForm3 u - C ζ ^ 3 * P, ?_⟩
      apply mul_left_cancel₀ hP0
      have h' : P * (C ζ * Q - H0) = (C ζ * P) ^ 2 * linForm3 u - (C ζ * P) ^ 3 := by
        rw [heq, hH0]; ring
      calc P * (C ζ * Q - H0)
          = (C ζ * P) ^ 2 * linForm3 u - (C ζ * P) ^ 3 := h'
        _ = P * (P * (C ζ ^ 2 * linForm3 u - C ζ ^ 3 * P)) := by ring
    have hd1 := hdvd ζ₁ u₁ heq₁
    have hd2 := hdvd ζ₂ u₂ heq₂
    have hζeq : ζ₁ = ζ₂ := by
      by_contra hne
      have hsub : P ∣ C (ζ₁ - ζ₂) * Q := by
        have : C (ζ₁ - ζ₂) * Q = (C ζ₁ * Q - H0) - (C ζ₂ * Q - H0) := by
          rw [map_sub]; ring
        rw [this]; exact dvd_sub hd1 hd2
      have hdQ : P ∣ Q := by
        have hmul := dvd_mul_of_dvd_right hsub (C (ζ₁ - ζ₂)⁻¹)
        have hcancel : C (ζ₁ - ζ₂)⁻¹ * (C (ζ₁ - ζ₂) * Q) = Q := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one, one_mul]
        rwa [hcancel] at hmul
      have hdH : P ∣ H0 := by
        have : H0 = C ζ₁ * Q - (C ζ₁ * Q - H0) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hdQ (C ζ₁)) hd1
      rcases hdH with ⟨R, hR⟩
      exact not_sq_dvd_G0 hG0 hG0_ne heval hgrad hP1 hP0 ⟨R, by rw [hH0, hR]; ring⟩
    subst hζeq
    have hA0 : (C ζ₁ * P) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (by simpa using hζ₁) hP0)
    exact linForm3_inj (mul_left_cancel₀ hA0 (heq₁.trans heq₂.symm))
  obtain ⟨fms, hfms_irr, hfms_prod⟩ := WfDvdMonoid.exists_factors G0 hG0_ne
  let factors : Finset Poly3 := fms.toFinset
  have hsub : {u : Fin 3 → ℂ | ¬ Irreducible (mkGtilde G0 Q u)} ⊆
      ⋃ P ∈ (factors : Set Poly3), {u : Fin 3 → ℂ | rel P u} := by
    intro u hu
    have hGhom := mkGtilde_isHomogeneous hG0 hQ u
    have hGne := mkGtilde_ne_zero G0 Q u
    have hnotunit : ¬ IsUnit (mkGtilde G0 Q u) := fun hunit => by
      have h1 := totalDegree_unit_eq_zero hunit
      have h2 := hGhom.totalDegree hGne
      omega
    change ¬ Irreducible (mkGtilde G0 Q u) at hu
    rw [irreducible_iff, not_and_or] at hu
    have hex := hu.resolve_left (not_not.mpr hnotunit)
    push Not at hex
    rcases hex with ⟨A, B, hAB, hAu, hBu⟩
    obtain ⟨hAhom, hBhom, hsum⟩ := homogeneous_of_mul_eq hGhom hGne hAB.symm
    have hApos : 1 ≤ A.totalDegree := by
      by_contra h0
      have hd0 : A.totalDegree = 0 := by omega
      rw [totalDegree_eq_zero_iff_eq_C] at hd0
      have hAne : A ≠ 0 := fun h => hGne (by simp [hAB, h])
      have hc0 : coeff 0 A ≠ 0 := fun h => hAne (by simpa [h] using hd0)
      exact hAu (hd0 ▸ IsUnit.map C (Ne.isUnit hc0))
    have hBpos : 1 ≤ B.totalDegree := by
      by_contra h0
      have hd0 : B.totalDegree = 0 := by omega
      rw [totalDegree_eq_zero_iff_eq_C] at hd0
      have hBne : B ≠ 0 := fun h => hGne (by simp [hAB, h])
      have hc0 : coeff 0 B ≠ 0 := fun h => hBne (by simpa [h] using hd0)
      exact hBu (hd0 ▸ IsUnit.map C (Ne.isUnit hc0))
    obtain ⟨L, M, hLM, hL1, hM2⟩ :
        ∃ L M : Poly4, mkGtilde G0 Q u = L * M ∧ L.IsHomogeneous 1 ∧ M.IsHomogeneous 2 := by
      by_cases hA1 : A.totalDegree = 1
      · have hB2 : B.totalDegree = 2 := by omega
        exact ⟨A, B, hAB, hA1 ▸ hAhom, hB2 ▸ hBhom⟩
      · have hA2 : A.totalDegree = 2 := by omega
        have hB1 : B.totalDegree = 1 := by omega
        exact ⟨B, A, hAB.trans (mul_comm A B), hB1 ▸ hBhom, hA2 ▸ hAhom⟩
    obtain ⟨cL, A0', hA0'hom, htoL⟩ := toWPoly_homog1 hL1
    obtain ⟨cM, B1', B0', htoM⟩ := toWPoly_homog2 hM2
    have htoG : toWPoly (mkGtilde G0 Q u) =
        Polynomial.X ^ 3 + Polynomial.C (linForm3 u) * Polynomial.X ^ 2 +
          Polynomial.C Q * Polynomial.X + Polynomial.C G0 := by
      simp only [mkGtilde, map_add, map_mul, map_pow, toWPoly_lift3, toWPoly_X3]
      ring
    have hprod := congr_arg toWPoly hLM
    rw [htoG, map_mul, htoL, htoM] at hprod
    have hexp :
        (Polynomial.C (C cL) * Polynomial.X + Polynomial.C A0') *
          (Polynomial.C (C cM) * Polynomial.X ^ 2 + Polynomial.C B1' * Polynomial.X +
            Polynomial.C B0') =
        Polynomial.C (C cL * C cM) * Polynomial.X ^ 3 +
          Polynomial.C (C cL * B1' + A0' * C cM) * Polynomial.X ^ 2 +
          Polynomial.C (C cL * B0' + A0' * B1') * Polynomial.X +
          Polynomial.C (A0' * B0') := by
      calc (Polynomial.C (C cL) * Polynomial.X + Polynomial.C A0') *
            (Polynomial.C (C cM) * Polynomial.X ^ 2 + Polynomial.C B1' * Polynomial.X +
              Polynomial.C B0')
          = (Polynomial.C (C cL) * Polynomial.C (C cM)) * Polynomial.X ^ 3 +
            (Polynomial.C (C cL) * Polynomial.C B1' + Polynomial.C A0' * Polynomial.C (C cM)) *
              Polynomial.X ^ 2 +
            (Polynomial.C (C cL) * Polynomial.C B0' + Polynomial.C A0' * Polynomial.C B1') *
              Polynomial.X +
            (Polynomial.C A0' * Polynomial.C B0') := by ring
        _ = _ := by simp only [map_mul, map_add]
    rw [hexp] at hprod
    have hpc : ∀ (a3 a2 a1 a0 : Poly3),
        let q : Polynomial Poly3 := Polynomial.C a3 * Polynomial.X ^ 3 +
          Polynomial.C a2 * Polynomial.X ^ 2 + Polynomial.C a1 * Polynomial.X + Polynomial.C a0
        q.coeff 3 = a3 ∧ q.coeff 2 = a2 ∧ q.coeff 1 = a1 ∧ q.coeff 0 = a0 := fun a3 a2 a1 a0 => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [Polynomial.coeff_X_pow]
      · simp [Polynomial.coeff_X_pow]
      · simp [Polynomial.coeff_X_pow]
      · simp [Polynomial.coeff_X_pow]
    have hprod' :
        Polynomial.C (1 : Poly3) * Polynomial.X ^ 3 +
          Polynomial.C (linForm3 u) * Polynomial.X ^ 2 +
          Polynomial.C Q * Polynomial.X + Polynomial.C G0 =
        Polynomial.C (C cL * C cM) * Polynomial.X ^ 3 +
          Polynomial.C (C cL * B1' + A0' * C cM) * Polynomial.X ^ 2 +
          Polynomial.C (C cL * B0' + A0' * B1') * Polynomial.X +
          Polynomial.C (A0' * B0') := by simpa using hprod
    have hLcoeff := hpc 1 (linForm3 u) Q G0
    have hRcoeff := hpc (C cL * C cM) (C cL * B1' + A0' * C cM) (C cL * B0' + A0' * B1') (A0' * B0')
    have hc3 : (1 : Poly3) = C cL * C cM :=
      hLcoeff.1.symm.trans ((congr_arg (fun p => p.coeff 3) hprod').trans hRcoeff.1)
    have h2 : linForm3 u = C cL * B1' + A0' * C cM :=
      hLcoeff.2.1.symm.trans ((congr_arg (fun p => p.coeff 2) hprod').trans hRcoeff.2.1)
    have h1 : Q = C cL * B0' + A0' * B1' :=
      hLcoeff.2.2.1.symm.trans ((congr_arg (fun p => p.coeff 1) hprod').trans hRcoeff.2.2.1)
    have h0 : G0 = A0' * B0' :=
      hLcoeff.2.2.2.symm.trans ((congr_arg (fun p => p.coeff 0) hprod').trans hRcoeff.2.2.2)
    have hcLcm : cL * cM = 1 := by
      have := congr_arg (eval 0) hc3.symm
      simpa using this
    have hcL_ne : cL ≠ 0 := fun hz => by simp [hz] at hcLcm
    have hcM_eq : C cM = (C cL⁻¹ : Poly3) := by
      congr 1; exact mul_left_cancel₀ hcL_ne (hcLcm.trans (mul_inv_cancel₀ hcL_ne).symm)
    let A0 : Poly3 := C cL⁻¹ * A0'
    let B1 : Poly3 := C cL * B1'
    let B0 : Poly3 := C cL * B0'
    have hCinv : C cL * (C cL⁻¹ : Poly3) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ hcL_ne, map_one]
    have h2' : linForm3 u = B1 + A0 := by
      rw [h2, hcM_eq]; simp [A0, B1, mul_comm]
    have h1' : Q = B0 + A0 * B1 := by
      rw [h1]; simp only [A0, B1, B0]
      calc C cL * B0' + A0' * B1'
          = C cL * B0' + (C cL * C cL⁻¹) * (A0' * B1') := by rw [hCinv, one_mul]
        _ = C cL * B0' + C cL⁻¹ * A0' * (C cL * B1') := by ring
    have h0' : G0 = A0 * B0 := by
      rw [h0]; simp only [A0, B0]
      calc A0' * B0' = (C cL * C cL⁻¹) * (A0' * B0') := by rw [hCinv, one_mul]
        _ = C cL⁻¹ * A0' * (C cL * B0') := by ring
    have hrel_eq : A0 ^ 2 * linForm3 u = A0 ^ 3 + A0 * Q - G0 := by
      rw [h2', h1', h0']; ring
    have hA0_ne : A0 ≠ 0 := fun h => hG0_ne (by simp [h0', h])
    have hA0_hom : A0.IsHomogeneous 1 := hA0'hom.C_mul cL⁻¹
    have hA0_irr : Irreducible A0 := by
      refine ⟨?_, ?_⟩
      · intro hunit
        have hd := hA0_hom.totalDegree hA0_ne
        have hd0 := totalDegree_unit_eq_zero hunit
        omega
      · intro U V hUV
        obtain ⟨_, _, hs⟩ := homogeneous_of_mul_eq hA0_hom hA0_ne hUV.symm
        have hU0 : U ≠ 0 := fun h => hA0_ne (by simp [hUV, h])
        have hV0 : V ≠ 0 := fun h => hA0_ne (by simp [hUV, h])
        by_cases hUd : U.totalDegree = 0
        · left
          rw [totalDegree_eq_zero_iff_eq_C] at hUd
          have hc : coeff 0 U ≠ 0 := fun h => hU0 (by simpa [h] using hUd)
          exact hUd ▸ IsUnit.map C (Ne.isUnit hc)
        · right
          have hVd : V.totalDegree = 0 := by omega
          rw [totalDegree_eq_zero_iff_eq_C] at hVd
          have hc : coeff 0 V ≠ 0 := fun h => hV0 (by simpa [h] using hVd)
          exact hVd ▸ IsUnit.map C (Ne.isUnit hc)
    have hdvd_prod : A0 ∣ fms.prod := hfms_prod.symm.dvd_iff_dvd_right.mp ⟨B0, h0'⟩
    obtain ⟨P, hPmem, hA0P⟩ :=
      Prime.exists_mem_multiset_dvd (UniqueFactorizationMonoid.irreducible_iff_prime.mp hA0_irr) hdvd_prod
    have hPassoc : Associated P A0 :=
      (hA0_irr.associated_of_dvd (hfms_irr P hPmem) hA0P).symm
    rcases hPassoc with ⟨w, hw⟩
    have hw_eq : (w : Poly3) = C (coeff 0 (w : Poly3)) :=
      totalDegree_eq_zero_iff_eq_C.mp (totalDegree_unit_eq_zero w.isUnit)
    let ζ : ℂ := coeff 0 (w : Poly3)
    have hζ_ne : ζ ≠ 0 := fun hz => w.ne_zero (by rw [hw_eq]; simp [ζ, hz])
    have hA0_eq : C ζ * P = A0 := by rw [← hw_eq, mul_comm]; exact hw
    have hP_ne : P ≠ 0 := fun h => hA0_ne (by simp [← hA0_eq, h])
    have hP_hom : P.IsHomogeneous 1 := by
      have : P = C ζ⁻¹ * A0 := by
        rw [← hA0_eq, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hζ_ne, map_one, one_mul]
      rw [this]; exact hA0_hom.C_mul ζ⁻¹
    have hP_dvd : P ∣ G0 := hfms_prod.dvd_iff_dvd_right.mp (Multiset.dvd_prod hPmem)
    refine Set.mem_biUnion (Multiset.mem_toFinset.mpr hPmem) ?_
    exact ⟨hP_hom, hP_ne, hP_dvd, ζ, hζ_ne, by rwa [hA0_eq]⟩
  refine Set.Finite.subset (factors.finite_toSet.biUnion fun P _ => ?_) hsub
  exact Set.Subsingleton.finite fun u₁ h₁ u₂ h₂ => huniq P u₁ u₂ h₁ h₂

private lemma finite_dvd_mkGtilde (G0 Q : Poly3) {Ft : Poly4} (hFt : Ft ≠ 0) :
    Set.Finite {u : Fin 3 → ℂ | Irreducible (mkGtilde G0 Q u) ∧ mkGtilde G0 Q u ∣ Ft} := by
  classical
  obtain ⟨fms, hfms_irr, hfms_prod⟩ := WfDvdMonoid.exists_factors Ft hFt
  let factors : Finset Poly4 := fms.toFinset
  have huniq : ∀ P : Poly4, ∀ u₁ u₂ : Fin 3 → ℂ,
      Associated (mkGtilde G0 Q u₁) P → Associated (mkGtilde G0 Q u₂) P → u₁ = u₂ := by
    intro P u₁ u₂ h1 h2
    rcases h1.trans h2.symm with ⟨w, hw⟩
    have hw_eq : (w : Poly4) = C (coeff 0 (w : Poly4)) :=
      totalDegree_eq_zero_iff_eq_C.mp (totalDegree_unit_eq_zero w.isUnit)
    rw [hw_eq, mul_comm] at hw
    have hc1 : coeff 0 (w : Poly4) = 1 := by
      have := congr_arg (coeff (Finsupp.single 3 3)) hw
      rw [coeff_C_mul, mkGtilde_coeff_w3, mkGtilde_coeff_w3, mul_one] at this
      exact this
    rw [hc1, map_one, one_mul] at hw
    have hto := congr_arg (fun F => (toWPoly F).coeff 2) hw
    have hc2 : ∀ u : Fin 3 → ℂ, (toWPoly (mkGtilde G0 Q u)).coeff 2 = linForm3 u := fun u => by
      have htoG : toWPoly (mkGtilde G0 Q u) =
          Polynomial.X ^ 3 + Polynomial.C (linForm3 u) * Polynomial.X ^ 2 +
            Polynomial.C Q * Polynomial.X + Polynomial.C G0 := by
        simp only [mkGtilde, map_add, map_mul, map_pow, toWPoly_lift3, toWPoly_X3]; ring
      rw [htoG]; simp [Polynomial.coeff_X_pow]
    rw [hc2, hc2] at hto
    exact linForm3_inj hto
  have hsub : {u : Fin 3 → ℂ | Irreducible (mkGtilde G0 Q u) ∧ mkGtilde G0 Q u ∣ Ft} ⊆
      ⋃ P ∈ (factors : Set Poly4), {u : Fin 3 → ℂ | Associated (mkGtilde G0 Q u) P} := by
    intro u ⟨hirr, hdvd⟩
    have hdvd_prod : mkGtilde G0 Q u ∣ fms.prod := hfms_prod.symm.dvd_iff_dvd_right.mp hdvd
    obtain ⟨P, hPmem, hGP⟩ :=
      Prime.exists_mem_multiset_dvd (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr) hdvd_prod
    have hPassoc : Associated (mkGtilde G0 Q u) P :=
      hirr.associated_of_dvd (hfms_irr P hPmem) hGP
    exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hPmem) hPassoc
  refine Set.Finite.subset (factors.finite_toSet.biUnion fun P _ => ?_) hsub
  exact Set.Subsingleton.finite fun u₁ h₁ u₂ h₂ => huniq P u₁ u₂ h₁ h₂

/-! ### Section 3: Explicit construction of the cubic in the normalized frame -/

private noncomputable def mkG0 (B1 C1 A2 C2 A3 B3 : ℂ) : Poly3 :=
  X 0 ^ 2 * (C B1 * X 1 + C C1 * X 2) +
  X 1 ^ 2 * (C A2 * X 0 + C C2 * X 2) +
  X 2 ^ 2 * (C A3 * X 0 + C B3 * X 1) -
  C (B1 + C1 + A2 + C2 + A3 + B3) * (X 0 * X 1 * X 2)

private lemma mkG0_isHomogeneous (B1 C1 A2 C2 A3 B3 : ℂ) :
    (mkG0 B1 C1 A2 C2 A3 B3).IsHomogeneous 3 := by
  have hx : ∀ i : Fin 3, (X i : Poly3).IsHomogeneous 1 := fun i => isHomogeneous_X ℂ i
  have hlin : ∀ (a b : ℂ) (i j : Fin 3), (C a * (X i : Poly3) + C b * X j).IsHomogeneous 1 :=
    fun a b i j => (isHomogeneous_C_mul_X a i).add (isHomogeneous_C_mul_X b j)
  have ht1 : (X 0 ^ 2 * (C B1 * X 1 + C C1 * X 2) : Poly3).IsHomogeneous 3 :=
    (isHomogeneous_X_pow (0 : Fin 3) 2).mul (hlin B1 C1 1 2)
  have ht2 : (X 1 ^ 2 * (C A2 * X 0 + C C2 * X 2) : Poly3).IsHomogeneous 3 :=
    (isHomogeneous_X_pow (1 : Fin 3) 2).mul (hlin A2 C2 0 2)
  have ht3 : (X 2 ^ 2 * (C A3 * X 0 + C B3 * X 1) : Poly3).IsHomogeneous 3 :=
    (isHomogeneous_X_pow (2 : Fin 3) 2).mul (hlin A3 B3 0 1)
  have ht4 : (C (B1 + C1 + A2 + C2 + A3 + B3) * (X 0 * X 1 * X 2) : Poly3).IsHomogeneous 3 :=
    (((hx 0).mul (hx 1)).mul (hx 2)).C_mul _
  exact isHomogeneous_sub' ((ht1.add ht2).add ht3) ht4

private noncomputable def q1Poly : Poly3 := X 0 * (X 1 - X 2)
private noncomputable def q2Poly : Poly3 := X 1 * (X 2 - X 0)

private noncomputable def mkQ (R1 R2 R3 R4 s1 s2 : ℂ) : Poly3 :=
  C R1 * X 0 ^ 2 + C R2 * X 1 ^ 2 + C R3 * X 2 ^ 2 +
    C (R4 - R1 - R2 - R3) * (X 0 * X 2) +
    C s1 * q1Poly + C s2 * q2Poly

private lemma mkQ_isHomogeneous (R1 R2 R3 R4 s1 s2 : ℂ) :
    (mkQ R1 R2 R3 R4 s1 s2).IsHomogeneous 2 := by
  have hx : ∀ i : Fin 3, (X i : Poly3).IsHomogeneous 1 := fun i => isHomogeneous_X ℂ i
  have h1 := isHomogeneous_C_mul_X_pow R1 (0 : Fin 3) 2
  have h2 := isHomogeneous_C_mul_X_pow R2 (1 : Fin 3) 2
  have h3 := isHomogeneous_C_mul_X_pow R3 (2 : Fin 3) 2
  have h4 := ((hx 0).mul (hx 2)).C_mul (R4 - R1 - R2 - R3)
  have h5 : (C s1 * q1Poly).IsHomogeneous 2 :=
    ((hx 0).mul (isHomogeneous_sub' (hx 1) (hx 2))).C_mul s1
  have h6 : (C s2 * q2Poly).IsHomogeneous 2 :=
    ((hx 1).mul (isHomogeneous_sub' (hx 2) (hx 0))).C_mul s2
  exact ((((h1.add h2).add h3).add h4).add h5).add h6

private lemma exists_avoid_four_lines (c m1 m2 : Fin 4 → ℂ)
    (hm : ∀ k : Fin 4, m1 k ≠ 0 ∨ m2 k ≠ 0) :
    ∃ s1 s2 : ℂ, ∀ k : Fin 4, c k + s1 * m1 k + s2 * m2 k ≠ 0 := by
  classical
  let badSlope : Finset ℂ := Finset.univ.biUnion fun k : Fin 4 =>
    if m2 k = 0 then ∅ else {-m1 k / m2 k}
  obtain ⟨σ, hσ⟩ := Infinite.exists_notMem_finset badSlope
  have hslope : ∀ k : Fin 4, m1 k + σ * m2 k ≠ 0 := by
    intro k hk
    by_cases hm2 : m2 k = 0
    · simp only [hm2, mul_zero, add_zero] at hk
      exact (hm k).elim (fun h => h hk) (fun h => h hm2)
    · apply hσ
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩
      simp only [hm2, ↓reduceIte, Finset.mem_singleton]
      rw [eq_div_iff hm2]
      linear_combination hk
  let badT : Finset ℂ := Finset.univ.image fun k : Fin 4 => -c k / (m1 k + σ * m2 k)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset badT
  refine ⟨t, t * σ, fun k hk => ht ?_⟩
  refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
  rw [div_eq_iff (hslope k)]
  linear_combination -hk

private noncomputable def hessForm (Ft Gt : Poly4) (p : Fin 4 → ℂ) (lam : ℂ)
    (v w : Fin 4 → ℂ) : ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (eval p (pderiv i (pderiv j Gt)) - lam * eval p (pderiv i (pderiv j Ft))) * v i * w j

private lemma hessForm_symm (Ft Gt : Poly4) (p : Fin 4 → ℂ) (lam : ℂ) (v w : Fin 4 → ℂ) :
    hessForm Ft Gt p lam v w = hessForm Ft Gt p lam w v := by
  simp only [hessForm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_comm_poly j i Gt, pderiv_comm_poly j i Ft]
  ring

private lemma hessForm_add_left (Ft Gt : Poly4) (p : Fin 4 → ℂ) (lam : ℂ)
    (v1 v2 w : Fin 4 → ℂ) :
    hessForm Ft Gt p lam (v1 + v2) w =
      hessForm Ft Gt p lam v1 w + hessForm Ft Gt p lam v2 w := by
  simp only [hessForm, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma hessForm_smul_left (Ft Gt : Poly4) (p : Fin 4 → ℂ) (lam c : ℂ)
    (v w : Fin 4 → ℂ) :
    hessForm Ft Gt p lam (c • v) w = c * hessForm Ft Gt p lam v w := by
  simp only [hessForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma hessForm_base_zero {Ft Gt : Poly4} {d : ℕ} (hFt : Ft.IsHomogeneous d)
    (hd : 1 ≤ d) (hGt : Gt.IsHomogeneous 3) (p : Fin 4 → ℂ) (lam : ℂ)
    {w : Fin 4 → ℂ} (hw : w ∈ TangentConeAt Ft Gt p) :
    hessForm Ft Gt p lam p w = 0 := by
  simp only [hessForm]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin 4,
      (∑ i : Fin 4, (eval p (pderiv i (pderiv j Gt)) -
        lam * eval p (pderiv i (pderiv j Ft))) * p i * w j) =
      (2 * eval p (pderiv j Gt) - lam * ((d - 1 : ℕ) : ℂ) * eval p (pderiv j Ft)) * w j := by
    intro j
    rw [← Finset.sum_mul]
    congr 1
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [euler_second hGt (by omega) p j, euler_second hFt hd p j]
    norm_num
  simp_rw [hterm, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hw.1, hw.2]
  simp

private lemma isNode_of_det_ne_zero {Ft Gt : Poly4} {d : ℕ} (hFt : Ft.IsHomogeneous d)
    (hd : 1 ≤ d) (hGt : Gt.IsHomogeneous 3) (p tau nu : Fin 4 → ℂ) (lam : ℂ)
    (hp0 : p ≠ 0) (hFp : eval p Ft = 0) (hGp : eval p Gt = 0)
    (hgrad_eq : ∀ i : Fin 4, eval p (pderiv i Gt) = lam * eval p (pderiv i Ft))
    (hgrad_ne : ∃ i : Fin 4, eval p (pderiv i Ft) ≠ 0)
    (htau : (∑ i : Fin 4, eval p (pderiv i Ft) * tau i) = 0)
    (hnu : (∑ i : Fin 4, eval p (pderiv i Ft) * nu i) = 0)
    (hspan : ∀ v : Fin 4 → ℂ, (∑ i : Fin 4, eval p (pderiv i Ft) * v i) = 0 →
      ∃ ce ct cn : ℂ, v = ce • p + ct • tau + cn • nu)
    (hdet : hessForm Ft Gt p lam tau tau * hessForm Ft Gt p lam nu nu -
      hessForm Ft Gt p lam tau nu ^ 2 ≠ 0) :
    IsNodeOfIntersection Ft Gt p := by
  have hmem_of : ∀ u : Fin 4 → ℂ,
      (∑ i : Fin 4, eval p (pderiv i Ft) * u i) = 0 → u ∈ TangentConeAt Ft Gt p := by
    intro u hu
    refine ⟨hu, ?_⟩
    simp_rw [hgrad_eq, mul_assoc, ← Finset.mul_sum, hu, mul_zero]
  refine ⟨hp0, hFp, hGp, Or.inl hgrad_ne, ⟨-lam, 1, Or.inr one_ne_zero, fun i => ?_⟩, ?_⟩
  · rw [hgrad_eq i]; ring
  · intro a b hab hdep v hv hall
    rcases hgrad_ne with ⟨i0, hi0⟩
    have ha : a = -b * lam := by
      have h := hdep i0
      rw [hgrad_eq i0] at h
      have h' : (a + b * lam) * eval p (pderiv i0 Ft) = 0 := by linear_combination h
      have h0 := (mul_eq_zero.mp h').resolve_right hi0
      linear_combination h0
    have hb : b ≠ 0 := fun hb0 => by
      have ha0 : a = 0 := by simp [ha, hb0]
      exact hab.elim (fun h => h ha0) (fun h => h hb0)
    have hB0 : ∀ w ∈ TangentConeAt Ft Gt p, hessForm Ft Gt p lam v w = 0 := by
      intro w hw
      have h := hall w hw
      have hscale :
          (∑ i : Fin 4, ∑ j : Fin 4,
            (a * eval p (pderiv i (pderiv j Ft)) +
              b * eval p (pderiv i (pderiv j Gt))) * v i * w j) =
          b * hessForm Ft Gt p lam v w := by
        rw [ha]
        simp only [hessForm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hscale] at h
      exact (mul_eq_zero.mp h).resolve_left hb
    obtain ⟨ce, ct, cn, hv_eq⟩ := hspan v hv.1
    have htau_m := hmem_of tau htau
    have hnu_m := hmem_of nu hnu
    have heq1 : ct * hessForm Ft Gt p lam tau tau + cn * hessForm Ft Gt p lam tau nu = 0 := by
      have h := hB0 tau htau_m
      rw [hv_eq, hessForm_add_left, hessForm_add_left, hessForm_smul_left,
        hessForm_smul_left, hessForm_smul_left,
        hessForm_base_zero hFt hd hGt p lam htau_m,
        hessForm_symm Ft Gt p lam nu tau] at h
      simpa using h
    have heq2 : ct * hessForm Ft Gt p lam tau nu + cn * hessForm Ft Gt p lam nu nu = 0 := by
      have h := hB0 nu hnu_m
      rw [hv_eq, hessForm_add_left, hessForm_add_left, hessForm_smul_left,
        hessForm_smul_left, hessForm_smul_left,
        hessForm_base_zero hFt hd hGt p lam hnu_m] at h
      simpa using h
    have hct : ct = 0 := by
      apply (mul_eq_zero.mp (_ : ct * _ = 0)).resolve_right hdet
      linear_combination
        hessForm Ft Gt p lam nu nu * heq1 - hessForm Ft Gt p lam tau nu * heq2
    have hcn : cn = 0 := by
      apply (mul_eq_zero.mp (_ : cn * _ = 0)).resolve_right hdet
      linear_combination
        hessForm Ft Gt p lam tau tau * heq2 - hessForm Ft Gt p lam tau nu * heq1
    exact ⟨ce, by simp [hv_eq, hct, hcn]⟩

private lemma pderiv_mkGtilde_castSucc (G0 Q : Poly3) (u : Fin 3 → ℂ) (i : Fin 3) :
    pderiv i.castSucc (mkGtilde G0 Q u) =
      lift3 (pderiv i G0) + X 3 * lift3 (pderiv i Q) +
        X 3 ^ 2 * lift3 (pderiv i (linForm3 u)) := by
  have hne : (3 : Fin 4) ≠ i.castSucc := by fin_cases i <;> intro h <;> cases h
  simp [mkGtilde, pderiv_lift3_castSucc, pderiv_X_of_ne hne]

private lemma pderiv_mkGtilde_last (G0 Q : Poly3) (u : Fin 3 → ℂ) :
    pderiv 3 (mkGtilde G0 Q u) =
      lift3 Q + 2 * X 3 * lift3 (linForm3 u) + 3 * X 3 ^ 2 := by
  simp only [mkGtilde, map_add, pderiv_mul, pderiv_pow, pderiv_lift3_last, pderiv_X_self]
  ring

private lemma eval_pderiv2_mkGtilde_at_w0 (G0 Q : Poly3) (u : Fin 3 → ℂ)
    {p : Fin 4 → ℂ} (hp3 : p 3 = 0) :
    let p3 : Fin 3 → ℂ := fun i => p i.castSucc
    (∀ i j : Fin 3,
      eval p (pderiv i.castSucc (pderiv j.castSucc (mkGtilde G0 Q u))) =
        eval p3 (pderiv i (pderiv j G0))) ∧
    (∀ i : Fin 3,
      eval p (pderiv i.castSucc (pderiv 3 (mkGtilde G0 Q u))) =
        eval p3 (pderiv i Q)) ∧
    (∀ i : Fin 3,
      eval p (pderiv 3 (pderiv i.castSucc (mkGtilde G0 Q u))) =
        eval p3 (pderiv i Q)) ∧
    eval p (pderiv 3 (pderiv 3 (mkGtilde G0 Q u))) = 2 * eval p3 (linForm3 u) := by
  intro p3
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have hne : (3 : Fin 4) ≠ i.castSucc := by fin_cases i <;> intro h <;> cases h
    rw [pderiv_mkGtilde_castSucc]
    simp [pderiv_lift3_castSucc, pderiv_X_of_ne hne, hp3, eval_lift3, p3]
  · intro i
    have hne : (3 : Fin 4) ≠ i.castSucc := by fin_cases i <;> intro h <;> cases h
    rw [pderiv_mkGtilde_last]
    simp [pderiv_lift3_castSucc, pderiv_X_of_ne hne, hp3, eval_lift3, p3]
  · intro i
    rw [pderiv_comm_poly, pderiv_mkGtilde_last]
    have hne : (3 : Fin 4) ≠ i.castSucc := by fin_cases i <;> intro h <;> cases h
    simp [pderiv_lift3_castSucc, pderiv_X_of_ne hne, hp3, eval_lift3, p3]
  · have hlast' : pderiv 3 (mkGtilde G0 Q u) =
        lift3 Q + C 2 * X 3 * lift3 (linForm3 u) + C 3 * X 3 ^ 2 := by
      rw [pderiv_mkGtilde_last, map_ofNat C 2, map_ofNat C 3]
    rw [hlast']
    simp [pderiv_lift3_last, hp3, eval_lift3]; ring

private lemma hessForm_tau_tau_indep (Ft : Poly4) (G0 Q : Poly3) (u : Fin 3 → ℂ)
    {p tau : Fin 4 → ℂ} (hp3 : p 3 = 0) (htau3 : tau 3 = 0) (lam : ℂ) :
    hessForm Ft (mkGtilde G0 Q u) p lam tau tau =
      hessForm Ft (mkGtilde G0 0 0) p lam tau tau := by
  obtain ⟨h1, _, _, _⟩ := eval_pderiv2_mkGtilde_at_w0 G0 Q u hp3
  obtain ⟨h1', _, _, _⟩ := eval_pderiv2_mkGtilde_at_w0 G0 0 0 hp3
  have hex3 : ∀ i : Fin 4, i ≠ 3 → ∃ i' : Fin 3, i'.castSucc = i := fun i hi => by
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact absurd rfl hi
  simp only [hessForm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i = 3
  · simp [hi, htau3]
  · by_cases hj : j = 3
    · simp [hj, htau3]
    · rcases hex3 i hi with ⟨i', rfl⟩
      rcases hex3 j hj with ⟨j', rfl⟩
      rw [h1 i' j', h1' i' j']

private lemma hessForm_tau_nu_formula (Ft : Poly4) (G0 : Poly3)
    (R1 R2 R3 R4 s1 s2 : ℂ) (u : Fin 3 → ℂ)
    {p tau nu : Fin 4 → ℂ} (hp3 : p 3 = 0) (htau3 : tau 3 = 0) (hnu3 : nu 3 = 1) (lam : ℂ) :
    let p3 : Fin 3 → ℂ := fun i => p i.castSucc
    hessForm Ft (mkGtilde G0 (mkQ R1 R2 R3 R4 s1 s2) u) p lam tau nu =
      hessForm Ft (mkGtilde G0 (mkQ R1 R2 R3 R4 0 0) 0) p lam tau nu +
        s1 * (∑ i : Fin 3, eval p3 (pderiv i q1Poly) * tau i.castSucc) +
        s2 * (∑ i : Fin 3, eval p3 (pderiv i q2Poly) * tau i.castSucc) := by
  intro p3
  obtain ⟨h1, h2, _, _⟩ := eval_pderiv2_mkGtilde_at_w0 G0 (mkQ R1 R2 R3 R4 s1 s2) u hp3
  obtain ⟨h1', h2', _, _⟩ := eval_pderiv2_mkGtilde_at_w0 G0 (mkQ R1 R2 R3 R4 0 0) 0 hp3
  have hQdiff : ∀ i : Fin 3,
      eval p3 (pderiv i (mkQ R1 R2 R3 R4 s1 s2)) =
        eval p3 (pderiv i (mkQ R1 R2 R3 R4 0 0)) +
          s1 * eval p3 (pderiv i q1Poly) + s2 * eval p3 (pderiv i q2Poly) := by
    intro i
    simp only [mkQ, map_add, pderiv_C_mul, eval_mul, eval_C, zero_mul, add_zero]
  have hl3 : (Fin.last 3 : Fin 4) = 3 := rfl
  simp only [hessForm]
  have hsplit : ∀ Gt : Poly4,
      (∑ i : Fin 4, ∑ j : Fin 4,
        (eval p (pderiv i (pderiv j Gt)) - lam * eval p (pderiv i (pderiv j Ft))) * tau i * nu j) =
      ∑ i : Fin 3, ∑ j : Fin 4,
        (eval p (pderiv i.castSucc (pderiv j Gt)) -
          lam * eval p (pderiv i.castSucc (pderiv j Ft))) * tau i.castSucc * nu j := fun Gt => by
    rw [Fin.sum_univ_castSucc, hl3]; simp [htau3]
  rw [hsplit, hsplit]
  have hrow : ∀ i : Fin 3,
      (∑ j : Fin 4,
        (eval p (pderiv i.castSucc (pderiv j (mkGtilde G0 (mkQ R1 R2 R3 R4 s1 s2) u))) -
          lam * eval p (pderiv i.castSucc (pderiv j Ft))) * tau i.castSucc * nu j) =
      (∑ j : Fin 4,
        (eval p (pderiv i.castSucc (pderiv j (mkGtilde G0 (mkQ R1 R2 R3 R4 0 0) 0))) -
          lam * eval p (pderiv i.castSucc (pderiv j Ft))) * tau i.castSucc * nu j) +
        s1 * (eval p3 (pderiv i q1Poly) * tau i.castSucc) +
        s2 * (eval p3 (pderiv i q2Poly) * tau i.castSucc) := by
    intro i
    rw [Fin.sum_univ_castSucc (n := 3), Fin.sum_univ_castSucc (n := 3), hl3]
    have hsame :
        (∑ j : Fin 3,
          (eval p (pderiv i.castSucc (pderiv j.castSucc (mkGtilde G0 (mkQ R1 R2 R3 R4 s1 s2) u))) -
            lam * eval p (pderiv i.castSucc (pderiv j.castSucc Ft))) *
            tau i.castSucc * nu j.castSucc) =
        (∑ j : Fin 3,
          (eval p (pderiv i.castSucc (pderiv j.castSucc (mkGtilde G0 (mkQ R1 R2 R3 R4 0 0) 0))) -
            lam * eval p (pderiv i.castSucc (pderiv j.castSucc Ft))) *
            tau i.castSucc * nu j.castSucc) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h1 i j, h1' i j]
    rw [hsame, h2 i, h2' i, hnu3, hQdiff i]
    ring
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma hessForm_nu_nu_formula (Ft : Poly4) (G0 Q : Poly3) (u : Fin 3 → ℂ)
    {p nu : Fin 4 → ℂ} (hp3 : p 3 = 0) (hnu3 : nu 3 = 1) (lam : ℂ) :
    hessForm Ft (mkGtilde G0 Q u) p lam nu nu =
      hessForm Ft (mkGtilde G0 Q 0) p lam nu nu +
        2 * eval (fun i : Fin 3 => p i.castSucc) (linForm3 u) := by
  have hdiff : ∀ i j : Fin 4,
      eval p (pderiv i (pderiv j (mkGtilde G0 Q u))) -
        eval p (pderiv i (pderiv j (mkGtilde G0 Q 0))) =
      if i = 3 ∧ j = 3 then 2 * eval (fun m : Fin 3 => p m.castSucc) (linForm3 u) else 0 := by
    obtain ⟨h1, h2, h3, h4⟩ := eval_pderiv2_mkGtilde_at_w0 G0 Q u hp3
    obtain ⟨h1', h2', h3', h4'⟩ := eval_pderiv2_mkGtilde_at_w0 G0 Q 0 hp3
    have hlin0 : eval (fun m : Fin 3 => p m.castSucc) (linForm3 0) = 0 := by simp [linForm3]
    have hcast : ∀ a : Fin 4, a ≠ 3 → ∃ a' : Fin 3, a'.castSucc = a := fun a ha => by
      fin_cases a
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact absurd rfl ha
    intro i j
    by_cases hi : i = 3
    · subst hi
      by_cases hj : j = 3
      · subst hj; simp [h4, h4', hlin0]
      · rcases hcast j hj with ⟨j', rfl⟩; simp [hj, h3 j', h3' j']
    · rcases hcast i hi with ⟨i', rfl⟩
      by_cases hj : j = 3
      · subst hj; simp [hi, h2 i', h2' i']
      · rcases hcast j hj with ⟨j', rfl⟩; simp [hi, h1 i' j', h1' i' j']
  suffices hsub :
      hessForm Ft (mkGtilde G0 Q u) p lam nu nu -
        hessForm Ft (mkGtilde G0 Q 0) p lam nu nu =
      2 * eval (fun i : Fin 3 => p i.castSucc) (linForm3 u) by linear_combination hsub
  simp only [hessForm, ← Finset.sum_sub_distrib]
  have hterm : ∀ i j : Fin 4,
      (eval p (pderiv i (pderiv j (mkGtilde G0 Q u))) - lam * eval p (pderiv i (pderiv j Ft))) *
          nu i * nu j -
        (eval p (pderiv i (pderiv j (mkGtilde G0 Q 0))) - lam * eval p (pderiv i (pderiv j Ft))) *
          nu i * nu j =
      (if i = 3 ∧ j = 3 then 2 * eval (fun m : Fin 3 => p m.castSucc) (linForm3 u) else 0) *
        nu i * nu j := fun i j => by rw [← hdiff i j]; ring
  simp_rw [hterm]
  simp [Fin.sum_univ_four, hnu3]

private lemma eval_mkG0_and_grad (B1 C1 A2 C2 A3 B3 : ℂ) :
    let G0 := mkG0 B1 C1 A2 C2 A3 B3
    let e3_4 : Fin 3 → ℂ := ![1, 1, 1]
    eval e3_1 G0 = 0 ∧ eval e3_2 G0 = 0 ∧ eval e3_3 G0 = 0 ∧ eval e3_4 G0 = 0 ∧
    (eval e3_1 (pderiv 0 G0) = 0 ∧ eval e3_1 (pderiv 1 G0) = B1 ∧ eval e3_1 (pderiv 2 G0) = C1) ∧
    (eval e3_2 (pderiv 0 G0) = A2 ∧ eval e3_2 (pderiv 1 G0) = 0 ∧ eval e3_2 (pderiv 2 G0) = C2) ∧
    (eval e3_3 (pderiv 0 G0) = A3 ∧ eval e3_3 (pderiv 1 G0) = B3 ∧ eval e3_3 (pderiv 2 G0) = 0) ∧
    (eval e3_4 (pderiv 0 G0) = B1 + C1 - C2 - B3 ∧
      eval e3_4 (pderiv 1 G0) = A2 + C2 - C1 - A3 ∧
      eval e3_4 (pderiv 2 G0) = A3 + B3 - B1 - A2) := by
  have h10 : (1 : Fin 3) ≠ 0 := by intro h; cases h
  have h20 : (2 : Fin 3) ≠ 0 := by intro h; cases h
  have h01 : (0 : Fin 3) ≠ 1 := by intro h; cases h
  have h21 : (2 : Fin 3) ≠ 1 := by intro h; cases h
  have h02 : (0 : Fin 3) ≠ 2 := by intro h; cases h
  have h12 : (1 : Fin 3) ≠ 2 := by intro h; cases h
  have hd0 : pderiv 0 (mkG0 B1 C1 A2 C2 A3 B3) =
      2 * X 0 * (C B1 * X 1 + C C1 * X 2) + X 1 ^ 2 * C A2 + X 2 ^ 2 * C A3 -
        C (B1 + C1 + A2 + C2 + A3 + B3) * (X 1 * X 2) := by
    simp only [mkG0, sq, map_sub, map_add, pderiv_mul,
      pderiv_X_self, pderiv_X_of_ne h10, pderiv_X_of_ne h20, pderiv_C]
    ring
  have hd1 : pderiv 1 (mkG0 B1 C1 A2 C2 A3 B3) =
      X 0 ^ 2 * C B1 + 2 * X 1 * (C A2 * X 0 + C C2 * X 2) + X 2 ^ 2 * C B3 -
        C (B1 + C1 + A2 + C2 + A3 + B3) * (X 0 * X 2) := by
    simp only [mkG0, sq, map_sub, map_add, pderiv_mul,
      pderiv_X_self, pderiv_X_of_ne h01, pderiv_X_of_ne h21, pderiv_C]
    ring
  have hd2 : pderiv 2 (mkG0 B1 C1 A2 C2 A3 B3) =
      X 0 ^ 2 * C C1 + X 1 ^ 2 * C C2 + 2 * X 2 * (C A3 * X 0 + C B3 * X 1) -
        C (B1 + C1 + A2 + C2 + A3 + B3) * (X 0 * X 1) := by
    simp only [mkG0, sq, map_sub, map_add, pderiv_mul,
      pderiv_X_self, pderiv_X_of_ne h02, pderiv_X_of_ne h12, pderiv_C]
    ring
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp [mkG0, e3_1]
  · simp [mkG0, e3_2]
  · simp [mkG0, e3_3]
  · simp [mkG0]; ring
  · simp [hd0, e3_1]
  · simp [hd1, e3_1]
  · simp [hd2, e3_1]
  · simp [hd0, e3_2]
  · simp [hd1, e3_2]
  · simp [hd2, e3_2]
  · simp [hd0, e3_3]
  · simp [hd1, e3_3]
  · simp [hd2, e3_3]
  · simp [hd0]; ring
  · simp [hd1]; ring
  · simp [hd2]; ring

private lemma normalized_frame_cubic {Ft : Poly4} {d : ℕ} (hd1 : 1 ≤ d)
    (hFt : Ft.IsHomogeneous d) (hFt_ne : Ft ≠ 0)
    (hF1 : eval e1 Ft = 0) (hF2 : eval e2 Ft = 0)
    (hF3 : eval e3 Ft = 0) (hF4 : eval e4 Ft = 0)
    (hbeta1 : eval e1 (pderiv 1 Ft) ≠ 0)
    (halpha2 : eval e2 (pderiv 0 Ft) ≠ 0)
    (hdet12 :
      (eval e1 (pderiv 1 Ft) + eval e1 (pderiv 2 Ft)) *
        (eval e2 (pderiv 0 Ft) + eval e2 (pderiv 2 Ft)) -
      eval e1 (pderiv 2 Ft) * eval e2 (pderiv 2 Ft) ≠ 0)
    (hdet34 : eval e3 (pderiv 1 Ft) * eval e4 (pderiv 1 Ft) -
      eval e3 (pderiv 0 Ft) * eval e4 (pderiv 0 Ft) ≠ 0) :
    ∃ Gt : Poly4, Gt.IsHomogeneous 3 ∧ Irreducible Gt ∧ ¬ (Gt ∣ Ft) ∧
      IsNodeOfIntersection Ft Gt e1 ∧ IsNodeOfIntersection Ft Gt e2 ∧
      IsNodeOfIntersection Ft Gt e3 ∧ IsNodeOfIntersection Ft Gt e4 := by
  classical
  let b1 := eval e1 (pderiv 1 Ft); let g1 := eval e1 (pderiv 2 Ft); let r1 := eval e1 (pderiv 3 Ft)
  let a2 := eval e2 (pderiv 0 Ft); let g2 := eval e2 (pderiv 2 Ft); let r2 := eval e2 (pderiv 3 Ft)
  let a3 := eval e3 (pderiv 0 Ft); let b3 := eval e3 (pderiv 1 Ft); let r3 := eval e3 (pderiv 3 Ft)
  let a4 := eval e4 (pderiv 0 Ft); let b4 := eval e4 (pderiv 1 Ft)
  let g4 := eval e4 (pderiv 2 Ft); let r4 := eval e4 (pderiv 3 Ft)
  have he1 : eval e1 (pderiv 0 Ft) = 0 := by
    have h := euler_first hFt e1; rw [hF1, mul_zero] at h
    simpa [Fin.sum_univ_four, e1] using h
  have he2 : eval e2 (pderiv 1 Ft) = 0 := by
    have h := euler_first hFt e2; rw [hF2, mul_zero] at h
    simpa [Fin.sum_univ_four, e2] using h
  have he3 : eval e3 (pderiv 2 Ft) = 0 := by
    have h := euler_first hFt e3; rw [hF3, mul_zero] at h
    simpa [Fin.sum_univ_four, e3] using h
  have he4 : a4 + b4 + g4 = 0 := by
    have h := euler_first hFt e4; rw [hF4, mul_zero] at h
    simp only [Fin.sum_univ_four, e4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_one, mul_zero, add_zero] at h
    exact h
  have hg3_ne : a3 ≠ 0 ∨ b3 ≠ 0 := by
    by_contra h; push Not at h; exact hdet34 (by simp [a3, b3, h.1, h.2])
  have hg4_ne : a4 ≠ 0 ∨ b4 ≠ 0 := by
    by_contra h; push Not at h; exact hdet34 (by simp [a4, b4, h.1, h.2])
  -- Step 1: Choose nonzero multipliers lam1, lam2, lam3, lam4
  let det34 : ℂ := b3 * b4 - a3 * a4
  have hdet : det34 ≠ 0 := hdet34
  let f3_1 : ℂ := (b1 + g1) * b4 + g1 * a4
  let f3_2 : ℂ := -(g2 * b4 + (a2 + g2) * a4)
  let f4_1 : ℂ := -(b3 * g1 + a3 * (b1 + g1))
  let f4_2 : ℂ := b3 * (a2 + g2) + a3 * g2
  have hf3_ne : f3_1 ≠ 0 ∨ f3_2 ≠ 0 := by
    by_contra h; push Not at h
    rcases h with ⟨h1, h2⟩
    have ha40 : a4 * ((b1 + g1) * (a2 + g2) - g1 * g2) = 0 := by
      linear_combination -g2 * h1 - (b1 + g1) * h2
    have hb40 : b4 * ((b1 + g1) * (a2 + g2) - g1 * g2) = 0 := by
      linear_combination (a2 + g2) * h1 + g1 * h2
    exact hg4_ne.elim (fun h => h ((mul_eq_zero.mp ha40).resolve_right hdet12))
      (fun h => h ((mul_eq_zero.mp hb40).resolve_right hdet12))
  have hf4_ne : f4_1 ≠ 0 ∨ f4_2 ≠ 0 := by
    by_contra h; push Not at h
    rcases h with ⟨h1, h2⟩
    have ha30 : a3 * ((b1 + g1) * (a2 + g2) - g1 * g2) = 0 := by
      linear_combination -(a2 + g2) * h1 - g1 * h2
    have hb30 : b3 * ((b1 + g1) * (a2 + g2) - g1 * g2) = 0 := by
      linear_combination g2 * h1 + (b1 + g1) * h2
    exact hg3_ne.elim (fun h => h ((mul_eq_zero.mp ha30).resolve_right hdet12))
      (fun h => h ((mul_eq_zero.mp hb30).resolve_right hdet12))
  obtain ⟨lam1, lam2, hlam12⟩ := exists_avoid_four_lines 0
    ![1, 0, f3_1, f4_1] ![0, 1, f3_2, f4_2]
    (fun k => by fin_cases k <;> simp [hf3_ne, hf4_ne])
  have hlam1 : lam1 ≠ 0 := by simpa using hlam12 0
  have hlam2 : lam2 ≠ 0 := by simpa using hlam12 1
  let lam3 : ℂ := (lam1 * f3_1 + lam2 * f3_2) / det34
  let lam4 : ℂ := (lam1 * f4_1 + lam2 * f4_2) / det34
  have hlam3 : lam3 ≠ 0 := div_ne_zero (by simpa using hlam12 2) hdet
  have hlam4 : lam4 ≠ 0 := div_ne_zero (by simpa using hlam12 3) hdet
  have hcompat1 : (b1 + g1) * lam1 - g2 * lam2 - b3 * lam3 = a4 * lam4 := by
    apply mul_right_cancel₀ hdet
    simp only [lam3, lam4, sub_mul, mul_assoc, div_mul_cancel₀ _ hdet]
    simp only [f3_1, f3_2, f4_1, f4_2, det34]; ring
  have hcompat2 : (a2 + g2) * lam2 - g1 * lam1 - a3 * lam3 = b4 * lam4 := by
    apply mul_right_cancel₀ hdet
    simp only [lam3, lam4, sub_mul, mul_assoc, div_mul_cancel₀ _ hdet]
    simp only [f3_1, f3_2, f4_1, f4_2, det34]; ring
  have hcompat3 : (a3 + b3) * lam3 - b1 * lam1 - a2 * lam2 = g4 * lam4 := by
    have hg4 : g4 = -(a4 + b4) := by linear_combination he4
    rw [hg4]; linear_combination -(hcompat1 + hcompat2)
  -- Step 2: Build G0 and verify squarefreeness hypotheses
  let G0 : Poly3 := mkG0 (lam1 * b1) (lam1 * g1) (lam2 * a2) (lam2 * g2) (lam3 * a3) (lam3 * b3)
  have hG0_hom : G0.IsHomogeneous 3 := mkG0_isHomogeneous _ _ _ _ _ _
  obtain ⟨hG0_1, hG0_2, hG0_3, hG0_4,
    ⟨hdG0_10, hdG0_11, hdG0_12⟩, ⟨hdG0_20, hdG0_21, hdG0_22⟩,
    ⟨hdG0_30, hdG0_31, hdG0_32⟩, ⟨hdG0_40, hdG0_41, hdG0_42⟩⟩ :=
    eval_mkG0_and_grad (lam1 * b1) (lam1 * g1) (lam2 * a2) (lam2 * g2) (lam3 * a3) (lam3 * b3)
  have hG0_ne : G0 ≠ 0 := fun h =>
    mul_ne_zero hlam1 hbeta1 (by simpa [G0, h] using hdG0_11.symm)
  have hG0_eval3 : ∀ k : Fin 3, eval (![e3_1, e3_2, e3_3] k) G0 = 0 := by
    intro k; fin_cases k
    · exact hG0_1
    · exact hG0_2
    · exact hG0_3
  have hG0_grad3 : ∀ k : Fin 3,
      ∃ i : Fin 3, eval (![e3_1, e3_2, e3_3] k) (pderiv i G0) ≠ 0 := by
    intro k; fin_cases k
    · exact ⟨1, by change eval e3_1 (pderiv 1 G0) ≠ 0; rw [hdG0_11]; exact mul_ne_zero hlam1 hbeta1⟩
    · exact ⟨0, by change eval e3_2 (pderiv 0 G0) ≠ 0; rw [hdG0_20]; exact mul_ne_zero hlam2 halpha2⟩
    · rcases hg3_ne with ha3 | hb3
      · exact ⟨0, by change eval e3_3 (pderiv 0 G0) ≠ 0; rw [hdG0_30]; exact mul_ne_zero hlam3 ha3⟩
      · exact ⟨1, by change eval e3_3 (pderiv 1 G0) ≠ 0; rw [hdG0_31]; exact mul_ne_zero hlam3 hb3⟩
  -- Step 3: Define tangent bases (tau_k, nu_k) at e1, e2, e3, e4
  let tau1 : Fin 4 → ℂ := ![0, -g1, b1, 0]
  let tau2 : Fin 4 → ℂ := ![-g2, 0, a2, 0]
  let tau3 : Fin 4 → ℂ := ![-b3, a3, 0, 0]
  let tau4 : Fin 4 → ℂ := ![-b4, a4, 0, 0]
  let nu1 : Fin 4 → ℂ := ![0, -r1 / b1, 0, 1]
  let nu2 : Fin 4 → ℂ := ![-r2 / a2, 0, 0, 1]
  let nu3 : Fin 4 → ℂ := if a3 ≠ 0 then ![-r3 / a3, 0, 0, 1] else ![0, -r3 / b3, 0, 1]
  let nu4 : Fin 4 → ℂ := if a4 ≠ 0 then ![-r4 / a4, 0, 0, 1] else ![0, -r4 / b4, 0, 1]
  let pts : Fin 4 → (Fin 4 → ℂ) := ![e1, e2, e3, e4]
  let taus : Fin 4 → (Fin 4 → ℂ) := ![tau1, tau2, tau3, tau4]
  let nus : Fin 4 → (Fin 4 → ℂ) := ![nu1, nu2, nu3, nu4]
  let lams : Fin 4 → ℂ := ![lam1, lam2, lam3, lam4]
  let R1 := lam1 * r1; let R2 := lam2 * r2; let R3 := lam3 * r3; let R4 := lam4 * r4
  -- Step 4: Choose (s1, s2) so B_k(tau_k, nu_k) != 0 for all k
  let m1Fn (k : Fin 4) : ℂ :=
    ∑ i : Fin 3, eval (fun j : Fin 3 => pts k j.castSucc) (pderiv i q1Poly) * (taus k) i.castSucc
  let m2Fn (k : Fin 4) : ℂ :=
    ∑ i : Fin 3, eval (fun j : Fin 3 => pts k j.castSucc) (pderiv i q2Poly) * (taus k) i.castSucc
  have hdq1 : pderiv 0 q1Poly = X 1 - X 2 ∧ pderiv 1 q1Poly = X 0 ∧ pderiv 2 q1Poly = -X 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [q1Poly]
  have hdq2 : pderiv 0 q2Poly = -X 1 ∧ pderiv 1 q2Poly = X 2 - X 0 ∧ pderiv 2 q2Poly = X 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [q2Poly]
  have hm_ne : ∀ k : Fin 4, m1Fn k ≠ 0 ∨ m2Fn k ≠ 0 := by
    intro k; fin_cases k
    · change m1Fn 0 ≠ 0 ∨ m2Fn 0 ≠ 0
      have h1 : m1Fn 0 = -(g1 + b1) := by
        simp [m1Fn, Fin.sum_univ_three, hdq1, pts, taus, e1, tau1]; ring
      have h2 : m2Fn 0 = g1 := by
        simp [m2Fn, Fin.sum_univ_three, hdq2, pts, taus, e1, tau1]
      rw [h1, h2]; by_contra h; push Not at h
      exact hbeta1 (by linear_combination -h.1 - h.2)
    · change m1Fn 1 ≠ 0 ∨ m2Fn 1 ≠ 0
      have h1 : m1Fn 1 = -g2 := by
        simp [m1Fn, Fin.sum_univ_three, hdq1, pts, taus, e2, tau2]
      have h2 : m2Fn 1 = g2 + a2 := by
        simp [m2Fn, Fin.sum_univ_three, hdq2, pts, taus, e2, tau2]
      rw [h1, h2]; by_contra h; push Not at h
      exact halpha2 (by linear_combination h.1 + h.2)
    · change m1Fn 2 ≠ 0 ∨ m2Fn 2 ≠ 0
      have h1 : m1Fn 2 = b3 := by
        simp [m1Fn, Fin.sum_univ_three, hdq1, pts, taus, e3, tau3]
      have h2 : m2Fn 2 = a3 := by
        simp [m2Fn, Fin.sum_univ_three, hdq2, pts, taus, e3, tau3]
      rw [h1, h2]; exact hg3_ne.symm
    · change m1Fn 3 ≠ 0 ∨ m2Fn 3 ≠ 0
      have h1 : m1Fn 3 = a4 := by
        simp [m1Fn, Fin.sum_univ_three, hdq1, pts, taus, e4, tau4]
      have h2 : m2Fn 3 = b4 := by
        simp [m2Fn, Fin.sum_univ_three, hdq2, pts, taus, e4, tau4]
      rw [h1, h2]; exact hg4_ne
  let cBase (k : Fin 4) : ℂ :=
    hessForm Ft (mkGtilde G0 (mkQ R1 R2 R3 R4 0 0) 0) (pts k) (lams k) (taus k) (nus k)
  obtain ⟨s1, s2, hs12⟩ := exists_avoid_four_lines cBase m1Fn m2Fn hm_ne
  let Q : Poly3 := mkQ R1 R2 R3 R4 s1 s2
  have hQ_hom : Q.IsHomogeneous 2 := mkQ_isHomogeneous R1 R2 R3 R4 s1 s2
  -- Step 5: Choose u = ![t, 2t, 4t] outside finite reducible/divisor loci and <= 4 Hessian points
  let uVec (t : ℂ) : Fin 3 → ℂ := ![t, 2 * t, 4 * t]
  have huVec_inj : Function.Injective uVec := fun t1 t2 h => by
    simpa [uVec] using congr_fun h 0
  have hfin_red : Set.Finite {t : ℂ | ¬ Irreducible (mkGtilde G0 Q (uVec t))} :=
    (finite_reducible_mkGtilde hG0_hom hG0_ne hQ_hom hG0_eval3 hG0_grad3).preimage
      huVec_inj.injOn
  have hfin_dvd : Set.Finite
      {t : ℂ | Irreducible (mkGtilde G0 Q (uVec t)) ∧ mkGtilde G0 Q (uVec t) ∣ Ft} :=
    (finite_dvd_mkGtilde G0 Q hFt_ne).preimage huVec_inj.injOn
  let slopeK : Fin 4 → ℂ := ![1, 2, 4, 7]
  have hslope_pos : ∀ k : Fin 4, slopeK k ≠ 0 := fun k => by fin_cases k <;> simp [slopeK]
  have hlin_eval : ∀ (k : Fin 4) (t : ℂ),
      eval (fun i : Fin 3 => pts k i.castSucc) (linForm3 (uVec t)) = slopeK k * t := by
    intro k t
    fin_cases k
    · simp [linForm3, uVec, pts, e1, slopeK]
    · simp [linForm3, uVec, pts, e2, slopeK]
    · simp [linForm3, uVec, pts, e3, slopeK]
    · simp [linForm3, uVec, pts, e4, slopeK]; ring
  let aHess (k : Fin 4) : ℂ := hessForm Ft (mkGtilde G0 0 0) (pts k) (lams k) (taus k) (taus k)
  let dHess (k : Fin 4) : ℂ := hessForm Ft (mkGtilde G0 Q 0) (pts k) (lams k) (nus k) (nus k)
  let bHess (k : Fin 4) : ℂ := cBase k + s1 * m1Fn k + s2 * m2Fn k
  have hfin_hess : ∀ k : Fin 4,
      Set.Finite {t : ℂ | aHess k * (dHess k + 2 * (slopeK k * t)) - bHess k ^ 2 = 0} := by
    intro k
    by_cases hak : aHess k = 0
    · have hempty : {t : ℂ | aHess k * (dHess k + 2 * (slopeK k * t)) - bHess k ^ 2 = 0} = ∅ := by
        ext t; simp [hak, bHess, pow_ne_zero 2 (hs12 k)]
      simp [hempty]
    · refine Set.Subsingleton.finite fun t1 ht1 t2 ht2 => ?_
      have hdiff : 2 * aHess k * slopeK k * (t1 - t2) = 0 := by
        change aHess k * _ - _ = 0 at ht1 ht2
        linear_combination ht1 - ht2
      have hcoef : 2 * aHess k * slopeK k ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hak) (hslope_pos k)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcoef)
  have hfin_all : Set.Finite
      ({t : ℂ | ¬ Irreducible (mkGtilde G0 Q (uVec t))} ∪
        {t : ℂ | Irreducible (mkGtilde G0 Q (uVec t)) ∧ mkGtilde G0 Q (uVec t) ∣ Ft} ∪
        ⋃ k : Fin 4, {t : ℂ | aHess k * (dHess k + 2 * (slopeK k * t)) - bHess k ^ 2 = 0}) :=
    (hfin_red.union hfin_dvd).union (Set.finite_iUnion hfin_hess)
  obtain ⟨t0, ht0⟩ := Infinite.exists_notMem_finset hfin_all.toFinset
  rw [Set.Finite.mem_toFinset] at ht0
  have hirr : Irreducible (mkGtilde G0 Q (uVec t0)) := by
    by_contra h; exact ht0 (Or.inl (Or.inl h))
  have hnotdvd : ¬ (mkGtilde G0 Q (uVec t0) ∣ Ft) := fun h =>
    ht0 (Or.inl (Or.inr ⟨hirr, h⟩))
  have hdet_k : ∀ k : Fin 4,
      hessForm Ft (mkGtilde G0 Q (uVec t0)) (pts k) (lams k) (taus k) (taus k) *
        hessForm Ft (mkGtilde G0 Q (uVec t0)) (pts k) (lams k) (nus k) (nus k) -
      hessForm Ft (mkGtilde G0 Q (uVec t0)) (pts k) (lams k) (taus k) (nus k) ^ 2 ≠ 0 := by
    intro k
    have hp3 : pts k 3 = 0 := by fin_cases k <;> simp [pts, e1, e2, e3, e4]
    have htau3 : taus k 3 = 0 := by fin_cases k <;> simp [taus, tau1, tau2, tau3, tau4]
    have hnu3 : nus k 3 = 1 := by
      fin_cases k
      · rfl
      · rfl
      · dsimp [nus, nu3]; split_ifs <;> rfl
      · dsimp [nus, nu4]; split_ifs <;> rfl
    rw [hessForm_tau_tau_indep Ft G0 Q (uVec t0) hp3 htau3 (lams k),
      hessForm_nu_nu_formula Ft G0 Q (uVec t0) hp3 hnu3 (lams k),
      hlin_eval k t0,
      hessForm_tau_nu_formula Ft G0 R1 R2 R3 R4 s1 s2 (uVec t0) hp3 htau3 hnu3 (lams k)]
    intro h0
    exact ht0 (Or.inr (Set.mem_iUnion.mpr ⟨k, h0⟩))
  let Gt : Poly4 := mkGtilde G0 Q (uVec t0)
  have hGt_hom : Gt.IsHomogeneous 3 := mkGtilde_isHomogeneous hG0_hom hQ_hom (uVec t0)
  have hQ_eval :
      eval e3_1 Q = R1 ∧ eval e3_2 Q = R2 ∧ eval e3_3 Q = R3 ∧ eval (![1, 1, 1]) Q = R4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Q, mkQ, q1Poly, q2Poly, e3_1, e3_2, e3_3] <;> ring
  have hGt_eval : ∀ k : Fin 4, eval (pts k) Gt = 0 := by
    intro k
    have hp3 : pts k 3 = 0 := by fin_cases k <;> simp [pts, e1, e2, e3, e4]
    simp only [Gt, mkGtilde, map_add, map_mul, map_pow, eval_X, hp3, zero_mul, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, eval_lift3]
    have hp3_0 : (fun m : Fin 3 => pts 0 m.castSucc) = e3_1 := by ext m; fin_cases m <;> rfl
    have hp3_1 : (fun m : Fin 3 => pts 1 m.castSucc) = e3_2 := by ext m; fin_cases m <;> rfl
    have hp3_2 : (fun m : Fin 3 => pts 2 m.castSucc) = e3_3 := by ext m; fin_cases m <;> rfl
    have hp3_3 : (fun m : Fin 3 => pts 3 m.castSucc) = ![1, 1, 1] := by ext m; fin_cases m <;> rfl
    fin_cases k
    · change eval (fun m : Fin 3 => pts 0 m.castSucc) G0 = 0; rw [hp3_0]; exact hG0_1
    · change eval (fun m : Fin 3 => pts 1 m.castSucc) G0 = 0; rw [hp3_1]; exact hG0_2
    · change eval (fun m : Fin 3 => pts 2 m.castSucc) G0 = 0; rw [hp3_2]; exact hG0_3
    · change eval (fun m : Fin 3 => pts 3 m.castSucc) G0 = 0; rw [hp3_3]; exact hG0_4
  have hGt_grad : ∀ (k : Fin 4) (i : Fin 4),
      eval (pts k) (pderiv i Gt) = lams k * eval (pts k) (pderiv i Ft) := by
    intro k i
    have hp3 : pts k 3 = 0 := by fin_cases k <;> simp [pts, e1, e2, e3, e4]
    have hcast : ∀ (m : Fin 4) (j : Fin 3), pts m 3 = 0 →
        eval (pts m) (pderiv j.castSucc Gt) =
          eval (fun s : Fin 3 => pts m s.castSucc) (pderiv j G0) := fun m j hm3 => by
      simp [Gt, pderiv_mkGtilde_castSucc, hm3, eval_lift3]
    have hlast : ∀ m : Fin 4, pts m 3 = 0 →
        eval (pts m) (pderiv 3 Gt) =
          eval (fun s : Fin 3 => pts m s.castSucc) Q := fun m hm3 => by
      simp [Gt, pderiv_mkGtilde_last, hm3, eval_lift3]
    have hp3_0 : (fun m : Fin 3 => pts 0 m.castSucc) = e3_1 := by ext m; fin_cases m <;> rfl
    have hp3_1 : (fun m : Fin 3 => pts 1 m.castSucc) = e3_2 := by ext m; fin_cases m <;> rfl
    have hp3_2 : (fun m : Fin 3 => pts 2 m.castSucc) = e3_3 := by ext m; fin_cases m <;> rfl
    have hp3_3 : (fun m : Fin 3 => pts 3 m.castSucc) = ![1, 1, 1] := by ext m; fin_cases m <;> rfl
    have hz0 : pts 0 3 = 0 := rfl
    have hz1 : pts 1 3 = 0 := rfl
    have hz2 : pts 2 3 = 0 := rfl
    have hz3 : pts 3 3 = 0 := rfl
    have _ := hp3
    fin_cases k <;> fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (hcast 0 0 hz0).trans (by rw [hp3_0, hdG0_10]; simp [pts, he1])
    · exact (hcast 0 1 hz0).trans (by rw [hp3_0, hdG0_11]; rfl)
    · exact (hcast 0 2 hz0).trans (by rw [hp3_0, hdG0_12]; rfl)
    · exact (hlast 0 hz0).trans (by rw [hp3_0, hQ_eval.1]; rfl)
    · exact (hcast 1 0 hz1).trans (by rw [hp3_1, hdG0_20]; rfl)
    · exact (hcast 1 1 hz1).trans (by rw [hp3_1, hdG0_21]; simp [pts, he2])
    · exact (hcast 1 2 hz1).trans (by rw [hp3_1, hdG0_22]; rfl)
    · exact (hlast 1 hz1).trans (by rw [hp3_1, hQ_eval.2.1]; rfl)
    · exact (hcast 2 0 hz2).trans (by rw [hp3_2, hdG0_30]; rfl)
    · exact (hcast 2 1 hz2).trans (by rw [hp3_2, hdG0_31]; rfl)
    · exact (hcast 2 2 hz2).trans (by rw [hp3_2, hdG0_32]; simp [pts, he3])
    · exact (hlast 2 hz2).trans (by rw [hp3_2, hQ_eval.2.2.1]; rfl)
    · exact (hcast 3 0 hz3).trans (by rw [hp3_3, hdG0_40]; change _ = lam4 * a4; linear_combination hcompat1)
    · exact (hcast 3 1 hz3).trans (by rw [hp3_3, hdG0_41]; change _ = lam4 * b4; linear_combination hcompat2)
    · exact (hcast 3 2 hz3).trans (by rw [hp3_3, hdG0_42]; change _ = lam4 * g4; linear_combination hcompat3)
    · exact (hlast 3 hz3).trans (by rw [hp3_3, hQ_eval.2.2.2]; rfl)
  have hnode1 : IsNodeOfIntersection Ft Gt e1 := by
    refine isNode_of_det_ne_zero hFt hd1 hGt_hom e1 tau1 nu1 lam1
      (fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e1] using congr_fun h (0 : Fin 4)))
      hF1 (hGt_eval 0) (hGt_grad 0) ⟨1, hbeta1⟩
      (by simp [Fin.sum_univ_four, he1, b1, g1, tau1]; ring)
      (by simp [Fin.sum_univ_four, he1, b1, r1, nu1, mul_div_cancel₀ _ hbeta1])
      (fun v hv => ?_) (hdet_k 0)
    simp only [Fin.sum_univ_four, he1, zero_mul, zero_add] at hv
    change b1 * v 1 + g1 * v 2 + r1 * v 3 = 0 at hv
    refine ⟨v 0, v 2 / b1, v 3, ?_⟩
    ext j; fin_cases j <;> simp [e1, tau1, nu1]
    · have hb1ne : b1 ≠ 0 := hbeta1
      calc v 1 = -(g1 * v 2 + r1 * v 3) / b1 := by
            rw [eq_div_iff hb1ne]; linear_combination hv
        _ = -(v 2 / b1 * g1) + v 3 * (-r1 / b1) := by ring
    · exact (div_mul_cancel₀ _ hbeta1).symm
  have hnode2 : IsNodeOfIntersection Ft Gt e2 := by
    refine isNode_of_det_ne_zero hFt hd1 hGt_hom e2 tau2 nu2 lam2
      (fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e2] using congr_fun h (1 : Fin 4)))
      hF2 (hGt_eval 1) (hGt_grad 1) ⟨0, halpha2⟩
      (by simp [Fin.sum_univ_four, he2, a2, g2, tau2]; ring)
      (by simp [Fin.sum_univ_four, he2, a2, r2, nu2, mul_div_cancel₀ _ halpha2])
      (fun v hv => ?_) (hdet_k 1)
    simp only [Fin.sum_univ_four, he2, zero_mul, add_zero] at hv
    change a2 * v 0 + g2 * v 2 + r2 * v 3 = 0 at hv
    refine ⟨v 1, v 2 / a2, v 3, ?_⟩
    have ha2ne : a2 ≠ 0 := halpha2
    ext j; fin_cases j <;> simp [e2, tau2, nu2]
    · calc v 0 = -(g2 * v 2 + r2 * v 3) / a2 := by
            rw [eq_div_iff ha2ne]; linear_combination hv
        _ = -(v 2 / a2 * g2) + v 3 * (-r2 / a2) := by ring
    · exact (div_mul_cancel₀ _ ha2ne).symm
  have hnode3 : IsNodeOfIntersection Ft Gt e3 := by
    refine isNode_of_det_ne_zero hFt hd1 hGt_hom e3 tau3 nu3 lam3
      (fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e3] using congr_fun h (2 : Fin 4)))
      hF3 (hGt_eval 2) (hGt_grad 2)
      (hg3_ne.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩))
      (by simp [Fin.sum_univ_four, he3, a3, b3, tau3]; ring)
      (by
        by_cases ha30 : a3 = 0
        · have hb30 : b3 ≠ 0 := hg3_ne.resolve_left (not_not.mpr ha30)
          have hnu3_eq : nu3 = ![0, -r3 / b3, 0, 1] := if_neg (not_not.mpr ha30)
          simp [Fin.sum_univ_four, he3, a3, b3, r3, hnu3_eq, ha30, mul_div_cancel₀ _ hb30]
        · have hnu3_eq : nu3 = ![-r3 / a3, 0, 0, 1] := if_pos ha30
          simp [Fin.sum_univ_four, he3, a3, r3, hnu3_eq, mul_div_cancel₀ _ ha30])
      (fun v hv => ?_) (hdet_k 2)
    simp only [Fin.sum_univ_four, he3, zero_mul, add_zero] at hv
    change a3 * v 0 + b3 * v 1 + r3 * v 3 = 0 at hv
    by_cases ha30 : a3 ≠ 0
    · have hnu3_eq : nu3 = ![-r3 / a3, 0, 0, 1] := if_pos ha30
      refine ⟨v 2, v 1 / a3, v 3, ?_⟩
      ext j; fin_cases j <;> simp [e3, tau3, hnu3_eq]
      · calc v 0 = -(b3 * v 1 + r3 * v 3) / a3 := by
              rw [eq_div_iff ha30]; linear_combination hv
          _ = -(v 1 / a3 * b3) + v 3 * (-r3 / a3) := by ring
      · exact (div_mul_cancel₀ _ ha30).symm
    · have ha3z : a3 = 0 := not_not.mp ha30
      have hb30 : b3 ≠ 0 := hg3_ne.resolve_left ha30
      have hnu3_eq : nu3 = ![0, -r3 / b3, 0, 1] := if_neg ha30
      refine ⟨v 2, -v 0 / b3, v 3, ?_⟩
      ext j; fin_cases j <;> simp [e3, tau3, hnu3_eq, ha3z]
      · rw [div_mul_cancel₀ _ hb30, neg_neg]
      · rw [ha3z, zero_mul, zero_add] at hv
        calc v 1 = -(r3 * v 3) / b3 := by rw [eq_div_iff hb30]; linear_combination hv
          _ = v 3 * (-r3 / b3) := by ring
  have hnode4 : IsNodeOfIntersection Ft Gt e4 := by
    have he4_ne : e4 ≠ 0 := fun h =>
      (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e4] using congr_fun h (0 : Fin 4))
    have htau4_0 : (∑ i : Fin 4, eval e4 (pderiv i Ft) * tau4 i) = 0 := by
      rw [Fin.sum_univ_four]
      change a4 * (-b4) + b4 * a4 + g4 * 0 + r4 * 0 = 0; ring
    have hnu4_0 : (∑ i : Fin 4, eval e4 (pderiv i Ft) * nu4 i) = 0 := by
      by_cases ha40 : a4 ≠ 0
      · have hq : nu4 = ![-r4 / a4, 0, 0, 1] := if_pos ha40
        rw [hq, Fin.sum_univ_four]
        change a4 * (-r4 / a4) + b4 * 0 + g4 * 0 + r4 * 1 = 0
        have hc : a4 * (-r4 / a4) = -r4 := mul_div_cancel₀ (-r4) ha40
        rw [hc]; ring
      · have hb40 : b4 ≠ 0 := hg4_ne.resolve_left ha40
        have hq : nu4 = ![0, -r4 / b4, 0, 1] := if_neg ha40
        rw [hq, Fin.sum_univ_four]
        change a4 * 0 + b4 * (-r4 / b4) + g4 * 0 + r4 * 1 = 0
        have hc : b4 * (-r4 / b4) = -r4 := mul_div_cancel₀ (-r4) hb40
        rw [hc]; ring
    have hspan4 : ∀ v : Fin 4 → ℂ, (∑ i : Fin 4, eval e4 (pderiv i Ft) * v i) = 0 →
        ∃ ce ct cn : ℂ, v = ce • e4 + ct • tau4 + cn • nu4 := by
      intro v hv
      rw [Fin.sum_univ_four] at hv
      change a4 * v 0 + b4 * v 1 + g4 * v 2 + r4 * v 3 = 0 at hv
      have hv' : a4 * (v 0 - v 2) + b4 * (v 1 - v 2) + r4 * v 3 = 0 := by
        linear_combination hv - v 2 * he4
      by_cases ha40 : a4 ≠ 0
      · have hq : nu4 = ![-r4 / a4, 0, 0, 1] := if_pos ha40
        let ct : ℂ := (v 1 - v 2) / a4
        have hct : ct * a4 = v 1 - v 2 := div_mul_cancel₀ _ ha40
        have hcr : r4 / a4 * a4 = r4 := div_mul_cancel₀ _ ha40
        have hv0 : v 0 = v 2 * 1 + ct * (-b4) + v 3 * (-r4 / a4) := by
          apply mul_right_cancel₀ ha40
          have h : a4 * (v 0 - v 2) = -(b4 * (v 1 - v 2) + r4 * v 3) := by linear_combination hv'
          have hnr : (-r4 / a4) * a4 = -r4 := by rw [neg_div, neg_mul, hcr]
          linear_combination h + b4 * hct - v 3 * hnr
        have hv1 : v 1 = v 2 * 1 + ct * a4 + v 3 * 0 := by rw [hct]; ring
        refine ⟨v 2, ct, v 3, ?_⟩
        ext j; rw [hq]
        fin_cases j
        · exact hv0
        · exact hv1
        · change v 2 = v 2 * 1 + ct * 0 + v 3 * 0; ring
        · change v 3 = v 2 * 0 + ct * 0 + v 3 * 1; ring
      · have ha4z : a4 = 0 := not_not.mp ha40
        have hb40 : b4 ≠ 0 := hg4_ne.resolve_left ha40
        have hq : nu4 = ![0, -r4 / b4, 0, 1] := if_neg ha40
        let ct : ℂ := -(v 0 - v 2) / b4
        have hct : ct * b4 = -(v 0 - v 2) := div_mul_cancel₀ _ hb40
        have hcr : r4 / b4 * b4 = r4 := div_mul_cancel₀ _ hb40
        have hv0 : v 0 = v 2 * 1 + ct * (-b4) + v 3 * 0 := by
          calc v 0 = v 2 - (-(v 0 - v 2)) := by ring
            _ = v 2 - ct * b4 := by rw [hct]
            _ = v 2 * 1 + ct * (-b4) + v 3 * 0 := by ring
        have hv1 : v 1 = v 2 * 1 + ct * a4 + v 3 * (-r4 / b4) := by
          rw [ha4z]
          apply mul_right_cancel₀ hb40
          have h : b4 * (v 1 - v 2) = -(r4 * v 3) := by
            rw [ha4z, zero_mul, zero_add] at hv'; linear_combination hv'
          have hnr : (-r4 / b4) * b4 = -r4 := by rw [neg_div, neg_mul, hcr]
          linear_combination h - v 3 * hnr
        refine ⟨v 2, ct, v 3, ?_⟩
        ext j; rw [hq]
        fin_cases j
        · exact hv0
        · exact hv1
        · change v 2 = v 2 * 1 + ct * 0 + v 3 * 0; ring
        · change v 3 = v 2 * 0 + ct * 0 + v 3 * 1; ring
    exact isNode_of_det_ne_zero hFt hd1 hGt_hom e4 tau4 nu4 lam4 he4_ne
      hF4 (hGt_eval 3) (hGt_grad 3) (hg4_ne.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩))
      htau4_0 hnu4_0 hspan4 (hdet_k 3)
  exact ⟨Gt, hGt_hom, hirr, hnotdvd, hnode1, hnode2, hnode3, hnode4⟩

/-! ### Section 4: Zariski-open locus, double-pigeonhole root selection, and main theorem -/

private noncomputable def fermatPoly (d : ℕ) : Poly4 :=
  X 0 ^ d + X 1 ^ d + X 2 ^ d + X 3 ^ d

private lemma fermatPoly_isHomogeneous (d : ℕ) : (fermatPoly d).IsHomogeneous d :=
  (((isHomogeneous_X_pow (0 : Fin 4) d).add (isHomogeneous_X_pow (1 : Fin 4) d)).add
    (isHomogeneous_X_pow (2 : Fin 4) d)).add (isHomogeneous_X_pow (3 : Fin 4) d)

private lemma fermatPoly_ne_zero (d : ℕ) : fermatPoly d ≠ 0 := fun h => by
  have hev := congr_arg (eval e1) h
  rcases eq_or_ne d 0 with rfl | hd
  · simp [fermatPoly, e1] at hev; norm_num at hev
  · simp [fermatPoly, e1, zero_pow hd] at hev

private lemma principal_properZariski {d k : ℕ} (hk : k ≠ 0)
    (Φ : MvPolynomial (DegreeMonomial d) ℂ) (hΦ : Φ.IsHomogeneous k)
    (hFermat : eval (fun m : DegreeMonomial d => coeff m.1 (fermatPoly d)) Φ ≠ 0) :
    IsProperZariskiClosedInDeg d
      {F : Poly4 | F.IsHomogeneous d ∧ F ≠ 0 ∧
        eval (fun m : DegreeMonomial d => coeff m.1 F) Φ = 0} :=
  ⟨{Φ}, fun Ψ hΨ => by rw [Set.mem_singleton_iff.mp hΨ]; exact ⟨k, hk, hΦ⟩,
    ⟨fermatPoly d, fermatPoly_isHomogeneous d, fermatPoly_ne_zero d,
      Φ, Set.mem_singleton Φ, hFermat⟩,
    by ext F; simp⟩

private lemma isHomogeneous_det_of_one {σ : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ))
    (hM : ∀ i j : Fin n, M i j = 0 ∨ (M i j).IsHomogeneous 1) :
    M.det.IsHomogeneous n := by
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ n fun π _ => ?_
  have hprod : (∏ i : Fin n, M (π i) i).IsHomogeneous n := by
    have hstep : ∀ s : Finset (Fin n), (∏ i ∈ s, M (π i) i).IsHomogeneous s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using isHomogeneous_one σ ℂ
      | @insert a s has ih =>
        rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
        rcases hM (π a) a with h0 | h1
        · rw [h0, zero_mul]; exact isHomogeneous_zero σ ℂ _
        · rw [add_comm]; exact h1.mul ih
    simpa using hstep Finset.univ
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs, hprod, isHomogeneous_neg' hprod]

private noncomputable def mon01 (d k : ℕ) (hk : k ≤ d) : DegreeMonomial d :=
  ⟨Finsupp.single 0 k + Finsupp.single 1 (d - k), by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    omega⟩

private noncomputable def mon12 (d k : ℕ) (hk : k ≤ d) : DegreeMonomial d :=
  ⟨Finsupp.single 1 (d - k) + Finsupp.single 2 k, by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    omega⟩

private noncomputable def monAxis (d : ℕ) (i : Fin 4) : DegreeMonomial d :=
  ⟨Finsupp.single i d, by rw [Finsupp.sum_single_index rfl]⟩

private noncomputable def univPoly (d : ℕ) (mon : (k : ℕ) → k ≤ d → DegreeMonomial d) :
    Polynomial (MvPolynomial (DegreeMonomial d) ℂ) :=
  ∑ k : Fin (d + 1),
    Polynomial.C (X (mon k.1 (Nat.lt_succ_iff.mp k.2))) * Polynomial.X ^ k.1

private lemma univPoly_coeff_homog (d : ℕ) (mon : (k : ℕ) → k ≤ d → DegreeMonomial d) (n : ℕ) :
    (univPoly d mon).coeff n = 0 ∨ ((univPoly d mon).coeff n).IsHomogeneous 1 := by
  simp only [univPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n < d + 1
  · right
    rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp [isHomogeneous_X]
    · intro k _ hk
      have hne : n ≠ k.1 := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · left
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : n ≠ k.1 := by have := k.2; omega
    simp [hne]

private lemma univPoly_deriv_coeff_homog (d : ℕ) (mon : (k : ℕ) → k ≤ d → DegreeMonomial d)
    (n : ℕ) :
    (Polynomial.derivative (univPoly d mon)).coeff n = 0 ∨
      ((Polynomial.derivative (univPoly d mon)).coeff n).IsHomogeneous 1 := by
  rw [Polynomial.coeff_derivative]
  rcases univPoly_coeff_homog d mon (n + 1) with h0 | h1
  · left; simp [h0]
  · right
    have heq : (univPoly d mon).coeff (n + 1) * ((n : MvPolynomial (DegreeMonomial d) ℂ) + 1) =
        C ((n + 1 : ℕ) : ℂ) * (univPoly d mon).coeff (n + 1) := by
      rw [mul_comm, map_natCast]; push_cast; rfl
    rw [heq]; exact h1.C_mul _

private noncomputable def resUniv (d : ℕ) (mon : (k : ℕ) → k ≤ d → DegreeMonomial d) :
    MvPolynomial (DegreeMonomial d) ℂ :=
  Polynomial.resultant (univPoly d mon) (Polynomial.derivative (univPoly d mon)) d (d - 1)

private lemma resUniv_isHomogeneous (d : ℕ) (mon : (k : ℕ) → k ≤ d → DegreeMonomial d) :
    (resUniv d mon).IsHomogeneous (d + (d - 1)) := by
  have hentry : ∀ (f g : Polynomial (MvPolynomial (DegreeMonomial d) ℂ)) (m n : ℕ)
      (r k : Fin (m + n)),
      (∀ t, f.coeff t = 0 ∨ (f.coeff t).IsHomogeneous 1) →
      (∀ t, g.coeff t = 0 ∨ (g.coeff t).IsHomogeneous 1) →
      (Polynomial.sylvester f g m n) r k = 0 ∨
        ((Polynomial.sylvester f g m n) r k).IsHomogeneous 1 := by
    intro f g m n r k hf hg
    unfold Polynomial.sylvester
    rw [Matrix.of_apply]
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) k
    · simp only [Fin.addCases_left]
      split_ifs
      · exact hg _
      · left; rfl
    · simp only [Fin.addCases_right]
      split_ifs
      · exact hf _
      · left; rfl
  unfold resUniv Polynomial.resultant
  exact isHomogeneous_det_of_one _ fun i j =>
    hentry (univPoly d mon) (Polynomial.derivative (univPoly d mon)) d (d - 1) i j
      (univPoly_coeff_homog d mon) (univPoly_deriv_coeff_homog d mon)

private noncomputable def slice01 (F : Poly4) : Polynomial ℂ :=
  aeval ![Polynomial.X, 1, 0, 0] F

private noncomputable def slice12 (F : Poly4) : Polynomial ℂ :=
  aeval ![0, 1, Polynomial.X, 0] F

private lemma map_univPoly_01 {d : ℕ} {F : Poly4} (hF : F.IsHomogeneous d) :
    (univPoly d (mon01 d)).map (eval (fun m : DegreeMonomial d => coeff m.1 F)) = slice01 F := by
  classical
  ext n
  simp only [univPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, eval_X, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  have hterm : ∀ m ∈ F.support,
      (aeval (![Polynomial.X, 1, 0, 0] : Fin 4 → Polynomial ℂ) (monomial m (coeff m F))).coeff n =
        if hnd : n ≤ d then (if m = (mon01 d n hnd).1 then coeff m F else 0) else 0 := by
    intro m hm
    have hsum : (∑ i : Fin 4, m i) = d := homog_sum_eq hF (mem_support_iff.mp hm)
    simp only [Fin.sum_univ_four] at hsum
    rw [aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one]
    by_cases h23 : m 2 = 0 ∧ m 3 = 0
    · simp only [h23.1, h23.2, pow_zero, mul_one, Polynomial.coeff_C_mul_X_pow]
      by_cases hnm : n = m 0
      · subst hnm
        have hnd : m 0 ≤ d := by omega
        have hmeq : m = (mon01 d (m 0) hnd).1 := by
          ext i; fin_cases i <;> simp [mon01] <;> omega
        rw [if_pos rfl, dif_pos hnd, if_pos hmeq]
      · simp only [hnm, ↓reduceIte]
        split_ifs with hnd hmeq
        · exfalso; apply hnm; simpa [mon01] using (congr_arg (fun f => f 0) hmeq).symm
        · rfl
        · rfl
    · have hlhs : (Polynomial.C (coeff m F) *
          (Polynomial.X ^ m 0 * (0 : Polynomial ℂ) ^ m 2 * (0 : Polynomial ℂ) ^ m 3)).coeff n = 0 := by
        by_cases h2 : m 2 = 0
        · simp [zero_pow (show m 3 ≠ 0 from fun h => h23 ⟨h2, h⟩)]
        · simp [zero_pow h2]
      rw [hlhs]
      split_ifs with hnd hmeq
      · exfalso; exact h23 ⟨by simpa [mon01] using congr_arg (fun f => f 2) hmeq,
          by simpa [mon01] using congr_arg (fun f => f 3) hmeq⟩
      · rfl
      · rfl
  conv_rhs => rw [slice01, F.as_sum, map_sum, Polynomial.finsetSum_coeff, Finset.sum_congr rfl hterm]
  by_cases hnd : n ≤ d
  · rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_of_le hnd⟩]
    · simp only [↓reduceIte]
      by_cases hmem : (mon01 d n hnd).1 ∈ F.support
      · rw [Finset.sum_eq_single (mon01 d n hnd).1]
        · simp [hnd]
        · intro m _ hm; simp [hnd, hm]
        · intro h; exact absurd hmem h
      · rw [notMem_support_iff.mp hmem, Finset.sum_eq_zero]
        intro m hm
        have hne : m ≠ (mon01 d n hnd).1 := fun h => hmem (h ▸ hm)
        rw [dif_pos hnd, if_neg hne]
    · intro k _ hk; simp [show n ≠ k.1 from fun h => hk (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro m _; simp [hnd]
    · intro k _; simp [show n ≠ k.1 from by have := k.2; omega]

private lemma map_univPoly_12 {d : ℕ} {F : Poly4} (hF : F.IsHomogeneous d) :
    (univPoly d (mon12 d)).map (eval (fun m : DegreeMonomial d => coeff m.1 F)) = slice12 F := by
  classical
  ext n
  simp only [univPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, eval_X, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  have hterm : ∀ m ∈ F.support,
      (aeval (![0, 1, Polynomial.X, 0] : Fin 4 → Polynomial ℂ) (monomial m (coeff m F))).coeff n =
        if hnd : n ≤ d then (if m = (mon12 d n hnd).1 then coeff m F else 0) else 0 := by
    intro m hm
    have hsum : (∑ i : Fin 4, m i) = d := homog_sum_eq hF (mem_support_iff.mp hm)
    simp only [Fin.sum_univ_four] at hsum
    rw [aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one]
    by_cases h03 : m 0 = 0 ∧ m 3 = 0
    · simp only [h03.1, h03.2, pow_zero, one_mul, mul_one, Polynomial.coeff_C_mul_X_pow]
      by_cases hnm : n = m 2
      · subst hnm
        have hnd : m 2 ≤ d := by omega
        have hmeq : m = (mon12 d (m 2) hnd).1 := by
          ext i; fin_cases i <;> simp [mon12] <;> omega
        rw [if_pos rfl, dif_pos hnd, if_pos hmeq]
      · simp only [hnm, ↓reduceIte]
        split_ifs with hnd hmeq
        · exfalso; apply hnm; simpa [mon12] using (congr_arg (fun f => f 2) hmeq).symm
        · rfl
        · rfl
    · have hlhs : (Polynomial.C (coeff m F) *
          ((0 : Polynomial ℂ) ^ m 0 * Polynomial.X ^ m 2 * (0 : Polynomial ℂ) ^ m 3)).coeff n = 0 := by
        by_cases h0 : m 0 = 0
        · simp [zero_pow (show m 3 ≠ 0 from fun h => h03 ⟨h0, h⟩)]
        · simp [zero_pow h0]
      rw [hlhs]
      split_ifs with hnd hmeq
      · exfalso; exact h03 ⟨by simpa [mon12] using congr_arg (fun f => f 0) hmeq,
          by simpa [mon12] using congr_arg (fun f => f 3) hmeq⟩
      · rfl
      · rfl
  conv_rhs => rw [slice12, F.as_sum, map_sum, Polynomial.finsetSum_coeff, Finset.sum_congr rfl hterm]
  by_cases hnd : n ≤ d
  · rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_of_le hnd⟩]
    · simp only [↓reduceIte]
      by_cases hmem : (mon12 d n hnd).1 ∈ F.support
      · rw [Finset.sum_eq_single (mon12 d n hnd).1]
        · simp [hnd]
        · intro m _ hm; simp [hnd, hm]
        · intro h; exact absurd hmem h
      · rw [notMem_support_iff.mp hmem, Finset.sum_eq_zero]
        intro m hm
        have hne : m ≠ (mon12 d n hnd).1 := fun h => hmem (h ▸ hm)
        rw [dif_pos hnd, if_neg hne]
    · intro k _ hk; simp [show n ≠ k.1 from fun h => hk (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro m _; simp [hnd]
    · intro k _; simp [show n ≠ k.1 from by have := k.2; omega]

private lemma eval_resUniv {d : ℕ} {F : Poly4}
    (mon : (k : ℕ) → k ≤ d → DegreeMonomial d) (f : Polynomial ℂ)
    (hmap : (univPoly d mon).map (eval (fun m : DegreeMonomial d => coeff m.1 F)) = f) :
    eval (fun m : DegreeMonomial d => coeff m.1 F) (resUniv d mon) =
      Polynomial.resultant f (Polynomial.derivative f) d (d - 1) := by
  unfold resUniv
  rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map, hmap]

private lemma fermat_resultant_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    Polynomial.resultant ((Polynomial.X : Polynomial ℂ) ^ d + 1)
      (Polynomial.derivative ((Polynomial.X : Polynomial ℂ) ^ d + 1)) d (d - 1) ≠ 0 := by
  let f : Polynomial ℂ := Polynomial.X ^ d + 1
  have hdeg : f.natDegree = d := Polynomial.natDegree_X_pow_add_C
  have hdf : Polynomial.derivative f = Polynomial.C (d : ℂ) * Polynomial.X ^ (d - 1) := by
    simp only [f, map_add, Polynomial.derivative_X_pow, Polynomial.derivative_one, add_zero,
      Polynomial.C_eq_natCast]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hddeg : (Polynomial.derivative f).natDegree = d - 1 := by
    rw [hdf, Polynomial.natDegree_C_mul_X_pow (d - 1) (d : ℂ) hd_ne]
  have hcop : IsCoprime f (Polynomial.derivative f) := by
    refine ⟨1, -Polynomial.C (d : ℂ)⁻¹ * Polynomial.X, ?_⟩
    rw [hdf]
    have hpow : (Polynomial.X : Polynomial ℂ) * Polynomial.X ^ (d - 1) = Polynomial.X ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    calc 1 * f + -Polynomial.C (d : ℂ)⁻¹ * Polynomial.X *
          (Polynomial.C (d : ℂ) * Polynomial.X ^ (d - 1))
        = (Polynomial.X ^ d + 1) -
            (Polynomial.C (d : ℂ)⁻¹ * Polynomial.C (d : ℂ)) *
              (Polynomial.X * Polynomial.X ^ (d - 1)) := by simp [f]; ring
      _ = 1 := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hd_ne, map_one, one_mul, hpow]; ring
  have hne := Polynomial.resultant_ne_zero f (Polynomial.derivative f) hcop
  have heq : Polynomial.resultant f (Polynomial.derivative f) d (d - 1) =
      Polynomial.resultant f (Polynomial.derivative f) f.natDegree (Polynomial.derivative f).natDegree := by
    rw [hdeg, hddeg]
  rw [heq]; exact hne

private lemma separable_roots_card {f : Polynomial ℂ} {d : ℕ} (hd : 1 ≤ d)
    (hdeg : f.natDegree = d)
    (hres : Polynomial.resultant f (Polynomial.derivative f) d (d - 1) ≠ 0) :
    f.roots.toFinset.card = d ∧
      ∀ a ∈ f.roots.toFinset, f.eval a = 0 ∧ (Polynomial.derivative f).eval a ≠ 0 := by
  have hf0 : f ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hlc : f.coeff d ≠ 0 := by rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hddeg : (Polynomial.derivative f).natDegree = d - 1 := by
    apply le_antisymm
    · exact hdeg ▸ Polynomial.natDegree_derivative_le f
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hd]
      have hd_pos : d - 1 + 1 ≠ 0 := by omega
      exact mul_ne_zero hlc (by exact_mod_cast hd_pos)
  have hres' : Polynomial.resultant f (Polynomial.derivative f) ≠ 0 := by
    change Polynomial.resultant f (Polynomial.derivative f) f.natDegree
      (Polynomial.derivative f).natDegree ≠ 0
    rwa [hdeg, hddeg]
  have hcop : IsCoprime f (Polynomial.derivative f) := by
    by_contra hnc
    exact hres' (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hf0, hnc⟩)
  have hsep : f.Separable := hcop
  have hnodup : f.roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : f.roots.card = d :=
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits f)).symm.trans hdeg
  refine ⟨by rw [Multiset.toFinset_card_of_nodup hnodup, hcard], fun a ha => ?_⟩
  have har : a ∈ f.roots := Multiset.mem_toFinset.mp ha
  refine ⟨(Polynomial.mem_roots hf0).mp har, fun hd0 => ?_⟩
  rcases hcop with ⟨u, v, huv⟩
  have hev := congr_arg (Polynomial.eval a) huv
  have ha0 : f.eval a = 0 := (Polynomial.mem_roots hf0).mp har
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, ha0, hd0, mul_zero, add_zero] at hev
  exact one_ne_zero hev.symm

private lemma slice01_props (F : Poly4) (t : ℂ) :
    (slice01 F).eval t = eval ![t, 1, 0, 0] F ∧
      (Polynomial.derivative (slice01 F)).eval t = eval ![t, 1, 0, 0] (pderiv 0 F) := by
  have hev : ∀ G : Poly4, (slice01 G).eval t = eval ![t, 1, 0, 0] G := fun G => by
    induction G using MvPolynomial.induction_on with
    | C c => simp [slice01]
    | add p q hp hq => simp only [slice01, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p j hp =>
      simp only [slice01, map_mul, Polynomial.eval_mul] at hp ⊢
      rw [hp]; congr 1; fin_cases j <;> simp
  refine ⟨hev F, ?_⟩
  induction F using MvPolynomial.induction_on with
  | C c => simp [slice01]
  | add f g hf hg =>
    rw [show slice01 (f + g) = slice01 f + slice01 g from map_add _ _ _,
      Polynomial.derivative_add, Polynomial.eval_add, map_add, eval_add, hf, hg]
  | mul_X f i hf =>
    rw [show slice01 (f * X i) = slice01 f * slice01 (X i) from map_mul _ _ _,
      Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      pderiv_mul, eval_add, eval_mul, eval_mul, hf, hev f]
    fin_cases i <;> simp [slice01]

private lemma slice12_props (F : Poly4) (t : ℂ) :
    (slice12 F).eval t = eval ![0, 1, t, 0] F ∧
      (Polynomial.derivative (slice12 F)).eval t = eval ![0, 1, t, 0] (pderiv 2 F) := by
  have hev : ∀ G : Poly4, (slice12 G).eval t = eval ![0, 1, t, 0] G := fun G => by
    induction G using MvPolynomial.induction_on with
    | C c => simp [slice12]
    | add p q hp hq => simp only [slice12, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p j hp =>
      simp only [slice12, map_mul, Polynomial.eval_mul] at hp ⊢
      rw [hp]; congr 1; fin_cases j <;> simp
  refine ⟨hev F, ?_⟩
  induction F using MvPolynomial.induction_on with
  | C c => simp [slice12]
  | add f g hf hg =>
    rw [show slice12 (f + g) = slice12 f + slice12 g from map_add _ _ _,
      Polynomial.derivative_add, Polynomial.eval_add, map_add, eval_add, hf, hg]
  | mul_X f i hf =>
    rw [show slice12 (f * X i) = slice12 f * slice12 (X i) from map_mul _ _ _,
      Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      pderiv_mul, eval_add, eval_mul, eval_mul, hf, hev f]
    fin_cases i <;> simp [slice12]

private lemma quad_bracket_card_le_one {r1 u v x y : ℂ}
    (hr1 : r1 ≠ 0) (hv : v ≠ 0) (hy : y ≠ 0) (S : Finset ℂ) (hr1_not : r1 ∉ S) :
    (S.filter fun r2 =>
      r1 ^ 2 * (r2 * u + v) * (r2 * x + y) -
        r2 ^ 2 * (r1 * u + v) * (r1 * x + y) = 0).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have haS := (Finset.mem_filter.mp ha).1
  have ha0 := (Finset.mem_filter.mp ha).2
  have hbS := (Finset.mem_filter.mp hb).1
  have hb0 := (Finset.mem_filter.mp hb).2
  have hane : r1 - a ≠ 0 := sub_ne_zero.mpr (fun h => hr1_not (h ▸ haS))
  have hbne : r1 - b ≠ 0 := sub_ne_zero.mpr (fun h => hr1_not (h ▸ hbS))
  have hfac : ∀ r2 : ℂ,
      r1 ^ 2 * (r2 * u + v) * (r2 * x + y) - r2 ^ 2 * (r1 * u + v) * (r1 * x + y) =
        (r1 - r2) * (r2 * (r1 * (u * y + v * x) + v * y) + r1 * v * y) := fun r2 => by ring
  rw [hfac a] at ha0
  rw [hfac b] at hb0
  have hla := (mul_eq_zero.mp ha0).resolve_left hane
  have hlb := (mul_eq_zero.mp hb0).resolve_left hbne
  by_contra hab
  have hslope : (a - b) * (r1 * (u * y + v * x) + v * y) = 0 := by
    linear_combination hla - hlb
  have hs0 := (mul_eq_zero.mp hslope).resolve_left (sub_ne_zero.mpr hab)
  rw [hs0, mul_zero, zero_add] at hla
  exact mul_ne_zero (mul_ne_zero hr1 hv) hy hla

private lemma eval_homog_smul {F : Poly4} {k : ℕ} (hF : F.IsHomogeneous k)
    (c : ℂ) (p : Fin 4 → ℂ) :
    eval (c • p) F = c ^ k * eval p F := by
  classical
  rw [F.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hsum : (∑ i : Fin 4, m i) = k := homog_sum_eq hF (mem_support_iff.mp hm)
  rw [eval_monomial, eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hsum]
  ring

private lemma open_locus_has_four_nodes {d : ℕ} (hd : 5 ≤ d) {F : Poly4}
    (hF : F.IsHomogeneous d) (hF_ne : F ≠ 0)
    (hc0 : coeff (Finsupp.single 0 d) F ≠ 0)
    (hc1 : coeff (Finsupp.single 1 d) F ≠ 0)
    (hc2 : coeff (Finsupp.single 2 d) F ≠ 0)
    (hres1 : Polynomial.resultant (slice01 F) (Polynomial.derivative (slice01 F)) d (d - 1) ≠ 0)
    (hres2 : Polynomial.resultant (slice12 F) (Polynomial.derivative (slice12 F)) d (d - 1) ≠ 0) :
    HasMoreThanThreeCoplanarNodesWithIrreducibleCubic F := by
  classical
  have hd1 : 1 ≤ d := by omega
  -- Degrees and separable root sets of slice01 F and slice12 F
  have hdeg1 : (slice01 F).natDegree = d := by
    rw [← map_univPoly_01 hF]
    apply le_antisymm
    · simp only [univPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.2)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp only [univPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, eval_X, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
      · simpa [mon01] using hc0
      · intro k _ hk; simp [show d ≠ k.1 from fun h => hk (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hdeg2 : (slice12 F).natDegree = d := by
    rw [← map_univPoly_12 hF]
    apply le_antisymm
    · simp only [univPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.2)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp only [univPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, eval_X, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
      · simpa [mon12] using hc2
      · intro k _ hk; simp [show d ≠ k.1 from fun h => hk (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hf1_zero : (slice01 F).eval 0 ≠ 0 := by
    rw [← map_univPoly_01 hF, ← Polynomial.coeff_zero_eq_eval_zero]
    simp only [univPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, eval_X, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ d⟩]
    · simpa [mon01] using hc1
    · intro k _ hk; simp [show 0 ≠ k.1 from fun h => hk (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hf2_zero : (slice12 F).eval 0 ≠ 0 := by
    rw [← map_univPoly_12 hF, ← Polynomial.coeff_zero_eq_eval_zero]
    simp only [univPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, eval_X, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ d⟩]
    · simpa [mon12] using hc1
    · intro k _ hk; simp [show 0 ≠ k.1 from fun h => hk (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨hcardA, hrootsA⟩ := separable_roots_card hd1 hdeg1 hres1
  obtain ⟨hcardB, hrootsB⟩ := separable_roots_card hd1 hdeg2 hres2
  let A := (slice01 F).roots.toFinset
  let B := (slice12 F).roots.toFinset
  obtain ⟨al1, hal1⟩ : A.Nonempty := Finset.card_pos.mp (by rw [show A.card = d from hcardA]; omega)
  obtain ⟨be1, hbe1⟩ : B.Nonempty := Finset.card_pos.mp (by rw [show B.card = d from hcardB]; omega)
  let A' := A.erase al1
  let B' := B.erase be1
  have hcardA' : A'.card = d - 1 := by rw [Finset.card_erase_of_mem hal1, hcardA]
  have hcardB' : B'.card = d - 1 := by rw [Finset.card_erase_of_mem hbe1, hcardB]
  let ptA (a : ℂ) : Fin 4 → ℂ := ![a, 1, 0, 0]
  let ptB (b : ℂ) : Fin 4 → ℂ := ![0, 1, b, 0]
  have hA_info : ∀ a ∈ A, a ≠ 0 ∧ eval (ptA a) F = 0 ∧ eval (ptA a) (pderiv 0 F) ≠ 0 ∧
      eval (ptA a) (pderiv 1 F) = -a * eval (ptA a) (pderiv 0 F) := by
    intro a ha
    obtain ⟨h0, hd0⟩ := hrootsA a ha
    have hanz : a ≠ 0 := fun h => hf1_zero (h ▸ h0)
    have hF0 : eval (ptA a) F = 0 := (slice01_props F a).1 ▸ h0
    have hFx : eval (ptA a) (pderiv 0 F) ≠ 0 := (slice01_props F a).2 ▸ hd0
    have heul := euler_first hF (ptA a)
    simp only [Fin.sum_univ_four, ptA, hF0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_one, mul_zero, add_zero] at heul
    exact ⟨hanz, hF0, hFx, by linear_combination heul⟩
  have hB_info : ∀ b ∈ B, b ≠ 0 ∧ eval (ptB b) F = 0 ∧ eval (ptB b) (pderiv 2 F) ≠ 0 ∧
      eval (ptB b) (pderiv 1 F) ≠ 0 := by
    intro b hb
    obtain ⟨h0, hd0⟩ := hrootsB b hb
    have hbnz : b ≠ 0 := fun h => hf2_zero (h ▸ h0)
    have hF0 : eval (ptB b) F = 0 := (slice12_props F b).1 ▸ h0
    have hFz : eval (ptB b) (pderiv 2 F) ≠ 0 := (slice12_props F b).2 ▸ hd0
    have heul := euler_first hF (ptB b)
    simp only [Fin.sum_univ_four, ptB, hF0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_one, mul_zero, zero_add, add_zero] at heul
    have hFy : eval (ptB b) (pderiv 1 F) = -b * eval (ptB b) (pderiv 2 F) := by
      linear_combination heul
    exact ⟨hbnz, hF0, hFz, hFy ▸ mul_ne_zero (neg_ne_zero.mpr hbnz) hFz⟩
  -- Double pigeonhole over A' ×ˢ B' for both bracket non-vanishing conditions
  let badD (a2 b2 : ℂ) : Prop :=
    al1 ^ 2 * (a2 * eval (ptB be1) (pderiv 0 F) + eval (ptB be1) (pderiv 1 F)) *
        (a2 * eval (ptB b2) (pderiv 0 F) + eval (ptB b2) (pderiv 1 F)) -
      a2 ^ 2 * (al1 * eval (ptB be1) (pderiv 0 F) + eval (ptB be1) (pderiv 1 F)) *
        (al1 * eval (ptB b2) (pderiv 0 F) + eval (ptB b2) (pderiv 1 F)) = 0
  let badE (a2 b2 : ℂ) : Prop :=
    be1 ^ 2 * (b2 * eval (ptA al1) (pderiv 2 F) + eval (ptA al1) (pderiv 1 F)) *
        (b2 * eval (ptA a2) (pderiv 2 F) + eval (ptA a2) (pderiv 1 F)) -
      b2 ^ 2 * (be1 * eval (ptA al1) (pderiv 2 F) + eval (ptA al1) (pderiv 1 F)) *
        (be1 * eval (ptA a2) (pderiv 2 F) + eval (ptA a2) (pderiv 1 F)) = 0
  have hbadD_card : ((A' ×ˢ B').filter fun p => badD p.1 p.2).card ≤ B'.card := by
    have hsub : (A' ×ˢ B').filter (fun p => badD p.1 p.2) ⊆
        B'.biUnion (fun b2 => (A'.filter fun a2 => badD a2 b2).image fun a2 => (a2, b2)) := by
      rintro ⟨a2, b2⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_biUnion.mpr ⟨b2, hp.1.2,
        Finset.mem_image.mpr ⟨a2, Finset.mem_filter.mpr ⟨hp.1.1, hp.2⟩, rfl⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ b2 ∈ B', ((A'.filter fun a2 => badD a2 b2).image fun a2 => (a2, b2)).card
        ≤ ∑ _b2 ∈ B', 1 := Finset.sum_le_sum fun b2 hb2 =>
          Finset.card_image_le.trans
            (quad_bracket_card_le_one (hA_info al1 hal1).1 (hB_info be1 hbe1).2.2.2
              (hB_info b2 (Finset.mem_of_mem_erase hb2)).2.2.2 A' (Finset.notMem_erase al1 A))
      _ = B'.card := by simp
  have hbadE_card : ((A' ×ˢ B').filter fun p => badE p.1 p.2).card ≤ A'.card := by
    have hsub : (A' ×ˢ B').filter (fun p => badE p.1 p.2) ⊆
        A'.biUnion (fun a2 => (B'.filter fun b2 => badE a2 b2).image fun b2 => (a2, b2)) := by
      rintro ⟨a2, b2⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_biUnion.mpr ⟨a2, hp.1.1,
        Finset.mem_image.mpr ⟨b2, Finset.mem_filter.mpr ⟨hp.1.2, hp.2⟩, rfl⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ a2 ∈ A', ((B'.filter fun b2 => badE a2 b2).image fun b2 => (a2, b2)).card
        ≤ ∑ _a2 ∈ A', 1 := Finset.sum_le_sum fun a2 ha2 => by
          have h1 := hA_info al1 hal1
          have h2 := hA_info a2 (Finset.mem_of_mem_erase ha2)
          exact Finset.card_image_le.trans (quad_bracket_card_le_one (hB_info be1 hbe1).1
            (h1.2.2.2 ▸ mul_ne_zero (neg_ne_zero.mpr h1.1) h1.2.2.1)
            (h2.2.2.2 ▸ mul_ne_zero (neg_ne_zero.mpr h2.1) h2.2.2.1)
            B' (Finset.notMem_erase be1 B))
      _ = A'.card := by simp
  have hgood_nonempty :
      ((A' ×ˢ B').filter fun p => ¬ badD p.1 p.2 ∧ ¬ badE p.1 p.2).Nonempty := by
    apply Finset.card_pos.mp
    have htot : (A' ×ˢ B').card = (d - 1) * (d - 1) := by
      rw [Finset.card_product, hcardA', hcardB']
    have hcover : A' ×ˢ B' ⊆
        ((A' ×ˢ B').filter fun p => ¬ badD p.1 p.2 ∧ ¬ badE p.1 p.2) ∪
          (((A' ×ˢ B').filter fun p => badD p.1 p.2) ∪
            ((A' ×ˢ B').filter fun p => badE p.1 p.2)) := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h1 : badD p.1 p.2
      · exact Or.inr (Or.inl ⟨hp, h1⟩)
      · by_cases h2 : badE p.1 p.2
        · exact Or.inr (Or.inr ⟨hp, h2⟩)
        · exact Or.inl ⟨hp, h1, h2⟩
    have hle := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    rw [htot] at hle
    have hD : ((A' ×ˢ B').filter fun p => badD p.1 p.2).card ≤ d - 1 :=
      hbadD_card.trans (le_of_eq hcardB')
    have hE : ((A' ×ˢ B').filter fun p => badE p.1 p.2).card ≤ d - 1 :=
      hbadE_card.trans (le_of_eq hcardA')
    have hgt : 2 * (d - 1) < (d - 1) * (d - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  obtain ⟨⟨al2, be2⟩, hmem_good⟩ := hgood_nonempty
  simp only [Finset.mem_filter, Finset.mem_product] at hmem_good
  rcases hmem_good with ⟨⟨hal2', hbe2'⟩, hnotD, hnotE⟩
  have hal2 : al2 ∈ A := Finset.mem_of_mem_erase hal2'
  have hbe2 : be2 ∈ B := Finset.mem_of_mem_erase hbe2'
  have hal_ne : al2 ≠ al1 := Finset.ne_of_mem_erase hal2'
  have hbe_ne : be2 ≠ be1 := Finset.ne_of_mem_erase hbe2'
  obtain ⟨hal1_0, hF_p1, hFx_p1, hFy_p1⟩ := hA_info al1 hal1
  obtain ⟨hal2_0, hF_p2, hFx_p2, hFy_p2⟩ := hA_info al2 hal2
  obtain ⟨hbe1_0, hF_p3, _, _⟩ := hB_info be1 hbe1
  obtain ⟨hbe2_0, hF_p4, _, _⟩ := hB_info be2 hbe2
  -- Construct invertible projective frame matrix T and explicit inverse N
  let c3 : ℂ := be2 / be1
  have hc3_0 : c3 ≠ 0 := div_ne_zero hbe2_0 hbe1_0
  have h1mc3 : 1 - c3 ≠ 0 := by
    simp only [c3]; rw [one_sub_div hbe1_0]
    exact div_ne_zero (sub_ne_zero.mpr hbe_ne.symm) hbe1_0
  have hda : al2 - al1 ≠ 0 := sub_ne_zero.mpr hal_ne
  let c1 : ℂ := al2 * (1 - c3) / (al2 - al1)
  let c2 : ℂ := -al1 * (1 - c3) / (al2 - al1)
  have hc1_0 : c1 ≠ 0 := div_ne_zero (mul_ne_zero hal2_0 h1mc3) hda
  have hc2_0 : c2 ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hal1_0) h1mc3) hda
  let T : Matrix (Fin 4) (Fin 4) ℂ :=
    !![c1 * al1, c2 * al2, 0, 0;
       c1,       c2,       c3, 0;
       0,        0,        c3 * be1, 0;
       0,        0,        0, 1]
  let N : Matrix (Fin 4) (Fin 4) ℂ :=
    !![-1 / (c1 * (al2 - al1)), al2 / (c1 * (al2 - al1)), -al2 / (c1 * (al2 - al1) * be1), 0;
        1 / (c2 * (al2 - al1)), -al1 / (c2 * (al2 - al1)), al1 / (c2 * (al2 - al1) * be1), 0;
        0,                      0,                         1 / (c3 * be1),                 0;
        0,                      0,                         0,                              1]
  have hTN : T * N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, N, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hc1_0, hc2_0, hc3_0, hda, hbe1_0] <;> ring
  have hNT : N * T = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, N, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hc1_0, hc2_0, hc3_0, hda, hbe1_0] <;> ring
  have hTe1 : T.mulVec e1 = c1 • ptA al1 := by
    ext i; fin_cases i <;> simp [T, e1, ptA, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hTe2 : T.mulVec e2 = c2 • ptA al2 := by
    ext i; fin_cases i <;> simp [T, e2, ptA, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hTe3 : T.mulVec e3 = c3 • ptB be1 := by
    ext i; fin_cases i <;> simp [T, e3, ptB, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hTe4 : T.mulVec e4 = ptB be2 := by
    ext i; fin_cases i <;>
      simp [T, e4, ptB, Matrix.mulVec, dotProduct, Fin.sum_univ_four, c1, c2, c3] <;>
      field_simp [hda, hbe1_0] <;> ring
  -- Pull back F along T and verify normalized_frame_cubic hypotheses
  let Ft : Poly4 := linPull T F
  have hFt_hom : Ft.IsHomogeneous d := isHomogeneous_linPull T hF
  have hFt_ne : Ft ≠ 0 := fun h => hF_ne (by
    have := congr_arg (linPull N) h
    simpa [Ft, linPull_comp, hTN, linPull_one] using this)
  have hFt1 : eval e1 Ft = 0 := by
    rw [eval_linPull, hTe1, eval_homog_smul hF, hF_p1, mul_zero]
  have hFt2 : eval e2 Ft = 0 := by
    rw [eval_linPull, hTe2, eval_homog_smul hF, hF_p2, mul_zero]
  have hFt3 : eval e3 Ft = 0 := by
    rw [eval_linPull, hTe3, eval_homog_smul hF, hF_p3, mul_zero]
  have hFt4 : eval e4 Ft = 0 := by
    rw [eval_linPull, hTe4, hF_p4]
  have hpd_scale : ∀ (p q : Fin 4 → ℂ) (c : ℂ) (hTe : T.mulVec p = c • q) (k : Fin 4),
      eval p (pderiv k Ft) =
        c ^ (d - 1) * ∑ i : Fin 4, T i k * eval q (pderiv i F) := by
    intro p q c hTe k
    simp only [Ft, pderiv_linPull, map_sum, map_mul, eval_C, eval_linPull, hTe,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_homog_smul (isHomogeneous_pderiv hF hd1 i)]; ring
  have hb1_eq : eval e1 (pderiv 1 Ft) =
      c1 ^ (d - 1) * c2 * (al2 - al1) * eval (ptA al1) (pderiv 0 F) := by
    rw [hpd_scale e1 (ptA al1) c1 hTe1 1]
    simp only [Fin.sum_univ_four, T, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, hFy_p1]
    ring
  have hg1_eq : eval e1 (pderiv 2 Ft) =
      c1 ^ (d - 1) * c3 * (eval (ptA al1) (pderiv 1 F) + be1 * eval (ptA al1) (pderiv 2 F)) := by
    rw [hpd_scale e1 (ptA al1) c1 hTe1 2]
    simp only [Fin.sum_univ_four, T, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add, add_zero]
    ring
  have ha2_eq : eval e2 (pderiv 0 Ft) =
      c2 ^ (d - 1) * c1 * (al1 - al2) * eval (ptA al2) (pderiv 0 F) := by
    rw [hpd_scale e2 (ptA al2) c2 hTe2 0]
    simp only [Fin.sum_univ_four, T, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, hFy_p2]
    ring
  have hg2_eq : eval e2 (pderiv 2 Ft) =
      c2 ^ (d - 1) * c3 * (eval (ptA al2) (pderiv 1 F) + be1 * eval (ptA al2) (pderiv 2 F)) := by
    rw [hpd_scale e2 (ptA al2) c2 hTe2 2]
    simp only [Fin.sum_univ_four, T, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add, add_zero]
    ring
  have hbeta1_ne : eval e1 (pderiv 1 Ft) ≠ 0 := by
    rw [hb1_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc1_0) hc2_0) hda) hFx_p1
  have halpha2_ne : eval e2 (pderiv 0 Ft) ≠ 0 := by
    rw [ha2_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc2_0) hc1_0)
      (sub_ne_zero.mpr hal_ne.symm)) hFx_p2
  have hdet12_ne :
      (eval e1 (pderiv 1 Ft) + eval e1 (pderiv 2 Ft)) *
        (eval e2 (pderiv 0 Ft) + eval e2 (pderiv 2 Ft)) -
      eval e1 (pderiv 2 Ft) * eval e2 (pderiv 2 Ft) ≠ 0 := by
    have hb1' : eval e1 (pderiv 1 Ft) = c1 ^ (d - 1) * (1 - c3) * eval (ptA al1) (pderiv 1 F) := by
      rw [hb1_eq, hFy_p1]; simp only [c2]; field_simp [hda]
    have ha2' : eval e2 (pderiv 0 Ft) = c2 ^ (d - 1) * (1 - c3) * eval (ptA al2) (pderiv 1 F) := by
      rw [ha2_eq, hFy_p2]; simp only [c1]; field_simp [hda]; ring
    rw [hb1', ha2', hg1_eq, hg2_eq]
    intro h0
    apply hnotE
    change be1 ^ 2 * _ * _ - be2 ^ 2 * _ * _ = 0
    have hmul :
        c1 ^ (d - 1) * c2 ^ (d - 1) *
          (be1 ^ 2 * (be2 * eval (ptA al1) (pderiv 2 F) + eval (ptA al1) (pderiv 1 F)) *
              (be2 * eval (ptA al2) (pderiv 2 F) + eval (ptA al2) (pderiv 1 F)) -
            be2 ^ 2 * (be1 * eval (ptA al1) (pderiv 2 F) + eval (ptA al1) (pderiv 1 F)) *
              (be1 * eval (ptA al2) (pderiv 2 F) + eval (ptA al2) (pderiv 1 F))) = 0 := by
      have hc3b : c3 * be1 = be2 := div_mul_cancel₀ be2 hbe1_0
      calc c1 ^ (d - 1) * c2 ^ (d - 1) * _
          = be1 ^ 2 *
              ((c1 ^ (d - 1) * (1 - c3) * eval (ptA al1) (pderiv 1 F) +
                  c1 ^ (d - 1) * c3 *
                    (eval (ptA al1) (pderiv 1 F) + be1 * eval (ptA al1) (pderiv 2 F))) *
                (c2 ^ (d - 1) * (1 - c3) * eval (ptA al2) (pderiv 1 F) +
                  c2 ^ (d - 1) * c3 *
                    (eval (ptA al2) (pderiv 1 F) + be1 * eval (ptA al2) (pderiv 2 F))) -
                (c1 ^ (d - 1) * c3 *
                    (eval (ptA al1) (pderiv 1 F) + be1 * eval (ptA al1) (pderiv 2 F))) *
                  (c2 ^ (d - 1) * c3 *
                    (eval (ptA al2) (pderiv 1 F) + be1 * eval (ptA al2) (pderiv 2 F)))) := by
              rw [← hc3b]; ring
        _ = 0 := by rw [h0, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (pow_ne_zero _ hc1_0) (pow_ne_zero _ hc2_0))
  have hdet34_ne :
      eval e3 (pderiv 1 Ft) * eval e4 (pderiv 1 Ft) -
        eval e3 (pderiv 0 Ft) * eval e4 (pderiv 0 Ft) ≠ 0 := by
    have ha3_eq : eval e3 (pderiv 0 Ft) =
        c3 ^ (d - 1) * c1 * (al1 * eval (ptB be1) (pderiv 0 F) + eval (ptB be1) (pderiv 1 F)) := by
      rw [hpd_scale e3 (ptB be1) c3 hTe3 0]
      simp [Fin.sum_univ_four, T]; ring
    have hb3_eq : eval e3 (pderiv 1 Ft) =
        c3 ^ (d - 1) * c2 * (al2 * eval (ptB be1) (pderiv 0 F) + eval (ptB be1) (pderiv 1 F)) := by
      rw [hpd_scale e3 (ptB be1) c3 hTe3 1]
      simp [Fin.sum_univ_four, T]; ring
    have ha4_eq : eval e4 (pderiv 0 Ft) =
        c1 * (al1 * eval (ptB be2) (pderiv 0 F) + eval (ptB be2) (pderiv 1 F)) := by
      rw [hpd_scale e4 (ptB be2) 1 (by simpa using hTe4) 0]
      simp [Fin.sum_univ_four, T]; ring
    have hb4_eq : eval e4 (pderiv 1 Ft) =
        c2 * (al2 * eval (ptB be2) (pderiv 0 F) + eval (ptB be2) (pderiv 1 F)) := by
      rw [hpd_scale e4 (ptB be2) 1 (by simpa using hTe4) 1]
      simp [Fin.sum_univ_four, T]; ring
    rw [ha3_eq, hb3_eq, ha4_eq, hb4_eq]
    have hfac :
        c3 ^ (d - 1) * c2 * (al2 * eval (ptB be1) (pderiv 0 F) + eval (ptB be1) (pderiv 1 F)) *
            (c2 * (al2 * eval (ptB be2) (pderiv 0 F) + eval (ptB be2) (pderiv 1 F))) -
          c3 ^ (d - 1) * c1 * (al1 * eval (ptB be1) (pderiv 0 F) + eval (ptB be1) (pderiv 1 F)) *
            (c1 * (al1 * eval (ptB be2) (pderiv 0 F) + eval (ptB be2) (pderiv 1 F))) =
        c3 ^ (d - 1) * ((1 - c3) / (al2 - al1)) ^ 2 *
          (al1 ^ 2 * (al2 * eval (ptB be1) (pderiv 0 F) + eval (ptB be1) (pderiv 1 F)) *
              (al2 * eval (ptB be2) (pderiv 0 F) + eval (ptB be2) (pderiv 1 F)) -
            al2 ^ 2 * (al1 * eval (ptB be1) (pderiv 0 F) + eval (ptB be1) (pderiv 1 F)) *
              (al1 * eval (ptB be2) (pderiv 0 F) + eval (ptB be2) (pderiv 1 F))) := by
      simp only [c1, c2]; field_simp [hda]
    rw [hfac]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ hc3_0) (pow_ne_zero 2 (div_ne_zero h1mc3 hda))) hnotD
  -- Apply normalized_frame_cubic and transport back via N = T⁻¹
  obtain ⟨Gt, hGt_hom, hGt_irr, hGt_ndvd, hn1, hn2, hn3, hn4⟩ :=
    normalized_frame_cubic hd1 hFt_hom hFt_ne hFt1 hFt2 hFt3 hFt4
      hbeta1_ne halpha2_ne hdet12_ne hdet34_ne
  let eqv : Poly4 ≃+* Poly4 := linEquivOfInv T N hTN hNT
  let G : Poly4 := linPull N Gt
  have hTG : linPull T G = Gt := by simp [G, linPull_comp, hNT, linPull_one]
  have hG_hom : G.IsHomogeneous 3 := isHomogeneous_linPull N hGt_hom
  have hG_irr : Irreducible G := (MulEquiv.irreducible_iff eqv.toMulEquiv).mpr hGt_irr
  have hG_ndvd : ¬ (G ∣ F) := by
    rintro ⟨H, hH⟩
    exact hGt_ndvd ⟨linPull T H, by
      have := congr_arg (linPull T) hH
      simpa [Ft, map_mul, hTG] using this⟩
  let L : Poly4 := X 3
  have hL_hom : L.IsHomogeneous 1 := isHomogeneous_X ℂ 3
  have hL_ne : L ≠ 0 := X_ne_zero 3
  let q1 := T.mulVec e1; let q2 := T.mulVec e2; let q3 := T.mulVec e3; let q4 := T.mulVec e4
  have hpd_pair : ∀ (x y : Fin 4 → ℂ),
      x ∈ ({q1, q2, q3, q4} : Finset (Fin 4 → ℂ)) →
      y ∈ ({q1, q2, q3, q4} : Finset (Fin 4 → ℂ)) →
      (x = q1 ∧ y = q2 ∨ x = q1 ∧ y = q3 ∨ x = q1 ∧ y = q4 ∨
        x = q2 ∧ y = q3 ∨ x = q2 ∧ y = q4 ∨ x = q3 ∧ y = q4) →
      ProjDistinct x y := by
    have hmul : ∀ u v : Fin 4 → ℂ, (∀ c : ℂ, u ≠ c • v) →
        ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → ProjDistinct (a • u) (b • v) := by
      intro u v huv a b ha hb c h
      apply huv (a⁻¹ * (c * b))
      ext i
      have hi := congr_fun h i
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      calc u i = a⁻¹ * (a * u i) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        _ = a⁻¹ * (c * b) * v i := by rw [hi]; ring
    have hAA : ProjDistinct (ptA al1) (ptA al2) := fun c h => by
      have h1 : (1 : ℂ) = c := by simpa [ptA] using congr_fun h 1
      have h0 : al1 = c * al2 := by simpa [ptA] using congr_fun h 0
      rw [← h1, one_mul] at h0; exact hal_ne h0.symm
    have hAB : ∀ a b : ℂ, a ≠ 0 → ProjDistinct (ptA a) (ptB b) := fun a b ha c h =>
      ha (by simpa [ptA, ptB] using congr_fun h 0)
    have hBB : ProjDistinct (ptB be1) (ptB be2) := fun c h => by
      have h1 : (1 : ℂ) = c := by simpa [ptB] using congr_fun h 1
      have h2 : be1 = c * be2 := by simpa [ptB] using congr_fun h 2
      rw [← h1, one_mul] at h2; exact hbe_ne h2.symm
    intro x y _ _ hcases
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only [q1, q2]; rw [hTe1, hTe2]; exact hmul _ _ hAA c1 c2 hc1_0 hc2_0
    · dsimp only [q1, q3]; rw [hTe1, hTe3]; exact hmul _ _ (hAB al1 be1 hal1_0) c1 c3 hc1_0 hc3_0
    · dsimp only [q1, q4]; rw [hTe1, hTe4, ← one_smul ℂ (ptB be2)]
      exact hmul _ _ (hAB al1 be2 hal1_0) c1 1 hc1_0 one_ne_zero
    · dsimp only [q2, q3]; rw [hTe2, hTe3]; exact hmul _ _ (hAB al2 be1 hal2_0) c2 c3 hc2_0 hc3_0
    · dsimp only [q2, q4]; rw [hTe2, hTe4, ← one_smul ℂ (ptB be2)]
      exact hmul _ _ (hAB al2 be2 hal2_0) c2 1 hc2_0 one_ne_zero
    · dsimp only [q3, q4]; rw [hTe3, hTe4, ← one_smul ℂ (ptB be2)]
      exact hmul _ _ hBB c3 1 hc3_0 one_ne_zero
  have hq_nz : q1 ≠ 0 ∧ q2 ≠ 0 ∧ q3 ≠ 0 ∧ q4 ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact hc1_0 (by simpa [q1, hTe1, ptA] using congr_fun h 1)
    · intro h; exact hc2_0 (by simpa [q2, hTe2, ptA] using congr_fun h 1)
    · intro h; exact hc3_0 (by simpa [q3, hTe3, ptB] using congr_fun h 1)
    · intro h; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [q4, hTe4, ptB] using congr_fun h 1)
  have hne_of_pd : ∀ {x y : Fin 4 → ℂ}, ProjDistinct x y → x ≠ y :=
    fun h heq => h 1 (by simp [heq])
  let S : Finset (Fin 4 → ℂ) := {q1, q2, q3, q4}
  have hm1 : q1 ∈ S := by simp [S]
  have hm2 : q2 ∈ S := by simp [S]
  have hm3 : q3 ∈ S := by simp [S]
  have hm4 : q4 ∈ S := by simp [S]
  have h12 : ProjDistinct q1 q2 := hpd_pair q1 q2 hm1 hm2 (Or.inl ⟨rfl, rfl⟩)
  have h13 : ProjDistinct q1 q3 := hpd_pair q1 q3 hm1 hm3 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h14 : ProjDistinct q1 q4 := hpd_pair q1 q4 hm1 hm4 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h23 : ProjDistinct q2 q3 :=
    hpd_pair q2 q3 hm2 hm3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h24 : ProjDistinct q2 q4 :=
    hpd_pair q2 q4 hm2 hm4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have h34 : ProjDistinct q3 q4 :=
    hpd_pair q3 q4 hm3 hm4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
  have hScard : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_of_pd h34]
    · simp [hne_of_pd h23, hne_of_pd h24]
    · simp [hne_of_pd h12, hne_of_pd h13, hne_of_pd h14]
  have hnode_all : ∀ p ∈ S, p ≠ 0 ∧ eval p L = 0 ∧ IsNodeOfIntersection F G p := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨hq_nz.1, by simp [L, q1, hTe1, ptA],
        node_transport T N hTN hNT F G e1 (by rwa [hTG])⟩
    · exact ⟨hq_nz.2.1, by simp [L, q2, hTe2, ptA],
        node_transport T N hTN hNT F G e2 (by rwa [hTG])⟩
    · exact ⟨hq_nz.2.2.1, by simp [L, q3, hTe3, ptB],
        node_transport T N hTN hNT F G e3 (by rwa [hTG])⟩
    · exact ⟨hq_nz.2.2.2, by simp [L, q4, hTe4, ptB],
        node_transport T N hTN hNT F G e4 (by rwa [hTG])⟩
  have hdist_all : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ProjDistinct p q := by
    have hsym : ∀ {x y : Fin 4 → ℂ}, y ≠ 0 → ProjDistinct x y → ProjDistinct y x := by
      intro x y hy hxy c hyx
      by_cases hc : c = 0
      · subst hc; simp at hyx; exact hy hyx
      · exact hxy c⁻¹ (by rw [hyx, smul_smul, inv_mul_cancel₀ hc, one_smul])
    intro p hp q hq hpq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact h12
    · exact h13
    · exact h14
    · exact hsym hq_nz.2.1 h12
    · exact absurd rfl hpq
    · exact h23
    · exact h24
    · exact hsym hq_nz.2.2.1 h13
    · exact hsym hq_nz.2.2.1 h23
    · exact absurd rfl hpq
    · exact h34
    · exact hsym hq_nz.2.2.2 h14
    · exact hsym hq_nz.2.2.2 h24
    · exact hsym hq_nz.2.2.2 h34
    · exact absurd rfl hpq
  exact ⟨G, L, S, hG_hom, hG_irr, hG_ndvd, hL_hom, hL_ne, by omega, hnode_all, hdist_all⟩

theorem solution_main :
    ∀ d : ℕ, 5 ≤ d →
      HoldsForVeryGeneralHypersurface d
        HasMoreThanThreeCoplanarNodesWithIrreducibleCubic := by
  intro d hd
  have hd0 : d ≠ 0 := by omega
  have hd1 : 1 ≤ d := by omega
  have hfermat_axis : ∀ i : Fin 4, coeff (Finsupp.single i d) (fermatPoly d) = 1 := by
    intro i
    simp only [fermatPoly, coeff_add, X_pow_eq_monomial, coeff_monomial,
      Finsupp.single_eq_single_iff, hd0, and_false, or_false]
    fin_cases i <;> simp
  have hfermat_s01 : slice01 (fermatPoly d) = Polynomial.X ^ d + 1 := by
    simp [slice01, fermatPoly, zero_pow hd0]
  have hfermat_s12 : slice12 (fermatPoly d) = Polynomial.X ^ d + 1 := by
    simp [slice12, fermatPoly, zero_pow hd0, add_comm]
  let Φ : ℕ → MvPolynomial (DegreeMonomial d) ℂ
    | 0 => X (monAxis d 0)
    | 1 => X (monAxis d 1)
    | 2 => X (monAxis d 2)
    | 3 => resUniv d (mon01 d)
    | _ => resUniv d (mon12 d)
  let Z (n : ℕ) : Set Poly4 :=
    {F : Poly4 | F.IsHomogeneous d ∧ F ≠ 0 ∧
      eval (fun m : DegreeMonomial d => coeff m.1 F) (Φ n) = 0}
  refine ⟨Z, fun n => ?_, fun F hF hF_ne hnotZ => ?_⟩
  · match n with
    | 0 =>
      exact principal_properZariski one_ne_zero (Φ 0) (isHomogeneous_X ℂ _)
        (by simp [Φ, monAxis, hfermat_axis 0])
    | 1 =>
      exact principal_properZariski one_ne_zero (Φ 1) (isHomogeneous_X ℂ _)
        (by simp [Φ, monAxis, hfermat_axis 1])
    | 2 =>
      exact principal_properZariski one_ne_zero (Φ 2) (isHomogeneous_X ℂ _)
        (by simp [Φ, monAxis, hfermat_axis 2])
    | 3 =>
      exact principal_properZariski (by omega) (Φ 3) (resUniv_isHomogeneous d (mon01 d))
        (by
          simp only [Φ]
          rw [eval_resUniv (mon01 d) _
            (map_univPoly_01 (fermatPoly_isHomogeneous d)), hfermat_s01]
          exact fermat_resultant_ne_zero hd1)
    | n + 4 =>
      exact principal_properZariski (by omega) (Φ (n + 4)) (resUniv_isHomogeneous d (mon12 d))
        (by
          simp only [Φ]
          rw [eval_resUniv (mon12 d) _
            (map_univPoly_12 (fermatPoly_isHomogeneous d)), hfermat_s12]
          exact fermat_resultant_ne_zero hd1)
  · have hne : ∀ n : ℕ, eval (fun m : DegreeMonomial d => coeff m.1 F) (Φ n) ≠ 0 :=
      fun n h0 => hnotZ n ⟨hF, hF_ne, h0⟩
    refine open_locus_has_four_nodes hd hF hF_ne
      (by simpa [Φ, monAxis] using hne 0)
      (by simpa [Φ, monAxis] using hne 1)
      (by simpa [Φ, monAxis] using hne 2)
      ?_ ?_
    · have h3 := hne 3
      simp only [Φ] at h3
      rwa [eval_resUniv (mon01 d) _ (map_univPoly_01 hF)] at h3
    · have h4 := hne 4
      simp only [Φ] at h4
      rwa [eval_resUniv (mon12 d) _ (map_univPoly_12 hF)] at h4

end Mo353584Proof

theorem OMA.solution : type_of% @OMA.S_mo_353584.main :=
  Mo353584Proof.solution_main
