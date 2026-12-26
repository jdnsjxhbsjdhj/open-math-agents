import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

open scoped BigOperators
open scoped Matrix

namespace OMA_Osserman_H2_Helpers

lemma symm_dot {S : Matrix (Fin 16) (Fin 16) ℝ} (hS : S.transpose = S) (x y : Fin 16 → ℝ) :
    S.mulVec x ⬝ᵥ y = x ⬝ᵥ S.mulVec y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS]

lemma symm_inv_norm {S : Matrix (Fin 16) (Fin 16) ℝ} (hS : S.transpose = S) (hS2 : S * S = 1)
    (x y : Fin 16 → ℝ) : S.mulVec x ⬝ᵥ S.mulVec y = x ⬝ᵥ y := by
  rw [symm_dot hS, Matrix.mulVec_mulVec, hS2, Matrix.one_mulVec]

lemma anti_dot_self {A B : Matrix (Fin 16) (Fin 16) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) (hAB : A * B = -(B * A)) (v : Fin 16 → ℝ) :
    A.mulVec v ⬝ᵥ B.mulVec v = 0 := by
  have h1 : A.mulVec v ⬝ᵥ B.mulVec v = -(B.mulVec v ⬝ᵥ A.mulVec v) := by
    rw [symm_dot hA, Matrix.mulVec_mulVec, hAB, Matrix.neg_mulVec, dotProduct_neg,
      ← Matrix.mulVec_mulVec, ← symm_dot hB]
  have h2 : B.mulVec v ⬝ᵥ A.mulVec v = A.mulVec v ⬝ᵥ B.mulVec v := dotProduct_comm _ _
  linarith

lemma skew_dot {K : Matrix (Fin 16) (Fin 16) ℝ} (hK : K.transpose = -K) (x y : Fin 16 → ℝ) :
    K.mulVec x ⬝ᵥ y = -(x ⬝ᵥ K.mulVec y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK, Matrix.neg_mulVec, neg_dotProduct,
    neg_neg]

lemma skew_self {K : Matrix (Fin 16) (Fin 16) ℝ} (hK : K.transpose = -K) (v : Fin 16 → ℝ) :
    v ⬝ᵥ K.mulVec v = 0 := by
  have h := skew_dot hK v v
  have hc : K.mulVec v ⬝ᵥ v = v ⬝ᵥ K.mulVec v := dotProduct_comm _ _
  linarith

lemma skew_sq_neg_one_norm {K : Matrix (Fin 16) (Fin 16) ℝ} (hK : K.transpose = -K)
    (hK2 : K * K = -1) (x y : Fin 16 → ℝ) : K.mulVec x ⬝ᵥ K.mulVec y = x ⬝ᵥ y := by
  rw [skew_dot hK, Matrix.mulVec_mulVec, hK2, Matrix.neg_mulVec, Matrix.one_mulVec,
    dotProduct_neg, neg_neg]

/-- Bessel's inequality for an orthonormal family indexed by a `Finset`. -/
lemma bessel_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (e : ι → (Fin 16 → ℝ))
    (horth : ∀ i ∈ s, ∀ j ∈ s, e i ⬝ᵥ e j = if i = j then 1 else 0) (p : Fin 16 → ℝ) :
    ∑ i ∈ s, (e i ⬝ᵥ p) * (e i ⬝ᵥ p) ≤ p ⬝ᵥ p := by
  let q : Fin 16 → ℝ := ∑ i ∈ s, (e i ⬝ᵥ p) • e i
  let r : Fin 16 → ℝ := p - q
  have hnn : 0 ≤ r ⬝ᵥ r := Finset.sum_nonneg fun k _ => mul_self_nonneg (r k)
  have hcross : q ⬝ᵥ p = ∑ i ∈ s, (e i ⬝ᵥ p) * (e i ⬝ᵥ p) := by
    dsimp [q]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
  have hsq : q ⬝ᵥ q = ∑ i ∈ s, (e i ⬝ᵥ p) * (e i ⬝ᵥ p) := by
    dsimp [q]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [smul_dotProduct, smul_eq_mul, dotProduct_sum]
    have : ∑ j ∈ s, e i ⬝ᵥ (e j ⬝ᵥ p) • e j = e i ⬝ᵥ p := by
      have hterm : ∀ j ∈ s, e i ⬝ᵥ (e j ⬝ᵥ p) • e j = if i = j then e i ⬝ᵥ p else 0 := by
        intro j hj
        rw [dotProduct_smul, smul_eq_mul, horth i hi j hj]
        split_ifs with hij
        · subst hij; ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s i]
      simp [hi]
    rw [this]
  have hexp : r ⬝ᵥ r = p ⬝ᵥ p - ∑ i ∈ s, (e i ⬝ᵥ p) * (e i ⬝ᵥ p) := by
    dsimp [r]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm p q, hcross, hsq]
    ring
  linarith

/-- On any `+1`-eigenvector of `T t`, `K` sends it into the `-1`-eigenspace of `T t`. -/
lemma anti_on_pos_eigenspace (T : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ)
    (K : Matrix (Fin 16) (Fin 16) ℝ)
    (hTsym : ∀ s, (T s).transpose = T s)
    (hTsq : ∀ s, T s * T s = 1)
    (hTanti : ∀ s t, s ≠ t → T s * T t = -(T t * T s))
    (hKsym : K.transpose = -K) (hKsq : K * K = -1)
    (heq : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (2 : ℝ) • K.mulVec u + ∑ s, (((T s).mulVec u ⬝ᵥ u) • (T s).mulVec (K.mulVec u) -
        ((T s).mulVec u ⬝ᵥ K.mulVec u) • (T s).mulVec u) = 0)
    (t : Fin 9) (v : Fin 16 → ℝ) (hv : (T t).mulVec v = v) :
    (T t).mulVec (K.mulVec v) = -K.mulVec v := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hnorm_pos : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
      fun h => hv0 (dotProduct_self_eq_zero.1 h.symm)
  suffices hunit : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (T t).mulVec u = u →
      (T t).mulVec (K.mulVec u) = -K.mulVec u by
    let c : ℝ := (Real.sqrt (v ⬝ᵥ v))⁻¹
    have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hnorm_pos).ne'
    have hcu : (c • v) ⬝ᵥ (c • v) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
    have hct : (T t).mulVec (c • v) = c • v := by rw [Matrix.mulVec_smul, hv]
    have hres := hunit (c • v) hcu hct
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_neg] at hres
    exact smul_right_injective _ hc hres
  intro u hu ht
  let w : Fin 16 → ℝ := K.mulVec u
  have hww : w ⬝ᵥ w = 1 := by rw [skew_sq_neg_one_norm hKsym hKsq, hu]
  have huw : u ⬝ᵥ w = 0 := skew_self hKsym u
  have h0 := congrArg (fun x => x ⬝ᵥ w) (heq u hu)
  rw [zero_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, hww, mul_one,
    sum_dotProduct] at h0
  have hsum_split : ∑ s : Fin 9,
      ((((T s).mulVec u ⬝ᵥ u) • (T s).mulVec w -
        ((T s).mulVec u ⬝ᵥ w) • (T s).mulVec u) ⬝ᵥ w) =
      (T t).mulVec w ⬝ᵥ w -
      ∑ s ∈ Finset.univ.erase t, ((T s).mulVec u ⬝ᵥ w) * ((T s).mulVec u ⬝ᵥ w) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
    have hterm_t : ((((T t).mulVec u ⬝ᵥ u) • (T t).mulVec w -
        ((T t).mulVec u ⬝ᵥ w) • (T t).mulVec u) ⬝ᵥ w) = (T t).mulVec w ⬝ᵥ w := by
      rw [ht, hu, one_smul, huw, zero_smul, sub_zero]
    have hterm_s : ∀ s ∈ Finset.univ.erase t,
        ((((T s).mulVec u ⬝ᵥ u) • (T s).mulVec w -
          ((T s).mulVec u ⬝ᵥ w) • (T s).mulVec u) ⬝ᵥ w) =
        -((T s).mulVec u ⬝ᵥ w) * ((T s).mulVec u ⬝ᵥ w) := by
      intro s hs
      have hst : s ≠ t := Finset.ne_of_mem_erase hs
      have hsu : (T s).mulVec u ⬝ᵥ u = 0 := by
        have := anti_dot_self (hTsym s) (hTsym t) (hTanti s t hst) u
        rw [ht] at this; exact this
      rw [hsu, zero_smul, zero_sub, neg_dotProduct, smul_dotProduct, smul_eq_mul, neg_mul]
    rw [hterm_t, Finset.sum_congr rfl hterm_s]
    simp [Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [hsum_split] at h0
  let p : Fin 16 → ℝ := (1 / 2 : ℝ) • (w - (T t).mulVec w)
  let e : Fin 9 → (Fin 16 → ℝ) := fun s => (T s).mulVec u
  have horth : ∀ i ∈ Finset.univ.erase t, ∀ j ∈ Finset.univ.erase t,
      e i ⬝ᵥ e j = if i = j then 1 else 0 := by
    intro i _ j _
    by_cases hij : i = j
    · subst hij; simp [e, symm_inv_norm (hTsym i) (hTsq i), hu]
    · simp [hij, e, anti_dot_self (hTsym i) (hTsym j) (hTanti i j hij)]
  have hproj : ∀ s ∈ Finset.univ.erase t, e s ⬝ᵥ p = (T s).mulVec u ⬝ᵥ w := by
    intro s hs
    have hst : s ≠ t := Finset.ne_of_mem_erase hs
    have hneg : (T t).mulVec (e s) = -(e s) := by
      dsimp [e]
      rw [Matrix.mulVec_mulVec, hTanti t s hst.symm, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ht]
    have hdot_neg : e s ⬝ᵥ (T t).mulVec w = -(e s ⬝ᵥ w) := by
      rw [← symm_dot (hTsym t), hneg, neg_dotProduct]
    dsimp [p]
    rw [dotProduct_smul, smul_eq_mul, dotProduct_sub, hdot_neg]
    ring
  have hp_norm : p ⬝ᵥ p = (1 - (T t).mulVec w ⬝ᵥ w) / 2 := by
    dsimp [p]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hww, symm_inv_norm (hTsym t) (hTsq t), hww, dotProduct_comm w]
    ring
  have hbessel := bessel_finset (Finset.univ.erase t) e horth p
  rw [Finset.sum_congr rfl (fun s hs => by rw [hproj s hs]), hp_norm] at hbessel
  have hle : (T t).mulVec w ⬝ᵥ w ≤ -1 := by linarith
  have hzero_norm : ((T t).mulVec w + w) ⬝ᵥ ((T t).mulVec w + w) = 0 := by
    have hnn : 0 ≤ ((T t).mulVec w + w) ⬝ᵥ ((T t).mulVec w + w) :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have hexp : ((T t).mulVec w + w) ⬝ᵥ ((T t).mulVec w + w) =
        2 + 2 * ((T t).mulVec w ⬝ᵥ w) := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add,
        symm_inv_norm (hTsym t) (hTsq t), hww, dotProduct_comm w]
      ring
    linarith
  have hsum_zero := dotProduct_self_eq_zero.1 hzero_norm
  exact eq_neg_of_add_eq_zero_left hsum_zero

/-- Step 1: K anticommutes with every S t. -/
lemma S_anticomm_K (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (K : Matrix (Fin 16) (Fin 16) ℝ)
    (hSsym : ∀ s, (S s).transpose = S s)
    (hSsq : ∀ s, S s * S s = 1)
    (hSanti : ∀ s t, s ≠ t → S s * S t = -(S t * S s))
    (hKsym : K.transpose = -K) (hKsq : K * K = -1)
    (heq : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (2 : ℝ) • K.mulVec u + ∑ s, (((S s).mulVec u ⬝ᵥ u) • (S s).mulVec (K.mulVec u) -
        ((S s).mulVec u ⬝ᵥ K.mulVec u) • (S s).mulVec u) = 0)
    (t : Fin 9) : S t * K = -(K * S t) := by
  let T : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ := fun s => if s = t then -S s else S s
  have hTsym : ∀ s, (T s).transpose = T s := by
    intro s; dsimp [T]; split_ifs <;> simp [hSsym s]
  have hTsq : ∀ s, T s * T s = 1 := by
    intro s; dsimp [T]; split_ifs <;> simp [hSsq s]
  have hTanti : ∀ s r, s ≠ r → T s * T r = -(T r * T s) := by
    intro s r hsr; dsimp [T]
    by_cases hst : s = t
    · have hrt : r ≠ t := fun h => hsr (hst.trans h.symm)
      simp only [hst, hrt, ↓reduceIte, Matrix.neg_mul, Matrix.mul_neg, hSanti t r (hst ▸ hsr)]
    · by_cases hrt : r = t
      · simp only [hst, hrt, ↓reduceIte, Matrix.mul_neg, Matrix.neg_mul, hSanti s t (hrt ▸ hsr)]
      · simp only [hst, hrt, ↓reduceIte, hSanti s r hsr]
  have hTeq : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (2 : ℝ) • K.mulVec u + ∑ s, (((T s).mulVec u ⬝ᵥ u) • (T s).mulVec (K.mulVec u) -
        ((T s).mulVec u ⬝ᵥ K.mulVec u) • (T s).mulVec u) = 0 := by
    intro u hu
    have hcongr : ∀ s, ((T s).mulVec u ⬝ᵥ u) • (T s).mulVec (K.mulVec u) -
        ((T s).mulVec u ⬝ᵥ K.mulVec u) • (T s).mulVec u =
        ((S s).mulVec u ⬝ᵥ u) • (S s).mulVec (K.mulVec u) -
        ((S s).mulVec u ⬝ᵥ K.mulVec u) • (S s).mulVec u := by
      intro s; dsimp [T]
      by_cases hst : s = t
      · simp only [hst, ↓reduceIte, Matrix.neg_mulVec, neg_dotProduct, neg_smul, smul_neg, neg_neg]
      · simp only [hst, ↓reduceIte]
    simp_rw [hcongr]
    exact heq u hu
  have hvec : ∀ u : Fin 16 → ℝ, (S t * K).mulVec u = -(K * S t).mulVec u := by
    intro u
    let u₁ : Fin 16 → ℝ := (1 / 2 : ℝ) • (u + (S t).mulVec u)
    let u₂ : Fin 16 → ℝ := (1 / 2 : ℝ) • (u - (S t).mulVec u)
    have hu_split : u = u₁ + u₂ := by
      ext i; simp only [u₁, u₂, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hu1 : (S t).mulVec u₁ = u₁ := by
      dsimp [u₁]
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hSsq t,
        Matrix.one_mulVec, add_comm]
    have hu2 : (T t).mulVec u₂ = u₂ := by
      dsimp [T, u₂]
      rw [if_pos rfl, Matrix.neg_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, hSsq t, Matrix.one_mulVec, ← smul_neg, neg_sub]
    have hk1 : (S t).mulVec (K.mulVec u₁) = -K.mulVec u₁ :=
      anti_on_pos_eigenspace S K hSsym hSsq hSanti hKsym hKsq heq t u₁ hu1
    have hk2 : (S t).mulVec (K.mulVec u₂) = K.mulVec u₂ := by
      have h := anti_on_pos_eigenspace T K hTsym hTsq hTanti hKsym hKsq hTeq t u₂ hu2
      dsimp [T] at h
      rw [if_pos rfl, Matrix.neg_mulVec] at h
      exact neg_inj.1 h
    have hs2 : (S t).mulVec u₂ = -u₂ := by
      dsimp [T] at hu2
      rw [if_pos rfl, Matrix.neg_mulVec] at hu2
      exact neg_eq_iff_eq_neg.1 hu2
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu_split,
      Matrix.mulVec_add, Matrix.mulVec_add, hk1, hk2,
      Matrix.mulVec_add, hu1, hs2, Matrix.mulVec_add, Matrix.mulVec_neg, neg_add, neg_neg]
  ext i j
  have h := congrFun (hvec (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using h

/-- Product of `S a` along a list of indices. -/
def prodS (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) : List (Fin 9) → Matrix (Fin 16) (Fin 16) ℝ
  | [] => 1
  | a :: l => S a * prodS S l

lemma prodS_comm_not_mem (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ)
    (hSanti : ∀ s t, s ≠ t → S s * S t = -(S t * S s))
    (t : Fin 9) : ∀ l : List (Fin 9), t ∉ l →
    S t * prodS S l = ((-1 : ℝ) ^ l.length) • (prodS S l * S t)
  | [], _ => by simp [prodS]
  | a :: l, h => by
    have hta : t ≠ a := fun heq => h (heq ▸ List.mem_cons_self ..)
    have htl : t ∉ l := fun hmem => h (List.mem_cons_of_mem a hmem)
    dsimp [prodS]
    calc S t * (S a * prodS S l)
        = (S t * S a) * prodS S l := by rw [Matrix.mul_assoc]
      _ = -(S a * S t) * prodS S l := by rw [hSanti t a hta]
      _ = -(S a * (S t * prodS S l)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(S a * (((-1 : ℝ) ^ l.length) • (prodS S l * S t))) := by
            rw [prodS_comm_not_mem S hSanti t l htl]
      _ = ((-1 : ℝ) ^ (l.length + 1)) • (S a * prodS S l * S t) := by
            rw [Matrix.mul_smul, pow_succ, mul_neg, mul_one, neg_smul, Matrix.mul_assoc]

lemma prodS_comm_mem (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ)
    (hSanti : ∀ s t, s ≠ t → S s * S t = -(S t * S s))
    (t : Fin 9) : ∀ l : List (Fin 9), l.Nodup → t ∈ l →
    S t * prodS S l = ((-1 : ℝ) ^ (l.length - 1)) • (prodS S l * S t)
  | [], _, h => by cases h
  | a :: l, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.1 hmem with rfl | htl
    · dsimp [prodS]
      have hc := prodS_comm_not_mem S hSanti t l hnd.1
      calc S t * (S t * prodS S l)
          = S t * (((-1 : ℝ) ^ l.length) • (prodS S l * S t)) := by rw [hc]
        _ = ((-1 : ℝ) ^ l.length) • (S t * prodS S l * S t) := by
              rw [Matrix.mul_smul, Matrix.mul_assoc]
    · have hta : t ≠ a := fun heq => hnd.1 (heq ▸ htl)
      have hlen : 1 ≤ l.length := List.length_pos_of_mem htl
      dsimp [prodS]
      calc S t * (S a * prodS S l)
          = (S t * S a) * prodS S l := by rw [Matrix.mul_assoc]
        _ = -(S a * S t) * prodS S l := by rw [hSanti t a hta]
        _ = -(S a * (S t * prodS S l)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(S a * (((-1 : ℝ) ^ (l.length - 1)) • (prodS S l * S t))) := by
              rw [prodS_comm_mem S hSanti t l hnd.2 htl]
        _ = ((-1 : ℝ) ^ ((a :: l).length - 1)) • (S a * prodS S l * S t) := by
              rw [Matrix.mul_smul, Matrix.mul_assoc]
              have hexp : (a :: l).length - 1 = (l.length - 1) + 1 := by simp; omega
              rw [hexp, pow_succ, mul_neg, mul_one, neg_smul]

lemma prodS_comm_K (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (K : Matrix (Fin 16) (Fin 16) ℝ)
    (hSK : ∀ s, S s * K = -(K * S s)) : ∀ l : List (Fin 9),
    prodS S l * K = ((-1 : ℝ) ^ l.length) • (K * prodS S l)
  | [] => by simp [prodS]
  | a :: l => by
    dsimp [prodS]
    calc (S a * prodS S l) * K
        = S a * (prodS S l * K) := by rw [Matrix.mul_assoc]
      _ = S a * (((-1 : ℝ) ^ l.length) • (K * prodS S l)) := by rw [prodS_comm_K S K hSK l]
      _ = ((-1 : ℝ) ^ l.length) • ((S a * K) * prodS S l) := by
            rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = ((-1 : ℝ) ^ l.length) • ((-(K * S a)) * prodS S l) := by rw [hSK a]
      _ = ((-1 : ℝ) ^ (l.length + 1)) • (K * (S a * prodS S l)) := by
            rw [Matrix.neg_mul, Matrix.mul_assoc, smul_neg, pow_succ, mul_neg, mul_one, neg_smul]

lemma tri_step (n : ℕ) : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have hdvd : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨(m + 1) * k, by rw [hk]; ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by rw [hk]; ring⟩
    rw [Nat.add_sub_cancel]
    have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [h1, Nat.add_div_of_dvd_right hdvd]
    omega

lemma prodS_mul_self (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ)
    (hSsq : ∀ s, S s * S s = 1)
    (hSanti : ∀ s t, s ≠ t → S s * S t = -(S t * S s)) :
    ∀ l : List (Fin 9), l.Nodup →
    prodS S l * prodS S l = ((-1 : ℝ) ^ (l.length * (l.length - 1) / 2)) • 1
  | [], _ => by simp [prodS]
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    have hc := prodS_comm_not_mem S hSanti a l hnd.1
    have ih := prodS_mul_self S hSsq hSanti l hnd.2
    have hsq_neg : ((-1 : ℝ) ^ l.length) * ((-1 : ℝ) ^ l.length) = 1 := by
      rw [← pow_add, ← two_mul]
      exact (even_two_mul l.length).neg_one_pow
    have hc' : prodS S l * S a = ((-1 : ℝ) ^ l.length) • (S a * prodS S l) := by
      rw [hc, smul_smul, hsq_neg, one_smul]
    dsimp [prodS]
    calc (S a * prodS S l) * (S a * prodS S l)
        = S a * ((prodS S l * S a) * prodS S l) := by simp [Matrix.mul_assoc]
      _ = S a * ((((-1 : ℝ) ^ l.length) • (S a * prodS S l)) * prodS S l) := by rw [hc']
      _ = ((-1 : ℝ) ^ l.length) • (S a * (S a * (prodS S l * prodS S l))) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = ((-1 : ℝ) ^ l.length) • ((S a * S a) * (prodS S l * prodS S l)) := by
            rw [Matrix.mul_assoc]
      _ = ((-1 : ℝ) ^ l.length) • (((-1 : ℝ) ^ (l.length * (l.length - 1) / 2)) • 1) := by
            rw [hSsq a, Matrix.one_mul, ih]
      _ = ((-1 : ℝ) ^ (l.length + l.length * (l.length - 1) / 2)) • 1 := by
            rw [smul_smul, pow_add]
      _ = ((-1 : ℝ) ^ ((a :: l).length * ((a :: l).length - 1) / 2)) • 1 := by
            rw [List.length_cons, Nat.add_sub_cancel, tri_step l.length]

end OMA_Osserman_H2_Helpers

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro S K hSsym hSsq hSanti hKsym hKsq heq
  have hSK : ∀ s, S s * K = -(K * S s) :=
    OMA_Osserman_H2_Helpers.S_anticomm_K S K hSsym hSsq hSanti hKsym hKsq heq
  let all : List (Fin 9) := List.finRange 9
  have hnd : all.Nodup := List.nodup_finRange 9
  have hlen : all.length = 9 := List.length_finRange
  let P : Matrix (Fin 16) (Fin 16) ℝ := OMA_Osserman_H2_Helpers.prodS S all
  have hPcomm : ∀ t : Fin 9, S t * P = P * S t := by
    intro t
    have h := OMA_Osserman_H2_Helpers.prodS_comm_mem S hSanti t all hnd (List.mem_finRange t)
    rw [hlen] at h
    norm_num at h
    exact h
  have hPsq : P * P = 1 := by
    have h := OMA_Osserman_H2_Helpers.prodS_mul_self S hSsq hSanti all hnd
    rw [hlen] at h
    norm_num at h
    exact h
  have hPK : P * K = -(K * P) := by
    have h := OMA_Osserman_H2_Helpers.prodS_comm_K S K hSK all
    rw [hlen] at h
    norm_num at h
    exact h
  let Vp : Submodule ℝ (Fin 16 → ℝ) := LinearMap.ker (P.toLin' - LinearMap.id)
  let Vm : Submodule ℝ (Fin 16 → ℝ) := LinearMap.ker (P.toLin' + LinearMap.id)
  have hVp_mem : ∀ v, v ∈ Vp ↔ P.mulVec v = v := by
    intro v; simp [Vp, LinearMap.mem_ker, sub_eq_zero]
  have hVm_mem : ∀ v, v ∈ Vm ↔ P.mulVec v = -v := by
    intro v; simp [Vm, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  have hcompl : IsCompl Vp Vm := by
    refine ⟨Submodule.disjoint_def.2 fun v h1 h2 => ?_, codisjoint_iff.2 (eq_top_iff.2 fun u _ => ?_)⟩
    · rw [hVp_mem] at h1; rw [hVm_mem] at h2
      ext i
      have hi := congrFun (h1.symm.trans h2) i
      simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
      linarith
    · let u₁ : Fin 16 → ℝ := (1 / 2 : ℝ) • (u + P.mulVec u)
      let u₂ : Fin 16 → ℝ := (1 / 2 : ℝ) • (u - P.mulVec u)
      have hu1 : u₁ ∈ Vp := by
        rw [hVp_mem]; dsimp [u₁]
        rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hPsq,
          Matrix.one_mulVec, add_comm]
      have hu2 : u₂ ∈ Vm := by
        rw [hVm_mem]; dsimp [u₂]
        rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPsq,
          Matrix.one_mulVec, ← smul_neg, neg_sub]
      have hadd : u = u₁ + u₂ := by
        ext i; simp only [u₁, u₂, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [hadd]
      exact Submodule.add_mem_sup hu1 hu2
  let f : Vp →ₗ[ℝ] Vm :=
    { toFun := fun v => ⟨K.mulVec v.1, by
        rw [hVm_mem, Matrix.mulVec_mulVec, hPK, Matrix.neg_mulVec,
          ← Matrix.mulVec_mulVec, (hVp_mem v.1).1 v.2]⟩
      map_add' := fun x y => Subtype.ext (Matrix.mulVec_add K x.1 y.1)
      map_smul' := fun c x => Subtype.ext (Matrix.mulVec_smul K c x.1) }
  let g : Vm →ₗ[ℝ] Vp :=
    { toFun := fun v => ⟨-K.mulVec v.1, by
        rw [hVp_mem, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hPK, Matrix.neg_mulVec,
          neg_neg, ← Matrix.mulVec_mulVec, (hVm_mem v.1).1 v.2, Matrix.mulVec_neg]⟩
      map_add' := fun x y => Subtype.ext (by
        change -K.mulVec (x.1 + y.1) = -K.mulVec x.1 + -K.mulVec y.1
        rw [Matrix.mulVec_add, neg_add])
      map_smul' := fun c x => Subtype.ext (by
        change -K.mulVec (c • x.1) = c • (-K.mulVec x.1)
        rw [Matrix.mulVec_smul, smul_neg]) }
  let eKV : Vp ≃ₗ[ℝ] Vm := LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun v => Subtype.ext (by
      change K.mulVec (-K.mulVec v.1) = v.1
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hKsq, Matrix.neg_mulVec,
        Matrix.one_mulVec, neg_neg]))
    (LinearMap.ext fun v => Subtype.ext (by
      change -K.mulVec (K.mulVec v.1) = v.1
      rw [Matrix.mulVec_mulVec, hKsq, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]))
  have hfin_eq : Module.finrank ℝ Vp = Module.finrank ℝ Vm := eKV.finrank_eq
  have hfin_sum : Module.finrank ℝ Vp + Module.finrank ℝ Vm = 16 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Vp Vm
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_pi, Fintype.card_fin] at h1
    exact h1.symm
  have hfinVp : Module.finrank ℝ Vp = 8 := by omega
  have hVp_ne_bot : Vp ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfinVp
    omega
  obtain ⟨e, he_mem, he_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVp_ne_bot
  have he_pos : 0 < e ⬝ᵥ e :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (e i))
      fun h => he_ne (dotProduct_self_eq_zero.1 h.symm)
  let w : Fin 9 → (Fin 16 → ℝ) := fun k =>
    if k = 0 then e else (S 0 * S k).mulVec e
  have hw_mem : ∀ k : Fin 9, w k ∈ Vp := by
    intro k
    by_cases hk : k = 0
    · simp [w, hk, he_mem]
    · rw [hVp_mem]
      simp only [w, hk, ↓reduceIte]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hPcomm 0, Matrix.mul_assoc,
        ← hPcomm k, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, (hVp_mem e).1 he_mem]
  let w' : Fin 9 → Vp := fun k => ⟨w k, hw_mem k⟩
  have hw_norm : ∀ k : Fin 9, w k ⬝ᵥ w k = e ⬝ᵥ e := by
    intro k
    by_cases hk : k = 0
    · simp [w, hk]
    · simp only [w, hk, ↓reduceIte, ← Matrix.mulVec_mulVec,
        OMA_Osserman_H2_Helpers.symm_inv_norm (hSsym 0) (hSsq 0),
        OMA_Osserman_H2_Helpers.symm_inv_norm (hSsym k) (hSsq k)]
  have hw_orth : ∀ i j : Fin 9, i ≠ j → w i ⬝ᵥ w j = 0 := by
    intro i j hij
    by_cases hi : i = 0
    · have hj : j ≠ 0 := by omega
      simp only [w, hi, hj, ↓reduceIte, ← Matrix.mulVec_mulVec]
      rw [← OMA_Osserman_H2_Helpers.symm_dot (hSsym 0)]
      exact OMA_Osserman_H2_Helpers.anti_dot_self (hSsym 0) (hSsym j) (hSanti 0 j (Ne.symm hj)) e
    · by_cases hj : j = 0
      · simp only [w, hi, hj, ↓reduceIte, ← Matrix.mulVec_mulVec]
        rw [dotProduct_comm, ← OMA_Osserman_H2_Helpers.symm_dot (hSsym 0)]
        exact OMA_Osserman_H2_Helpers.anti_dot_self (hSsym 0) (hSsym i) (hSanti 0 i (Ne.symm hi)) e
      · simp only [w, hi, hj, ↓reduceIte, ← Matrix.mulVec_mulVec,
          OMA_Osserman_H2_Helpers.symm_inv_norm (hSsym 0) (hSsq 0)]
        exact OMA_Osserman_H2_Helpers.anti_dot_self (hSsym i) (hSsym j) (hSanti i j hij) e
  have hli_w : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hdot := congrArg (fun x => x ⬝ᵥ w j) hc
    rw [zero_dotProduct, sum_dotProduct] at hdot
    have hsum : ∑ i : Fin 9, (c i • w i) ⬝ᵥ w j = c j * (e ⬝ᵥ e) := by
      have ht : ∀ i : Fin 9, (c i • w i) ⬝ᵥ w j = if i = j then c j * (e ⬝ᵥ e) else 0 := by
        intro i
        rw [smul_dotProduct, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp [hw_norm]
        · simp [hij, hw_orth i j hij]
      simp [ht]
    rw [hsum] at hdot
    exact (mul_eq_zero.1 hdot).resolve_right he_pos.ne'
  have hli_w' : LinearIndependent ℝ w' := hli_w.of_comp Vp.subtype
  have h9le : 9 ≤ Module.finrank ℝ Vp := by
    have := hli_w'.fintype_card_le_finrank
    simpa [Fintype.card_fin] using this
  omega
