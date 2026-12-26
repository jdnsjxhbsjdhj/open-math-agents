import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H1

open Finset

/-! Part 1: Rank cardinality bounds on (Fin r -> Fin p) -/

private def rankSum {p r : ℕ} (a : Fin r → Fin p) : ℕ :=
  ∑ i : Fin r, (a i).1

private def rankCard (p r k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin r → Fin p)).filter (fun a => rankSum a = k)).card

private theorem rankCard_le_pow (p r k : ℕ) : rankCard p r k ≤ p ^ r := by
  unfold rankCard
  calc ((Finset.univ : Finset (Fin r → Fin p)).filter (fun a => rankSum a = k)).card
      ≤ (Finset.univ : Finset (Fin r → Fin p)).card := Finset.card_filter_le _ _
    _ = p ^ r := by simp

private theorem central_binom_step (t : ℕ) :
    (t + 1) * Nat.choose (2 * t + 2) (t + 1) = 2 * (2 * t + 1) * Nat.choose (2 * t) t := by
  have h1 : (2 * t + 2) * Nat.choose (2 * t + 1) t = (t + 1) * Nat.choose (2 * t + 2) (t + 1) := by
    have := Nat.add_one_mul_choose_eq (2 * t + 1) t
    linarith
  have h2 : (2 * t + 1) * Nat.choose (2 * t) t = (t + 1) * Nat.choose (2 * t + 1) (t + 1) := by
    have := Nat.add_one_mul_choose_eq (2 * t) t
    linarith
  have h3 : Nat.choose (2 * t + 1) t = Nat.choose (2 * t + 1) (t + 1) := by
    have := Nat.choose_symm (show t ≤ 2 * t + 1 by omega)
    have hsub : 2 * t + 1 - t = t + 1 := by omega
    rw [hsub] at this
    exact this.symm
  rw [← h1, h3]
  have h4 : (2 * t + 2) * Nat.choose (2 * t + 1) (t + 1) =
      2 * ((t + 1) * Nat.choose (2 * t + 1) (t + 1)) := by ring
  rw [h4, ← h2]
  ring

private theorem central_binom_sq_mul_le (t : ℕ) :
    (Nat.choose (2 * t) t) ^ 2 * (2 * t + 1) ≤ 4 ^ (2 * t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := central_binom_step t
    have hpos : 0 < (t + 1) ^ 2 := by positivity
    have hmul : (t + 1) ^ 2 * ((Nat.choose (2 * (t + 1)) (t + 1)) ^ 2 * (2 * (t + 1) + 1)) ≤
        (t + 1) ^ 2 * 4 ^ (2 * (t + 1)) := by
      have heq : (t + 1) ^ 2 * ((Nat.choose (2 * (t + 1)) (t + 1)) ^ 2 * (2 * (t + 1) + 1)) =
          4 * (2 * t + 1) * (2 * t + 3) * ((Nat.choose (2 * t) t) ^ 2 * (2 * t + 1)) := by
        have hstep' : (t + 1) * Nat.choose (2 * (t + 1)) (t + 1) =
            2 * (2 * t + 1) * Nat.choose (2 * t) t := by
          simpa [Nat.mul_add] using hstep
        calc (t + 1) ^ 2 * ((Nat.choose (2 * (t + 1)) (t + 1)) ^ 2 * (2 * (t + 1) + 1))
            = ((t + 1) * Nat.choose (2 * (t + 1)) (t + 1)) ^ 2 * (2 * t + 3) := by ring
          _ = (2 * (2 * t + 1) * Nat.choose (2 * t) t) ^ 2 * (2 * t + 3) := by rw [hstep']
          _ = 4 * (2 * t + 1) * (2 * t + 3) * ((Nat.choose (2 * t) t) ^ 2 * (2 * t + 1)) := by ring
      rw [heq]
      have h1 : 4 * (2 * t + 1) * (2 * t + 3) * ((Nat.choose (2 * t) t) ^ 2 * (2 * t + 1)) ≤
          4 * (2 * t + 1) * (2 * t + 3) * 4 ^ (2 * t) :=
        Nat.mul_le_mul_left _ ih
      have h2 : 4 * (2 * t + 1) * (2 * t + 3) ≤ 16 * (t + 1) ^ 2 := by nlinarith
      have h3 : 4 * (2 * t + 1) * (2 * t + 3) * 4 ^ (2 * t) ≤
          16 * (t + 1) ^ 2 * 4 ^ (2 * t) := Nat.mul_le_mul_right _ h2
      have h4 : 16 * (t + 1) ^ 2 * 4 ^ (2 * t) = (t + 1) ^ 2 * 4 ^ (2 * (t + 1)) := by
        have : 4 ^ (2 * (t + 1)) = 4 ^ (2 * t) * 16 := by
          rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]
          norm_num
        rw [this]
        ring
      exact (h1.trans h3).trans (le_of_eq h4)
    exact Nat.le_of_mul_le_mul_left hmul hpos


private theorem rankCard_two_le (r k : ℕ) : rankCard 2 r k ≤ Nat.choose r (r / 2) := by
  have heq : rankCard 2 r k = Nat.choose r k := by
    unfold rankCard
    let f : (Fin r → Fin 2) → Finset (Fin r) :=
      fun a => Finset.univ.filter (fun i => (a i).1 = 1)
    have hf_card : ∀ a : Fin r → Fin 2, (f a).card = rankSum a := by
      intro a
      unfold f rankSum
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro i _
      have hi := (a i).2
      interval_cases (a i).1 <;> simp
    have hbij : ((Finset.univ : Finset (Fin r → Fin 2)).filter (fun a => rankSum a = k)).card =
        ((Finset.univ : Finset (Fin r)).powersetCard k).card := by
      apply Finset.card_bij (fun a _ => f a)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by rw [hf_card, ha]⟩
      · intro a₁ _ a₂ _ h
        ext i
        have hmem : i ∈ f a₁ ↔ i ∈ f a₂ := by rw [h]
        simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have h1 := (a₁ i).2
        have h2 := (a₂ i).2
        omega
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        refine ⟨fun i => if i ∈ s then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hf_card]
          have hfs : f (fun i => if i ∈ s then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩) = s := by
            ext i
            simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ s <;> simp [hi]
          rw [hfs, hs.2]
        · ext i
          simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ s <;> simp [hi]
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [heq]
  exact Nat.choose_le_middle k r


private theorem rankCard_step (p r A : ℕ)
    (h : ∀ k, A * rankCard p r k ≤ p ^ r) :
    ∀ k, A * rankCard p (r + 1) k ≤ p ^ (r + 1) := by
  intro k
  unfold rankCard
  set S := (Finset.univ : Finset (Fin (r + 1) → Fin p)).filter (fun a => rankSum a = k)
  let lastOf : (Fin (r + 1) → Fin p) → Fin p := fun a => a (Fin.last r)
  have hsplit : S.card = ∑ v : Fin p, (S.filter (fun a => lastOf a = v)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := lastOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [hsplit, Finset.mul_sum]
  calc ∑ v : Fin p, A * (S.filter (fun a => lastOf a = v)).card
      ≤ ∑ _v : Fin p, p ^ r := by
        apply Finset.sum_le_sum
        intro v _
        by_cases hvk : v.1 ≤ k
        · set Sv := S.filter (fun a => lastOf a = v)
          have hcard : Sv.card ≤ rankCard p r (k - v.1) := by
            unfold rankCard
            have hinj : Set.InjOn (fun a : Fin (r + 1) → Fin p => Fin.init a) (Sv : Set _) := by
              intro a₁ ha₁ a₂ ha₂ hinit
              simp only [Finset.mem_coe, Sv, Finset.mem_filter] at ha₁ ha₂
              funext i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · change lastOf a₁ = lastOf a₂
                rw [ha₁.2, ha₂.2]
              · exact congrFun hinit j
            calc Sv.card = (Sv.image Fin.init).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ ((Finset.univ : Finset (Fin r → Fin p)).filter (fun a => rankSum a = k - v.1)).card := by
                  apply Finset.card_le_card
                  intro b hb
                  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
                  simp only [Sv, S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
                  have hsum : rankSum a = rankSum (Fin.init a) + (a (Fin.last r)).1 := by
                    unfold rankSum
                    rw [Fin.sum_univ_castSucc]
                    rfl
                  have ha2 : a (Fin.last r) = v := ha.2
                  rw [ha2] at hsum
                  omega
          exact (Nat.mul_le_mul_left A hcard).trans (h (k - v.1))
        · have hemp : S.filter (fun a => lastOf a = v) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro a ha
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
            have hle : (a (Fin.last r)).1 ≤ rankSum a := by
              unfold rankSum
              exact Finset.single_le_sum (f := fun i => (a i).1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last r))
            have ha2 : a (Fin.last r) = v := ha.2
            rw [ha.1, ha2] at hle
            exact hvk hle
          simp [hemp]
    _ = p ^ (r + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ']


private theorem exists_rankCard_ratio_bound_two (A : ℕ) (_hA : 1 ≤ A) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ k : ℕ, A * rankCard 2 r k ≤ 2 ^ r := by
  suffices h0 : ∃ R : ℕ, ∀ k : ℕ, A * rankCard 2 R k ≤ 2 ^ R by
    obtain ⟨R, hR⟩ := h0
    refine ⟨R, fun r hr => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    clear hr
    induction d with
    | zero => simpa using hR
    | succ d ih => exact rankCard_step 2 (R + d) A ih
  refine ⟨2 * A ^ 2, fun k => ?_⟩
  have h1 := rankCard_two_le (2 * A ^ 2) k
  have h2 := central_binom_sq_mul_le (A ^ 2)
  have hdiv : (2 * A ^ 2) / 2 = A ^ 2 := by omega
  rw [hdiv] at h1
  have hsq : (A * rankCard 2 (2 * A ^ 2) k) ^ 2 ≤ (2 ^ (2 * A ^ 2)) ^ 2 := by
    have hA2 : A ^ 2 ≤ 2 * A ^ 2 + 1 := by nlinarith
    calc (A * rankCard 2 (2 * A ^ 2) k) ^ 2
        = (rankCard 2 (2 * A ^ 2) k) ^ 2 * A ^ 2 := by ring
      _ ≤ (Nat.choose (2 * A ^ 2) (A ^ 2)) ^ 2 * (2 * A ^ 2 + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) hA2
      _ ≤ 4 ^ (2 * A ^ 2) := h2
      _ = (2 ^ (2 * A ^ 2)) ^ 2 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 (2 * A ^ 2)]
  by_contra hlt
  have hlt_nat : 2 ^ (2 * A ^ 2) < A * rankCard 2 (2 * A ^ 2) k := lt_of_not_ge hlt
  have : (2 ^ (2 * A ^ 2)) ^ 2 < (A * rankCard 2 (2 * A ^ 2) k) ^ 2 :=
    Nat.pow_lt_pow_left hlt_nat (by norm_num)
  omega

/-! Coefficient bounds for (1 + X + ... + X^(p-1))^r -/

open Polynomial in
private theorem rankCard_eq_coeff (p r k : ℕ) :
    rankCard p r k = ((∑ v ∈ Finset.range p, (X : ℕ[X]) ^ v) ^ r).coeff k := by
  classical
  have h1 : (∑ v ∈ Finset.range p, (X : ℕ[X]) ^ v) ^ r =
      ∑ a : Fin r → Fin p, (X : ℕ[X]) ^ rankSum a := by
    rw [Finset.sum_range]
    calc (∑ v : Fin p, (X : ℕ[X]) ^ v.1) ^ r
        = ∏ _i : Fin r, ∑ v : Fin p, (X : ℕ[X]) ^ v.1 := by simp
      _ = ∑ a : Fin r → Fin p, ∏ i : Fin r, (X : ℕ[X]) ^ (a i).1 := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ = _ := Finset.sum_congr rfl (fun a _ => Finset.prod_pow_eq_pow_sum _ _ _)
  rw [h1, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  unfold rankCard
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl (fun a _ => by simp only [eq_comm])

open Polynomial in
private theorem mixed_coeff_bound (p : ℕ) (hp : 2 ≤ p) (A R : ℕ)
    (hR : ∀ s : ℕ, R ≤ s → ∀ k : ℕ, A * rankCard 2 s k ≤ 2 ^ s) :
    ∀ r s k : ℕ,
      A * ((∑ v ∈ Finset.range p, (X : ℕ[X]) ^ v) ^ r *
        (∑ v ∈ Finset.range 2, (X : ℕ[X]) ^ v) ^ s).coeff k ≤
        2 ^ s * p ^ r + A * 2 ^ R * (p - 1) ^ r := by
  intro r
  induction r with
  | zero =>
    intro s k
    rw [pow_zero, one_mul, ← rankCard_eq_coeff, pow_zero, pow_zero, mul_one, mul_one]
    by_cases hs : R ≤ s
    · exact (hR s hs k).trans (Nat.le_add_right _ _)
    · refine le_trans ?_ (Nat.le_add_left _ _)
      exact Nat.mul_le_mul_left _ ((rankCard_le_pow 2 s k).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  | succ r ih =>
    intro s k
    set P : ℕ[X] := ∑ v ∈ Finset.range p, (X : ℕ[X]) ^ v with hP
    set D : ℕ[X] := ∑ v ∈ Finset.range 2, (X : ℕ[X]) ^ v with hD
    have hsplit : P = D + ∑ v ∈ Finset.Ico 2 p, (X : ℕ[X]) ^ v := by
      rw [hP, hD, Finset.sum_range_add_sum_Ico _ hp]
    have hmul : P ^ (r + 1) * D ^ s =
        P ^ r * D ^ (s + 1) + ∑ v ∈ Finset.Ico 2 p, P ^ r * D ^ s * X ^ v := by
      rw [← Finset.mul_sum]
      calc P ^ (r + 1) * D ^ s = P ^ r * D ^ s * P := by ring
        _ = P ^ r * D ^ s * (D + ∑ v ∈ Finset.Ico 2 p, (X : ℕ[X]) ^ v) := by rw [← hsplit]
        _ = _ := by ring
    rw [hmul, Polynomial.coeff_add, Polynomial.finsetSum_coeff, mul_add, Finset.mul_sum]
    have hterm : ∀ v ∈ Finset.Ico 2 p, A * (P ^ r * D ^ s * X ^ v).coeff k ≤
        2 ^ s * p ^ r + A * 2 ^ R * (p - 1) ^ r := by
      intro v _
      rw [Polynomial.coeff_mul_X_pow']
      split_ifs
      · exact ih s _
      · simp
    have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
    rw [Nat.card_Ico, smul_eq_mul] at hsum
    refine (Nat.add_le_add (ih (s + 1) k) hsum).trans (le_of_eq ?_)
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
    have h1 : 2 + q - 2 = q := by omega
    have h2 : 2 + q - 1 = q + 1 := by omega
    rw [h1, h2]
    ring

private theorem exists_rankCard_ratio_bound (p : ℕ) (hp : 2 ≤ p) (B : ℕ) (hB : 1 ≤ B) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ k : ℕ, B * rankCard p r k ≤ p ^ r := by
  obtain ⟨R, hR⟩ := exists_rankCard_ratio_bound_two (2 * B) (by omega)
  have hmain : ∀ r k : ℕ, 2 * B * rankCard p r k ≤ p ^ r + 2 * B * 2 ^ R * (p - 1) ^ r := by
    intro r k
    have := mixed_coeff_bound p hp (2 * B) R hR r 0 k
    rw [pow_zero, mul_one, pow_zero, one_mul, ← rankCard_eq_coeff] at this
    exact this
  have htend : ∃ N : ℕ, ∀ r : ℕ, N ≤ r → 2 * B * 2 ^ R * (p - 1) ^ r ≤ p ^ r := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hq0 : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) / p := by positivity
    have hq1 : ((p - 1 : ℕ) : ℝ) / p < 1 := by
      rw [div_lt_one hp0]
      exact_mod_cast (show p - 1 < p by omega)
    have hM : (0 : ℝ) < 1 / ((2 * B * 2 ^ R : ℕ) : ℝ) := by
      have : 0 < 2 * B * 2 ^ R := by positivity
      positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).eventually (gt_mem_nhds hM))
    refine ⟨N, fun r hr => ?_⟩
    have h := hN r hr
    have hMpos : (0 : ℝ) < ((2 * B * 2 ^ R : ℕ) : ℝ) := by
      have : 0 < 2 * B * 2 ^ R := by positivity
      exact_mod_cast this
    rw [div_pow, div_lt_div_iff₀ (by positivity) hMpos, one_mul] at h
    have h' : (p - 1) ^ r * (2 * B * 2 ^ R) < p ^ r := by exact_mod_cast h
    rw [mul_comm]
    exact h'.le
  obtain ⟨N, hN⟩ := htend
  refine ⟨N, fun r hr k => ?_⟩
  have h1 := hmain r k
  have h2 := hN r hr
  have h3 : 2 * B * rankCard p r k = 2 * (B * rankCard p r k) := by ring
  omega

private theorem geom_sum_le_pow (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ∑ r ∈ Finset.range k, p ^ r ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_left (p ^ k) hp]

private theorem exists_sum_rankCard_bound (p : ℕ) (hp : 2 ≤ p) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      4 * p ^ 2 * (∑ r ∈ Finset.range k, rankCard p r (r * (p - 1) / 2)) ≤ (p - 1) * p ^ k := by
  have hB : 1 ≤ 8 * p ^ 2 := by
    have : 0 < p ^ 2 := by positivity
    omega
  obtain ⟨R, hR⟩ := exists_rankCard_ratio_bound p hp (8 * p ^ 2) hB
  refine ⟨R + 8 * p ^ 2, by omega, fun k hk => ?_⟩
  have hsplit : 8 * p ^ 2 * (∑ r ∈ Finset.range k, rankCard p r (r * (p - 1) / 2)) ≤
      8 * p ^ 2 * p ^ R + p ^ k := by
    rw [← Finset.sum_range_add_sum_Ico _ (show R ≤ k by omega), mul_add]
    refine Nat.add_le_add ?_ ?_
    · refine Nat.mul_le_mul_left _ ((Finset.sum_le_sum
        (fun r _ => rankCard_le_pow p r _)).trans (geom_sum_le_pow p hp R))
    · rw [Finset.mul_sum]
      refine (Finset.sum_le_sum (fun r hr => hR r (Finset.mem_Ico.mp hr).1 _)).trans ?_
      refine le_trans ?_ (geom_sum_le_pow p hp k)
      refine Finset.sum_le_sum_of_subset ?_
      intro x hx
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
  have hbig : 8 * p ^ 2 * p ^ R ≤ p ^ k := by
    calc 8 * p ^ 2 * p ^ R ≤ p ^ (8 * p ^ 2) * p ^ R :=
          Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ = p ^ (8 * p ^ 2 + R) := (pow_add _ _ _).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hone : p ^ k ≤ (p - 1) * p ^ k := Nat.le_mul_of_pos_left _ (by omega)
  have h8 : 8 * p ^ 2 * (∑ r ∈ Finset.range k, rankCard p r (r * (p - 1) / 2)) =
      2 * (4 * p ^ 2 * (∑ r ∈ Finset.range k, rankCard p r (r * (p - 1) / 2))) := by ring
  omega


private structure SymChain (p r : ℕ) where
  len : ℕ
  pts : Fin (len + 1) → (Fin r → Fin p)
  mono : ∀ i j : Fin (len + 1), i ≤ j → pts i ≤ pts j
  step : ∀ i : Fin len, rankSum (pts i.succ) = rankSum (pts i.castSucc) + 1
  symm : rankSum (pts ⟨0, Nat.zero_lt_succ _⟩) + rankSum (pts (Fin.last len)) = r * (p - 1)

private theorem SymChain.rank_eq {p r : ℕ} (C : SymChain p r) (i : Fin (C.len + 1)) :
    rankSum (C.pts i) = rankSum (C.pts ⟨0, Nat.zero_lt_succ _⟩) + i.1 := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : n < C.len := by omega
    have hstep := C.step ⟨n, hlt⟩
    have hih := ih (by omega)
    have hcast : (⟨n, hlt⟩ : Fin C.len).castSucc = ⟨n, by omega⟩ := rfl
    have hsucc : (⟨n, hlt⟩ : Fin C.len).succ = ⟨n + 1, hn⟩ := rfl
    rw [hsucc, hcast, hih] at hstep
    omega

private theorem SymChain.exists_mid {p r : ℕ} (C : SymChain p r) :
    ∃ i : Fin (C.len + 1), rankSum (C.pts i) = r * (p - 1) / 2 := by
  set s := rankSum (C.pts ⟨0, Nat.zero_lt_succ _⟩)
  have hlast : rankSum (C.pts (Fin.last C.len)) = s + C.len := C.rank_eq (Fin.last C.len)
  have hsym := C.symm
  rw [hlast] at hsym
  refine ⟨⟨r * (p - 1) / 2 - s, by omega⟩, ?_⟩
  rw [C.rank_eq]
  change s + (r * (p - 1) / 2 - s) = r * (p - 1) / 2
  omega

private theorem rankSum_snoc {p r : ℕ} (a : Fin r → Fin p) (v : Fin p) :
    rankSum (Fin.snoc (α := fun _ => Fin p) a v) = rankSum a + v.1 := by
  unfold rankSum
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc]

private theorem snoc_le_snoc {p r : ℕ} {a b : Fin r → Fin p} {u v : Fin p}
    (hab : a ≤ b) (huv : u ≤ v) :
    Fin.snoc (α := fun _ => Fin p) a u ≤ Fin.snoc (α := fun _ => Fin p) b v := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [Fin.snoc] using huv
  · simpa [Fin.snoc] using hab j

private def hookChain {p r : ℕ} (hp : 0 < p) (C : SymChain p r)
    (t : Fin (min C.len (p - 1) + 1)) : SymChain p (r + 1) where
  len := C.len + (p - 1) - 2 * t.1
  pts := fun idx =>
    if h : idx.1 ≤ p - 1 - t.1 then
      Fin.snoc (α := fun _ => Fin p) (C.pts ⟨t.1, by have := t.2; omega⟩)
        ⟨idx.1, by have := t.2; omega⟩
    else
      Fin.snoc (α := fun _ => Fin p)
        (C.pts ⟨t.1 + (idx.1 - (p - 1 - t.1)), by have := t.2; have := idx.2; omega⟩)
        ⟨p - 1 - t.1, by have := t.2; omega⟩
  mono := by
    intro i j hij
    have ht := t.2
    have hi2 := i.2
    have hj2 := j.2
    have hij' : i.1 ≤ j.1 := hij
    by_cases hi : i.1 ≤ p - 1 - t.1 <;> by_cases hj : j.1 ≤ p - 1 - t.1
    · simp only [dif_pos hi, dif_pos hj]
      exact snoc_le_snoc le_rfl (by exact hij')
    · simp only [dif_pos hi, dif_neg hj]
      exact snoc_le_snoc (C.mono _ _ (show t.1 ≤ t.1 + (j.1 - (p - 1 - t.1)) by omega))
        (show i.1 ≤ p - 1 - t.1 by omega)
    · omega
    · simp only [dif_neg hi, dif_neg hj]
      exact snoc_le_snoc
        (C.mono _ _ (show t.1 + (i.1 - (p - 1 - t.1)) ≤ t.1 + (j.1 - (p - 1 - t.1)) by omega))
        le_rfl
  step := by
    intro i
    have ht := t.2
    have hi2 := i.2
    have hcs : (i.castSucc).1 = i.1 := rfl
    have hsu : (i.succ).1 = i.1 + 1 := rfl
    by_cases h1 : i.1 + 1 ≤ p - 1 - t.1
    · have h0 : i.1 ≤ p - 1 - t.1 := by omega
      simp only [hsu, hcs, dif_pos h1, dif_pos h0, rankSum_snoc]
      omega
    · by_cases h0 : i.1 ≤ p - 1 - t.1
      · have heq : i.1 = p - 1 - t.1 := by omega
        simp only [hsu, hcs, dif_neg h1, dif_pos h0, rankSum_snoc]
        conv_lhs => rw [C.rank_eq]
        conv_rhs => rw [C.rank_eq]
        dsimp only
        omega
      · simp only [hsu, hcs, dif_neg h1, dif_neg h0, rankSum_snoc]
        conv_lhs => rw [C.rank_eq]
        conv_rhs => rw [C.rank_eq]
        dsimp only
        omega
  symm := by
    have ht := t.2
    have h0 : (0 : ℕ) ≤ p - 1 - t.1 := Nat.zero_le _
    simp only [dif_pos h0, rankSum_snoc]
    have hrp : (r + 1) * (p - 1) = r * (p - 1) + (p - 1) := by ring
    have hlast_val : (Fin.last (C.len + (p - 1) - 2 * t.1)).1 = C.len + (p - 1) - 2 * t.1 := rfl
    by_cases hlast : C.len + (p - 1) - 2 * t.1 ≤ p - 1 - t.1
    · have htm : t.1 = C.len := by omega
      simp only [hlast_val, dif_pos hlast, rankSum_snoc]
      have hl1 := C.rank_eq ⟨t.1, by omega⟩
      have hl : rankSum (C.pts (Fin.last C.len)) =
          rankSum (C.pts ⟨0, Nat.zero_lt_succ _⟩) + C.len := C.rank_eq (Fin.last C.len)
      have hsym := C.symm
      rw [hl] at hsym
      rw [hl1]
      dsimp only
      omega
    · simp only [hlast_val, dif_neg hlast, rankSum_snoc]
      have hl1 := C.rank_eq ⟨t.1, by omega⟩
      have hl2 := C.rank_eq ⟨t.1 + (C.len + (p - 1) - 2 * t.1 - (p - 1 - t.1)), by omega⟩
      have hl : rankSum (C.pts (Fin.last C.len)) =
          rankSum (C.pts ⟨0, Nat.zero_lt_succ _⟩) + C.len := C.rank_eq (Fin.last C.len)
      have hsym := C.symm
      rw [hl] at hsym
      rw [hl1, hl2]
      dsimp only
      omega

private theorem exists_symChain_partition (p : ℕ) (hp : 0 < p) :
    ∀ r : ℕ, ∃ (ι : Type) (_ : Fintype ι) (C : ι → SymChain p r),
      ∀ a : Fin r → Fin p, ∃! idx : Σ i : ι, Fin ((C i).len + 1), (C idx.1).pts idx.2 = a := by
  intro r
  induction r with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ =>
      { len := 0
        pts := fun _ => Fin.elim0
        mono := fun _ _ _ => le_rfl
        step := fun i => Fin.elim0 i
        symm := by simp [rankSum] }, ?_⟩
    intro a
    refine ⟨⟨(), ⟨0, Nat.zero_lt_succ _⟩⟩, ?_, ?_⟩
    · ext i; exact Fin.elim0 i
    · rintro ⟨⟨⟩, ⟨j, hj⟩⟩ _
      dsimp only at hj
      have : j = 0 := by omega
      subst this; rfl
  | succ r ih =>
    obtain ⟨ι, hfin, C, hpart⟩ := ih
    let : Fintype ι := hfin
    let ι' := Σ i : ι, Fin (min (C i).len (p - 1) + 1)
    let C' : ι' → SymChain p (r + 1) := fun ⟨i, t⟩ => hookChain hp (C i) t
    refine ⟨ι', inferInstance, C', ?_⟩
    intro a
    set a₀ := Fin.init a
    set v := a (Fin.last r)
    obtain ⟨⟨i₀, u₀⟩, hu₀, huniq⟩ := hpart a₀
    set t₀val := min u₀.1 (p - 1 - v.1)
    have hu₀2 := u₀.2
    have hv2 := v.2
    have ht₀lt : t₀val < min (C i₀).len (p - 1) + 1 := by omega
    let t₀ : Fin (min (C i₀).len (p - 1) + 1) := ⟨t₀val, ht₀lt⟩
    have hlen' : (C' ⟨i₀, t₀⟩).len = (C i₀).len + (p - 1) - 2 * t₀val := rfl
    let k₀val : ℕ := if u₀.1 ≤ p - 1 - v.1 then v.1 else (p - 1 - t₀val) + (u₀.1 - t₀val)
    have hk₀lt : k₀val < (C' ⟨i₀, t₀⟩).len + 1 := by
      rw [hlen']
      dsimp only [k₀val, t₀val]
      split_ifs <;> omega
    let k₀ : Fin ((C' ⟨i₀, t₀⟩).len + 1) := ⟨k₀val, hk₀lt⟩
    have hk₀2 : k₀.1 < (C i₀).len + (p - 1) - 2 * t₀.1 + 1 := by
      simpa [hlen'] using k₀.2
    have hsnoc_a : Fin.snoc (α := fun _ => Fin p) a₀ v = a := by
      funext j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [v]
      · simp [a₀, Fin.init]
    refine ⟨⟨⟨i₀, t₀⟩, k₀⟩, ?_, ?_⟩
    · dsimp only [C', hookChain]
      by_cases huv : u₀.1 ≤ p - 1 - v.1
      · have hle : k₀.1 ≤ p - 1 - t₀.1 := by
          change k₀val ≤ p - 1 - t₀val
          dsimp only [k₀val, t₀val]
          rw [if_pos huv]
          omega
        rw [dif_pos hle]
        have hu_eq : (⟨t₀.1, by have := t₀.2; omega⟩ : Fin ((C i₀).len + 1)) = u₀ := by
          ext; change t₀val = u₀.1; dsimp only [t₀val]; omega
        have hv_eq : (⟨k₀.1, by have := t₀.2; omega⟩ : Fin p) = v := by
          ext; change k₀val = v.1; dsimp only [k₀val]; rw [if_pos huv]
        rw [hu_eq, hv_eq, hu₀, hsnoc_a]
      · have hgt : ¬ k₀.1 ≤ p - 1 - t₀.1 := by
          change ¬ k₀val ≤ p - 1 - t₀val
          dsimp only [k₀val, t₀val]
          rw [if_neg huv]
          omega
        rw [dif_neg hgt]
        have hu_eq : (⟨t₀.1 + (k₀.1 - (p - 1 - t₀.1)), by have := t₀.2; omega⟩ :
            Fin ((C i₀).len + 1)) = u₀ := by
          ext; change t₀val + (k₀val - (p - 1 - t₀val)) = u₀.1
          dsimp only [k₀val, t₀val]; rw [if_neg huv]; omega
        have hv_eq : (⟨p - 1 - t₀.1, by have := t₀.2; omega⟩ : Fin p) = v := by
          ext; change p - 1 - t₀val = v.1
          dsimp only [t₀val]; omega
        rw [hu_eq, hv_eq, hu₀, hsnoc_a]
    · rintro ⟨⟨i, t⟩, k⟩ hk_eq
      dsimp only [C', hookChain] at hk_eq
      have ht2 := t.2
      have hk2 : k.1 < (C i).len + (p - 1) - 2 * t.1 + 1 := k.2
      by_cases hk : k.1 ≤ p - 1 - t.1
      · rw [dif_pos hk] at hk_eq
        have hinit : (C i).pts ⟨t.1, by omega⟩ = a₀ := by
          have := congrArg Fin.init hk_eq
          simpa [a₀] using this
        have hlast : (⟨k.1, by omega⟩ : Fin p) = v := by
          have := congrFun hk_eq (Fin.last r)
          simpa [v] using this
        have hiu := huniq ⟨i, ⟨t.1, by omega⟩⟩ hinit
        have hi : i = i₀ := congrArg Sigma.fst hiu
        subst hi
        have hu : (⟨t.1, by omega⟩ : Fin ((C i).len + 1)) = u₀ := eq_of_heq (Sigma.mk.inj hiu).2
        have htv : t.1 = u₀.1 := congrArg Fin.val hu
        have hkv : k.1 = v.1 := congrArg Fin.val hlast
        have huv : u₀.1 ≤ p - 1 - v.1 := by omega
        have ht_eq : t = t₀ := by
          ext; change t.1 = t₀val; dsimp only [t₀val]; omega
        subst ht_eq
        have hk_eq' : k = k₀ := by
          ext; change k.1 = k₀val; dsimp only [k₀val]; rw [if_pos huv]; exact hkv
        subst hk_eq'
        rfl
      · rw [dif_neg hk] at hk_eq
        have hinit : (C i).pts ⟨t.1 + (k.1 - (p - 1 - t.1)), by omega⟩ = a₀ := by
          have := congrArg Fin.init hk_eq
          simpa [a₀] using this
        have hlast : (⟨p - 1 - t.1, by omega⟩ : Fin p) = v := by
          have := congrFun hk_eq (Fin.last r)
          simpa [v] using this
        have hiu := huniq ⟨i, ⟨t.1 + (k.1 - (p - 1 - t.1)), by omega⟩⟩ hinit
        have hi : i = i₀ := congrArg Sigma.fst hiu
        subst hi
        have hu : (⟨t.1 + (k.1 - (p - 1 - t.1)), by omega⟩ : Fin ((C i).len + 1)) = u₀ :=
          eq_of_heq (Sigma.mk.inj hiu).2
        have huv_val : t.1 + (k.1 - (p - 1 - t.1)) = u₀.1 := congrArg Fin.val hu
        have hvv : p - 1 - t.1 = v.1 := congrArg Fin.val hlast
        have huv : ¬ u₀.1 ≤ p - 1 - v.1 := by omega
        have ht_eq : t = t₀ := by
          ext; change t.1 = t₀val; dsimp only [t₀val]; omega
        subst ht_eq
        have hk_eq' : k = k₀ := by
          ext; change k.1 = k₀val; dsimp only [k₀val]; rw [if_neg huv]; omega
        subst hk_eq'
        rfl

private theorem antichain_card_le_rankCard (p r : ℕ) (hp : 0 < p)
    (A : Finset (Fin r → Fin p))
    (hA : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → a = b) :
    A.card ≤ rankCard p r (r * (p - 1) / 2) := by
  classical
  obtain ⟨ι, hfin, C, hpart⟩ := exists_symChain_partition p hp r
  let : Fintype ι := hfin
  let midOf : ι → {a : Fin r → Fin p // rankSum a = r * (p - 1) / 2} :=
    fun i => ⟨(C i).pts (Classical.choose (C i).exists_mid),
      Classical.choose_spec (C i).exists_mid⟩
  have hmid_inj : Function.Injective midOf := by
    intro i₁ i₂ heq
    have hval : (C i₁).pts (Classical.choose (C i₁).exists_mid) =
        (C i₂).pts (Classical.choose (C i₂).exists_mid) := congrArg Subtype.val heq
    obtain ⟨idx₀, _, huniq⟩ := hpart ((C i₁).pts (Classical.choose (C i₁).exists_mid))
    have h1 : (⟨i₁, Classical.choose (C i₁).exists_mid⟩ : Σ i : ι, Fin ((C i).len + 1)) = idx₀ :=
      huniq _ rfl
    have h2 : (⟨i₂, Classical.choose (C i₂).exists_mid⟩ : Σ i : ι, Fin ((C i).len + 1)) = idx₀ :=
      huniq _ hval.symm
    exact congrArg Sigma.fst (h1.trans h2.symm)
  have hι_le : Fintype.card ι ≤ rankCard p r (r * (p - 1) / 2) := by
    unfold rankCard
    have h1 : Fintype.card ι ≤ Fintype.card {a : Fin r → Fin p // rankSum a = r * (p - 1) / 2} :=
      Fintype.card_le_of_injective midOf hmid_inj
    simpa [Fintype.card_subtype] using h1
  let chainOf : (Fin r → Fin p) → ι := fun a => (Classical.choose (hpart a)).1
  have hA_inj : Set.InjOn chainOf (A : Set _) := by
    intro a₁ ha₁ a₂ ha₂ heq
    set idx₁ := Classical.choose (hpart a₁)
    set idx₂ := Classical.choose (hpart a₂)
    have hspec₁ : (C idx₁.1).pts idx₁.2 = a₁ := (Classical.choose_spec (hpart a₁)).1
    have hspec₂ : (C idx₂.1).pts idx₂.2 = a₂ := (Classical.choose_spec (hpart a₂)).1
    have hi : idx₁.1 = idx₂.1 := heq
    rcases le_total idx₁.2.1 idx₂.2.1 with hle | hle
    · have hle' : a₁ ≤ a₂ := by
        rw [← hspec₁, ← hspec₂]
        rcases idx₁ with ⟨i₁, u₁⟩
        rcases idx₂ with ⟨i₂, u₂⟩
        dsimp only at hi hle ⊢
        subst hi
        exact (C i₁).mono u₁ u₂ hle
      exact hA a₁ ha₁ a₂ ha₂ hle'
    · have hle' : a₂ ≤ a₁ := by
        rw [← hspec₁, ← hspec₂]
        rcases idx₁ with ⟨i₁, u₁⟩
        rcases idx₂ with ⟨i₂, u₂⟩
        dsimp only at hi hle ⊢
        subst hi
        exact (C i₁).mono u₂ u₁ hle
      exact (hA a₂ ha₂ a₁ ha₁ hle').symm
  calc A.card = (A.image chainOf).card := (Finset.card_image_of_injOn hA_inj).symm
    _ ≤ (Finset.univ : Finset ι).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card ι := Finset.card_univ
    _ ≤ rankCard p r (r * (p - 1) / 2) := hι_le

/-! Part 3: BKR Transversal and Permutation Module Generation Bound -/

private theorem exists_subnormal_step {Q : Type*} [Group Q] [Finite Q]
    {p : ℕ} [hp : Fact p.Prime] (hQ : IsPGroup p Q)
    (H : Subgroup Q) (hH : H ≠ ⊤) :
    ∃ (G₁ : Subgroup Q) (g : Q),
      H ≤ G₁ ∧
      G₁.index * p = H.index ∧
      (∀ x ∈ H, g * x * g⁻¹ ∈ H) ∧
      g ∈ G₁ ∧
      (∀ y ∈ G₁, ∃ (a : Fin p) (u : Q), u ∈ H ∧ y = g ^ a.1 * u) := by
  have : Group.IsNilpotent Q := hQ.isNilpotent
  have hnc : NormalizerCondition Q := Group.normalizerCondition_of_isNilpotent
  have hlt : H < Subgroup.normalizer (H : Set Q) := hnc H (lt_top_iff_ne_top.mpr hH)
  set N := Subgroup.normalizer (H : Set Q)
  let HN : Subgroup N := H.subgroupOf N
  have : HN.Normal := by
    constructor
    intro n hn m
    change m.1 * n.1 * m.1⁻¹ ∈ H
    exact (Subgroup.mem_normalizer_iff.mp m.2 n.1).mp hn
  have hN_p : IsPGroup p N := hQ.to_subgroup N
  have hQuot_p : IsPGroup p (N ⧸ HN) := hN_p.to_quotient HN
  have hQuot_nt : Nontrivial (N ⧸ HN) := by
    obtain ⟨x, hxN, hxH⟩ := SetLike.exists_of_lt hlt
    refine ⟨⟨QuotientGroup.mk ⟨x, hxN⟩, 1, ?_⟩⟩
    intro heq
    have : (⟨x, hxN⟩ : N) ∈ HN := (QuotientGroup.eq_one_iff _).mp heq
    exact hxH this
  have hdvd : p ∣ Nat.card (N ⧸ HN) := by
    rcases hQuot_p.card_eq_or_dvd with h1 | h2
    · exfalso
      have : Subsingleton (N ⧸ HN) := Finite.card_le_one_iff_subsingleton.mp (le_of_eq h1)
      exact not_subsingleton (N ⧸ HN) this
    · exact h2
  let : Fintype (N ⧸ HN) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card p hdvd
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
  let K : Subgroup N := (Subgroup.zpowers (QuotientGroup.mk g₀ : N ⧸ HN)).comap (QuotientGroup.mk' HN)
  let G₁ : Subgroup Q := K.map N.subtype
  have hHleG₁ : H ≤ G₁ := by
    intro x hx
    have hxN : x ∈ N := hlt.le hx
    refine ⟨⟨x, hxN⟩, ?_, rfl⟩
    show QuotientGroup.mk (⟨x, hxN⟩ : N) ∈ Subgroup.zpowers _
    have : QuotientGroup.mk (⟨x, hxN⟩ : N) = (1 : N ⧸ HN) := (QuotientGroup.eq_one_iff _).mpr hx
    rw [this]
    exact one_mem _
  have hG₁_mem : g₀.1 ∈ G₁ := by
    refine ⟨g₀, ?_, rfl⟩
    exact Subgroup.mem_zpowers (QuotientGroup.mk g₀ : N ⧸ HN)
  have hnorm : ∀ x ∈ H, g₀.1 * x * g₀.1⁻¹ ∈ H := by
    intro x hx
    exact (Subgroup.mem_normalizer_iff.mp g₀.2 x).mp hx
  have hdecomp : ∀ y ∈ G₁, ∃ (a : Fin p) (u : Q), u ∈ H ∧ y = g₀.1 ^ a.1 * u := by
    intro y hy
    obtain ⟨yN, hyK, rfl⟩ := hy
    have hmem : QuotientGroup.mk yN ∈ Subgroup.zpowers (QuotientGroup.mk g₀ : N ⧸ HN) := hyK
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    set r := (k % (p : ℤ)).toNat
    have hr_lt : r < p := by
      have hppos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
      have h1 : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k hppos.ne'
      have h2 : k % (p : ℤ) < p := Int.emod_lt_of_pos k hppos
      omega
    have hk_eq : (QuotientGroup.mk g₀ : N ⧸ HN) ^ k = (QuotientGroup.mk g₀ : N ⧸ HN) ^ r := by
      have h1 : (QuotientGroup.mk g₀ : N ⧸ HN) ^ k =
          (QuotientGroup.mk g₀ : N ⧸ HN) ^ (k % (orderOf (QuotientGroup.mk g₀ : N ⧸ HN) : ℤ)) :=
        (zpow_mod_orderOf _ _).symm
      rw [hq] at h1
      rw [h1]
      have hnn : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (by exact_mod_cast hp.out.ne_zero)
      conv_lhs => rw [← Int.toNat_of_nonneg hnn]
      rw [zpow_natCast]
    rw [hk_eq] at hk
    have hquot_eq : (QuotientGroup.mk (g₀ ^ r) : N ⧸ HN) = QuotientGroup.mk yN := by
      simpa [QuotientGroup.mk_pow] using hk
    have hu_mem : (g₀ ^ r)⁻¹ * yN ∈ HN := QuotientGroup.eq.mp hquot_eq
    refine ⟨⟨r, hr_lt⟩, ((g₀ ^ r)⁻¹ * yN).1, hu_mem, ?_⟩
    simp
  have hrel_idx : (H.subgroupOf G₁).index = p := by
    have heq_card : Nat.card (G₁ ⧸ H.subgroupOf G₁) = p := by
      let toN : G₁ →* N :=
        { toFun := fun x => ⟨x.1, by
            obtain ⟨yN, _, hy⟩ := x.2
            rw [← hy]; exact yN.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      let φ : G₁ →* N ⧸ HN := (QuotientGroup.mk' HN).comp toN
      have hker : φ.ker = H.subgroupOf G₁ := by
        ext x
        simp only [MonoidHom.mem_ker, φ, toN, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
          QuotientGroup.mk'_apply, Subgroup.mem_subgroupOf]
        exact QuotientGroup.eq_one_iff _
      have hrange : φ.range = Subgroup.zpowers (QuotientGroup.mk g₀ : N ⧸ HN) := by
        ext z
        constructor
        · rintro ⟨x, rfl⟩
          obtain ⟨yN, hyK, hy⟩ := x.2
          have htoN : toN x = yN := Subtype.ext hy.symm
          change QuotientGroup.mk (toN x) ∈ Subgroup.zpowers _
          rw [htoN]
          exact hyK
        · intro hz
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
          refine ⟨⟨(g₀ ^ k).1, ⟨g₀ ^ k, ?_, rfl⟩⟩, ?_⟩
          · show QuotientGroup.mk (g₀ ^ k) ∈ Subgroup.zpowers _
            rw [QuotientGroup.mk_zpow]
            exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
          · change QuotientGroup.mk (g₀ ^ k) = _
            rw [QuotientGroup.mk_zpow]
      have hHG₁_norm : (H.subgroupOf G₁).Normal := by
        rw [← hker]
        exact MonoidHom.normal_ker φ
      have h1 : Nat.card (G₁ ⧸ H.subgroupOf G₁) = Nat.card (G₁ ⧸ φ.ker) :=
        Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hker.symm).toEquiv
      have h2 : Nat.card (G₁ ⧸ φ.ker) = Nat.card φ.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
      rw [h1, h2, hrange, Nat.card_zpowers, hq]
    exact heq_card
  have hidx : G₁.index * p = H.index := by
    rw [← hrel_idx, mul_comm]
    exact Subgroup.relIndex_mul_index hHleG₁
  exact ⟨G₁, g₀.1, hHleG₁, hidx, hnorm, hG₁_mem, hdecomp⟩

private theorem exists_subnormal_chain {Q : Type*} [Group Q] [Finite Q]
    {p : ℕ} [hp : Fact p.Prime] (hQ : IsPGroup p Q) :
    ∀ (r : ℕ) (H : Subgroup Q), H.index = p ^ r →
      ∃ (G : Fin (r + 1) → Subgroup Q) (g : Fin r → Q),
        G 0 = H ∧ G (Fin.last r) = ⊤ ∧
        (∀ i : Fin r, G i.castSucc ≤ G i.succ) ∧
        (∀ i : Fin r, ∀ x ∈ G i.castSucc, g i * x * (g i)⁻¹ ∈ G i.castSucc) ∧
        (∀ i : Fin r, g i ∈ G i.succ) ∧
        (∀ i : Fin r, ∀ y ∈ G i.succ, ∃ (a : Fin p) (u : Q), u ∈ G i.castSucc ∧ y = g i ^ a.1 * u) := by
  intro r
  induction r with
  | zero =>
    intro H hH
    have htop : H = ⊤ := Subgroup.index_eq_one.mp (by simpa using hH)
    refine ⟨fun _ => H, Fin.elim0, rfl, htop, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro H hH
    have hHne : H ≠ ⊤ := by
      intro htop
      rw [htop, Subgroup.index_top] at hH
      have : 1 < p ^ (r + 1) := one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero r)
      omega
    obtain ⟨G₁, g₀, hHle, hidx, hnorm, hg₀, hdec⟩ := exists_subnormal_step hQ H hHne
    have hG₁_idx : G₁.index = p ^ r := by
      rw [pow_succ] at hH
      exact Nat.eq_of_mul_eq_mul_right hp.out.pos (hidx.trans hH)
    obtain ⟨G', g', hG'0, hG'last, hG'le, hG'norm, hG'mem, hG'dec⟩ := ih G₁ hG₁_idx
    refine ⟨Fin.cons H G', Fin.cons g₀ g', rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact hG'last
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [hG'0] using hHle
      · exact hG'le j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro x hx
        exact hnorm x hx
      · intro x hx
        exact hG'norm j x hx
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [hG'0] using hg₀
      · exact hG'mem j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro y hy
        change y ∈ G' 0 at hy
        rw [hG'0] at hy
        exact hdec y hy
      · intro y hy
        exact hG'dec j y hy

private def colexLt {p r : ℕ} (a b : Fin r → Fin p) : Prop :=
  ∃ k : Fin r, (a k).1 < (b k).1 ∧ ∀ j : Fin r, k < j → a j = b j

private theorem colexLt_irrefl {p r : ℕ} (a : Fin r → Fin p) : ¬ colexLt a a := by
  rintro ⟨k, hlt, _⟩
  omega

private theorem colexLt_trans {p r : ℕ} {a b c : Fin r → Fin p}
    (hab : colexLt a b) (hbc : colexLt b c) : colexLt a c := by
  obtain ⟨k₁, hlt₁, heq₁⟩ := hab
  obtain ⟨k₂, hlt₂, heq₂⟩ := hbc
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · refine ⟨k₂, ?_, fun j hj => (heq₁ j (hlt.trans hj)).trans (heq₂ j hj)⟩
    rw [heq₁ k₂ hlt]
    exact hlt₂
  · refine ⟨k₁, hlt₁.trans hlt₂, fun j hj => (heq₁ j hj).trans (heq₂ j hj)⟩
  · refine ⟨k₁, ?_, fun j hj => (heq₁ j hj).trans (heq₂ j (hgt.trans hj))⟩
    rw [← heq₂ k₁ hgt]
    exact hlt₁

private theorem colexLt_trichotomy {p r : ℕ} (a b : Fin r → Fin p) :
    colexLt a b ∨ a = b ∨ colexLt b a := by
  classical
  by_cases h : a = b
  · exact Or.inr (Or.inl h)
  · have hne : (Finset.univ.filter (fun i : Fin r => a i ≠ b i)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply h
      funext i
      by_contra hne'
      have : i ∈ Finset.univ.filter (fun i : Fin r => a i ≠ b i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    set S := Finset.univ.filter (fun i : Fin r => a i ≠ b i)
    set k := S.max' hne
    have hk_mem : k ∈ S := Finset.max'_mem S hne
    have hk_ne : a k ≠ b k := (Finset.mem_filter.mp hk_mem).2
    have hgt_eq : ∀ j : Fin r, k < j → a j = b j := by
      intro j hj
      by_contra hjne
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
      have hle : j ≤ k := Finset.le_max' S j hj_mem
      exact not_lt_of_ge hle hj
    have hval_ne : (a k).1 ≠ (b k).1 := fun heq => hk_ne (Fin.ext heq)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact Or.inl ⟨k, hlt, hgt_eq⟩
    · exact Or.inr (Or.inr ⟨k, hgt, fun j hj => (hgt_eq j hj).symm⟩)

private def tPrefix {Q : Type*} [Group Q] {p r : ℕ} (g : Fin r → Q) :
    (k : ℕ) → k ≤ r → (Fin r → Fin p) → Q
  | 0, _, _ => 1
  | k + 1, hk, a => g ⟨k, hk⟩ ^ (a ⟨k, hk⟩).1 * tPrefix g k (Nat.le_of_succ_le hk) a

private theorem tPrefix_mem {Q : Type*} [Group Q] {p r : ℕ}
    (G : Fin (r + 1) → Subgroup Q) (g : Fin r → Q)
    (hle : ∀ i : Fin r, G i.castSucc ≤ G i.succ)
    (hg : ∀ i : Fin r, g i ∈ G i.succ) :
    ∀ (k : ℕ) (hk : k ≤ r) (a : Fin r → Fin p),
      tPrefix g k hk a ∈ G ⟨k, Nat.lt_succ_of_le hk⟩ := by
  intro k
  induction k with
  | zero => intro _ _; exact one_mem _
  | succ k ih =>
    intro hk a
    dsimp only [tPrefix]
    apply mul_mem
    · exact pow_mem (hg ⟨k, hk⟩) _
    · exact hle ⟨k, hk⟩ (ih (Nat.le_of_succ_le hk) a)

private theorem exists_tPrefix_mul_mem {Q : Type*} [Group Q] {p r : ℕ} (hp : 0 < p)
    (G : Fin (r + 1) → Subgroup Q) (g : Fin r → Q)
    (hdec : ∀ i : Fin r, ∀ y ∈ G i.succ, ∃ (a : Fin p) (u : Q), u ∈ G i.castSucc ∧ y = g i ^ a.1 * u) :
    ∀ (k : ℕ) (hk : k ≤ r) (y : Q), y ∈ G ⟨k, Nat.lt_succ_of_le hk⟩ →
      ∃ (a : Fin r → Fin p) (h : Q), h ∈ G 0 ∧ y = tPrefix g k hk a * h := by
  intro k
  induction k with
  | zero =>
    intro _ y hy
    exact ⟨fun _ => ⟨0, hp⟩, y, hy, (one_mul y).symm⟩
  | succ k ih =>
    intro hk y hy
    obtain ⟨v, u, hu, hy_eq⟩ := hdec ⟨k, hk⟩ y hy
    obtain ⟨a, h, hh, hu_eq⟩ := ih (Nat.le_of_succ_le hk) u hu
    let a' : Fin r → Fin p := fun i => if i = ⟨k, hk⟩ then v else a i
    have hpre : tPrefix g k (Nat.le_of_succ_le hk) a' = tPrefix g k (Nat.le_of_succ_le hk) a := by
      clear hy hy_eq hu hu_eq hh hdec
      suffices hgen : ∀ (m : ℕ) (hm : m ≤ k),
          tPrefix g m (hm.trans (Nat.le_of_succ_le hk)) a' =
            tPrefix g m (hm.trans (Nat.le_of_succ_le hk)) a from hgen k le_rfl
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm
        dsimp only [tPrefix]
        have hne : (⟨m, hm.trans (Nat.le_of_succ_le hk)⟩ : Fin r) ≠ ⟨k, hk⟩ := by
          intro heq
          have : m = k := congrArg Fin.val heq
          omega
        rw [show a' ⟨m, hm.trans (Nat.le_of_succ_le hk)⟩ = a ⟨m, hm.trans (Nat.le_of_succ_le hk)⟩
          from if_neg hne, ihm (Nat.le_of_succ_le hm)]
    refine ⟨a', h, hh, ?_⟩
    dsimp only [tPrefix]
    rw [show a' ⟨k, hk⟩ = v from if_pos rfl, hpre, mul_assoc, ← hu_eq, hy_eq]

private theorem norm_pow_mem {Q : Type*} [Group Q] [Finite Q]
    (K : Subgroup Q) (g : Q) (hnorm : ∀ x ∈ K, g * x * g⁻¹ ∈ K) :
    (∀ n : ℕ, ∀ x ∈ K, g ^ n * x * (g ^ n)⁻¹ ∈ K) ∧
    (∀ n : ℕ, ∀ x ∈ K, (g ^ n)⁻¹ * x * g ^ n ∈ K) := by
  have hinv : ∀ x ∈ K, g⁻¹ * x * g ∈ K := by
    let φ : K → K := fun x => ⟨g * x.1 * g⁻¹, hnorm x.1 x.2⟩
    have hφ_inj : Function.Injective φ := by
      intro x y h
      have h1 : g * x.1 * g⁻¹ = g * y.1 * g⁻¹ := congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
    have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
    intro x hx
    obtain ⟨y, hy⟩ := hφ_surj ⟨x, hx⟩
    have h1 : g * y.1 * g⁻¹ = x := congrArg Subtype.val hy
    have h2 : g⁻¹ * x * g = y.1 := by
      rw [← h1]; group
    rw [h2]
    exact y.2
  constructor
  · intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      have h1 := hnorm _ (ih x hx)
      have h2 : g * (g ^ n * x * (g ^ n)⁻¹) * g⁻¹ = g ^ (n + 1) * x * (g ^ (n + 1))⁻¹ := by
        rw [pow_succ', mul_inv_rev]; group
      rwa [← h2]
  · intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      have h1 := hinv _ (ih x hx)
      have h2 : g⁻¹ * ((g ^ n)⁻¹ * x * g ^ n) * g = (g ^ (n + 1))⁻¹ * x * g ^ (n + 1) := by
        rw [pow_succ, mul_inv_rev]; group
      rwa [← h2]

private theorem bkr_transversal_step {Q : Type*} [Group Q] [Finite Q] {p r : ℕ} (hp : 0 < p)
    (G : Fin (r + 1) → Subgroup Q) (g : Fin r → Q)
    (hle : ∀ i : Fin r, G i.castSucc ≤ G i.succ)
    (hnorm : ∀ i : Fin r, ∀ x ∈ G i.castSucc, g i * x * (g i)⁻¹ ∈ G i.castSucc)
    (hg : ∀ i : Fin r, g i ∈ G i.succ)
    (hdec : ∀ i : Fin r, ∀ y ∈ G i.succ, ∃ (a : Fin p) (u : Q), u ∈ G i.castSucc ∧ y = g i ^ a.1 * u)
    {a b c : Fin r → Fin p} (hab : colexLt a b) (hbc : b ≤ c) :
    ∃ (d : Fin r → Fin p) (h : Q), h ∈ G 0 ∧ colexLt d c ∧
      tPrefix g r le_rfl c * (tPrefix g r le_rfl b)⁻¹ * tPrefix g r le_rfl a =
        tPrefix g r le_rfl d * h := by
  obtain ⟨k, hlt, hgt_eq⟩ := hab
  have hbc_k : (b k).1 ≤ (c k).1 := hbc k
  have hcancel : ∀ (m : ℕ) (hm : m ≤ r), k.1 + 1 ≤ m →
      (tPrefix g m hm b)⁻¹ * tPrefix g m hm a =
        (tPrefix g (k.1 + 1) k.2 b)⁻¹ * tPrefix g (k.1 + 1) k.2 a := by
    intro m
    induction m with
    | zero => intro _ h; omega
    | succ m ih =>
      intro hm hkm
      by_cases hmeq : m = k.1
      · subst hmeq; rfl
      · have hmk : k < ⟨m, hm⟩ := by change k.1 < m; omega
        have heq_m : a ⟨m, hm⟩ = b ⟨m, hm⟩ := hgt_eq ⟨m, hm⟩ hmk
        dsimp only [tPrefix]
        rw [heq_m, mul_inv_rev, mul_assoc, ← mul_assoc (g ⟨m, hm⟩ ^ (b ⟨m, hm⟩).1)⁻¹,
          inv_mul_cancel, one_mul]
        exact ih (Nat.le_of_succ_le hm) (by omega)
  have hprefix_core : ∃ u ∈ G ⟨k.1, Nat.lt_succ_of_le (Nat.le_of_lt k.2)⟩,
      tPrefix g (k.1 + 1) k.2 c * (tPrefix g (k.1 + 1) k.2 b)⁻¹ * tPrefix g (k.1 + 1) k.2 a =
        g k ^ ((c k).1 - ((b k).1 - (a k).1)) * u := by
    dsimp only [tPrefix]
    set xc := tPrefix g k.1 (Nat.le_of_lt k.2) c
    set xb := tPrefix g k.1 (Nat.le_of_lt k.2) b
    set xa := tPrefix g k.1 (Nat.le_of_lt k.2) a
    have hxc : xc ∈ G k.castSucc := tPrefix_mem G g hle hg k.1 (Nat.le_of_lt k.2) c
    have hxb : xb ∈ G k.castSucc := tPrefix_mem G g hle hg k.1 (Nat.le_of_lt k.2) b
    have hxa : xa ∈ G k.castSucc := tPrefix_mem G g hle hg k.1 (Nat.le_of_lt k.2) a
    set s := (b k).1 - (a k).1
    have hbs : (b k).1 = (a k).1 + s := by omega
    have hcs : (c k).1 = ((c k).1 - s) + s := by omega
    have hinv_pow : (g k ^ (b k).1)⁻¹ * g k ^ (a k).1 = (g k ^ s)⁻¹ := by
      rw [hbs, pow_add, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    have hnorm_s := (norm_pow_mem (G k.castSucc) (g k) (hnorm k)).2 s
    have hcb : xc * xb⁻¹ ∈ G k.castSucc := mul_mem hxc (inv_mem hxb)
    have hconj : (g k ^ s)⁻¹ * (xc * xb⁻¹) * g k ^ s ∈ G k.castSucc := hnorm_s _ hcb
    -- Wait: we need xc * xb⁻¹ * (g k ^ s)⁻¹ = (g k ^ s)⁻¹ * u'
    have hnorm_s_pos := (norm_pow_mem (G k.castSucc) (g k) (hnorm k)).1 s
    have hconj' : g k ^ s * (xc * xb⁻¹) * (g k ^ s)⁻¹ ∈ G k.castSucc := hnorm_s_pos _ hcb
    refine ⟨(g k ^ s * (xc * xb⁻¹) * (g k ^ s)⁻¹) * xa, mul_mem hconj' hxa, ?_⟩
    have hpow_c : g k ^ (c k).1 * (g k ^ s)⁻¹ = g k ^ ((c k).1 - s) := by
      conv_lhs => rw [hcs]
      rw [pow_add, mul_assoc, mul_inv_cancel, mul_one]
    calc g k ^ (c k).1 * xc * (g k ^ (b k).1 * xb)⁻¹ * (g k ^ (a k).1 * xa)
        = g k ^ (c k).1 * (xc * xb⁻¹) * ((g k ^ (b k).1)⁻¹ * g k ^ (a k).1) * xa := by
            rw [mul_inv_rev]; group
      _ = g k ^ (c k).1 * (xc * xb⁻¹) * (g k ^ s)⁻¹ * xa := by rw [hinv_pow]
      _ = (g k ^ (c k).1 * (g k ^ s)⁻¹) * ((g k ^ s * (xc * xb⁻¹) * (g k ^ s)⁻¹) * xa) := by group
      _ = g k ^ ((c k).1 - s) * ((g k ^ s * (xc * xb⁻¹) * (g k ^ s)⁻¹) * xa) := by rw [hpow_c]
  obtain ⟨u, hu, hcore⟩ := hprefix_core
  obtain ⟨d₀, h, hh, hu_eq⟩ := exists_tPrefix_mul_mem hp G g hdec k.1 (Nat.le_of_lt k.2) u hu
  set dk : Fin p := ⟨(c k).1 - ((b k).1 - (a k).1), by omega⟩
  let d : Fin r → Fin p := fun i =>
    if i < k then d₀ i else if i = k then dk else c i
  have hd_lt : colexLt d c := by
    refine ⟨k, ?_, ?_⟩
    · have hdk : d k = dk := by
        dsimp only [d]
        rw [if_neg (lt_irrefl k), if_pos rfl]
      rw [hdk]
      change (c k).1 - ((b k).1 - (a k).1) < (c k).1
      omega
    · intro j hj
      dsimp only [d]
      rw [if_neg (not_lt_of_gt hj), if_neg (ne_of_gt hj)]
  have hd_pre_k : tPrefix g k.1 (Nat.le_of_lt k.2) d = tPrefix g k.1 (Nat.le_of_lt k.2) d₀ := by
    suffices hgen : ∀ (m : ℕ) (hm : m ≤ k.1),
        tPrefix g m (hm.trans (Nat.le_of_lt k.2)) d =
          tPrefix g m (hm.trans (Nat.le_of_lt k.2)) d₀ from hgen k.1 le_rfl
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      dsimp only [tPrefix]
      have hmk : (⟨m, hm.trans (Nat.le_of_lt k.2)⟩ : Fin r) < k := by change m < k.1; omega
      rw [show d ⟨m, hm.trans (Nat.le_of_lt k.2)⟩ = d₀ ⟨m, hm.trans (Nat.le_of_lt k.2)⟩
        from if_pos hmk, ih (Nat.le_of_succ_le hm)]
  have hmain_eq : ∀ (m : ℕ) (hm : m ≤ r), k.1 + 1 ≤ m →
      tPrefix g m hm c * ((tPrefix g (k.1 + 1) k.2 b)⁻¹ * tPrefix g (k.1 + 1) k.2 a) =
        tPrefix g m hm d * h := by
    intro m
    induction m with
    | zero => intro _ h; omega
    | succ m ih =>
      intro hm hkm
      by_cases hmeq : m = k.1
      · subst hmeq
        rw [← mul_assoc, hcore, hu_eq]
        dsimp only [tPrefix]
        have hdk : d k = dk := by
          dsimp only [d]
          rw [if_neg (lt_irrefl k), if_pos rfl]
        rw [hdk, hd_pre_k, mul_assoc]
      · have hmk : k < ⟨m, hm⟩ := by change k.1 < m; omega
        have hdc : d ⟨m, hm⟩ = c ⟨m, hm⟩ := by
          dsimp only [d]
          rw [if_neg (not_lt_of_gt hmk), if_neg (ne_of_gt hmk)]
        change (g ⟨m, hm⟩ ^ (c ⟨m, hm⟩).1 * tPrefix g m (Nat.le_of_succ_le hm) c) *
            ((tPrefix g (k.1 + 1) k.2 b)⁻¹ * tPrefix g (k.1 + 1) k.2 a) =
          (g ⟨m, hm⟩ ^ (d ⟨m, hm⟩).1 * tPrefix g m (Nat.le_of_succ_le hm) d) * h
        rw [hdc, mul_assoc, ih (Nat.le_of_succ_le hm) (by omega), ← mul_assoc]
  refine ⟨d, h, hh, hd_lt, ?_⟩
  rw [mul_assoc, hcancel r le_rfl k.2, hmain_eq r le_rfl k.2]

private theorem module_gen_bound {p r : ℕ} [hp : Fact p.Prime]
    {Q X : Type*} [Group Q] [Fintype Q] [Fintype X] [DecidableEq X] [MulAction Q X]
    (hQ : IsPGroup p Q) (htrans : MulAction.IsPretransitive Q X)
    (hcardX : Fintype.card X = p ^ r)
    (V : AddSubgroup (X → ZMod p))
    (hV : ∀ (g : Q) (v : X → ZMod p), v ∈ V → (fun x => v (g⁻¹ • x)) ∈ V) :
    ∃ S : Finset (X → ZMod p),
      (∀ s ∈ S, s ∈ V) ∧
      S.card ≤ rankCard p r (r * (p - 1) / 2) ∧
      ∀ W : AddSubgroup (X → ZMod p),
        (∀ (g : Q) (w : X → ZMod p), w ∈ W → (fun x => w (g⁻¹ • x)) ∈ W) →
        (∀ s ∈ S, s ∈ W) → V ≤ W := by
  classical
  have hXne : Nonempty X := Fintype.card_pos_iff.mp (by rw [hcardX]; exact pow_pos hp.out.pos r)
  obtain ⟨x₀⟩ := hXne
  set H := MulAction.stabilizer Q x₀
  have hH_idx : H.index = p ^ r := by
    have heqv := MulAction.orbitEquivQuotientStabilizer Q x₀
    have horb : ∀ x : X, x ∈ MulAction.orbit Q x₀ := fun x => by
      obtain ⟨g, hg⟩ := htrans.exists_smul_eq x₀ x
      exact ⟨g, hg⟩
    have hcard_orb : Nat.card (MulAction.orbit Q x₀) = Fintype.card X := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp [horb]
    have h1 : H.index = Nat.card (Q ⧸ H) := rfl
    rw [h1, ← Nat.card_congr heqv, hcard_orb, hcardX]
  obtain ⟨G, g, hG0, hGlast, hGle, hGnorm, hGmem, hGdec⟩ := exists_subnormal_chain hQ r H hH_idx
  let tFun : (Fin r → Fin p) → Q := fun a => tPrefix g r le_rfl a
  let φ : (Fin r → Fin p) → X := fun a => tFun a • x₀
  have hφ_surj : Function.Surjective φ := by
    intro x
    obtain ⟨q, rfl⟩ := htrans.exists_smul_eq x₀ x
    have hq_mem : q ∈ G (Fin.last r) := hGlast.symm ▸ Subgroup.mem_top q
    obtain ⟨a, h, hh, hq_eq⟩ := exists_tPrefix_mul_mem hp.out.pos G g hGdec r le_rfl q hq_mem
    refine ⟨a, ?_⟩
    have hhH : h ∈ H := hG0 ▸ hh
    dsimp only [φ, tFun]
    rw [hq_eq, mul_smul, hhH]
  have hφ_bij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨hφ_surj, by simp [hcardX]⟩
  let eX : (Fin r → Fin p) ≃ X := Equiv.ofBijective φ hφ_bij
  -- Every nonzero v has a unique colex-maximum element in its support
  have hexists_max : ∀ v : X → ZMod p, v ≠ 0 →
      ∃ b : Fin r → Fin p, v (eX b) ≠ 0 ∧ ∀ a : Fin r → Fin p, colexLt b a → v (eX a) = 0 := by
    intro v hv
    set supp := (Finset.univ : Finset (Fin r → Fin p)).filter (fun a => v (eX a) ≠ 0)
    have hne : supp.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hv
      ext x
      have hx : eX.symm x ∉ supp := by rw [hempty]; exact Finset.notMem_empty _
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
        Equiv.apply_symm_apply] at hx
      exact hx
    -- Pick a colex-maximal element of supp by induction on supp.card
    suffices hmax : ∀ (T : Finset (Fin r → Fin p)), T.Nonempty →
        ∃ b ∈ T, ∀ a ∈ T, ¬ colexLt b a by
      obtain ⟨b, hb, hbm⟩ := hmax supp hne
      refine ⟨b, (Finset.mem_filter.mp hb).2, fun a hlt => ?_⟩
      by_contra hne0
      exact hbm a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne0⟩) hlt
    intro T
    induction T using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert x s hxs ih =>
      intro _
      by_cases hs : s.Nonempty
      · obtain ⟨b, hb, hbm⟩ := ih hs
        rcases colexLt_trichotomy b x with hlt | rfl | hgt
        · refine ⟨x, Finset.mem_insert_self _ _, fun a ha hxa => ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | has
          · exact colexLt_irrefl _ hxa
          · exact hbm a has (colexLt_trans hlt hxa)
        · exact absurd hb hxs
        · refine ⟨b, Finset.mem_insert_of_mem hb, fun a ha hba => ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | has
          · exact colexLt_irrefl _ (colexLt_trans hgt hba)
          · exact hbm a has hba
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        exact ⟨x, Finset.mem_singleton_self _, fun a ha => by
          rw [Finset.mem_singleton.mp ha]; exact colexLt_irrefl _⟩
  let isHeight (v : X → ZMod p) (b : Fin r → Fin p) : Prop :=
    v (eX b) ≠ 0 ∧ ∀ a : Fin r → Fin p, colexLt b a → v (eX a) = 0
  let L : Finset (Fin r → Fin p) :=
    Finset.univ.filter (fun b => ∃ v ∈ V, isHeight v b)
  -- Key shift lemma: if v has height b and b ≤ c, then (tFun c * (tFun b)⁻¹) • v has height c
  have hshift : ∀ (v : X → ZMod p) (b c : Fin r → Fin p),
      isHeight v b → b ≤ c →
      let q := tFun c * (tFun b)⁻¹
      isHeight (fun x => v (q⁻¹ • x)) c ∧ (fun x => v (q⁻¹ • x)) (eX c) = v (eX b) := by
    intro v b c ⟨hvb, hvgt⟩ hbc
    set q := tFun c * (tFun b)⁻¹
    have hval_c : v (q⁻¹ • eX c) = v (eX b) := by
      have h1 : q⁻¹ • eX c = eX b := by
        change (tFun c * (tFun b)⁻¹)⁻¹ • (tFun c • x₀) = tFun b • x₀
        rw [mul_inv_rev, inv_inv, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
      rw [h1]
    refine ⟨⟨by dsimp only; rw [hval_c]; exact hvb, fun a hca => ?_⟩, hval_c⟩
    set a' := eX.symm (q⁻¹ • eX a)
    have ha'_eq : q • eX a' = eX a := by
      dsimp only [a']
      rw [Equiv.apply_symm_apply, smul_inv_smul]
    rcases colexLt_trichotomy a' b with ha'b | ha'eq | hba'
    · exfalso
      obtain ⟨d, h, hh, hdc, heq⟩ :=
        bkr_transversal_step hp.out.pos G g hGle hGnorm hGmem hGdec ha'b hbc
      have hda : eX d = eX a := by
        rw [← ha'_eq]
        change tFun d • x₀ = (tFun c * (tFun b)⁻¹) • (tFun a' • x₀)
        rw [← mul_smul, heq, mul_smul]
        have hhH : h ∈ H := hG0 ▸ hh
        rw [hhH]
      have : d = a := eX.injective hda
      rw [this] at hdc
      exact colexLt_irrefl _ (colexLt_trans hdc hca)
    · exfalso
      rw [ha'eq] at ha'_eq
      have h1 : q • eX b = eX c := by
        change (tFun c * (tFun b)⁻¹) • (tFun b • x₀) = tFun c • x₀
        rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
      rw [h1] at ha'_eq
      have : c = a := eX.injective ha'_eq
      rw [this] at hca
      exact colexLt_irrefl _ hca
    · dsimp only
      have : q⁻¹ • eX a = eX a' := (Equiv.apply_symm_apply eX _).symm
      rw [this]
      exact hvgt a' hba'
  -- Minimal elements of L form an antichain
  let A : Finset (Fin r → Fin p) :=
    L.filter (fun b => ∀ a ∈ L, a ≤ b → a = b)
  have hA_anti : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → a = b := by
    intro a ha b hb hab
    exact (Finset.mem_filter.mp hb).2 a (Finset.mem_filter.mp ha).1 hab
  have hA_card : A.card ≤ rankCard p r (r * (p - 1) / 2) :=
    antichain_card_le_rankCard p r hp.out.pos A hA_anti
  have hL_min : ∀ c ∈ L, ∃ b ∈ A, b ≤ c := by
    intro c hc
    -- Pick a minimal element of {a ∈ L | a ≤ c} by minimizing rankSum
    set T := L.filter (fun a => a ≤ c)
    have hTne : T.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hc, le_rfl⟩⟩
    obtain ⟨b, hbT, hbmin⟩ := Finset.exists_min_image T rankSum hTne
    have hbL : b ∈ L := (Finset.mem_filter.mp hbT).1
    have hbc : b ≤ c := (Finset.mem_filter.mp hbT).2
    refine ⟨b, Finset.mem_filter.mpr ⟨hbL, fun a haL hab => ?_⟩, hbc⟩
    have haT : a ∈ T := Finset.mem_filter.mpr ⟨haL, hab.trans hbc⟩
    have hrk : rankSum b ≤ rankSum a := hbmin a haT
    ext i
    have hle_all : ∀ j : Fin r, (a j).1 ≤ (b j).1 := fun j => hab j
    by_contra hne
    have hlt_i : (a i).1 < (b i).1 := lt_of_le_of_ne (hle_all i) hne
    have hstrict : rankSum a < rankSum b :=
      Finset.sum_lt_sum (fun j _ => hle_all j) ⟨i, Finset.mem_univ i, hlt_i⟩
    omega
  -- Choose one witness w_b ∈ V for each b ∈ A
  let pick (b : Fin r → Fin p) : X → ZMod p :=
    if h : ∃ v ∈ V, isHeight v b then Classical.choose h else 0
  have hpick_spec : ∀ b ∈ A, pick b ∈ V ∧ isHeight (pick b) b := by
    intro b hb
    have hbL : b ∈ L := (Finset.mem_filter.mp hb).1
    have hex : ∃ v ∈ V, isHeight v b := (Finset.mem_filter.mp hbL).2
    simpa [pick, dif_pos hex] using Classical.choose_spec hex
  let S : Finset (X → ZMod p) := A.image pick
  refine ⟨S, ?_, (Finset.card_image_le).trans hA_card, ?_⟩
  · intro s hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
    exact (hpick_spec b hb).1
  · intro W hW hSW
    -- Prove V ≤ W by contradiction using colex-minimal counterexample
    by_contra hnot
    have hex : ∃ w ∈ V, w ∉ W := by
      by_contra hall
      push Not at hall
      exact hnot hall
    -- Collect heights of all w ∈ V \ W
    set Bad := (Finset.univ : Finset (Fin r → Fin p)).filter
      (fun c => ∃ w ∈ V, w ∉ W ∧ isHeight w c)
    have hBad_ne : Bad.Nonempty := by
      obtain ⟨w, hwV, hwW⟩ := hex
      have hw0 : w ≠ 0 := fun h0 => hwW (h0 ▸ zero_mem W)
      obtain ⟨c, hc⟩ := hexists_max w hw0
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, w, hwV, hwW, hc⟩⟩
    -- Pick colex-minimal element c of Bad
    have hmin_bad : ∃ c ∈ Bad, ∀ d ∈ Bad, ¬ colexLt d c := by
      suffices hmin : ∀ (T : Finset (Fin r → Fin p)), T.Nonempty →
          ∃ c ∈ T, ∀ d ∈ T, ¬ colexLt d c from hmin Bad hBad_ne
      intro T
      induction T using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | @insert x s hxs ih =>
        intro _
        by_cases hs : s.Nonempty
        · obtain ⟨c, hc, hcm⟩ := ih hs
          rcases colexLt_trichotomy x c with hlt | rfl | hgt
          · refine ⟨x, Finset.mem_insert_self _ _, fun d hd hdx => ?_⟩
            rcases Finset.mem_insert.mp hd with rfl | hds
            · exact colexLt_irrefl _ hdx
            · exact hcm d hds (colexLt_trans hdx hlt)
          · exact absurd hc hxs
          · refine ⟨c, Finset.mem_insert_of_mem hc, fun d hd hdc => ?_⟩
            rcases Finset.mem_insert.mp hd with rfl | hds
            · exact colexLt_irrefl _ (colexLt_trans hgt hdc)
            · exact hcm d hds hdc
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
          exact ⟨x, Finset.mem_singleton_self _, fun d hd => by
            rw [Finset.mem_singleton.mp hd]; exact colexLt_irrefl _⟩
    obtain ⟨c, hcBad, hcMin⟩ := hmin_bad
    obtain ⟨w, hwV, hwW, hwc⟩ := (Finset.mem_filter.mp hcBad).2
    have hcL : c ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ c, w, hwV, hwc⟩
    obtain ⟨b, hbA, hbc⟩ := hL_min c hcL
    obtain ⟨hwbV, hwb_ht⟩ := hpick_spec b hbA
    have hwbW : pick b ∈ W := hSW _ (Finset.mem_image_of_mem pick hbA)
    set q := tFun c * (tFun b)⁻¹
    let v : X → ZMod p := fun x => pick b (q⁻¹ • x)
    have hvV : v ∈ V := hV q (pick b) hwbV
    have hvW : v ∈ W := hW q (pick b) hwbW
    obtain ⟨hv_ht, hv_val⟩ := hshift (pick b) b c hwb_ht hbc
    -- Scale v by λ = w (eX c) * (v (eX c))⁻¹ in ZMod p
    let lam : ZMod p := w (eX c) * (v (eX c))⁻¹
    have hlam_vW : lam.val • v ∈ W := nsmul_mem hvW lam.val
    have hlam_vV : lam.val • v ∈ V := nsmul_mem hvV lam.val
    let w' : X → ZMod p := w - lam.val • v
    have hw'V : w' ∈ V := sub_mem hwV hlam_vV
    have hw'W : w' ∉ W := by
      intro hmem
      have : w = w' + lam.val • v := by simp [w']
      exact hwW (this ▸ add_mem hmem hlam_vW)
    have hw'0 : w' ≠ 0 := fun h0 => hw'W (h0 ▸ zero_mem W)
    obtain ⟨d, hd_ht⟩ := hexists_max w' hw'0
    have hdBad : d ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ d, w', hw'V, hw'W, hd_ht⟩
    have hw'_c : w' (eX c) = 0 := by
      change w (eX c) - lam.val • v (eX c) = 0
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
      dsimp only [lam]
      rw [mul_assoc, inv_mul_cancel₀ hv_ht.1, mul_one, sub_self]
    have hw'_gt : ∀ a : Fin r → Fin p, colexLt c a → w' (eX a) = 0 := by
      intro a hca
      change w (eX a) - lam.val • v (eX a) = 0
      have hv0 : v (eX a) = 0 := hv_ht.2 a hca
      rw [hwc.2 a hca, hv0, smul_zero, sub_zero]
    rcases colexLt_trichotomy d c with hdc | rfl | hcd
    · exact hcMin d hdBad hdc
    · exact hd_ht.1 hw'_c
    · exact hd_ht.1 (hw'_gt d hcd)

/-! Part 4: Transitive p-group normal generator bound -/

private theorem transitive_normal_gen_bound (p : ℕ) [hp : Fact p.Prime] :
    ∀ (k : ℕ) {X : Type} [Fintype X] [DecidableEq X]
      (G : Subgroup (Equiv.Perm X)),
      IsPGroup p G → MulAction.IsPretransitive G X → Fintype.card X = p ^ k →
      ∀ (N : Subgroup G), N.Normal →
        ∃ S : Finset G, (∀ s ∈ S, s ∈ N) ∧
          S.card ≤ ∑ r ∈ Finset.range k, rankCard p r (r * (p - 1) / 2) ∧
          Subgroup.normalClosure (S : Set G) = N := by
  classical
  intro k
  induction k with
  | zero =>
    intro X _ _ G _ _ hcardX N _
    have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by rw [hcardX]; norm_num)
    have : Subsingleton (Equiv.Perm X) := ⟨fun f g => Equiv.ext fun x => Subsingleton.elim _ _⟩
    have : Subsingleton G := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    refine ⟨∅, by simp, by simp, ?_⟩
    ext g
    rw [Subsingleton.elim g 1]
    simp
  | succ k ih =>
    intro X _ _ G hG htrans hcardX N hN
    have hXge2 : 2 ≤ Fintype.card X := by
      rw [hcardX]
      calc 2 ≤ p := hp.out.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.out.pos (Nat.succ_pos k)
    have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have : Nontrivial G := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
      obtain ⟨g, hg⟩ := htrans.exists_smul_eq x₁ x₂
      rw [Subsingleton.elim g 1, one_smul] at hg
      exact hne hg
    have : Nontrivial (Subgroup.center G) := hG.center_nontrivial
    have hZ_p : IsPGroup p (Subgroup.center G) := hG.to_subgroup _
    have hdvdZ : p ∣ Nat.card (Subgroup.center G) := by
      rcases hZ_p.card_eq_or_dvd with h1 | h2
      · exfalso
        have : Subsingleton (Subgroup.center G) :=
          Finite.card_le_one_iff_subsingleton.mp (le_of_eq h1)
        exact not_subsingleton (Subgroup.center G) this
      · exact h2
    rw [Nat.card_eq_fintype_card] at hdvdZ
    obtain ⟨z₀, hz₀⟩ := exists_prime_orderOf_dvd_card p hdvdZ
    set z : G := z₀.1
    have hz_cent : ∀ g : G, g * z = z * g := fun g =>
      (Subgroup.mem_center_iff.mp z₀.2 g)
    have hz_ord : orderOf z = p := by
      rw [← Subgroup.orderOf_coe] at hz₀
      exact hz₀
    have hz_pow_p : z ^ p = 1 := by
      rw [← hz_ord, pow_orderOf_eq_one]
    have hz_pow_cent : ∀ (n : ℕ) (g : G), g * z ^ n = z ^ n * g := by
      intro n g
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ, ← mul_assoc, ihn, mul_assoc, hz_cent, ← mul_assoc]
    -- Semiregularity of z powers on X
    have hz_free : ∀ (n : ℕ) (x : X), z ^ n • x = x → p ∣ n := by
      intro n x hfix
      have hzn_one : z ^ n = 1 := by
        apply Subtype.ext
        ext y
        obtain ⟨g, rfl⟩ := htrans.exists_smul_eq x y
        change (z ^ n * g) • x = g • x
        rw [← hz_pow_cent n g, mul_smul, hfix]
      rw [← hz_ord]
      exact orderOf_dvd_of_pow_eq_one hzn_one
    set Z := Subgroup.zpowers z
    let Y := Quotient (MulAction.orbitRel Z X)
    -- Compute card Y = p ^ k via fiber cardinality
    have hZ_orb_card : ∀ y : Y,
        (Finset.univ.filter (fun x : X => (Quotient.mk (MulAction.orbitRel Z X) x : Y) = y)).card = p := by
      intro y
      obtain ⟨x₀, rfl⟩ := Quotient.exists_rep y
      let f : Fin p → X := fun a => z ^ a.1 • x₀
      have hf_inj : Function.Injective f := by
        intro a b hab
        rcases le_total a.1 b.1 with hle | hle
        · have hfix : z ^ (b.1 - a.1) • x₀ = x₀ := by
            have h1 : z ^ a.1 • (z ^ (b.1 - a.1) • x₀) = z ^ a.1 • x₀ := by
              rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' hle]
              exact hab.symm
            exact (MulAction.injective (z ^ a.1)) h1
          have hdvd := hz_free (b.1 - a.1) x₀ hfix
          have hlt : b.1 - a.1 < p := by omega
          have : b.1 - a.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
          ext; omega
        · have hfix : z ^ (a.1 - b.1) • x₀ = x₀ := by
            have h1 : z ^ b.1 • (z ^ (a.1 - b.1) • x₀) = z ^ b.1 • x₀ := by
              rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' hle]
              exact hab
            exact (MulAction.injective (z ^ b.1)) h1
          have hdvd := hz_free (a.1 - b.1) x₀ hfix
          have hlt : a.1 - b.1 < p := by omega
          have : a.1 - b.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
          ext; omega
      have hset_eq : Finset.univ.filter (fun x : X =>
          (Quotient.mk (MulAction.orbitRel Z X) x : Y) = Quotient.mk _ x₀) =
          Finset.univ.image f := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hq
          have hrel : MulAction.orbitRel Z X x x₀ := Quotient.exact hq
          obtain ⟨⟨g, hg⟩, hgx⟩ := hrel
          obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
          set r := (j % (p : ℤ)).toNat
          have hr_lt : r < p := by
            have hppos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
            have h1 := Int.emod_nonneg j hppos.ne'
            have h2 := Int.emod_lt_of_pos j hppos
            omega
          have hpow : z ^ j = z ^ r := by
            rw [← zpow_mod_orderOf z j, hz_ord]
            have hnn : 0 ≤ j % (p : ℤ) := Int.emod_nonneg j (Nat.cast_ne_zero.mpr hp.out.ne_zero)
            conv_lhs => rw [← Int.toNat_of_nonneg hnn]
            rw [zpow_natCast]
          refine ⟨⟨r, hr_lt⟩, ?_⟩
          change z ^ r • x₀ = x
          rw [← hpow]
          exact hgx
        · rintro ⟨a, rfl⟩
          apply Quotient.sound
          exact ⟨⟨z ^ a.1, Subgroup.mem_zpowers_iff.mpr ⟨a.1, zpow_natCast z a.1⟩⟩, rfl⟩
      rw [hset_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hcardY : Fintype.card Y = p ^ k := by
      have h1 : Fintype.card X = ∑ y : Y,
          (Finset.univ.filter (fun x : X =>
            (Quotient.mk (MulAction.orbitRel Z X) x : Y) = y)).card := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
          (f := Quotient.mk (MulAction.orbitRel Z X)) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      rw [Finset.sum_congr rfl (fun y _ => hZ_orb_card y), Finset.sum_const,
        Finset.card_univ, smul_eq_mul] at h1
      rw [hcardX, pow_succ] at h1
      exact Nat.eq_of_mul_eq_mul_right hp.out.pos h1.symm
    -- Induced action of G on Y
    have hact_wd : ∀ (g : G) (x₁ x₂ : X),
        MulAction.orbitRel Z X x₁ x₂ → MulAction.orbitRel Z X (g • x₁) (g • x₂) := by
      intro g x₁ x₂ ⟨⟨w, hw⟩, hwx⟩
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      refine ⟨⟨z ^ j, Subgroup.mem_zpowers_iff.mpr ⟨j, rfl⟩⟩, ?_⟩
      change z ^ j • (g • x₂) = g • x₁
      have hcomm : g * z ^ j = z ^ j * g := by
        have h1 : Commute g z := hz_cent g
        exact h1.zpow_right j
      rw [← mul_smul, ← hcomm, mul_smul]
      exact congrArg (g • ·) hwx
    let actY (g : G) : Y → Y := Quotient.lift (fun x => Quotient.mk _ (g • x))
      (fun _ _ h => Quotient.sound (hact_wd g _ _ h))
    let π : G →* Equiv.Perm Y :=
      { toFun := fun g =>
          { toFun := actY g
            invFun := actY g⁻¹
            left_inv := fun y => Quotient.inductionOn y fun x => by
              change Quotient.mk _ (g⁻¹ • (g • x)) = Quotient.mk _ x
              rw [inv_smul_smul]
            right_inv := fun y => Quotient.inductionOn y fun x => by
              change Quotient.mk _ (g • (g⁻¹ • x)) = Quotient.mk _ x
              rw [smul_inv_smul] }
        map_one' := by
          ext y
          exact Quotient.inductionOn y fun x => by
            change Quotient.mk _ ((1 : G) • x) = Quotient.mk _ x
            rw [one_smul]
        map_mul' := fun g₁ g₂ => by
          ext y
          exact Quotient.inductionOn y fun x => by
            change Quotient.mk _ ((g₁ * g₂) • x) = Quotient.mk _ (g₁ • (g₂ • x))
            rw [mul_smul] }
    set G' := π.range
    have hG'_p : IsPGroup p G' :=
      IsPGroup.of_surjective hG π.rangeRestrict (MonoidHom.rangeRestrict_surjective π)
    have hG'_trans : MulAction.IsPretransitive G' Y := by
      constructor
      intro y₁ y₂
      obtain ⟨x₁, rfl⟩ := Quotient.exists_rep y₁
      obtain ⟨x₂, rfl⟩ := Quotient.exists_rep y₂
      obtain ⟨g, rfl⟩ := htrans.exists_smul_eq x₁ x₂
      exact ⟨π.rangeRestrict g, rfl⟩
    -- Canonical G-equivariant embedding e : π.ker → (Y → ZMod p)
    set M := π.ker
    have hexists_exp : ∀ (m : M) (x : X), ∃! a : ZMod p, z ^ a.val • x = m.1 • x := by
      intro m x
      have hqm : (Quotient.mk (MulAction.orbitRel Z X) (m.1 • x) : Y) = Quotient.mk _ x := by
        have h1 := congrArg (fun σ : Equiv.Perm Y => σ (Quotient.mk _ x)) m.2
        exact h1
      obtain ⟨⟨w, hw⟩, hwx⟩ := Quotient.exact hqm
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      set a : ZMod p := (j : ZMod p)
      have hpow_a : z ^ a.val = z ^ j := by
        rw [← zpow_mod_orderOf z j, hz_ord]
        have hnn : 0 ≤ j % (p : ℤ) := Int.emod_nonneg j (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        have hval : a.val = (j % (p : ℤ)).toNat := by
          have : NeZero p := ⟨hp.out.ne_zero⟩
          have h1 : (a.val : ℤ) = j % (p : ℤ) := by
            simpa [a] using ZMod.val_intCast (n := p) j
          omega
        rw [hval]
        conv_rhs => rw [← Int.toNat_of_nonneg hnn]
        rw [zpow_natCast]
      have ha_eq : z ^ a.val • x = m.1 • x := by
        rw [hpow_a]
        exact hwx
      refine ⟨a, ha_eq, fun b hb => ?_⟩
      have hba : z ^ b.val • x = z ^ a.val • x := hb.trans ha_eq.symm
      have : NeZero p := ⟨hp.out.ne_zero⟩
      rcases le_total a.val b.val with hle | hle
      · have hfix : z ^ (b.val - a.val) • x = x := by
          have h1 : z ^ a.val • (z ^ (b.val - a.val) • x) = z ^ a.val • x := by
            rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' hle]
            exact hba
          exact (MulAction.injective (z ^ a.val)) h1
        have hdvd := hz_free (b.val - a.val) x hfix
        have hlt : b.val - a.val < p := by
          have := b.val_lt; omega
        have heq : b.val = a.val := by
          have := Nat.eq_zero_of_dvd_of_lt hdvd hlt; omega
        exact ZMod.val_injective p heq
      · have hfix : z ^ (a.val - b.val) • x = x := by
          have h1 : z ^ b.val • (z ^ (a.val - b.val) • x) = z ^ b.val • x := by
            rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' hle]
            exact hba.symm
          exact (MulAction.injective (z ^ b.val)) h1
        have hdvd := hz_free (a.val - b.val) x hfix
        have hlt : a.val - b.val < p := by
          have := a.val_lt; omega
        have heq : b.val = a.val := by
          have := Nat.eq_zero_of_dvd_of_lt hdvd hlt; omega
        exact ZMod.val_injective p heq
    let eRaw (m : M) (x : X) : ZMod p := Classical.choose (hexists_exp m x)
    have heRaw_spec : ∀ (m : M) (x : X), z ^ (eRaw m x).val • x = m.1 • x :=
      fun m x => (Classical.choose_spec (hexists_exp m x)).1
    have heRaw_uniq : ∀ (m : M) (x : X) (a : ZMod p), z ^ a.val • x = m.1 • x → a = eRaw m x :=
      fun m x a ha => (Classical.choose_spec (hexists_exp m x)).2 a ha
    have heRaw_wd : ∀ (m : M) (x₁ x₂ : X),
        MulAction.orbitRel Z X x₁ x₂ → eRaw m x₁ = eRaw m x₂ := by
      intro m x₁ x₂ ⟨⟨w, hw⟩, hwx⟩
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      have hcomm_m : m.1 * z ^ j = z ^ j * m.1 := Commute.zpow_right (hz_cent m.1) j
      have hcomm_z : z ^ (eRaw m x₂).val * z ^ j = z ^ j * z ^ (eRaw m x₂).val := by
        rw [← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
      have hcheck : z ^ (eRaw m x₂).val • x₁ = m.1 • x₁ := by
        rw [← hwx]
        change z ^ (eRaw m x₂).val • (z ^ j • x₂) = m.1 • (z ^ j • x₂)
        rw [← mul_smul, ← mul_smul, hcomm_z, hcomm_m, mul_smul, mul_smul, heRaw_spec]
      exact (heRaw_uniq m x₁ (eRaw m x₂) hcheck).symm
    let e (m : M) : Y → ZMod p := Quotient.lift (eRaw m) (heRaw_wd m)
    have he_spec : ∀ (m : M) (x : X), z ^ (e m (Quotient.mk _ x)).val • x = m.1 • x :=
      fun m x => heRaw_spec m x
    have he_uniq : ∀ (m : M) (x : X) (a : ZMod p),
        z ^ a.val • x = m.1 • x → a = e m (Quotient.mk _ x) :=
      fun m x a ha => heRaw_uniq m x a ha
    have hz_pow_zmod : ∀ (a b : ZMod p), z ^ (a + b).val = z ^ a.val * z ^ b.val := by
      intro a b
      have : NeZero p := ⟨hp.out.ne_zero⟩
      rw [← pow_add, ZMod.val_add]
      have h1 : z ^ ((a.val + b.val) % orderOf z) = z ^ (a.val + b.val) :=
        pow_mod_orderOf z (a.val + b.val)
      rw [hz_ord] at h1
      exact h1
    have he_mul : ∀ m₁ m₂ : M, e (m₁ * m₂) = e m₁ + e m₂ := by
      intro m₁ m₂
      ext y
      obtain ⟨x, rfl⟩ := Quotient.exists_rep y
      symm
      apply he_uniq (m₁ * m₂) x (e m₁ (Quotient.mk _ x) + e m₂ (Quotient.mk _ x))
      rw [hz_pow_zmod, mul_smul, he_spec m₂ x]
      have hqm2 : (Quotient.mk (MulAction.orbitRel Z X) (m₂.1 • x) : Y) = Quotient.mk _ x := by
        exact congrArg (fun σ : Equiv.Perm Y => σ (Quotient.mk _ x)) m₂.2
      rw [← hqm2, he_spec m₁ (m₂.1 • x)]
      rfl
    have he_one : e 1 = 0 := by
      ext y
      obtain ⟨x, rfl⟩ := Quotient.exists_rep y
      symm
      apply he_uniq 1 x 0
      simp
    have he_inv : ∀ m : M, e m⁻¹ = -e m := by
      intro m
      have h := he_mul m m⁻¹
      rw [mul_inv_cancel, he_one] at h
      exact eq_neg_of_add_eq_zero_right h.symm
    have he_inj : Function.Injective e := by
      intro m₁ m₂ h
      apply Subtype.ext
      apply Subtype.ext
      ext x
      have h1 : e m₁ (Quotient.mk _ x) = e m₂ (Quotient.mk _ x) := congrFun h _
      have h2 := he_spec m₁ x
      rw [h1, he_spec m₂ x] at h2
      exact h2.symm
    have he_conj : ∀ (g : G) (m : M) (hm' : g * m.1 * g⁻¹ ∈ M),
        e ⟨g * m.1 * g⁻¹, hm'⟩ = fun y => e m ((π g)⁻¹ y) := by
      intro g m hm'
      ext y
      obtain ⟨x, rfl⟩ := Quotient.exists_rep y
      symm
      apply he_uniq ⟨g * m.1 * g⁻¹, hm'⟩ x (e m ((π g)⁻¹ (Quotient.mk _ x)))
      have hqinv : (π g)⁻¹ (Quotient.mk _ x) = Quotient.mk _ (g⁻¹ • x) := rfl
      rw [hqinv]
      change z ^ (e m (Quotient.mk _ (g⁻¹ • x))).val • x = (g * m.1 * g⁻¹) • x
      have h1 : (g * m.1 * g⁻¹) • x = g • (m.1 • (g⁻¹ • x)) := by
        rw [mul_smul, mul_smul]
      rw [h1, ← he_spec m (g⁻¹ • x), ← mul_smul, hz_pow_cent, mul_smul, smul_inv_smul]
    -- Define AddSubgroup V = e(N ⊓ M)
    let V : AddSubgroup (Y → ZMod p) :=
      { carrier := {v | ∃ m : M, m.1 ∈ N ∧ e m = v}
        zero_mem' := ⟨1, one_mem N, he_one⟩
        add_mem' := by
          rintro _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩
          exact ⟨m₁ * m₂, mul_mem hm₁ hm₂, he_mul m₁ m₂⟩
        neg_mem' := by
          rintro _ ⟨m, hm, rfl⟩
          exact ⟨m⁻¹, inv_mem hm, he_inv m⟩ }
    have hV_inv : ∀ (g' : G') (v : Y → ZMod p), v ∈ V → (fun y => v (g'⁻¹ • y)) ∈ V := by
      rintro ⟨_, g, rfl⟩ _ ⟨m, hmN, rfl⟩
      have hm' : g * m.1 * g⁻¹ ∈ M := by
        show π (g * m.1 * g⁻¹) = 1
        rw [map_mul, map_mul, map_inv, m.2, mul_one, mul_inv_cancel]
      refine ⟨⟨g * m.1 * g⁻¹, hm'⟩, hN.conj_mem m.1 hmN g, ?_⟩
      exact he_conj g m hm'
    obtain ⟨SV, hSV_mem, hSV_card, hSV_gen⟩ :=
      module_gen_bound hG'_p hG'_trans hcardY V hV_inv
    let liftV (v : Y → ZMod p) : G :=
      if h : ∃ m : M, m.1 ∈ N ∧ e m = v then (Classical.choose h).1 else 1
    have hliftV_spec : ∀ v ∈ SV, ∃ m : M, m.1 = liftV v ∧ m.1 ∈ N ∧ e m = v := by
      intro v hv
      have hex : ∃ m : M, m.1 ∈ N ∧ e m = v := hSV_mem v hv
      have hsp := Classical.choose_spec hex
      refine ⟨Classical.choose hex, ?_, hsp.1, hsp.2⟩
      dsimp only [liftV]
      rw [dif_pos hex]
    let S₁ : Finset G := SV.image liftV
    have hS₁_sub : ∀ s ∈ S₁, s ∈ N := by
      intro s hs
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨m, hm1, hmN, _⟩ := hliftV_spec v hv
      exact hm1 ▸ hmN
    have hS₁_card : S₁.card ≤ rankCard p k (k * (p - 1) / 2) :=
      Finset.card_image_le.trans hSV_card
    have hNM_le_S₁ : N ⊓ M ≤ Subgroup.normalClosure (S₁ : Set G) := by
      set L := Subgroup.normalClosure (S₁ : Set G)
      have : L.Normal := Subgroup.normalClosure_normal
      let W : AddSubgroup (Y → ZMod p) :=
        { carrier := {v | ∃ m : M, m.1 ∈ L ∧ e m = v}
          zero_mem' := ⟨1, one_mem L, he_one⟩
          add_mem' := by
            rintro _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩
            exact ⟨m₁ * m₂, mul_mem hm₁ hm₂, he_mul m₁ m₂⟩
          neg_mem' := by
            rintro _ ⟨m, hm, rfl⟩
            exact ⟨m⁻¹, inv_mem hm, he_inv m⟩ }
      have hW_inv : ∀ (g' : G') (v : Y → ZMod p), v ∈ W → (fun y => v (g'⁻¹ • y)) ∈ W := by
        rintro ⟨_, g, rfl⟩ _ ⟨m, hmL, rfl⟩
        have hm' : g * m.1 * g⁻¹ ∈ M := by
          show π (g * m.1 * g⁻¹) = 1
          rw [map_mul, map_mul, map_inv, m.2, mul_one, mul_inv_cancel]
        refine ⟨⟨g * m.1 * g⁻¹, hm'⟩, Subgroup.Normal.conj_mem inferInstance m.1 hmL g, ?_⟩
        exact he_conj g m hm'
      have hSV_W : ∀ v ∈ SV, v ∈ W := by
        intro v hv
        obtain ⟨m, hm1, _, hme⟩ := hliftV_spec v hv
        refine ⟨m, ?_, hme⟩
        rw [hm1]
        exact Subgroup.subset_normalClosure (Finset.mem_image_of_mem liftV hv)
      have hVW : V ≤ W := hSV_gen W hW_inv hSV_W
      intro x ⟨hxN, hxM⟩
      have hvV : e ⟨x, hxM⟩ ∈ V := ⟨⟨x, hxM⟩, hxN, rfl⟩
      obtain ⟨m, hmL, hmeq⟩ := hVW hvV
      have hx_eq : m.1 = x := congrArg Subtype.val (he_inj hmeq)
      rw [← hx_eq]
      exact hmL
    -- Apply IH to G' and N' = N.map π.rangeRestrict
    let N' : Subgroup G' := N.map π.rangeRestrict
    have hN'_norm : N'.Normal := hN.map π.rangeRestrict (MonoidHom.rangeRestrict_surjective π)
    obtain ⟨S₂', hS₂'_sub, hS₂'_card, hS₂'_gen⟩ := ih G' hG'_p hG'_trans hcardY N' hN'_norm
    let liftN (g' : G') : G :=
      if h : ∃ n ∈ N, π.rangeRestrict n = g' then Classical.choose h else 1
    have hliftN_spec : ∀ g' ∈ S₂', liftN g' ∈ N ∧ π.rangeRestrict (liftN g') = g' := by
      intro g' hg'
      have hex : ∃ n ∈ N, π.rangeRestrict n = g' := hS₂'_sub g' hg'
      dsimp only [liftN]
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    let S₂ : Finset G := S₂'.image liftN
    have hS₂_sub : ∀ s ∈ S₂, s ∈ N := by
      intro s hs
      obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hs
      exact (hliftN_spec g' hg').1
    have hS₂_card : S₂.card ≤ ∑ r ∈ Finset.range k, rankCard p r (r * (p - 1) / 2) :=
      Finset.card_image_le.trans hS₂'_card
    refine ⟨S₁ ∪ S₂, ?_, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_union.mp hs with hs1 | hs2
      · exact hS₁_sub s hs1
      · exact hS₂_sub s hs2
    · rw [Finset.sum_range_succ, add_comm]
      exact (Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hS₁_card hS₂_card)
    · apply le_antisymm
      · apply Subgroup.normalClosure_le_normal
        intro s hs
        rcases Finset.mem_union.mp hs with hs1 | hs2
        · exact hS₁_sub s hs1
        · exact hS₂_sub s hs2
      · set L := Subgroup.normalClosure ((S₁ ∪ S₂ : Finset G) : Set G)
        have hL_norm : L.Normal := Subgroup.normalClosure_normal
        have hNM_L : N ⊓ M ≤ L :=
          hNM_le_S₁.trans (Subgroup.normalClosure_mono (by
            intro s hs; exact Finset.mem_union_left S₂ hs))
        have hL_map_norm : (L.map π.rangeRestrict).Normal :=
          hL_norm.map π.rangeRestrict (MonoidHom.rangeRestrict_surjective π)
        have hS₂'_L : (S₂' : Set G') ⊆ (L.map π.rangeRestrict : Set G') := by
          intro g' hg'
          obtain ⟨hnN, hng'⟩ := hliftN_spec g' hg'
          refine ⟨liftN g', ?_, hng'⟩
          exact Subgroup.subset_normalClosure
            (Finset.mem_union_right S₁ (Finset.mem_image_of_mem liftN hg'))
        have hN'_le_Lmap : N' ≤ L.map π.rangeRestrict := by
          rw [← hS₂'_gen]
          exact Subgroup.normalClosure_le_normal hS₂'_L
        intro n hnN
        have hn' : π.rangeRestrict n ∈ L.map π.rangeRestrict :=
          hN'_le_Lmap ⟨n, hnN, rfl⟩
        obtain ⟨l, hlL, hln⟩ := hn'
        have hlN : l ∈ N := by
          have hLleN : L ≤ N := Subgroup.normalClosure_le_normal (fun s hs => by
            rcases Finset.mem_union.mp hs with hs1 | hs2
            · exact hS₁_sub s hs1
            · exact hS₂_sub s hs2)
          exact hLleN hlL
        have hnl_M : n * l⁻¹ ∈ M := by
          show π (n * l⁻¹) = 1
          have hπeq : π l = π n := congrArg Subtype.val hln
          rw [map_mul, map_inv, hπeq, mul_inv_cancel]
        have hnl_L : n * l⁻¹ ∈ L := hNM_L ⟨N.mul_mem hnN (N.inv_mem hlN), hnl_M⟩
        have : n = (n * l⁻¹) * l := by group
        rw [this]
        exact L.mul_mem hnl_L hlL


open Erdos1162H3R2Aux in
private theorem gen_of_large_orbits {p : ℕ} [hp : Fact p.Prime]
    {β : Type} [Fintype β] [DecidableEq β]
    (H : Subgroup (Equiv.Perm β)) (hH : IsPGroup p H)
    {K : ℕ} (hK : ∀ k : ℕ, K ≤ k →
      4 * p ^ 2 * (∑ r ∈ Finset.range k, rankCard p r (r * (p - 1) / 2)) ≤ (p - 1) * p ^ k)
    (hlarge : ∀ x : β, p ^ K ≤ Nat.card (MulAction.orbit H x)) :
    ∃ T : Finset H, 4 * p ^ 2 * T.card ≤ (p - 1) * Fintype.card β ∧
      Subgroup.closure (T : Set H) = ⊤ := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let Ω := MulAction.orbitRel.Quotient H β
  let t := Fintype.card Ω
  let eΩ : Ω ≃ Fin t := Fintype.equivFin Ω
  let O (i : Fin t) : Finset β :=
    Finset.univ.filter (fun x : β => eΩ (Quotient.mk'' x : Ω) = i)
  have hO_stab : ∀ (i : Fin t) (h : H) (x : β), x ∈ O i → h • x ∈ O i := by
    intro i h x hx
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    change eΩ ⟦h • x⟧ = i
    rw [MulAction.orbitRel.Quotient.quotient_smul_eq]
    exact hx
  have hO_inv_stab : ∀ (i : Fin t) (h : H) (x : β), x ∈ O i → h⁻¹ • x ∈ O i :=
    fun i h x hx => hO_stab i h⁻¹ x hx
  have hO_info : ∀ i : Fin t, ∃ k : ℕ, K ≤ k ∧ Fintype.card {x : β // x ∈ O i} = p ^ k := by
    intro i
    let orb := eΩ.symm i
    let x₀ := Quotient.out orb
    have hx₀ : (Quotient.mk'' x₀ : Ω) = orb := Quotient.out_eq orb
    have eFib : {x : β // x ∈ O i} ≃ MulAction.orbit H x₀ :=
      { toFun := fun ⟨x, hx⟩ => ⟨x, by
          simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hq : (Quotient.mk'' x : Ω) = orb := eΩ.injective (by simpa [orb] using hx)
          rw [← hx₀] at hq
          exact Quotient.exact' hq⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, by
          simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
          have hq : (Quotient.mk'' x : Ω) = Quotient.mk'' x₀ := Quotient.sound' hx
          rw [hq, hx₀, Equiv.apply_symm_apply]⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hcard_orb := hH.card_orbit x₀
    obtain ⟨k, hk⟩ := hcard_orb
    have hcard_eq : Fintype.card {x : β // x ∈ O i} = p ^ k := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr eFib, hk]
    have hge : p ^ K ≤ p ^ k := hk ▸ hlarge x₀
    have hk2 : K ≤ k := by
      by_contra hlt
      have : p ^ k < p ^ K := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
      omega
    exact ⟨k, hk2, hcard_eq⟩
  let N (j : ℕ) : Subgroup H :=
    { carrier := {h : H | ∀ i : Fin t, j ≤ i.val → ∀ x ∈ O i, h.1 x = x}
      one_mem' := fun _ _ _ _ => rfl
      mul_mem' := by
        intro a b ha hb i hi x hx
        rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hb i hi x hx, ha i hi x hx]
      inv_mem' := by
        intro a ha i hi x hx
        apply a.1.injective
        rw [← Equiv.Perm.mul_apply, Subgroup.coe_inv, mul_inv_cancel, Equiv.Perm.one_apply,
          ha i hi x hx] }
  have hNNorm : ∀ j : ℕ, (N j).Normal := by
    intro j
    constructor
    intro a ha g i hi x hx
    have hxg : g⁻¹ • x ∈ O i := hO_inv_stab i g x hx
    have ha1 := ha i hi (g⁻¹ • x) hxg
    change (g * a * g⁻¹).1 x = x
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change a.1 ((g⁻¹).1 x) = (g⁻¹).1 x at ha1
    rw [ha1]
    change g.1 (g.1⁻¹ x) = x
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hN0 : N 0 = ⊥ := by
    rw [eq_bot_iff]
    intro h hh
    rw [Subgroup.mem_bot]
    ext x
    let i := eΩ (Quotient.mk'' x : Ω)
    have hx : x ∈ O i := by simp [O, i]
    exact hh i (Nat.zero_le _) x hx
  have hNt : N t = ⊤ := by
    rw [eq_top_iff]
    intro h _ i hi _ _
    exact absurd hi (not_le_of_gt i.isLt)
  have hind : ∀ j : ℕ, j ≤ t → ∃ T : Finset H, (T : Set H) ⊆ (N j : Set H) ∧
      4 * p ^ 2 * T.card ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < j), (p - 1) * (O i).card ∧
      Subgroup.normalClosure (T : Set H) = N j := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨∅, by simp, by simp, ?_⟩
      rw [hN0]; simp
    | succ j ih =>
      intro hj1
      obtain ⟨Tj, hTj_sub, hTj_card, hTj_gen⟩ := ih (Nat.le_of_succ_le hj1)
      let i₀ : Fin t := ⟨j, hj1⟩
      let Fib := {x : β // x ∈ O i₀}
      let π : H →* Equiv.Perm Fib :=
        { toFun := fun h =>
            { toFun := fun ⟨x, hx⟩ => ⟨h.1 x, hO_stab i₀ h x hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨h⁻¹.1 x, hO_inv_stab i₀ h x hx⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext (by
                change h.1⁻¹ (h.1 x) = x
                rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply])
              right_inv := fun ⟨x, _⟩ => Subtype.ext (by
                change h.1 (h.1⁻¹ x) = x
                rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]) }
          map_one' := by ext ⟨x, _⟩; rfl
          map_mul' := fun a b => by ext ⟨x, _⟩; rfl }
      have hker : N (j + 1) ⊓ π.ker = N j := by
        ext h
        simp only [Subgroup.mem_inf, MonoidHom.mem_ker, N, Subgroup.mem_mk]
        constructor
        · rintro ⟨hj1', hker'⟩ i hi x hx
          rcases eq_or_lt_of_le hi with heq | hlt
          · have hi0 : i = i₀ := Fin.ext heq.symm
            subst hi0
            have := congrArg (fun σ : Equiv.Perm Fib => (σ ⟨x, hx⟩).1) hker'
            exact this
          · exact hj1' i hlt x hx
        · intro hj'
          refine ⟨fun i hi x hx => hj' i (by omega) x hx, ?_⟩
          ext ⟨x, hx⟩
          exact hj' i₀ (le_refl j) x hx
      let S := π.range
      have hS : IsPGroup p S :=
        IsPGroup.of_surjective hH π.rangeRestrict (MonoidHom.rangeRestrict_surjective _)
      have hStrans : MulAction.IsPretransitive S Fib := by
        constructor
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have hq : (Quotient.mk'' y : Ω) = Quotient.mk'' x := eΩ.injective (hy.trans hx.symm)
        obtain ⟨h, hh⟩ := Quotient.exact' hq
        refine ⟨⟨π h, ⟨h, rfl⟩⟩, Subtype.ext hh⟩
      obtain ⟨k0, hk0_ge, hcardFib⟩ := hO_info i₀
      let πS : H →* S := π.rangeRestrict
      have hπS_surj : Function.Surjective πS := MonoidHom.rangeRestrict_surjective π
      have hπS_ker : πS.ker = π.ker := MonoidHom.ker_rangeRestrict π
      have : (N (j + 1)).Normal := hNNorm (j + 1)
      have : (π.ker).Normal := inferInstance
      let E_S : Subgroup S := (N (j + 1)).map πS
      have : E_S.Normal := Subgroup.Normal.map (hNNorm (j + 1)) πS hπS_surj
      obtain ⟨T₂, hT₂sub, hT₂card, hT₂gen⟩ :=
        transitive_normal_gen_bound p k0 S hS hStrans hcardFib E_S inferInstance
      rw [← hker] at hTj_sub hTj_gen
      obtain ⟨T, hTsub, hTcard, hTgen⟩ :=
        exists_normalClosure_of_quotient (N (j + 1)) π.ker πS hπS_surj hπS_ker hTj_sub hTj_gen
          hT₂sub hT₂gen
      refine ⟨T, hTsub, ?_, hTgen⟩
      have hT₂div : 4 * p ^ 2 * T₂.card ≤ (p - 1) * (O i₀).card := by
        rw [← Fintype.card_coe (O i₀), hcardFib]
        exact (Nat.mul_le_mul_left _ hT₂card).trans (hK k0 hk0_ge)
      have hfilt : Finset.univ.filter (fun i : Fin t => i.val < j + 1) =
          insert i₀ (Finset.univ.filter (fun i : Fin t => i.val < j)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i₀]
        omega
      have hi₀not : i₀ ∉ Finset.univ.filter (fun i : Fin t => i.val < j) := by
        simp [i₀]
      rw [hfilt, Finset.sum_insert hi₀not]
      calc 4 * p ^ 2 * T.card ≤ 4 * p ^ 2 * (Tj.card + T₂.card) := Nat.mul_le_mul_left _ hTcard
        _ = 4 * p ^ 2 * T₂.card + 4 * p ^ 2 * Tj.card := by ring
        _ ≤ _ := Nat.add_le_add hT₂div hTj_card
  obtain ⟨T, _, hTcard, hTgen⟩ := hind t le_rfl
  rw [hNt] at hTgen
  have hcl : Subgroup.closure (T : Set H) = ⊤ :=
    closure_eq_top_of_normalClosure_eq_top hH hTgen
  refine ⟨T, ?_, hcl⟩
  have hfiltAll : Finset.univ.filter (fun i : Fin t => i.val < t) = Finset.univ := by
    ext i; simp
  rw [hfiltAll, ← Finset.mul_sum] at hTcard
  have hpartβ : (Σ i : Fin t, {x : β // x ∈ O i}) ≃ β :=
    { toFun := fun ⟨_, x⟩ => x.1
      invFun := fun x => ⟨eΩ (Quotient.mk'' x : Ω), ⟨x, by simp [O]⟩⟩
      left_inv := fun ⟨i, ⟨x, hx⟩⟩ => by
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        subst hx
        rfl
      right_inv := fun _ => rfl }
  have hsum : ∑ i : Fin t, (O i).card = Fintype.card β := by
    calc ∑ i : Fin t, (O i).card
        = ∑ i : Fin t, Fintype.card {x : β // x ∈ O i} := by simp [Fintype.card_coe]
      _ = Fintype.card (Σ i : Fin t, {x : β // x ∈ O i}) := (Fintype.card_sigma).symm
      _ = Fintype.card β := Fintype.card_congr hpartβ
  rwa [hsum] at hTcard

theorem H1_proof :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2.H1 := by
  intro p hp _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, hK1, hK⟩ := exists_sum_rankCard_bound p hp.two_le
  refine ⟨p ^ K, ?_, ?_⟩
  · calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ K := Nat.pow_le_pow_right hp.pos hK1
  · intro k H hH hlarge
    obtain ⟨T, hTcard, hTgen⟩ := gen_of_large_orbits H hH hK hlarge
    refine ⟨T, ?_, hTgen⟩
    rw [Fintype.card_fin] at hTcard
    have hpos : 0 < 4 * p ^ 2 := by have := hp.pos; positivity
    rw [Nat.le_div_iff_mul_le hpos, mul_comm]
    exact hTcard

end OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H1

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2.H1 :=
  OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H1.H1_proof
