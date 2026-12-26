import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1

open Filter Finset
open scoped BigOperators

private lemma descFactorial_le_pow_nat (n k : ℕ) : n.descFactorial k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n k) ih

private lemma choose_mul_pow_div_le (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k ≤ (3 : ℝ) ^ k := by
  have hdesc : k.factorial * n.choose k ≤ n ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact descFactorial_le_pow_nat n k
  have hdesc_r : (k.factorial : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast hdesc
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hexp3 : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [h2]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le h1 k
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdiv1 : (n.choose k : ℝ) * (k.factorial : ℝ) / (n : ℝ) ^ k ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hdiv2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (3 : ℝ) ^ k := le_trans hexp hexp3
  have heq : (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k =
      ((n.choose k : ℝ) * (k.factorial : ℝ) / (n : ℝ) ^ k) * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
    rw [div_pow]
    field_simp [hn_pos.ne', hkf_pos.ne']
  rw [heq]
  calc ((n.choose k : ℝ) * (k.factorial : ℝ) / (n : ℝ) ^ k) * ((k : ℝ) ^ k / (k.factorial : ℝ))
      ≤ 1 * (3 : ℝ) ^ k := mul_le_mul hdiv1 hdiv2 (by positivity) zero_le_one
    _ = (3 : ℝ) ^ k := one_mul _

private lemma descFactorial_mul_pow_le (u N b : ℕ) (huN : u ≤ N) :
    u.descFactorial b * N ^ b ≤ u ^ b * N.descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ']
    have hstep : (u - b) * N ≤ u * (N - b) := by
      by_cases hbu : b ≤ u
      · have hbN : b ≤ N := le_trans hbu huN
        zify [hbu, hbN]
        nlinarith
      · have h0 : u - b = 0 := by omega
        rw [h0, zero_mul]
        exact Nat.zero_le _
    calc (u - b) * u.descFactorial b * (N * N ^ b)
        = ((u - b) * N) * (u.descFactorial b * N ^ b) := by ring
      _ ≤ (u * (N - b)) * (u ^ b * N.descFactorial b) := Nat.mul_le_mul hstep ih
      _ = u * u ^ b * ((N - b) * N.descFactorial b) := by ring

private lemma geom_quarter_sum_lt_one (m : ℕ) :
    ∑ a ∈ Finset.Icc 2 m, (1 / 4 : ℝ) ^ a < 1 := by
  have haux : ∀ k : ℕ, ∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ (i + 1) < 1 / 3 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ']
      have hfactor : ∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ (i + 1 + 1) =
          (1 / 4 : ℝ) * ∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ (i + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ']
      rw [hfactor]
      norm_num at *
      linarith
  calc ∑ a ∈ Finset.Icc 2 m, (1 / 4 : ℝ) ^ a
      ≤ ∑ a ∈ Finset.Icc 1 m, (1 / 4 : ℝ) ^ a := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    _ = ∑ i ∈ Finset.range m, (1 / 4 : ℝ) ^ (i + 1) := by
        refine Finset.sum_bij (fun a _ ↦ a - 1) ?_ ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_Icc] at ha; simp only [Finset.mem_range]; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro i hi; simp only [Finset.mem_range] at hi
          exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro a ha; simp only [Finset.mem_Icc] at ha
          congr 1; omega
    _ < 1 / 3 := haux m
    _ < 1 := by norm_num

private lemma card_fun_maps_into {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) [DecidablePred fun f : α → β ↦ ∀ x ∈ A, f x ∈ B] :
    (Finset.univ.filter fun f : α → β ↦ ∀ x ∈ A, f x ∈ B).card =
      B.card ^ A.card * (Fintype.card β) ^ (Fintype.card α - A.card) := by
  classical
  let e : {f : α → β // ∀ x ∈ A, f x ∈ B} ≃ ∀ x : α, {y : β // x ∈ A → y ∈ B} :=
    { toFun := fun f x ↦ ⟨f.1 x, fun hx ↦ f.2 x hx⟩
      invFun := fun g ↦ ⟨fun x ↦ (g x).1, fun x hx ↦ (g x).2 hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  have hprod : ∏ x : α, Fintype.card {y : β // x ∈ A → y ∈ B} =
      ∏ x : α, if x ∈ A then B.card else Fintype.card β := by
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ A
    · simp only [hx, true_implies, if_true, Fintype.card_coe]
    · simp only [hx, false_implies, if_false, Fintype.card_subtype_true]
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter (fun x : α ↦ x ∈ A)).card = A.card := by
    have : Finset.univ.filter (fun x : α ↦ x ∈ A) = A := by ext x; simp
    rw [this]
  have h2 : (Finset.univ.filter (fun x : α ↦ x ∉ A)).card = Fintype.card α - A.card := by
    have : Finset.univ.filter (fun x : α ↦ x ∉ A) = Finset.univ \ A := by ext x; simp
    rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [h1, h2]

private lemma card_filter_congr {γ : Type*} [Fintype γ] (P Q : γ → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x ↔ Q x) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  congr 1
  ext x
  simp [h]

private lemma card_tuple_filter {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : α → Prop) [DecidablePred P] [DecidablePred fun f : ι → α ↦ ∀ i, P (f i)] :
    (Finset.univ.filter fun f : ι → α ↦ ∀ i, P (f i)).card =
      (Finset.univ.filter P).card ^ Fintype.card ι := by
  classical
  let e : {f : ι → α // ∀ i, P (f i)} ≃ (ι → {a : α // P a}) :=
    { toFun := fun f i ↦ ⟨f.1 i, f.2 i⟩
      invFun := fun g ↦ ⟨fun i ↦ (g i).1, fun i ↦ (g i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype]

private lemma card_perm_image_eq {α : Type*} [Fintype α] [DecidableEq α]
    (B W : Finset α) (hBW : B.card = W.card) :
    (Finset.univ.filter fun σ : Equiv.Perm α ↦ B.image σ = W).card =
      B.card.factorial * (Fintype.card α - B.card).factorial := by
  classical
  let e : {σ : Equiv.Perm α // B.image σ = W} ≃
      ({x : α // x ∈ B} ≃ {y : α // y ∈ W}) × ({x : α // x ∉ B} ≃ {y : α // y ∉ W}) :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        have hiff : ∀ x, x ∈ B ↔ σ x ∈ W := fun x ↦ by
          rw [← hσ, Finset.mem_image]
          exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨a, ha, hax⟩ ↦ σ.injective hax ▸ ha⟩
        (Equiv.subtypeEquiv σ hiff,
         Equiv.subtypeEquiv σ (fun x ↦ not_congr (hiff x)))
      invFun := fun ⟨e1, e2⟩ ↦
        let σ : Equiv.Perm α :=
          (Equiv.sumCompl (· ∈ B)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ W)))
        ⟨σ, by
          ext y
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have : σ x = (e1 ⟨x, hx⟩).1 := by
              simp [σ, Equiv.sumCompl, hx]
            rw [this]
            exact (e1 ⟨x, hx⟩).2
          · intro hy
            refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
            simp [σ, Equiv.sumCompl, (e1.symm ⟨y, hy⟩).2]⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        apply Subtype.ext
        ext x
        by_cases hx : x ∈ B <;> simp [Equiv.sumCompl, hx]
      right_inv := fun ⟨e1, e2⟩ ↦ by
        apply Prod.ext <;> (ext ⟨x, hx⟩; simp [Equiv.sumCompl, hx]) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod]
  have hc1 : Fintype.card {x : α // x ∈ B} = Fintype.card {y : α // y ∈ W} := by
    simp [hBW]
  have hBc_card : Fintype.card {x : α // x ∉ B} = Fintype.card α - B.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hWc_card : Fintype.card {y : α // y ∉ W} = Fintype.card α - B.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, ← hBW]
  have hc2 : Fintype.card {x : α // x ∉ B} = Fintype.card {y : α // y ∉ W} := by
    rw [hBc_card, hWc_card]
  rw [Fintype.card_equiv (Fintype.equivOfCardEq hc1),
      Fintype.card_equiv (Fintype.equivOfCardEq hc2),
      Fintype.card_coe, hBc_card]

private lemma card_perm_maps_into {α : Type*} [Fintype α] [DecidableEq α]
    (B U : Finset α) [DecidablePred fun σ : Equiv.Perm α ↦ ∀ x ∈ B, σ x ∈ U] :
    (Finset.univ.filter fun σ : Equiv.Perm α ↦ ∀ x ∈ B, σ x ∈ U).card * (Fintype.card α) ^ B.card ≤
      U.card ^ B.card * (Fintype.card α).factorial := by
  classical
  have hcard : (Finset.univ.filter fun σ : Equiv.Perm α ↦ ∀ x ∈ B, σ x ∈ U).card =
      U.card.choose B.card * (B.card.factorial * (Fintype.card α - B.card).factorial) := by
    have hdisj : Set.PairwiseDisjoint (U.powersetCard B.card : Set (Finset α))
        (fun W ↦ Finset.univ.filter fun σ : Equiv.Perm α ↦ B.image σ = W) := by
      intro W1 _ W2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hpart : (Finset.univ.filter fun σ : Equiv.Perm α ↦ ∀ x ∈ B, σ x ∈ U) =
        (U.powersetCard B.card).biUnion (fun W ↦ Finset.univ.filter fun σ : Equiv.Perm α ↦ B.image σ = W) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_powersetCard]
      constructor
      · intro h
        refine ⟨B.image σ, ⟨?_, Finset.card_image_of_injective B σ.injective⟩, rfl⟩
        intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact h x hx
      · rintro ⟨W, ⟨hWU, _⟩, hEq⟩
        intro x hx
        exact hWU (hEq ▸ Finset.mem_image_of_mem σ hx)
    rw [hpart, Finset.card_biUnion hdisj]
    have hsum : ∑ W ∈ U.powersetCard B.card,
        (Finset.univ.filter fun σ : Equiv.Perm α ↦ B.image σ = W).card =
        ∑ _W ∈ U.powersetCard B.card, (B.card.factorial * (Fintype.card α - B.card).factorial) := by
      refine Finset.sum_congr rfl fun W hW ↦ ?_
      exact card_perm_image_eq B W (Finset.mem_powersetCard.mp hW).2.symm
    rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  rw [hcard]
  have hUN : U.card ≤ Fintype.card α := Finset.card_le_univ U
  have hBN : B.card ≤ Fintype.card α := Finset.card_le_univ B
  have hdesc := descFactorial_mul_pow_le U.card (Fintype.card α) B.card hUN
  have h1 : U.card.choose B.card * B.card.factorial = U.card.descFactorial B.card := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  have h2 : (Fintype.card α - B.card).factorial * (Fintype.card α).descFactorial B.card =
      (Fintype.card α).factorial := Nat.factorial_mul_descFactorial hBN
  calc U.card.choose B.card * (B.card.factorial * (Fintype.card α - B.card).factorial) *
        (Fintype.card α) ^ B.card
      = (U.card.descFactorial B.card * (Fintype.card α) ^ B.card) * (Fintype.card α - B.card).factorial := by
        rw [← h1]; ring
    _ ≤ (U.card ^ B.card * (Fintype.card α).descFactorial B.card) * (Fintype.card α - B.card).factorial :=
        Nat.mul_le_mul_right _ hdesc
    _ = U.card ^ B.card * ((Fintype.card α - B.card).factorial * (Fintype.card α).descFactorial B.card) := by
        ring
    _ = U.card ^ B.card * (Fintype.card α).factorial := by rw [h2]

private lemma exists_left_expander (v : ℕ) (hv : 1 ≤ v) :
    ∃ g : Fin 20 → Fin (3 * v) → Fin (2 * v),
      ∀ A : Finset (Fin (3 * v)), A.card ≤ 3 * v / 2 →
        A.card ≤ (A.biUnion fun y ↦ univ.image (fun r : Fin 20 ↦ g r y)).card := by
  classical
  let Ω := Fin 20 → Fin (3 * v) → Fin (2 * v)
  let BadPair (A : Finset (Fin (3 * v))) (B : Finset (Fin (2 * v))) : Finset Ω :=
    univ.filter fun g : Ω ↦ ∀ r : Fin 20, ∀ y ∈ A, g r y ∈ B
  let Bad : Finset Ω :=
    (Finset.Icc 1 (3 * v / 2)).biUnion fun a ↦
      ((univ : Finset (Fin (3 * v))).powersetCard a).biUnion fun A ↦
        ((univ : Finset (Fin (2 * v))).powersetCard (a - 1)).biUnion fun B ↦
          BadPair A B
  have hΩ_card : Fintype.card Ω = ((2 * v) ^ (3 * v)) ^ 20 := by
    simp [Ω, Fintype.card_fin]
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    rw [hΩ_card]; positivity
  have hpair_card : ∀ (A : Finset (Fin (3 * v))) (B : Finset (Fin (2 * v))),
      ((BadPair A B).card : ℝ) =
        ((B.card : ℝ) / (2 * v : ℝ)) ^ (20 * A.card) * (Fintype.card Ω : ℝ) := by
    intro A B
    have h1 : (BadPair A B).card =
        (B.card ^ A.card * (2 * v) ^ (3 * v - A.card)) ^ 20 := by
      rw [show BadPair A B = univ.filter (fun g : Ω ↦ ∀ r : Fin 20, ∀ y ∈ A, g r y ∈ B) from rfl]
      rw [card_tuple_filter (ι := Fin 20) (α := Fin (3 * v) → Fin (2 * v))
        (fun f ↦ ∀ y ∈ A, f y ∈ B)]
      rw [Fintype.card_fin, card_fun_maps_into A B, Fintype.card_fin, Fintype.card_fin]
    have hA_le : A.card ≤ 3 * v := by simpa [Fintype.card_fin] using Finset.card_le_univ A
    have hmul : (BadPair A B).card * (2 * v) ^ (20 * A.card) =
        B.card ^ (20 * A.card) * Fintype.card Ω := by
      rw [h1, hΩ_card]
      calc (B.card ^ A.card * (2 * v) ^ (3 * v - A.card)) ^ 20 * (2 * v) ^ (20 * A.card)
          = B.card ^ (A.card * 20) * ((2 * v) ^ ((3 * v - A.card) * 20) * (2 * v) ^ (20 * A.card)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; ring
        _ = B.card ^ (20 * A.card) * (2 * v) ^ (3 * v * 20) := by
            rw [← pow_add, mul_comm A.card 20]
            congr 2
            have : (3 * v - A.card) * 20 + 20 * A.card = 3 * v * 20 := by omega
            exact this
        _ = B.card ^ (20 * A.card) * ((2 * v) ^ (3 * v)) ^ 20 := by rw [← pow_mul]
    have hmul_r : ((BadPair A B).card : ℝ) * ((2 * v : ℝ) ^ (20 * A.card)) =
        (B.card : ℝ) ^ (20 * A.card) * (Fintype.card Ω : ℝ) := by
      exact_mod_cast hmul
    have h2v_pos : (0 : ℝ) < (2 * v : ℝ) := by positivity
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_pos h2v_pos _).ne']
    exact hmul_r
  have hBad_lt : (Bad.card : ℝ) < (Fintype.card Ω : ℝ) := by
    have hle1 : (Bad.card : ℝ) ≤
        ∑ a ∈ Finset.Icc 1 (3 * v / 2),
          ∑ A ∈ (univ : Finset (Fin (3 * v))).powersetCard a,
            ∑ B ∈ (univ : Finset (Fin (2 * v))).powersetCard (a - 1),
              ((BadPair A B).card : ℝ) := by
      have hnat : Bad.card ≤
          ∑ a ∈ Finset.Icc 1 (3 * v / 2),
            ∑ A ∈ (univ : Finset (Fin (3 * v))).powersetCard a,
              ∑ B ∈ (univ : Finset (Fin (2 * v))).powersetCard (a - 1),
                (BadPair A B).card := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun a _ ↦ ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun A _ ↦ Finset.card_biUnion_le)
      exact_mod_cast hnat
    have hterm : ∀ a ∈ Finset.Icc 1 (3 * v / 2),
        ∑ A ∈ (univ : Finset (Fin (3 * v))).powersetCard a,
          ∑ B ∈ (univ : Finset (Fin (2 * v))).powersetCard (a - 1),
            ((BadPair A B).card : ℝ) ≤
        (if a = 1 then 0 else (1 / 4 : ℝ) ^ a) * (Fintype.card Ω : ℝ) := by
      intro a ha
      rcases Finset.mem_Icc.mp ha with ⟨ha1, ha_hi⟩
      have hsum_eq : ∑ A ∈ (univ : Finset (Fin (3 * v))).powersetCard a,
          ∑ B ∈ (univ : Finset (Fin (2 * v))).powersetCard (a - 1), ((BadPair A B).card : ℝ) =
          (((3 * v).choose a : ℝ) * ((2 * v).choose (a - 1) : ℝ) *
            (((a - 1 : ℕ) : ℝ) / (2 * v : ℝ)) ^ (20 * a)) * (Fintype.card Ω : ℝ) := by
        have hinner : ∀ A ∈ (univ : Finset (Fin (3 * v))).powersetCard a,
            ∀ B ∈ (univ : Finset (Fin (2 * v))).powersetCard (a - 1),
              ((BadPair A B).card : ℝ) =
                (((a - 1 : ℕ) : ℝ) / (2 * v : ℝ)) ^ (20 * a) * (Fintype.card Ω : ℝ) := by
          intro A hA B hB
          rw [hpair_card A B, (Finset.mem_powersetCard.mp hA).2, (Finset.mem_powersetCard.mp hB).2]
        calc ∑ A ∈ (univ : Finset (Fin (3 * v))).powersetCard a,
              ∑ B ∈ (univ : Finset (Fin (2 * v))).powersetCard (a - 1), ((BadPair A B).card : ℝ)
            = ∑ A ∈ (univ : Finset (Fin (3 * v))).powersetCard a,
                ∑ _B ∈ (univ : Finset (Fin (2 * v))).powersetCard (a - 1),
                  (((a - 1 : ℕ) : ℝ) / (2 * v : ℝ)) ^ (20 * a) * (Fintype.card Ω : ℝ) :=
              Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦ hinner A hA B hB
          _ = (((3 * v).choose a : ℝ) * ((2 * v).choose (a - 1) : ℝ) *
                (((a - 1 : ℕ) : ℝ) / (2 * v : ℝ)) ^ (20 * a)) * (Fintype.card Ω : ℝ) := by
              simp [Finset.card_powersetCard, Fintype.card_fin]
              ring
      rw [hsum_eq]
      by_cases ha_eq1 : a = 1
      · subst ha_eq1; simp
      · simp only [ha_eq1, if_false]
        refine mul_le_mul_of_nonneg_right ?_ hΩ_pos.le
        set k := a - 1
        have hk1 : 1 ≤ k := by omega
        have hka : (k : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show k ≤ a by omega)
        have h2v_pos : (0 : ℝ) < (2 * v : ℝ) := by positivity
        have h3v_pos : (0 : ℝ) < (3 * v : ℝ) := by positivity
        have hka_div : (k : ℝ) / (2 * v : ℝ) ≤ (a : ℝ) / (2 * v : ℝ) :=
          div_le_div_of_nonneg_right hka h2v_pos.le
        have hratio : (k : ℝ) / (2 * v : ℝ) ≤ 3 / 4 := by
          rw [div_le_iff₀ h2v_pos]
          have : 4 * k ≤ 6 * v := by omega
          have : (4 : ℝ) * (k : ℝ) ≤ 6 * (v : ℝ) := by exact_mod_cast this
          linarith
        have hch1 : ((3 * v).choose a : ℝ) * ((a : ℝ) / (2 * v : ℝ)) ^ a ≤ (9 / 2 : ℝ) ^ a := by
          have hb := choose_mul_pow_div_le (3 * v) a (by omega) (by omega)
          have hcast : ((3 * v : ℕ) : ℝ) = 3 * (v : ℝ) := by push_cast; ring
          rw [hcast] at hb
          have heq : ((a : ℝ) / (2 * v : ℝ)) = ((a : ℝ) / (3 * v : ℝ)) * (3 / 2 : ℝ) := by
            field_simp [h2v_pos.ne', h3v_pos.ne']
          rw [heq, mul_pow, ← mul_assoc]
          calc ((3 * v).choose a : ℝ) * ((a : ℝ) / (3 * v : ℝ)) ^ a * (3 / 2 : ℝ) ^ a
              ≤ (3 : ℝ) ^ a * (3 / 2 : ℝ) ^ a := mul_le_mul_of_nonneg_right hb (by positivity)
            _ = (9 / 2 : ℝ) ^ a := by rw [← mul_pow]; norm_num
        have hch2 : ((2 * v).choose k : ℝ) * ((k : ℝ) / (2 * v : ℝ)) ^ k ≤ (3 : ℝ) ^ a := by
          have hb := choose_mul_pow_div_le (2 * v) k hk1 (by omega)
          have hcast : ((2 * v : ℕ) : ℝ) = 2 * (v : ℝ) := by push_cast; ring
          rw [hcast] at hb
          exact le_trans hb (pow_le_pow_right₀ (by norm_num) (by omega))
        have hexp_split : ((k : ℝ) / (2 * v : ℝ)) ^ (20 * a) =
            ((k : ℝ) / (2 * v : ℝ)) ^ a * ((k : ℝ) / (2 * v : ℝ)) ^ k *
            ((k : ℝ) / (2 * v : ℝ)) ^ (18 * a + 1) := by
          rw [← pow_add, ← pow_add]
          congr 1; omega
        have hrem : ((k : ℝ) / (2 * v : ℝ)) ^ (18 * a + 1) ≤ ((3 / 4 : ℝ) ^ 18) ^ a := by
          have h1 : ((k : ℝ) / (2 * v : ℝ)) ^ (18 * a + 1) ≤ ((k : ℝ) / (2 * v : ℝ)) ^ (18 * a) := by
            rw [pow_succ]
            exact mul_le_of_le_one_right (by positivity) (le_trans hratio (by norm_num))
          calc ((k : ℝ) / (2 * v : ℝ)) ^ (18 * a + 1)
              ≤ ((k : ℝ) / (2 * v : ℝ)) ^ (18 * a) := h1
            _ ≤ (3 / 4 : ℝ) ^ (18 * a) := pow_le_pow_left₀ (by positivity) hratio _
            _ = ((3 / 4 : ℝ) ^ 18) ^ a := by rw [pow_mul]
        have hconst : (9 / 2 : ℝ) * 3 * (3 / 4 : ℝ) ^ 18 ≤ 1 / 4 := by norm_num
        calc ((3 * v).choose a : ℝ) * ((2 * v).choose k : ℝ) * ((k : ℝ) / (2 * v : ℝ)) ^ (20 * a)
            = (((3 * v).choose a : ℝ) * ((k : ℝ) / (2 * v : ℝ)) ^ a) *
              (((2 * v).choose k : ℝ) * ((k : ℝ) / (2 * v : ℝ)) ^ k) *
              ((k : ℝ) / (2 * v : ℝ)) ^ (18 * a + 1) := by rw [hexp_split]; ring
          _ ≤ (((3 * v).choose a : ℝ) * ((a : ℝ) / (2 * v : ℝ)) ^ a) *
              (((2 * v).choose k : ℝ) * ((k : ℝ) / (2 * v : ℝ)) ^ k) *
              ((k : ℝ) / (2 * v : ℝ)) ^ (18 * a + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hka_div a) (by positivity)
          _ ≤ (9 / 2 : ℝ) ^ a * (3 : ℝ) ^ a * ((3 / 4 : ℝ) ^ 18) ^ a := by
              refine mul_le_mul (mul_le_mul hch1 hch2 (by positivity) (by positivity))
                hrem (by positivity) (by positivity)
          _ = ((9 / 2 : ℝ) * 3 * (3 / 4 : ℝ) ^ 18) ^ a := by rw [← mul_pow, ← mul_pow]
          _ ≤ (1 / 4 : ℝ) ^ a := pow_le_pow_left₀ (by positivity) hconst a
    have hsum_le : ∑ a ∈ Finset.Icc 1 (3 * v / 2), (if a = 1 then (0 : ℝ) else (1 / 4 : ℝ) ^ a) ≤
        ∑ a ∈ Finset.Icc 2 (3 * v / 2), (1 / 4 : ℝ) ^ a := by
      have hsub : (Finset.Icc 1 (3 * v / 2)).filter (fun a ↦ a ≠ 1) = Finset.Icc 2 (3 * v / 2) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← hsub, Finset.sum_filter]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      split_ifs <;> first | linarith | contradiction
    calc (Bad.card : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 (3 * v / 2),
            (if a = 1 then (0 : ℝ) else (1 / 4 : ℝ) ^ a) * (Fintype.card Ω : ℝ) :=
          le_trans hle1 (Finset.sum_le_sum hterm)
      _ = (∑ a ∈ Finset.Icc 1 (3 * v / 2), if a = 1 then (0 : ℝ) else (1 / 4 : ℝ) ^ a) *
            (Fintype.card Ω : ℝ) := by rw [← Finset.sum_mul]
      _ ≤ (∑ a ∈ Finset.Icc 2 (3 * v / 2), (1 / 4 : ℝ) ^ a) * (Fintype.card Ω : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_le hΩ_pos.le
      _ < 1 * (Fintype.card Ω : ℝ) := mul_lt_mul_of_pos_right (geom_quarter_sum_lt_one _) hΩ_pos
      _ = (Fintype.card Ω : ℝ) := one_mul _
  have hBad_lt_nat : Bad.card < Fintype.card Ω := by exact_mod_cast hBad_lt
  have hne : (univ \ Bad : Finset Ω).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ] at this
    omega
  rcases hne with ⟨g, hg_mem⟩
  have hg : g ∉ Bad := (Finset.mem_sdiff.mp hg_mem).2
  refine ⟨g, fun A hA ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hA1 : 1 ≤ A.card := by omega
  set N := A.biUnion fun y ↦ univ.image (fun r : Fin 20 ↦ g r y)
  have hN_le : N.card ≤ A.card - 1 := by omega
  have hN_compl : A.card - 1 - N.card ≤ (univ \ N : Finset (Fin (2 * v))).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.exists_subset_card_eq hN_compl with ⟨E, hEsub, hEcard⟩
  let B := N ∪ E
  have hdisj : Disjoint N E := by
    rw [Finset.disjoint_right]
    intro x hxE hxN
    exact (Finset.mem_sdiff.mp (hEsub hxE)).2 hxN
  have hBcard : B.card = A.card - 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega
  apply hg
  simp only [Bad, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, BadPair, Finset.mem_filter, Finset.mem_univ]
  refine ⟨A.card, ⟨hA1, hA⟩, A, rfl, B, hBcard, fun r y hy ↦ ?_⟩
  exact Finset.mem_union_left E (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)

private lemma exists_right_expander (v k : ℕ) (hv : 100 ≤ v) (h3k : 3 * k ≤ v / 100) :
    let M := 3 * v - 3 * k
    ∃ σ : Fin 12 → Equiv.Perm (Fin (2 * M)),
      ∀ B : Finset (Fin (3 * v)), B.card ≤ (3 * v + 1) / 2 →
        B.card ≤ (B.biUnion fun x ↦ univ.image (fun r : Fin 12 ↦
          (⟨(σ r ⟨x.val, by omega⟩).val % M, Nat.mod_lt _ (by omega)⟩ : Fin M))).card := by
  classical
  set M := 3 * v - 3 * k
  have hM_pos : 0 < M := by omega
  have h3v_le_2M : 3 * v ≤ 2 * M := by omega
  let Ω := Fin 12 → Equiv.Perm (Fin (2 * M))
  let liftB (B : Finset (Fin (3 * v))) : Finset (Fin (2 * M)) :=
    B.image (fun x : Fin (3 * v) ↦ ⟨x.val, by omega⟩)
  let liftT (T : Finset (Fin M)) : Finset (Fin (2 * M)) :=
    univ.filter fun z : Fin (2 * M) ↦ (⟨z.val % M, Nat.mod_lt _ hM_pos⟩ : Fin M) ∈ T
  have hliftB_card : ∀ B : Finset (Fin (3 * v)), (liftB B).card = B.card := fun B ↦
    Finset.card_image_of_injective B (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  have hliftT_card : ∀ T : Finset (Fin M), (liftT T).card = 2 * T.card := by
    intro T
    let p : Fin 2 × Fin M ≃ Fin (2 * M) :=
      { toFun := fun ⟨q, y⟩ ↦ ⟨q.val * M + y.val, by nlinarith [q.isLt, y.isLt]⟩
        invFun := fun z ↦ (⟨z.val / M, Nat.div_lt_of_lt_mul (by have := z.isLt; linarith)⟩,
          ⟨z.val % M, Nat.mod_lt _ hM_pos⟩)
        left_inv := fun ⟨q, y⟩ ↦ by
          apply Prod.ext <;> apply Fin.ext
          · dsimp only
            rw [mul_comm, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt y.isLt, add_zero]
          · dsimp only
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]
        right_inv := fun z ↦ by
          apply Fin.ext
          dsimp only
          rw [mul_comm, Nat.div_add_mod] }
    have hbij : liftT T = ((univ : Finset (Fin 2)) ×ˢ T).image p := by
      ext z
      simp only [liftT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product]
      constructor
      · intro hz
        refine ⟨p.symm z, hz, p.apply_symm_apply z⟩
      · rintro ⟨⟨q, y⟩, hy, rfl⟩
        have hmod : (q.val * M + y.val) % M = y.val := by
          rw [mul_comm q.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]
        have hfin : (⟨(p (q, y)).val % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = y := Fin.ext hmod
        rwa [hfin]
    rw [hbij, Finset.card_image_of_injective _ p.injective, Finset.card_product,
      Finset.card_univ, Fintype.card_fin]
  let BadPair (B : Finset (Fin (3 * v))) (T : Finset (Fin M)) : Finset Ω :=
    univ.filter fun σ : Ω ↦ ∀ r : Fin 12, ∀ z ∈ liftB B, σ r z ∈ liftT T
  let Bad : Finset Ω :=
    (Finset.Icc 1 ((3 * v + 1) / 2)).biUnion fun b ↦
      ((univ : Finset (Fin (3 * v))).powersetCard b).biUnion fun B ↦
        ((univ : Finset (Fin M)).powersetCard (b - 1)).biUnion fun T ↦
          BadPair B T
  have hΩ_card : Fintype.card Ω = ((2 * M).factorial) ^ 12 := by
    simp [Ω, Fintype.card_perm, Fintype.card_fin]
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    rw [hΩ_card]; positivity
  have hpair_card : ∀ (B : Finset (Fin (3 * v))) (T : Finset (Fin M)),
      ((BadPair B T).card : ℝ) ≤
        ((T.card : ℝ) / (M : ℝ)) ^ (12 * B.card) * (Fintype.card Ω : ℝ) := by
    intro B T
    have h1 : (BadPair B T).card =
        (univ.filter fun σ : Equiv.Perm (Fin (2 * M)) ↦ ∀ x ∈ liftB B, σ x ∈ liftT T).card ^ 12 := by
      rw [show BadPair B T = univ.filter (fun σ : Ω ↦ ∀ r : Fin 12, ∀ x ∈ liftB B, σ r x ∈ liftT T) from rfl]
      rw [card_tuple_filter (ι := Fin 12) (α := Equiv.Perm (Fin (2 * M)))
        (fun σ ↦ ∀ x ∈ liftB B, σ x ∈ liftT T), Fintype.card_fin]
    have hsingle := card_perm_maps_into (liftB B) (liftT T)
    rw [Fintype.card_fin, hliftB_card, hliftT_card] at hsingle
    set cnt := (univ.filter fun σ : Equiv.Perm (Fin (2 * M)) ↦ ∀ x ∈ liftB B, σ x ∈ liftT T).card
    have hpow : (BadPair B T).card * (2 * M) ^ (B.card * 12) ≤
        (2 * T.card) ^ (B.card * 12) * Fintype.card Ω := by
      have h := Nat.pow_le_pow_left hsingle 12
      calc (BadPair B T).card * (2 * M) ^ (B.card * 12)
          = (cnt * (2 * M) ^ B.card) ^ 12 := by rw [h1, mul_pow cnt ((2 * M) ^ B.card), pow_mul]
        _ ≤ ((2 * T.card) ^ B.card * (2 * M).factorial) ^ 12 := h
        _ = (2 * T.card) ^ (B.card * 12) * Fintype.card Ω := by
            rw [mul_pow ((2 * T.card) ^ B.card), pow_mul, hΩ_card]
    have hpow_r : ((BadPair B T).card : ℝ) * ((2 * M : ℝ) ^ (B.card * 12)) ≤
        ((2 * T.card : ℝ) ^ (B.card * 12)) * (Fintype.card Ω : ℝ) := by
      exact_mod_cast hpow
    have h2M_pos : (0 : ℝ) < (2 * M : ℝ) := by positivity
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hratio_eq : (2 * (T.card : ℝ)) / (2 * (M : ℝ)) = (T.card : ℝ) / (M : ℝ) := by
      field_simp [hM_pos_r.ne']
    rw [← hratio_eq, div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos h2M_pos _)]
    rw [mul_comm 12 B.card]
    exact hpow_r
  have hBad_lt : (Bad.card : ℝ) < (Fintype.card Ω : ℝ) := by
    have hle1 : (Bad.card : ℝ) ≤
        ∑ b ∈ Finset.Icc 1 ((3 * v + 1) / 2),
          ∑ B ∈ (univ : Finset (Fin (3 * v))).powersetCard b,
            ∑ T ∈ (univ : Finset (Fin M)).powersetCard (b - 1),
              ((BadPair B T).card : ℝ) := by
      have hnat : Bad.card ≤
          ∑ b ∈ Finset.Icc 1 ((3 * v + 1) / 2),
            ∑ B ∈ (univ : Finset (Fin (3 * v))).powersetCard b,
              ∑ T ∈ (univ : Finset (Fin M)).powersetCard (b - 1),
                (BadPair B T).card := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun b _ ↦ ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun B _ ↦ Finset.card_biUnion_le)
      exact_mod_cast hnat
    have hterm : ∀ b ∈ Finset.Icc 1 ((3 * v + 1) / 2),
        ∑ B ∈ (univ : Finset (Fin (3 * v))).powersetCard b,
          ∑ T ∈ (univ : Finset (Fin M)).powersetCard (b - 1),
            ((BadPair B T).card : ℝ) ≤
        (if b = 1 then 0 else (1 / 4 : ℝ) ^ b) * (Fintype.card Ω : ℝ) := by
      intro b hb
      rcases Finset.mem_Icc.mp hb with ⟨hb1, hb_hi⟩
      have hsum_le : ∑ B ∈ (univ : Finset (Fin (3 * v))).powersetCard b,
          ∑ T ∈ (univ : Finset (Fin M)).powersetCard (b - 1), ((BadPair B T).card : ℝ) ≤
          (((3 * v).choose b : ℝ) * (M.choose (b - 1) : ℝ) *
            (((b - 1 : ℕ) : ℝ) / (M : ℝ)) ^ (12 * b)) * (Fintype.card Ω : ℝ) := by
        calc ∑ B ∈ (univ : Finset (Fin (3 * v))).powersetCard b,
              ∑ T ∈ (univ : Finset (Fin M)).powersetCard (b - 1), ((BadPair B T).card : ℝ)
            ≤ ∑ B ∈ (univ : Finset (Fin (3 * v))).powersetCard b,
                ∑ T ∈ (univ : Finset (Fin M)).powersetCard (b - 1),
                  (((b - 1 : ℕ) : ℝ) / (M : ℝ)) ^ (12 * b) * (Fintype.card Ω : ℝ) := by
              refine Finset.sum_le_sum fun B hB ↦ Finset.sum_le_sum fun T hT ↦ ?_
              have h := hpair_card B T
              rwa [(Finset.mem_powersetCard.mp hB).2, (Finset.mem_powersetCard.mp hT).2] at h
          _ = (((3 * v).choose b : ℝ) * (M.choose (b - 1) : ℝ) *
                (((b - 1 : ℕ) : ℝ) / (M : ℝ)) ^ (12 * b)) * (Fintype.card Ω : ℝ) := by
              simp [Finset.card_powersetCard, Fintype.card_fin]
              ring
      refine le_trans hsum_le ?_
      by_cases hb_eq1 : b = 1
      · subst hb_eq1; simp
      · simp only [hb_eq1, if_false]
        refine mul_le_mul_of_nonneg_right ?_ hΩ_pos.le
        set t := b - 1
        have ht1 : 1 ≤ t := by omega
        have htb : (t : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show t ≤ b by omega)
        have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
        have h3v_pos_r : (0 : ℝ) < (3 * v : ℝ) := by positivity
        have htb_div : (t : ℝ) / (M : ℝ) ≤ (b : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right htb hM_pos_r.le
        have hratio : (t : ℝ) / (M : ℝ) ≤ 3 / 5 := by
          rw [div_le_iff₀ hM_pos_r]
          have : 5 * t ≤ 3 * M := by omega
          have : (5 : ℝ) * (t : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast this
          linarith
        have h9v_le_4M : 9 * (v : ℝ) ≤ 4 * (M : ℝ) := by
          have : 9 * v ≤ 4 * M := by omega
          exact_mod_cast this
        have hch1 : ((3 * v).choose b : ℝ) * ((b : ℝ) / (M : ℝ)) ^ b ≤ (4 : ℝ) ^ b := by
          have h1 := choose_mul_pow_div_le (3 * v) b (by omega) (by omega)
          have hcast : ((3 * v : ℕ) : ℝ) = 3 * (v : ℝ) := by push_cast; ring
          rw [hcast] at h1
          have hdiv_le : (3 * (v : ℝ)) / (M : ℝ) ≤ 4 / 3 := by
            rw [div_le_iff₀ hM_pos_r]; linarith
          have heq : (b : ℝ) / (M : ℝ) = ((b : ℝ) / (3 * (v : ℝ))) * ((3 * (v : ℝ)) / (M : ℝ)) := by
            field_simp [hM_pos_r.ne', h3v_pos_r.ne']
          rw [heq, mul_pow, ← mul_assoc]
          calc ((3 * v).choose b : ℝ) * ((b : ℝ) / (3 * (v : ℝ))) ^ b * ((3 * (v : ℝ)) / (M : ℝ)) ^ b
              ≤ (3 : ℝ) ^ b * (4 / 3 : ℝ) ^ b :=
                mul_le_mul h1 (pow_le_pow_left₀ (by positivity) hdiv_le b) (by positivity) (by positivity)
            _ = (4 : ℝ) ^ b := by rw [← mul_pow]; norm_num
        have hch2 : (M.choose t : ℝ) * ((t : ℝ) / (M : ℝ)) ^ t ≤ (3 : ℝ) ^ b :=
          le_trans (choose_mul_pow_div_le M t ht1 hM_pos) (pow_le_pow_right₀ (by norm_num) (by omega))
        have hexp_split : ((t : ℝ) / (M : ℝ)) ^ (12 * b) =
            ((t : ℝ) / (M : ℝ)) ^ b * ((t : ℝ) / (M : ℝ)) ^ t *
            ((t : ℝ) / (M : ℝ)) ^ (10 * b + 1) := by
          rw [← pow_add, ← pow_add]
          congr 1; omega
        have hrem : ((t : ℝ) / (M : ℝ)) ^ (10 * b + 1) ≤ ((3 / 5 : ℝ) ^ 10) ^ b := by
          have h1 : ((t : ℝ) / (M : ℝ)) ^ (10 * b + 1) ≤ ((t : ℝ) / (M : ℝ)) ^ (10 * b) := by
            rw [pow_succ]
            exact mul_le_of_le_one_right (by positivity) (le_trans hratio (by norm_num))
          calc ((t : ℝ) / (M : ℝ)) ^ (10 * b + 1)
              ≤ ((t : ℝ) / (M : ℝ)) ^ (10 * b) := h1
            _ ≤ (3 / 5 : ℝ) ^ (10 * b) := pow_le_pow_left₀ (by positivity) hratio _
            _ = ((3 / 5 : ℝ) ^ 10) ^ b := by rw [pow_mul]
        have hconst : (4 : ℝ) * 3 * (3 / 5 : ℝ) ^ 10 ≤ 1 / 4 := by norm_num
        calc ((3 * v).choose b : ℝ) * (M.choose t : ℝ) * ((t : ℝ) / (M : ℝ)) ^ (12 * b)
            = (((3 * v).choose b : ℝ) * ((t : ℝ) / (M : ℝ)) ^ b) *
              ((M.choose t : ℝ) * ((t : ℝ) / (M : ℝ)) ^ t) *
              ((t : ℝ) / (M : ℝ)) ^ (10 * b + 1) := by rw [hexp_split]; ring
          _ ≤ (((3 * v).choose b : ℝ) * ((b : ℝ) / (M : ℝ)) ^ b) *
              ((M.choose t : ℝ) * ((t : ℝ) / (M : ℝ)) ^ t) *
              ((t : ℝ) / (M : ℝ)) ^ (10 * b + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htb_div b) (by positivity)
          _ ≤ (4 : ℝ) ^ b * (3 : ℝ) ^ b * ((3 / 5 : ℝ) ^ 10) ^ b := by
              refine mul_le_mul (mul_le_mul hch1 hch2 (by positivity) (by positivity))
                hrem (by positivity) (by positivity)
          _ = ((4 : ℝ) * 3 * (3 / 5 : ℝ) ^ 10) ^ b := by rw [← mul_pow, ← mul_pow]
          _ ≤ (1 / 4 : ℝ) ^ b := pow_le_pow_left₀ (by positivity) hconst b
    have hsum_le : ∑ b ∈ Finset.Icc 1 ((3 * v + 1) / 2), (if b = 1 then (0 : ℝ) else (1 / 4 : ℝ) ^ b) ≤
        ∑ b ∈ Finset.Icc 2 ((3 * v + 1) / 2), (1 / 4 : ℝ) ^ b := by
      have hsub : (Finset.Icc 1 ((3 * v + 1) / 2)).filter (fun b ↦ b ≠ 1) = Finset.Icc 2 ((3 * v + 1) / 2) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← hsub, Finset.sum_filter]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      split_ifs <;> first | linarith | contradiction
    calc (Bad.card : ℝ)
        ≤ ∑ b ∈ Finset.Icc 1 ((3 * v + 1) / 2),
            (if b = 1 then (0 : ℝ) else (1 / 4 : ℝ) ^ b) * (Fintype.card Ω : ℝ) :=
          le_trans hle1 (Finset.sum_le_sum hterm)
      _ = (∑ b ∈ Finset.Icc 1 ((3 * v + 1) / 2), if b = 1 then (0 : ℝ) else (1 / 4 : ℝ) ^ b) *
            (Fintype.card Ω : ℝ) := by rw [← Finset.sum_mul]
      _ ≤ (∑ b ∈ Finset.Icc 2 ((3 * v + 1) / 2), (1 / 4 : ℝ) ^ b) * (Fintype.card Ω : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_le hΩ_pos.le
      _ < 1 * (Fintype.card Ω : ℝ) := mul_lt_mul_of_pos_right (geom_quarter_sum_lt_one _) hΩ_pos
      _ = (Fintype.card Ω : ℝ) := one_mul _
  have hBad_lt_nat : Bad.card < Fintype.card Ω := by exact_mod_cast hBad_lt
  have hne : (univ \ Bad : Finset Ω).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ] at this
    omega
  rcases hne with ⟨σ, hσ_mem⟩
  have hσ : σ ∉ Bad := (Finset.mem_sdiff.mp hσ_mem).2
  refine ⟨σ, fun B hB ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hB1 : 1 ≤ B.card := by omega
  set N := B.biUnion fun x ↦ univ.image (fun r : Fin 12 ↦
    (⟨(σ r ⟨x.val, by omega⟩).val % M, Nat.mod_lt _ hM_pos⟩ : Fin M))
  have hN_le : N.card ≤ B.card - 1 := by omega
  have hN_compl : B.card - 1 - N.card ≤ (univ \ N : Finset (Fin M)).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.exists_subset_card_eq hN_compl with ⟨E, hEsub, hEcard⟩
  let T := N ∪ E
  have hdisj : Disjoint N E := by
    rw [Finset.disjoint_right]
    intro y hyE hyN
    exact (Finset.mem_sdiff.mp (hEsub hyE)).2 hyN
  have hTcard : T.card = B.card - 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega
  apply hσ
  simp only [Bad, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, BadPair, Finset.mem_filter, Finset.mem_univ]
  refine ⟨B.card, ⟨hB1, hB⟩, B, rfl, T, hTcard, fun r z hz ↦ ?_⟩
  rcases Finset.mem_image.mp hz with ⟨x, hxB, rfl⟩
  simp only [liftT, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Finset.mem_union_left E (Finset.mem_biUnion.mpr ⟨x, hxB, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)

theorem main_H1 :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ v : ℕ in atTop, ∀ k : ℕ, 3 * k ≤ v / 100 →
    ∃ adj : Fin (3 * v) → Finset (Fin (3 * v)), (∀ y, (adj y).card ≤ C) ∧
    ∀ S : Finset (Fin (3 * v)), (∀ x ∈ S, x.val < v) → S.card ≤ 3 * k →
    ∃ f : Fin (3 * v) → Fin (3 * v),
      (∀ y₁ y₂ : Fin (3 * v), y₁.val < 3 * v - S.card → y₂.val < 3 * v - S.card →
        f y₁ = f y₂ → y₁ = y₂) ∧
      ∀ y : Fin (3 * v), y.val < 3 * v - S.card → f y ∈ adj y ∧ f y ∉ S := by
  classical
  refine ⟨44, by norm_num, Filter.eventually_atTop.mpr ⟨100, fun v hv k h3k ↦ ?_⟩⟩
  set M := 3 * v - 3 * k
  have hM_pos : 0 < M := by omega
  have h3v_le_2M : 3 * v ≤ 2 * M := by omega
  rcases exists_left_expander v (by omega) with ⟨g, hg⟩
  rcases exists_right_expander v k hv h3k with ⟨σ, hσ⟩
  let adj1 (y : Fin (3 * v)) : Finset (Fin (3 * v)) :=
    univ.image (fun r : Fin 20 ↦ (⟨v + (g r y).val, by have := (g r y).isLt; omega⟩ : Fin (3 * v)))
  let adj2 (y : Fin (3 * v)) : Finset (Fin (3 * v)) :=
    if y.val < M then
      univ.filter fun x : Fin (3 * v) ↦ ∃ r : Fin 12, (σ r ⟨x.val, by omega⟩).val % M = y.val
    else ∅
  let adj (y : Fin (3 * v)) : Finset (Fin (3 * v)) := adj1 y ∪ adj2 y
  refine ⟨adj, ?_, ?_⟩
  · intro y
    have h1 : (adj1 y).card ≤ 20 := by
      calc (adj1 y).card ≤ (univ : Finset (Fin 20)).card := Finset.card_image_le
        _ = 20 := by simp
    have h2 : (adj2 y).card ≤ 24 := by
      dsimp only [adj2]
      split_ifs with hy
      · let cand : Finset (Fin (2 * M)) :=
          ((univ : Finset (Fin 12)) ×ˢ (univ : Finset (Fin 2))).image
            (fun p : Fin 12 × Fin 2 ↦ (σ p.1).symm ⟨p.2.val * M + y.val, by nlinarith [p.2.isLt]⟩)
        have hsub : (univ.filter fun x : Fin (3 * v) ↦
            ∃ r : Fin 12, (σ r ⟨x.val, by omega⟩).val % M = y.val).image
              (fun x : Fin (3 * v) ↦ (⟨x.val, by omega⟩ : Fin (2 * M))) ⊆ cand := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
          rcases (Finset.mem_filter.mp hx).2 with ⟨r, hr⟩
          let w := σ r ⟨x.val, by omega⟩
          have hq : w.val / M < 2 := Nat.div_lt_of_lt_mul (by have := w.isLt; linarith)
          refine Finset.mem_image.mpr ⟨(r, ⟨w.val / M, hq⟩), Finset.mem_univ _, ?_⟩
          have hw_eq : (⟨(w.val / M) * M + y.val, by nlinarith⟩ : Fin (2 * M)) = w := by
            apply Fin.ext
            dsimp only
            rw [← hr, mul_comm, Nat.div_add_mod]
          rw [hw_eq]
          exact (σ r).symm_apply_apply _
        have hinj : Function.Injective (fun x : Fin (3 * v) ↦ (⟨x.val, by omega⟩ : Fin (2 * M))) :=
          fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)
        calc (univ.filter fun x : Fin (3 * v) ↦
                ∃ r : Fin 12, (σ r ⟨x.val, by omega⟩).val % M = y.val).card
            = ((univ.filter fun x : Fin (3 * v) ↦
                ∃ r : Fin 12, (σ r ⟨x.val, by omega⟩).val % M = y.val).image
                  (fun x : Fin (3 * v) ↦ (⟨x.val, by omega⟩ : Fin (2 * M)))).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ cand.card := Finset.card_le_card hsub
          _ ≤ ((univ : Finset (Fin 12)) ×ˢ (univ : Finset (Fin 2))).card := Finset.card_image_le
          _ = 24 := by simp
      · simp
    exact le_trans (Finset.card_union_le _ _) (by omega)
  · intro S hSv hSc
    set t := S.card
    let tmap (y : Fin (3 * v - t)) : Finset (Fin (3 * v)) := adj ⟨y.val, by omega⟩ \ S
    have hHall : ∀ A : Finset (Fin (3 * v - t)), A.card ≤ (A.biUnion tmap).card := by
      intro A
      let liftA : Fin (3 * v - t) ↪ Fin (3 * v) :=
        ⟨fun y ↦ ⟨y.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      let Afull : Finset (Fin (3 * v)) := A.image liftA
      have hAfull_c : Afull.card = A.card := Finset.card_image_of_injective A liftA.injective
      have hadj1_sub : ∀ U : Finset (Fin (3 * v)), U ⊆ Afull →
          U.biUnion adj1 ⊆ A.biUnion tmap := by
        intro U hU x hx
        rcases Finset.mem_biUnion.mp hx with ⟨y, hyU, hxy⟩
        rcases Finset.mem_image.mp (hU hyU) with ⟨y0, hy0A, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨y0, hy0A, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hxy, ?_⟩⟩
        intro hxS
        rcases Finset.mem_image.mp hxy with ⟨r, _, rfl⟩
        have := hSv ⟨v + (g r (liftA y0)).val, by have := (g r (liftA y0)).isLt; omega⟩ hxS
        dsimp only at this; omega
      have hG1_card : ∀ U : Finset (Fin (3 * v)), U.card ≤ 3 * v / 2 → U.card ≤ (U.biUnion adj1).card := by
        intro U hU
        have hstep := hg U hU
        let sh : Fin (2 * v) ↪ Fin (3 * v) :=
          ⟨fun z ↦ ⟨v + z.val, by have := z.isLt; omega⟩,
           fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
        have heq : U.biUnion adj1 = (U.biUnion fun y ↦ univ.image (fun r : Fin 20 ↦ g r y)).image sh := by
          ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, adj1, sh]
          constructor
          · rintro ⟨y, hy, r, rfl⟩; exact ⟨g r y, ⟨y, hy, r, rfl⟩, rfl⟩
          · rintro ⟨z, ⟨y, hy, r, rfl⟩, rfl⟩; exact ⟨y, hy, r, rfl⟩
        rw [heq, Finset.card_image_of_injective _ sh.injective]
        exact hstep
      by_cases hAsmall : A.card ≤ 3 * v / 2
      · calc A.card = Afull.card := hAfull_c.symm
          _ ≤ (Afull.biUnion adj1).card := hG1_card Afull (by omega)
          _ ≤ (A.biUnion tmap).card := Finset.card_le_card (hadj1_sub Afull Subset.rfl)
      · by_contra hlt
        push Not at hlt
        have hA_le : A.card ≤ 3 * v - t := by
          simpa [Fintype.card_fin] using Finset.card_le_univ A
        rcases Finset.exists_subset_card_eq (show 3 * v / 2 ≤ Afull.card by omega) with ⟨A0, hA0sub, hA0c⟩
        have hNA_lo : 3 * v / 2 ≤ (A.biUnion tmap).card := by
          calc 3 * v / 2 = A0.card := hA0c.symm
            _ ≤ (A0.biUnion adj1).card := hG1_card A0 (by omega)
            _ ≤ (A.biUnion tmap).card := Finset.card_le_card (hadj1_sub A0 hA0sub)
        let B : Finset (Fin (3 * v)) := (univ \ S) \ (A.biUnion tmap)
        have hNA_sub : A.biUnion tmap ⊆ univ \ S := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨y, _, hxy⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hxy).2⟩
        have hB_card : B.card = (3 * v - t) - (A.biUnion tmap).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNA_sub, Finset.card_sdiff,
            Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hB_le : B.card ≤ (3 * v + 1) / 2 := by omega
        let NB : Finset (Fin M) := B.biUnion fun x ↦ univ.image (fun r : Fin 12 ↦
          (⟨(σ r ⟨x.val, by omega⟩).val % M, Nat.mod_lt _ hM_pos⟩ : Fin M))
        have hNB_ge : B.card ≤ NB.card := hσ B hB_le
        let embY : Fin M ↪ Fin (3 * v - t) :=
          ⟨fun y ↦ ⟨y.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hNB_sub : NB.image embY ⊆ univ \ A := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨yM, hyM, rfl⟩
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hyA ↦ ?_⟩
          rcases Finset.mem_biUnion.mp hyM with ⟨x, hxB, hxy⟩
          rcases Finset.mem_image.mp hxy with ⟨r, _, hr⟩
          have hx_notS : x ∉ S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxB).1).2
          have hx_notNA : x ∉ A.biUnion tmap := (Finset.mem_sdiff.mp hxB).2
          apply hx_notNA
          refine Finset.mem_biUnion.mpr ⟨embY yM, hyA, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ?_, hx_notS⟩⟩
          change x ∈ adj2 ⟨yM.val, by omega⟩
          simp only [adj2, if_pos yM.isLt]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, congrArg Fin.val hr⟩
        have hNB_le : NB.card ≤ (3 * v - t) - A.card := by
          calc NB.card = (NB.image embY).card := (Finset.card_image_of_injective _ embY.injective).symm
            _ ≤ (univ \ A : Finset (Fin (3 * v - t))).card := Finset.card_le_card hNB_sub
            _ = (3 * v - t) - A.card := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
    rcases (Finset.all_card_le_biUnion_card_iff_exists_injective tmap).mp hHall with ⟨f0, hf0_inj, hf0_mem⟩
    refine ⟨fun y ↦ if h : y.val < 3 * v - t then f0 ⟨y.val, h⟩ else y, ?_, ?_⟩
    · intro y1 y2 h1 h2 hEq
      dsimp only at hEq
      rw [dif_pos h1, dif_pos h2] at hEq
      have := hf0_inj hEq
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · intro y hy
      dsimp only
      rw [dif_pos hy]
      exact Finset.mem_sdiff.mp (hf0_mem ⟨y.val, hy⟩)

end OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1

theorem OMA.solution :
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2.H1 :=
  OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1.main_H1
