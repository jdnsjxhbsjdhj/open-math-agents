import OMAReductions.R_Erdos396_erdos_396_R13_H2_R1

namespace OMA.R_Erdos396_erdos_396_R13_H2_R1_H2_R1

open Finset
open scoped Classical

/-- A one-variable digit counting estimate, independent of all shifts and moduli.
Group primes by d with p^d ≤ X < p^(d+1). Counting complete blocks
modulo p^d gives geometric decay in d times X/p, so even a bounded
reciprocal prime sum per group suffices. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 2 ≤ D ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ ε * X ∧
      ∀ x ≤ X, x ∉ E → ∀ p : ℕ, p.Prime → p ^ D ≤ X → p ∣ x → (∃ r : ℕ, p ≤ 2 * (((x / p) / p ^ r) % p))

/-- Conditional one-shift upper sieve. The loss fraction is uniform in the
power cutoff and the primorial bound, but may depend on the window length. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ B D : ℕ, k + 2 ≤ B → 2 * k < B → 2 ≤ D →
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ j ≤ k,
      let M := (k + 2).factorial ^ (k + 1) * ∏ p ∈ (Ioc (k + 2) B).filter Nat.Prime, p
      let test := fun t i : ℕ => ∀ p : ℕ, p.Prime → M * T < p ^ D →
        p ∣ M * (t + 1) - 1 - i →
        ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p)
      let A := (range T).filter fun t => ∀ i < j, test t i
      ((A.filter fun t => ¬ test t j).card : ℝ) ≤ (1 - c) * A.card

lemma square_bound {x p : ℕ} (h : (∃ r : ℕ, p ≤ 2 * (((x / p) / p ^ r) % p))) : p ^ 2 ≤ 2 * x := by
  obtain ⟨r, hr⟩ := h
  have hle := (Nat.mod_le ((x / p) / p ^ r) p).trans (Nat.div_le_self _ _)
  calc
    p ^ 2 = p * p := sq _
    _ ≤ (2 * (x / p)) * p := Nat.mul_le_mul_right p (by omega)
    _ ≤ 2 * x := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

lemma iterate_bound (test : ℕ → ℕ → Prop) (T k : ℕ) (c : ℝ) (hc : 0 < c)
    (loss : ∀ j ≤ k, (((((range T).filter fun t => ∀ i < j, test t i)).filter fun t => ¬ test t j).card : ℝ) ≤
      (1 - c) * (((range T).filter fun t => ∀ i < j, test t i)).card) :
    ∀ j ≤ k + 1, c ^ j * T ≤ (((range T).filter fun t => ∀ i < j, test t i)).card := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have he : ((range T).filter fun t => ∀ i < j + 1, test t i) =
        (((range T).filter fun t => ∀ i < j, test t i)).filter fun t => test t j := by
      ext t
      simp only [mem_filter, Nat.forall_lt_succ_right, and_assoc]
    have hs := card_filter_add_card_filter_not (s := ((range T).filter fun t => ∀ i < j, test t i))
      (fun t => test t j)
    rw [← he] at hs
    have hr := congrArg (Nat.cast : ℕ → ℝ) hs
    rw [Nat.cast_add] at hr
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) hc.le).trans (by
      linarith [loss j (by omega)])

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R13_H2_R1.H2 := by
  intro small large k
  obtain ⟨c, hc, hl⟩ := large k
  let δ := c ^ (k + 1) / 2
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨b, hb⟩ := exists_nat_gt (4 * ((k + 1 : ℕ) : ℝ) / δ)
  let B := b + 2 * k + 2
  let M := (k + 2).factorial ^ (k + 1) * ∏ p ∈ (Ioc (k + 2) B).filter Nat.Prime, p
  have hm : k + 1 < M := OMA.R_Erdos396_erdos_396_R13_H2_R1.M_gt_k_add_one k B
  have hm0 : 0 < M := by omega
  let ε := δ / (((k + 1 : ℕ) : ℝ) * M)
  obtain ⟨D,hD,X₀,hs⟩ := small ε (by unfold ε; positivity)
  obtain ⟨T₀,ht⟩ := hl B D (by omega) (by omega) hD
  refine ⟨δ,hd,B,B,max T₀ X₀,by omega,by omega,by omega,le_rfl,?_,?_⟩
  · rw [mul_comm δ, ← div_lt_iff₀ hd]
    exact hb.trans_le (by exact_mod_cast (show b ≤ B by omega))
  intro _ T hT
  obtain ⟨E,hE,good⟩ := hs (M*T) (le_trans (by omega : X₀ ≤ T) (Nat.le_mul_of_pos_left _ hm0))
  let bad := (range (k+1)).biUnion fun i => E.image fun x => (x + i + 1) / M - 1
  have hbad : bad.card ≤ (k+1) * E.card := by
    unfold bad
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum (fun i _ => card_image_le)).trans (by simp)
  have hbr : (bad.card : ℝ) ≤ δ * T := by
    have hr : (bad.card : ℝ) ≤ ((k+1 : ℕ) : ℝ) * E.card := by exact_mod_cast hbad
    refine hr.trans ((mul_le_mul_of_nonneg_left hE (by positivity)).trans ?_)
    rw [Nat.cast_mul]
    unfold ε
    exact le_of_eq (by field_simp)
  let test := fun t i : ℕ => ∀ p : ℕ, p.Prime → M * T < p ^ D →
    p ∣ M * (t + 1) - 1 - i →
    ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p)
  let A := (range T).filter fun t => ∀ i < k+1, test t i
  have ha : c ^ (k+1) * T ≤ (A.card : ℝ) :=
    iterate_bound test T k c hc (ht T (by omega)) _ le_rfl
  refine ⟨A \ bad, sdiff_subset.trans (filter_subset _ _), ?_, ?_⟩
  · have hn : A.card ≤ (A \ bad).card + bad.card := by
      have := card_sdiff_add_card_inter A bad
      have := card_le_card (inter_subset_right (s₁ := A) (s₂ := bad))
      omega
    have hr : (A.card : ℝ) ≤ ((A \ bad).card : ℝ) + bad.card := by exact_mod_cast hn
    unfold δ at *
    linarith
  intro t ht' i hi p hp _ hdvd
  obtain ⟨ha',hb'⟩ := mem_sdiff.mp ht'
  obtain ⟨ht',hpass⟩ := mem_filter.mp ha'
  have hlt := mem_range.mp ht'
  have hh : ∃ r : ℕ, p ≤ 2 * ((((M * (t+1) - 1 - i) / p) / p ^ r) % p) := by
    rcases le_or_gt (p ^ D) (M*T) with h | h
    · apply good _ (le_trans (Nat.sub_le _ _) ((Nat.sub_le _ _).trans
        (Nat.mul_le_mul_left M hlt))) _ p hp h hdvd
      intro he
      apply hb'
      refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_image.mpr ⟨_,he,?_⟩⟩
      have hmt : M ≤ M * (t+1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      rw [show M * (t+1) - 1 - i + i + 1 = M * (t+1) by omega,
        Nat.mul_div_cancel_left _ hm0, Nat.add_sub_cancel]
    · exact hpass i (by omega) p hp h hdvd
  exact ⟨(square_bound hh).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)), fun _ => hh⟩

end OMA.R_Erdos396_erdos_396_R13_H2_R1_H2_R1
