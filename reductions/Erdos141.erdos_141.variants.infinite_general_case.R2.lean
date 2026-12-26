import FormalConjectures.ErdosProblems.«141»

-- Reduction Erdos141.erdos_141.variants.infinite_general_case.R2
-- Credit: @PythonProgrammer77

/-! The classical construction of Schinzel and Sierpiński separates the
elementary congruence covering from a prime-tuples hypothesis. The four
progression-count lemmas below are due to @shakayami, upstream PR 155470,
commit 2ccb14ccfcf61ead30f7bfcabbf2d6c73a2b4b86. -/

namespace OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R2

private theorem count_next (q r : ℕ) (hq : q.Prime) (hqr : q < r)
    (hno : ∀ m, q < m → m < r → ¬ m.Prime) :
    Nat.count Nat.Prime r = Nat.count Nat.Prime q + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, r = q + 1 + t := ⟨r - q - 1, by omega⟩
  induction t with
  | zero => rw [add_zero, Nat.count_succ, if_pos hq]
  | succ t ih =>
    rw [← add_assoc, Nat.count_succ, if_neg (hno _ (by omega) (by omega)), add_zero]
    exact ih (by omega) (fun m h1 h2 => hno m h1 (by omega))

private theorem nth_eq (p D K : ℕ) (hD : 0 < D) (hp : ∀ i < K, (p + i * D).Prime)
    (hgap : ∀ i < K - 1, ∀ r, p + i * D < r → r < p + (i + 1) * D → ¬ r.Prime) :
    ∀ i < K, Nat.nth Nat.Prime (Nat.count Nat.Prime p + i) = p + i * D := by
  intro i
  induction i with
  | zero =>
    intro h0
    have h := hp 0 h0
    simp only [zero_mul, add_zero] at h ⊢
    exact Nat.nth_count h
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have hq := hp i (by omega)
    have hr := hp (i + 1) hi
    have hc : Nat.count Nat.Prime (p + i * D) = Nat.count Nat.Prime p + i := by
      rw [← h1, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    have hlt : p + i * D < p + (i + 1) * D := by nlinarith
    have hn := count_next _ _ hq hlt (hgap i (by omega))
    rw [hc] at hn
    rw [← add_assoc, ← hn, Nat.nth_count hr]

private theorem isProg (p D K : ℕ) (hD : 0 < D) (hp : ∀ i < K, (p + i * D).Prime)
    (hgap : ∀ i < K - 1, ∀ r, p + i * D < r → r < p + (i + 1) * D → ¬ r.Prime) :
    Erdos141.Set.IsAPAndPrimeProgressionOfLength ((fun i : ℕ => p + i * D) '' Set.Iio K) K := by
  have hinj : Function.Injective (fun i : ℕ => p + i * D) := by
    intro i j hij
    simp only at hij
    have hmul : i * D = j * D := by omega
    exact Nat.eq_of_mul_eq_mul_right hD hmul
  have hcard : ENat.card ((fun i : ℕ => p + i * D) '' Set.Iio K) = (K : ℕ∞) := by
    show Set.encard ((fun i : ℕ => p + i * D) '' Set.Iio K) = (K : ℕ∞)
    rw [hinj.encard_image, ← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_range]
  refine ⟨⟨p, D, hcard, ?_⟩, ⟨Nat.count Nat.Prime p, hcard, ?_⟩⟩
  · ext x
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_ofPred_eq, smul_eq_mul, Nat.cast_lt,
      exists_prop]
  · ext x
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_ofPred_eq, Nat.cast_lt, exists_prop]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, nth_eq p D K hD hp hgap i hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, (nth_eq p D K hD hp hgap i hi).symm⟩

private theorem infinite (K : ℕ) (hK : 0 < K)
    (h : ∀ N : ℕ, ∃ p D : ℕ, N ≤ p ∧ 0 < D ∧ (∀ i < K, (p + i * D).Prime) ∧
      ∀ i < K - 1, ∀ r, p + i * D < r → r < p + (i + 1) * D → ¬ r.Prime) :
    (Erdos141.consecutivePrimeArithmeticProgressions K).Infinite := by
  apply Set.Infinite.of_image sInf
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, D, hNp, hD, hp, hgap⟩ := h (N + 1)
  refine ⟨p, ⟨_, isProg p D K hD hp hgap, ?_⟩, by omega⟩
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨0, hK, by simp⟩
  · rintro x ⟨i, -, rfl⟩
    exact Nat.le_add_right _ _


/-- Construct locally admissible linear forms, with every intervening
integer composite at every sufficiently large parameter. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k →
  let D := ∏ q ∈ (Finset.Icc 1 k).filter Nat.Prime, q
  ∃ M R : ℕ, 0 < M ∧
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < k, ¬ q ∣ M*t+R+i*D) ∧
    ∀ t : ℕ, 2 ≤ t → ∀ i < k-1, ∀ n : ℕ,
      M*t+R+i*D < n → n < M*t+R+(i+1)*D → ¬ n.Prime

/-- Restricted prime-tuples assertion for admissible systems of k
linear forms having the primorial spacing. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k →
  let D := ∏ q ∈ (Finset.Icc 1 k).filter Nat.Prime, q
  ∀ M R : ℕ, 0 < M →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < k, ¬ q ∣ M*t+R+i*D) →
    ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ ∀ i < k, (M*t+R+i*D).Prime

theorem main : H1 → H2 → type_of% @Erdos141.erdos_141.variants.infinite_general_case := by
  intro cover tuples k hk
  let D := ∏ q ∈ (Finset.Icc 1 k).filter Nat.Prime, q
  have hd : 0 < D := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  obtain ⟨M, R, hM, hlocal, hnoprime⟩ := cover k hk
  refine infinite k (by omega) fun N => ?_
  obtain ⟨t, ht, hp⟩ := tuples k hk M R hM hlocal (max N 2)
  have hNt : N ≤ t := le_trans (le_max_left _ _) ht
  have h2t : 2 ≤ t := le_trans (le_max_right _ _) ht
  have htMt : t ≤ M*t := Nat.le_mul_of_pos_left t hM
  exact ⟨M*t+R, D, by omega, hd, hp, hnoprime t h2t⟩

end OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R2
