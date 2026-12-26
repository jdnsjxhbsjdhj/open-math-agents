import OMAReductions.R_Erdos1052_erdos_1052_R49

namespace OMA.R_Erdos1052_erdos_1052_R49_H3_R2

/-- List the maximal prime powers in increasing order. The second product
expands over subsets, which correspond to unitary divisors including n. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∃ l : List ℕ, l.Pairwise (· ≤ ·) ∧ l.length = n.primeFactors.card ∧
      l.prod = n ∧ (l.map Nat.succ).prod = 2 * n

/-- Uniform bound on the number of distinct prime factors in the repeated-prime case. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ p ^ 2 ∣ n ∧ q ^ 2 ∣ n) →
    n.primeFactors.card ≤ k

-- If all entries are at least x, the excess of the ratio over one
-- is at most 3^length / x.
lemma excess (x : ℕ) (l : List ℕ) (h : ∀ y ∈ l, x ≤ y) :
    x * (l.map Nat.succ).prod ≤ (x + 3 ^ l.length) * l.prod := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have hy := h y (by simp)
    have hi := ih (fun z hz => h z (by simp [hz]))
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, Nat.succ_eq_add_one]
    by_cases hx : x = 0
    · simp [hx]
    have hpow : 1 ≤ 3 ^ l.length := Nat.one_le_pow _ _ (by decide)
    calc
      _ = (y + 1) * (x * (l.map Nat.succ).prod) := by ring
      _ ≤ (y + 1) * ((x + 3 ^ l.length) * l.prod) := Nat.mul_le_mul_left _ hi
      _ = ((y + 1) * (x + 3 ^ l.length)) * l.prod := by ring
      _ ≤ ((x + 3 ^ l.length * 3) * y) * l.prod := by
        apply Nat.mul_le_mul_right
        nlinarith [Nat.mul_le_mul_left (3 ^ l.length) (show 1 ≤ y by omega)]
      _ = _ := by ring

-- Peel off the least entry. The residual ratio has integer numerator
-- and denominator, hence a discrete gap above one for nonempty lists.
lemma finite_products (k a b : ℕ) (ha : 0 < a) :
    {n : ℕ | ∃ l : List ℕ, l.Pairwise (· ≤ ·) ∧ l.length ≤ k ∧ l.prod = n ∧
      a * (l.map Nat.succ).prod = b * n}.Finite := by
  induction k generalizing a b with
  | zero =>
    apply (Set.finite_singleton 1).subset
    rintro n ⟨l, _, hl, rfl, _⟩
    have : l = [] := by simpa using hl
    simp [this]
  | succ k ih =>
    let S := fun x : ℕ => {n : ℕ | ∃ l : List ℕ, l.Pairwise (· ≤ ·) ∧ l.length ≤ k ∧
      l.prod = n ∧ a * (x + 1) * (l.map Nat.succ).prod = b * x * n}
    have hf : (⋃ x ∈ Set.Iic (a * 3 ^ (k + 1)), (fun n => x * n) '' S x).Finite :=
      (Set.finite_Iic _).biUnion fun x _ =>
        (ih (a * (x + 1)) (b * x) (by positivity)).image _
    apply (hf.insert 1).subset
    rintro n ⟨l, hs, hl, rfl, he⟩
    cases l with
    | nil => simp
    | cons x l =>
      rw [List.pairwise_cons] at hs
      have hp : l.prod ≤ (l.map Nat.succ).prod := by
        clear hs hl he
        induction l with
        | nil => simp
        | cons y l hi =>
          simp only [List.prod_cons, List.map_cons]
          exact Nat.mul_le_mul (Nat.le_succ _) hi
      have hpos : 0 < (l.map Nat.succ).prod := by
        apply List.prod_pos
        simp
      have hab : a + 1 ≤ b := by
        by_contra! h
        simp only [List.map_cons, List.prod_cons, Nat.succ_eq_add_one] at he
        have hh := Nat.mul_le_mul (show b ≤ a by omega)
          (Nat.mul_le_mul_left x hp)
        nlinarith [Nat.mul_pos ha hpos]
      have hb := excess x (x :: l) (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        · exact hs.1 y hy)
      have hn : 0 < (x :: l).prod := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h, mul_zero, List.map_cons, List.prod_cons] at he
        exact (Nat.mul_pos ha (Nat.mul_pos (Nat.succ_pos x) hpos)).ne' he
      have hx : x ≤ a * 3 ^ (k + 1) := by
        apply le_trans _ (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide : 0 < 3) hl))
        apply le_of_mul_le_mul_right _ hn
        nlinarith [Nat.mul_le_mul_left a hb, congrArg (x * ·) he,
          Nat.mul_le_mul_right (x * (x :: l).prod) hab]
      right
      refine Set.mem_iUnion₂.mpr ⟨x, hx, l.prod, ?_, rfl⟩
      refine ⟨l, hs.2, Nat.le_of_succ_le_succ hl, rfl, ?_⟩
      simpa only [List.map_cons, List.prod_cons, Nat.succ_eq_add_one, mul_assoc] using he

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R49.H3 := by
  rintro h1 ⟨k, hk⟩
  apply (finite_products k 1 2 (by decide)).subset
  rintro n ⟨hn, hr⟩
  obtain ⟨l, hs, hl, hp, he⟩ := h1 n hn
  exact ⟨l, hs, hl.le.trans (hk n hn hr), hp, by simpa using he⟩

end OMA.R_Erdos1052_erdos_1052_R49_H3_R2
