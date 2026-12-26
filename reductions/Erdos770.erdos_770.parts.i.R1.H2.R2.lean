import OMAReductions.R_Erdos770_erdos_770_parts_i_R1

namespace OMA.R_Erdos770_erdos_770_parts_i_R1_H2_R2

open Finset
open scoped Classical

private lemma transfer (k a b x y u v M N : ℕ)
    (ha : a ≤ x + u) (hb : y ≤ b + v)
    (hu : 3 * k * u ≤ M) (hv : 3 * k * v ≤ N)
    (h : 3 * k * x * N ≤ 3 * k * y * M + M * N) :
    k * a * N ≤ k * b * M + M * N := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
  linear_combination (3 * k * N) * ha + (3 * k * M) * hb + N * hu + M * hv + h

-- Finite prime tests are periodic by Fermat's little theorem.
def H1 : Prop :=
  ∀ p A B : ℕ, 3 ≤ p →
    let hit := fun m L n : ℕ => ∃ q : ℕ, q.Prime ∧ m < q ∧ q ≤ L ∧
      ∀ i : ℕ, 2 ≤ i → i ≤ m → i ^ n % q = 1
    let c := fun N : ℕ => ((range N).filter fun n =>
      1 ≤ n ∧ ¬ hit p A n ∧ (p = 3 ∨ hit (p - 1) B n)).card
    ∀ k : ℕ, 1 ≤ k → ∃ T : ℕ, ∀ M N : ℕ, T ≤ M → T ≤ N →
      k * c M * N ≤ k * c N * M + M * N

-- Only count exponents whose least witnessing prime escapes the cutoff.
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 1 ≤ k → ∃ L T : ℕ, ∀ N : ℕ, T ≤ N →
    let test := fun n q : ℕ => q.Prime ∧ m < q ∧
      ∀ i : ℕ, 2 ≤ i → i ≤ m → i ^ n % q = 1
    k * ((range N).filter fun n => 1 ≤ n ∧ (∃ q, test n q) ∧
      ¬ ∃ q, test n q ∧ q ≤ L).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_parts_i_R1.H2 := by
  intro hf ht p _ hp k hk
  let test := fun m n q : ℕ => q.Prime ∧ m < q ∧
    ∀ i : ℕ, 2 ≤ i → i ≤ m → i ^ n % q = 1
  let err := fun m L N : ℕ => (range N).filter fun n =>
    1 ≤ n ∧ (∃ q, test m n q) ∧ ¬ ∃ q, test m n q ∧ q ≤ L
  let hit := fun m L n : ℕ => ∃ q : ℕ, q.Prime ∧ m < q ∧ q ≤ L ∧
    ∀ i : ℕ, 2 ≤ i → i ≤ m → i ^ n % q = 1
  obtain ⟨A, S, hA⟩ := ht p hp (3*k) (by omega)
  have prev : ∃ B T : ℕ, ∀ N : ℕ, T ≤ N →
      3*k * (err (max 3 (p-1)) B N).card ≤ N := by
    exact ht (max 3 (p-1)) (by omega) (3*k) (by omega)
  obtain ⟨B,T,hB⟩ := prev
  obtain ⟨U,hU⟩ := hf p A B hp (3*k) (by omega)
  let f := fun N : ℕ => (range N).filter fun n =>
    1 ≤ n ∧ ¬ hit p A n ∧ (p = 3 ∨ hit (p-1) B n)
  let g := fun N : ℕ => (range N).filter fun n => 1 ≤ n ∧
    (∀ q : ℕ, q.Prime → p < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ i ^ n % q ≠ 1) ∧
    (p = 3 ∨ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ ∀ i : ℕ, 2 ≤ i → i ≤ p - 1 → i ^ n % q = 1)
  have left (N : ℕ) : (g N).card ≤ (f N).card + (err (max 3 (p-1)) B N).card := by
    apply le_trans (card_le_card _) (card_union_le _ _)
    intro n hn
    obtain ⟨hr,hn,hno,hw⟩ := mem_filter.mp hn
    apply mem_union.mpr
    have hna : ¬ hit p A n := by
      rintro ⟨q,hq,hpq,_,hall⟩
      obtain ⟨i,hi,hi',hne⟩ := hno q hq hpq
      exact hne (hall i hi hi')
    by_cases e : p = 3 ∨ hit (p-1) B n
    · exact Or.inl (mem_filter.mpr ⟨hr,hn,hna,e⟩)
    obtain ⟨q,hq,hpq,hall⟩ := hw.resolve_left (fun h => e (.inl h))
    have ne : p ≠ 3 := fun h => e (.inl h)
    rw [max_eq_right (show 3 ≤ p-1 by omega)]
    right
    refine mem_filter.mpr ⟨hr,hn,⟨q,hq,by omega,hall⟩,?_⟩
    rintro ⟨r,⟨hr',hpr,hall'⟩,hle⟩
    exact e (.inr ⟨r,hr',hpr,hle,hall'⟩)
  have right (N : ℕ) : (f N).card ≤ (g N).card + (err p A N).card := by
    apply le_trans (card_le_card _) (card_union_le _ _)
    intro n hn
    obtain ⟨hr,hn,hno,hw⟩ := mem_filter.mp hn
    apply mem_union.mpr
    by_cases e : ∃ q, test p n q
    · right
      refine mem_filter.mpr ⟨hr,hn,e,?_⟩
      rintro ⟨q,⟨hq,hpq,hall⟩,hle⟩
      exact hno ⟨q,hq,hpq,hle,hall⟩
    left
    refine mem_filter.mpr ⟨hr,hn,?_,?_⟩
    · intro q hq hpq
      by_contra! h
      exact e ⟨q,hq,hpq,h⟩
    · rcases hw with h | ⟨q,hq,hpq,_,hall⟩
      · exact .inl h
      exact .inr ⟨q,hq,by omega,hall⟩
  refine ⟨S+T+U, fun M N hm hn => ?_⟩
  have bound (X Y : ℕ) (hx : S+T+U ≤ X) (hy : S+T+U ≤ Y) :
      k * (g X).card * Y ≤ k * (g Y).card * X + X * Y :=
    transfer k _ _ _ _ _ _ X Y (left X) (right Y)
      (hB X (by omega)) (hA Y (by omega)) (hU X Y (by omega) (by omega))
  exact ⟨bound M N hm hn, by rw [Nat.mul_comm M N]; exact bound N M hn hm⟩

end OMA.R_Erdos770_erdos_770_parts_i_R1_H2_R2
