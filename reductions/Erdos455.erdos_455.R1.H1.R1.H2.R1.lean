import OMAReductions.R_Erdos455_erdos_455_R1_H1_R1

/-! Reduce dyadic sparsity to packing and fixed second differences. -/
open Filter
namespace OMA.R_Erdos455_erdos_455_R1_H1_R1_H2_R1

/- Elementary packing: intervals of length 4m starting at the selected
   points are disjoint and fit inside a block enlarged by 4m. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in atTop,
    ∀ S : Set ℕ, S ⊆ Set.Ico (2^k) (2^(k+1)) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → x + 4*m ≤ y) →
      (2*m) * S.ncard ≤ 2^k

/- Only triples with a single prescribed second difference a are counted.
   The threshold in k may depend arbitrarily on a. -/
def H2 : Prop :=
  ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n+2) - q (n+1) ≥ q (n+1) - q n) →
    ∀ a m : ℕ, 0 < m → ∀ᶠ k : ℕ in atTop,
      m * {v : ℕ | v ∈ Set.Ico (2^k) (2^(k+1)) ∧ ¬ 3 ∣ v ∧
        ∃ n, q (n+1) - q n = v ∧ q (n+2) - q (n+1) - (q (n+1) - q n) = a}.ncard ≤ 2^k

lemma combine (A B C : Set ℕ) (hB : B.Finite) (hC : C.Finite)
    (h : A ⊆ B ∪ C) (m D : ℕ)
    (hb : 2*m * B.ncard ≤ D) (hc : 2*m * C.ncard ≤ D) :
    m * A.ncard ≤ D := by
  have hu := (Set.ncard_le_ncard h (hB.union hC)).trans (Set.ncard_union_le B C)
  have hm := Nat.mul_le_mul_left m hu
  rw [Nat.mul_add] at hm
  rw [Nat.mul_assoc] at hb hc
  omega

set_option maxHeartbeats 250000 in
theorem main : H1 → H2 → OMA.R_Erdos455_erdos_455_R1_H1_R1.H2 := by
  let gap (q : ℕ → ℕ) (n : ℕ) := q (n+1) - q n

  let block (q : ℕ → ℕ) (k : ℕ) (P : ℕ → Prop) : Set ℕ :=
    {v | v ∈ Set.Ico (2^k) (2^(k+1)) ∧ ¬ 3 ∣ v ∧
    ∃ n, gap q n = v ∧ P (gap q (n+1) - gap q n)}

  have fin (q : ℕ → ℕ) (k : ℕ) (P : ℕ → Prop) :
      (block q k P).Finite :=
    (Set.finite_Ico _ _).subset fun _ h => h.1

  intro pack fixed q hq hp m hm
  have mono : Monotone (gap q) := monotone_nat_of_le_succ fun n => (hp n).2
  have small : ∀ b r : ℕ, 0 < r → ∀ᶠ k : ℕ in atTop,
      r * (block q k (fun t => t ≤ b)).ncard ≤ 2^k := by
    intro b
    induction b with
    | zero =>
      intro r hr
      simpa only [block, gap, Nat.le_zero] using fixed q hq hp 0 r hr
    | succ b ih =>
      intro r hr
      filter_upwards [ih (2*r) (by omega), fixed q hq hp (b+1) (2*r) (by omega)]
        with k h₁ h₂
      refine combine _ _ _ (fin q k (fun t => t ≤ b)) (fin q k (fun t => t = b+1)) ?_ r _ h₁ h₂
      rintro v ⟨hv, hd, n, hn, ht⟩
      rcases Nat.lt_or_eq_of_le ht with hl | he
      · exact Or.inl ⟨hv, hd, n, hn, Nat.le_of_lt_succ hl⟩
      · exact Or.inr ⟨hv, hd, n, hn, he⟩
  filter_upwards [pack m hm, small (4*m) (2*m) (by omega)] with k hk hs
  have large := hk (block q k (fun t => 4*m < t)) (fun _ h => h.1)
  have sep : ∀ x ∈ block q k (fun t => 4*m < t),
      ∀ y ∈ block q k (fun t => 4*m < t), x < y → x + 4*m ≤ y := by
    rintro x ⟨_, _, i, rfl, hi⟩ y ⟨_, _, j, rfl, _⟩ hxy
    have hij : i < j := lt_of_not_ge fun h => hxy.not_ge (mono h)
    have := mono (show i+1 ≤ j from hij)
    omega
  refine combine _ _ _ (fin q k (fun t => t ≤ 4*m)) (fin q k (fun t => 4*m < t)) ?_ m _ hs (large sep)
  rintro v ⟨hv, hd, n, hn⟩
  rcases le_or_gt (gap q (n+1) - gap q n) (4*m) with h | h
  · exact Or.inl ⟨hv, hd, n, hn, h⟩
  · exact Or.inr ⟨hv, hd, n, hn, h⟩

end OMA.R_Erdos455_erdos_455_R1_H1_R1_H2_R1
