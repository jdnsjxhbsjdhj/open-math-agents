import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1

namespace OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1_H2_R1

open Finset Filter

def H1 : Prop :=
  let valP (b : ℕ × ℕ) := ∑ i ∈ Icc (b.2+1) (b.2+b.1), Nat.nth Nat.Prime i
  ∀ m : ℕ, 0 < m → StrictMono fun a : ℕ => valP (m,a)

/-- Each pair of boxes has at most C times the random-scale number of
equal sums of different lengths, on a common unbounded sequence of scales. -/
def H2 : Prop :=
  let box (k j : ℕ) : Finset (ℕ × ℕ) :=
  Ico (2^j) (2^(j+1)) ×ˢ range (2^(2*k-j))
  let valP (b : ℕ × ℕ) := ∑ i ∈ Icc (b.2+1) (b.2+b.1), Nat.nth Nat.Prime i
  let hits (k j l : ℕ) :=
    ((box k j) ×ˢ (box k l)).filter fun p =>
      p.1.1 ≠ p.2.1 ∧ valP p.1 = valP p.2
  ∃ C : ℕ, ∃ᶠ k : ℕ in atTop,
  ∀ j ∈ range k, ∀ l ∈ range k, k * (hits k j l).card ≤ C * 2^(2*k)

theorem fixed_length : H1 := by
  unfold H1
  intro valP m hm a b hab
  have hp := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  unfold valP
  dsimp only
  induction m with
  | zero => omega
  | succ m ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc b m,
      sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
    apply Nat.add_lt_add_of_le_of_lt _ (hp (by omega))
    cases m with
    | zero => simp
    | succ m => exact (ih (by omega)).le

theorem main : H1 → H2 →
    OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1.H2 := by
  intro mono
  let box (k j : ℕ) : Finset (ℕ × ℕ) :=
  Ico (2^j) (2^(j+1)) ×ˢ range (2^(2*k-j))
  let sample (k : ℕ) := (range k).biUnion (box k)
  let valP (b : ℕ × ℕ) := ∑ i ∈ Icc (b.2+1) (b.2+b.1), Nat.nth Nat.Prime i
  let hits (k j l : ℕ) :=
    ((box k j) ×ˢ (box k l)).filter fun p =>
      p.1.1 ≠ p.2.1 ∧ valP p.1 = valP p.2
  intro hyp
  obtain ⟨C,hC⟩ := hyp
  refine ⟨2*C+1,by omega,?_⟩
  rw [frequently_atTop] at hC ⊢
  intro n
  obtain ⟨k,hk,h⟩ := hC (n+1)
  refine ⟨k,by omega,?_⟩
  let pairs (k : ℕ) :=
    ((sample k) ×ˢ (sample k)).filter fun p =>
      p.1.1 ≠ p.2.1 ∧ valP p.1 = valP p.2

  have total : (pairs k).card ≤ C * (sample k).card := by
    have sub : pairs k ⊆ (range k).biUnion (fun j => (range k).biUnion (hits k j)) := by
      intro p hp
      obtain ⟨hm,he⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_product.mp hm
      obtain ⟨j,hj,ha⟩ := mem_biUnion.mp ha
      obtain ⟨l,hl,hb⟩ := mem_biUnion.mp hb
      exact mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨l,hl,
        mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,he⟩⟩⟩
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _j ∈ range k, C * 2^(2*k) := by
        apply sum_le_sum
        intro j hj
        refine card_biUnion_le.trans ?_
        apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
        rw [mul_sum]
        exact (sum_le_sum (h j hj)).trans (by simp)
      _ = _ := by
        have hs : (sample k).card = k * 2^(2*k) :=
          OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1.blocks_card k
        rw [hs]
        simp [mul_left_comm]

  let D := sample k
  let F (b : ℕ × ℕ) := D.filter fun c => valP c = valP b
  let A := D.filter fun b => 2*C+1 < (F b).card
  change 2 * A.card ≤ D.card
  let G (b : ℕ × ℕ) := (pairs k).filter fun p => p.1 = b
  have lower (b : ℕ × ℕ) (hb : b ∈ A) : 2*C+1 ≤ (G b).card := by
    obtain ⟨hd,hf⟩ := mem_filter.mp hb
    have pos : 0 < b.1 := by
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hd
      exact lt_of_lt_of_le (by positivity) (mem_Ico.mp (mem_product.mp hj).1).1
    have he : b ∈ F b := mem_filter.mpr ⟨hd,rfl⟩
    have le : ((F b).erase b).card ≤ (G b).card := by
      apply card_le_card_of_injOn (fun c => (b,c))
      · intro c hc
        obtain ⟨hne,hc⟩ := mem_erase.mp hc
        obtain ⟨hdc,eq⟩ := mem_filter.mp hc
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hd,hdc⟩,?_,eq.symm⟩,rfl⟩
        change b.1 ≠ c.1
        intro e
        apply hne
        apply Prod.ext e.symm
        apply (mono b.1 pos).injective
        dsimp only
        change valP (b.1,c.2) = valP b
        rw [e]
        exact eq
      · intro c _ d _ e
        exact congrArg Prod.snd e
    rw [card_erase_of_mem he] at le
    omega
  have bound : (2*C+1) * A.card ≤ C * D.card := by
    calc
      _ = ∑ _b ∈ A, (2*C+1) := by simp [mul_comm]
      _ ≤ ∑ b ∈ A, (G b).card := sum_le_sum lower
      _ ≤ ∑ b ∈ D, (G b).card := sum_le_sum_of_subset (filter_subset _ _)
      _ = (pairs k).card := by
        symm
        exact card_eq_sum_card_fiberwise (f := Prod.fst)
          (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
      _ ≤ _ := total
  by_contra! bad
  have := Nat.mul_le_mul_left C bad.le
  nlinarith

end OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1_H2_R1
