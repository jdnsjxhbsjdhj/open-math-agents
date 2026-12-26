import OMAReductions.R_oeis_a372975_R1_H2_R1

/-! A372975. For a prime output p following 2p, consider the p even numbers
2,4,...,2p. An even candidate smaller than 2p can escape the first greedy
choice only by having the same number of distinct prime factors as the
two-back term. If it is also smaller than p, it cannot escape the next
choice: the forbidden factor count has changed. Thus every missing even
belongs to an explicit arithmetic set. Previously seen odd values compensate
for these exceptions. The 2p pattern was observed by Scott R. Shannon (OEIS);
the two-step counting argument extends the parent reduction's pure-power case. -/

namespace OMA.R_oeis_a372975_R1_H2_R1_H1_R1
open OMA.S_oeis_a372975
open OMA.R_oeis_a372975_R1_H2_R1

/-- Local eligibility of 2p just before the predecessor of a late prime p
is chosen, in the mixed two-back case. -/
def H1 : Prop :=
  ∀ k : ℕ, 3000 < k+4 → ((terms k).headD 0).primeFactors.card ≠ 1 →
    let p := next (terms (k+1))
    p.Prime → 2 ∣ (terms k).headD 0 ∧ 2*p ∉ terms k ∧ ((terms k).headD 0).primeFactors.card ≠ 2

/-- At a late 2p,p transition with mixed two-back term, at least as many
odd values have appeared as there are possible holes among 2,4,...,2p. -/
def H2 : Prop :=
  ∀ k : ℕ, 3000 < k+4 → ((terms k).headD 0).primeFactors.card ≠ 1 →
    let p := next (terms (k+1))
    p.Prime → next (terms k) = 2*p →
    (((Finset.Ico 1 p).filter (fun j => p ≤ 2*j ∧ (2*j).primeFactors.card = ((terms k).headD 0).primeFactors.card))).card ≤
      ((terms (k+1)).toFinset.filter (fun x => ¬ 2 ∣ x)).card

private theorem two_mem (k : ℕ) : 2 ∈ terms k := by
  induction k with
  | zero => decide
  | succ k ih => exact List.mem_cons_of_mem _ ih

theorem predecessor_eq_twice (k p : ℕ) (hp : p.Prime)
    (out : next (terms (k+1))=p) (heven : 2 ∣ (terms k).headD 0)
    (fresh : 2*p ∉ terms k) (hw : ((terms k).headD 0).primeFactors.card ≠ 2) :
    next (terms k) = 2*p := by
  have hne : p ≠ 2 := by
    intro he
    exact (novel (k+1)).2.1 (by rw [out,he]; exact two_mem _)
  have size : (2*p).primeFactors.card = 2 := by
    rw [Nat.primeFactors_mul (by decide) hp.ne_zero,Nat.prime_two.primeFactors,hp.primeFactors]
    simp [Finset.singleton_union, Ne.symm hne]
  have upper := eligible_prime_factor Nat.prime_two (Nat.mul_pos (by decide : 0 < 2) hp.pos)
    fresh heven (dvd_mul_right 2 p) (by rw [size]; exact Ne.symm hw)
  exact le_antisymm upper (prime_predecessor (k+1) hp out).2

theorem even_used (k p j : ℕ) (hp : 0 < j) (hjp : j ≤ p)
    (heven : 2 ∣ (terms k).headD 0)
    (prev : next (terms k) = 2*p) (out : next (terms (k+1))=p)
    (hj : j ∉ ((Finset.Ico 1 p).filter (fun j => p ≤ 2*j ∧ (2*j).primeFactors.card = ((terms k).headD 0).primeFactors.card))) :
    2*j ∈ terms (k+1) := by
  by_cases eq : j=p
  · subst j
    exact List.mem_cons.mpr (Or.inl prev.symm)
  by_contra miss
  have old : 2*j ∉ terms k := fun h => miss (List.mem_cons_of_mem _ h)
  have hpos : 0 < 2*j := by omega
  have same : (2*j).primeFactors.card = ((terms k).headD 0).primeFactors.card := by
    by_contra diff
    have bound := eligible_prime_factor Nat.prime_two hpos old heven (dvd_mul_right _ _) diff
    omega
  have small : 2*j < p := by
    by_contra! large
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp, by omega⟩,large,same⟩)
  have head : (terms (k+1)).headD 0 = next (terms k) := rfl
  have different : (2*j).primeFactors.card ≠ ((terms (k+1)).headD 0).primeFactors.card := by
    rw [head,same]
    exact Ne.symm (novel k).2.2.2
  have head_even : 2 ∣ (terms (k+1)).headD 0 := by rw [head,prev]; exact dvd_mul_right _ _
  have bound := eligible_prime_factor Nat.prime_two hpos miss head_even (dvd_mul_right _ _) different
  omega

theorem main : H1 → H2 → OMA.R_oeis_a372975_R1_H2_R1.H1 := by
  intro localRule countRule k late mixed hp
  let p := next (terms (k+1))
  obtain ⟨heven,fresh,hw⟩ := localRule k late mixed hp
  have prev := predecessor_eq_twice k p hp rfl heven fresh hw
  have surplus := countRule k late mixed hp prev
  let H := (terms (k+1)).toFinset
  let missing := ((Finset.Ico 1 p).filter (fun j => p ≤ 2*j ∧ (2*j).primeFactors.card = ((terms k).headD 0).primeFactors.card))
  let good := Finset.Icc 1 p \ missing
  let evens := good.image (fun j => 2*j)
  let odds := H.filter (fun x => ¬ 2 ∣ x)
  have inside : evens ∪ odds ⊆ H := by
    intro m hm
    rcases Finset.mem_union.mp hm with h|h
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨range,allowed⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp range
      exact List.mem_toFinset.mpr (even_used k p j lo hi heven prev rfl allowed)
    · exact (Finset.mem_filter.mp h).1
  have disj : Disjoint evens odds := by
    apply Finset.disjoint_left.mpr
    intro x hx ho
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp ho).2 (dvd_mul_right _ _)
  have hc := Finset.card_le_card inside
  rw [Finset.card_union_of_disjoint disj] at hc
  have ce : evens.card = good.card := Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega)
  have within : missing ⊆ Finset.Icc 1 p := by
    intro j hj
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_Icc.mpr ⟨a,b.le⟩
  have cg : good.card = (Finset.Icc 1 p).card - missing.card := Finset.card_sdiff_of_subset within
  have small := Finset.card_le_card within
  have full : (Finset.Icc 1 p).card = p := by simp
  have hlen : H.card = k+3 := by
    rw [show H=(terms (k+1)).toFinset from rfl, List.toFinset_card_of_nodup (history_good _).1, length_terms]
  change missing.card ≤ odds.card at surplus
  rw [prev]
  omega

end OMA.R_oeis_a372975_R1_H2_R1_H1_R1
