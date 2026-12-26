import OMAReductions.R_Erdos52_erdos_52_R2_H2_R1

namespace OMA.R_Erdos52_erdos_52_R2_H2_R1_H2_R1

open Finset
open scoped Pointwise

/-- Peeling a thin fibre saves at least its cost in the label budget. -/
def H1 : Prop := ∀ (E : Finset (ℤ × ℤ)) (f g : ℤ × ℤ → ℤ) (b t : ℕ),
    b + t * ((E.image f).card + (E.image g).card) < E.card →
    ∀ p ∈ E, (E.filter fun q => f q = f p).card ≤ t →
    ∃ F ⊂ E, b + t * ((F.image f).card + (F.image g).card) < F.card

/-- Open local incidence problem. In any relation of density above one half,
some edge has a sum or a product with few representations within the relation. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, 1 ≤ C ∧
    ∀ (A : Finset ℤ) (E : Finset (ℤ × ℤ)), 2 ≤ A.card → E ⊆ A ×ˢ A →
    A.card ^ 2 < 2 * E.card → ∃ p ∈ E,
      (E.filter fun q => q.1 + q.2 = p.1 + p.2).card ^ k ≤ C ^ k * A.card ∨
      (E.filter fun q => q.1 * q.2 = p.1 * p.2).card ^ k ≤ C ^ k * A.card

theorem peel : H1 := by
  intro E f g b t h p hp ht
  let F := E.filter fun q => ¬ f q = f p
  have sub : F ⊆ E := filter_subset _ _
  have hs : F.image f ⊂ E.image f := by
    refine ⟨image_mono f sub, fun he => ?_⟩
    obtain ⟨q, hq, eq⟩ := mem_image.mp (he (mem_image_of_mem f hp))
    exact (mem_filter.mp hq).2 eq
  have cost := Nat.mul_le_mul_left t (show
      (F.image f).card + (F.image g).card + 1 ≤ (E.image f).card + (E.image g).card by
    have := card_lt_card hs
    have := card_le_card (image_mono (f := g) sub)
    omega)
  rw [Nat.mul_add, Nat.mul_one] at cost
  have count : (E.filter fun q => f q = f p).card + F.card = E.card :=
    card_filter_add_card_filter_not _
  exact ⟨F, ⟨sub, fun he => (mem_filter.mp (he hp)).2 rfl⟩, by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R2_H2_R1.H2 := by
  classical
  intro step localBound k hk
  obtain ⟨C, hC, thin⟩ := localBound k hk
  refine ⟨0, 8 * C, by omega, ?_⟩
  intro A hn small
  exfalso
  let n := A.card
  let m := max (A + A).card (A * A).card
  have hn' : 2 ≤ n := hn
  have root : ∃ r : ℕ, n ≤ r ^ k := ⟨n, Nat.le_self_pow (by omega) _⟩
  let r := Nat.find root
  have hr : n ≤ r ^ k := Nat.find_spec root
  have hr1 : 1 < r := by
    by_contra! h
    have := Nat.pow_le_pow_left h k
    rw [one_pow] at this
    omega
  have prev : (r - 1) ^ k < n := Nat.lt_of_not_ge (Nat.find_min root (show r - 1 < r by omega))
  let t := C * r
  have size : 4 * t * m < n ^ 2 := by
    apply lt_of_pow_lt_pow_left₀ k (Nat.zero_le _)
    calc
      (4 * t * m) ^ k ≤ (4 * (C * (2 * (r - 1))) * m) ^ k :=
        Nat.pow_le_pow_left (by unfold t; gcongr; omega) _
      _ = (8 * C * m) ^ k * (r - 1) ^ k := by rw [← mul_pow]; ring
      _ < n ^ (2*k-2) * n ^ 2 := Nat.mul_lt_mul_of_lt_of_lt
        small (prev.trans_le (by nlinarith))
      _ = (n ^ 2) ^ k := by rw [← pow_add, ← pow_mul, show 2*k-2+2 = 2*k by omega]
  let f (p : ℤ × ℤ) := p.1 + p.2
  let g (p : ℤ × ℤ) := p.1 * p.2
  let b := n ^ 2 / 2
  let U := A ×ˢ A
  have hf : (U.image f).card ≤ m := by
    refine le_trans (card_le_card ?_) (le_max_left _ _)
    rintro _ hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2
  have hg : (U.image g).card ≤ m := by
    refine le_trans (card_le_card ?_) (le_max_right _ _)
    rintro _ hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact mul_mem_mul (mem_product.mp hp).1 (mem_product.mp hp).2
  let P (E : Finset (ℤ × ℤ)) := b + t * ((E.image f).card + (E.image g).card) < E.card
  have start : P U := by
    have cost := Nat.mul_le_mul_left t (Nat.add_le_add hf hg)
    have eq : 4 * t * m = 2 * (t * (m + m)) := by ring
    unfold P b
    rw [show U.card = n ^ 2 by simp [U,n,sq]]
    omega
  obtain ⟨E, he, minimal⟩ := exists_min_image (U.powerset.filter P) Finset.card
    ⟨U, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), start⟩⟩
  obtain ⟨sub, budget⟩ := mem_filter.mp he
  have sub' := mem_powerset.mp sub
  have dense : n ^ 2 < 2 * E.card := by unfold P b at budget; omega
  obtain ⟨p,hp,hp'⟩ := thin A E hn sub' dense
  have bound (x : ℕ) (hx : x ^ k ≤ C ^ k * A.card) : x ≤ t := by
    by_contra! h
    have hpow := Nat.pow_lt_pow_left h (show k ≠ 0 by omega)
    unfold t at hpow
    rw [mul_pow] at hpow
    exact (not_lt_of_ge (hx.trans (Nat.mul_le_mul_left _ hr))) hpow
  have smaller : ∃ F ⊂ E, P F := by
    rcases hp' with h | h
    · exact step E f g b t budget p hp (bound _ h)
    · unfold P at budget
      rw [add_comm (E.image f).card] at budget
      obtain ⟨F,hF,hcost⟩ := step E g f b t budget p hp (bound _ h)
      exact ⟨F,hF,by unfold P; rwa [add_comm (F.image f).card]⟩
  obtain ⟨F,hF,hcost⟩ := smaller
  exact (not_lt_of_ge (minimal F (mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans hF.1 sub'), hcost⟩))) (card_lt_card hF)

end OMA.R_Erdos52_erdos_52_R2_H2_R1_H2_R1
