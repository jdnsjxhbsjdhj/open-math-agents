import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1

namespace OMA.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1_H2_R1

/-- Sparse loopless graphs have linear independence number.
Sampling vertices with probability 1/(2C) and deleting one endpoint per
surviving edge gives the factor 4C. -/
def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ (V : Finset ℕ) (E : Finset (ℕ × ℕ)),
    (∀ p ∈ E, p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2) →
    E.card ≤ C * V.card →
    ∃ A : Finset ℕ, A ⊆ V ∧ (∀ x ∈ A, ∀ y ∈ A, (x,y) ∉ E) ∧
      V.card ≤ 4 * C * A.card

/-- On a dense set the number of distinct cube sums falls short of
the number of unordered pairs (including doubles) by at most a linear term.
There is no bound on individual multiplicities. -/
def H2 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ,
    ∃ V : Finset ℕ, V ⊆ Finset.Icc 1 (2 ^ m) ∧ 2 ^ m ≤ C * V.card ∧
      let P := (V ×ˢ V).filter (fun p => p.1 ≤ p.2)
      P.card ≤ (P.image (fun p => p.1 ^ 3 + p.2 ^ 3)).card + C * V.card

theorem main : H1 → H2 → OMA.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1.H2 := by
  intro sparse count
  obtain ⟨C, hC, h⟩ := count
  refine ⟨C * (4 * C), by exact Nat.mul_pos hC (Nat.mul_pos (by decide) hC), ?_⟩
  intro m
  obtain ⟨V, hV, size, bound⟩ := h m
  let P := (V ×ˢ V).filter (fun p => p.1 ≤ p.2)
  let f : ℕ × ℕ → ℕ := fun p => p.1 ^ 3 + p.2 ^ 3
  let S := P.image f
  change P.card ≤ S.card + C * V.card at bound
  have rep : ∀ s : ℕ, ∃ p : ℕ × ℕ, s ∈ S →
      p ∈ P ∧ f p = s ∧ (∀ x ∈ V, f (x,x) = s → p = (x,x)) := by
    intro s
    by_cases hd : ∃ x ∈ V, f (x,x) = s
    · obtain ⟨x, hx, he⟩ := hd
      refine ⟨(x,x), fun _ => ⟨by simp [P, hx], he, ?_⟩⟩
      intro y _ hy
      change x ^ 3 + x ^ 3 = s at he
      change y ^ 3 + y ^ 3 = s at hy
      have eq : x ^ 3 = y ^ 3 := by omega
      have xy : x = y := by
        rcases lt_trichotomy x y with lt | eq' | gt
        · exact False.elim ((Nat.pow_lt_pow_left lt (by decide : 3 ≠ 0)).ne eq)
        · exact eq'
        · exact False.elim ((Nat.pow_lt_pow_left gt (by decide : 3 ≠ 0)).ne eq.symm)
      rw [xy]
    by_cases hs : s ∈ S
    · obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hs
      exact ⟨p, fun _ => ⟨hp, he, fun x hx e => (hd ⟨x,hx,e⟩).elim⟩⟩
    exact ⟨(0,0), fun h' => (hs h').elim⟩
  choose g hg using rep
  let R := S.image g
  have sub : R ⊆ P := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
    exact (hg s hs).1
  have card : R.card = S.card := by
    apply Finset.card_image_of_injOn
    intro s hs t ht e
    exact (hg s hs).2.1.symm.trans ((congrArg f e).trans (hg t ht).2.1)
  have edges : ∀ p ∈ P \ R, p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hv, le⟩ := Finset.mem_filter.mp hm
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hv
    refine ⟨hx, hy, lt_of_le_of_ne le ?_⟩
    change x ≠ y
    rintro rfl
    have hs : f (x,x) ∈ S := Finset.mem_image_of_mem f hm
    exact hn (Finset.mem_image.mpr ⟨_, hs, (hg _ hs).2.2 x hx rfl⟩)
  have small : (P \ R).card ≤ C * V.card := by
    rw [Finset.card_sdiff_of_subset sub, card]
    omega
  obtain ⟨A, ha, free, large⟩ := sparse C hC V _ edges small
  refine ⟨A, ha.trans hV, ?_, size.trans ?_⟩
  · have keep : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → g (f (x,y)) = (x,y) := by
      intro x hx y hy le
      have hp : (x,y) ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha hx, ha hy⟩, le⟩
      have hr : (x,y) ∈ R := by
        by_contra hn
        exact free x hx y hy (Finset.mem_sdiff.mpr ⟨hp, hn⟩)
      obtain ⟨s, hs, e⟩ := Finset.mem_image.mp hr
      rw [← e, (hg s hs).2.1]
    intro a ha' b hb c hc d hd ac cd db eq
    have e : f (a,b) = f (c,d) := eq
    have pairs := (keep a ha' b hb (by omega)).symm.trans
      ((congrArg g e).trans (keep c hc d hd cd))
    exact ac.ne (congrArg Prod.fst pairs)
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left C large

end OMA.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1_H2_R1
