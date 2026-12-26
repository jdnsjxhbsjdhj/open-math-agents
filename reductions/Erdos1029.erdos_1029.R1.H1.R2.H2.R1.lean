import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R2

/-!
Apply the odd Bonferroni bound to monochromatic sets. Simultaneous events
identify edge variables, so the only graph-specific estimate left is a signed
sum of powers of two indexed by families of sets. The truncation is adaptive.
At full depth inclusion-exclusion is exact, so no loss is forced.
-/

namespace OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R1

open SimpleGraph Finset

/-- The odd Bonferroni lower bound for the number avoiding all events. -/
def H1 : Prop :=
  ∀ (X I : Type) [Fintype X] (A : Finset I) (B : I → Set X) (d : ℕ),
    Odd d →
    (∑ F ∈ A.powerset.filter (fun F => F.card ≤ d),
      (-1 : ℤ) ^ F.card * (Nat.card {x : X // ∀ i ∈ F, x ∈ B i} : ℤ)) ≤
      (Nat.card {x : X // ∀ i ∈ A, x ∉ B i} : ℤ)

/-- A binary labeling constant along a relation has one bit per component. -/
def H2 : Prop :=
  ∀ (E : Type) [Fintype E] (R : E → E → Prop),
    Nat.card {c : E → Bool // ∀ x y : E, R x y → c x = c y} =
      2 ^ Nat.card (Quot R)

/-- The open estimate involves only component counts of overlapping blocks. -/
def H3 : Prop :=
  ∀ a : ℕ, ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    let A := powersetCard k (univ : Finset (Fin n))
    let edges := fun S : Finset (Fin n) =>
      (S ×ˢ S).filter (fun p => p.1 < p.2)
    let linked := fun (F : Finset (Finset (Fin n))) (x y : Fin n × Fin n) =>
      ∃ S ∈ F, x ∈ edges S ∧ y ∈ edges S
    ∃ d : ℕ, Odd d ∧
      0 < ∑ F ∈ A.powerset.filter (fun F => F.card ≤ d),
        (-1 : ℤ) ^ F.card * 2 ^ Nat.card (Quot (linked F))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1029_erdos_1029_R1_H1_R2.H2 := by
  intro h₁ h₂ h₃ a
  obtain ⟨M, hM⟩ := h₃ a
  refine ⟨M, fun s hs => ?_⟩
  let k := 2 * (2 * s)
  let n := a * (k * 2 ^ (2 * s))
  let edges := fun S : Finset (Fin n) =>
    (S ×ˢ S).filter (fun p => p.1 < p.2)
  let linked := fun (F : Finset (Finset (Fin n))) (x y : Fin n × Fin n) =>
    ∃ S ∈ F, x ∈ edges S ∧ y ∈ edges S
  let A := powersetCard k (univ : Finset (Fin n))
  let bad := fun S : Finset (Fin n) =>
    {c : (Fin n × Fin n) → Bool | ∀ x ∈ edges S, ∀ y ∈ edges S, c x = c y}
  obtain ⟨d, hd, hp⟩ := hM s hs
  change 0 < ∑ F ∈ A.powerset.filter (fun F => F.card ≤ d),
    (-1 : ℤ) ^ F.card * 2 ^ Nat.card (Quot (linked F)) at hp
  have hs := h₁ ((Fin n × Fin n) → Bool) _ A bad d hd
  have he (F : Finset (Finset (Fin n))) :
      {c : (Fin n × Fin n) → Bool | ∀ S ∈ F, c ∈ bad S} =
      {c | ∀ x y, linked F x y → c x = c y} := by
    ext c
    constructor
    · intro h x y hxy
      obtain ⟨S, hS, hx, hy⟩ := hxy
      exact h S hS x hx y hy
    · intro h S hS x hx y hy
      exact h x y ⟨S, hS, hx, hy⟩
  have count (F : Finset (Finset (Fin n))) :
      Nat.card {c : (Fin n × Fin n) → Bool // ∀ S ∈ F, c ∈ bad S} =
        2 ^ Nat.card (Quot (linked F)) := by
    change Nat.card ↥{c : (Fin n × Fin n) → Bool | ∀ S ∈ F, c ∈ bad S} = _
    rw [he F]
    exact h₂ _ (linked F)
  simp only [count, Nat.cast_pow, Nat.cast_ofNat] at hs
  have hn := Nat.card_pos_iff.mp (by exact_mod_cast hp.trans_le hs :
    0 < Nat.card {c : (Fin n × Fin n) → Bool // ∀ S ∈ A, c ∉ bad S})
  obtain ⟨⟨c, hc⟩⟩ := hn.1
  let G : SimpleGraph (Fin n) := {
    Adj x y := x ≠ y ∧ c (min x y, max x y) = true
    symm := by constructor; intro x y h; exact ⟨Ne.symm h.1, by rw [min_comm, max_comm]; exact h.2⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }
  refine ⟨n, G, ∅, 1, zero_le_one, le_rfl, by simp, ?_, by simp [n, k]⟩
  intro S h
  have hk : S.card = k := h.elim (fun t => t.2) (fun t => t.2)
  apply False.elim
  apply hc S (mem_powersetCard.mpr ⟨subset_univ _, hk⟩)
  have he (p : Fin n × Fin n) (hp : p ∈ edges S) :
      (G.Adj p.1 p.2 ↔ c p = true) := by
    have hl := (mem_filter.mp hp).2
    change p.1 < p.2 at hl
    simp [G, hl.ne, min_eq_left hl.le, max_eq_right hl.le]
  have ht (G : SimpleGraph (Fin n)) (hg : G.IsNClique k S)
      (p : Fin n × Fin n) (hp : p ∈ edges S) : G.Adj p.1 p.2 := by
    obtain ⟨hm, hl⟩ := mem_filter.mp hp
    exact hg.1 (mem_product.mp hm).1 (mem_product.mp hm).2 (ne_of_lt hl)
  intro x hx y hy
  rcases h with h | h
  · exact ((he x hx).mp (ht _ h x hx)).trans ((he y hy).mp (ht _ h y hy)).symm
  · have hf (p : Fin n × Fin n) (hp : p ∈ edges S) : c p = false := by
      exact Bool.eq_false_iff.mpr (fun e => (ht _ h p hp).2 ((he p hp).mpr e))
    exact (hf x hx).trans (hf y hy).symm

end OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R1
