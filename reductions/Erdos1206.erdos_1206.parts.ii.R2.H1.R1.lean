import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R2

namespace OMA.R_Erdos1206_erdos_1206_parts_ii_R2_H1_R1

open scoped Classical

/-- Seek a dense pool in each doubling window. Only distinct obstructed
endpoints count against the budget, regardless of multiplicity. -/
def H1 : Prop :=
  ∃ C L : ℕ, 1 ≤ C ∧ ∀ B : ℕ, ∃ T : Finset ℕ, ∀ m : ℕ, L ≤ m → m ≤ B →
    m ≤ C * ((Finset.Ico m (2*m)).filter (· ∈ T)).card ∧
    2 * (((Finset.Ico m (2*m)).filter (· ∈ T)).filter (fun w => ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x < y ∧ y ≤ z ∧ z < w ∧
        w - z < y - x ∧
        (w - z) * (w*w + w*z + z*z) = (y - x) * (y*y + y*x + x*x))).card ≤
      ((Finset.Ico m (2*m)).filter (· ∈ T)).card

/-- Arithmetic step from strict convexity and the difference of cubes. -/
def H2 : Prop :=
  ∀ x y z w : ℕ, x < y → y ≤ z → x^3 + w^3 = y^3 + z^3 →
    z < w ∧ w - z < y - x ∧
    (w - z) * (w*w + w*z + z*z) = (y - x) * (y*y + y*x + x*x)

theorem main : H1 → H2 → OMA.R_Erdos1206_erdos_1206_parts_ii_R2.H1 := by
  rintro ⟨C,L,hC,pool⟩ h
  refine ⟨6*C, 2*L+2, by omega, ?_⟩
  intro B
  obtain ⟨T, ht⟩ := pool B
  let blocked := fun w : ℕ =>
    ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x < y ∧ y ≤ z ∧ z < w ∧
    w - z < y - x ∧
    (w - z) * (w*w + w*z + z*z) = (y - x) * (y*y + y*x + x*x)
  have ordered (a b c d : ℕ)
      (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
      (nb : ¬ blocked b) (nd : ¬ blocked d)
      (hcd : c ≤ d) (hab : a ≤ b) (e : a^3 + b^3 = c^3 + d^3) :
      a = c ∧ b = d := by
    rcases lt_trichotomy a c with lt | eq | gt
    · obtain ⟨p,q,r⟩ := h a c d b lt hcd e
      exact (nb ⟨a,ha,c,hc,d,hd,lt,hcd,p,q,r⟩).elim
    · subst c
      have he := Nat.add_left_cancel e
      exact ⟨rfl, Nat.pow_left_injective (by decide : 3 ≠ 0) he⟩
    · obtain ⟨p,q,r⟩ := h c a b d gt hab e.symm
      exact (nd ⟨c,hc,a,ha,b,hb,gt,hab,p,q,r⟩).elim

  let S := T.filter (fun w => ¬ blocked w)
  refine ⟨B,S,le_rfl,?_,?_⟩
  · intro a ha b hb c hc d hd e
    obtain ⟨at',an⟩ := Finset.mem_filter.mp ha
    obtain ⟨bt,bn⟩ := Finset.mem_filter.mp hb
    obtain ⟨ct,cn⟩ := Finset.mem_filter.mp hc
    obtain ⟨dt,dn⟩ := Finset.mem_filter.mp hd
    rcases le_total a b with ab | ba <;> rcases le_total c d with cd | dc
    · exact Or.inl (ordered a b c d at' bt ct dt bn dn cd ab e)
    · rw [add_comm (c^3)] at e
      exact Or.inr (ordered a b d c at' bt dt ct bn cn dc ab e)
    · rw [add_comm (a^3)] at e
      exact Or.inr (ordered b a c d bt at' ct dt an dn cd ba e).symm
    · rw [add_comm (a^3), add_comm (c^3)] at e
      exact Or.inl (ordered b a d c bt at' dt ct an cn dc ba e).symm
  · intro M hM hB
    let m := M / 2
    obtain ⟨dense, sparse⟩ := ht m (by omega) (by omega)
    let U := (Finset.Ico m (2*m)).filter (· ∈ T)
    have sub : U.filter (fun w => ¬ blocked w) ⊆ (Finset.range M).filter (· ∈ S) := by
      intro w hw
      obtain ⟨hu,hn⟩ := Finset.mem_filter.mp hw
      obtain ⟨hi,hwT⟩ := Finset.mem_filter.mp hu
      have := (Finset.mem_Ico.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨hwT,hn⟩⟩
    have split : (U.filter blocked).card + (U.filter (fun w => ¬ blocked w)).card = U.card :=
      Finset.card_filter_add_card_filter_not blocked
    have bound := Finset.card_le_card sub
    have half : U.card ≤ 2 * ((Finset.range M).filter (· ∈ S)).card := by
      change 2 * (U.filter (blocked)).card ≤ U.card at sparse
      omega
    calc
      M ≤ 3 * m := by omega
      _ ≤ 3 * (C * U.card) := Nat.mul_le_mul_left _ dense
      _ ≤ 3 * (C * (2 * ((Finset.range M).filter (· ∈ S)).card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ half)
      _ = _ := by ring

end OMA.R_Erdos1206_erdos_1206_parts_ii_R2_H1_R1
