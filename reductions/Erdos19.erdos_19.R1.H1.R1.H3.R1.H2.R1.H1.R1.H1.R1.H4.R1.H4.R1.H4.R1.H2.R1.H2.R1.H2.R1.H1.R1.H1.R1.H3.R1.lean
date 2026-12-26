import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Split an inside eleven-block star by its free-point degree. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

open Finset
open scoped Classical

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  11 ≤ L3.card → L3.card ≤ 13 → 12 ≤ (L3.biUnion id).card →
  ∀ b ∈ L, b.card = 4 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
  ∀ v : Fin 13, let S := L3.filter fun a => v ∈ a
  S.card = 5 →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  v ∈ b → (S.biUnion id).card = 12 →
  L3.card = 11 → (let T := L.filter (fun A => 3 ≤ A.card ∧ v ∈ A); let S' := T.erase b; let R := ((L.filter fun A => 3 ≤ A.card) \ T).erase b; ∃ f : ↑R → Sum ↑S' (Fin (R.card-3)), Function.Injective f ∧ (∀ A B, f A = Sum.inl B → Disjoint A.1 B.1) ∧ 3 ≤ (univ.filter fun A : ↑R => ∃ B : ↑S', f A = Sum.inl B).card) →
  (∃ w : Fin 13, w ∉ S.biUnion id ∧ (L3.filter fun A => w ∈ A).card = 2) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  11 ≤ L3.card → L3.card ≤ 13 → 12 ≤ (L3.biUnion id).card →
  ∀ b ∈ L, b.card = 4 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
  ∀ v : Fin 13, let S := L3.filter fun a => v ∈ a
  S.card = 5 →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  v ∈ b → (S.biUnion id).card = 12 →
  L3.card = 11 → (let T := L.filter (fun A => 3 ≤ A.card ∧ v ∈ A); let S' := T.erase b; let R := ((L.filter fun A => 3 ≤ A.card) \ T).erase b; ∃ f : ↑R → Sum ↑S' (Fin (R.card-3)), Function.Injective f ∧ (∀ A B, f A = Sum.inl B → Disjoint A.1 B.1) ∧ 3 ≤ (univ.filter fun A : ↑R => ∃ B : ↑S', f A = Sum.inl B).card) →
  (∃ w : Fin 13, w ∉ S.biUnion id ∧ (L3.filter fun A => w ∈ A).card = 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  11 ≤ L3.card → L3.card ≤ 13 → 12 ≤ (L3.biUnion id).card →
  ∀ b ∈ L, b.card = 4 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
  ∀ v : Fin 13, let S := L3.filter fun a => v ∈ a
  S.card = 5 →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  v ∈ b → (S.biUnion id).card = 12 →
  L3.card = 11 → (let T := L.filter (fun A => 3 ≤ A.card ∧ v ∈ A); let S' := T.erase b; let R := ((L.filter fun A => 3 ≤ A.card) \ T).erase b; ∃ f : ↑R → Sum ↑S' (Fin (R.card-3)), Function.Injective f ∧ (∀ A B, f A = Sum.inl B → Disjoint A.1 B.1) ∧ 3 ≤ (univ.filter fun A : ↑R => ∃ B : ↑S', f A = Sum.inl B).card) →
  (∃ w : Fin 13, w ∉ S.biUnion id ∧ (L3.filter fun A => w ∈ A).card = 4) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  11 ≤ L3.card → L3.card ≤ 13 → 12 ≤ (L3.biUnion id).card →
  ∀ b ∈ L, b.card = 4 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
  ∀ v : Fin 13, let S := L3.filter fun a => v ∈ a
  S.card = 5 →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  v ∈ b → (S.biUnion id).card = 12 →
  L3.card = 11 → (let T := L.filter (fun A => 3 ≤ A.card ∧ v ∈ A); let S' := T.erase b; let R := ((L.filter fun A => 3 ≤ A.card) \ T).erase b; ∃ f : ↑R → Sum ↑S' (Fin (R.card-3)), Function.Injective f ∧ (∀ A B, f A = Sum.inl B → Disjoint A.1 B.1) ∧ 3 ≤ (univ.filter fun A : ↑R => ∃ B : ↑S', f A = Sum.inl B).card) →
  (∃ w : Fin 13, w ∉ S.biUnion id ∧ (L3.filter fun A => w ∈ A).card = 5) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h2 h3 h4 h5 L L3 hsize hlin hcov hcore hge hle hW b hb hb4 hb3 v S hs5 hd5 hv hsW hn hpair hfree
  obtain ⟨w,hw,hd⟩ := hfree
  rcases show (L3.filter fun A => w ∈ A).card = 2 ∨
      (L3.filter fun A => w ∈ A).card = 3 ∨ (L3.filter fun A => w ∈ A).card = 4 ∨
      (L3.filter fun A => w ∈ A).card = 5 by have h := hd5 w; omega with h | h | h | h
  · exact h2 L hsize hlin hcov hcore hge hle hW b hb hb4 hb3 v hs5 hd5 hv hsW hn hpair ⟨w,hw,h⟩
  · exact h3 L hsize hlin hcov hcore hge hle hW b hb hb4 hb3 v hs5 hd5 hv hsW hn hpair ⟨w,hw,h⟩
  · exact h4 L hsize hlin hcov hcore hge hle hW b hb hb4 hb3 v hs5 hd5 hv hsW hn hpair ⟨w,hw,h⟩
  · exact h5 L hsize hlin hcov hcore hge hle hW b hb hb4 hb3 v hs5 hd5 hv hsW hn hpair ⟨w,hw,h⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
