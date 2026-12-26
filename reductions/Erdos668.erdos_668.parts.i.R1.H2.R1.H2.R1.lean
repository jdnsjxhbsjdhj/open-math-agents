import OMAReductions.R_Erdos668_erdos_668_parts_i_R1_H2_R1

namespace OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1_H2_R1

open scoped Classical

/- H1 is the finite change of variables lemma. Translate one vertex to zero
and reindex ordered pairs along an enumeration of each competitor. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x : Fin n → ℝ × ℝ, Function.Injective x →
    (∀ y : Fin n → ℝ × ℝ, Function.Injective y →
      (Finset.univ.filter (fun p : Fin n × Fin n =>
        ((y p.1).1 - (y p.2).1)^2 + ((y p.1).2 - (y p.2).2)^2 = 1)).card ≤
      (Finset.univ.filter (fun p : Fin n × Fin n =>
        ((x p.1).1 - (x p.2).1)^2 + ((x p.1).2 - (x p.2).2)^2 = 1)).card) →
    ∃ A : Finset (ℝ × ℝ), A.card = n ∧ (0, 0) ∈ A ∧
      (∀ B : Finset (ℝ × ℝ), B.card = n →
        ((B ×ˢ B).filter (fun p => (p.1.1 - p.2.1)^2 + (p.1.2 - p.2.2)^2 = 1)).card ≤
        ((A ×ˢ A).filter (fun p => (p.1.1 - p.2.1)^2 + (p.1.2 - p.2.2)^2 = 1)).card) ∧
      ∃ e : Fin n ≃ ↥A, ∀ a b,
        ((e a).val.1 - (e b).val.1)^2 + ((e a).val.2 - (e b).val.2)^2 =
        ((x a).1 - (x b).1)^2 + ((x a).2 - (x b).2)^2

/- Count distinct labeled optimal distance matrices without testing congruence.
Each class contributes at most n! matrices, even with symmetries. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset (Fin n → Fin n → ℝ), m * n.factorial ≤ S.card ∧
    ∀ D ∈ S, ∃ x : Fin n → ℝ × ℝ, Function.Injective x ∧
      (∀ a b, D a b = ((x a).1 - (x b).1)^2 + ((x a).2 - (x b).2)^2) ∧
      ∀ y : Fin n → ℝ × ℝ, Function.Injective y →
        (Finset.univ.filter (fun p : Fin n × Fin n =>
          ((y p.1).1 - (y p.2).1)^2 + ((y p.1).2 - (y p.2).2)^2 = 1)).card ≤
        (Finset.univ.filter (fun p : Fin n × Fin n => D p.1 p.2 = 1)).card

lemma pack (n k : ℕ) (S : Finset (Fin n → Fin n → ℝ))
    (h : k * n.factorial ≤ S.card) :
    ∃ D : Fin k → Fin n → Fin n → ℝ, (∀ i, D i ∈ S) ∧
      ∀ i j, i ≠ j → ∀ σ : Equiv.Perm (Fin n), ¬ ∀ a b, D i (σ a) (σ b) = D j a b := by
  induction k generalizing S with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < S.card by
      have := Nat.factorial_pos n
      omega)
    let T := Finset.univ.image (fun σ : Equiv.Perm (Fin n) => fun a b => d (σ a) (σ b))
    have ht : T.card ≤ n.factorial := by
      unfold T
      exact Finset.card_image_le.trans (by simp [Fintype.card_perm])
    have hs : k * n.factorial ≤ (S \ T).card := by
      have := Finset.le_card_sdiff T S
      omega
    obtain ⟨D, hm, he⟩ := ih _ hs
    have away (i : Fin k) (σ : Equiv.Perm (Fin n)) (e : ∀ a b, d (σ a) (σ b) = D i a b) :
        False :=
      (Finset.mem_sdiff.mp (hm i)).2 (Finset.mem_image.mpr
        ⟨σ, Finset.mem_univ _, funext fun a => funext (e a)⟩)
    refine ⟨Fin.cons d D, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hd
      | succ i => simpa using (Finset.mem_sdiff.mp (hm i)).1
    · intro i j hij σ e
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,
        Fin.cons_succ] at e
      · exact hij rfl
      · exact away _ σ e
      · apply away _ σ.symm
        intro a b
        simpa using (e (σ.symm a) (σ.symm b)).symm
      · exact he _ _ (fun eq => hij (congrArg Fin.succ eq)) σ e

theorem main : H1 → H2 → OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.H2 := by
  intro h1 h2 m
  obtain ⟨N, hN⟩ := h2 m
  refine ⟨N + 1, ?_⟩
  intro n hn
  obtain ⟨S, hs, hx⟩ := hN n (by omega)
  obtain ⟨D, hd, sep⟩ := pack n m S hs
  choose x inj mat opt using fun i => hx (D i) (hd i)
  have transfer (i : Fin m) := h1 n (by omega) (x i) (inj i) (by
    intro y hy
    simpa only [mat i] using opt i y hy)
  choose A card origin best enum using transfer
  choose e dist using enum
  refine ⟨A, fun i => ⟨card i, origin i, best i⟩, ?_⟩
  rintro i j hij ⟨g, hg, iso⟩
  let f : ↥(A i) ≃ ↥(A j) := hg.equiv
  let σ := ((e i).trans f).trans (e j).symm
  apply sep j i (Ne.symm hij) σ
  intro a b
  rw [mat j, mat i, ← dist j, ← dist i]
  simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact iso _ (e i a).property _ (e i b).property

end OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1_H2_R1
