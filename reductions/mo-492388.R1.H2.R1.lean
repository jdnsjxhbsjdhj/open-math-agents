import OMAReductions.R_mo_492388_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set

namespace OMA.R_mo_492388_R1_H2_R1

private def WinsOn (S : Set ℝ) : Prop :=
  ∃ F : ℕ → Set ℝ → Set ℝ → Finset ℝ,
    ∀ A : ℕ → Set ℝ, (∀ n, (A n).Countable) → (∀ n, A n ⊆ S) →
      ∀ x, (∀ n, x ∈ A n) → ∃ n, x ∈ F n (A n) (A (n + 1))

private def BoundedRanks (S : Set ℝ) : Prop :=
  ∃ (rank : Set ℝ → ℝ → ℕ) (drift : ℝ → ℕ),
    (∀ A, A.Countable → A ⊆ S → ∀ k : ℕ, {x | x ∈ A ∧ rank A x ≤ k}.Finite) ∧
    ∀ A B, A.Countable → B.Countable → A ⊆ S → B ⊆ S →
      {x | x ∈ A ∧ x ∈ B ∧ rank A x + drift x < rank B x}.Finite

theorem winsOn_of_boundedRanks {S : Set ℝ} (h : BoundedRanks S) : WinsOn S := by
  classical
  obtain ⟨rank, drift, hsmall, hstep⟩ := h
  let F (n : ℕ) (A B : Set ℝ) : Finset ℝ :=
    if ha : A.Countable ∧ A ⊆ S then
      if hb : B.Countable ∧ B ⊆ S then
        ((hsmall A ha.1 ha.2 (n * n)).union
          (hstep A B ha.1 hb.1 ha.2 hb.2)).toFinset
      else ∅
    else ∅
  refine ⟨F, ?_⟩
  intro A hc hs x hx
  by_contra hn
  have hav (n : ℕ) :
      ¬ (x ∈ {y | y ∈ A n ∧ rank (A n) y ≤ n * n} ∪
        {y | y ∈ A n ∧ y ∈ A (n + 1) ∧ rank (A n) y + drift y < rank (A (n + 1)) y}) := by
    intro hmem
    apply hn
    refine ⟨n, ?_⟩
    simpa only [F, dif_pos (And.intro (hc n) (hs n)),
      dif_pos (And.intro (hc (n + 1)) (hs (n + 1))), Finite.mem_toFinset] using hmem
  have hbound (n : ℕ) : rank (A n) x ≤ rank (A 0) x + n * drift x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hle : rank (A (n + 1)) x ≤ rank (A n) x + drift x :=
        le_of_not_gt fun hlt => hav n (Or.inr ⟨hx n, hx (n + 1), hlt⟩)
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact hle.trans (Nat.add_le_add_right ih _)
  let n := max (rank (A 0) x) (drift x + 1)
  have hle : rank (A n) x ≤ n * n := calc
    rank (A n) x ≤ rank (A 0) x + n * drift x := hbound n
    _ ≤ n + n * drift x := Nat.add_le_add_right (le_max_left _ _) _
    _ = n * (drift x + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ n * n := Nat.mul_le_mul_left n (le_max_right _ _)
  exact hav n (Or.inl ⟨hx n, hle⟩)

/-- A cofinal family with natural ranks that have bounded changes under inclusion. -/
private def CofinalRanks (S : Set ℝ) : Prop :=
  ∃ K : Set (Set ℝ),
    (∀ A ∈ K, A.Countable ∧ A ⊆ S) ∧
    (∀ A : Set ℝ, A.Countable → A ⊆ S → ∃ B ∈ K, A ⊆ B) ∧
    ∃ (rank : Set ℝ → ℝ → ℕ) (drift : ℝ → ℕ),
      (∀ A ∈ K, ∀ k : ℕ, {x | x ∈ A ∧ rank A x ≤ k}.Finite) ∧
      ∀ A ∈ K, ∀ B ∈ K, A ⊆ B →
        {x | x ∈ A ∧
          (rank A x + drift x < rank B x ∨ rank B x + drift x < rank A x)}.Finite

theorem boundedRanks_of_cofinalRanks {S : Set ℝ} (h : CofinalRanks S) :
    BoundedRanks S := by
  classical
  obtain ⟨K, hK, hcof, rank, drift, hsmall, hstep⟩ := h
  have hchoose := hcof
  choose cover hcover hsub using hchoose
  let f (A : Set ℝ) (x : ℝ) : ℕ :=
    if ha : A.Countable ∧ A ⊆ S then rank (cover A ha.1 ha.2) x else 0
  refine ⟨f, fun x => drift x + drift x, ?_, ?_⟩
  · intro A hc hs k
    apply (hsmall _ (hcover A hc hs) k).subset
    rintro x ⟨hx, hle⟩
    refine ⟨hsub A hc hs hx, ?_⟩
    simpa only [f, dif_pos (And.intro hc hs)] using hle
  · intro A B ha hb hA hB
    let U := cover A ha hA
    let V := cover B hb hB
    have hU : U ∈ K := hcover A ha hA
    have hV : V ∈ K := hcover B hb hB
    obtain ⟨W, hW, hi⟩ := hcof (U ∪ V) ((hK U hU).1.union (hK V hV).1)
      (union_subset (hK U hU).2 (hK V hV).2)
    have hu : U ⊆ W := subset_union_left.trans hi
    have hv : V ⊆ W := subset_union_right.trans hi
    apply ((hstep U hU W hW hu).union (hstep V hV W hW hv)).subset
    rintro x ⟨hxa, hxb, hlt⟩
    have hxa' : x ∈ U := hsub A ha hA hxa
    have hxb' : x ∈ V := hsub B hb hB hxb
    have hlt' : rank U x + (drift x + drift x) < rank V x := by
      simpa only [f, U, V, dif_pos (And.intro ha hA), dif_pos (And.intro hb hB)] using hlt
    by_cases hh : rank U x + drift x < rank W x
    · exact Or.inl ⟨hxa', Or.inl hh⟩
    · exact Or.inr ⟨hxb', Or.inr (by omega)⟩

private def HasTraceFamily : Prop :=
  ∃ K : Set (Set ℝ),
    (∀ A ∈ K, Set.Countable A) ∧
    (∀ A : Set ℝ, A.Countable → ∃ B ∈ K, A ⊆ B) ∧
    ∀ A : Set ℝ, A.Countable → ((fun B => A ∩ B) '' K).Countable

-- The first failure of uncountable cofinality admits ranks on a cofinal family.
def H1 : Prop :=
  (¬ ∃ K : Set (Set ℝ),
    (∀ A ∈ K, Set.Countable A) ∧
    (∀ A : Set ℝ, A.Countable → ∃ B ∈ K, A ⊆ B) ∧
    ∀ A : Set ℝ, A.Countable → ((fun B => A ∩ B) '' K).Countable) →
  let Win (S : Set ℝ) : Prop :=
    ∃ F : ℕ → Set ℝ → Set ℝ → Finset ℝ,
      ∀ A : ℕ → Set ℝ, (∀ n, (A n).Countable) → (∀ n, A n ⊆ S) →
        ∀ x, (∀ n, x ∈ A n) → ∃ n, x ∈ F n (A n) (A (n + 1))
  ∀ T : Set ℝ, Cardinal.aleph0 < (Cardinal.mk T).ord.cof →
    (∀ U : Set ℝ, U ⊆ T → Cardinal.mk U < Cardinal.mk T → Win U) →
    ¬ Win T →
    ∃ K : Set (Set ℝ),
      (∀ A ∈ K, A.Countable ∧ A ⊆ T) ∧
      (∀ A : Set ℝ, A.Countable → A ⊆ T → ∃ B ∈ K, A ⊆ B) ∧
      ∃ (rank : Set ℝ → ℝ → ℕ) (drift : ℝ → ℕ),
        (∀ A ∈ K, ∀ k : ℕ, {x | x ∈ A ∧ rank A x ≤ k}.Finite) ∧
        ∀ A ∈ K, ∀ B ∈ K, A ⊆ B →
          {x | x ∈ A ∧
            (rank A x + drift x < rank B x ∨ rank B x + drift x < rank A x)}.Finite

-- Sets of countable cofinality inherit a winning strategy from smaller sets.
def H2 : Prop :=
  let Win (S : Set ℝ) : Prop :=
    ∃ F : ℕ → Set ℝ → Set ℝ → Finset ℝ,
      ∀ A : ℕ → Set ℝ, (∀ n, (A n).Countable) → (∀ n, A n ⊆ S) →
        ∀ x, (∀ n, x ∈ A n) → ∃ n, x ∈ F n (A n) (A (n + 1))
  ∀ T : Set ℝ, (Cardinal.mk T).ord.cof ≤ Cardinal.aleph0 →
    (∀ U : Set ℝ, U ⊆ T → Cardinal.mk U < Cardinal.mk T → Win U) →
    Win T

theorem win_all (h1 : H1) (h2 : H2)
    (hn : ¬ HasTraceFamily) (T : Set ℝ) : WinsOn T := by
  classical
  induction T using (InvImage.wf (fun U : Set ℝ => Cardinal.mk U) Cardinal.lt_wf).induction with
  | h T ih =>
    have hsm (U : Set ℝ) (_ : U ⊆ T) (hu : Cardinal.mk U < Cardinal.mk T) : WinsOn U :=
      ih U hu
    by_cases hc : (Cardinal.mk T).ord.cof ≤ Cardinal.aleph0
    · exact h2 T hc hsm
    · by_contra hbad
      exact hbad (winsOn_of_boundedRanks (boundedRanks_of_cofinalRanks
        (h1 hn T (lt_of_not_ge hc) hsm hbad)))

theorem main : H1 → H2 → OMA.R_mo_492388_R1.H2 := by
  intro h1 h2 hn
  obtain ⟨F, hF⟩ := win_all h1 h2 hn univ
  exact ⟨F, fun A hA x hx => hF A hA (fun _ => subset_univ _) x hx⟩

end OMA.R_mo_492388_R1_H2_R1
