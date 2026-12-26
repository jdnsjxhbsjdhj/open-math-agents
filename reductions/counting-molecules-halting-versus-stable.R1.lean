import OMAStatements.S_counting_molecules_halting_versus_stable
import Mathlib

/-!
Reduction of `counting-molecules-halting-versus-stable` by proving the trivial
empty-network and small-target (`x ≤ 3`) cases directly and splitting the
remaining networks into three chemically distinct regimes:
* `H1`: bimolecular networks (every reaction has `≤ 2` reactants and `≤ 2`
  products) with no inflow reaction (`∅ → ...`);
* `H2`: trimolecular networks (some reaction has `3` reactants or `3` products)
  with no inflow reaction (`∅ → ...`);
* `H3`: networks containing at least one inflow reaction (`∅ → ...`).
-/

namespace OMA.R_counting_molecules_halting_versus_stable_R1

open OMA.S_counting_molecules_halting_versus_stable
open scoped BigOperators

private lemma empty_network_case (x s : ℕ) (N : CRN s) (hx : 1 ≤ x)
    (hlen : N.reactions.length = 0) (hstab : N.StablyGenerates x) (C : ℕ) :
    ∃ (s' : ℕ) (N' : CRN s'), N'.Small ∧ N'.HaltinglyGenerates x ∧
      N'.reactions.length ≤ C * N.reactions.length := by
  have hnil : N.reactions = [] := List.eq_nil_of_length_eq_zero hlen
  have hreach_eq : ∀ c d, N.Reach c d → d = c := by
    intro c d h
    induction h with
    | refl => rfl
    | @tail b e _ hstep ih =>
      rcases hstep with ⟨ρ, hmem, _, _⟩
      rw [hnil] at hmem
      exact absurd hmem List.not_mem_nil
  obtain ⟨d, hreach, hfix⟩ := hstab N.start Relation.ReflTransGen.refl
  have hd : d = N.start := hreach_eq _ _ hreach
  have hstartY : N.start N.Y = x := by
    rw [← hd]
    exact hfix d Relation.ReflTransGen.refl
  have hYL : N.Y = N.leader := by
    by_contra hne
    simp [CRN.start, hne] at hstartY
    omega
  refine ⟨s, N, fun ρ hmem => by rw [hnil] at hmem; exact absurd hmem List.not_mem_nil, ?_, ?_⟩
  · refine ⟨hstab, N.leader, ?_, ?_⟩
    · intro c hc hpos
      have hc' : c = N.start := hreach_eq _ _ hc
      refine ⟨?_, ?_⟩
      · intro e he
        have he' : e = c := hreach_eq _ _ he
        rw [he', hc', hYL]
        rw [hYL] at hstartY
        simpa [CRN.start] using hstartY
      · intro e he
        have he' : e = c := hreach_eq _ _ he
        rwa [he']
    · intro c hc
      refine ⟨c, Relation.ReflTransGen.refl, ?_⟩
      have hc' : c = N.start := hreach_eq _ _ hc
      rw [hc']; simp [CRN.start]
  · simp [hlen]

private lemma small_x_case (x : ℕ) (hx1 : 1 ≤ x) (hx3 : x ≤ 3)
    (r : ℕ) (hr : 1 ≤ r) (C : ℕ) (hC : 1 ≤ C) :
    ∃ (s' : ℕ) (N' : CRN s'), N'.Small ∧ N'.HaltinglyGenerates x ∧
      N'.reactions.length ≤ C * r := by
  let ρ : Reaction 2 := {
    reac := fun i => if i = 0 then 1 else 0
    prod := fun i => if i = 1 then x else 0
  }
  let N' : CRN 2 := {
    reactions := [ρ]
    leader := 0
    Y := 1
  }
  have hstep_iff : ∀ c d : Fin 2 → ℕ, N'.Step c d ↔
      1 ≤ c 0 ∧ d 0 = c 0 - 1 ∧ d 1 = c 1 + x := by
    intro c d
    constructor
    · rintro ⟨τ, hmem, hle, rfl⟩
      simp only [N', List.mem_singleton] at hmem
      subst hmem
      have h0 : 1 ≤ c 0 := by simpa [ρ] using hle 0
      exact ⟨h0, by simp [ρ], by simp [ρ]⟩
    · rintro ⟨h0, hd0, hd1⟩
      refine ⟨ρ, by simp [N'], ?_, ?_⟩
      · intro i; fin_cases i <;> simp [ρ, h0]
      · funext i; fin_cases i <;> simp [ρ, hd0, hd1]
  let target : Fin 2 → ℕ := fun i => if i = 1 then x else 0
  have hreach_from_start : ∀ c : Fin 2 → ℕ, N'.Reach N'.start c →
      c = N'.start ∨ c = target := by
    intro c h
    induction h with
    | refl => exact .inl rfl
    | @tail b e _ hstep ih =>
      obtain ⟨h0, hd0, hd1⟩ := (hstep_iff b e).mp hstep
      rcases ih with rfl | rfl
      · right
        funext i
        fin_cases i
        · simpa [target, N', CRN.start] using hd0
        · simpa [target, N', CRN.start] using hd1
      · simp [target] at h0
  have htarget_fix : ∀ e : Fin 2 → ℕ, N'.Reach target e → e = target := by
    intro e h
    induction h with
    | refl => rfl
    | @tail b e' _ hstep ih =>
      subst ih
      obtain ⟨h0, _, _⟩ := (hstep_iff target e').mp hstep
      simp [target] at h0
  have hstart_to_target : N'.Reach N'.start target :=
    Relation.ReflTransGen.single ((hstep_iff N'.start target).mpr
      ⟨by simp [N', CRN.start], by simp [N', CRN.start, target], by simp [N', CRN.start, target]⟩)
  have hYfix : N'.YFixed x target := fun e he => by
    rw [htarget_fix e he]; simp [N', target]
  have hstab : N'.StablyGenerates x := fun c hc => by
    rcases hreach_from_start c hc with rfl | rfl
    · exact ⟨target, hstart_to_target, hYfix⟩
    · exact ⟨target, Relation.ReflTransGen.refl, hYfix⟩
  refine ⟨2, N', ?_, ?_, ?_⟩
  · intro τ hmem
    simp only [N', List.mem_singleton] at hmem
    subst hmem
    constructor
    · simp [ρ]
    · simp [ρ]; omega
  · refine ⟨hstab, 1, ?_, ?_⟩
    · intro c hc hpos
      rcases hreach_from_start c hc with rfl | rfl
      · simp [N', CRN.start] at hpos
      · refine ⟨hYfix, fun e he => ?_⟩
        rw [htarget_fix e he]; simp [target]; omega
    · intro c hc
      rcases hreach_from_start c hc with rfl | rfl
      · exact ⟨target, hstart_to_target, by simp [target]; omega⟩
      · exact ⟨target, Relation.ReflTransGen.refl, by simp [target]; omega⟩
  · have hlen : N'.reactions.length = 1 := rfl
    rw [hlen]
    calc 1 = 1 * 1 := by ring
      _ ≤ C * r := Nat.mul_le_mul hC hr

/-- Bimolecular networks without inflow reactions (`∅ → ...`), for targets `x ≥ 4`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (x : ℕ) (s : ℕ) (N : CRN s), 4 ≤ x → 1 ≤ N.reactions.length →
    (∀ ρ ∈ N.reactions, (∃ X, 0 < ρ.reac X) ∧ ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2) →
    N.StablyGenerates x →
    ∃ (s' : ℕ) (N' : CRN s'), N'.Small ∧ N'.HaltinglyGenerates x ∧
      N'.reactions.length ≤ C * N.reactions.length

/-- Networks without inflow reactions having at least one trimolecular reaction, for targets
`x ≥ 4`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (x : ℕ) (s : ℕ) (N : CRN s), 4 ≤ x → 1 ≤ N.reactions.length → N.Small →
    (∀ ρ ∈ N.reactions, ∃ X, 0 < ρ.reac X) →
    (∃ ρ ∈ N.reactions, ∑ X, ρ.reac X = 3 ∨ ∑ X, ρ.prod X = 3) →
    N.StablyGenerates x →
    ∃ (s' : ℕ) (N' : CRN s'), N'.Small ∧ N'.HaltinglyGenerates x ∧
      N'.reactions.length ≤ C * N.reactions.length

/-- Networks containing at least one inflow reaction (`∅ → ...`), for targets `x ≥ 4`. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ (x : ℕ) (s : ℕ) (N : CRN s), 4 ≤ x → 1 ≤ N.reactions.length → N.Small →
    (∃ ρ ∈ N.reactions, ∀ X, ρ.reac X = 0) →
    N.StablyGenerates x →
    ∃ (s' : ℕ) (N' : CRN s'), N'.Small ∧ N'.HaltinglyGenerates x ∧
      N'.reactions.length ≤ C * N.reactions.length

theorem main : H1 → H2 → H3 → type_of% @OMA.S_counting_molecules_halting_versus_stable.main := by
  rintro ⟨C1, h1⟩ ⟨C2, h2⟩ ⟨C3, h3⟩
  let C := max 1 (max C1 (max C2 C3))
  have h1C : 1 ≤ C := le_max_left _ _
  have hC1 : C1 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC2 : C2 ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC3 : C3 ≤ C := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨C, fun x s N hx hsmall hstab => ?_⟩
  by_cases hlen0 : N.reactions.length = 0
  · exact empty_network_case x s N hx hlen0 hstab C
  have hlen1 : 1 ≤ N.reactions.length := by omega
  by_cases hx3 : x ≤ 3
  · exact small_x_case x hx hx3 N.reactions.length hlen1 C h1C
  have hx4 : 4 ≤ x := by omega
  by_cases hinflow : ∃ ρ ∈ N.reactions, ∀ X, ρ.reac X = 0
  · obtain ⟨s', N', hsm', hhalt', hle'⟩ := h3 x s N hx4 hlen1 hsmall hinflow hstab
    exact ⟨s', N', hsm', hhalt', le_trans hle' (Nat.mul_le_mul_right _ hC3)⟩
  · push Not at hinflow
    by_cases htri : ∃ ρ ∈ N.reactions, ∑ X, ρ.reac X = 3 ∨ ∑ X, ρ.prod X = 3
    · obtain ⟨s', N', hsm', hhalt', hle'⟩ := h2 x s N hx4 hlen1 hsmall
        (fun ρ hρ => by obtain ⟨X, hX⟩ := hinflow ρ hρ; exact ⟨X, Nat.pos_of_ne_zero hX⟩)
        htri hstab
      exact ⟨s', N', hsm', hhalt', le_trans hle' (Nat.mul_le_mul_right _ hC2)⟩
    · push Not at htri
      have hbimo : ∀ ρ ∈ N.reactions,
          (∃ X, 0 < ρ.reac X) ∧ ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2 := by
        intro ρ hρ
        obtain ⟨X, hX⟩ := hinflow ρ hρ
        have hs := hsmall ρ hρ
        have ht := htri ρ hρ
        exact ⟨⟨X, Nat.pos_of_ne_zero hX⟩, by omega, by omega⟩
      obtain ⟨s', N', hsm', hhalt', hle'⟩ := h1 x s N hx4 hlen1 hbimo hstab
      exact ⟨s', N', hsm', hhalt', le_trans hle' (Nat.mul_le_mul_right _ hC1)⟩

end OMA.R_counting_molecules_halting_versus_stable_R1
