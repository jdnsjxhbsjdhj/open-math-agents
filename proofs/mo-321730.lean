import OMAStatements.S_mo_321730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321730.main := by
  intro X
  constructor
  · intro deg d₀ d₁ hfin hinf
    classical
    have hex : ∃ d : ℕ, ¬ {x : X | deg x ≤ d}.Finite := ⟨d₁, hinf⟩
    let m : ℕ := Nat.find hex
    have hm_not : ¬ {x : X | deg x ≤ m}.Finite := Nat.find_spec hex
    have hd0_lt : d₀ < m := by
      by_contra hle
      push Not at hle
      exact hm_not (hfin.subset fun x hx ↦ le_trans hx hle)
    let dC : ℕ := m - 1
    have hdC_fin : {x : X | deg x ≤ dC}.Finite := by
      by_contra hnf
      exact Nat.find_min hex (show dC < m by omega) hnf
    have hdC_inf : ∀ d : ℕ, dC < d → {x : X | deg x ≤ d}.Infinite := fun d hd ↦ by
      have hm_le : m ≤ d := by omega
      exact Set.Infinite.mono (fun x hx ↦ le_trans hx hm_le) hm_not
    refine ⟨dC, ⟨hdC_fin, hdC_inf⟩, ?_⟩
    rintro d' ⟨hf', hi'⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hi' dC hlt hdC_fin
    · exact hdC_inf d' hgt hf'
  · intro h ε₀ δ₀ _ hε₀ hδ₀
    dsimp only
    let T : Set ℝ := {ε : ℝ | {x : X | h x < ε}.Finite}
    have hne : T.Nonempty := ⟨ε₀, hε₀⟩
    have hbdd : BddAbove T := by
      refine ⟨δ₀, fun ε hε ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      exact hδ₀ (hε.subset fun x hx ↦ lt_trans hx hgt)
    refine ⟨le_csSup hbdd hε₀, ?_, ?_⟩
    · intro ε hlt
      obtain ⟨ε', hε'T, hεlt⟩ := exists_lt_of_lt_csSup hne hlt
      exact hε'T.subset fun x hx ↦ lt_trans hx hεlt
    · intro δ hgt hfin
      have hmem : δ ∈ T := hfin
      exact not_lt_of_ge (le_csSup hbdd hmem) hgt
