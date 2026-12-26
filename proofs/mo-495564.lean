import OMAStatements.S_mo_495564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_495564.main := by
  refine ⟨?_, ?_⟩
  · intro X0 X1 X2 d0 d1 s0 f0 f1 f2 h0 h1 h2 h3 h4 leftOuter rightOuter
    refine ⟨fun H f => ?_, fun H f => ?_⟩
    · obtain ⟨σ, a, b⟩ := H f (s0 (d1 f)) (h1 _).symm
      refine ⟨f0 σ, σ, ?_, ?_, a, rfl, b⟩
      · rw [h3, a]
      · rw [h2, b, h0]
    · obtain ⟨σ, a, b⟩ := H f (s0 (d0 f)) (h0 _).symm
      refine ⟨f2 σ, σ, ?_, ?_, a, rfl, b⟩
      · rw [← h3, a]
      · rw [← h4, b, h1]
  · intro X0 X1 X2 d0 d1 s0 f0 f1 f2
    refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
    · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
      have h' : b = c := h
      subst h'
      exact ⟨⟨(a, b, d), hab, hcd⟩, rfl, rfl⟩
    · intro H
      obtain ⟨⟨⟨a, b, c⟩, hab, hbc⟩, h, h'⟩ :=
        H ⟨(0, 1), by decide⟩ ⟨(0, 0), by decide⟩ rfl
      have e1 : b = 1 := congrArg (fun p => p.1.2) h
      have e2 : c = 0 := congrArg (fun p => p.1.2) h'
      subst e1 e2
      have k : (1 : Fin 2) ≤ 0 := hbc
      exact absurd k (by decide)
    · intro H
      obtain ⟨⟨⟨a, b, c⟩, hab, hbc⟩, h, h'⟩ :=
        H ⟨(0, 1), by decide⟩ ⟨(1, 1), by decide⟩ rfl
      have e1 : b = 0 := congrArg (fun p => p.1.1) h
      have e2 : a = 1 := congrArg (fun p => p.1.1) h'
      subst e1 e2
      have k : (1 : Fin 2) ≤ 0 := hab
      exact absurd k (by decide)
