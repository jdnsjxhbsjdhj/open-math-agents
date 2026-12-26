import OMAStatements.S_mo_325883
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_325883.main := by
  constructor
  · intro G _ N I hinv hconst
    dsimp only
    have hleft : ∀ (φ : G → ℂ) (n g : G), n ∈ N →
        I (fun x : N ↦ φ ((x : G) * (n * g))) = I (fun x : N ↦ φ ((x : G) * g)) := by
      intro φ n g hn
      have := hinv ⟨n, hn⟩ (fun x : N ↦ φ ((x : G) * g))
      simpa [mul_assoc] using this
    have hfix : ∀ φ : G → ℂ, (∀ n g, n ∈ N → φ (n * g) = φ g) →
        (fun g ↦ I (fun x : N ↦ φ ((x : G) * g))) = φ := by
      intro φ hφ
      funext g
      rw [show (fun x : N ↦ φ ((x : G) * g)) = (fun _ : N ↦ φ g) by
        funext x; exact hφ x.1 g x.2]
      exact hconst (φ g)
    refine ⟨hleft, hfix, fun φ ↦ hfix (fun y ↦ I (fun z : N ↦ φ ((z : G) * y))) (hleft φ), fun φ ↦ ?_⟩
    funext g
    change I (fun x : N ↦ φ ((x : G) * g) - I (fun z : N ↦ φ ((z : G) * ((x : G) * g)))) = 0
    rw [show (fun x : N ↦ φ ((x : G) * g) - I (fun z : N ↦ φ ((z : G) * ((x : G) * g)))) =
        (fun x : N ↦ φ ((x : G) * g)) - (fun x : N ↦ I (fun z : N ↦ φ ((z : G) * ((x : G) * g)))) by
      funext x; rfl, map_sub]
    have hid := congrFun (hfix (fun y ↦ I (fun z : N ↦ φ ((z : G) * y))) (hleft φ)) g
    exact sub_eq_zero.mpr hid.symm
  · intro R _ p q A A' D D' B hAA' _ hDD' _
    simp [Matrix.fromBlocks_multiply, hAA', hDD']
