import OMAStatements.S_arxiv_2406_10516
import Mathlib

section

open OMA.S_arxiv_2406_10516
open scoped TensorProduct

variable {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
  {grA : ℕ → Submodule ℚ A} {grB : ℕ → Submodule ℚ B} {d : ℕ} (π : ForgetfulData grA grB d)

/-- The pullback of a forgetful map has trivial kernel. -/
lemma I (a) (h : π.pull a = 0) : a = 0 := by
  simpa [π.hcoeff, h] using (π.hsection a).symm

/-- The pullback of a class pairing to zero in degree `d` pairs to zero in degree `d + 2`. -/
lemma P (hB : ∀ i j a b, a ∈ grB i → b ∈ grB j → a * b ∈ grB (i + j)) {k β} (hk : k ≤ d)
    (hβ : β ∈ grA k) (hp : ∀ γ ∈ grA (d - k), β * γ = 0) (δ) (hδ : δ ∈ grB (d + 2 - k)) :
    π.pull β * δ = 0 :=
  π.hsocle_inj _ ((by omega : k + (d + 2 - k) = d + 2) ▸ hB _ _ _ _ (π.hpull_deg k β hβ) hδ)
    (π.hproj β δ ▸ hp _ (π.hpush_deg _ _ (Nat.sub_add_comm hk ▸ hδ)))

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_10516.main := by
  -- Part 4 iterates Part 2 (the hole `?h`) along the chain of forgetful maps.
  refine ⟨?_, ?h, ?_, fun _ _ _ _ _ πs hm h m => m.rec h fun m => (?h _ _ _ _ _ (πs m) (hm _) (hm _)).2.2⟩
  · -- Part 1: Schur's lemma, since 1-dimensional spaces are simple modules
    intro _ _ _ _ _ _ _ _ _ hU hV ⟨u, hu⟩
    rw [← isSimpleModule_iff_finrank_eq_one] at hU hV
    exact LinearMap.bijective_of_ne_zero fun h => hu (h ▸ rfl)
  · -- Part 2: lem:increasemarkings
    exact fun _ _ _ _ _ _ _ _ _ π _ hB => ⟨(injective_iff_map_eq_zero _).2 (I π),
      fun k hk β hβ hne hp => ⟨π.hpull_deg k β hβ, hne ∘ I π _, P π hB hk hβ hp⟩,
      mt fun hg k hk β hβ hp => I π _ (hg k (by omega) _ (π.hpull_deg k β hβ) (P π hB hk hβ hp))⟩
  · -- Part 3: lem:increasegenus
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d π hm hv _ _ _ _ p hd hφ hs h1 h24 hk
    refine mt fun hg k hk' β hβ hp => I π _ ?_
    have hα := π.hpull_deg k β hβ
    have hw := hg _ (by omega) _ (hd _ _ hα) fun ζ hζ => by
      obtain ⟨γ₁, h₁, γ₂, h₂, e⟩ := hk k hk' ζ (by simpa using hζ)
      have := hm _ _ _ _ hα h₁
      simp [show k + (d + 4 - k) = d + 4 by omega, hv] at this
      simp [hφ, e, mul_add, this, P π hm hk' hβ hp _ h₂]
    simpa [hw, h1, h24, TensorProduct.tmul_neg] using congrArg p (hs (π.pull β))

end
