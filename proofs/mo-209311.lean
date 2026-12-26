import OMAStatements.S_mo_209311
import Mathlib

open CategoryTheory OMA.S_mo_209311

theorem OMA.solution : type_of% @OMA.S_mo_209311.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ mapObj mapPre hc hid S
    have hcomp : ∀ {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z),
        (mapPre (f ≫ g) : mapObj Z W → mapObj X W) = mapPre f ∘ mapPre g := by
      intro X Y Z W f g
      funext h
      exact hc f g h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X Y s hs Z hZ
      exact hZ s hs
    · intro X Y Z f g hf hg T hT
      beta_reduce
      rw [hcomp]
      exact (hf T hT).comp (hg T hT)
    · intro X Y Z f g hf hfg T hT
      have h := hfg T hT
      beta_reduce at h
      rw [hcomp] at h
      exact (Function.Bijective.of_comp_iff' (hf T hT) _).1 h
    · intro X Y Z f g hg hfg T hT
      have h := hfg T hT
      beta_reduce at h
      rw [hcomp] at h
      exact (Function.Bijective.of_comp_iff _ (hg T hT)).1 h
    · rintro A B A' B' f g ⟨iA, rA, iB, rB, hA, hB, h1, h2⟩ hg T hT
      obtain ⟨gi, gs⟩ := hg T hT
      constructor
      · intro x y hxy
        beta_reduce at hxy
        have h3 : mapPre rB x = mapPre rB y := by
          apply gi
          beta_reduce
          rw [← hc, ← hc, h2, hc, hc, hxy]
        have h4 := congrArg (mapPre iB) h3
        rwa [← hc, ← hc, hB, hid, hid] at h4
      · intro a
        obtain ⟨b, hb⟩ := gs (mapPre rA a)
        refine ⟨mapPre iB b, ?_⟩
        beta_reduce at hb ⊢
        rw [← hc, h1, hc, hb, ← hc, hA, hid]
  · intro C _ mapObj mapPre S₁ S₂ h X Y f
    exact ⟨fun H Z hZ => H Z ((h Z).2 hZ), fun H Z hZ => H Z ((h Z).1 hZ)⟩
  · intro C _ mapObj mapPre S₁ S₂ h Z hZ X Y s hs
    exact (h s).2 (fun T hT => hT s hs) Z hZ
  · intro C _ M₁ M₂
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · rw [M₁.fib_iff_rlp]
        intro A B f hw hcf
        have h := h2 f ⟨hw, hcf⟩
        exact (M₂.fib_iff_rlp p).1 hp f h.1 h.2
      · rw [M₁.acfib_iff_rlp]
        intro A B f hcf
        exact (M₂.acfib_iff_rlp p).1 hp f (h1 f hcf)
    · rintro ⟨h1, h2⟩
      refine ⟨fun f hf => ?_, fun f hf => ?_⟩
      · rw [M₂.cof_iff_llp]
        intro X Y p hw hp
        have h := h2 p ⟨hw, hp⟩
        exact (M₁.cof_iff_llp f).1 hf p h.1 h.2
      · rw [M₂.accof_iff_llp]
        intro X Y p hp
        exact (M₁.accof_iff_llp f).1 hf p (h1 p hp)
