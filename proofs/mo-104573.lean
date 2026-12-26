import OMAStatements.S_mo_104573
import Mathlib

open OMA.S_mo_104573

theorem OMA.solution : type_of% @OMA.S_mo_104573.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h p
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [heisMul] <;> ring_nf <;> try trivial
  · intro p
    exact ⟨by simp [contactForm, vecX],
      by simp [contactForm, vecY],
      by simp [contactForm, vecZ]⟩
  · intro g p
    exact ⟨by simp [leftPush, vecX, heisMul]; ring,
      by simp [leftPush, vecY, heisMul]; ring,
      by simp [leftPush, vecZ]⟩
  · intro x y fxy fxz fyz fzz fz
    ring
