import OMAStatements.S_mo_132679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_132679.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro v φ
    exact ⟨Classical.em _, fun h => ⟨h, h⟩⟩
  · refine ⟨fun n => ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom,
      fun n => Classical.em _, ?_⟩
    rintro f ⟨hf, h⟩
    apply ComputablePred.halting_problem 0
    rw [ComputablePred.computable_iff]
    refine ⟨fun c => f (Encodable.encode c), hf.comp Computable.encode, ?_⟩
    funext c
    have hc := h (Encodable.encode c)
    simp only [Denumerable.ofNat_encode] at hc
    apply propext
    constructor
    · intro hd
      by_contra hn
      exact hc.2 (by simpa using hn) hd
    · intro ht
      exact hc.1 ht
  · refine ⟨id, fun P Q e => ?_⟩
    exact (Classical.em _).symm
  · intro σ h
    cases hs : σ true false with
    | true =>
      have := h True False true false
      simp [hs] at this
    | false =>
      have := h False True true false
      simp [hs] at this
  · rintro Prov ⟨g, hg, hP⟩ hs
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hg
    have key : ¬ (c.eval (Encodable.encode c)).Dom := by
      intro hd
      refine hs c ((hP _).2 ?_) hd
      rw [← hc]
      exact hd
    refine ⟨c, key, fun hp => key ?_⟩
    rw [hc]
    exact (hP _).1 hp
