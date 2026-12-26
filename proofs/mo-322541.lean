import OMAStatements.S_mo_322541
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_322541.main := by
  intro R _ f g hg hf a b
  constructor
  · intro h
    rw [pow_two, Ideal.span_pair_mul_span_pair] at h
    obtain ⟨p, u, hu, h1⟩ := Ideal.mem_span_insert.1 h
    obtain ⟨q, v, hv, h2⟩ := Ideal.mem_span_insert.1 hu
    obtain ⟨s, t, h3⟩ := Ideal.mem_span_pair.1 hv
    have key : f * (a - p * f - (q + s) * g) = g * (t * g - b) := by
      linear_combination h1 + h2 - h3
    obtain ⟨z, hz⟩ := hf _ ⟨_, key⟩
    have hb := hg (t * g - b - f * z) (by
      linear_combination f * hz - key)
    refine ⟨Ideal.mem_span_pair.2 ⟨p, q + s + z, ?_⟩, Ideal.mem_span_pair.2 ⟨-z, t, ?_⟩⟩
    · linear_combination -hz
    · linear_combination hb
  · rintro ⟨ha, hb⟩
    rw [pow_two]
    exact Ideal.add_mem _
      (Ideal.mul_mem_mul ha (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_mul hb (Ideal.subset_span (by simp)))
