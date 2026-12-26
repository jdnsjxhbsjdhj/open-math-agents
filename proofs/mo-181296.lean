import OMAStatements.S_mo_181296

open OMA.S_mo_181296 CategoryTheory

/- Reduced special fiber criterion for a projective hypersurface chart such as xy = pz². If reduction gives the product of two distinct prime factors, the principal ideal is radical and is the intersection of the component ideals. This concerns reducedness on such charts only. Construction for an arbitrary local ring and smoothness are outside scope. -/

theorem OMA.solution : type_of% @OMA.S_mo_181296.main := by
  intro R _ _ x y px py distinct
  have both : ∀ z : R, x*y ∣ z ↔ x ∣ z ∧ y ∣ z := by
    intro z
    constructor
    · intro h
      exact ⟨dvd_trans (dvd_mul_right x y) h, dvd_trans (dvd_mul_left y x) h⟩
    · rintro ⟨⟨a, rfl⟩, h⟩
      obtain ⟨b, hb⟩ := (py.dvd_or_dvd h).resolve_left distinct
      exact ⟨b, by rw [hb, mul_assoc]⟩
  constructor
  · ext z
    change z ∈ Ideal.span ({x*y} : Set R) ↔
      z ∈ Ideal.span ({x} : Set R) ∧ z ∈ Ideal.span ({y} : Set R)
    simp only [Ideal.mem_span_singleton, both]
  · intro z n h
    rw [Ideal.mem_span_singleton, both] at h ⊢
    exact ⟨px.dvd_of_dvd_pow h.1, py.dvd_of_dvd_pow h.2⟩
