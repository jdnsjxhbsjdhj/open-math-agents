import OMAStatements.S_e_planar_euclid_matching

-- The metric and local exchange results in @kent234535's partial statement.
open OMA.S_e_planar_euclid_matching

namespace PlanarFacts

theorem square (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    rw [show x * x = (-x) * (-x) by grind]
    exact Int.mul_nonneg h' h'

theorem definite (p q : Pt) : distSq p q = 0 ↔ p = q := by
  constructor
  · intro h
    unfold distSq at h
    have h₁ := square (p.x - q.x)
    have h₂ := square (p.y - q.y)
    have hx : p.x = q.x := by
      have hx' : (p.x - q.x) * (p.x - q.x) = 0 := by omega
      have := Int.mul_eq_zero.mp hx'
      omega
    have hy : p.y = q.y := by
      have hy' : (p.y - q.y) * (p.y - q.y) = 0 := by omega
      have := Int.mul_eq_zero.mp hy'
      omega
    cases p
    cases q
    simp_all
  · rintro rfl
    simp [distSq]

theorem lagrange (u v : Pt) :
    normSq u * normSq v - dot u v * dot u v = cross u v * cross u v := by
  unfold normSq dot cross
  grind

end PlanarFacts

theorem OMA.solution : type_of% @OMA.S_e_planar_euclid_matching.main := by
  refine ⟨?_, ?_, PlanarFacts.definite, ?_, PlanarFacts.lagrange, ?_, ?_, ?_, ?_⟩
  · intro p q
    unfold distSq
    grind
  · intro p q
    exact Int.add_nonneg (PlanarFacts.square _) (PlanarFacts.square _)
  · intro v p q
    simp only [distSq, shift]
    grind
  · intro u v
    have h := PlanarFacts.lagrange u v
    have hp := PlanarFacts.square (cross u v)
    omega
  · intro a b c d hab hbc hcd
    omega
  · intro w a b c d rest h
    simp only [matchWeight]
    omega
  · intro ms
    induction ms with
    | nil => rfl
    | cons e es ih =>
      rcases e with ⟨a,b⟩
      simp only [endpoints, List.length_cons, ih]
      omega
