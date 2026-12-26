import OMAStatements.S_mo_484191

open OMA.S_mo_484191

theorem OMA.solution : type_of% @OMA.S_mo_484191.main := by
  have classify (f : (ℂ × ℂ) →ₗ[ℂ] ℂ) (h : Mult f) :
      (∀ x, f x = 0) ∨ (∀ x, f x = x.1) ∨ (∀ x, f x = x.2) := by
    have expand (x : ℂ × ℂ) :
        f x = x.1 * f (1, 0) + x.2 * f (0, 1) := by
      have e : x = x.1 • ((1, 0) : ℂ × ℂ) + x.2 • ((0, 1) : ℂ × ℂ) := by
        ext <;> simp
      calc
        f x = _ := congrArg f e
        _ = _ := by rw [map_add, map_smul, map_smul]; rfl
    have idem (x : ℂ × ℂ) (hx : x * x = x) : f x = 0 ∨ f x = 1 := by
      have e : f x * (f x - 1) = 0 := by rw [mul_sub, ← h, hx, mul_one, sub_self]
      exact (mul_eq_zero.mp e).imp_right sub_eq_zero.mp
    have z : f (1, 0) * f (0, 1) = 0 := by
      rw [← h, show ((1, 0) : ℂ × ℂ) * (0, 1) = 0 by ext <;> simp, map_zero]
    rcases idem (1, 0) (by ext <;> simp) with a | a
    · rcases idem (0, 1) (by ext <;> simp) with b | b
      · exact Or.inl fun x => by rw [expand, a, b]; simp
      · exact Or.inr (Or.inr fun x => by rw [expand, a, b]; simp)
    · rw [a, one_mul] at z
      exact Or.inr (Or.inl fun x => by rw [expand, a, z]; simp)
  refine ⟨classify, ?_⟩
  rintro ⟨s,t,r,p,q,hr,hp,hq,rs,rt,ps,pt,qs,qt⟩
  have nonzero (f : (ℂ × ℂ) →ₗ[ℂ] ℂ) (h : Mult f) (x) (hx : f x = 1) :
      (∀ z, f z = z.1) ∨ (∀ z, f z = z.2) :=
    (classify f h).resolve_left fun hz => zero_ne_one ((hz x).symm.trans hx)
  have a := rs 1
  have b := rt 1
  have c := ps 1
  have d := pt 1
  have e := qs 1
  have g := qt 1
  rcases nonzero r hr _ a with R | R <;>
    rcases nonzero p hp _ c with P | P <;>
    rcases nonzero q hq _ g with Q | Q <;>
    simp only [R, P, Q] at a b c d e g <;> grind
