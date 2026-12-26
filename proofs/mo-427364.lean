import OMAStatements.S_mo_427364

/-!
# Split torus classes span: Manin unimodular symbols connect all cusps

Source: https://mathoverflow.net/questions/427364
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The question asks for the span of homology classes of tori in locally symmetric spaces, and
recalls that for GL_2 the split torus classes (modular symbols) generate. Scope formalized here:
the GL_2 split case over Z. Cusps are coprime integer pairs (a, c) (the fraction a / c, with
(1, 0) infinity); two cusps are adjacent when their determinant is 1 or -1, i.e. when they are
the endpoints of a GL_2(Z)-translate of the split torus geodesic from 0 to infinity.
main proves Manin's continued fraction lemma: every cusp is joined to infinity by a finite chain
of adjacent cusps. Hence every modular symbol is an integral combination of translates of the
split torus class. Higher rank groups and anisotropic tori are not treated.
-/

open OMA.S_mo_427364

theorem OMA.solution : type_of% @OMA.S_mo_427364.main := by
  have key : ∀ n : ℕ, ∀ a c : ℤ, c.natAbs = n → IsCoprime a c →
      Relation.ReflTransGen adj ((1 : ℤ), (0 : ℤ)) (a, c) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a c hn hco
      by_cases hc : c = 0
      · subst hc
        obtain ⟨x, y, hxy⟩ := hco
        have hu : IsUnit a := by
          refine IsUnit.of_mul_eq_one x ?_
          linarith
        rcases Int.isUnit_iff.1 hu with ha | ha
        · subst ha; exact Relation.ReflTransGen.refl
        · subst ha
          have s1 : adj ((1 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ)) := by left; norm_num
          have s2 : adj ((0 : ℤ), (1 : ℤ)) ((-1 : ℤ), (0 : ℤ)) := by left; norm_num
          exact (Relation.ReflTransGen.single s1).tail s2
      · obtain ⟨x, y, hxy⟩ := hco
        have hd1 : 0 ≤ x % c := Int.emod_nonneg x hc
        have hd2 : x % c < |c| := Int.emod_lt_abs x hc
        have hdiv : c * (x / c) + x % c = x := Int.mul_ediv_add_emod x c
        have hdet : (x % c) * a + (y + a * (x / c)) * c = 1 := by
          have : (x % c) * a + (y + a * (x / c)) * c = (c * (x / c) + x % c) * a + y * c := by ring
          rw [this, hdiv]; exact hxy
        have hco' : IsCoprime (-(y + a * (x / c))) (x % c) := ⟨-c, a, by linarith⟩
        have hlt : (x % c).natAbs < n := by
          rw [← hn]
          have : ((x % c).natAbs : ℤ) < (c.natAbs : ℤ) := by
            rw [Int.natAbs_of_nonneg hd1, Int.natCast_natAbs]; exact hd2
          exact_mod_cast this
        have hchain := ih _ hlt (-(y + a * (x / c))) (x % c) rfl hco'
        refine hchain.tail ?_
        right
        show -(y + a * (x / c)) * c - (x % c) * a = -1
        linarith
  intro a c h
  exact key _ a c rfl h
