import OMAStatements.S_mo_182276

/-!
# Mapping class group versus Out of pi_1 for lens spaces

Source: https://mathoverflow.net/questions/182276
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The question asks for which closed 3-manifolds the natural map from the mapping class group
to Out(pi_1) is injective or surjective. Scope formalized here: the arithmetic obstruction to
surjectivity for lens spaces L(p, q). There pi_1 = Z/p, Out(pi_1) = (Z/p)^x, and a self homotopy
equivalence inducing multiplication by u has degree u^2 q q^(-1) = u^2, so u is realizable only
if u^2 = 1 or u^2 = -1. main proves: for every prime p >= 7 there is a unit u of ZMod p with
u^2 different from 1 and from -1 (so the map is not surjective for every lens space with
pi_1 = Z/p, p >= 7 prime), while for p = 5 every unit passes this test. The topological input
(degree formula for maps of lens spaces) is classical and is not formalized.
-/

open OMA.S_mo_182276

theorem OMA.solution : type_of% @OMA.S_mo_182276.main := by
  refine ⟨?_, by decide⟩
  intro p hp h7
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp]
  have key : g ^ 4 ≠ 1 := by
    intro h4
    have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one h4
    rw [hord] at hdvd
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  refine ⟨g, ?_, ?_⟩
  · intro h
    apply key
    have : g ^ 4 = (g ^ 2) ^ 2 := by group
    rw [this, h]; simp
  · intro h
    apply key
    have : g ^ 4 = (g ^ 2) ^ 2 := by group
    rw [this, h]; simp
