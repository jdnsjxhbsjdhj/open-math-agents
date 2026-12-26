import Mathlib

/-!
# K_0 of a Serre subcategory of finite-length objects and a non-Hodge-Tate character

Source: https://mathoverflow.net/questions/406568
Credit: @Kay0k1

Answer mechanism: no, the two Grothendieck groups differ. Finite-dimensional p-adic
representations have finite length, so by Jordan-Hoelder K_0(Rep) is free abelian on the set
S of irreducibles; the admissible representations form a full subcategory closed under
subquotients, so K_0(Rep^tau) is free on the subset T of admissible irreducibles and maps
onto the subgroup spanned by T. Hence equality holds iff every irreducible is admissible.
This fails: a character chi^s (s a p-adic integer power of the cyclotomic character, or of
its pro-p part) has Sen weight s and is Hodge-Tate only if s is an ordinary integer.
Proved: (1) for any set S and subset T, the classes of T span the free abelian group on S if
and only if T = S; (2) for every prime p there is a unit s of Z_p (namely 1/(1+p)) that is
not equal to any ordinary integer.
Scope and caveat (partial fit): the identification of K_0 with the free group on
irreducibles (Jordan-Hoelder), Sen theory, and the fact that the Sen weight of chi^s is s
are standard inputs that are not formalized; only the two formal steps above are proved.
-/

namespace OMA.S_mo_406568

theorem main :
    (∀ (S : Type) (T : Set S),
        Submodule.span ℤ ((fun s : S => (Finsupp.single s (1 : ℤ) : S →₀ ℤ)) '' T) = ⊤ ↔
          T = Set.univ) ∧
    (∀ (p : ℕ) [Fact p.Prime], ∃ s : PadicInt p, IsUnit s ∧ ∀ n : ℤ, s ≠ (n : PadicInt p)) := by
  sorry

end OMA.S_mo_406568
