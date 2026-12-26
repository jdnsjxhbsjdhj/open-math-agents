import Mathlib

/-!
# Finite-dimensional spectral sequence E_1-degeneration and Frolicher inequality

Source: https://mathoverflow.net/questions/374278
Credit: @Kay0k1

The Hodge-to-de Rham spectral sequence of a proper smooth variety X over a field k degenerates
at E_1 iff all differentials d_r (r >= 1) vanish, equivalently (in finite dimensions) iff the
Frolicher inequality dim H_dR^n <= sum_{p+q=n} dim E_1^{p,q} is an equality.
We formalize a clean finite-dimensional cohomological differential-space step (modeling a single
page transition E_r -> E_{r+1} = ker(d_out) / im(d_in)) and prove:
1. Exact rank-nullity dimension drop formula for any cochain pair
   A --f--> B --g--> C with g ∘ f = 0:
     finrank(ker g / im f) + finrank(im g) + finrank(im f) = finrank(B),
   so finrank(H(B)) <= finrank(B), with equality iff f = 0 ∧ g = 0.
2. Pagewise total-dimension drop for a finite-dimensional differential space (V, d) with
   d ∘ d = 0:
     finrank(H(V)) + 2 * finrank(im d) = finrank(V),
   so finrank(H(V)) <= finrank(V), equality holds iff d = 0, and d != 0 forces
   finrank(H(V)) + 2 <= finrank(V).
3. Multi-page Frolicher inequality and E_1-degeneration equivalence: for any finite sequence
   of R >= 1 pages represented by their dimensions and differential ranks (linked by
   dim E_{r+1} = dim H(E_r)),
     dim E_end <= dim E_1,
   equality holds iff every differential d_r = 0, and any nonzero differential forces
   dim E_end + 2 <= dim E_1.

Scope: proves the exact finite-dimensional homological algebra of E_1-degeneration, the
Frolicher inequality, and the strict dimension drop forced by any nonzero higher differential.
Does not construct a specific proper smooth variety in characteristic p whose Hodge-to-de Rham
spectral sequence fails to degenerate at E_1 (nor formalize Deligne-Illusie W_2-lifting).
-/

namespace OMA.S_mo_374278

theorem main :
    -- (1) Exact rank-nullity cohomology drop formula for any cochain pair A -> B -> C
    (∀ (k A B C : Type) [Field k]
      [AddCommGroup A] [Module k A]
      [AddCommGroup B] [Module k B] [Module.Finite k B]
      [AddCommGroup C] [Module k C]
      (f : A →ₗ[k] B) (g : B →ₗ[k] C),
      g.comp f = 0 →
      let H := LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype
      Module.finrank k H + Module.finrank k (LinearMap.range f) +
        Module.finrank k (LinearMap.range g) = Module.finrank k B ∧
      Module.finrank k H ≤ Module.finrank k B ∧
      (Module.finrank k H = Module.finrank k B ↔ f = 0 ∧ g = 0)) ∧
    -- (2) Single-page cohomology drop for a finite-dimensional differential space (V, d)
    (∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
      (d : V →ₗ[k] V), d.comp d = 0 →
      let H := LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype
      Module.finrank k H + 2 * Module.finrank k (LinearMap.range d) = Module.finrank k V ∧
      Module.finrank k H ≤ Module.finrank k V ∧
      (Module.finrank k H = Module.finrank k V ↔ d = 0) ∧
      (d ≠ 0 → Module.finrank k H + 2 ≤ Module.finrank k V)) ∧
    -- (3) Multi-page Frolicher inequality and E_1-degeneration criterion
    (∀ (R : ℕ) (hR : 0 < R) (dimV dimH rankD : Fin R → ℕ),
      (∀ i : Fin R, dimH i + 2 * rankD i = dimV i) →
      (∀ i : Fin R, (h : i.val + 1 < R) → dimV ⟨i.val + 1, h⟩ = dimH i) →
      let dimEnd := dimH ⟨R - 1, by omega⟩
      dimEnd ≤ dimV ⟨0, hR⟩ ∧
      (dimEnd = dimV ⟨0, hR⟩ ↔ ∀ i : Fin R, rankD i = 0) ∧
      ((∃ i : Fin R, 0 < rankD i) → dimEnd + 2 ≤ dimV ⟨0, hR⟩)) := by
  sorry

end OMA.S_mo_374278
