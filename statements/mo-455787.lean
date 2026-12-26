import Mathlib

/-!
Source: https://mathoverflow.net/questions/455787
Credit: @Kay0k1

Operadic representability theorem for fusion products of vertex / chiral algebra
modules: given a symmetric colored operad / multicategory with binary
intertwining operators Inter(M, N; W) and ternary operations Tern(M1, M2, M3; W)
satisfying the genus-0 factorization isomorphisms
  Tern(M1, M2, M3; W) = Inter(F M1 M2, M3; W) = Inter(M1, F M2 M3; W),
if every binary functor Inter(M, N; -) is represented by a fusion product F M N
(with natural bijection Hom(F M N, W) = Inter(M, N; W)), then:
1. Uniqueness: any two fusion products of (M, N) are canonically isomorphic.
2. Symmetry (braiding): there is a canonical isomorphism F M N = F N M.
3. Associativity: there is a canonical isomorphism
   F (F M1 M2) M3 = F M1 (F M2 M3) compatible with ternary intertwining operators.
-/

namespace OMA.S_mo_455787

structure FusionOperad where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  Inter : Obj → Obj → Obj → Type
  Tern : Obj → Obj → Obj → Obj → Type
  F : Obj → Obj → Obj
  rep : ∀ M N W, Hom (F M N) W ≃ Inter M N W
  mapOut : ∀ {M N W W'}, Hom W W' → Inter M N W → Inter M N W'
  rep_nat : ∀ {M N W W'} (g : Hom W W') (f : Hom (F M N) W),
    rep M N W' (comp g f) = mapOut g (rep M N W f)
  symm : ∀ M N W, Inter M N W ≃ Inter N M W
  symm_nat : ∀ {M N W W'} (g : Hom W W') (u : Inter M N W),
    symm M N W' (mapOut g u) = mapOut g (symm M N W u)
  assocL : ∀ M1 M2 M3 W, Tern M1 M2 M3 W ≃ Inter (F M1 M2) M3 W
  assocR : ∀ M1 M2 M3 W, Tern M1 M2 M3 W ≃ Inter M1 (F M2 M3) W
  mapTern : ∀ {M1 M2 M3 W W'}, Hom W W' → Tern M1 M2 M3 W → Tern M1 M2 M3 W'
  assocL_nat : ∀ {M1 M2 M3 W W'} (g : Hom W W') (t : Tern M1 M2 M3 W),
    assocL M1 M2 M3 W' (mapTern g t) = mapOut g (assocL M1 M2 M3 W t)
  assocR_nat : ∀ {M1 M2 M3 W W'} (g : Hom W W') (t : Tern M1 M2 M3 W),
    assocR M1 M2 M3 W' (mapTern g t) = mapOut g (assocR M1 M2 M3 W t)

theorem main :
  ∀ (O : FusionOperad),
    (∀ M N : O.Obj,
      ∃ (b : O.Hom (O.F M N) (O.F N M)) (binv : O.Hom (O.F N M) (O.F M N)),
        O.comp binv b = O.id (O.F M N) ∧ O.comp b binv = O.id (O.F N M)) ∧
    (∀ M1 M2 M3 : O.Obj,
      ∃ (a : O.Hom (O.F (O.F M1 M2) M3) (O.F M1 (O.F M2 M3)))
        (ainv : O.Hom (O.F M1 (O.F M2 M3)) (O.F (O.F M1 M2) M3)),
        O.comp ainv a = O.id (O.F (O.F M1 M2) M3) ∧
        O.comp a ainv = O.id (O.F M1 (O.F M2 M3))) ∧
    (∀ (M N X : O.Obj) (e : ∀ W, O.Hom X W ≃ O.Inter M N W)
       (he : ∀ {W W'} (g : O.Hom W W') (f : O.Hom X W), e W' (O.comp g f) = O.mapOut g (e W f)),
      ∃ (u : O.Hom (O.F M N) X) (uinv : O.Hom X (O.F M N)),
        O.comp uinv u = O.id (O.F M N) ∧ O.comp u uinv = O.id X) := by
  sorry

end OMA.S_mo_455787
