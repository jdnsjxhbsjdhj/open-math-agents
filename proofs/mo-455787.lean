import OMAStatements.S_mo_455787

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

private lemma yoneda_iso {O : OMA.S_mo_455787.FusionOperad}
    {X Y : O.Obj} {P : O.Obj → Type} {mapP : ∀ {W W'}, O.Hom W W' → P W → P W'}
    (eX : ∀ W, O.Hom X W ≃ P W)
    (hX : ∀ {W W'} (g : O.Hom W W') (f : O.Hom X W), eX W' (O.comp g f) = mapP g (eX W f))
    (eY : ∀ W, O.Hom Y W ≃ P W)
    (hY : ∀ {W W'} (g : O.Hom W W') (f : O.Hom Y W), eY W' (O.comp g f) = mapP g (eY W f)) :
    ∃ (u : O.Hom X Y) (uinv : O.Hom Y X),
      O.comp uinv u = O.id X ∧ O.comp u uinv = O.id Y := by
  let u : O.Hom X Y := (eX Y).symm (eY Y (O.id Y))
  let uinv : O.Hom Y X := (eY X).symm (eX X (O.id X))
  refine ⟨u, uinv, ?_, ?_⟩
  · apply (eX X).injective
    rw [hX uinv u]
    have hu : eX Y u = eY Y (O.id Y) := Equiv.apply_symm_apply _ _
    rw [hu, ← hY uinv (O.id Y), O.comp_id]
    exact Equiv.apply_symm_apply _ _
  · apply (eY Y).injective
    rw [hY u uinv]
    have huinv : eY X uinv = eX X (O.id X) := Equiv.apply_symm_apply _ _
    rw [huinv, ← hX u (O.id X), O.comp_id]
    exact Equiv.apply_symm_apply _ _

theorem OMA.solution : type_of% @OMA.S_mo_455787.main := by
  intro O
  refine ⟨?_, ?_, ?_⟩
  · intro M N
    exact yoneda_iso
      (O := O) (P := O.Inter M N) (mapP := O.mapOut)
      (O.rep M N) (O.rep_nat)
      (fun W => (O.rep N M W).trans (O.symm N M W))
      (fun g f => by simp [Equiv.trans_apply, O.rep_nat, O.symm_nat])
  · intro M1 M2 M3
    exact yoneda_iso
      (O := O) (P := O.Tern M1 M2 M3) (mapP := O.mapTern)
      (fun W => (O.rep (O.F M1 M2) M3 W).trans (O.assocL M1 M2 M3 W).symm)
      (fun g f => by
        apply (O.assocL M1 M2 M3 _).injective
        simp [Equiv.trans_apply, O.rep_nat, O.assocL_nat])
      (fun W => (O.rep M1 (O.F M2 M3) W).trans (O.assocR M1 M2 M3 W).symm)
      (fun g f => by
        apply (O.assocR M1 M2 M3 _).injective
        simp [Equiv.trans_apply, O.rep_nat, O.assocR_nat])
  · intro M N X e he
    exact yoneda_iso
      (O := O) (P := O.Inter M N) (mapP := O.mapOut)
      (O.rep M N) (O.rep_nat) e he
