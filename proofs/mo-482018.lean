import OMAStatements.S_mo_482018

theorem OMA.solution : type_of% @OMA.S_mo_482018.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ g h hgh
    let reg : OMA.S_mo_482018.GRep G :=
      { carrier := G
        act := (· * ·)
        act_one := one_mul
        act_mul := mul_assoc }
    have hreg := congr_arg (fun a => (a.app reg) 1) hgh
    simpa [OMA.S_mo_482018.eta, reg] using hreg
  · intro G H _ _ e
    let pullG : OMA.S_mo_482018.GRep H → OMA.S_mo_482018.GRep G := fun V =>
      { carrier := V.carrier
        act := fun g x => V.act (e g) x
        act_one := fun x => by rw [map_one, V.act_one]
        act_mul := fun g h x => by rw [map_mul, V.act_mul] }
    let pullH : OMA.S_mo_482018.GRep G → OMA.S_mo_482018.GRep H := fun W =>
      { carrier := W.carrier
        act := fun h x => W.act (e.symm h) x
        act_one := fun x => by rw [map_one, W.act_one]
        act_mul := fun h1 h2 x => by rw [map_mul, W.act_mul] }
    refine ⟨{
      toFun := fun a =>
        { app := fun V => a.app (pullG V)
          natural := fun {V W} f x =>
            a.natural (V := pullG V) (W := pullG W)
              ⟨f.toFun, fun g y => f.map_act (e g) y⟩ x }
      invFun := fun b =>
        { app := fun W => b.app (pullH W)
          natural := fun {W Z} f x =>
            b.natural (V := pullH W) (W := pullH Z)
              ⟨f.toFun, fun h y => f.map_act (e.symm h) y⟩ x }
      left_inv := fun a => by
        cases a with
        | mk app nat =>
          change OMA.S_mo_482018.FiberAut.mk (fun W => app (pullG (pullH W))) _ =
                 OMA.S_mo_482018.FiberAut.mk app nat
          congr 1
          funext W
          ext x
          have hn := nat (V := W) (W := pullG (pullH W))
            ⟨id, fun g y => by
              change W.act g y = W.act (e.symm (e g)) y
              rw [e.symm_apply_apply]⟩ x
          exact hn.symm
      right_inv := fun b => by
        cases b with
        | mk app nat =>
          change OMA.S_mo_482018.FiberAut.mk (fun V => app (pullH (pullG V))) _ =
                 OMA.S_mo_482018.FiberAut.mk app nat
          congr 1
          funext V
          ext x
          have hn := nat (V := V) (W := pullH (pullG V))
            ⟨id, fun h y => by
              change V.act h y = V.act (e (e.symm h)) y
              rw [e.apply_symm_apply]⟩ x
          exact hn.symm
      map_mul' := fun a b => by
        cases a; cases b
        rfl }⟩
  · intro G A _ _ f
    refine ⟨Abelianization.lift f, ?_, ?_⟩
    · ext g
      simp
    · intro g hg
      ext x
      exact Abelianization.lift_unique f g (fun y => DFunLike.congr_fun hg y)
  · intro A B C _ _ _ e1 e2 x
    rfl
