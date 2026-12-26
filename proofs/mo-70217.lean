import OMAStatements.S_mo_70217

open OMA.S_mo_70217

private lemma ab_add_neg_cancel_right (A : AbGrp) (a b : A.carrier) :
    A.add (A.add a b) (A.neg b) = a := by
  rw [A.add_assoc, A.add_comm b (A.neg b), A.add_left_neg, A.add_zero]

private lemma ab_sub_eq_zero (A : AbGrp) {a b : A.carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  calc
    a = A.add a A.zero := (A.add_zero a).symm
    _ = A.add a (A.add (A.neg b) b) := by rw [A.add_left_neg]
    _ = A.add (A.add a (A.neg b)) b := by rw [← A.add_assoc]
    _ = A.add A.zero b := by rw [h]
    _ = b := A.zero_add b

private lemma ab_map_neg {A B : AbGrp} (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
    rw [← f.map_add, A.add_left_neg, f.map_zero]
  calc
    f.toFun (A.neg a)
        = B.add (f.toFun (A.neg a)) B.zero := (B.add_zero _).symm
    _ = B.add (f.toFun (A.neg a)) (B.add (f.toFun a) (B.neg (f.toFun a))) := by
          rw [B.add_comm (f.toFun a), B.add_left_neg]
    _ = B.add (B.add (f.toFun (A.neg a)) (f.toFun a)) (B.neg (f.toFun a)) := by
          rw [← B.add_assoc]
    _ = B.add B.zero (B.neg (f.toFun a)) := by rw [h]
    _ = B.neg (f.toFun a) := B.zero_add _

private lemma ab_add_right_cancel (A : AbGrp) {a b c : A.carrier}
    (h : A.add a c = A.add b c) : a = b := by
  have h' := congrArg (fun t => A.add t (A.neg c)) h
  simpa [ab_add_neg_cancel_right] using h'

theorem OMA.solution : type_of% @OMA.S_mo_70217.main := by
  constructor
  · -- Part 1: K₀ ≅ Z ⊕ Cl
    intro D
    have hker : ∀ x : D.K0.carrier,
        D.rk.toFun (D.K0.add x (D.K0.neg (D.sec.toFun (D.rk.toFun x)))) = D.Z.zero := by
      intro x
      rw [D.rk.map_add, ab_map_neg D.rk, D.rk_sec, D.Z.add_comm]
      exact D.Z.add_left_neg (D.rk.toFun x)
    let clPart : D.K0.carrier → D.Cl.carrier :=
      fun x => Classical.choose (D.exact_incl_rk _ (hker x))
    have hclPart : ∀ x,
        D.incl.toFun (clPart x) = D.K0.add x (D.K0.neg (D.sec.toFun (D.rk.toFun x))) :=
      fun x => Classical.choose_spec (D.exact_incl_rk _ (hker x))
    have hcl_zero : clPart D.K0.zero = D.Cl.zero := by
      apply D.incl_inj
      rw [hclPart, D.rk.map_zero, D.sec.map_zero, D.incl.map_zero]
      have hneg0 : D.K0.neg D.K0.zero = D.K0.zero := by
        calc
          D.K0.neg D.K0.zero = D.K0.add (D.K0.neg D.K0.zero) D.K0.zero := (D.K0.add_zero _).symm
          _ = D.K0.zero := D.K0.add_left_neg D.K0.zero
      rw [hneg0, D.K0.add_zero]
    have hcl_add : ∀ a b : D.K0.carrier,
        clPart (D.K0.add a b) = D.Cl.add (clPart a) (clPart b) := by
      intro a b
      apply D.incl_inj
      rw [D.incl.map_add, hclPart, hclPart, hclPart]
      rw [D.rk.map_add, D.sec.map_add]
      have hneg_add : ∀ u v : D.K0.carrier,
          D.K0.neg (D.K0.add u v) = D.K0.add (D.K0.neg u) (D.K0.neg v) := by
        intro u v
        apply ab_add_right_cancel D.K0 (c := D.K0.add u v)
        rw [D.K0.add_left_neg]
        apply Eq.symm
        calc
          D.K0.add (D.K0.add (D.K0.neg u) (D.K0.neg v)) (D.K0.add u v)
              = D.K0.add (D.K0.neg u) (D.K0.add (D.K0.neg v) (D.K0.add u v)) :=
                D.K0.add_assoc _ _ _
          _ = D.K0.add (D.K0.neg u) (D.K0.add (D.K0.neg v) (D.K0.add v u)) := by
                rw [D.K0.add_comm u v]
          _ = D.K0.add (D.K0.neg u) (D.K0.add (D.K0.add (D.K0.neg v) v) u) := by
                rw [← D.K0.add_assoc (D.K0.neg v) v u]
          _ = D.K0.add (D.K0.neg u) (D.K0.add D.K0.zero u) := by
                rw [D.K0.add_left_neg]
          _ = D.K0.add (D.K0.neg u) u := by rw [D.K0.zero_add]
          _ = D.K0.zero := D.K0.add_left_neg u
      rw [hneg_add]
      -- Rearrange (a + b) + (-s(rk a) + -s(rk b)) = (a + -s(rk a)) + (b + -s(rk b))
      calc
        D.K0.add (D.K0.add a b) (D.K0.add (D.K0.neg (D.sec.toFun (D.rk.toFun a)))
                                          (D.K0.neg (D.sec.toFun (D.rk.toFun b))))
            = D.K0.add a (D.K0.add b (D.K0.add (D.K0.neg (D.sec.toFun (D.rk.toFun a)))
                                               (D.K0.neg (D.sec.toFun (D.rk.toFun b))))) :=
              D.K0.add_assoc _ _ _
        _ = D.K0.add a (D.K0.add (D.K0.add b (D.K0.neg (D.sec.toFun (D.rk.toFun a))))
                                 (D.K0.neg (D.sec.toFun (D.rk.toFun b)))) := by
              rw [← D.K0.add_assoc b]
        _ = D.K0.add a (D.K0.add (D.K0.add (D.K0.neg (D.sec.toFun (D.rk.toFun a))) b)
                                 (D.K0.neg (D.sec.toFun (D.rk.toFun b)))) := by
              rw [D.K0.add_comm b (D.K0.neg (D.sec.toFun (D.rk.toFun a)))]
        _ = D.K0.add a (D.K0.add (D.K0.neg (D.sec.toFun (D.rk.toFun a)))
                                 (D.K0.add b (D.K0.neg (D.sec.toFun (D.rk.toFun b))))) := by
              rw [D.K0.add_assoc]
        _ = D.K0.add (D.K0.add a (D.K0.neg (D.sec.toFun (D.rk.toFun a))))
                     (D.K0.add b (D.K0.neg (D.sec.toFun (D.rk.toFun b)))) := by
              rw [← D.K0.add_assoc]
    let φ : AbHom D.K0 (AbProd D.Z D.Cl) := {
      toFun := fun x => (D.rk.toFun x, clPart x)
      map_zero := Prod.ext D.rk.map_zero hcl_zero
      map_add := fun a b => Prod.ext (D.rk.map_add a b) (hcl_add a b)
    }
    let ψ : AbHom (AbProd D.Z D.Cl) D.K0 := {
      toFun := fun p => D.K0.add (D.sec.toFun p.1) (D.incl.toFun p.2)
      map_zero := by
        change D.K0.add (D.sec.toFun D.Z.zero) (D.incl.toFun D.Cl.zero) = D.K0.zero
        rw [D.sec.map_zero, D.incl.map_zero, D.K0.zero_add]
      map_add := by
        intro p q
        change D.K0.add (D.sec.toFun (D.Z.add p.1 q.1)) (D.incl.toFun (D.Cl.add p.2 q.2)) =
               D.K0.add (D.K0.add (D.sec.toFun p.1) (D.incl.toFun p.2))
                        (D.K0.add (D.sec.toFun q.1) (D.incl.toFun q.2))
        rw [D.sec.map_add, D.incl.map_add]
        calc
          D.K0.add (D.K0.add (D.sec.toFun p.1) (D.sec.toFun q.1))
                   (D.K0.add (D.incl.toFun p.2) (D.incl.toFun q.2))
              = D.K0.add (D.sec.toFun p.1)
                         (D.K0.add (D.sec.toFun q.1)
                                   (D.K0.add (D.incl.toFun p.2) (D.incl.toFun q.2))) :=
                D.K0.add_assoc _ _ _
          _ = D.K0.add (D.sec.toFun p.1)
                       (D.K0.add (D.K0.add (D.sec.toFun q.1) (D.incl.toFun p.2))
                                 (D.incl.toFun q.2)) := by
                rw [← D.K0.add_assoc (D.sec.toFun q.1)]
          _ = D.K0.add (D.sec.toFun p.1)
                       (D.K0.add (D.K0.add (D.incl.toFun p.2) (D.sec.toFun q.1))
                                 (D.incl.toFun q.2)) := by
                rw [D.K0.add_comm (D.sec.toFun q.1) (D.incl.toFun p.2)]
          _ = D.K0.add (D.sec.toFun p.1)
                       (D.K0.add (D.incl.toFun p.2)
                                 (D.K0.add (D.sec.toFun q.1) (D.incl.toFun q.2))) := by
                rw [D.K0.add_assoc]
          _ = D.K0.add (D.K0.add (D.sec.toFun p.1) (D.incl.toFun p.2))
                       (D.K0.add (D.sec.toFun q.1) (D.incl.toFun q.2)) := by
                rw [← D.K0.add_assoc]
    }
    refine ⟨φ, ψ, ?_, ?_, ?_, ?_⟩
    · intro x
      change D.K0.add (D.sec.toFun (D.rk.toFun x)) (D.incl.toFun (clPart x)) = x
      rw [hclPart, D.K0.add_comm x, ← D.K0.add_assoc,
          D.K0.add_comm (D.sec.toFun (D.rk.toFun x)), D.K0.add_left_neg, D.K0.zero_add]
    · intro ⟨z, c⟩
      have hrk : D.rk.toFun (D.K0.add (D.sec.toFun z) (D.incl.toFun c)) = z := by
        rw [D.rk.map_add, D.rk_sec, D.rk_incl, D.Z.add_zero]
      apply Prod.ext
      · exact hrk
      · apply D.incl_inj
        change D.incl.toFun (clPart (D.K0.add (D.sec.toFun z) (D.incl.toFun c))) = D.incl.toFun c
        rw [hclPart, hrk]
        rw [D.K0.add_comm (D.sec.toFun z) (D.incl.toFun c), ab_add_neg_cancel_right]
    · intro x; rfl
    · intro c
      apply Prod.ext
      · exact D.rk_incl c
      · apply D.incl_inj
        change D.incl.toFun (clPart (D.incl.toFun c)) = D.incl.toFun c
        rw [hclPart, D.rk_incl, D.sec.map_zero]
        have hneg0 : D.K0.neg D.K0.zero = D.K0.zero := by
          calc
            D.K0.neg D.K0.zero = D.K0.add (D.K0.neg D.K0.zero) D.K0.zero := (D.K0.add_zero _).symm
            _ = D.K0.zero := D.K0.add_left_neg D.K0.zero
        rw [hneg0, D.K0.add_zero]
  · -- Part 2: K₁ ≅ o_K^× via det (given SK₁ = 0)
    intro D
    refine ⟨?_, D.det_ι⟩
    intro x
    apply ab_sub_eq_zero D.K1
    apply D.sk1_trivial
    rw [D.det.map_add, ab_map_neg D.det, D.det_ι, D.Units.add_comm]
    exact D.Units.add_left_neg (D.det.toFun x)
