import OMAStatements.S_mo_196016

-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_196016

namespace OMA.P_mo_196016

lemma add_zero {V : Type} (D : F2VecData V) (x : V) : D.add x D.zero = x := by
  rw [D.add_comm x, D.zero_add]

lemma zero_of_double {V : Type} (D : F2VecData V) (x : V)
    (h : x = D.add x x) : x = D.zero :=
  h.trans (D.add_self x)

lemma cancel_pair {V : Type} (D : F2VecData V) (x y z : V) :
    D.add (D.add x y) (D.add y z) = D.add x z := by
  rw [D.add_assoc x, ← D.add_assoc y y z, D.add_self, D.zero_add]

lemma act_zero_left {A M : Type} {G : DGAlgF2 A} (L : LeftDGModF2 G M) (m : M) :
    L.act G.zero m = L.zero := by
  apply zero_of_double L.toF2VecData
  exact (congrArg (fun a => L.act a m) (G.zero_add G.zero)).symm.trans
    (L.act_add_left G.zero G.zero m)

lemma act_zero_right {A M : Type} {G : DGAlgF2 A} (L : LeftDGModF2 G M) (a : A) :
    L.act a L.zero = L.zero := by
  apply zero_of_double L.toF2VecData
  exact (congrArg (L.act a) (L.zero_add L.zero)).symm.trans
    (L.act_add_right a L.zero L.zero)

lemma comm_boundary {A : Type} (H : HomotopyGAlgF2 A) (a b : A)
    (ha : H.d a = H.zero) (hb : H.d b = H.zero) :
    H.add (H.mul a b) (H.mul b a) = H.d (H.cup1 a b) := by
  have hl : H.cup1 H.zero b = H.zero := by
    apply zero_of_double H.toF2VecData
    exact (congrArg (fun x => H.cup1 x b) (H.zero_add H.zero)).symm.trans
      (H.cup1_add_left H.zero H.zero b)
  have hr : H.cup1 a H.zero = H.zero := by
    apply zero_of_double H.toF2VecData
    exact (congrArg (H.cup1 a) (H.zero_add H.zero)).symm.trans
      (H.cup1_add_right a H.zero H.zero)
  have h := H.cup1_comm_htpy a b
  rw [ha, hb, hl, hr, H.zero_add, add_zero H.toF2VecData] at h
  exact h.symm

lemma assoc_boundary {A M : Type} (H : HomotopyGAlgF2 A)
    (L : LeftDGModF2 H.toDGAlgF2 M) (m : M) (a b : A)
    (hm : L.dM m = L.zero) (ha : H.d a = H.zero) (hb : H.d b = H.zero) :
    HomEq L.toF2VecData L.dM (L.act b (L.act a m)) (L.act (H.mul a b) m) := by
  refine ⟨L.act (H.cup1 a b) m, ?_⟩
  change L.add (L.act b (L.act a m)) (L.act (H.mul a b) m) =
    L.dM (L.act (H.cup1 a b) m)
  rw [L.add_comm, ← L.act_mul, ← L.act_add_left, comm_boundary H a b ha hb,
    L.dM_act, hm, act_zero_right, add_zero L.toF2VecData]

end OMA.P_mo_196016

open OMA.P_mo_196016

theorem OMA.solution : type_of% @OMA.S_mo_196016.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A M H L
    refine ⟨L.act_one, ?_⟩
    intro m a b
    unfold rightAssocHtpy rightAct
    rw [L.dM_act, cancel_pair L.toF2VecData, ← L.act_add_left, ← L.act_add_left]
    rw [H.cup1_comm_htpy, L.act_add_left, L.act_mul, L.act_mul]
  · intro A M H L
    refine ⟨?_, ?_, ?_⟩
    · intro a b ha hb
      exact ⟨H.cup1 a b, comm_boundary H a b ha hb⟩
    · intro m a b hm ha hb
      exact assoc_boundary H L m a b hm ha hb
    · rintro m₁ m₂ a₁ a₂ hm ha ⟨n, hn⟩ ⟨c, hc⟩
      refine ⟨L.add (L.act c m₁) (L.act a₂ n), ?_⟩
      change L.add m₁ m₂ = L.dM n at hn
      change H.add a₁ a₂ = H.d c at hc
      change L.add (L.act a₁ m₁) (L.act a₂ m₂) =
        L.dM (L.add (L.act c m₁) (L.act a₂ n))
      rw [L.dM_add, L.dM_act, L.dM_act, hm, ha, act_zero_right, act_zero_left,
        add_zero L.toF2VecData, L.zero_add, ← hc, ← hn, L.act_add_left, L.act_add_right]
      exact (cancel_pair L.toF2VecData _ _ _).symm
  · intro A M H L
    refine ⟨?_, ?_⟩
    · intro m a b c
      unfold rightAssocHtpy
      rw [H.hirsch, L.act_add_left, L.act_mul, L.act_mul]
    · intro m a c hm ha hc
      change HomEq L.toF2VecData L.dM (L.act c (L.act a m)) (L.act a (L.act c m))
      rw [← L.act_mul a c]
      exact assoc_boundary H L m a c hm ha hc
  · refine ⟨?_, ?_, rfl, ⟨witnessW, rfl⟩⟩
    · intro h
      cases congrArg Vec5.z h
    · intro h
      cases congrArg Vec5.z h
