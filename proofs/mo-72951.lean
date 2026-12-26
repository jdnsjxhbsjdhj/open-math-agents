import OMAStatements.S_mo_72951


theorem OMA.solution : type_of% @OMA.S_mo_72951.main := by
  refine ⟨fun n B => ?_, fun C H Hbar c B hc h hf => (hf (c*B)).subset fun x hx => ((h x).trans_le (mul_le_mul_of_nonneg_left hx hc.le)).le, by intros; constructor <;> field_simp, fun g hg => ?_⟩
  · have e : {v : Fin n → ℤ | ∀ i, |v i| ≤ B} = ↑(Fintype.piFinset fun _ : Fin n => Finset.Icc (-(B:ℤ)) B) := by ext; simp [abs_le, Pi.le_def, forall_and]
    refine ⟨e ▸ Finset.finite_toSet _, (Nat.card_coe_set_eq {v : Fin n → ℤ | ∀ i, |v i| ≤ B}).trans ?_⟩
    rw [e, Set.ncard_coe_finset]
    simp
    congr 1
    omega
  obtain h | h := lt_or_ge g 4
  · interval_cases g <;> simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have : (4+k)*(4+k+1) = k*k+9*k+20 := by ring
    omega
