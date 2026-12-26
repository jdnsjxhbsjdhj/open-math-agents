import OMAStatements.S_mo_55881
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_55881.main := by
  exact ⟨fun R _ F V _ σ (rfl) hVF hFa haV ↦
      ⟨fun n ↦ ⟨(Commute.mul_pow hVF.symm n).symm, hVF ▸ (Commute.mul_pow hVF n).symm⟩,
        fun n ↦ n.recAux (by simp) fun n ih a ↦ pow_succ F n ▸ SemiconjBy.mul_left (ih (σ a)) (hFa a),
        fun n ↦ n.recAux (by simp) fun n ih a ↦
          pow_succ V n ▸ (SemiconjBy.mul_left (ih (σ a)).symm (haV a).symm).symm⟩,
    fun M _ p F V hFV hVF ↦ ⟨fun x ↦ ⟨⟨V x, hFV x⟩, ⟨F x, hVF x⟩⟩,
      fun htf ↦ have hF := (injective_iff_map_eq_zero F).2 fun x h ↦ htf x (by simp [← hVF, h]);
        ⟨hF, (injective_iff_map_eq_zero V).2 fun x h ↦ htf x (by simp [← hFV, h]),
          fun x ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨y, hF ((hFV y).trans hy)⟩, fun ⟨y, h⟩ ↦ ⟨y, h ▸ (hFV y).symm⟩⟩⟩,
      fun L ↦ by ext; simp [hFV]⟩,
    fun M C _ _ L θ ↦ ⟨fun ⟨θ', h, _⟩ x hx ↦ by simp [← h, (QuotientAddGroup.eq_zero_iff x).2 hx],
      fun hle ↦ ⟨QuotientAddGroup.lift L θ hle, rfl, fun _ h ↦ QuotientAddGroup.addMonoidHom_ext L h⟩⟩,
    fun G _ H K p h d hp hdh hHK hH hK ↦ Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos d)
      (by rw [← pow_add, Nat.sub_add_cancel hdh, ← hH, ← hK, AddSubgroup.relIndex_mul_index hHK])⟩
