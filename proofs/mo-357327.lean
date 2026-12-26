import OMAStatements.S_mo_357327
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357327.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ f H _
    exact ⟨{
      toFun := fun ψ => ⟨fun n => (Pi.evalMonoidHom G n).comp
        ((OMA.S_mo_357327.invLim G f).subtype.comp ψ),
        fun n => MonoidHom.ext fun h => (ψ h).2 n⟩
      invFun := fun φ => (MonoidHom.pi φ.1).codRestrict (OMA.S_mo_357327.invLim G f)
        (fun h n => DFunLike.congr_fun (φ.2 n) h)
      left_inv := fun ψ => rfl
      right_inv := fun φ => rfl }⟩
  · intro l m k h φ
    have hu : IsUnit (m : ZMod (l ^ k)) :=
      (ZMod.isUnit_iff_coprime m (l ^ k)).2 (Nat.Coprime.pow_right k h)
    refine AddMonoidHom.ext fun x => ?_
    have h1 : (m : ZMod (l ^ k)) * φ x = 0 := by
      rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
    exact (hu.mul_right_eq_zero).1 h1
  · intro m n h
    exact ⟨(ZMod.chineseRemainder h).toAddEquiv⟩
  · intro l m k h
    exact ⟨IsUnit.isUnit_iff_mulLeft_bijective.1
        ((ZMod.isUnit_iff_coprime m (l ^ k)).2 (Nat.Coprime.pow_right k h)),
      IsUnit.isUnit_iff_mulLeft_bijective.1 ((ZMod.isUnit_iff_coprime l m).2 h.symm)⟩
