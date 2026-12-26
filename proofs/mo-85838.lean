import OMAStatements.S_mo_85838
import Mathlib

open OMA.S_mo_85838

theorem OMA.solution : type_of% @OMA.S_mo_85838.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B B' _ _ f l
    exact ⟨fun hf x y _ _ h => hf h, fun hf b' hb' => by
      obtain ⟨b, rfl⟩ := hf.2 b'
      exact ⟨b, hf.1 (by rw [map_nsmul, hb', map_zero]), rfl⟩⟩
  · intro A1 C1 B1 A2 C2 B2 _ _ _ _ _ _ i1 p1 i2 p2 fA fC fB hi1 hp1 hex1 hi2 hp2 hex2 hsq1 hsq2
    constructor
    · intro hA hB x y hxy
      have hdiff : fC (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hp10 : p1 (x - y) = 0 := hB (by
        rw [← hsq2, hdiff, map_zero, map_zero])
      have hmem : x - y ∈ i1.range := by rwa [hex1]
      obtain ⟨a, ha⟩ := hmem
      have ha0 : a = 0 := hA (by
        have h0 : i2 (fA a) = i2 0 := by rw [← hsq1, ha, hdiff, map_zero]
        exact (hi2 h0).trans (map_zero fA).symm)
      rw [ha0, map_zero] at ha
      exact sub_eq_zero.mp ha.symm
    · intro hA hB c2
      obtain ⟨b1, hb1⟩ := hB (p2 c2)
      obtain ⟨c1, hc1⟩ := hp1 b1
      have hker : c2 - fC c1 ∈ p2.ker := by
        change p2 (c2 - fC c1) = 0
        rw [map_sub, hsq2, hc1, hb1, sub_self]
      rw [← hex2] at hker
      obtain ⟨a2, ha2⟩ := hker
      obtain ⟨a1, ha1⟩ := hA a2
      refine ⟨c1 + i1 a1, ?_⟩
      rw [map_add, hsq1, ha1, ha2]; abel
  · intro l hl
    have : NeZero l := ⟨by omega⟩
    refine ⟨fun x y _ => Subsingleton.elim x y, ?_, fun z => ?_⟩
    · intro hs
      obtain ⟨_, hu⟩ := hs (1 : ZMod l)
      have h01 : (0 : ZMod l) = 1 := hu
      have hval := congrArg ZMod.val h01
      simp only [ZMod.val_zero] at hval
      have : (1 : ZMod l).val = 1 := ZMod.val_one_eq_one_mod l |>.trans (Nat.mod_eq_of_lt (by omega))
      omega
    · rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · intro j d hd; omega
