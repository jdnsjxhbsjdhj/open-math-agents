import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1

-- Step mo-462593.R1.H2.R1.H1.R1.H2: the finite-group fusion data. Every subgroup is the range of
-- an explicit injective homomorphism, and each isomorphism is MonoidHom.ofInjective composed with
-- the inverse of another. Klein four group K = Multiplicative (ZMod 2 × ZMod 2):
-- into A4 by (a, b) ↦ x^a y^b with x = (0 1)(2 3), y = (0 2)(1 3); into D6 by (a, b) ↦ r3^a s^b.
-- C3 = Multiplicative (ZMod 3): into A4 by k ↦ c^k with c = (0 1 2); into D6 by k ↦ r(2k).
-- S3 = Perm (Fin 3): into D6 twice, sending the 3-cycle to r2 and the transposition (0 1) to
-- sr0, respectively sr1; the second range contains sr1, the first does not.
-- Homomorphism, injectivity and membership facts are finite checks by decide.

namespace OMA.Sol462593

open Equiv DihedralGroup

abbrev K := Multiplicative (ZMod 2 × ZMod 2)
abbrev C3 := Multiplicative (ZMod 3)

def xA : Perm (Fin 4) := swap 0 1 * swap 2 3
def yA : Perm (Fin 4) := swap 0 2 * swap 1 3
def cA : Perm (Fin 4) := swap 0 1 * swap 1 2

def kA (g : K) : Perm (Fin 4) := xA ^ (Multiplicative.toAdd g).1.val * yA ^ (Multiplicative.toAdd g).2.val

theorem sw_mem (a b c d : Fin 4) (h1 : a ≠ b) (h2 : c ≠ d) :
    swap a b * swap c d ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h1,
    Equiv.Perm.sign_swap h2]
  decide

theorem kA_mem (g : K) : kA g ∈ alternatingGroup (Fin 4) :=
  Subgroup.mul_mem _ (Subgroup.pow_mem _ (sw_mem 0 1 2 3 (by decide) (by decide)) _)
    (Subgroup.pow_mem _ (sw_mem 0 2 1 3 (by decide) (by decide)) _)

def kAP : K →* Perm (Fin 4) where
  toFun := kA
  map_one' := by decide
  map_mul' := by decide

theorem kAP_inj : Function.Injective kAP := by decide

def kAh : K →* alternatingGroup (Fin 4) := kAP.codRestrict _ kA_mem

theorem kAh_inj : Function.Injective kAh := fun _ _ h => kAP_inj (congrArg Subtype.val h)

def kD (g : K) : DihedralGroup 6 :=
  r (3 * ((Multiplicative.toAdd g).1.val : ZMod 6)) * sr 0 ^ (Multiplicative.toAdd g).2.val

def kDh : K →* DihedralGroup 6 where
  toFun := kD
  map_one' := by decide
  map_mul' := by decide

theorem kDh_inj : Function.Injective kDh := by decide

def cAf (g : C3) : Perm (Fin 4) := cA ^ (Multiplicative.toAdd g).val

theorem cA_mem (g : C3) : cAf g ∈ alternatingGroup (Fin 4) :=
  Subgroup.pow_mem _ (sw_mem 0 1 1 2 (by decide) (by decide)) _

def cAP : C3 →* Perm (Fin 4) where
  toFun := cAf
  map_one' := by decide
  map_mul' := by decide

theorem cAP_inj : Function.Injective cAP := by decide

def cAh : C3 →* alternatingGroup (Fin 4) := cAP.codRestrict _ cA_mem

theorem cAh_inj : Function.Injective cAh := fun _ _ h => cAP_inj (congrArg Subtype.val h)

def cDh : C3 →* DihedralGroup 6 where
  toFun g := r (2 * ((Multiplicative.toAdd g).val : ZMod 6))
  map_one' := by decide
  map_mul' := by decide

theorem cDh_inj : Function.Injective cDh := by decide

def c3 : Perm (Fin 3) := swap 0 1 * swap 1 2
def t3 : Perm (Fin 3) := swap 0 1

def sD (b : ZMod 6) (σ : Perm (Fin 3)) : DihedralGroup 6 :=
  if σ = 1 then r 0 else if σ = c3 then r 2 else if σ = c3 * c3 then r 4
  else if σ = t3 then sr b else if σ = t3 * c3 then sr (b + 2) else sr (b + 4)

def s1h : Perm (Fin 3) →* DihedralGroup 6 where
  toFun := sD 0
  map_one' := by decide
  map_mul' := by decide

def s2h : Perm (Fin 3) →* DihedralGroup 6 where
  toFun := sD 1
  map_one' := by decide
  map_mul' := by decide

theorem s1h_inj : Function.Injective s1h := by decide
theorem s2h_inj : Function.Injective s2h := by decide

theorem not_in_s1 : ∀ σ : Perm (Fin 3), s1h σ ≠ sr 1 := by decide
theorem in_s2 : s2h t3 = sr 1 := by decide

end OMA.Sol462593

open OMA.Sol462593 in
theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1.H2 := by
  refine ⟨kAh.range, cAh.range, kDh.range, cDh.range, s1h.range, s2h.range, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.card_congr (MonoidHom.ofInjective kAh_inj).toEquiv, Nat.card_eq_fintype_card]
    rfl
  · exact ⟨(MonoidHom.ofInjective kAh_inj).symm.trans (MonoidHom.ofInjective kDh_inj)⟩
  · rw [← Nat.card_congr (MonoidHom.ofInjective cAh_inj).toEquiv, Nat.card_eq_fintype_card]
    rfl
  · exact ⟨(MonoidHom.ofInjective cAh_inj).symm.trans (MonoidHom.ofInjective cDh_inj)⟩
  · intro h
    have hm : DihedralGroup.sr 1 ∈ s2h.range := ⟨t3, in_s2⟩
    rw [← h] at hm
    obtain ⟨σ, hσ⟩ := hm
    exact not_in_s1 σ hσ
  · exact ⟨MonoidHom.ofInjective s1h_inj⟩
  · exact ⟨MonoidHom.ofInjective s2h_inj⟩
