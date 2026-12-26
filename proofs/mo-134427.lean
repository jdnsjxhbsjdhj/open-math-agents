import OMAStatements.S_mo_134427
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_134427

def M : Interp := ⟨Unit, fun _ _ => TV.b⟩

theorem glb_unit (F : Unit → TV) : TV.glb F = F () := by
  cases h : F () <;> simp [TV.glb, h]

theorem lub_unit (F : Unit → TV) : TV.lub F = F () := by
  cases h : F () <;> simp [TV.lub, h]

theorem sub (s t : ℕ → M.D) : s = t := by
  funext i
  exact Subsingleton.elim (α := Unit) (s i) (t i)

theorem eval_all (i : ℕ) (p : Fm) (s : ℕ → M.D) : eval M (.all i p) s = eval M p s :=
  (glb_unit (fun d => eval M p (Function.update s i d))).trans (congrArg _ (sub _ _))

theorem eval_ex (i : ℕ) (p : Fm) (s : ℕ → M.D) : eval M (.ex i p) s = eval M p s :=
  (lub_unit (fun d => eval M p (Function.update s i d))).trans (congrArg _ (sub _ _))

theorem eval_eq (i j : ℕ) (s : ℕ → M.D) : eval M (.eq i j) s = TV.t := by
  have h : s i = s j := Subsingleton.elim (α := Unit) (s i) (s j)
  simp [eval, h]

theorem eval_b (p : Fm) (hp : IdFree p) (s : ℕ → M.D) : eval M p s = TV.b := by
  induction p with
  | mem i j => rfl
  | eq i j => exact hp.elim
  | neg p ih => simp [eval, ih hp, TV.neg]
  | conj p q ih1 ih2 => simp [eval, ih1 hp.1, ih2 hp.2, TV.conj]
  | disj p q ih1 ih2 => simp [eval, ih1 hp.1, ih2 hp.2, TV.disj]
  | arrow p q ih1 ih2 => simp [eval, ih1 hp.1, ih2 hp.2, TV.arrow]
  | all i p ih => rw [eval_all]; exact ih hp
  | ex i p ih => rw [eval_ex]; exact ih hp

end OMA_Helpers

open OMA.S_mo_134427 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_134427.main := by
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · intro s x y p
    rw [comprM, eval_ex, eval_all]
    change TV.Designated (((TV.neg TV.b).disj (eval M p s)).conj ((eval M p s).neg.disj TV.b))
    cases eval M p s <;> simp [TV.neg, TV.disj, TV.conj, TV.Designated]
  · intro s x y p hp
    have h : IdFree (comprR x y p) := by
      simp [comprR, Fm.riff, IdFree, hp]
    rw [eval_b _ h]
    simp [TV.Designated]
  · intro s
    constructor
    · rw [extM, eval_all, eval_all, Fm.mimp, eval, eval_eq]
      cases eval M _ s <;> simp [TV.disj, TV.Designated]
    · rw [extR, eval_all, eval_all, eval, eval_eq]
      cases eval M _ s <;> simp [TV.arrow, TV.Designated]
  · intro s
    rw [twoObjects, eval_ex, eval_ex, eval, eval_eq]
    simp [TV.neg, TV.Designated]
  · intro s p hp
    rw [eval_b p hp, eval_b (.neg p) hp]
    simp [TV.Designated]
