import OMAReductions.R_mo_179790_R3_H2_R1
import Mathlib

-- Step mo-179790.R3.H2.R1.H2: hypothesis H2 of reduction mo-179790.R3.H2.R1
-- Credit: @mattdax
-- H2 := ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q],     ¬ Std.Total (α := P) (· ≤ ·) → ¬ Std.Total (α := Q) (· ≤ ·) → FPP P → FPP Q →     ∀ F : P × Q →o P × Q, ¬ (∃ g : Q →o Q, ∀ q, ∃ p, F (p, q) = (p, g q)) →       ∀ q r : Q, q ≤ r → ∀ p : P, (F (p, q)).1 = p →       (∀ x : P, p ≤ x → (F (x, r)).1 ≠ x) →       StrictMono (fun n : ℕ => (fun x : P => (F (x, r)).1)^[n] p) →       ∃ z, F z = z

namespace SliceLift179790

open OMA.S_mo_179790

/-- Every postfixed point of a monotone map on an FPP poset
lies below a fixed point. The principal upset need not be a lattice. -/
theorem above {P : Type} [PartialOrder P] (T : P →o P) (hf : FPP P)
    (p : P) (hp : p ≤ T p) : ∃ x, p ≤ x ∧ T x = x := by
  classical
  let f : P → P := fun x => if p ≤ x then T x else p
  have lower (x : P) : p ≤ f x := by
    dsimp [f]
    split
    · exact hp.trans (T.monotone ‹p ≤ x›)
    · exact le_rfl
  have mono : Monotone f := by
    intro x y hxy
    by_cases hx : p ≤ x
    · simpa only [f, if_pos hx, if_pos (hx.trans hxy)] using T.monotone hxy
    · simpa only [f, if_neg hx] using lower y
  obtain ⟨x,hx⟩ := hf ⟨f,mono⟩
  change f x = x at hx
  have hpx := (lower x).trans_eq hx
  exact ⟨x, hpx, by simpa only [f, if_pos hpx] using hx⟩

end SliceLift179790

theorem OMA.solution : OMA.R_mo_179790_R3_H2_R1.H2 := by
  intro P Q _ _ _ _ hf _ F _ q r hqr p hp hnone _
  let T : P →o P :=
    ⟨fun x => (F (x,r)).1, fun _ _ h => (F.monotone (Prod.mk_le_mk.mpr ⟨h, le_rfl⟩)).1⟩
  have h : p ≤ T p := by
    change p ≤ (F (p,r)).1
    exact hp.ge.trans (F.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hqr⟩)).1
  obtain ⟨x,hpx,hx⟩ := SliceLift179790.above T hf p h
  exact (hnone x hpx hx).elim

