import OMAReductions.R_Erdos1119_erdos_1119_R2
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! The polynomial-family case of Erdős Problem 1119.

Credit: @bigdegenenergy
-/

open Cardinal
open scoped Cardinal

private theorem countable_union_bound {α : Type} {m : Cardinal.{0}} (hm : ℵ₀ ≤ m)
    (S : ℕ → Set α) (hS : ∀ n, #(S n) ≤ m) : #(⋃ n, S n) ≤ m := by
  calc
    #(⋃ n, S n) ≤ #ℕ * (⨆ n, #(S n)) := Cardinal.mk_iUnion_le S
    _ ≤ #ℕ * m := mul_le_mul_of_nonneg_left (ciSup_le hS) zero_le
    _ = m := by rw [Cardinal.mk_nat, Cardinal.aleph0_mul_eq hm]

theorem OMA.solution : OMA.R_Erdos1119_erdos_1119_R2.H1 := by
  intro m hm _ F hF hval
  classical
  let V : ℕ → Set ℂ := fun k => {y | ∃ f ∈ F, f (k : ℂ) = y}
  let U : Set ℂ := ⋃ k, V k
  have hU : #U ≤ m := countable_union_bound hm.le V (fun k => hval (k : ℂ))
  let S : ℕ → Set (ℂ → ℂ) := fun n =>
    {f ∈ F | ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ f = fun z => p.eval z}
  have hS : ∀ n, #(S n) ≤ m := by
    intro n
    let x : Fin (n + 1) → ℂ := fun i => (i.val : ℂ)
    have hx : Function.Injective x := (Nat.cast_injective (R := ℂ)).comp Fin.val_injective
    let e : S n → Fin (n + 1) → U := fun f i =>
      ⟨f.val (x i), Set.mem_iUnion.mpr ⟨i.val, f.val, f.property.1, rfl⟩⟩
    have he : Function.Injective e := by
      intro f g hfg
      obtain ⟨p, hp, hfp⟩ := f.property.2
      obtain ⟨q, hq, hgq⟩ := g.property.2
      have hpq : p = q := by
        apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq p q hx
        · intro i
          have hi : f.val (x i) = g.val (x i) :=
            congrArg Subtype.val (congrFun hfg i)
          simpa only [hfp, hgq] using hi
        · simpa only [Fintype.card_fin] using Nat.lt_succ_of_le (max_le hp hq)
      exact Subtype.ext (hfp.trans (hpq ▸ hgq.symm))
    calc
      #(S n) ≤ #(Fin (n + 1) → U) := Cardinal.mk_le_of_injective he
      _ = #U ^ ((n + 1 : ℕ) : Cardinal) := by simp only [Cardinal.mk_arrow, Cardinal.mk_fin, Cardinal.lift_id]
      _ ≤ m ^ ((n + 1 : ℕ) : Cardinal) := Cardinal.power_le_power_right hU
      _ ≤ m := Cardinal.power_nat_le hm.le
  have hsub : F ⊆ ⋃ n, S n := by
    intro f hf
    obtain ⟨p, hp⟩ := hF f hf
    exact Set.mem_iUnion.mpr ⟨p.natDegree, hf, p, le_rfl, hp⟩
  exact (Cardinal.mk_le_mk_of_subset hsub).trans (countable_union_bound hm.le S hS)
