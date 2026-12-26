import OMAStatements.S_arxiv_2604_17737
import Mathlib

namespace OMA_Helpers

theorem pow_eqs {G : Type} [Group G] (x y : G) (m n : ℕ) (h : x * y * x = y * x * y)
    (e : x ^ m = y ^ n) : x ^ m = x ^ n ∧ y ^ m = y ^ n := by
  have s : SemiconjBy (x * y) x y := by
    unfold SemiconjBy
    rw [h, mul_assoc]
  have c : Commute (x * y) (x ^ m) :=
    Commute.mul_left ((Commute.refl x).pow_right m) (e ▸ (Commute.refl y).pow_right n)
  have h1 : y ^ m = x ^ m := mul_right_cancel ((s.pow_right m).eq.symm.trans c.eq)
  have h2 : x ^ n = y ^ n := by
    have c' : Commute (x * y) (y ^ n) := e ▸ c
    exact mul_left_cancel ((s.pow_right n).eq.trans c'.eq.symm)
  exact ⟨e.trans h2.symm, h1.trans e⟩

end OMA_Helpers

open OMA.S_arxiv_2604_17737 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_17737.main := by
  intro m n
  refine ⟨⟨fun hs => ?_, fun hmn => ?_⟩, fun G _ x y => OMA_Helpers.pow_eqs x y m n⟩
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ((m : ℤ) - n).natAbs := ⟨_, rfl⟩
    have hz : (m : ZMod d) = n := by
      have : (((m : ℤ) - n : ℤ) : ZMod d) = 0 := by
        rw [CharP.intCast_eq_zero_iff (ZMod d) d, hd]
        exact Int.natAbs_dvd.mpr dvd_rfl
      push_cast at this
      exact sub_eq_zero.mp this
    let f : Fin 2 → Multiplicative (ZMod d) := fun _ => Multiplicative.ofAdd 1
    have hf : ∀ r ∈ rels m n, FreeGroup.lift f r = 1 := by
      rintro r (rfl | rfl)
      · simp [f]
      · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, f, ← ofAdd_nsmul,
          nsmul_eq_mul, mul_one, hz, mul_inv_cancel]
    have h1 : f 0 = 1 := by
      rw [← PresentedGroup.toGroup.of hf (x := 0),
        Subsingleton.elim (PresentedGroup.of (rels := rels m n) 0) 1, map_one]
    have h2 : ((1 : ℕ) : ZMod d) = 0 := by
      rw [Nat.cast_one]
      exact Multiplicative.ofAdd.injective h1
    have h3 := Nat.dvd_one.mp ((CharP.cast_eq_zero_iff (ZMod d) d 1).mp h2)
    omega
  · let x : PresentedGroup (rels m n) := PresentedGroup.of 0
    let y : PresentedGroup (rels m n) := PresentedGroup.of 1
    have h1 : x * y * x = y * x * y :=
      mul_inv_eq_one.mp (PresentedGroup.one_of_mem (rels := rels m n) (Or.inl rfl))
    have h2 : x ^ m = y ^ n :=
      mul_inv_eq_one.mp (PresentedGroup.one_of_mem (rels := rels m n) (Or.inr rfl))
    obtain ⟨hx, hy⟩ := OMA_Helpers.pow_eqs x y m n h1 h2
    have key : x = 1 ∧ y = 1 := by
      rcases hmn with rfl | rfl
      · exact ⟨by simpa [pow_succ] using hx, by simpa [pow_succ] using hy⟩
      · exact ⟨by simpa [pow_succ] using hx, by simpa [pow_succ] using hy⟩
    have hid : MonoidHom.id (PresentedGroup (rels m n)) = 1 := by
      apply PresentedGroup.ext
      intro i
      fin_cases i
      · exact key.1
      · exact key.2
    exact ⟨fun a b => (DFunLike.congr_fun hid a).trans (DFunLike.congr_fun hid b).symm⟩
