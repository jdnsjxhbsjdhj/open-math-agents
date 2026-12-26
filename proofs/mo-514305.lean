import OMAStatements.S_mo_514305
import Mathlib

namespace OMA_Helpers

theorem lift_seq {A : Type*} [CommRing A] (I : Ideal A) [IsAdicComplete I A]
    (a : ∀ n : ℕ, A ⧸ I ^ n)
    (h : ∀ n : ℕ, Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) (a (n + 1)) = a n) :
    ∃ x : A, ∀ n, Ideal.Quotient.mk (I ^ n) x = a n := by
  choose f hf using fun n => Ideal.Quotient.mk_surjective (a n)
  have step : ∀ n, f n - f (n + 1) ∈ I ^ n := by
    intro n
    rw [← Ideal.Quotient.eq, hf n, ← h n, ← hf (n + 1), Ideal.Quotient.factor_mk]
  have key : ∀ m n, m ≤ n → f m - f n ∈ I ^ m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have := (I ^ m).add_mem ih (Ideal.pow_le_pow_right hmn (step n))
      simpa using this
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (M := A) f (by
    intro m n hmn
    rw [SModEq.sub_mem]
    simpa using key m n hmn)
  refine ⟨L, fun n => ?_⟩
  have h1 := hL n
  rw [SModEq.sub_mem] at h1
  rw [← hf n]
  exact (Ideal.Quotient.eq.mpr (by simpa using h1)).symm

theorem sep {A : Type*} [CommRing A] (I : Ideal A) [IsAdicComplete I A] (x y : A)
    (h : ∀ n : ℕ, Ideal.Quotient.mk (I ^ n) x = Ideal.Quotient.mk (I ^ n) y) : x = y := by
  rw [← sub_eq_zero]
  apply IsHausdorff.haus' (I := I)
  intro n
  rw [SModEq.sub_mem]
  simpa using Ideal.Quotient.eq.mp (h n)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_514305.main := by
  intro A _ _ I _ hI W hW
  obtain ⟨a1, h1⟩ := OMA_Helpers.lift_seq I (fun n => (W n).a₁)
    (fun n => congrArg WeierstrassCurve.a₁ (hW n))
  obtain ⟨a2, h2⟩ := OMA_Helpers.lift_seq I (fun n => (W n).a₂)
    (fun n => congrArg WeierstrassCurve.a₂ (hW n))
  obtain ⟨a3, h3⟩ := OMA_Helpers.lift_seq I (fun n => (W n).a₃)
    (fun n => congrArg WeierstrassCurve.a₃ (hW n))
  obtain ⟨a4, h4⟩ := OMA_Helpers.lift_seq I (fun n => (W n).a₄)
    (fun n => congrArg WeierstrassCurve.a₄ (hW n))
  obtain ⟨a6, h6⟩ := OMA_Helpers.lift_seq I (fun n => (W n).a₆)
    (fun n => congrArg WeierstrassCurve.a₆ (hW n))
  have hmap : ∀ n : ℕ, (WeierstrassCurve.mk a1 a2 a3 a4 a6).map
      (Ideal.Quotient.mk (I ^ n)) = W n := fun n =>
    WeierstrassCurve.ext (h1 n) (h2 n) (h3 n) (h4 n) (h6 n)
  refine ⟨⟨a1, a2, a3, a4, a6⟩, ⟨hmap, ?_⟩, ?_⟩
  · intro hu
    rw [← hmap 1, WeierstrassCurve.map_Δ] at hu
    by_contra hn
    have hm := (IsLocalRing.mem_maximalIdeal _).mpr hn
    rw [← hI, ← pow_one I] at hm
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, isUnit_zero_iff, eq_comm,
      ← map_one (Ideal.Quotient.mk (I ^ 1)), Ideal.Quotient.eq_zero_iff_mem, pow_one, hI] at hu
    exact (IsLocalRing.mem_maximalIdeal _).mp hu isUnit_one
  · rintro V ⟨hV, -⟩
    have e := fun n => (hV n).trans (hmap n).symm
    exact WeierstrassCurve.ext
      (OMA_Helpers.sep I _ _ fun n => congrArg WeierstrassCurve.a₁ (e n))
      (OMA_Helpers.sep I _ _ fun n => congrArg WeierstrassCurve.a₂ (e n))
      (OMA_Helpers.sep I _ _ fun n => congrArg WeierstrassCurve.a₃ (e n))
      (OMA_Helpers.sep I _ _ fun n => congrArg WeierstrassCurve.a₄ (e n))
      (OMA_Helpers.sep I _ _ fun n => congrArg WeierstrassCurve.a₆ (e n))
