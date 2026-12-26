import OMAStatements.S_mo_402828
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_402828

def lcon {R M : Type} [CommRing R] [CommMonoid M] (α : M →* R) : Con (M × Rˣ) where
  r p q := ∃ a b : M, IsUnit (α a) ∧ IsUnit (α b) ∧ p.1 * a = q.1 * b ∧
    (p.2 : R) * α b = q.2 * α a
  iseqv := by
    refine ⟨fun p => ⟨1, 1, by simp, by simp, rfl, rfl⟩, ?_, ?_⟩
    · rintro p q ⟨a, b, ha, hb, h1, h2⟩
      exact ⟨b, a, hb, ha, h1.symm, h2.symm⟩
    · rintro p q s ⟨a, b, ha, hb, h1, h2⟩ ⟨c, d, hc, hd, h3, h4⟩
      refine ⟨a * c, d * b, by simpa using ⟨ha, hc⟩, by simpa using ⟨hd, hb⟩, ?_, ?_⟩
      · rw [← mul_assoc, h1, mul_right_comm, h3, mul_assoc]
      · rw [map_mul, map_mul]
        linear_combination α d * h2 + α a * h4
  mul' := by
    rintro p q s t ⟨a, b, ha, hb, h1, h2⟩ ⟨c, d, hc, hd, h3, h4⟩
    refine ⟨a * c, b * d, by simpa using ⟨ha, hc⟩, by simpa using ⟨hb, hd⟩, ?_, ?_⟩
    · rw [Prod.fst_mul, Prod.fst_mul, mul_mul_mul_comm, h1, h3, mul_mul_mul_comm]
    · simp only [map_mul, Prod.snd_mul, Units.val_mul]
      linear_combination (s.2 : R) * α d * h2 + (q.2 : R) * α a * h4

def LQ {R M : Type} [CommRing R] [CommMonoid M] (α : M →* R) : Type := (lcon α).Quotient

instance {R M : Type} [CommRing R] [CommMonoid M] (α : M →* R) : CommMonoid (LQ α) :=
  inferInstanceAs (CommMonoid (lcon α).Quotient)

def lmk {R M : Type} [CommRing R] [CommMonoid M] (α : M →* R) : M × Rˣ →* LQ α :=
  (lcon α).mk'

theorem lmk_surj {R M : Type} [CommRing R] [CommMonoid M] (α : M →* R) (x : LQ α) :
    ∃ p, lmk α p = x := Con.mk'_surjective (c := lcon α) x

def lmap {R M : Type} [CommRing R] [CommMonoid M] (α : M →* R) : LQ α →* R :=
  (lcon α).lift (α.coprod (Units.coeHom R)) (by
    rintro p q ⟨a, b, ha, hb, h1, h2⟩
    have h3 := congrArg α h1
    rw [map_mul, map_mul] at h3
    apply (ha.mul hb).mul_right_cancel
    simp only [MonoidHom.coprod_apply, Units.coeHom_apply]
    linear_combination (p.2 : R) * α b * h3 + α q.1 * α b * h2)

theorem lmap_mk {R M : Type} [CommRing R] [CommMonoid M] (α : M →* R) (p : M × Rˣ) :
    lmap α (lmk α p) = α p.1 * p.2 := rfl

theorem lmap_log {R M : Type} [CommRing R] [CommMonoid M] (α : M →* R) :
    IsLogStructure (lmap α) := by
  intro r
  refine ⟨lmk α (1, r), by simp [lmap_mk], ?_⟩
  intro x hx
  obtain ⟨⟨m, u⟩, rfl⟩ := lmk_surj α x
  simp only [lmap_mk] at hx
  refine (Con.eq (lcon α)).2 ⟨1, m, by simp, ?_, by simp, ?_⟩
  · exact isUnit_of_mul_isUnit_left (hx ▸ r.isUnit)
  · simpa [mul_comm] using hx

theorem exists_sec {R N : Type} [CommRing R] [CommMonoid N] (β : N →* R)
    (h : IsLogStructure β) : ∃ σ : Rˣ →* N, ∀ (n : N) (u : Rˣ), β n = u ↔ n = σ u := by
  choose s hs hu using h
  simp only at hs hu
  refine ⟨⟨⟨s, (hu 1 1 (by simp)).symm⟩, fun a b => (hu _ _ (by simp [hs])).symm⟩, ?_⟩
  intro n u
  exact ⟨hu u n, fun h => h ▸ hs u⟩

end OMA_Helpers

open OMA_Helpers OMA.S_mo_402828 in
theorem OMA.solution : type_of% @OMA.S_mo_402828.main := by
  refine ⟨?_, ?_⟩
  · intro R M _ _ α
    refine ⟨LQ α, inferInstance, lmap α,
      (lmk α).comp (MonoidHom.inl M Rˣ), lmap_log α, ?_, ?_⟩
    · ext m
      simp [lmap_mk]
    · intro N _ β hβ f hf
      obtain ⟨σ, hσ⟩ := exists_sec β hβ
      have hf' : ∀ m, β (f m) = α m := fun m => DFunLike.congr_fun hf m
      have hβσ : ∀ u, β (σ u) = u := fun u => (hσ _ u).2 rfl
      have key : ∀ a (ha : IsUnit (α a)), f a = σ ha.unit := fun a ha =>
        (hσ _ _).1 (by simp [hf'])
      have hle : lcon α ≤ Con.ker (f.coprod σ) := by
        rintro p q ⟨a, b, ha, hb, h1, h2⟩
        have h3 := congrArg f h1
        rw [map_mul, map_mul, key a ha, key b hb] at h3
        have h4 : p.2 * hb.unit = q.2 * ha.unit := Units.ext (by simpa using h2)
        have h5 := congrArg σ h4
        rw [map_mul, map_mul] at h5
        have hu : IsUnit (σ ha.unit * σ hb.unit) :=
          ((Group.isUnit ha.unit).map σ).mul ((Group.isUnit hb.unit).map σ)
        change f p.1 * σ p.2 = f q.1 * σ q.2
        apply hu.mul_right_cancel
        rw [mul_mul_mul_comm, h3, h5, mul_mul_mul_comm, mul_comm (σ hb.unit)]
      refine ⟨(lcon α).lift (f.coprod σ) hle, ⟨?_, ?_⟩, ?_⟩
      · refine MonoidHom.ext fun x => ?_
        obtain ⟨p, rfl⟩ := lmk_surj α x
        change β (f p.1 * σ p.2) = α p.1 * p.2
        rw [map_mul, hf', hβσ]
      · ext m
        change f m * σ 1 = f m
        simp
      · rintro g ⟨h1, h2⟩
        refine MonoidHom.ext fun x => ?_
        obtain ⟨⟨m, u⟩, rfl⟩ := lmk_surj α x
        change g _ = f m * σ u
        have e : ((m, u) : M × Rˣ) = (m, 1) * (1, u) := by simp
        rw [e, map_mul, map_mul]
        congr 1
        · exact DFunLike.congr_fun h2 m
        · apply (hσ _ _).1
          have := DFunLike.congr_fun h1 (lmk α (1, u))
          rw [lmap_mk] at this
          simpa using this
  · intro R M _ _ _ α α₀
    have h0 : ¬ IsUnit (α₀ 0) := by simp
    refine ⟨h0, ?_, ?_⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      exact Subtype.ext (WithZero.coe_injective (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩
      induction x using WithZero.recZeroCoe with
      | zero => exact absurd hx h0
      | coe m => exact ⟨⟨m, by simpa [α₀] using hx⟩, rfl⟩
