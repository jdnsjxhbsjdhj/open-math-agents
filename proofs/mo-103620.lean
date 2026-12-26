import OMAStatements.S_mo_103620
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_103620

universe u v w w'

variable {R : Type u} {A : Type v} {H : Type w} {K : Type w'}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup H] [Module R H]
  [AddCommGroup K] [Module R K]

lemma proj (S : HodgeSDR R A H) (a : A) (ha : S.d a = 0) :
    S.h (S.f a) = a - S.d (S.G a) := by
  have h1 := S.hsdr a
  rw [ha, map_zero, add_zero] at h1
  rw [← h1]; abel

lemma cocyc (S : HodgeSDR R A H) (x y : H) : S.d (S.h x * S.h y) = 0 := by
  rw [S.hleib, S.hdh, S.hdh, zero_mul, mul_zero, add_zero]

lemma left_exact (S : HodgeSDR R A H) (g : A →ₗ[R] K) (hg : ∀ a, g (S.d a) = 0)
    (a b : A) (hb : S.d b = 0) : g (S.d a * b) = 0 := by
  have h1 := hg (a * b)
  rwa [S.hleib, hb, mul_zero, add_zero] at h1

lemma d_right (S : HodgeSDR R A H) (x : H) (s : R) (hx : isHomogSign S x s) (b : A) :
    S.d (S.h x * b) = s • (S.h x * S.d b) := by
  rw [S.hleib, S.hdh, zero_mul, zero_add, hx.2, smul_mul_assoc]

lemma right_exact (S : HodgeSDR R A H) (g : A →ₗ[R] K) (hg : ∀ a, g (S.d a) = 0)
    (x : H) (s : R) (hx : isHomogSign S x s) (b : A) : g (S.h x * S.d b) = 0 := by
  have h1 := hg (S.h x * b)
  rw [d_right S x s hx, map_smul] at h1
  rcases hx.1 with rfl | rfl
  · simpa using h1
  · simpa using h1

lemma defect (S : HodgeSDR R A H) (x y z : H) :
    m2 S (m2 S x y) z - m2 S x (m2 S y z) =
      S.f (S.h x * S.d (S.G (S.h y * S.h z)) - S.d (S.G (S.h x * S.h y)) * S.h z) := by
  unfold m2
  rw [proj S _ (cocyc S x y), proj S _ (cocyc S y z), ← map_sub]
  congr 1
  noncomm_ring

end OMA_Helpers

open OMA_Helpers OMA.S_mo_103620 in
theorem OMA.solution : type_of% @OMA.S_mo_103620.main := by
  intro R A H H' _ _ _ _ _ _ _ S
  refine ⟨?_, ?_, ?_, ?_, defect S, ?_, ?_, ?_⟩
  · intro a
    refine ⟨by rw [S.hfh], S.hdh _, by rw [S.hfd, map_zero], fun ha => ?_⟩
    rw [proj S a ha]; abel
  · intro x y
    refine ⟨cocyc S x y, ?_⟩
    unfold m2
    rw [proj S _ (cocyc S y x)]; abel
  · intro u hu x
    unfold m2
    rw [hu, one_mul, mul_one, S.hfh]
    exact ⟨rfl, rfl⟩
  · intro x y s hs
    unfold m2
    rw [hs, map_smul]
  · intro x y z s hx
    rw [← sub_eq_zero, defect, map_sub, right_exact S S.f S.hfd x s hx,
      left_exact S S.f S.hfd _ _ (S.hdh z), sub_zero]
  · intro S' hd _
    have hg : ∀ a, S'.f (S.d a) = 0 := fun a => by rw [← hd]; exact S'.hfd a
    have hp : ∀ a, S.d a = 0 → S'.h (S'.f a) = a - S.d (S'.G a) := fun a ha => by
      rw [proj S' a (by rw [hd]; exact ha), hd]
    refine ⟨fun x => ?_, fun y => ?_, fun x y s hx => ?_⟩
    · rw [hp _ (S.hdh x), map_sub, S.hfd, S.hfh, sub_zero]
    · rw [proj S _ (by rw [← hd]; exact S'.hdh y), map_sub, hg, S'.hfh, sub_zero]
    · have hy : S.d (S'.h (S'.f (S.h y))) = 0 := by rw [← hd]; exact S'.hdh _
      unfold m2
      rw [proj S _ (cocyc S x y), map_sub, hg, sub_zero, hp _ (S.hdh x), sub_mul, map_sub,
        left_exact S S'.f hg _ _ hy, sub_zero, hp _ (S.hdh y), mul_sub, map_sub,
        right_exact S S'.f hg x s hx, sub_zero]
  · intro x y z s hx hxy hyz
    have e1 : S.d (S.G (S.h x * S.h y)) = S.h x * S.h y := by
      have h1 := proj S _ (cocyc S x y)
      have h2 : S.f (S.h x * S.h y) = 0 := hxy
      rw [h2, map_zero] at h1
      exact (sub_eq_zero.mp h1.symm).symm
    have e2 : S.d (S.G (S.h y * S.h z)) = S.h y * S.h z := by
      have h1 := proj S _ (cocyc S y z)
      have h2 : S.f (S.h y * S.h z) = 0 := hyz
      rw [h2, map_zero] at h1
      exact (sub_eq_zero.mp h1.symm).symm
    refine ⟨?_, fun u v hu hv => ?_⟩
    · rw [map_sub, map_smul, d_right S x s hx, e2, S.hleib, e1, S.hdh, mul_zero, add_zero,
        mul_assoc, sub_self]
    · unfold m2
      rw [proj S u hu, proj S v hv, mul_sub, sub_mul, map_sub S.f (S.h x * v),
        map_sub S.f (u * S.h z), right_exact S S.f S.hfd x s hx,
        left_exact S S.f S.hfd _ _ (S.hdh z), sub_zero, sub_zero, mul_add, add_mul,
        smul_add]
      simp only [map_sub, map_add, map_smul]
      abel
