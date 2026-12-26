import OMAStatements.S_mo_428239
import Mathlib

open CategoryTheory OMA.S_mo_428239

namespace OMA_Helpers

lemma reduced_zmod (n : ℕ) : OMA.S_mo_428239.IsReduced (ZMod (n + 1).factorial) := by
  intro H hH
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, _, hy⟩ := hH _ (Nat.factorial_pos (n + 1)) x hx
  rw [AddSubgroup.mem_bot, ← hy, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

lemma div_QZ : IsDivisible QModZ := by
  intro n hn x
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨QuotientAddGroup.mk (q / n), ?_⟩
  rw [← QuotientAddGroup.mk_nsmul]
  congr 1
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [nsmul_eq_mul]
  field_simp

lemma factToQ_int (n : ℕ) (k : ℤ) :
    factToQ n (k : ZMod (n + 1).factorial) =
      QuotientAddGroup.mk ((k : ℚ) / ((n + 1).factorial : ℚ)) := by
  unfold factToQ
  rw [ZMod.lift_coe]
  rfl

lemma factStep_int (n : ℕ) (k : ℤ) :
    factStep n (k : ZMod (n + 1).factorial) = (((n + 2 : ℤ) * k : ℤ) : ZMod (n + 2).factorial) := by
  unfold factStep
  rw [ZMod.lift_coe]
  push_cast
  rfl

lemma factToQ_inj (n : ℕ) : Function.Injective (factToQ n) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [factToQ_int, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at ha
  obtain ⟨m, hm⟩ := ha
  have hpos : ((n + 1).factorial : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (n + 1)).ne'
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨m, ?_⟩
  rw [zsmul_eq_mul, mul_one, eq_div_iff hpos] at hm
  have : (k : ℚ) = (((n + 1).factorial : ℤ) * m : ℤ) := by
    push_cast; rw [← hm]; ring
  exact_mod_cast this

lemma factToQ_step (n : ℕ) (a : ZMod (n + 1).factorial) :
    factToQ (n + 1) (factStep n a) = factToQ n a := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [factStep_int, factToQ_int]
  erw [factToQ_int]
  congr 1
  have hpos : ((n + 1).factorial : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (n + 1)).ne'
  have h2 : (n + 2 : ℚ) ≠ 0 := by positivity
  rw [Nat.factorial_succ (n + 1)]
  push_cast
  rw [show (n + 1 + 1 : ℚ) = n + 2 by ring]
  exact mul_div_mul_left _ _ h2

lemma factToQ_surj (x : QModZ) : ∃ n, ∃ a, factToQ n a = x := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hd : q.den ∣ (q.den + 1).factorial := Nat.dvd_factorial q.den_pos (by omega)
  obtain ⟨c, hc⟩ := hd
  refine ⟨q.den, ((q.num * c : ℤ) : ZMod _), ?_⟩
  rw [factToQ_int]
  congr 1
  have hpos : ((q.den + 1).factorial : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  rw [div_eq_iff hpos, hc]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

section
variable {A : Type} [AddCommGroup A] (f : ∀ n : ℕ, ZMod (n + 1).factorial →+ A)
  (hf : ∀ n, (f (n + 1)).comp (factStep n) = f n)
include hf

lemma lift_le (n : ℕ) (a : ZMod (n + 1).factorial) (m : ℕ) (h : n ≤ m) :
    ∃ b, factToQ m b = factToQ n a ∧ f m b = f n a := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨a, rfl, rfl⟩
  | succ m _ ih =>
    obtain ⟨b, h1, h2⟩ := ih
    exact ⟨factStep m b, (factToQ_step m b).trans h1,
      (DFunLike.congr_fun (hf m) b).trans h2⟩

lemma wd (n m : ℕ) (a : ZMod (n + 1).factorial) (b : ZMod (m + 1).factorial)
    (h : factToQ n a = factToQ m b) : f n a = f m b := by
  obtain ⟨a', h1, h2⟩ := lift_le f hf n a (max n m) (le_max_left _ _)
  obtain ⟨b', h3, h4⟩ := lift_le f hf m b (max n m) (le_max_right _ _)
  rw [← h2, ← h4, factToQ_inj _ (h1.trans (h.trans h3.symm))]

lemma exists_desc : ∃ h : QModZ →+ A, ∀ n, h.comp (factToQ n) = f n := by
  choose N a ha using factToQ_surj
  refine ⟨AddMonoidHom.mk' (fun x => f (N x) (a x)) ?_, ?_⟩
  · intro x y
    obtain ⟨a', h1, h2⟩ := lift_le f hf _ (a x) (max (N x) (N y)) (le_max_left _ _)
    obtain ⟨b', h3, h4⟩ := lift_le f hf _ (a y) (max (N x) (N y)) (le_max_right _ _)
    rw [← h2, ← h4, ← map_add]
    apply wd f hf
    rw [map_add, h1, h3, ha, ha, ha]
  · intro n
    ext1 z
    exact wd f hf _ _ _ _ (ha _)

end

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_428239.main := by
  refine ⟨?_, ?_, reduced_zmod, div_QZ, ?_, fun n => AddMonoidHom.ext (factToQ_step n), ?_, ?_⟩
  · intro J _ A M _ _ ι hι D c a e hc
    refine ⟨⟨a, fun j => hι.preimage (c.leg j ≫ e.hom), ?_⟩, rfl, ?_, ?_⟩
    · intro j k u
      apply hι.map_injective
      have := c.w u
      simp only [Functor.comp_map] at this
      simp [← this]
    · intro c'
      obtain ⟨h, h1, h2⟩ := hc ⟨ι.obj c'.pt, fun j => ι.map (c'.leg j), fun u => by
        rw [Functor.comp_map, ← ι.map_comp, c'.w]⟩
      refine ⟨hι.preimage (e.inv ≫ h), ?_, ?_⟩
      · intro j
        apply hι.map_injective
        simpa using h1 j
      · intro g hg
        apply hι.map_injective
        have := h2 (e.hom ≫ ι.map g) (fun j => by
          have := congrArg ι.map (hg j)
          simpa using this)
        simp [← this]
    · intro j
      simp
  · intro J _ A M _ _ L ι adj hι D c hc
    refine ⟨⟨L.obj c.pt, fun j => hι.preimage (c.leg j ≫ adj.unit.app c.pt), ?_⟩, rfl, ?_, ?_⟩
    · intro j k u
      apply hι.map_injective
      have := c.w u
      simp only [Functor.comp_map] at this
      simp [← this]
    · intro c'
      obtain ⟨h, h1, h2⟩ := hc ⟨ι.obj c'.pt, fun j => ι.map (c'.leg j), fun u => by
        rw [Functor.comp_map, ← ι.map_comp, c'.w]⟩
      refine ⟨(adj.homEquiv _ _).symm h, ?_, ?_⟩
      · intro j
        apply hι.map_injective
        have h3 := (adj.homEquiv _ _).apply_symm_apply h
        rw [Adjunction.homEquiv_unit] at h3
        rw [ι.map_comp, hι.map_preimage, Category.assoc]
        erw [h3]
        exact h1 j
      · intro g hg
        rw [Equiv.eq_symm_apply]
        apply h2
        intro j
        have := congrArg ι.map (hg j)
        rw [Adjunction.homEquiv_unit]
        simpa using this
    · intro hi c'
      obtain ⟨h, h1, h2⟩ := hc c'
      refine ⟨inv (adj.unit.app c.pt) ≫ h, ?_, ?_⟩
      · intro j
        simpa using h1 j
      · intro g hg
        rw [IsIso.eq_inv_comp]
        apply h2
        intro j
        simpa using hg j
  · refine ⟨factToQ 1 1, 0, fun h => ?_⟩
    have := factToQ_inj 1 (h.trans (map_zero _).symm)
    revert this
    decide
  · intro A _ f hf
    obtain ⟨h, hh⟩ := exists_desc f hf
    refine ⟨h, hh, fun g hg => ?_⟩
    refine DFunLike.ext _ _ fun x => ?_
    obtain ⟨n, a, rfl⟩ := factToQ_surj x
    exact DFunLike.congr_fun ((hg n).trans (hh n).symm) a
  · intro A _ hA f hf n
    obtain ⟨h, hh⟩ := exists_desc f hf
    have hr : h.range = ⊥ := by
      apply hA
      rintro k hk _ ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := div_QZ k hk x
      exact ⟨h y, ⟨y, rfl⟩, (map_nsmul h k y).symm⟩
    rw [← hh n, AddMonoidHom.range_eq_bot_iff.mp hr, AddMonoidHom.zero_comp]
