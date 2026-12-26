import OMAStatements.S_mo_471755
import Mathlib
-- ID: mo-471755
-- UTC: 2026-12-25T16:20:06Z
-- SHA: b9ee5860892b16cab5d68ee9c00d1abed51edb11
-- Model: GPT-6

open CategoryTheory Limits OMA.S_mo_471755

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_471755.main := by
  classical
  intro l hl k K _ _ _ _
  have hn : (l : K) ≠ 0 := Nat.cast_ne_zero.mpr hl.out.ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P D _ _ _ _ _ _
    constructor
    · intro F h X
      rw [IsZero.iff_id_eq_zero]
      have e : l • 𝟙 X = 0 := by
        rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k l, zero_smul]
      have a := congrArg (fun f : X ⟶ X => F.map f) e
      simp only [Functor.map_nsmul, Functor.map_zero] at a
      rw [← Nat.cast_smul_eq_nsmul K, smul_eq_zero] at a
      simpa using a.resolve_left hn
    · intro G h Y
      rw [IsZero.iff_id_eq_zero, ← G.map_id]
      have e : 𝟙 Y = l • ((l : K)⁻¹ • 𝟙 Y) := by
        rw [← Nat.cast_smul_eq_nsmul K, smul_inv_smul₀ hn]
      rw [e]
      rw [Functor.map_nsmul, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k l, zero_smul]
  · intro W _ _
    constructor
    · intro hd hs
      letI := Fintype.ofFinite W
      let A := MonoidAlgebra k W
      let f := MonoidAlgebra.of k W
      let x : A := ∑ w : W, f w
      have left (w : W) : f w * x = x := by
        unfold x
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun i => (map_mul f w i).symm
      have right (w : W) : x * f w = x := by
        unfold x
        rw [Finset.sum_mul]
        exact Fintype.sum_equiv (Equiv.mulRight w) _ _ fun i => (map_mul f i w).symm
      have comm (a : A) : x * a = a * x := by
        induction a using MonoidAlgebra.induction_on with
        | of w => exact (right w).trans (left w).symm
        | add a b ha hb => rw [mul_add, add_mul, ha, hb]
        | smul r a ha => rw [mul_smul_comm, smul_mul_assoc, ha]
      have sq : x * x = 0 := by
        conv => lhs; rhs; unfold x
        rw [Finset.mul_sum]
        simp_rw [right]
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          ← Nat.cast_smul_eq_nsmul k, (CharP.cast_eq_zero_iff k l _).mpr hd, zero_smul]
      let I := Submodule.span A ({x} : Set A)
      obtain ⟨J, hJ⟩ := exists_isCompl I
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
        (show (1 : A) ∈ I ⊔ J by rw [hJ.sup_eq_top]; trivial)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
      have e : x * b = x := by
        calc
          _ = x * (c * x + b) := by rw [mul_add, ← mul_assoc, comm c, mul_assoc, sq, mul_zero, zero_add]
          _ = x := by rw [show c * x + b = 1 from hab, mul_one]
      have z := Submodule.disjoint_def.mp hJ.disjoint x (Submodule.subset_span (Set.mem_singleton x))
        (e ▸ (J.smul_mem x hb : x * b ∈ J))
      have t := congrArg (fun y : MonoidAlgebra k W => y.coeff 1) z
      change x.coeff 1 = (0 : MonoidAlgebra k W).coeff 1 at t
      unfold x at t
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at t
      simp [f, MonoidAlgebra.of_apply, Finsupp.single_apply] at t
    · letI : NeZero (Nat.card W : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
      infer_instance
  · intro W hW _ hc hp V _ _ hs w v
    letI : CommGroup W := { hW with mul_comm := hc }
    let A := MonoidAlgebra k W
    letI : CharP A l := charP_of_injective_algebraMap (algebraMap k A).injective l
    obtain ⟨n, hn'⟩ := hp w
    let f := MonoidAlgebra.of k W
    have z : (f w - 1) ^ l ^ n = 0 := by
      rw [sub_pow_char_pow, ← map_pow, hn', map_one, one_pow, sub_self]
    have a : f w - 1 ∈ Module.annihilator A V :=
      (IsSimpleModule.annihilator_isMaximal (R := A) (M := V)).isPrime.mem_of_pow_mem
        (l ^ n) (by rw [z]; exact Ideal.zero_mem _)
    have b := Module.mem_annihilator.mp a v
    rw [sub_smul, one_smul, sub_eq_zero] at b
    exact b
  · intro W _ _ _
    let A := MonoidAlgebra K W
    letI : NeZero (Nat.card W : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    obtain ⟨w, hw⟩ := exists_ne (1 : W)
    let f := MonoidAlgebra.of K W
    by_contra h
    have a : f w - 1 ∈ (⊤ : Submodule A A).annihilator := by
      rw [← IsSemisimpleModule.sSup_simples_eq_top, sSup_eq_iSup', Submodule.annihilator_iSup]
      apply Ideal.mem_iInf.mpr
      intro i
      apply Submodule.mem_annihilator.mpr
      intro v hv
      have tr : TrivialAction K W i.val := by
        by_contra hn'
        exact h ⟨i.val, inferInstance, inferInstance, i.property, hn'⟩
      rw [sub_smul, one_smul, sub_eq_zero]
      exact congrArg Subtype.val (tr w ⟨v,hv⟩)
    have b : (f w - 1) * 1 = 0 := Submodule.mem_annihilator.mp a 1 trivial
    rw [mul_one, sub_eq_zero] at b
    exact hw (MonoidAlgebra.of_injective (b.trans (map_one f).symm))
