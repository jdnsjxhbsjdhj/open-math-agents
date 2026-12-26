import OMAStatements.S_mo_116469

open OMA.S_mo_116469

namespace OMA
universe u

section General
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

private theorem tail_le {i j : ℕ} (h : i ≤ j) : tailIdeal 𝒜 j ≤ tailIdeal 𝒜 i :=
  fun _ hb d hd => hb d (lt_of_lt_of_le hd h)

private theorem graded_mul_tail {r i : ℕ} {a b : A}
    (ha : a ∈ 𝒜 r) (hb : b ∈ tailIdeal 𝒜 i) :
    a * b ∈ tailIdeal 𝒜 (r + i) ∧ b * a ∈ tailIdeal 𝒜 (r + i) := by
  classical
  have hs := (DirectSum.sum_support_decompose 𝒜 b).symm
  have hd (q : ℕ) (hq : q ∈ (DirectSum.decompose 𝒜 b).support) : i ≤ q := by
    by_contra! h
    exact (DFinsupp.mem_support_iff.mp hq) (hb q h)
  constructor
  · intro d h
    rw [hs, Finset.mul_sum, DirectSum.decompose_sum, DirectSum.sum_apply]
    refine Finset.sum_eq_zero fun q hq => ?_
    have := hd q hq
    exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜
      (SetLike.mul_mem_graded ha (DirectSum.decompose 𝒜 b q).2) (by omega))
  · intro d h
    rw [hs, Finset.sum_mul, DirectSum.decompose_sum, DirectSum.sum_apply]
    refine Finset.sum_eq_zero fun q hq => ?_
    have := hd q hq
    exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜
      (SetLike.mul_mem_graded (DirectSum.decompose 𝒜 b q).2 ha) (by omega))

private theorem tail_right (i : ℕ) : tailIdeal_mul_right_spec 𝒜 i := by
  classical
  intro a ha r
  rw [← DirectSum.sum_support_decompose 𝒜 r, Finset.mul_sum]
  exact (tailIdeal 𝒜 i).sum_mem fun d _ =>
    tail_le 𝒜 (by omega) (graded_mul_tail 𝒜 (DirectSum.decompose 𝒜 r d).2 ha).2

private def zeroPart : A →ₗ[k] 𝒜 0 where
  toFun a := DirectSum.decompose 𝒜 a 0
  map_add' a b := by rw [DirectSum.decompose_add]; rfl
  map_smul' c a := by rw [DirectSum.decompose_smul]; rfl

private theorem zero_quot [Nontrivial A] (h0 : 𝒜 0 = Submodule.span k {1}) :
    Nonempty ((A ⧸ tailIdeal 𝒜 1) ≃ₗ[k] k) := by
  have hs : Function.Surjective (zeroPart 𝒜) := by
    intro y
    exact ⟨y, Subtype.ext (DirectSum.decompose_of_mem_same 𝒜 y.2)⟩
  have hk : (zeroPart 𝒜).ker = (tailIdeal 𝒜 1).restrictScalars k := by
    ext a
    change DirectSum.decompose 𝒜 a 0 = 0 ↔ ∀ j < 1, DirectSum.decompose 𝒜 a j = 0
    constructor
    · intro h j hj
      obtain rfl : j = 0 := by omega
      exact h
    · exact fun h => h 0 (by omega)
  let emb : k →ₗ[k] 𝒜 0 :=
    (Algebra.linearMap k A).codRestrict _ (fun c => by
      rw [h0, Submodule.mem_span_singleton]
      exact ⟨c, Algebra.smul_def c 1 |>.trans (mul_one _)⟩)
  have he : Function.Bijective emb := by
    constructor
    · intro x y h
      exact (FaithfulSMul.algebraMap_injective k A) (congrArg Subtype.val h)
    · intro y
      have hy : (y : A) ∈ Submodule.span k {1} := h0 ▸ y.2
      rw [Submodule.mem_span_singleton] at hy
      obtain ⟨c, hc⟩ := hy
      exact ⟨c, Subtype.ext (by simpa [emb, Algebra.smul_def] using hc)⟩
  have q : (A ⧸ (tailIdeal 𝒜 1).restrictScalars k) ≃ₗ[k] 𝒜 0 := by
    rw [← hk]
    exact (zeroPart 𝒜).quotKerEquivOfSurjective hs
  exact ⟨q.trans (LinearEquiv.ofBijective emb he).symm⟩

variable {M : Type u} [AddCommGroup M] [Module A M]

private theorem eval_mk {i : ℕ} (f : (A ⧸ tailIdeal 𝒜 i) →ₗ[A] M) (a : A) :
    f (Submodule.Quotient.mk a) = a • f (Submodule.Quotient.mk 1) := by
  rw [← f.map_smul]
  congr 1
  change Submodule.Quotient.mk a = Submodule.Quotient.mk (a * 1)
  rw [mul_one]

private def evalEquiv (i : ℕ) : ((A ⧸ tailIdeal 𝒜 i) →ₗ[A] M) ≃+ annSubmod 𝒜 M i where
  toFun f := ⟨f (Submodule.Quotient.mk 1), fun a ha => by
    rw [← eval_mk 𝒜 f a, (Submodule.Quotient.mk_eq_zero _).mpr ha, map_zero]⟩
  invFun m := (tailIdeal 𝒜 i).liftQ
    { toFun := fun a => a • m.1
      map_add' := fun a b => add_smul a b m.1
      map_smul' := fun a b => mul_smul a b m.1 }
    (fun a ha => LinearMap.mem_ker.mpr (m.2 a ha))
  left_inv f := by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H a => exact (eval_mk 𝒜 f a).symm
  right_inv m := Subtype.ext (one_smul A m.1)
  map_add' _ _ := rfl

private def colimEval : ColimHom 𝒜 M → torsionSubmod 𝒜 M :=
  Quotient.lift (fun p => ⟨(evalEquiv 𝒜 p.1 p.2).1, ⟨p.1, (evalEquiv 𝒜 p.1 p.2).2⟩⟩)
    (fun _ _ ⟨_, _, _, h⟩ => Subtype.ext (LinearMap.congr_fun h (Submodule.Quotient.mk 1)))

private theorem colimEval_bij : Function.Bijective (colimEval 𝒜 (M := M)) := by
  constructor
  · intro x y h
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        apply Quotient.sound
        refine ⟨max x.1 y.1, le_max_left _ _, le_max_right _ _, LinearMap.ext fun q => ?_⟩
        induction q using Submodule.Quotient.induction_on with
        | H a =>
          change x.2 (Submodule.Quotient.mk a) = y.2 (Submodule.Quotient.mk a)
          rw [eval_mk 𝒜 x.2, eval_mk 𝒜 y.2]
          exact congrArg (a • ·) (congrArg Subtype.val h)
  · intro m
    obtain ⟨i, hi⟩ := m.2
    exact ⟨Quotient.mk _ ⟨i, (evalEquiv 𝒜 i).symm ⟨m.1, hi⟩⟩,
      Subtype.ext (one_smul A m.1)⟩

private def restrictTorsion {N : Type u} [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) :
    torsionSubmod 𝒜 M →ₗ[A] torsionSubmod 𝒜 N :=
  (f.comp (torsionSubmod 𝒜 M).subtype).codRestrict _ fun m => by
    obtain ⟨i, hi⟩ := m.2
    exact ⟨i, fun a ha => by
      change a • f m.1 = 0
      rw [← f.map_smul, hi a ha, map_zero]⟩

end General

end OMA

open OMA
theorem OMA.solution : type_of% @OMA.S_mo_116469.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k A _ _ _ _ 𝒜 _ h0
    exact ⟨fun i => tail_le 𝒜 (by omega), tail_right 𝒜,
      fun _ _ _ ha _ hb => graded_mul_tail 𝒜 ha hb, zero_quot 𝒜 h0⟩
  · intro k A _ _ _ 𝒜 _ M _ _
    let e := Equiv.ofBijective (colimEval 𝒜 (M := M)) (colimEval_bij 𝒜)
    refine ⟨fun i => ⟨evalEquiv 𝒜 i, fun _ => rfl, fun _ _ => rfl⟩, e.symm, ?_, ?_⟩
    · intro m
      obtain ⟨i, hi⟩ := m.2
      let f := (evalEquiv 𝒜 i).symm ⟨m.1, hi⟩
      refine ⟨i, f, e.injective ?_, one_smul A m.1⟩
      exact (e.apply_symm_apply m).trans (Subtype.ext (one_smul A m.1)).symm
    · intro i f
      rfl
  · intro k A _ _ _ 𝒜 _ K M N _ _ _ _ _ _ ι π hinj hex
    refine ⟨restrictTorsion 𝒜 ι, restrictTorsion 𝒜 π, fun _ => rfl, fun _ => rfl,
      fun x y h => Subtype.ext (hinj (congrArg Subtype.val h)), ?_⟩
    ext y
    constructor
    · intro hy
      have hy' : y.1 ∈ LinearMap.ker π := LinearMap.mem_ker.mpr
        (congrArg Subtype.val (LinearMap.mem_ker.mp hy))
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (hex ▸ hy')
      obtain ⟨i, hi⟩ := y.2
      refine ⟨⟨x, ⟨i, fun a ha => hinj ?_⟩⟩, Subtype.ext hx⟩
      rw [map_smul, hx, hi a ha, map_zero]
    · rintro ⟨x, rfl⟩
      have hx : ι x.1 ∈ LinearMap.ker π := hex.symm ▸ LinearMap.mem_range_self ι x.1
      exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hx))
  · intro k _ 𝒜 _ h𝒜
    have hcoeff (a : Polynomial k) (d : ℕ) :
        (DirectSum.decompose 𝒜 a d : Polynomial k).coeff d = a.coeff d := by
      classical
      have he := congrArg (fun p : Polynomial k => p.coeff d) (DirectSum.sum_support_decompose 𝒜 a)
      simp only [Polynomial.finset_sum_coeff] at he
      rw [← he]
      symm
      apply Finset.sum_eq_single d
      · intro j _ hj
        have h : (DirectSum.decompose 𝒜 a j : Polynomial k) ∈ polyDegSub k j :=
          (h𝒜 j) ▸ (DirectSum.decompose 𝒜 a j).2
        exact h d (Ne.symm hj)
      · intro h
        rw [DFinsupp.notMem_support_iff.mp h]
        rfl
    constructor
    · apply bot_unique
      intro p hp
      obtain ⟨i, hi⟩ := hp
      have hx : (Polynomial.X : Polynomial k) ^ i ∈ 𝒜 i := by
        rw [h𝒜]
        intro d hd
        simp [Polynomial.coeff_X_pow, hd, Ne.symm hd]
      have hxi : (Polynomial.X : Polynomial k) ^ i ∈ tailIdeal 𝒜 i :=
        fun j hj => Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 hx (by omega))
      exact (mul_eq_zero.mp (hi _ hxi)).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
    · intro n
      apply top_unique
      intro m _
      refine ⟨n, fun a ha => ?_⟩
      have hab : (Polynomial.X : Polynomial k) ^ n ∣ a := by
        rw [Polynomial.X_pow_dvd_iff]
        intro d hd
        rw [← hcoeff a d, ha d hd]
        rfl
      have ham : a ∈ Ideal.span ({Polynomial.X ^ n} : Set (Polynomial k)) :=
        Ideal.mem_span_singleton.mpr hab
      change Ideal.Quotient.mk _ a * m = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ham, zero_mul]

