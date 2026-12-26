import OMAStatements.S_mo_515604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_515604.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k A Q B _ _ _ _ _ _ _ π hπ f g hfg
    ext q
    obtain ⟨a, rfl⟩ := hπ q
    exact DFunLike.congr_fun hfg a
  · intro k σ _ _ hσ
    constructor
    · exact ⟨{
        toFun := fun f i => f (MvPolynomial.X i)
        invFun := fun g => MvPolynomial.aeval g
        left_inv := fun f => MvPolynomial.algHom_ext fun i => by simp
        right_inv := fun g => funext fun i => by simp }⟩
    · refine ⟨MvPolynomial.aeval (fun _ : σ => (0 : k)),
        MvPolynomial.aeval (fun _ : σ => (1 : k)), ?_⟩
      intro heq
      obtain ⟨i⟩ := hσ
      have h := DFunLike.congr_fun heq (MvPolynomial.X i)
      simp at h
  · intro k _ _ ε
    apply AlgHom.ext
    intro x
    have hε : ε DualNumber.eps = 0 := by
      apply IsReduced.eq_zero (ε DualNumber.eps)
      refine ⟨2, ?_⟩
      rw [← map_pow, sq, DualNumber.eps_mul_eps, map_zero]
    have hx : x = algebraMap k (DualNumber k) x.fst +
        algebraMap k (DualNumber k) x.snd * DualNumber.eps := by
      apply TrivSqZeroExt.ext
      · change x.fst = x.fst + x.snd * 0
        simp
      · change x.snd = 0 + (x.snd * 1 + 0 * 0)
        simp
    rw [hx, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hε, mul_zero, add_zero,
      map_add, map_mul, AlgHom.commutes, AlgHom.commutes,
      show TrivSqZeroExt.fstHom k k k DualNumber.eps = 0 from rfl, mul_zero, add_zero]
  · intro k _ t ht ht2
    let ε₂ : DualNumber k →ₐ[k] k :=
      { toFun := fun x => x.fst + x.snd * t
        map_one' := by simp
        map_mul' := fun x y => by
          simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
          calc x.fst * y.fst + (x.fst * y.snd + x.snd * y.fst) * t
              = x.fst * y.fst + (x.fst * y.snd + x.snd * y.fst) * t +
                x.snd * y.snd * (t * t) := by rw [ht2, mul_zero, add_zero]
            _ = (x.fst + x.snd * t) * (y.fst + y.snd * t) := by ring
        map_zero' := by simp
        map_add' := fun x y => by
          simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
          ring
        commutes' := fun r => by
          change r + 0 * t = r
          simp }
    refine ⟨TrivSqZeroExt.fstHom k k k, ε₂, ?_⟩
    intro heq
    have h := DFunLike.congr_fun heq DualNumber.eps
    change (0 : k) = 0 + 1 * t at h
    simp only [zero_add, one_mul] at h
    exact ht h.symm
