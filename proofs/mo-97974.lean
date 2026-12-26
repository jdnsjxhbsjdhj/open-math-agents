import OMAStatements.S_mo_97974

open OMA.S_mo_97974 Module

namespace Sol97974

variable {k g : ℕ} [NeZero k] {ω : ℂ} (hω : IsPrimitiveRoot ω k)

noncomputable def χ : AddChar (ZMod k) ℂ := AddChar.zmodChar k hω.pow_eq_one

def pr (a c : Flux k g) : ZMod k := ∑ i, a i * c i

lemma χ_val (t : ZMod k) : χ hω t = ω ^ t.val := AddChar.zmodChar_apply _ _

lemma pr_comm (a c : Flux k g) : pr a c = pr c a := by
  unfold pr; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma pr_add (a b c : Flux k g) : pr a (b + c) = pr a b + pr a c := by
  unfold pr; rw [← Finset.sum_add_distrib]; simp [mul_add]

lemma add_pr (a b c : Flux k g) : pr (a + b) c = pr a c + pr b c := by
  unfold pr; rw [← Finset.sum_add_distrib]; simp [add_mul]

lemma pr_neg (a c : Flux k g) : pr a (-c) = - pr a c := by
  unfold pr; simp

lemma neg_pr (a c : Flux k g) : pr (-a) c = - pr a c := by
  unfold pr; simp

lemma pr_zero (a : Flux k g) : pr a 0 = 0 := by unfold pr; simp

lemma orth (c : Flux k g) :
    ∑ a : Flux k g, χ hω (pr a c) = if c = 0 then (Fintype.card (Flux k g) : ℂ) else 0 := by
  classical
  split
  · next h => subst h; simp [pr_zero]
  · next h =>
    let ψ : AddChar (Flux k g) ℂ :=
      { toFun := fun a => χ hω (pr a c)
        map_zero_eq_one' := by
          rw [pr_comm, pr_zero, AddChar.map_zero_eq_one]
        map_add_eq_mul' := fun a b => by rw [add_pr, AddChar.map_add_eq_mul] }
    have : ψ ≠ 0 := by
      intro h0
      apply h
      funext i
      have h1 := DFunLike.congr_fun h0 (Pi.single i 1)
      have h2 : pr (Pi.single i 1) c = c i := by
        unfold pr
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      have h3 : χ hω (c i) = 1 := by
        rw [← h2]; exact h1
      rw [χ_val] at h3
      have h4 := (hω.pow_eq_one_iff_dvd _).1 h3
      have h5 : (c i).val = 0 := Nat.eq_zero_of_dvd_of_lt h4 (ZMod.val_lt _)
      exact (ZMod.val_eq_zero _).1 h5
    exact AddChar.sum_eq_zero_iff_ne_zero.2 this

variable {V : Type} [AddCommGroup V] [Module ℂ V] (R : Rep k g ω V)

noncomputable def P (c : Flux k g) : V →ₗ[ℂ] V :=
  (Fintype.card (Flux k g) : ℂ)⁻¹ • ∑ a, χ hω (-pr a c) • R.U a

lemma P_apply (c : Flux k g) (v : V) :
    P hω R c v = (Fintype.card (Flux k g) : ℂ)⁻¹ • ∑ a, χ hω (-pr a c) • R.U a v := by
  simp [P, LinearMap.sum_apply]

lemma U_P (a c : Flux k g) (v : V) : R.U a (P hω R c v) = χ hω (pr a c) • P hω R c v := by
  rw [P_apply, map_smul, map_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun b => ?_
  have h : R.U a (R.U b v) = R.U (a + b) v := by rw [R.U_add]; rfl
  rw [map_smul, h, smul_smul, Equiv.coe_addLeft, ← AddChar.map_add_eq_mul]
  congr 2
  rw [add_pr]; ring

lemma P_U (a c : Flux k g) (v : V) : P hω R c (R.U a v) = χ hω (pr a c) • P hω R c v := by
  rw [← U_P, P_apply, P_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have h : R.U b (R.U a v) = R.U a (R.U b v) := by
    have h1 : ∀ x y, R.U x (R.U y v) = R.U (x + y) v := fun x y => by rw [R.U_add]; rfl
    rw [h1, h1, add_comm]
  rw [map_smul, h]

lemma sum_P (v : V) : ∑ c, P hω R c v = v := by
  classical
  have h : ∀ a : Flux k g, ∑ c : Flux k g, χ hω (-pr a c)
      = if a = 0 then (Fintype.card (Flux k g) : ℂ) else 0 := by
    intro a
    have e : ∀ c : Flux k g, -pr a c = pr c (-a) := fun c => by
      rw [pr_comm c, neg_pr]
    simp only [e, orth hω, neg_eq_zero]
  simp only [P_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [← Finset.sum_smul, h, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [R.U_zero, smul_smul, inv_mul_cancel₀, one_smul]
  · rfl
  · exact_mod_cast Fintype.card_ne_zero

lemma P_eigen (d c : Flux k g) (v : V) (hv : ∀ a, R.U a v = χ hω (pr a c) • v) :
    P hω R d v = if d = c then v else 0 := by
  classical
  rw [P_apply]
  have h : ∀ a : Flux k g, χ hω (-pr a d) • R.U a v = χ hω (pr a (c - d)) • v := by
    intro a
    rw [hv, smul_smul, ← AddChar.map_add_eq_mul, sub_eq_add_neg c, pr_add, pr_neg, add_comm]
  simp only [h, ← Finset.sum_smul, orth hω, sub_eq_zero]
  by_cases hcd : d = c
  · subst hcd
    rw [if_pos rfl, if_pos rfl, smul_smul, inv_mul_cancel₀, one_smul]
    exact_mod_cast Fintype.card_ne_zero
  · rw [if_neg hcd, if_neg (Ne.symm hcd), zero_smul, smul_zero]

lemma weyl' (a b : Flux k g) (v : V) : R.U a (R.W b v) = χ hω (pr a b) • R.W b (R.U a v) := by
  rw [χ_val]; exact R.weyl a b v

lemma P_W (b c : Flux k g) (v : V) : P hω R c (R.W b v) = R.W b (P hω R (c - b) v) := by
  rw [P_apply, P_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, weyl' hω, smul_smul, ← AddChar.map_add_eq_mul]
  congr 2
  rw [sub_eq_add_neg, pr_add, pr_neg]; ring

lemma W_neg (c : Flux k g) (v : V) : R.W c (R.W (-c) v) = v ∧ R.W (-c) (R.W c v) = v := by
  have h : ∀ x y, R.W x (R.W y v) = R.W (x + y) v := fun x y => by rw [R.W_add]; rfl
  constructor <;> rw [h] <;> simp [R.W_zero]

noncomputable def coord (c : Flux k g) : V →ₗ[ℂ] fixed R :=
  LinearMap.codRestrict (fixed R) (R.W (-c) ∘ₗ P hω R c) fun v a => by
    show R.U a (R.W (-c) (P hω R c v)) = R.W (-c) (P hω R c v)
    rw [weyl' hω, U_P, map_smul, smul_smul, ← AddChar.map_add_eq_mul, pr_neg,
      neg_add_cancel, AddChar.map_zero_eq_one, one_smul]

lemma W_fixed (c : Flux k g) (m : fixed R) (a : Flux k g) :
    R.U a (R.W c (m : V)) = χ hω (pr a c) • R.W c (m : V) := by
  rw [weyl' hω, m.2 a]

noncomputable def E : V ≃ₗ[ℂ] (Flux k g → fixed R) :=
  LinearEquiv.ofLinear (LinearMap.pi (coord hω R))
    (∑ c, R.W c ∘ₗ (fixed R).subtype ∘ₗ LinearMap.proj c)
    (by
      classical
      refine LinearMap.ext fun f => funext fun d => Subtype.ext ?_
      show R.W (-d) (P hω R d ((∑ c, R.W c ∘ₗ (fixed R).subtype ∘ₗ LinearMap.proj c) f)) = (f d : V)
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.proj_apply, map_sum]
      rw [Finset.sum_eq_single d]
      · rw [P_eigen hω R d d _ (W_fixed hω R d (f d)), if_pos rfl]
        exact (W_neg R d _).2
      · intro c _ hc
        rw [P_eigen hω R d c _ (W_fixed hω R c (f c)), if_neg hc.symm, map_zero]
      · simp)
    (by
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply,
        Submodule.subtype_apply, LinearMap.proj_apply, LinearMap.pi_apply]
      conv_rhs => rw [← sum_P hω R v]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact (W_neg R c _).1)

lemma E_apply (v : V) (c : Flux k g) : ((E hω R v c : fixed R) : V) = R.W (-c) (P hω R c v) := rfl

lemma E_U (a : Flux k g) (v : V) (c : Flux k g) :
    E hω R (R.U a v) c = χ hω (pr a c) • E hω R v c := by
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, E_apply, E_apply, P_U, map_smul]

lemma E_W (b : Flux k g) (v : V) (c : Flux k g) : E hω R (R.W b v) c = E hω R v (c - b) := by
  refine Subtype.ext ?_
  rw [E_apply, E_apply, P_W]
  have h : ∀ x y z, R.W x (R.W y z) = R.W (x + y) z := fun x y z => by rw [R.W_add]; rfl
  rw [h]
  congr 2
  abel

lemma card_flux : Fintype.card (Flux k g) = k ^ g := by
  simp [ZMod.card]

include hω in
lemma dim [FiniteDimensional ℂ V] : finrank ℂ V = k ^ g * finrank ℂ (fixed R) := by
  rw [(E hω R).finrank_eq, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, card_flux,
    smul_eq_mul]

include hω in
lemma fixed_one [FiniteDimensional ℂ V] (h : finrank ℂ V = k ^ g) : finrank ℂ (fixed R) = 1 := by
  have h1 := dim hω R
  rw [h] at h1
  have hk : 0 < k ^ g := pow_pos (Nat.pos_of_ne_zero (NeZero.ne k)) _
  exact Nat.eq_of_mul_eq_mul_left hk (by rw [mul_one]; exact h1.symm)

noncomputable def model : Rep k g ω (Flux k g → ℂ) where
  U a :=
    { toFun := fun f c => χ hω (pr a c) * f c
      map_add' := fun f h => by funext c; simp [mul_add]
      map_smul' := fun z f => by funext c; simp [mul_left_comm] }
  W b :=
    { toFun := fun f c => f (c - b)
      map_add' := fun f h => rfl
      map_smul' := fun z f => rfl }
  U_zero := by
    refine LinearMap.ext fun f => funext fun c => ?_
    show χ hω (pr 0 c) * f c = f c
    rw [pr_comm, pr_zero, AddChar.map_zero_eq_one, one_mul]
  U_add a b := by
    refine LinearMap.ext fun f => funext fun c => ?_
    show χ hω (pr (a + b) c) * f c = χ hω (pr a c) * (χ hω (pr b c) * f c)
    rw [add_pr, AddChar.map_add_eq_mul, mul_assoc]
  W_zero := by
    refine LinearMap.ext fun f => funext fun c => ?_
    show f (c - 0) = f c
    rw [sub_zero]
  W_add a b := by
    refine LinearMap.ext fun f => funext fun c => ?_
    show f (c - (a + b)) = f (c - a - b)
    rw [sub_sub]
  weyl a b f := by
    funext c
    show χ hω (pr a c) * f (c - b) = ω ^ (pr a b).val * (χ hω (pr a (c - b)) * f (c - b))
    rw [← χ_val hω, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    rw [sub_eq_add_neg, pr_add, pr_neg]; ring

end Sol97974

theorem OMA.solution : type_of% @OMA.S_mo_97974.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k g _ ω hω V _ _ _ R
    refine ⟨⟨Sol97974.E hω R, fun a v c => ?_, fun b v c => Sol97974.E_W hω R b v c⟩,
      Sol97974.dim hω R⟩
    rw [Sol97974.E_U, Sol97974.χ_val]
    rfl
  · intro k g _ ω hω V V' _ _ _ _ _ _ R R' hV hV'
    have h1 := Sol97974.fixed_one hω R hV
    have h1' := Sol97974.fixed_one hω R' hV'
    let τ : fixed R ≃ₗ[ℂ] fixed R' := LinearEquiv.ofFinrankEq _ _ (by rw [h1, h1'])
    let τP : (Flux k g → fixed R) ≃ₗ[ℂ] (Flux k g → fixed R') := LinearEquiv.piCongrRight fun _ => τ
    let T : V ≃ₗ[ℂ] V' := (Sol97974.E hω R).trans (τP.trans (Sol97974.E hω R').symm)
    have ET : ∀ v c, Sol97974.E hω R' (T v) c = τ (Sol97974.E hω R v c) := by
      intro v c
      simp [T, τP]
    have TU : ∀ a v, T (R.U a v) = R'.U a (T v) := by
      intro a v
      apply (Sol97974.E hω R').injective
      funext c
      rw [ET, Sol97974.E_U, Sol97974.E_U, ET, map_smul]
    have TW : ∀ b v, T (R.W b v) = R'.W b (T v) := by
      intro b v
      apply (Sol97974.E hω R').injective
      funext c
      rw [ET, Sol97974.E_W, Sol97974.E_W, ET]
    refine ⟨T, TU, TW, fun T' hU hW => ?_⟩
    obtain ⟨m, hm, hspan⟩ := finrank_eq_one_iff'.1 h1
    let S : V → V := fun v => T.symm (T' v)
    have SU : ∀ a v, S (R.U a v) = R.U a (S v) := by
      intro a v
      apply T.injective
      simp only [S]
      rw [TU, T.apply_symm_apply, T.apply_symm_apply, hU]
    have SW : ∀ b v, S (R.W b v) = R.W b (S v) := by
      intro b v
      apply T.injective
      simp only [S]
      rw [TW, T.apply_symm_apply, T.apply_symm_apply, hW]
    have Sfix : S (m : V) ∈ fixed R := by
      intro a
      rw [← SU, m.2 a]
    obtain ⟨z, hz⟩ := hspan ⟨_, Sfix⟩
    have Sm : ∀ x : fixed R, S (x : V) = z • (x : V) := by
      intro x
      obtain ⟨t, rfl⟩ := hspan x
      have hz' : S (m : V) = z • (m : V) := (congrArg Subtype.val hz).symm
      have : S (t • (m : V)) = t • S (m : V) := by simp [S]
      rw [Submodule.coe_smul, this, hz', smul_comm]
    have Sall : ∀ v, S v = z • v := by
      intro v
      have hv := (Sol97974.E hω R).symm_apply_apply v
      have expand : v = ∑ c, R.W c ((Sol97974.E hω R v c : fixed R) : V) := by
        conv_lhs => rw [← Sol97974.sum_P hω R v]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Sol97974.E_apply]
        exact ((Sol97974.W_neg R c _).1).symm
      have Ssum : ∀ f : Flux k g → V, S (∑ c, f c) = ∑ c, S (f c) := by
        intro f; simp [S, map_sum]
      conv_lhs => rw [expand, Ssum]
      conv_rhs => rw [expand, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [SW, Sm, map_smul]
    have T'v : ∀ v, T' v = z • T v := by
      intro v
      have h := congrArg T (Sall v)
      simpa [S] using h
    refine ⟨z, ?_, T'v⟩
    intro hz0
    have h := T'v (m : V)
    rw [hz0, zero_smul] at h
    have : (m : V) = 0 := T'.injective (by rw [h, map_zero])
    exact hm (Subtype.ext this)
  · intro k g _ ω hω
    refine ⟨Sol97974.model hω, ?_, fun a f c => ?_⟩
    · rw [finrank_fintype_fun_eq_card, Sol97974.card_flux]
    · show Sol97974.χ hω (Sol97974.pr a c) * f c = _
      rw [Sol97974.χ_val]
      rfl
