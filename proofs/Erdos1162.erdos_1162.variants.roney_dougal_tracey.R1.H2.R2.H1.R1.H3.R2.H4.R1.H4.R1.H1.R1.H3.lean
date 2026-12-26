import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H3

open Finset
open scoped commutatorElement

private abbrev vAct {α : Type*} (g : Equiv.Perm α) (v : α → ZMod 2) : α → ZMod 2 :=
  fun x => v (g⁻¹ x)

private abbrev commSub {α : Type*} (H : Subgroup (Equiv.Perm α))
    (M : AddSubgroup (α → ZMod 2)) (hM : ∀ h : H, ∀ v ∈ M, vAct h.1 v ∈ M) :
    AddSubgroup M :=
  AddSubgroup.closure { w : M | ∃ (h : H) (v : M),
    w = ⟨vAct h.1 v.1 - v.1, M.sub_mem (hM h v.1 v.2) v.2⟩ }

private lemma exists_mem_inf_center_ne_one {Q : Type*} [Group Q] [Finite Q]
    (hQ : IsPGroup 2 Q) (M : Subgroup Q) [M.Normal] (hM : M ≠ ⊥) :
    ∃ z : Q, z ∈ M ∧ z ∈ Subgroup.center Q ∧ z ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  have hMnt : Nontrivial M := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    apply hM
    ext x
    constructor
    · intro hx; exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : M) 1)
    · intro hx; rw [Subgroup.mem_bot.mp hx]; exact M.one_mem
  have hM2 : IsPGroup 2 M := fun x => by
    obtain ⟨r, hr⟩ := hQ x.1
    exact ⟨r, Subtype.ext hr⟩
  have hdvd : 2 ∣ Nat.card M := by
    obtain ⟨k, hk0, hk⟩ := hM2.nontrivial_iff_card.mp hMnt
    exact hk.symm ▸ dvd_pow_self 2 (ne_of_gt hk0)
  let : MulAction Q M :=
    { smul := fun g x => ⟨g * x.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 g⟩
      one_smul := fun x => Subtype.ext (by change (1 : Q) * x.1 * 1⁻¹ = x.1; simp)
      mul_smul := fun g₁ g₂ x => Subtype.ext (by
        change (g₁ * g₂) * x.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * x.1 * g₂⁻¹) * g₁⁻¹; group) }
  have h1fix : (1 : M) ∈ MulAction.fixedPoints Q M := by
    intro g; apply Subtype.ext; change g * (1 : Q) * g⁻¹ = 1; simp
  obtain ⟨z, hzfix, hzne⟩ :=
    hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hdvd h1fix
  refine ⟨z.1, z.2, ?_, fun h => hzne (Subtype.ext h.symm)⟩
  rw [Subgroup.mem_center_iff]
  intro g
  have h := congrArg Subtype.val (hzfix g)
  change g * z.1 * g⁻¹ = z.1 at h
  calc g * z.1 = (g * z.1 * g⁻¹) * g := by group
    _ = z.1 * g := by rw [h]

private lemma commutator_eq_bot_iff {G : Type*} [Group G] :
    commutator G = ⊥ ↔ ∀ x y : G, x * y = y * x := by
  constructor
  · intro h x y
    have hc : ⁅x, y⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    rw [h, Subgroup.mem_bot, commutatorElement_def] at hc
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = y * x := by rw [hc, one_mul]
  · intro h
    rw [eq_bot_iff]
    unfold commutator
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro c ⟨x, _, y, _, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_bot, commutatorElement_def, h x y]
    group

private lemma card_perm_orbit_two_pow {α : Type*} [Fintype α] [Nonempty α]
    (G : Subgroup (Equiv.Perm α)) (h2 : IsPGroup 2 G) (ht : MulAction.IsPretransitive G α) :
    ∃ k : ℕ, Fintype.card α = 2 ^ k := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  obtain ⟨x⟩ := ‹Nonempty α›
  have horb : Nat.card (MulAction.orbit G x) = Fintype.card α := by
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun y => y.1
        invFun := fun y => ⟨y, MulAction.exists_smul_eq G x y⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hdvd : Nat.card (MulAction.orbit G x) ∣ Nat.card G := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer G x)
    have heq : Nat.card (G ⧸ MulAction.stabilizer G x) = Nat.card (MulAction.orbit G x) :=
      Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x).symm
    rw [heq] at hmul
    exact ⟨Nat.card (MulAction.stabilizer G x), hmul⟩
  obtain ⟨a, ha⟩ := h2.exists_card_eq
  rw [horb, ha] at hdvd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨k, hk⟩

private lemma exists_central_involution_fpf {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α)
    (G : Subgroup (Equiv.Perm α)) (h2 : IsPGroup 2 G) (ht : MulAction.IsPretransitive G α) :
    ∃ w : G, w ∈ Subgroup.center G ∧ w * w = 1 ∧ ∀ x : α, w.1 x ≠ x := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  have hntα : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne α
  obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq G x₀ y₀
  have hntG : Nontrivial G := ⟨⟨g₀, 1, fun h => hxy (by rw [← hg₀, h]; rfl)⟩⟩
  have := h2.center_nontrivial
  obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center G)
  have hz_ne : (z : G) ≠ 1 := fun h => hz1 (Subtype.ext h)
  obtain ⟨r, hr⟩ := h2 (z : G)
  have hord_dvd : orderOf (z : G) ∣ 2 ^ r := orderOf_dvd_of_pow_eq_one hr
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at he
    exact hz_ne (orderOf_eq_one_iff.mp he)
  let w : G := (z : G) ^ (2 ^ (e - 1))
  have hw_ord : orderOf w = 2 := by
    dsimp only [w]
    rw [orderOf_pow' _ (by positivity), he]
    have hsub : 2 ^ e = 2 ^ (e - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel he_pos]
    rw [hsub, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by positivity)]
  have hw_ne : w ≠ 1 := fun h => by rw [h, orderOf_one] at hw_ord; omega
  have hw_sq : w * w = 1 := by
    have h1 := pow_orderOf_eq_one w
    rw [hw_ord, pow_two] at h1
    exact h1
  have hw_center : w ∈ Subgroup.center G := Subgroup.pow_mem (Subgroup.center G) z.2 _
  refine ⟨w, hw_center, hw_sq, fun x hx => hw_ne ?_⟩
  apply Subtype.ext; apply Equiv.ext; intro y
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  have hcomm : w * g = g * w := (Subgroup.mem_center_iff.mp hw_center g).symm
  change (w * g).1 x = g.1 x
  rw [hcomm]; change g.1 (w.1 x) = g.1 x; rw [hx]

private lemma card_quotient_involution_fpf {α : Type*} [Fintype α]
    (σ : Equiv.Perm α) (hsq : σ * σ = 1) (hfpf : ∀ x : α, σ x ≠ x) :
    2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) α) = Fintype.card α := by
  classical
  let Z : Subgroup (Equiv.Perm α) := Subgroup.zpowers σ
  have horb2 : ∀ x : α, Fintype.card {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} = 2 := by
    intro x
    let e : Bool ≃ {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} :=
      { toFun := fun b => if b then ⟨σ x, Quotient.sound' ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩⟩
                          else ⟨x, rfl⟩
        invFun := fun y => decide (y.1 = σ x)
        left_inv := fun b => by cases b <;> simp [Ne.symm (hfpf x)]
        right_inv := fun ⟨y, hy⟩ => by
          obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact' hy
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
          have hpow : σ ^ k = 1 ∨ σ ^ k = σ := by
            have h2 : σ ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hsq
            have hdiv : 2 * (k / 2) + k % 2 = k := Int.mul_ediv_add_emod k 2
            have hmod : σ ^ k = σ ^ (k % 2) := by
              conv_lhs => rw [← hdiv, zpow_add, zpow_mul, h2, one_zpow, one_mul]
            rw [hmod]
            have hlt := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < 2)
            have hge := Int.emod_nonneg k (by omega : (2 : ℤ) ≠ 0)
            have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
            rcases hcases with h0 | h1
            · left; simp [h0]
            · right; simp [h1]
          rcases hpow with h1 | h1
          · have hyx : y = x := by
              have : (1 : Equiv.Perm α) x = y := by simpa [h1] using hgx
              exact this.symm
            subst hyx; apply Subtype.ext; simp [Ne.symm (hfpf y)]
          · have hyx : y = σ x := by
              have : σ x = y := by simpa [h1] using hgx
              exact this.symm
            subst hyx; apply Subtype.ext; simp }
    simpa using (Fintype.card_congr e).symm
  have hsum : ∑ q : MulAction.orbitRel.Quotient Z α,
      Fintype.card {y : α // Quotient.mk'' y = q} = Fintype.card α := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun p => p.2.1
        invFun := fun y => ⟨Quotient.mk'' y, ⟨y, rfl⟩⟩
        left_inv := fun ⟨q, ⟨y, hy⟩⟩ => by subst hy; rfl
        right_inv := fun _ => rfl }
  have hconst : ∀ q : MulAction.orbitRel.Quotient Z α,
      Fintype.card {y : α // Quotient.mk'' y = q} = 2 := by
    intro q; obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact horb2 x
  rw [Finset.sum_congr rfl (fun q _ => hconst q)] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [Nat.card_eq_fintype_card, mul_comm]
  exact hsum

private lemma vAct_one {α : Type*} (v : α → ZMod 2) : vAct 1 v = v := rfl

private lemma vAct_mul {α : Type*} (g₁ g₂ : Equiv.Perm α) (v : α → ZMod 2) :
    vAct (g₁ * g₂) v = vAct g₁ (vAct g₂ v) := by
  funext x; rfl

private lemma vAct_add {α : Type*} (g : Equiv.Perm α) (v₁ v₂ : α → ZMod 2) :
    vAct g (v₁ + v₂) = vAct g v₁ + vAct g v₂ := rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

private lemma zmod2_neg_eq_self (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

private lemma card_commSub_quot_le_ker_mul_range {α β : Type*} [Fintype α] [Fintype β]
    {G : Type*} [Group G] (φ : G →* Equiv.Perm α) (ψ : G →* Equiv.Perm β)
    (M : AddSubgroup (α → ZMod 2)) (hM : ∀ h : φ.range, ∀ v ∈ M, vAct h.1 v ∈ M)
    (N : AddSubgroup (β → ZMod 2)) (hN : ∀ h : ψ.range, ∀ v ∈ N, vAct h.1 v ∈ N)
    (f : M →+ N)
    (heq : ∀ (g : G) (v : M),
      f ⟨vAct (φ g) v.1, hM ⟨φ g, ⟨g, rfl⟩⟩ v.1 v.2⟩ =
      ⟨vAct (ψ g) (f v).1, hN ⟨ψ g, ⟨g, rfl⟩⟩ (f v).1 (f v).2⟩) :
    let U : AddSubgroup (α → ZMod 2) := (f.ker).map M.subtype
    let V : AddSubgroup (β → ZMod 2) := (f.range).map N.subtype
    ∃ (hU : ∀ h : φ.range, ∀ v ∈ U, vAct h.1 v ∈ U)
      (hV : ∀ h : ψ.range, ∀ v ∈ V, vAct h.1 v ∈ V),
      Nat.card (M ⧸ commSub φ.range M hM) ≤
        Nat.card (U ⧸ commSub φ.range U hU) * Nat.card (V ⧸ commSub ψ.range V hV) := by
  intro U V
  have hU : ∀ h : φ.range, ∀ v ∈ U, vAct h.1 v ∈ U := by
    rintro ⟨_, ⟨g, rfl⟩⟩ v ⟨mv, hmv, rfl⟩
    refine ⟨⟨vAct (φ g) mv.1, hM ⟨φ g, ⟨g, rfl⟩⟩ mv.1 mv.2⟩, ?_, rfl⟩
    change f ⟨vAct (φ g) mv.1, hM ⟨φ g, ⟨g, rfl⟩⟩ mv.1 mv.2⟩ = 0
    rw [heq g mv]
    have h0 : f mv = 0 := hmv
    apply Subtype.ext
    change vAct (ψ g) (f mv).1 = 0
    rw [h0]; rfl
  have hV : ∀ h : ψ.range, ∀ v ∈ V, vAct h.1 v ∈ V := by
    rintro ⟨_, ⟨g, rfl⟩⟩ v ⟨nv, ⟨mv, rfl⟩, rfl⟩
    refine ⟨⟨vAct (ψ g) (f mv).1, hN ⟨ψ g, ⟨g, rfl⟩⟩ (f mv).1 (f mv).2⟩, ?_, rfl⟩
    exact ⟨⟨vAct (φ g) mv.1, hM ⟨φ g, ⟨g, rfl⟩⟩ mv.1 mv.2⟩, heq g mv⟩
  refine ⟨hU, hV, ?_⟩
  
  let fV : M →+ V :=
    { toFun := fun mv => ⟨(f mv).1, ⟨f mv, ⟨mv, rfl⟩, rfl⟩⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun a b => by apply Subtype.ext; simp }
  have hfV_surj : Function.Surjective fV := by
    rintro ⟨_, ⟨_, ⟨mv, rfl⟩, rfl⟩⟩
    exact ⟨mv, rfl⟩
  have hfV_comm : (commSub φ.range M hM).map fV = commSub ψ.range V hV := by
    apply le_antisymm
    · rw [AddSubgroup.map_le_iff_le_comap]
      unfold commSub
      rw [AddSubgroup.closure_le]
      rintro w ⟨⟨_, ⟨g, rfl⟩⟩, mv, rfl⟩
      apply AddSubgroup.subset_closure
      refine ⟨⟨ψ g, ⟨g, rfl⟩⟩, fV mv, ?_⟩
      apply Subtype.ext
      have h1 := congrArg Subtype.val (heq g mv)
      change (f ⟨vAct (φ g) mv.1 - mv.1, _⟩).1 = vAct (ψ g) (f mv).1 - (f mv).1
      have hsub : (⟨vAct (φ g) mv.1 - mv.1, M.sub_mem (hM ⟨φ g, ⟨g, rfl⟩⟩ mv.1 mv.2) mv.2⟩ : M) =
          ⟨vAct (φ g) mv.1, hM ⟨φ g, ⟨g, rfl⟩⟩ mv.1 mv.2⟩ - mv := Subtype.ext rfl
      rw [hsub, map_sub]
      exact congrArg (fun x => x - (f mv).1) h1
    · unfold commSub
      rw [AddSubgroup.closure_le]
      rintro w ⟨⟨_, ⟨g, rfl⟩⟩, vv, rfl⟩
      obtain ⟨mv, rfl⟩ := hfV_surj vv
      refine ⟨⟨vAct (φ g) mv.1 - mv.1, M.sub_mem (hM ⟨φ g, ⟨g, rfl⟩⟩ mv.1 mv.2) mv.2⟩,
        AddSubgroup.subset_closure ⟨⟨φ g, ⟨g, rfl⟩⟩, mv, rfl⟩, ?_⟩
      apply Subtype.ext
      have h1 := congrArg Subtype.val (heq g mv)
      have hsub : (⟨vAct (φ g) mv.1 - mv.1, M.sub_mem (hM ⟨φ g, ⟨g, rfl⟩⟩ mv.1 mv.2) mv.2⟩ : M) =
          ⟨vAct (φ g) mv.1, hM ⟨φ g, ⟨g, rfl⟩⟩ mv.1 mv.2⟩ - mv := Subtype.ext rfl
      rw [hsub, map_sub]
      exact congrArg (fun x => x - (f mv).1) h1
  let qM := QuotientAddGroup.mk' (commSub φ.range M hM)
  let qV := QuotientAddGroup.mk' (commSub ψ.range V hV)
  let pV : (M ⧸ commSub φ.range M hM) →+ (V ⧸ commSub ψ.range V hV) :=
    QuotientAddGroup.map (commSub φ.range M hM) (commSub ψ.range V hV) fV
      (by rw [← AddSubgroup.map_le_iff_le_comap, hfV_comm])
  have hpV_surj : Function.Surjective pV := by
    intro y
    obtain ⟨vv, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    obtain ⟨mv, rfl⟩ := hfV_surj vv
    exact ⟨qM mv, rfl⟩
  let inclU : U →+ M :=
    { toFun := fun uv => ⟨uv.1, by obtain ⟨mv, _, h⟩ := uv.2; exact h ▸ mv.2⟩
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  let pU : (U ⧸ commSub φ.range U hU) →+ (M ⧸ commSub φ.range M hM) :=
    QuotientAddGroup.lift (commSub φ.range U hU) (qM.comp inclU) (by
      intro u hu
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
      change QuotientAddGroup.mk (inclU u) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      have hle : (commSub φ.range U hU).map inclU ≤ commSub φ.range M hM := by
        rw [AddSubgroup.map_le_iff_le_comap]
        unfold commSub
        rw [AddSubgroup.closure_le]
        rintro w ⟨h, uv, rfl⟩
        exact AddSubgroup.subset_closure ⟨h, inclU uv, Subtype.ext rfl⟩
      exact hle ⟨u, hu, rfl⟩)
  have hker_le : pV.ker ≤ pU.range := by
    intro q hq
    obtain ⟨mv, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    have hmem : fV mv ∈ commSub ψ.range V hV := by
      rw [AddMonoidHom.mem_ker] at hq
      exact (QuotientAddGroup.eq_zero_iff _).mp hq
    rw [← hfV_comm] at hmem
    obtain ⟨c, hc, hcf⟩ := hmem
    have hkerU : mv - c ∈ f.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
      exact Subtype.ext (congrArg (fun v : V => v.1) hcf.symm)
    let u : U := ⟨(mv - c).1, ⟨mv - c, hkerU, rfl⟩⟩
    refine ⟨QuotientAddGroup.mk' (commSub φ.range U hU) u, ?_⟩
    change qM (mv - c) = qM mv
    have hc0 : qM c = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hc
    rw [map_sub, hc0, sub_zero]
  have hlag : Nat.card (M ⧸ commSub φ.range M hM) =
      Nat.card (V ⧸ commSub ψ.range V hV) * Nat.card pV.ker := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup pV.ker
    have h2 : Nat.card ((M ⧸ commSub φ.range M hM) ⧸ pV.ker) =
        Nat.card (V ⧸ commSub ψ.range V hV) :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective pV hpV_surj).toEquiv
    rw [h2] at h1
    exact h1
  have hker_card : Nat.card pV.ker ≤ Nat.card (U ⧸ commSub φ.range U hU) := by
    calc Nat.card pV.ker ≤ Nat.card pU.range :=
          Nat.card_le_card_of_injective (AddSubgroup.inclusion hker_le) (AddSubgroup.inclusion_injective _)
      _ ≤ Nat.card (U ⧸ commSub φ.range U hU) :=
          Nat.card_le_card_of_surjective pU.rangeRestrict pU.rangeRestrict_surjective
  rw [hlag, mul_comm]
  exact Nat.mul_le_mul_right _ hker_card

private lemma card_commSub_quot_le_two_pow_orbits {α : Type*} [Fintype α]
    (H : Subgroup (Equiv.Perm α)) (M : AddSubgroup (α → ZMod 2))
    (hM : ∀ h : H, ∀ v ∈ M, vAct h.1 v ∈ M) (g : H) :
    Nat.card (M ⧸ commSub H M hM) ≤
      2 ^ Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers g.1) α) := by
  classical
  let Tg : M →+ M :=
    { toFun := fun v => ⟨vAct g.1 v.1 - v.1, M.sub_mem (hM g v.1 v.2) v.2⟩
      map_zero' := by apply Subtype.ext; funext x; simp [vAct]
      map_add' := fun a b => by
        apply Subtype.ext; funext x
        change a.1 (g.1⁻¹ x) + b.1 (g.1⁻¹ x) - (a.1 x + b.1 x) =
          (a.1 (g.1⁻¹ x) - a.1 x) + (b.1 (g.1⁻¹ x) - b.1 x)
        ring }
  have hTrange : Tg.range ≤ commSub H M hM := by
    rintro _ ⟨v, rfl⟩
    exact AddSubgroup.subset_closure ⟨g, v, rfl⟩
  let qMap : (M ⧸ Tg.range) →+ (M ⧸ commSub H M hM) :=
    QuotientAddGroup.map Tg.range (commSub H M hM) (AddMonoidHom.id M) hTrange
  have hqSurj : Function.Surjective qMap := by
    intro y
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    exact ⟨QuotientAddGroup.mk' Tg.range v, rfl⟩
  have hquot_le : Nat.card (M ⧸ commSub H M hM) ≤ Nat.card Tg.ker := by
    have h1 : Nat.card (M ⧸ commSub H M hM) ≤ Nat.card (M ⧸ Tg.range) :=
      Nat.card_le_card_of_surjective qMap hqSurj
    have h2 : Nat.card (M ⧸ Tg.range) = Nat.card Tg.ker := by
      have ha := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Tg.range
      have hb := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Tg.ker
      have hc : Nat.card (M ⧸ Tg.ker) = Nat.card Tg.range :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange Tg).toEquiv
      rw [hc] at hb
      have hpos : 0 < Nat.card Tg.range := Nat.card_pos
      exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)
    exact h2 ▸ h1
  let Orb := MulAction.orbitRel.Quotient (Subgroup.zpowers g.1) α
  let fKer : Tg.ker → (Orb → ZMod 2) := fun v o => v.1.1 (Quotient.exists_rep o).choose
  have hfKer_inj : Function.Injective fKer := by
    intro v₁ v₂ h
    apply Subtype.ext; apply Subtype.ext; funext x
    have hinv : ∀ (v : Tg.ker) (y : α), v.1.1 (g.1 y) = v.1.1 y := by
      intro v y
      have h0 := congrFun (congrArg Subtype.val v.2) (g.1 y)
      change v.1.1 (g.1⁻¹ (g.1 y)) - v.1.1 (g.1 y) = 0 at h0
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply, sub_eq_zero] at h0
      exact h0.symm
    have hpow : ∀ (v : Tg.ker) (j : ℤ) (y : α), v.1.1 ((g.1 ^ j) y) = v.1.1 y := by
      intro v j
      induction j using Int.induction_on with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hinv]
      | pred k ih =>
        intro y
        rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
        have h1 := hinv v (g.1⁻¹ y)
        simpa using h1.symm
    let o : Orb := Quotient.mk'' x
    let r : α := (Quotient.exists_rep o).choose
    have hr : Quotient.mk'' r = o := (Quotient.exists_rep o).choose_spec
    obtain ⟨⟨z, hz⟩, hzr⟩ := Quotient.exact' hr.symm
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    have hzr' : (g.1 ^ j) r = x := hzr
    rw [← hzr', hpow v₁ j r, hpow v₂ j r]
    exact congrFun h o
  calc Nat.card (M ⧸ commSub H M hM) ≤ Nat.card Tg.ker := hquot_le
    _ ≤ Nat.card (Orb → ZMod 2) := Nat.card_le_card_of_injective fKer hfKer_inj
    _ = 2 ^ Nat.card Orb := by
        rw [Nat.card_fun, show Nat.card (ZMod 2) = 2 by rw [Nat.card_eq_fintype_card, ZMod.card]]

private lemma four_mul_card_orbits_le {α : Type*} [Fintype α]
    (g : Equiv.Perm α) (hg2 : ∃ r : ℕ, g ^ (2 ^ r) = 1) (hfpf : ∀ x : α, (g * g) x ≠ x) :
    4 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers g) α) ≤ Fintype.card α := by
  classical
  let Z : Subgroup (Equiv.Perm α) := Subgroup.zpowers g
  have hne1 : ∀ x : α, g x ≠ x := fun x h => hfpf x (by simp [h])
  have hne3 : ∀ x : α, (g * g * g) x ≠ x := by
    intro x h3
    obtain ⟨r, hr⟩ := hg2
    have hstab3 : (g ^ 3) x = x := by simpa [pow_succ, mul_assoc] using h3
    have hstabr : (g ^ (2 ^ r)) x = x := by simp [hr]
    have hcop : Nat.Coprime 3 (2 ^ r) := Nat.Coprime.pow_right r (by decide +kernel)
    
    let a : ℤ := Nat.gcdA 3 (2 ^ r)
    let b : ℤ := Nat.gcdB 3 (2 ^ r)
    have hbez : (1 : ℤ) = (3 : ℤ) * a + (2 ^ r : ℤ) * b := by
      have h1 := Nat.gcd_eq_gcd_ab 3 (2 ^ r)
      rw [hcop.gcd_eq_one] at h1
      simpa [a, b] using h1
    have hzpow : ∀ (n : ℕ) (k : ℤ), (g ^ n) x = x → (g ^ ((n : ℤ) * k)) x = x := by
      intro n k hn
      rw [zpow_mul, zpow_natCast]
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hn, ih]
      | pred m ih =>
        rw [zpow_sub_one, Equiv.Perm.mul_apply]
        have hinv : (g ^ n)⁻¹ x = x := by
          apply (g ^ n).injective; simpa using hn.symm
        rw [hinv, ih]
    have hgx : g x = x := by
      have h2r := hzpow (2 ^ r) b hstabr
      push_cast at h2r
      calc g x = (g ^ (1 : ℤ)) x := by simp
        _ = (g ^ ((3 : ℤ) * a + (2 ^ r : ℤ) * b)) x := by rw [← hbez]
        _ = (g ^ ((3 : ℤ) * a)) ((g ^ ((2 ^ r : ℤ) * b)) x) := by rw [zpow_add]; rfl
        _ = (g ^ ((3 : ℤ) * a)) x := by rw [h2r]
        _ = x := hzpow 3 a hstab3
    exact hne1 x hgx
  have hfib : ∀ q : MulAction.orbitRel.Quotient Z α,
      4 ≤ Fintype.card {y : α // Quotient.mk'' y = q} := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    let a₀ : {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} :=
      ⟨x, rfl⟩
    let a₁ : {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} :=
      ⟨g x, Quotient.sound' ⟨⟨g, Subgroup.mem_zpowers g⟩, rfl⟩⟩
    let a₂ : {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} :=
      ⟨(g * g) x, Quotient.sound' ⟨⟨g * g, Z.mul_mem (Subgroup.mem_zpowers g) (Subgroup.mem_zpowers g)⟩, rfl⟩⟩
    let a₃ : {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} :=
      ⟨(g * g * g) x, Quotient.sound' ⟨⟨g * g * g, Z.mul_mem (Z.mul_mem (Subgroup.mem_zpowers g) (Subgroup.mem_zpowers g)) (Subgroup.mem_zpowers g)⟩, rfl⟩⟩
    let f : Fin 4 → {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} :=
      fun i => match i with | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f, a₀, a₁, a₂, a₃, Subtype.mk.injEq] at hij ⊢
      · exact absurd hij.symm (hne1 x)
      · exact absurd hij.symm (hfpf x)
      · exact absurd hij.symm (hne3 x)
      · exact absurd hij (hne1 x)
      · exact absurd (g.injective (by simpa using hij.symm)) (hne1 x)
      · exact absurd (g.injective (by simpa [mul_assoc] using hij.symm)) (hfpf x)
      · exact absurd hij (hfpf x)
      · exact absurd (g.injective (by simpa using hij)) (hne1 x)
      · exact absurd (g.injective (g.injective (by simpa [mul_assoc] using hij.symm))) (hne1 x)
      · exact absurd hij (hne3 x)
      · exact absurd (g.injective (by simpa [mul_assoc] using hij)) (hfpf x)
      · exact absurd (g.injective (g.injective (by simpa [mul_assoc] using hij))) (hne1 x)
    have hle := Fintype.card_le_of_injective f hfinj
    simpa using hle
  have hsum : ∑ q : MulAction.orbitRel.Quotient Z α,
      Fintype.card {y : α // Quotient.mk'' y = q} = Fintype.card α := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun p => p.2.1
        invFun := fun y => ⟨Quotient.mk'' y, ⟨y, rfl⟩⟩
        left_inv := fun ⟨q, ⟨y, hy⟩⟩ => by subst hy; rfl
        right_inv := fun _ => rfl }
  have hle : ∑ _q : MulAction.orbitRel.Quotient Z α, 4 ≤ Fintype.card α :=
    (Finset.sum_le_sum (fun q _ => hfib q)).trans hsum.le
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  rw [Nat.card_eq_fintype_card, mul_comm]
  exact hle

private lemma card_commSub_quot_le_two_pow_orbit_count {α : Type*} [Fintype α]
    (A : Subgroup (Equiv.Perm α)) (M : AddSubgroup (α → ZMod 2))
    (hM : ∀ a : A, ∀ v ∈ M, vAct a.1 v ∈ M)
    (htrans : ∀ q : MulAction.orbitRel.Quotient A α,
      ∃ a : A, ∀ x y : α, Quotient.mk'' x = q → Quotient.mk'' y = q →
        ∃ j : ℤ, (a.1 ^ j) x = y) :
    Nat.card (M ⧸ commSub A M hM) ≤
      2 ^ Nat.card (MulAction.orbitRel.Quotient A α) := by
  classical
  let Orb := MulAction.orbitRel.Quotient A α
  have hsub : ∀ S : Finset Orb,
      let MS : AddSubgroup (α → ZMod 2) :=
        { carrier := { v : α → ZMod 2 | v ∈ M ∧ ∀ x : α, (Quotient.mk'' x : Orb) ∉ S → v x = 0 }
          zero_mem' := ⟨M.zero_mem, fun _ _ => rfl⟩
          add_mem' := fun ha hb => ⟨M.add_mem ha.1 hb.1, fun x hx => by simp [ha.2 x hx, hb.2 x hx]⟩
          neg_mem' := fun ha => ⟨M.neg_mem ha.1, fun x hx => by simp [ha.2 x hx]⟩ }
      ∃ hMS : ∀ a : A, ∀ v ∈ MS, vAct a.1 v ∈ MS,
        Nat.card (MS ⧸ commSub A MS hMS) ≤ 2 ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      let M0 : AddSubgroup (α → ZMod 2) :=
        { carrier := { v : α → ZMod 2 | v ∈ M ∧ ∀ x : α, (Quotient.mk'' x : Orb) ∉ (∅ : Finset Orb) → v x = 0 }
          zero_mem' := ⟨M.zero_mem, fun _ _ => rfl⟩
          add_mem' := fun ha hb => ⟨M.add_mem ha.1 hb.1, fun x hx => by simp [ha.2 x hx, hb.2 x hx]⟩
          neg_mem' := fun ha => ⟨M.neg_mem ha.1, fun x hx => by simp [ha.2 x hx]⟩ }
      have hM0 : ∀ a : A, ∀ v ∈ M0, vAct a.1 v ∈ M0 := by
        intro a v hv
        refine ⟨hM a v hv.1, fun x hx => ?_⟩
        have hq : (Quotient.mk'' (a.1⁻¹ x) : Orb) = Quotient.mk'' x := Quotient.sound' ⟨a⁻¹, rfl⟩
        exact hv.2 (a.1⁻¹ x) (by rwa [hq])
      refine ⟨hM0, ?_⟩
      have hsub0 : Subsingleton M0 :=
        ⟨fun u v => Subtype.ext (funext fun x => by rw [u.2.2 x (by simp), v.2.2 x (by simp)])⟩
      have hq1 : Nat.card (M0 ⧸ commSub A M0 hM0) ≤ 1 :=
        Finite.card_le_one_iff_subsingleton.mpr (by
          constructor; intro x y
          obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (commSub A M0 hM0) x
          obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (commSub A M0 hM0) y
          rw [Subsingleton.elim u v])
      simpa using hq1
    | @insert o S ho ih =>
      obtain ⟨hMS, hcardS⟩ := ih
      let MIns : AddSubgroup (α → ZMod 2) :=
        { carrier := { v : α → ZMod 2 | v ∈ M ∧ ∀ x : α, (Quotient.mk'' x : Orb) ∉ insert o S → v x = 0 }
          zero_mem' := ⟨M.zero_mem, fun _ _ => rfl⟩
          add_mem' := fun ha hb => ⟨M.add_mem ha.1 hb.1, fun x hx => by simp [ha.2 x hx, hb.2 x hx]⟩
          neg_mem' := fun ha => ⟨M.neg_mem ha.1, fun x hx => by simp [ha.2 x hx]⟩ }
      have hMIns : ∀ a : A, ∀ v ∈ MIns, vAct a.1 v ∈ MIns := by
        intro a v hv
        refine ⟨hM a v hv.1, fun x hx => ?_⟩
        have hq : (Quotient.mk'' (a.1⁻¹ x) : Orb) = Quotient.mk'' x := Quotient.sound' ⟨a⁻¹, rfl⟩
        exact hv.2 (a.1⁻¹ x) (by rwa [hq])
      refine ⟨hMIns, ?_⟩
      
      let O := {x : α // (Quotient.mk'' x : Orb) = o}
      let resPerm : A →* Equiv.Perm O :=
        { toFun := fun a =>
            { toFun := fun x => ⟨a.1 x.1,
                (show (Quotient.mk'' (a.1 x.1) : Orb) = Quotient.mk'' x.1 from Quotient.sound' ⟨a, rfl⟩).trans x.2⟩
              invFun := fun x => ⟨a.1⁻¹ x.1,
                (show (Quotient.mk'' (a.1⁻¹ x.1) : Orb) = Quotient.mk'' x.1 from Quotient.sound' ⟨a⁻¹, rfl⟩).trans x.2⟩
              left_inv := fun x => Subtype.ext (by simp)
              right_inv := fun x => Subtype.ext (by simp) }
          map_one' := Equiv.ext fun _ => Subtype.ext rfl
          map_mul' := fun _ _ => Equiv.ext fun _ => Subtype.ext rfl }
      let f : MIns →+ (⊤ : AddSubgroup (O → ZMod 2)) :=
        { toFun := fun v => ⟨fun x => v.1 x.1, trivial⟩
          map_zero' := Subtype.ext rfl
          map_add' := fun _ _ => Subtype.ext rfl }
      have hN : ∀ h : resPerm.range, ∀ v ∈ (⊤ : AddSubgroup (O → ZMod 2)), vAct h.1 v ∈ (⊤ : AddSubgroup (O → ZMod 2)) :=
        fun _ _ _ => trivial
      have hMIns' : ∀ h : A.subtype.range, ∀ v ∈ MIns, vAct h.1 v ∈ MIns := by
        rintro ⟨_, ⟨a, rfl⟩⟩ v hv; exact hMIns a v hv
      have hres := card_commSub_quot_le_ker_mul_range A.subtype resPerm MIns hMIns' ⊤ hN f (fun a v => rfl)
      obtain ⟨hU, hV, hprod⟩ := hres
      
      have hEqM : Nat.card (MIns ⧸ commSub A MIns hMIns) =
          Nat.card (MIns ⧸ commSub A.subtype.range MIns hMIns') := by
        have hcs : commSub A MIns hMIns = commSub A.subtype.range MIns hMIns' := by
          unfold commSub; congr 1; ext w
          constructor
          · rintro ⟨a, v, rfl⟩; exact ⟨⟨a.1, ⟨a, rfl⟩⟩, v, rfl⟩
          · rintro ⟨⟨_, ⟨a, rfl⟩⟩, v, rfl⟩; exact ⟨a, v, rfl⟩
        rw [hcs]
      
      let MS : AddSubgroup (α → ZMod 2) :=
        { carrier := { v : α → ZMod 2 | v ∈ M ∧ ∀ x : α, (Quotient.mk'' x : Orb) ∉ S → v x = 0 }
          zero_mem' := ⟨M.zero_mem, fun _ _ => rfl⟩
          add_mem' := fun ha hb => ⟨M.add_mem ha.1 hb.1, fun x hx => by simp [ha.2 x hx, hb.2 x hx]⟩
          neg_mem' := fun ha => ⟨M.neg_mem ha.1, fun x hx => by simp [ha.2 x hx]⟩ }
      have hUeq : (f.ker).map MIns.subtype = MS := by
        ext v
        constructor
        · rintro ⟨mv, hmv, rfl⟩
          refine ⟨mv.2.1, fun x hxS => ?_⟩
          by_cases hxo : (Quotient.mk'' x : Orb) = o
          · exact congrFun (congrArg Subtype.val hmv) ⟨x, hxo⟩
          · exact mv.2.2 x (by simp [hxo, hxS])
        · rintro ⟨hvM, hvS⟩
          refine ⟨⟨v, hvM, fun x hx => hvS x (fun hxS => hx (Finset.mem_insert_of_mem hxS))⟩, ?_, rfl⟩
          apply Subtype.ext; funext x
          exact hvS x.1 (fun hxS => ho (x.2 ▸ hxS))
      have hUcard : Nat.card ((f.ker).map MIns.subtype ⧸ commSub A.subtype.range _ hU) ≤ 2 ^ S.card := by
        have htr : ∀ (U₁ U₂ : AddSubgroup (α → ZMod 2))
            (h₁ : ∀ h : A.subtype.range, ∀ v ∈ U₁, vAct h.1 v ∈ U₁)
            (h₂ : ∀ a : A, ∀ v ∈ U₂, vAct a.1 v ∈ U₂),
            U₁ = U₂ →
            Nat.card (U₁ ⧸ commSub A.subtype.range U₁ h₁) = Nat.card (U₂ ⧸ commSub A U₂ h₂) := by
          rintro U₁ _ h₁ h₂ rfl
          have hcs : commSub A.subtype.range U₁ h₁ = commSub A U₁ h₂ := by
            unfold commSub; congr 1; ext w
            constructor
            · rintro ⟨⟨_, ⟨a, rfl⟩⟩, v, rfl⟩; exact ⟨a, v, rfl⟩
            · rintro ⟨a, v, rfl⟩; exact ⟨⟨a.1, ⟨a, rfl⟩⟩, v, rfl⟩
          rw [hcs]
        rw [htr _ MS hU hMS hUeq]
        exact hcardS
      
      obtain ⟨a, ha⟩ := htrans o
      have hVcard : Nat.card ((f.range).map (⊤ : AddSubgroup (O → ZMod 2)).subtype ⧸ commSub resPerm.range _ hV) ≤ 2 := by
        have h1 := card_commSub_quot_le_two_pow_orbits resPerm.range _ hV ⟨resPerm a, ⟨a, rfl⟩⟩
        have horb1 : Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (resPerm a)) O) ≤ 1 := by
          refine Finite.card_le_one_iff_subsingleton.mpr ⟨fun q₁ q₂ => ?_⟩
          obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
          obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
          obtain ⟨j, hj⟩ := ha x₂.1 x₁.1 x₂.2 x₁.2
          refine Quotient.sound' ⟨⟨(resPerm a) ^ j, Subgroup.zpow_mem_zpowers _ j⟩, ?_⟩
          apply Subtype.ext
          have hzpow : ∀ (k : ℤ) (y : O), ((resPerm a ^ k) y).1 = (a.1 ^ k) y.1 := by
            intro k
            induction k using Int.induction_on with
            | zero => intro y; rfl
            | succ n ih => intro y; rw [zpow_add_one, zpow_add_one]; exact ih _
            | pred n ih => intro y; rw [zpow_sub_one, zpow_sub_one]; exact ih _
          exact (hzpow j x₂).trans hj
        exact h1.trans (by simpa using Nat.pow_le_pow_right (by decide +kernel : 1 ≤ 2) horb1)
      rw [hEqM, Finset.card_insert_of_notMem ho, pow_succ]
      exact hprod.trans (Nat.mul_le_mul hUcard hVcard)
  obtain ⟨hMuniv, hcardUniv⟩ := hsub Finset.univ
  have hMeq : M = { carrier := { v : α → ZMod 2 | v ∈ M ∧ ∀ x : α, (Quotient.mk'' x : Orb) ∉ (Finset.univ : Finset Orb) → v x = 0 }
                    zero_mem' := ⟨M.zero_mem, fun _ _ => rfl⟩
                    add_mem' := fun ha hb => ⟨M.add_mem ha.1 hb.1, fun x hx => by simp [ha.2 x hx, hb.2 x hx]⟩
                    neg_mem' := fun ha => ⟨M.neg_mem ha.1, fun x hx => by simp [ha.2 x hx]⟩ } := by
    ext v; simp
  have htr : ∀ (M₁ M₂ : AddSubgroup (α → ZMod 2))
      (h₁ : ∀ a : A, ∀ v ∈ M₁, vAct a.1 v ∈ M₁)
      (h₂ : ∀ a : A, ∀ v ∈ M₂, vAct a.1 v ∈ M₂),
      M₁ = M₂ → Nat.card (M₁ ⧸ commSub A M₁ h₁) = Nat.card (M₂ ⧸ commSub A M₂ h₂) := by
    rintro _ _ _ _ rfl; rfl
  rw [htr M _ hM hMuniv hMeq]
  simpa only [Finset.card_univ, ← Nat.card_eq_fintype_card] using hcardUniv

private lemma card_mod_quot_nonabelian :
    ∀ (m : ℕ) (α : Type) [Fintype α], Fintype.card α = m → 4 ≤ m →
      ∀ (H : Subgroup (Equiv.Perm α)),
        IsPGroup 2 H → MulAction.IsPretransitive H α → commutator H ≠ ⊥ →
        ∀ (M : AddSubgroup (α → ZMod 2)) (hM : ∀ h : H, ∀ v ∈ M, vAct h.1 v ∈ M),
          Nat.card (M ⧸ commSub H M hM) ≤ 2 ^ (m / 4) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro α _ hcard hm H hH2 hHt hHna M hM
    classical
    by_cases hm4 : m = 4
    · subst hm4
      
      have hnot_exp2 : ∃ g : H, g * g ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hHna
        rw [commutator_eq_bot_iff]
        intro x y
        have hx : x * x = 1 := hall x
        have hy : y * y = 1 := hall y
        have hxy : (x * y) * (x * y) = 1 := hall (x * y)
        calc x * y = x * 1 * y := by rw [mul_one]
          _ = x * ((x * y) * (x * y)) * y := by rw [hxy]
          _ = (x * x) * (y * x) * (y * y) := by group
          _ = y * x := by rw [hx, hy, one_mul, mul_one]
      obtain ⟨g, hg2⟩ := hnot_exp2
      have hgfpf : ∀ x : α, (g.1 * g.1) x ≠ x := by
        by_contra hfix
        push Not at hfix
        obtain ⟨x, hx⟩ := hfix
        apply hg2
        apply Subtype.ext; apply Equiv.ext; intro y
        
        obtain ⟨r, hr⟩ := hH2 g
        have hgr : g.1 ^ (2 ^ r) = 1 := congrArg Subtype.val hr
        have horb_le2 : ∀ z : α, Fintype.card (MulAction.orbit (Subgroup.zpowers g.1) z) ≤ 2 →
            (g.1 * g.1) z = z := by
          intro z hle
          by_cases h1 : g.1 z = z
          · simp [h1]
          · have hmem0 : z ∈ MulAction.orbit (Subgroup.zpowers g.1) z := MulAction.mem_orbit_self z
            have hmem1 : g.1 z ∈ MulAction.orbit (Subgroup.zpowers g.1) z :=
              ⟨⟨g.1, Subgroup.mem_zpowers g.1⟩, rfl⟩
            have hmem2 : (g.1 * g.1) z ∈ MulAction.orbit (Subgroup.zpowers g.1) z :=
              ⟨⟨g.1 * g.1, Subgroup.mul_mem _ (Subgroup.mem_zpowers g.1) (Subgroup.mem_zpowers g.1)⟩, rfl⟩
            by_contra hne2
            have hne12 : g.1 z ≠ (g.1 * g.1) z := fun h => h1 (g.1.injective (by simpa using h.symm))
            let f3 : Fin 3 → MulAction.orbit (Subgroup.zpowers g.1) z :=
              fun i => match i with
                | 0 => ⟨z, hmem0⟩
                | 1 => ⟨g.1 z, hmem1⟩
                | 2 => ⟨(g.1 * g.1) z, hmem2⟩
            have hf3 : Function.Injective f3 := by
              intro i j hij
              fin_cases i <;> fin_cases j <;> simp only [f3, Subtype.mk.injEq] at hij ⊢
              · exact absurd hij.symm h1
              · exact absurd hij.symm hne2
              · exact absurd hij h1
              · exact absurd hij hne12
              · exact absurd hij hne2
              · exact absurd hij.symm hne12
            have h3 := Fintype.card_le_of_injective f3 hf3
            rw [Fintype.card_fin] at h3
            omega
        have horb_dvd : ∀ z : α, Fintype.card (MulAction.orbit (Subgroup.zpowers g.1) z) ∣ 2 ^ r := by
          intro z
          have h1 : Nat.card (Subgroup.zpowers g.1) ∣ 2 ^ r := by
            rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hgr
          have h2 : Nat.card (MulAction.orbit (Subgroup.zpowers g.1) z) ∣ Nat.card (Subgroup.zpowers g.1) := by
            have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer (Subgroup.zpowers g.1) z)
            have heq := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (Subgroup.zpowers g.1) z).symm
            rw [heq] at hmul
            exact ⟨_, hmul⟩
          rw [← Nat.card_eq_fintype_card]
          exact h2.trans h1
        
        apply horb_le2 y
        have hy_dvd := horb_dvd y
        obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hy_dvd
        have hle4 : Fintype.card (MulAction.orbit (Subgroup.zpowers g.1) y) ≤ 4 := by
          rw [← hcard]; exact Fintype.card_subtype_le _
        by_contra hgt2
        have heq4 : Fintype.card (MulAction.orbit (Subgroup.zpowers g.1) y) = 4 := by
          have : 2 ^ e ≤ 4 := by omega
          have : 2 < 2 ^ e := by omega
          have he2 : e = 2 := by
            by_contra hne
            have : e = 0 ∨ e = 1 ∨ 3 ≤ e := by omega
            rcases this with rfl | rfl | h3
            · omega
            · omega
            · have : 2 ^ 3 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide +kernel) h3
              omega
          rw [he, he2]; rfl
        
        have hx_in : x ∈ MulAction.orbit (Subgroup.zpowers g.1) y := by
          have huniv : (Finset.univ.filter (· ∈ MulAction.orbit (Subgroup.zpowers g.1) y)).card = Fintype.card α := by
            rw [← Fintype.card_subtype, heq4, hcard]
          have hall := Finset.eq_univ_of_card _ huniv
          have hmem : x ∈ Finset.univ.filter (· ∈ MulAction.orbit (Subgroup.zpowers g.1) y) := by
            rw [hall]; exact Finset.mem_univ x
          exact (Finset.mem_filter.mp hmem).2
        have horb_eq : MulAction.orbit (Subgroup.zpowers g.1) x = MulAction.orbit (Subgroup.zpowers g.1) y :=
          MulAction.orbit_eq_iff.mpr hx_in
        have hx_card : Fintype.card (MulAction.orbit (Subgroup.zpowers g.1) x) = 4 := by
          rw [horb_eq]; exact heq4
        
        have hx_sub : ∀ z ∈ MulAction.orbit (Subgroup.zpowers g.1) x, z = x ∨ z = g.1 x := by
          rintro z ⟨⟨_, hz⟩, rfl⟩
          obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
          have h2 : ∀ k : ℤ, (g.1 ^ (2 * k)) x = x := by
            intro k
            induction k using Int.induction_on with
            | zero => simp
            | succ n ih =>
              have hmul : (2 : ℤ) * (n + 1) = 2 * n + 2 := by ring
              rw [hmul, zpow_add, zpow_two, Equiv.Perm.mul_apply, hx, ih]
            | pred n ih =>
              have hmul : (2 : ℤ) * (-(n : ℤ) - 1) = 2 * -(n : ℤ) - 2 := by ring
              have hxinv : (g.1 * g.1)⁻¹ x = x := by
                apply (g.1 * g.1).injective; simpa using hx.symm
              rw [hmul, zpow_sub, zpow_two, Equiv.Perm.mul_apply, hxinv, ih]
          have hdiv : 2 * (j / 2) + j % 2 = j := Int.mul_ediv_add_emod j 2
          have hlt := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < 2)
          have hge := Int.emod_nonneg j (by omega : (2 : ℤ) ≠ 0)
          have hcases : j % 2 = 0 ∨ j % 2 = 1 := by omega
          rcases hcases with h0 | h1
          · left; change (g.1 ^ j) x = x; rw [← hdiv, h0, add_zero]; exact h2 (j / 2)
          · right
            change (g.1 ^ j) x = g.1 x
            rw [← hdiv, h1, zpow_add, zpow_one]
            change (g.1 ^ (2 * (j / 2))) (g.1 x) = g.1 x
            have : (g.1 ^ (2 * (j / 2))) (g.1 x) = g.1 ((g.1 ^ (2 * (j / 2))) x) := by
              rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply]
              congr 1; exact (Commute.self_zpow g.1 _).symm
            rw [this, h2 (j / 2)]
        have hle2 : Fintype.card (MulAction.orbit (Subgroup.zpowers g.1) x) ≤ 2 := by
          let f2 : MulAction.orbit (Subgroup.zpowers g.1) x → Bool := fun z => decide (z.1 = x)
          have hinj2 : Function.Injective f2 := by
            rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
            rcases hx_sub z₁ hz₁ with rfl | rfl <;> rcases hx_sub z₂ hz₂ with rfl | rfl
            · rfl
            · simp [f2] at heq; exact Subtype.ext heq.symm
            · simp [f2] at heq; exact Subtype.ext heq
            · rfl
          simpa using Fintype.card_le_of_injective f2 hinj2
        omega
      have h1 := card_commSub_quot_le_two_pow_orbits H M hM g
      have h2 := four_mul_card_orbits_le g.1 (by obtain ⟨r, hr⟩ := hH2 g; exact ⟨r, congrArg Subtype.val hr⟩) hgfpf
      rw [hcard] at h2
      exact h1.trans (Nat.pow_le_pow_right (by decide +kernel) (by omega))
    · 
      have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨k, hk⟩ := card_perm_orbit_two_pow H hH2 hHt
      rw [hcard] at hk
      have hk3 : 3 ≤ k := by
        by_contra hlt
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl | rfl <;> omega
      have h8dvd : 8 ∣ m := by
        rw [hk]
        have : 2 ^ k = 2 ^ 3 * 2 ^ (k - 3) := by rw [← pow_add, Nat.add_sub_of_le hk3]
        exact ⟨2 ^ (k - 3), by simpa using this⟩
      obtain ⟨s, hs_center, hs_sq, hs_fpf⟩ := exists_central_involution_fpf (by omega) H hH2 hHt
      let Zs : Subgroup (Equiv.Perm α) := Subgroup.zpowers s.1
      let Orb := MulAction.orbitRel.Quotient Zs α
      have hcardOrb : 2 * Fintype.card Orb = m := by
        rw [← Nat.card_eq_fintype_card, ← hcard]
        exact card_quotient_involution_fpf s.1 (congrArg Subtype.val hs_sq) hs_fpf
      have hOrb_lt : Fintype.card Orb < m := by omega
      have hOrb_ge4 : 4 ≤ Fintype.card Orb := by omega
      have hs_comm : ∀ (h : H) (x : α), h.1 (s.1 x) = s.1 (h.1 x) := by
        intro h x
        have hc : h * s = s * h := Subgroup.mem_center_iff.mp hs_center h
        exact Equiv.ext_iff.mp (congrArg Subtype.val hc) x
      have hs_inv : ∀ x : α, s.1 (s.1 x) = x := fun x => by
        simpa using Equiv.ext_iff.mp (congrArg Subtype.val hs_sq) x
      have hresp : ∀ (h : H) (x y : α), (MulAction.orbitRel Zs α).r x y →
          (MulAction.orbitRel Zs α).r (h.1 x) (h.1 y) := by
        rintro h x y ⟨⟨z, hz⟩, hzy⟩
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        refine ⟨⟨s.1 ^ j, Subgroup.zpow_mem_zpowers s.1 j⟩, ?_⟩
        have hc : h * s ^ j = s ^ j * h :=
          Subgroup.mem_center_iff.mp (Subgroup.zpow_mem (Subgroup.center H) hs_center j) h
        have hpc : h.1 ((s.1 ^ j) y) = (s.1 ^ j) (h.1 y) :=
          Equiv.ext_iff.mp (congrArg Subtype.val hc) y
        change (s.1 ^ j) (h.1 y) = h.1 x
        rw [← hpc]; exact congrArg h.1 hzy
      let actFun (h : H) : Orb → Orb := Quotient.map' h.1 (fun _ _ hr => hresp h _ _ hr)
      let φ : H →* Equiv.Perm Orb :=
        { toFun := fun h =>
            { toFun := actFun h
              invFun := actFun h⁻¹
              left_inv := fun q => by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; change Quotient.mk'' (h⁻¹.1 (h.1 x)) = _; simp
              right_inv := fun q => by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; change Quotient.mk'' (h.1 (h⁻¹.1 x)) = _; simp }
          map_one' := Equiv.ext fun q => by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; rfl
          map_mul' := fun h₁ h₂ => Equiv.ext fun q => by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; rfl }
      let Hbar : Subgroup (Equiv.Perm Orb) := φ.range
      have hHbar2 : IsPGroup 2 Hbar := by
        intro b; obtain ⟨h, hh⟩ := b.2; obtain ⟨r, hr⟩ := hH2 h
        exact ⟨r, Subtype.ext (by change b.1 ^ (2 ^ r) = 1; rw [← hh, ← map_pow, hr, map_one])⟩
      have hHbart : MulAction.IsPretransitive Hbar Orb := ⟨fun q₁ q₂ => by
        obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
        obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H x₁ x₂
        change h.1 x₁ = x₂ at hh
        exact ⟨⟨φ h, ⟨h, rfl⟩⟩, by change Quotient.mk'' (h.1 x₁) = Quotient.mk'' x₂; rw [hh]⟩⟩
      let rep : Orb → α := fun q => (Quotient.exists_rep q).choose
      have hrep : ∀ q : Orb, Quotient.mk'' (rep q) = q := fun q => (Quotient.exists_rep q).choose_spec
      have hsame_orb : ∀ (x y : α), (Quotient.mk'' x : Orb) = Quotient.mk'' y → x = y ∨ x = s.1 y := by
        intro x y hq
        obtain ⟨⟨z, hz⟩, hzy⟩ := Quotient.exact' hq
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        have h2z : s.1 ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact congrArg Subtype.val hs_sq
        have hdiv := Int.mul_ediv_add_emod j 2
        have hmod : s.1 ^ j = s.1 ^ (j % 2) := by
          conv_lhs => rw [← hdiv, zpow_add, zpow_mul, h2z, one_zpow, one_mul]
        have hzy' : (s.1 ^ j) y = x := hzy
        rw [hmod] at hzy'
        have hlt := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < 2)
        have hge := Int.emod_nonneg j (by omega : (2 : ℤ) ≠ 0)
        have hcases : j % 2 = 0 ∨ j % 2 = 1 := by omega
        rcases hcases with h0 | h1
        · left; simpa [h0] using hzy'.symm
        · right; simpa [h1] using hzy'.symm
      by_cases hHbar_na : commutator Hbar ≠ ⊥
      · 
        let f : M →+ (⊤ : AddSubgroup (Orb → ZMod 2)) :=
          { toFun := fun v => ⟨fun q => v.1 (rep q) + v.1 (s.1 (rep q)), trivial⟩
            map_zero' := by apply Subtype.ext; funext q; simp
            map_add' := fun a b => by
              apply Subtype.ext; funext q
              change a.1 (rep q) + b.1 (rep q) + (a.1 (s.1 (rep q)) + b.1 (s.1 (rep q))) =
                (a.1 (rep q) + a.1 (s.1 (rep q))) + (b.1 (rep q) + b.1 (s.1 (rep q)))
              ring }
        have hN : ∀ h : φ.range, ∀ v ∈ (⊤ : AddSubgroup (Orb → ZMod 2)), vAct h.1 v ∈ (⊤ : AddSubgroup (Orb → ZMod 2)) :=
          fun _ _ _ => trivial
        have hM' : ∀ h : H.subtype.range, ∀ v ∈ M, vAct h.1 v ∈ M := by
          rintro ⟨_, ⟨h, rfl⟩⟩ v hv; exact hM h v hv
        have heq_f : ∀ (h : H) (v : M),
            f ⟨vAct (H.subtype h) v.1, hM' ⟨H.subtype h, ⟨h, rfl⟩⟩ v.1 v.2⟩ =
            ⟨vAct (φ h) (f v).1, hN ⟨φ h, ⟨h, rfl⟩⟩ (f v).1 (f v).2⟩ := by
          intro h v
          apply Subtype.ext; funext q
          change v.1 (h⁻¹.1 (rep q)) + v.1 (h⁻¹.1 (s.1 (rep q))) =
            v.1 (rep ((φ h)⁻¹ q)) + v.1 (s.1 (rep ((φ h)⁻¹ q)))
          have hq : (Quotient.mk'' (h⁻¹.1 (rep q)) : Orb) = Quotient.mk'' (rep ((φ h)⁻¹ q)) := by
            rw [hrep ((φ h)⁻¹ q)]
            have : (φ h)⁻¹ q = (φ h⁻¹) q := by rw [map_inv]
            rw [this]
            conv_rhs => rw [← hrep q]
            rfl
          rw [hs_comm h⁻¹ (rep q)]
          rcases hsame_orb _ _ hq with he | he
          · rw [he]
          · rw [he, hs_inv, add_comm]
        obtain ⟨hU, hV, hprod⟩ := card_commSub_quot_le_ker_mul_range H.subtype φ M hM' ⊤ hN f heq_f
        have hEqM : Nat.card (M ⧸ commSub H M hM) = Nat.card (M ⧸ commSub H.subtype.range M hM') := by
          have hcs : commSub H M hM = commSub H.subtype.range M hM' := by
            unfold commSub; congr 1; ext w
            constructor
            · rintro ⟨h, v, rfl⟩; exact ⟨⟨h.1, ⟨h, rfl⟩⟩, v, rfl⟩
            · rintro ⟨⟨_, ⟨h, rfl⟩⟩, v, rfl⟩; exact ⟨h, v, rfl⟩
          rw [hcs]
        
        have hVcard : Nat.card ((f.range).map (⊤ : AddSubgroup (Orb → ZMod 2)).subtype ⧸ commSub Hbar _ hV) ≤
            2 ^ (Fintype.card Orb / 4) :=
          ih (Fintype.card Orb) hOrb_lt Orb rfl hOrb_ge4 Hbar hHbar2 hHbart hHbar_na _ hV
        
        let U := (f.ker).map M.subtype
        let eU : U →+ (Orb → ZMod 2) :=
          { toFun := fun u q => u.1 (rep q)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hU_s : ∀ (u : U) (x : α), u.1 (s.1 x) = u.1 x := by
          rintro ⟨v, ⟨mv, hmv, rfl⟩⟩ x
          let q : Orb := Quotient.mk'' x
          have h0 : mv.1 (rep q) + mv.1 (s.1 (rep q)) = 0 := congrFun (congrArg Subtype.val hmv) q
          have hrep_eq : mv.1 (s.1 (rep q)) = mv.1 (rep q) := by
            have := congrArg (· + mv.1 (rep q)) h0
            rw [zero_add, add_comm, ← add_assoc, zmod2_add_self, zero_add] at this
            exact this
          rcases hsame_orb x (rep q) (hrep q).symm with hx | hx
          · rw [hx]; exact hrep_eq
          · rw [hx, hs_inv]; exact hrep_eq.symm
        have heU_inj : Function.Injective eU := by
          intro u₁ u₂ h
          apply Subtype.ext; funext x
          let q : Orb := Quotient.mk'' x
          rcases hsame_orb x (rep q) (hrep q).symm with hx | hx
          · rw [hx]; exact congrFun h q
          · rw [hx, hU_s u₁, hU_s u₂]; exact congrFun h q
        let UOrb : AddSubgroup (Orb → ZMod 2) := eU.range
        have hUOrb : ∀ b : Hbar, ∀ w ∈ UOrb, vAct b.1 w ∈ UOrb := by
          rintro ⟨_, ⟨h, rfl⟩⟩ _ ⟨u, rfl⟩
          refine ⟨⟨vAct h.1 u.1, hU ⟨h.1, ⟨h, rfl⟩⟩ u.1 u.2⟩, ?_⟩
          funext q
          change u.1 (h⁻¹.1 (rep q)) = u.1 (rep ((φ h)⁻¹ q))
          have hq : (Quotient.mk'' (h⁻¹.1 (rep q)) : Orb) = Quotient.mk'' (rep ((φ h)⁻¹ q)) := by
            rw [hrep ((φ h)⁻¹ q)]
            have hinvφ : (φ h)⁻¹ q = (φ h⁻¹) q := by rw [map_inv]
            rw [hinvφ]
            conv_rhs => rw [← hrep q]
            rfl
          rcases hsame_orb _ _ hq with he | he
          · rw [he]
          · rw [he, hU_s u]
        
        let isoU : U ≃+ UOrb := AddEquiv.ofBijective eU.rangeRestrict ⟨fun a b h => heU_inj (congrArg Subtype.val h), eU.rangeRestrict_surjective⟩
        have hUcard : Nat.card (U ⧸ commSub H.subtype.range U hU) ≤ 2 ^ (Fintype.card Orb / 4) := by
          have hUOrb_card := ih (Fintype.card Orb) hOrb_lt Orb rfl hOrb_ge4 Hbar hHbar2 hHbart hHbar_na UOrb hUOrb
          have hmap : (commSub H.subtype.range U hU).map isoU.toAddMonoidHom = commSub Hbar UOrb hUOrb := by
            apply le_antisymm
            · rw [AddSubgroup.map_le_iff_le_comap]
              unfold commSub
              rw [AddSubgroup.closure_le]
              rintro w ⟨⟨_, ⟨h, rfl⟩⟩, u, rfl⟩
              apply AddSubgroup.subset_closure
              refine ⟨⟨φ h, ⟨h, rfl⟩⟩, isoU u, ?_⟩
              apply Subtype.ext; funext q
              change u.1 (h⁻¹.1 (rep q)) - u.1 (rep q) = u.1 (rep ((φ h)⁻¹ q)) - u.1 (rep q)
              have hq : (Quotient.mk'' (h⁻¹.1 (rep q)) : Orb) = Quotient.mk'' (rep ((φ h)⁻¹ q)) := by
                rw [hrep ((φ h)⁻¹ q)]
                have hinvφ : (φ h)⁻¹ q = (φ h⁻¹) q := by rw [map_inv]
                rw [hinvφ]
                conv_rhs => rw [← hrep q]
                rfl
              rcases hsame_orb _ _ hq with he | he
              · rw [he]
              · rw [he, hU_s u]
            · unfold commSub
              rw [AddSubgroup.closure_le]
              rintro w ⟨⟨_, ⟨h, rfl⟩⟩, v, rfl⟩
              obtain ⟨u, rfl⟩ := isoU.surjective v
              refine ⟨⟨vAct h.1 u.1 - u.1, U.sub_mem (hU ⟨h.1, ⟨h, rfl⟩⟩ u.1 u.2) u.2⟩,
                AddSubgroup.subset_closure ⟨⟨h.1, ⟨h, rfl⟩⟩, u, rfl⟩, ?_⟩
              apply Subtype.ext; funext q
              change u.1 (h⁻¹.1 (rep q)) - u.1 (rep q) = u.1 (rep ((φ h)⁻¹ q)) - u.1 (rep q)
              have hq : (Quotient.mk'' (h⁻¹.1 (rep q)) : Orb) = Quotient.mk'' (rep ((φ h)⁻¹ q)) := by
                rw [hrep ((φ h)⁻¹ q)]
                have hinvφ : (φ h)⁻¹ q = (φ h⁻¹) q := by rw [map_inv]
                rw [hinvφ]
                conv_rhs => rw [← hrep q]
                rfl
              rcases hsame_orb _ _ hq with he | he
              · rw [he]
              · rw [he, hU_s u]
          let eQ := QuotientAddGroup.congr (commSub H.subtype.range U hU) (commSub Hbar UOrb hUOrb) isoU hmap
          rw [Nat.card_congr eQ.toEquiv]
          exact hUOrb_card
        rw [hEqM]
        calc Nat.card (M ⧸ commSub H.subtype.range M hM')
            ≤ Nat.card (U ⧸ commSub H.subtype.range U hU) *
              Nat.card ((f.range).map (⊤ : AddSubgroup (Orb → ZMod 2)).subtype ⧸ commSub Hbar _ hV) := hprod
          _ ≤ 2 ^ (Fintype.card Orb / 4) * 2 ^ (Fintype.card Orb / 4) := Nat.mul_le_mul hUcard hVcard
          _ = 2 ^ (Fintype.card Orb / 4 + Fintype.card Orb / 4) := (pow_add 2 _ _).symm
          _ = 2 ^ (m / 4) := by congr 1; omega
      · 
        push Not at hHbar_na
        have hHbar_comm : ∀ a b : Hbar, a * b = b * a := commutator_eq_bot_iff.mp hHbar_na
        
        have hHbar_fpf : ∀ b : Hbar, b ≠ 1 → ∀ q : Orb, b.1 q ≠ q := by
          intro b hb q hq
          apply hb; apply Subtype.ext; apply Equiv.ext; intro q'
          obtain ⟨c, rfl⟩ := MulAction.exists_smul_eq Hbar q q'
          have hc : b * c = c * b := hHbar_comm b c
          change (b * c).1 q = c.1 q
          rw [hc]; change c.1 (b.1 q) = c.1 q; rw [hq]
        by_cases hHbar_exp2 : ∀ b : Hbar, b * b = 1
        · 
          let KH : Subgroup H := φ.ker
          have hKH_eq_s : ∀ k : H, k ∈ KH → k ∈ Subgroup.center H → k = 1 ∨ k = s := by
            intro k hk hkc
            by_cases hk1 : k = 1
            · left; exact hk1
            · right
              have hkfpf : ∀ x : α, k.1 x ≠ x := by
                intro x hx; apply hk1; apply Subtype.ext; apply Equiv.ext; intro y
                obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq H x y
                have hc : k * h = h * k := (Subgroup.mem_center_iff.mp hkc h).symm
                change (k * h).1 x = h.1 x
                rw [hc]; change h.1 (k.1 x) = h.1 x; rw [hx]
              apply Subtype.ext; apply Equiv.ext; intro x
              have hq : (Quotient.mk'' (k.1 x) : Orb) = Quotient.mk'' x :=
                Equiv.ext_iff.mp hk (Quotient.mk'' x)
              rcases hsame_orb (k.1 x) x hq with h | h
              · exact absurd h (hkfpf x)
              · exact h
          by_cases hKH_center : KH ≤ Subgroup.center H
          · 
            have hnot_comm : ∃ x y : H, x * y ≠ y * x := by
              by_contra hall; push Not at hall
              exact hHna (commutator_eq_bot_iff.mpr hall)
            obtain ⟨x, y, hxy⟩ := hnot_comm
            have hcomm_mem : x * y * x⁻¹ * y⁻¹ ∈ KH := by
              rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
              have hc : φ x * φ y = φ y * φ x :=
                congrArg Subtype.val (hHbar_comm ⟨φ x, ⟨x, rfl⟩⟩ ⟨φ y, ⟨y, rfl⟩⟩)
              rw [hc]; group
            have hcomm_ne : x * y * x⁻¹ * y⁻¹ ≠ 1 := by
              intro h; apply hxy
              calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
                _ = y * x := by rw [h, one_mul]
            have hcomm_s : x * y * x⁻¹ * y⁻¹ = s := by
              rcases hKH_eq_s _ hcomm_mem (hKH_center hcomm_mem) with h | h
              · exact absurd h hcomm_ne
              · exact h
            have hx2_mem : x * x ∈ KH := by
              rw [MonoidHom.mem_ker, map_mul]
              exact congrArg Subtype.val (hHbar_exp2 ⟨φ x, ⟨x, rfl⟩⟩)
            have hy2_mem : y * y ∈ KH := by
              rw [MonoidHom.mem_ker, map_mul]
              exact congrArg Subtype.val (hHbar_exp2 ⟨φ y, ⟨y, rfl⟩⟩)
            have hex_sq : ∃ g : H, g * g = s := by
              rcases hKH_eq_s _ hx2_mem (hKH_center hx2_mem) with hx1 | hxs
              · rcases hKH_eq_s _ hy2_mem (hKH_center hy2_mem) with hy1 | hys
                · refine ⟨x * y, ?_⟩
                  have hyx : y * x = s⁻¹ * (x * y) := by
                    have h1 : s * (y * x) = x * y := by rw [← hcomm_s]; group
                    calc y * x = s⁻¹ * (s * (y * x)) := by group
                      _ = s⁻¹ * (x * y) := by rw [h1]
                  have hs_inv' : s⁻¹ = s := by
                    calc s⁻¹ = s⁻¹ * (s * s) := by rw [hs_sq, mul_one]
                      _ = s := by group
                  have hsx : x * s = s * x := Subgroup.mem_center_iff.mp hs_center x
                  calc (x * y) * (x * y) = x * (y * x) * y := by group
                    _ = x * (s * (x * y)) * y := by rw [hyx, hs_inv']
                    _ = (x * s) * x * (y * y) := by group
                    _ = s * (x * x) * (y * y) := by rw [hsx]; group
                    _ = s := by rw [hx1, hy1, mul_one, mul_one]
                · exact ⟨y, hys⟩
              · exact ⟨x, hxs⟩
            obtain ⟨g, hgs⟩ := hex_sq
            have hgfpf : ∀ z : α, (g.1 * g.1) z ≠ z := by
              intro z; rw [show g.1 * g.1 = s.1 from congrArg Subtype.val hgs]; exact hs_fpf z
            have h1 := card_commSub_quot_le_two_pow_orbits H M hM g
            have h2 := four_mul_card_orbits_le g.1 (by obtain ⟨r, hr⟩ := hH2 g; exact ⟨r, congrArg Subtype.val hr⟩) hgfpf
            rw [hcard] at h2
            exact h1.trans (Nat.pow_le_pow_right (by decide +kernel) (by omega))
          · 
            let ZsH : Subgroup H := Subgroup.zpowers s
            have hZsH_le : ZsH ≤ Subgroup.center H := Subgroup.zpowers_le.mpr hs_center
            have : ZsH.Normal := ⟨fun x hx h => by
              have hc : h * x = x * h := Subgroup.mem_center_iff.mp (hZsH_le hx) h
              rw [hc, mul_inv_cancel_right]; exact hx⟩
            have hZsH_mem : ∀ x : H, x ∈ ZsH ↔ x = 1 ∨ x = s := by
              intro x; constructor
              · intro hx
                obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
                have h2z : s ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hs_sq
                have hdiv := Int.mul_ediv_add_emod j 2
                have hmod : s ^ j = s ^ (j % 2) := by
                  conv_lhs => rw [← hdiv, zpow_add, zpow_mul, h2z, one_zpow, one_mul]
                rw [hmod]
                have hlt := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < 2)
                have hge := Int.emod_nonneg j (by omega : (2 : ℤ) ≠ 0)
                have hcases : j % 2 = 0 ∨ j % 2 = 1 := by omega
                rcases hcases with h0 | h1
                · left; simp [h0]
                · right; simp [h1]
              · rintro (hx1 | hxs)
                · rw [hx1]; exact ZsH.one_mem
                · rw [hxs]; exact Subgroup.mem_zpowers s
            let qS := QuotientGroup.mk' ZsH
            have hQ2 : IsPGroup 2 (H ⧸ ZsH) := hH2.to_quotient ZsH
            have : KH.Normal := φ.normal_ker
            have : (KH.map qS).Normal := Subgroup.Normal.map inferInstance qS (QuotientGroup.mk'_surjective ZsH)
            have hKHmap_ne : KH.map qS ≠ ⊥ := by
              intro hbot
              apply hKH_center
              intro k hk
              have hmem : qS k ∈ KH.map qS := ⟨k, hk, rfl⟩
              rw [hbot, Subgroup.mem_bot] at hmem
              exact hZsH_le ((QuotientGroup.eq_one_iff k).mp hmem)
            obtain ⟨z, ⟨k, hkKH, rfl⟩, hzCenter, hzne⟩ := exists_mem_inf_center_ne_one hQ2 (KH.map qS) hKHmap_ne
            have hk_not_Z : k ∉ Subgroup.center H := by
              intro hkc
              rcases hKH_eq_s k hkKH hkc with hk1 | hks
              · rw [hk1] at hzne; exact hzne (map_one qS)
              · rw [hks] at hzne; exact hzne ((QuotientGroup.eq_one_iff s).mpr (Subgroup.mem_zpowers s))
            have hex_g : ∃ g : H, g * k * g⁻¹ * k⁻¹ = s := by
              have hnotc : ∃ g : H, g * k ≠ k * g := by
                by_contra hall; push Not at hall
                exact hk_not_Z (Subgroup.mem_center_iff.mpr hall)
              obtain ⟨g, hgk⟩ := hnotc
              refine ⟨g, ?_⟩
              have hmemZ : g * k * g⁻¹ * k⁻¹ ∈ ZsH := by
                rw [← QuotientGroup.eq_one_iff]
                change qS (g * k * g⁻¹ * k⁻¹) = 1
                have hc := Subgroup.mem_center_iff.mp hzCenter (qS g)
                rw [map_mul, map_mul, map_mul, map_inv, map_inv, hc]; group
              rcases (hZsH_mem _).mp hmemZ with h1 | hs'
              · exfalso; apply hgk
                calc g * k = (g * k * g⁻¹ * k⁻¹) * (k * g) := by group
                  _ = k * g := by rw [h1, one_mul]
              · exact hs'
            obtain ⟨g, hgk_s⟩ := hex_g
            have hgk_eq : g * k = s * k * g := by
              have h1 : s * (k * g) = g * k := by rw [← hgk_s]; group
              rw [← h1]; group
            have hg_not_KH : φ g ≠ 1 := by
              intro hg1
              
              have hKH_ab : ∀ a b : H, a ∈ KH → b ∈ KH → a * b = b * a := by
                intro a b ha hb
                apply Subtype.ext; apply Equiv.ext; intro x
                have ha_act : a.1 x = x ∨ a.1 x = s.1 x := hsame_orb _ _ (Equiv.ext_iff.mp ha (Quotient.mk'' x))
                have hb_act : b.1 x = x ∨ b.1 x = s.1 x := hsame_orb _ _ (Equiv.ext_iff.mp hb (Quotient.mk'' x))
                change a.1 (b.1 x) = b.1 (a.1 x)
                rcases ha_act with ha0 | ha1 <;> rcases hb_act with hb0 | hb1
                · rw [ha0, hb0, ha0]
                · rw [ha0, hb1, hs_comm a x, ha0]
                · rw [hb0, ha1, hs_comm b x, hb0]
                · rw [ha1, hb1, hs_comm a x, ha1, hs_comm b x, hb1]
              have hc := hKH_ab g k hg1 hkKH
              have hs1 : s = 1 := by rw [← hgk_s, hc]; group
              exact hs_fpf (Classical.arbitrary α) (by rw [hs1]; rfl)
            have hg2_KH : g * g ∈ KH := by
              rw [MonoidHom.mem_ker, map_mul]
              exact congrArg Subtype.val (hHbar_exp2 ⟨φ g, ⟨g, rfl⟩⟩)
            have hks_comm : k * s = s * k := Subgroup.mem_center_iff.mp hs_center k
            have hk_sq : k * k = 1 := by
              apply Subtype.ext; apply Equiv.ext; intro x
              change k.1 (k.1 x) = x
              rcases hsame_orb _ _ (Equiv.ext_iff.mp hkKH (Quotient.mk'' x)) with h | h
              · rw [h, h]
              · rw [h, hs_comm k x, h, hs_inv]
            
            let A : Subgroup (Equiv.Perm α) := Subgroup.closure {k.1, s.1, g.1}
            have hAleH : A ≤ H := by
              rw [Subgroup.closure_le]
              intro a ha; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
              rcases ha with rfl | rfl | rfl <;> exact Subtype.coe_prop _
            have hMA : ∀ a : A, ∀ v ∈ M, vAct a.1 v ∈ M := fun a v hv => hM ⟨a.1, hAleH a.2⟩ v hv
            have hkA : k.1 ∈ A := Subgroup.subset_closure (by simp)
            have hsA : s.1 ∈ A := Subgroup.subset_closure (by simp)
            have hgA : g.1 ∈ A := Subgroup.subset_closure (by simp)
            
            have hA_orb : ∀ x : α,
                (∀ y : α, (Quotient.mk'' y : MulAction.orbitRel.Quotient A α) = Quotient.mk'' x →
                  y = x ∨ y = s.1 x ∨ y = g.1 x ∨ y = s.1 (g.1 x)) ∧
                4 ≤ Fintype.card {y : α // (Quotient.mk'' y : MulAction.orbitRel.Quotient A α) = Quotient.mk'' x} := by
              intro x
              let T4 : Set α := {x, s.1 x, g.1 x, s.1 (g.1 x)}
              have hT4_closed : ∀ a ∈ A, ∀ y ∈ T4, a y ∈ T4 := by
                intro a ha
                refine Subgroup.closure_induction (p := fun a _ => ∀ y ∈ T4, a y ∈ T4) ?_ ?_ ?_ ?_ ha
                · intro a ha y hy
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
                  simp only [T4, Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
                  rcases ha with rfl | rfl | rfl
                  · 
                    have hka : ∀ z : α, k.1 z = z ∨ k.1 z = s.1 z := fun z =>
                      hsame_orb _ _ (Equiv.ext_iff.mp hkKH (Quotient.mk'' z))
                    rcases hy with hy | hy | hy | hy
                    · rw [hy]; rcases hka x with h | h <;> simp [h]
                    · rw [hy, hs_comm k x]; rcases hka x with h | h <;> simp [h, hs_inv]
                    · rw [hy]; rcases hka (g.1 x) with h | h <;> simp [h]
                    · rw [hy, hs_comm k (g.1 x)]; rcases hka (g.1 x) with h | h <;> simp [h, hs_inv]
                  · 
                    rcases hy with hy | hy | hy | hy <;> rw [hy] <;> simp [hs_inv]
                  · 
                    have hg2a : (g * g).1 x = x ∨ (g * g).1 x = s.1 x :=
                      hsame_orb _ _ (Equiv.ext_iff.mp hg2_KH (Quotient.mk'' x))
                    rcases hy with hy | hy | hy | hy
                    · rw [hy]; right; right; left; rfl
                    · rw [hy, hs_comm g x]; right; right; right; rfl
                    · rw [hy]; rcases hg2a with h | h
                      · left; exact h
                      · right; left; exact h
                    · rw [hy, hs_comm g (g.1 x)]
                      rcases hg2a with h | h
                      · right; left; exact congrArg s.1 h
                      · left; rw [show g.1 (g.1 x) = s.1 x from h, hs_inv]
                · intro y hy; exact hy
                · intro a b _ _ ha hb y hy; exact ha (b y) (hb y hy)
                · intro a _ ha y hy
                  
                  have haH : a ∈ H := hAleH (by assumption)
                  obtain ⟨r, hr⟩ := hH2 ⟨a, haH⟩
                  have hpow : a ^ (2 ^ r) = 1 := congrArg Subtype.val hr
                  have hpos : 0 < 2 ^ r := by positivity
                  have hinv_eq : a⁻¹ = a ^ (2 ^ r - 1) := by
                    calc a⁻¹ = a⁻¹ * (a ^ (2 ^ r)) := by rw [hpow, mul_one]
                      _ = a⁻¹ * (a * a ^ (2 ^ r - 1)) := by rw [← pow_succ', Nat.sub_add_cancel hpos]
                      _ = a ^ (2 ^ r - 1) := by group
                  rw [hinv_eq]
                  clear hinv_eq hpow hpos
                  induction (2 ^ r - 1) with
                  | zero => exact hy
                  | succ n ihn => rw [pow_succ']; exact ha _ ihn
              constructor
              · intro y hy
                obtain ⟨⟨a, ha⟩, rfl⟩ := Quotient.exact' hy
                have hmem := hT4_closed a ha x (by simp [T4])
                simpa [T4] using hmem
              · 
                have hgx_ne_orb : (Quotient.mk'' (g.1 x) : Orb) ≠ Quotient.mk'' x := by
                  have h1 : (Quotient.mk'' (g.1 x) : Orb) = (φ g) (Quotient.mk'' x) := rfl
                  rw [h1]
                  exact hHbar_fpf ⟨φ g, ⟨g, rfl⟩⟩ (fun h => hg_not_KH (congrArg Subtype.val h)) (Quotient.mk'' x)
                let b₀ : {y : α // (Quotient.mk'' y : MulAction.orbitRel.Quotient A α) = Quotient.mk'' x} := ⟨x, rfl⟩
                let b₁ : {y : α // (Quotient.mk'' y : MulAction.orbitRel.Quotient A α) = Quotient.mk'' x} :=
                  ⟨s.1 x, Quotient.sound' ⟨⟨s.1, hsA⟩, rfl⟩⟩
                let b₂ : {y : α // (Quotient.mk'' y : MulAction.orbitRel.Quotient A α) = Quotient.mk'' x} :=
                  ⟨g.1 x, Quotient.sound' ⟨⟨g.1, hgA⟩, rfl⟩⟩
                let b₃ : {y : α // (Quotient.mk'' y : MulAction.orbitRel.Quotient A α) = Quotient.mk'' x} :=
                  ⟨s.1 (g.1 x), Quotient.sound' ⟨⟨s.1 * g.1, A.mul_mem hsA hgA⟩, rfl⟩⟩
                let f4 : Fin 4 → {y : α // (Quotient.mk'' y : MulAction.orbitRel.Quotient A α) = Quotient.mk'' x} :=
                  fun i => match i with | 0 => b₀ | 1 => b₁ | 2 => b₂ | 3 => b₃
                have hf4 : Function.Injective f4 := by
                  intro i j hij
                  fin_cases i <;> fin_cases j <;> simp only [f4, Subtype.mk.injEq, b₀, b₁, b₂, b₃] at hij ⊢
                  · exact absurd hij.symm (hs_fpf x)
                  · exact absurd (congrArg (Quotient.mk'' : α → Orb) hij.symm) hgx_ne_orb
                  · exact absurd ((Quotient.sound' ⟨⟨s.1, Subgroup.mem_zpowers s.1⟩, rfl⟩ : (Quotient.mk'' (s.1 (g.1 x)) : Orb) = Quotient.mk'' (g.1 x)).symm.trans (congrArg (Quotient.mk'' : α → Orb) hij.symm)) hgx_ne_orb
                  · exact absurd hij (hs_fpf x)
                  · exact absurd ((congrArg (Quotient.mk'' : α → Orb) hij.symm).trans (Quotient.sound' ⟨⟨s.1, Subgroup.mem_zpowers s.1⟩, rfl⟩)) hgx_ne_orb
                  · exact absurd (congrArg (Quotient.mk'' : α → Orb) (s.1.injective hij.symm)) hgx_ne_orb
                  · exact absurd (congrArg (Quotient.mk'' : α → Orb) hij) hgx_ne_orb
                  · exact absurd ((congrArg (Quotient.mk'' : α → Orb) hij).trans (Quotient.sound' ⟨⟨s.1, Subgroup.mem_zpowers s.1⟩, rfl⟩)) hgx_ne_orb
                  · exact absurd hij.symm (hs_fpf (g.1 x))
                  · exact absurd ((Quotient.sound' ⟨⟨s.1, Subgroup.mem_zpowers s.1⟩, rfl⟩ : (Quotient.mk'' (s.1 (g.1 x)) : Orb) = Quotient.mk'' (g.1 x)).symm.trans (congrArg (Quotient.mk'' : α → Orb) hij)) hgx_ne_orb
                  · exact absurd (congrArg (Quotient.mk'' : α → Orb) (s.1.injective hij)) hgx_ne_orb
                  · exact absurd hij (hs_fpf (g.1 x))
                simpa using Fintype.card_le_of_injective f4 hf4
            have hA_trans : ∀ q : MulAction.orbitRel.Quotient A α,
                ∃ a : A, ∀ y z : α, Quotient.mk'' y = q → Quotient.mk'' z = q →
                  ∃ j : ℤ, (a.1 ^ j) y = z := by
              intro q
              obtain ⟨x, rfl⟩ := Quotient.exists_rep q
              
              have hg2a : (g * g).1 x = x ∨ (g * g).1 x = s.1 x :=
                hsame_orb _ _ (Equiv.ext_iff.mp hg2_KH (Quotient.mk'' x))
              have hkg_sq : (k * g) * (k * g) = s * (g * g) := by
                calc (k * g) * (k * g) = k * (g * k) * g := by group
                  _ = k * (s * k * g) * g := by rw [hgk_eq]
                  _ = (k * s) * k * g * g := by group
                  _ = (s * k) * k * g * g := by rw [hks_comm]
                  _ = s * (k * k) * (g * g) := by group
                  _ = s * (g * g) := by rw [hk_sq, mul_one]
              
              have hex_a : ∃ a : A, (a.1 * a.1) x = s.1 x ∧ (a.1 x = g.1 x ∨ a.1 x = s.1 (g.1 x)) ∧
                  a.1 * s.1 = s.1 * a.1 := by
                rcases hg2a with hg2x | hg2sx
                · refine ⟨⟨k.1 * g.1, A.mul_mem hkA hgA⟩, ?_, ?_, ?_⟩
                  · have h1 : ((k * g) * (k * g)).1 x = (s * (g * g)).1 x := congrArg (fun h : H => h.1 x) hkg_sq
                    change ((k * g) * (k * g)).1 x = s.1 x
                    rw [h1]; change s.1 ((g * g).1 x) = s.1 x; rw [hg2x]
                  · exact hsame_orb _ _ (Equiv.ext_iff.mp hkKH (Quotient.mk'' (g.1 x)))
                  · exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hs_center (k * g))
                · refine ⟨⟨g.1, hgA⟩, hg2sx, Or.inl rfl, ?_⟩
                  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hs_center g)
              obtain ⟨a, ha2x, hax, has⟩ := hex_a
              refine ⟨a, ?_⟩
              
              have hreach : ∀ y : α, (Quotient.mk'' y : MulAction.orbitRel.Quotient A α) = Quotient.mk'' x →
                  ∃ j : ℤ, (a.1 ^ j) x = y := by
                intro y hy
                have h3 : (a.1 * a.1 * a.1) x = s.1 (a.1 x) := by
                  have hc : a.1 (s.1 x) = s.1 (a.1 x) := Equiv.ext_iff.mp has x
                  change a.1 ((a.1 * a.1) x) = s.1 (a.1 x)
                  rw [ha2x, hc]
                rcases (hA_orb x).1 y hy with rfl | rfl | rfl | rfl
                · exact ⟨0, rfl⟩
                · exact ⟨2, by rw [zpow_two]; exact ha2x⟩
                · rcases hax with h | h
                  · exact ⟨1, by simpa using h⟩
                  · exact ⟨3, by
                      have : (a.1 ^ (3 : ℤ)) x = (a.1 * a.1 * a.1) x := by
                        rw [show (3 : ℤ) = 1 + 1 + 1 by decide +kernel, zpow_add, zpow_add, zpow_one]
                      rw [this, h3, h, hs_inv]⟩
                · rcases hax with h | h
                  · exact ⟨3, by
                      have : (a.1 ^ (3 : ℤ)) x = (a.1 * a.1 * a.1) x := by
                        rw [show (3 : ℤ) = 1 + 1 + 1 by decide +kernel, zpow_add, zpow_add, zpow_one]
                      rw [this, h3, h]⟩
                  · exact ⟨1, by simpa using h⟩
              intro y z hy hz
              obtain ⟨j₁, rfl⟩ := hreach y hy
              obtain ⟨j₂, rfl⟩ := hreach z hz
              refine ⟨j₂ - j₁, ?_⟩
              rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
            have hA_card : 4 * Nat.card (MulAction.orbitRel.Quotient A α) ≤ m := by
              have hsum : ∑ q : MulAction.orbitRel.Quotient A α,
                  Fintype.card {y : α // Quotient.mk'' y = q} = Fintype.card α := by
                rw [← Fintype.card_sigma]
                exact Fintype.card_congr
                  { toFun := fun p => p.2.1
                    invFun := fun y => ⟨Quotient.mk'' y, ⟨y, rfl⟩⟩
                    left_inv := fun ⟨q, ⟨y, hy⟩⟩ => by subst hy; rfl
                    right_inv := fun _ => rfl }
              have hle : ∑ _q : MulAction.orbitRel.Quotient A α, 4 ≤ Fintype.card α :=
                (Finset.sum_le_sum (fun q _ => by
                  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
                  exact (hA_orb x).2)).trans hsum.le
              simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
              rw [Nat.card_eq_fintype_card, mul_comm, ← hcard]
              exact hle
            have hcs_le : commSub A M hMA ≤ commSub H M hM := by
              unfold commSub; rw [AddSubgroup.closure_le]
              rintro w ⟨a, v, rfl⟩
              exact AddSubgroup.subset_closure ⟨⟨a.1, hAleH a.2⟩, v, rfl⟩
            let qMap : (M ⧸ commSub A M hMA) →+ (M ⧸ commSub H M hM) :=
              QuotientAddGroup.map _ _ (AddMonoidHom.id M) hcs_le
            have hqSurj : Function.Surjective qMap := by
              intro y; obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
              exact ⟨QuotientAddGroup.mk' _ v, rfl⟩
            calc Nat.card (M ⧸ commSub H M hM)
                ≤ Nat.card (M ⧸ commSub A M hMA) := Nat.card_le_card_of_surjective qMap hqSurj
              _ ≤ 2 ^ Nat.card (MulAction.orbitRel.Quotient A α) :=
                  card_commSub_quot_le_two_pow_orbit_count A M hMA hA_trans
              _ ≤ 2 ^ (m / 4) := Nat.pow_le_pow_right (by decide +kernel) (by omega)
        · 
          push Not at hHbar_exp2
          obtain ⟨b, hb2⟩ := hHbar_exp2
          obtain ⟨g, hg⟩ := b.2
          have hgfpf : ∀ x : α, (g.1 * g.1) x ≠ x := by
            intro x hx
            have hq : (Quotient.mk'' ((g.1 * g.1) x) : Orb) = Quotient.mk'' x := congrArg Quotient.mk'' hx
            have hbq : (b * b).1 (Quotient.mk'' x) = Quotient.mk'' x := by
              change (b.1 * b.1) (Quotient.mk'' x) = Quotient.mk'' x
              rw [← hg, ← map_mul]; exact hq
            exact hHbar_fpf (b * b) hb2 (Quotient.mk'' x) hbq
          have h1 := card_commSub_quot_le_two_pow_orbits H M hM g
          have h2 := four_mul_card_orbits_le g.1 (by obtain ⟨r, hr⟩ := hH2 g; exact ⟨r, congrArg Subtype.val hr⟩) hgfpf
          rw [hcard] at h2
          exact h1.trans (Nat.pow_le_pow_right (by decide +kernel) (by omega))

private lemma abelian_transitive_fpf {α : Type*} [Fintype α]
    (H : Subgroup (Equiv.Perm α)) (hcomm : commutator H = ⊥)
    (ht : MulAction.IsPretransitive H α) :
    ∀ (h : H), h ≠ 1 → ∀ x : α, h.1 x ≠ x := by
  have hc : ∀ a b : H, a * b = b * a := commutator_eq_bot_iff.mp hcomm
  intro h hne x hx
  apply hne
  apply Subtype.ext; apply Equiv.ext; intro y
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq H x y
  have hhg : h * g = g * h := hc h g
  change (h * g).1 x = g.1 x
  rw [hhg]
  change g.1 (h.1 x) = g.1 x
  rw [hx]

private lemma abelian_transitive_card_eq {α : Type*} [Fintype α] [Nonempty α]
    (H : Subgroup (Equiv.Perm α)) (hcomm : commutator H = ⊥)
    (ht : MulAction.IsPretransitive H α) :
    Nat.card H = Fintype.card α := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hfpf := abelian_transitive_fpf H hcomm ht
  let f : H → α := fun h => h.1 x₀
  have hbij : Function.Bijective f := by
    constructor
    · intro h₁ h₂ heq
      by_contra hne
      have hne1 : h₁⁻¹ * h₂ ≠ 1 := by
        intro h1; apply hne
        calc h₁ = h₁ * (h₁⁻¹ * h₂) := by rw [h1, mul_one]
          _ = h₂ := by group
      apply hfpf (h₁⁻¹ * h₂) hne1 x₀
      dsimp only [f] at heq
      change h₁⁻¹.1 (h₂.1 x₀) = x₀
      rw [← heq]
      change (h₁⁻¹ * h₁).1 x₀ = x₀
      simp
    · intro y
      obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H x₀ y
      exact ⟨h, hh⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card]

private lemma card_elem_abelian_le_two_pow_gen {Q : Type*} [Group Q] [Finite Q]
    (hcomm : ∀ x y : Q, x * y = y * x) (hsq : ∀ x : Q, x * x = 1) :
    ∀ T : Finset Q, Nat.card (Subgroup.closure (T : Set Q)) ≤ 2 ^ T.card := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    have hbot : Subgroup.closure ((∅ : Finset Q) : Set Q) = ⊥ := by simp
    rw [hbot]
    have hsub : Subsingleton (⊥ : Subgroup Q) := ⟨fun a b => Subtype.ext (by
      rw [Subgroup.mem_bot.mp a.2, Subgroup.mem_bot.mp b.2])⟩
    simpa using (Finite.card_le_one_iff_subsingleton.mpr hsub)
  | insert a s has ih =>
    let H : Subgroup Q := Subgroup.closure (s : Set Q)
    let K : Subgroup Q := Subgroup.closure ((insert a s : Finset Q) : Set Q)
    have hHK : H ≤ K := Subgroup.closure_mono (by simp)
    have haK : a ∈ K := Subgroup.subset_closure (by simp)
    have hinv : ∀ x : Q, x⁻¹ = x := fun x => by
      calc x⁻¹ = x⁻¹ * (x * x) := by rw [hsq x, mul_one]
        _ = x := by group
    let S' : Subgroup Q :=
      { carrier := { x : Q | x ∈ H ∨ ∃ h ∈ H, x = a * h }
        one_mem' := Or.inl H.one_mem
        mul_mem' := by
          intro x y hx hy
          rcases hx with hxH | ⟨h₁, hh₁, rfl⟩
          · rcases hy with hyH | ⟨h₂, hh₂, rfl⟩
            · exact Or.inl (H.mul_mem hxH hyH)
            · exact Or.inr ⟨x * h₂, H.mul_mem hxH hh₂, by rw [hcomm x (a * h₂), mul_assoc, hcomm h₂ x, ← mul_assoc]⟩
          · rcases hy with hyH | ⟨h₂, hh₂, rfl⟩
            · exact Or.inr ⟨h₁ * y, H.mul_mem hh₁ hyH, by rw [mul_assoc]⟩
            · left
              have heq : a * h₁ * (a * h₂) = (a * a) * (h₁ * h₂) := by
                calc a * h₁ * (a * h₂) = a * (h₁ * a) * h₂ := by group
                  _ = a * (a * h₁) * h₂ := by rw [hcomm h₁ a]
                  _ = (a * a) * (h₁ * h₂) := by group
              rw [heq, hsq a, one_mul]
              exact H.mul_mem hh₁ hh₂
        inv_mem' := by
          intro x hx
          rw [hinv x]
          exact hx }
    have hKS' : K ≤ S' := by
      rw [Subgroup.closure_le]
      intro x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hxs
      · exact Or.inr ⟨1, H.one_mem, by simp⟩
      · exact Or.inl (Subgroup.subset_closure hxs)
    let f : Bool × H → K := fun p =>
      if p.1 then ⟨a * p.2.1, K.mul_mem haK (hHK p.2.2)⟩ else ⟨p.2.1, hHK p.2.2⟩
    have hsurj : Function.Surjective f := by
      intro k
      rcases hKS' k.2 with hkH | ⟨h, hhH, hkeq⟩
      · exact ⟨(false, ⟨k.1, hkH⟩), Subtype.ext rfl⟩
      · exact ⟨(true, ⟨h, hhH⟩), Subtype.ext hkeq.symm⟩
    calc Nat.card K ≤ Nat.card (Bool × H) := Nat.card_le_card_of_surjective f hsurj
      _ = 2 * Nat.card H := by
          rw [Nat.card_prod, show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_bool]]
      _ ≤ 2 * 2 ^ s.card := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (insert a s).card := by rw [Finset.card_insert_of_notMem has, pow_succ, mul_comm]

private lemma card_mod_quot_abelian_8 {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 8)
    (B : Subgroup (Equiv.Perm α)) (hB2 : IsPGroup 2 B)
    (hBt : MulAction.IsPretransitive B α) (hBcomm : commutator B = ⊥)
    (M : AddSubgroup (α → ZMod 2)) (hM : ∀ b : B, ∀ v ∈ M, vAct b.1 v ∈ M) :
    Nat.card (M ⧸ commSub B M hM) ≤ 2 ^ 3 := by
  classical
  haveI : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hfpf := abelian_transitive_fpf B hBcomm hBt
  have hBcard : Nat.card B = 8 := by rw [abelian_transitive_card_eq B hBcomm hBt, hcard]
  have hBc : ∀ x y : B, x * y = y * x := commutator_eq_bot_iff.mp hBcomm
  by_cases hexp : ∃ g : B, g * g ≠ 1
  · obtain ⟨g, hg2⟩ := hexp
    have hgfpf : ∀ x : α, (g.1 * g.1) x ≠ x := fun x => hfpf (g * g) hg2 x
    have hg2p : ∃ r : ℕ, g.1 ^ (2 ^ r) = 1 := by
      obtain ⟨r, hr⟩ := hB2 g
      exact ⟨r, congrArg Subtype.val hr⟩
    have horb := four_mul_card_orbits_le g.1 hg2p hgfpf
    have hq := card_commSub_quot_le_two_pow_orbits B M hM g
    calc Nat.card (M ⧸ commSub B M hM)
        ≤ 2 ^ Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers g.1) α) := hq
      _ ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide +kernel) (by omega)
  · push Not at hexp
    by_contra hgt
    have hMdiv : Nat.card (M ⧸ commSub B M hM) ∣ 2 ^ 8 := by
      have h1 : Nat.card (M ⧸ commSub B M hM) ∣ Nat.card M :=
        ⟨Nat.card (commSub B M hM), AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (commSub B M hM)⟩
      have h2 : Nat.card M ∣ Nat.card (α → ZMod 2) := AddSubgroup.card_addSubgroup_dvd_card M
      have h3 : Nat.card (α → ZMod 2) = 2 ^ 8 := by
        rw [Nat.card_fun, show Nat.card (ZMod 2) = 2 by rw [Nat.card_eq_fintype_card, ZMod.card],
          Nat.card_eq_fintype_card, hcard]
      exact h1.trans (h3 ▸ h2)
    obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hMdiv
    have he4 : 4 ≤ e := by
      by_contra hlt
      have : e ≤ 3 := by omega
      have : 2 ^ e ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide +kernel) this
      omega
    have hge16 : 16 ≤ Nat.card (M ⧸ commSub B M hM) := by
      rw [he]
      exact (show 2 ^ 4 ≤ 2 ^ e from Nat.pow_le_pow_right (by decide +kernel) he4)
    
    have hT_eq : ∀ b : B, b ≠ 1 →
        (let Tb : M →+ M :=
          { toFun := fun v => ⟨vAct b.1 v.1 - v.1, M.sub_mem (hM b v.1 v.2) v.2⟩
            map_zero' := by apply Subtype.ext; funext x; simp [vAct]
            map_add' := fun u v => by
              apply Subtype.ext; funext x
              change u.1 (b.1⁻¹ x) + v.1 (b.1⁻¹ x) - (u.1 x + v.1 x) =
                (u.1 (b.1⁻¹ x) - u.1 x) + (v.1 (b.1⁻¹ x) - v.1 x); ring }
         Tb.range = commSub B M hM ∧
           ∀ v : α → ZMod 2, (∀ x : α, v (b.1 x) = v x) → v ∈ M) := by
      intro b hb1
      let Tb : M →+ M :=
        { toFun := fun v => ⟨vAct b.1 v.1 - v.1, M.sub_mem (hM b v.1 v.2) v.2⟩
          map_zero' := by apply Subtype.ext; funext x; simp [vAct]
          map_add' := fun u v => by
            apply Subtype.ext; funext x
            change u.1 (b.1⁻¹ x) + v.1 (b.1⁻¹ x) - (u.1 x + v.1 x) =
              (u.1 (b.1⁻¹ x) - u.1 x) + (v.1 (b.1⁻¹ x) - v.1 x); ring }
      have hTrange : Tb.range ≤ commSub B M hM := by
        rintro _ ⟨v, rfl⟩; exact AddSubgroup.subset_closure ⟨b, v, rfl⟩
      have hbfpf : ∀ x : α, b.1 x ≠ x := hfpf b hb1
      have hcardOrb : 2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers b.1) α) = 8 := by
        rw [← hcard]; exact card_quotient_involution_fpf b.1 (congrArg Subtype.val (hexp b)) hbfpf
      let Orb_b := MulAction.orbitRel.Quotient (Subgroup.zpowers b.1) α
      let Inv_b := { v : α → ZMod 2 // ∀ x : α, v (b.1 x) = v x }
      have hInv_card : Nat.card Inv_b = 16 := by
        let toOrb : Inv_b → (Orb_b → ZMod 2) := fun v o => v.1 (Quotient.exists_rep o).choose
        have hbij : Function.Bijective toOrb := by
          constructor
          · intro v₁ v₂ h
            apply Subtype.ext; funext x
            let o : Orb_b := Quotient.mk'' x
            let r : α := (Quotient.exists_rep o).choose
            have hr : Quotient.mk'' r = o := (Quotient.exists_rep o).choose_spec
            obtain ⟨⟨z, hz⟩, hzr⟩ := Quotient.exact' hr.symm
            obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
            have h2b : b.1 ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact congrArg Subtype.val (hexp b)
            have hmod : b.1 ^ j = b.1 ^ (j % 2) := by
              have hdiv := Int.mul_ediv_add_emod j 2
              conv_lhs => rw [← hdiv, zpow_add, zpow_mul, h2b, one_zpow, one_mul]
            have hzr' : (b.1 ^ j) r = x := hzr
            rw [hmod] at hzr'
            have hlt := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < 2)
            have hge := Int.emod_nonneg j (by omega : (2 : ℤ) ≠ 0)
            have hcases : j % 2 = 0 ∨ j % 2 = 1 := by omega
            have heqr : v₁.1 r = v₂.1 r := congrFun h o
            rcases hcases with h0 | h1
            · have : x = r := by simpa [h0] using hzr'.symm
              rw [this, heqr]
            · have : x = b.1 r := by simpa [h1] using hzr'.symm
              rw [this, v₁.2 r, v₂.2 r, heqr]
          · intro f
            refine ⟨⟨fun x => f (Quotient.mk'' x), fun x => ?_⟩, ?_⟩
            · apply congrArg f
              exact Quotient.sound' (s₁ := MulAction.orbitRel (Subgroup.zpowers b.1) α)
                ⟨⟨b.1, Subgroup.mem_zpowers b.1⟩, rfl⟩
            · funext o
              exact congrArg f (Quotient.exists_rep o).choose_spec
        rw [Nat.card_congr (Equiv.ofBijective toOrb hbij), Nat.card_fun,
          show Nat.card (ZMod 2) = 2 by rw [Nat.card_eq_fintype_card, ZMod.card]]
        have : Nat.card Orb_b = 4 := by dsimp only [Orb_b]; omega
        rw [this]; decide
      let embKer : Tb.ker → Inv_b := fun v =>
        ⟨v.1.1, fun x => by
          have h0 := congrFun (congrArg Subtype.val v.2) (b.1 x)
          change v.1.1 (b.1⁻¹ (b.1 x)) - v.1.1 (b.1 x) = 0 at h0
          rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply, sub_eq_zero] at h0
          exact h0.symm⟩
      have hemb_inj : Function.Injective embKer := fun u₁ u₂ h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : Inv_b => z.1) h))
      have hker_le16 : Nat.card Tb.ker ≤ 16 := by
        rw [← hInv_card]; exact Nat.card_le_card_of_injective embKer hemb_inj
      let qMap : (M ⧸ Tb.range) →+ (M ⧸ commSub B M hM) :=
        QuotientAddGroup.map Tb.range (commSub B M hM) (AddMonoidHom.id M) hTrange
      have hqSurj : Function.Surjective qMap := fun y => by
        obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
        exact ⟨QuotientAddGroup.mk' Tb.range v, rfl⟩
      have hqLe : Nat.card (M ⧸ commSub B M hM) ≤ Nat.card (M ⧸ Tb.range) :=
        Nat.card_le_card_of_surjective qMap hqSurj
      have hqEqKer : Nat.card (M ⧸ Tb.range) = Nat.card Tb.ker := by
        have ha := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Tb.range
        have hb := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Tb.ker
        have hc : Nat.card (M ⧸ Tb.ker) = Nat.card Tb.range :=
          Nat.card_congr (QuotientAddGroup.quotientKerEquivRange Tb).toEquiv
        rw [hc] at hb
        exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Tb.range)) (by linarith)
      have hker_eq16 : Nat.card Tb.ker = 16 := by omega
      have hq_eq : Nat.card (M ⧸ commSub B M hM) = Nat.card (M ⧸ Tb.range) := by omega
      refine ⟨?_, ?_⟩
      · 
        have ha := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Tb.range
        have hb := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (commSub B M hM)
        rw [hq_eq] at hb
        have hcard_eq : Nat.card Tb.range = Nat.card (commSub B M hM) :=
          Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := M ⧸ Tb.range)) (by linarith)
        have hbij : Function.Bijective (AddSubgroup.inclusion hTrange) := by
          haveI : Fintype Tb.range := Fintype.ofFinite _
          haveI : Fintype (commSub B M hM) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_eq
          exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨AddSubgroup.inclusion_injective hTrange, hcard_eq⟩
        apply le_antisymm hTrange
        intro x hx
        obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
        have : y.1 = x := congrArg Subtype.val hy
        exact this ▸ y.2
      · 
        intro v hv
        have hbij : Function.Bijective embKer := by
          haveI : Fintype Tb.ker := Fintype.ofFinite _
          haveI : Fintype Inv_b := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card] at hker_eq16 hInv_card
          exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hemb_inj, by omega⟩
        obtain ⟨u, hu⟩ := hbij.2 ⟨v, hv⟩
        have : u.1.1 = v := congrArg Subtype.val hu
        exact this ▸ u.1.2
    
    let _ : Fintype B := Fintype.ofFinite B
    have hBfin : Fintype.card B = 8 := by rw [← Nat.card_eq_fintype_card]; exact hBcard
    have ha_ex : ∃ a : B, a ≠ 1 := by
      have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      exact exists_ne (1 : B)
    obtain ⟨a, ha1⟩ := ha_ex
    have hb_ex : ∃ b : B, b ∉ ({1, a} : Finset B) := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset B) ⊆ {1, a} := fun x _ => hall x
      have hle := Finset.card_le_card hsub
      have hle2 : ({1, a} : Finset B).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      rw [Finset.card_univ, hBfin] at hle; omega
    obtain ⟨b, hb_not⟩ := hb_ex
    have hb1 : b ≠ 1 := fun h => hb_not (by simp [h])
    have hba : b ≠ a := fun h => hb_not (by simp [h])
    have hc_ex : ∃ c : B, c ∉ ({1, a, b, a * b} : Finset B) := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset B) ⊆ {1, a, b, a * b} := fun x _ => hall x
      have hle := Finset.card_le_card hsub
      have hle4 : ({1, a, b, a * b} : Finset B).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
      rw [Finset.card_univ, hBfin] at hle; omega
    obtain ⟨c, hc_not⟩ := hc_ex
    have hc1 : c ≠ 1 := fun h => hc_not (by simp [h])
    have hca : c ≠ a := fun h => hc_not (by simp [h])
    have hcb : c ≠ b := fun h => hc_not (by simp [h])
    have hcab : c ≠ a * b := fun h => hc_not (by simp [h])
    obtain ⟨x₀⟩ := ‹Nonempty α›
    have hinv_all : ∀ g : B, g⁻¹ = g := fun g => by
      calc g⁻¹ = g⁻¹ * (g * g) := by rw [hexp g, mul_one]
        _ = g := by group
    have hsq_apply : ∀ (g : B) (x : α), g.1 (g.1 x) = x := fun g x => by
      simpa using Equiv.ext_iff.mp (congrArg Subtype.val (hexp g)) x
    
    let v : α → ZMod 2 := fun x => if x = x₀ ∨ x = c.1 x₀ then 1 else 0
    have hv_c : ∀ x : α, v (c.1 x) = v x := by
      intro x
      dsimp only [v]
      have hiff : (c.1 x = x₀ ∨ c.1 x = c.1 x₀) ↔ (x = x₀ ∨ x = c.1 x₀) := by
        constructor
        · rintro (h | h)
          · right; rw [← h, hsq_apply c x]
          · left; exact c.1.injective h
        · rintro (h | h)
          · right; rw [h]
          · left; rw [h, hsq_apply c x₀]
      simp only [hiff]
    have hvM : v ∈ M := (hT_eq c hc1).2 v hv_c
    have hTa_eq := (hT_eq a ha1).1
    
    have hTb_mem : (⟨vAct b.1 v - v, M.sub_mem (hM b v hvM) hvM⟩ : M) ∈ commSub B M hM :=
      AddSubgroup.subset_closure ⟨b, ⟨v, hvM⟩, rfl⟩
    rw [← hTa_eq] at hTb_mem
    obtain ⟨u, hu⟩ := hTb_mem
    
    have hinv_a : (vAct b.1 v - v) (a.1 x₀) = (vAct b.1 v - v) x₀ := by
      have hu' : vAct a.1 u.1 - u.1 = vAct b.1 v - v := congrArg Subtype.val hu
      rw [← hu']
      change u.1 (a.1⁻¹ (a.1 x₀)) - u.1 (a.1 x₀) = u.1 (a.1⁻¹ x₀) - u.1 x₀
      have ha_inv : a.1⁻¹ = a.1 := congrArg Subtype.val (hinv_all a)
      rw [ha_inv, hsq_apply a x₀, zmod2_sub_eq_add, zmod2_sub_eq_add, add_comm]
    
    have hdiff_pt : ∀ g₁ g₂ : B, g₁ ≠ g₂ → g₁.1 x₀ ≠ g₂.1 x₀ := by
      intro g₁ g₂ hne heq
      apply hne
      by_contra h
      have h1 : g₁⁻¹ * g₂ ≠ 1 := fun h0 => h (by calc g₁ = g₁ * (g₁⁻¹ * g₂) := by rw [h0, mul_one]
        _ = g₂ := by group)
      apply hfpf (g₁⁻¹ * g₂) h1 x₀
      change g₁⁻¹.1 (g₂.1 x₀) = x₀
      rw [← heq]; simp
    have hb_inv : b.1⁻¹ = b.1 := congrArg Subtype.val (hinv_all b)
    have hrhs : (vAct b.1 v - v) x₀ = 1 := by
      change v (b.1⁻¹ x₀) - v x₀ = 1
      rw [hb_inv]
      have h1 : b.1 x₀ ≠ x₀ := hfpf b hb1 x₀
      have h2 : b.1 x₀ ≠ c.1 x₀ := hdiff_pt b c hcb.symm
      simp [v, h1, h2]
    have hlhs : (vAct b.1 v - v) (a.1 x₀) = 0 := by
      change v (b.1⁻¹ (a.1 x₀)) - v (a.1 x₀) = 0
      rw [hb_inv]
      have h1 : a.1 x₀ ≠ x₀ := hfpf a ha1 x₀
      have h2 : a.1 x₀ ≠ c.1 x₀ := hdiff_pt a c hca.symm
      have hab_eq : b.1 (a.1 x₀) = (a * b).1 x₀ := by
        change (b * a).1 x₀ = (a * b).1 x₀; rw [hBc b a]
      have hab1 : a * b ≠ 1 := by
        intro h0; apply hba
        calc b = a⁻¹ * (a * b) := by group
          _ = a⁻¹ := by rw [h0, mul_one]
          _ = a := hinv_all a
      have h3 : (a * b).1 x₀ ≠ x₀ := hfpf (a * b) hab1 x₀
      have h4 : (a * b).1 x₀ ≠ c.1 x₀ := hdiff_pt (a * b) c hcab.symm
      rw [hab_eq]
      dsimp only [v]
      rw [if_neg (not_or.mpr ⟨h3, h4⟩), if_neg (not_or.mpr ⟨h1, h2⟩), sub_self]
    rw [hlhs, hrhs] at hinv_a
    exact absurd hinv_a (by decide +kernel)

private lemma card_mod_quot_abelian_ge8 :
    ∀ (q : ℕ) (α : Type) [Fintype α], Fintype.card α = q → 8 ≤ q →
      ∀ (H : Subgroup (Equiv.Perm α)),
        IsPGroup 2 H → MulAction.IsPretransitive H α → commutator H = ⊥ →
        ∀ (M : AddSubgroup (α → ZMod 2)) (hM : ∀ h : H, ∀ v ∈ M, vAct h.1 v ∈ M),
          Nat.card (M ⧸ commSub H M hM) ≤ 2 ^ (3 * (q / 8)) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro α _ hcard hq H hH2 hHt hHcomm M hM
    classical
    by_cases hq8 : q = 8
    · subst hq8
      simpa using card_mod_quot_abelian_8 hcard H hH2 hHt hHcomm M hM
    · haveI : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨r, hr⟩ := card_perm_orbit_two_pow H hH2 hHt
      rw [hcard] at hr
      have hr4 : 4 ≤ r := by
        by_contra hlt
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> omega
      have hq16 : 16 ≤ q := by
        rw [hr]; exact (show 2 ^ 4 ≤ 2 ^ r from Nat.pow_le_pow_right (by decide +kernel) hr4)
      obtain ⟨s, hs_center, hs_sq, hs_fpf⟩ := exists_central_involution_fpf (by omega : 2 ≤ Fintype.card α) H hH2 hHt
      let Z : Subgroup (Equiv.Perm α) := Subgroup.zpowers s.1
      let Orb := MulAction.orbitRel.Quotient Z α
      have hcardOrb : 2 * Fintype.card Orb = q := by
        rw [← Nat.card_eq_fintype_card, ← hcard]
        exact card_quotient_involution_fpf s.1 (congrArg Subtype.val hs_sq) hs_fpf
      have hOrb_lt : Fintype.card Orb < q := by omega
      have hOrb_ge8 : 8 ≤ Fintype.card Orb := by omega
      have hOrb_div8 : 8 ∣ Fintype.card Orb := by
        have h2 : 2 * Fintype.card Orb = 2 ^ r := hcardOrb.trans hr
        have heq : Fintype.card Orb = 2 ^ (r - 1) := by
          have : 2 * 2 ^ (r - 1) = 2 ^ r := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
          omega
        rw [heq]
        exact Nat.pow_dvd_pow 2 (by omega : 3 ≤ r - 1)
      have hs_comm : ∀ (h : H) (x : α), h.1 (s.1 x) = s.1 (h.1 x) := by
        intro h x
        exact Equiv.ext_iff.mp (congrArg Subtype.val (Subgroup.mem_center_iff.mp hs_center h)) x
      have hs_inv : ∀ x : α, s.1 (s.1 x) = x := fun x => by
        simpa using Equiv.ext_iff.mp (congrArg Subtype.val hs_sq) x
      have hresp : ∀ (h : H) (x y : α), (MulAction.orbitRel Z α).r x y →
          (MulAction.orbitRel Z α).r (h.1 x) (h.1 y) := by
        rintro h x y ⟨⟨z, hz⟩, hzy⟩
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        refine ⟨⟨s.1 ^ j, Subgroup.zpow_mem_zpowers s.1 j⟩, ?_⟩
        have hc : h * s ^ j = s ^ j * h :=
          Subgroup.mem_center_iff.mp (Subgroup.zpow_mem (Subgroup.center H) hs_center j) h
        have hpc : h.1 ((s.1 ^ j) y) = (s.1 ^ j) (h.1 y) :=
          Equiv.ext_iff.mp (congrArg Subtype.val hc) y
        change (s.1 ^ j) (h.1 y) = h.1 x
        rw [← hpc]; exact congrArg h.1 hzy
      let actFun (h : H) : Orb → Orb := Quotient.map' h.1 (fun _ _ hr => hresp h _ _ hr)
      let φ : H →* Equiv.Perm Orb :=
        { toFun := fun h =>
            { toFun := actFun h
              invFun := actFun h⁻¹
              left_inv := fun u => by obtain ⟨x, rfl⟩ := Quotient.exists_rep u; change Quotient.mk'' (h⁻¹.1 (h.1 x)) = _; simp
              right_inv := fun u => by obtain ⟨x, rfl⟩ := Quotient.exists_rep u; change Quotient.mk'' (h.1 (h⁻¹.1 x)) = _; simp }
          map_one' := Equiv.ext fun u => by obtain ⟨x, rfl⟩ := Quotient.exists_rep u; rfl
          map_mul' := fun h₁ h₂ => Equiv.ext fun u => by obtain ⟨x, rfl⟩ := Quotient.exists_rep u; rfl }
      let Hbar : Subgroup (Equiv.Perm Orb) := φ.range
      have hHbar2 : IsPGroup 2 Hbar := by
        intro b; obtain ⟨h, hh⟩ := b.2; obtain ⟨k', hk'⟩ := hH2 h
        exact ⟨k', Subtype.ext (by change b.1 ^ (2 ^ k') = 1; rw [← hh, ← map_pow, hk', map_one])⟩
      have hHbart : MulAction.IsPretransitive Hbar Orb := ⟨fun q₁ q₂ => by
        obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
        obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H x₁ x₂
        change h.1 x₁ = x₂ at hh
        exact ⟨⟨φ h, ⟨h, rfl⟩⟩, by change Quotient.mk'' (h.1 x₁) = Quotient.mk'' x₂; rw [hh]⟩⟩
      have hHbar_comm : commutator Hbar = ⊥ := by
        rw [commutator_eq_bot_iff]
        rintro ⟨_, ⟨h₁, rfl⟩⟩ ⟨_, ⟨h₂, rfl⟩⟩
        apply Subtype.ext
        change φ h₁ * φ h₂ = φ h₂ * φ h₁
        rw [← map_mul, ← map_mul, commutator_eq_bot_iff.mp hHcomm h₁ h₂]
      let rep : Orb → α := fun u => (Quotient.exists_rep u).choose
      have hrep : ∀ u : Orb, Quotient.mk'' (rep u) = u := fun u => (Quotient.exists_rep u).choose_spec
      have hsame_orb : ∀ (x y : α), (Quotient.mk'' x : Orb) = Quotient.mk'' y → x = y ∨ x = s.1 y := by
        intro x y hqu
        obtain ⟨⟨z, hz⟩, hzy⟩ := Quotient.exact' hqu
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        have h2z : s.1 ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact congrArg Subtype.val hs_sq
        have hdiv := Int.mul_ediv_add_emod j 2
        have hmod : s.1 ^ j = s.1 ^ (j % 2) := by
          conv_lhs => rw [← hdiv, zpow_add, zpow_mul, h2z, one_zpow, one_mul]
        have hzy' : (s.1 ^ j) y = x := hzy
        rw [hmod] at hzy'
        have hlt := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < 2)
        have hge := Int.emod_nonneg j (by omega : (2 : ℤ) ≠ 0)
        have hcases : j % 2 = 0 ∨ j % 2 = 1 := by omega
        rcases hcases with h0 | h1
        · left; simpa [h0] using hzy'.symm
        · right; simpa [h1] using hzy'.symm
      let f : M →+ (⊤ : AddSubgroup (Orb → ZMod 2)) :=
        { toFun := fun v => ⟨fun u => v.1 (rep u) + v.1 (s.1 (rep u)), trivial⟩
          map_zero' := by apply Subtype.ext; funext u; simp
          map_add' := fun a b => by
            apply Subtype.ext; funext u
            change a.1 (rep u) + b.1 (rep u) + (a.1 (s.1 (rep u)) + b.1 (s.1 (rep u))) =
              (a.1 (rep u) + a.1 (s.1 (rep u))) + (b.1 (rep u) + b.1 (s.1 (rep u)))
            ring }
      have hN : ∀ h : φ.range, ∀ v ∈ (⊤ : AddSubgroup (Orb → ZMod 2)), vAct h.1 v ∈ (⊤ : AddSubgroup (Orb → ZMod 2)) :=
        fun _ _ _ => trivial
      have hM' : ∀ h : H.subtype.range, ∀ v ∈ M, vAct h.1 v ∈ M := by
        rintro ⟨_, ⟨h, rfl⟩⟩ v hv; exact hM h v hv
      have heq_f : ∀ (h : H) (v : M),
          f ⟨vAct (H.subtype h) v.1, hM' ⟨H.subtype h, ⟨h, rfl⟩⟩ v.1 v.2⟩ =
          ⟨vAct (φ h) (f v).1, hN ⟨φ h, ⟨h, rfl⟩⟩ (f v).1 (f v).2⟩ := by
        intro h v
        apply Subtype.ext; funext u
        change v.1 (h⁻¹.1 (rep u)) + v.1 (h⁻¹.1 (s.1 (rep u))) =
          v.1 (rep ((φ h)⁻¹ u)) + v.1 (s.1 (rep ((φ h)⁻¹ u)))
        have hu : (Quotient.mk'' (h⁻¹.1 (rep u)) : Orb) = Quotient.mk'' (rep ((φ h)⁻¹ u)) := by
          rw [hrep ((φ h)⁻¹ u)]
          have : (φ h)⁻¹ u = (φ h⁻¹) u := by rw [map_inv]
          rw [this]
          conv_rhs => rw [← hrep u]
          rfl
        rw [hs_comm h⁻¹ (rep u)]
        rcases hsame_orb _ _ hu with he | he
        · rw [he]
        · rw [he, hs_inv, add_comm]
      obtain ⟨hU, hV, hprod⟩ := card_commSub_quot_le_ker_mul_range H.subtype φ M hM' ⊤ hN f heq_f
      have hEqM : Nat.card (M ⧸ commSub H M hM) = Nat.card (M ⧸ commSub H.subtype.range M hM') := by
        have hcs : commSub H M hM = commSub H.subtype.range M hM' := by
          unfold commSub; congr 1; ext w
          constructor
          · rintro ⟨h, v, rfl⟩; exact ⟨⟨h.1, ⟨h, rfl⟩⟩, v, rfl⟩
          · rintro ⟨⟨_, ⟨h, rfl⟩⟩, v, rfl⟩; exact ⟨h, v, rfl⟩
        rw [hcs]
      have hVcard : Nat.card ((f.range).map (⊤ : AddSubgroup (Orb → ZMod 2)).subtype ⧸ commSub Hbar _ hV) ≤
          2 ^ (3 * (Fintype.card Orb / 8)) :=
        ih (Fintype.card Orb) hOrb_lt Orb rfl hOrb_ge8 Hbar hHbar2 hHbart hHbar_comm _ hV
      let U := (f.ker).map M.subtype
      let eU : U →+ (Orb → ZMod 2) :=
        { toFun := fun u o => u.1 (rep o)
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have hU_s : ∀ (u : U) (x : α), u.1 (s.1 x) = u.1 x := by
        rintro ⟨v, ⟨mv, hmv, rfl⟩⟩ x
        let o : Orb := Quotient.mk'' x
        have h0 : mv.1 (rep o) + mv.1 (s.1 (rep o)) = 0 := congrFun (congrArg Subtype.val hmv) o
        have hrep_eq : mv.1 (s.1 (rep o)) = mv.1 (rep o) := by
          have := congrArg (· + mv.1 (rep o)) h0
          rw [zero_add, add_comm, ← add_assoc, zmod2_add_self, zero_add] at this
          exact this
        rcases hsame_orb x (rep o) (hrep o).symm with hx | hx
        · rw [hx]; exact hrep_eq
        · rw [hx, hs_inv]; exact hrep_eq.symm
      have heU_inj : Function.Injective eU := by
        intro u₁ u₂ h
        apply Subtype.ext; funext x
        let o : Orb := Quotient.mk'' x
        rcases hsame_orb x (rep o) (hrep o).symm with hx | hx
        · rw [hx]; exact congrFun h o
        · rw [hx, hU_s u₁, hU_s u₂]; exact congrFun h o
      let UOrb : AddSubgroup (Orb → ZMod 2) := eU.range
      have hUOrb : ∀ b : Hbar, ∀ w ∈ UOrb, vAct b.1 w ∈ UOrb := by
        rintro ⟨_, ⟨h, rfl⟩⟩ _ ⟨u, rfl⟩
        refine ⟨⟨vAct h.1 u.1, hU ⟨h.1, ⟨h, rfl⟩⟩ u.1 u.2⟩, ?_⟩
        funext o
        change u.1 (h⁻¹.1 (rep o)) = u.1 (rep ((φ h)⁻¹ o))
        have ho : (Quotient.mk'' (h⁻¹.1 (rep o)) : Orb) = Quotient.mk'' (rep ((φ h)⁻¹ o)) := by
          rw [hrep ((φ h)⁻¹ o)]
          have hinvφ : (φ h)⁻¹ o = (φ h⁻¹) o := by rw [map_inv]
          rw [hinvφ]
          conv_rhs => rw [← hrep o]
          rfl
        rcases hsame_orb _ _ ho with he | he
        · rw [he]
        · rw [he, hU_s u]
      let isoU : U ≃+ UOrb := AddEquiv.ofBijective eU.rangeRestrict ⟨fun a b h => heU_inj (congrArg Subtype.val h), eU.rangeRestrict_surjective⟩
      have hUcard : Nat.card (U ⧸ commSub H.subtype.range U hU) ≤ 2 ^ (3 * (Fintype.card Orb / 8)) := by
        have hUOrb_card := ih (Fintype.card Orb) hOrb_lt Orb rfl hOrb_ge8 Hbar hHbar2 hHbart hHbar_comm UOrb hUOrb
        have hmap : (commSub H.subtype.range U hU).map isoU.toAddMonoidHom = commSub Hbar UOrb hUOrb := by
          apply le_antisymm
          · rw [AddSubgroup.map_le_iff_le_comap]
            unfold commSub
            rw [AddSubgroup.closure_le]
            rintro w ⟨⟨_, ⟨h, rfl⟩⟩, u, rfl⟩
            apply AddSubgroup.subset_closure
            refine ⟨⟨φ h, ⟨h, rfl⟩⟩, isoU u, ?_⟩
            apply Subtype.ext; funext o
            change u.1 (h⁻¹.1 (rep o)) - u.1 (rep o) = u.1 (rep ((φ h)⁻¹ o)) - u.1 (rep o)
            have ho : (Quotient.mk'' (h⁻¹.1 (rep o)) : Orb) = Quotient.mk'' (rep ((φ h)⁻¹ o)) := by
              rw [hrep ((φ h)⁻¹ o)]
              have hinvφ : (φ h)⁻¹ o = (φ h⁻¹) o := by rw [map_inv]
              rw [hinvφ]
              conv_rhs => rw [← hrep o]
              rfl
            rcases hsame_orb _ _ ho with he | he
            · rw [he]
            · rw [he, hU_s u]
          · unfold commSub
            rw [AddSubgroup.closure_le]
            rintro w ⟨⟨_, ⟨h, rfl⟩⟩, v, rfl⟩
            obtain ⟨u, rfl⟩ := isoU.surjective v
            refine ⟨⟨vAct h.1 u.1 - u.1, U.sub_mem (hU ⟨h.1, ⟨h, rfl⟩⟩ u.1 u.2) u.2⟩,
              AddSubgroup.subset_closure ⟨⟨h.1, ⟨h, rfl⟩⟩, u, rfl⟩, ?_⟩
            apply Subtype.ext; funext o
            change u.1 (h⁻¹.1 (rep o)) - u.1 (rep o) = u.1 (rep ((φ h)⁻¹ o)) - u.1 (rep o)
            have ho : (Quotient.mk'' (h⁻¹.1 (rep o)) : Orb) = Quotient.mk'' (rep ((φ h)⁻¹ o)) := by
              rw [hrep ((φ h)⁻¹ o)]
              have hinvφ : (φ h)⁻¹ o = (φ h⁻¹) o := by rw [map_inv]
              rw [hinvφ]
              conv_rhs => rw [← hrep o]
              rfl
            rcases hsame_orb _ _ ho with he | he
            · rw [he]
            · rw [he, hU_s u]
        let eQ := QuotientAddGroup.congr (commSub H.subtype.range U hU) (commSub Hbar UOrb hUOrb) isoU hmap
        rw [Nat.card_congr eQ.toEquiv]
        exact hUOrb_card
      rw [hEqM]
      calc Nat.card (M ⧸ commSub H.subtype.range M hM')
          ≤ Nat.card (U ⧸ commSub H.subtype.range U hU) *
            Nat.card ((f.range).map (⊤ : AddSubgroup (Orb → ZMod 2)).subtype ⧸ commSub Hbar _ hV) := hprod
        _ ≤ 2 ^ (3 * (Fintype.card Orb / 8)) * 2 ^ (3 * (Fintype.card Orb / 8)) := Nat.mul_le_mul hUcard hVcard
        _ = 2 ^ (3 * (Fintype.card Orb / 8) + 3 * (Fintype.card Orb / 8)) := (pow_add 2 _ _).symm
        _ = 2 ^ (3 * (q / 8)) := by
            congr 1
            obtain ⟨d, hd⟩ := hOrb_div8
            omega

theorem module_bound : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1.H3 := by
  intro α _ hcard S hp ht M hM
  refine ⟨fun h h4 => card_mod_quot_nonabelian _ α rfl h4 S hp ht h M hM, ?_⟩
  intro hab
  change _ ≤ 2 ^ (if Fintype.card α < 8 then Fintype.card α / 2 else 3 * (Fintype.card α / 8))
  split
  · obtain ⟨s, _, hsq, hfix⟩ := exists_central_involution_fpf hcard S hp ht
    have h := card_quotient_involution_fpf s.1 (congrArg Subtype.val hsq) hfix
    exact (card_commSub_quot_le_two_pow_orbits S M hM s).trans
      (Nat.pow_le_pow_right (by decide +kernel : 0 < 2) (by omega))
  · exact card_mod_quot_abelian_ge8 _ α rfl (by omega) S hp ht hab M hM

end OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1.H3 :=
  OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H3.module_bound
