import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-!
A group of odd order with a faithful representation of dimension two is commutative.

The proof is a port of the needed part of the Lean library odd-order by yawara (Apache License 2.0).

Credit: @bigdegenenergy
-/

namespace OddOrder
end OddOrder
namespace OddOrder.BG.Ch1.S02
end OddOrder.BG.Ch1.S02
namespace OddOrder.Isaacs.Ch01
end OddOrder.Isaacs.Ch01
namespace OddOrder.Isaacs.Ch05
end OddOrder.Isaacs.Ch05
namespace OddOrder.RepresentationTheory
end OddOrder.RepresentationTheory
section
namespace OddOrder.Isaacs.Ch01
open scoped IsMulCommutative
section
open scoped Pointwise
variable {G : Type*} [Group G]
theorem IsPGroup.normal_inf_center_nontrivial {P : Type*} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P)
    {N : Subgroup P} [N.Normal] (hN : Nontrivial N) :
    Nontrivial ((N ⊓ Subgroup.center P : Subgroup P)) := by
  have hCA : IsPGroup p (ConjAct P) := hP.of_equiv ConjAct.toConjAct
  have hpN : p ∣ Nat.card N := by
    obtain ⟨n, hn0, hn⟩ := (hP.to_subgroup N).nontrivial_iff_card.mp hN
    exact hn.symm ▸ dvd_pow_self _ hn0.ne'
  have h1 : (1 : N) ∈ MulAction.fixedPoints (ConjAct P) N := by
    intro g
    apply Subtype.ext
    change (g : ConjAct P) • ((1 : N) : P) = ((1 : N) : P)
    rw [ConjAct.smul_def]
    simp
  obtain ⟨g, hgFix, hg1⟩ :=
    hCA.exists_fixed_point_of_prime_dvd_card_of_fixed_point (α := N) hpN h1
  have hg_center : (g : P) ∈ Subgroup.center P := by
    rw [Subgroup.mem_center_iff]
    intro h
    have heq : ConjAct.toConjAct h • g = g := hgFix _
    have hcoe : (((ConjAct.toConjAct h) • g : N) : P) = (g : P) := by rw [heq]
    rw [ConjAct.Subgroup.val_conj_smul, ConjAct.toConjAct_smul_eq_mulAut_conj,
      MulAut.conj_apply] at hcoe
    rw [mul_inv_eq_iff_eq_mul] at hcoe
    exact hcoe
  refine ⟨⟨1, ⟨((g : N) : P), Subgroup.mem_inf.mpr ⟨g.2, hg_center⟩⟩, ?_⟩⟩
  intro heq
  apply hg1
  apply Subtype.ext
  have := congrArg (fun x : (N ⊓ Subgroup.center P : Subgroup P) => (x : P)) heq
  simpa using this
def opCore (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  ⨅ P : Sylow p G, (P : Subgroup G)
@[simp]
theorem mem_opCore {p : ℕ} {x : G} :
    x ∈ opCore p G ↔ ∀ P : Sylow p G, x ∈ (P : Subgroup G) := by
  simp [opCore, Subgroup.mem_iInf]
theorem opCore_le {p : ℕ} (P : Sylow p G) : opCore p G ≤ (P : Subgroup G) :=
  iInf_le _ P
theorem opCore_isPGroup (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] :
    IsPGroup p (opCore p G) := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  exact P.2.of_injective (Subgroup.inclusion (opCore_le P))
    (Subgroup.inclusion_injective _)
instance opCore.normal (p : ℕ) (G : Type*) [Group G] : (opCore p G).Normal := by
  apply Subgroup.Normal.of_conjugate_fixed
  intro g
  ext x
  simp only [mem_opCore, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]
  constructor
  · intro h P
    have hQ : (MulAut.conj g)⁻¹ x ∈ (↑(g⁻¹ • P) : Subgroup G) := h (g⁻¹ • P)
    rw [Sylow.coe_subgroup_smul, ← map_inv,
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hQ
    simp only [map_inv, inv_inv, MulAut.smul_def] at hQ
    rwa [MulAut.apply_inv_self] at hQ
  · intro h P
    have hQ : x ∈ (↑(g • P) : Subgroup G) := h (g • P)
    rw [Sylow.coe_subgroup_smul,
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hQ
    exact hQ
instance opCore.characteristic (p : ℕ) (G : Type*) [Group G] :
    (opCore p G).Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap]
  intro φ x hx
  rw [Subgroup.mem_comap, mem_opCore]
  rw [mem_opCore] at hx
  intro Q
  have hinj : Function.Injective (φ.toMonoidHom : G →* G) := φ.injective
  have hrange : (Q : Subgroup G) ≤ (φ.toMonoidHom : G →* G).range := by
    rw [MonoidHom.range_eq_top.mpr φ.surjective]; exact le_top
  have hxQ' := hx (Q.comapOfInjective (φ.toMonoidHom : G →* G) hinj hrange)
  rwa [Sylow.coe_comapOfInjective, Subgroup.mem_comap] at hxQ'
theorem normal_pgroup_le_opCore {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite (Sylow p G)]
    {N : Subgroup G} [N.Normal] (hN : IsPGroup p N) :
    N ≤ opCore p G := by
  rw [opCore, le_iInf_iff]
  intro P
  obtain ⟨Q, hNQ⟩ := hN.exists_le_sylow
  obtain ⟨g, hgQ⟩ := MulAction.exists_smul_eq G Q P
  calc (N : Subgroup G)
      = MulAut.conj g • N := (Subgroup.Normal.conj_smul_eq_self g N).symm
    _ ≤ MulAut.conj g • (Q : Subgroup G) :=
        Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hNQ
    _ = ↑(g • Q) := Sylow.coe_subgroup_smul.symm
    _ = ↑P := by rw [hgQ]
end
end OddOrder.Isaacs.Ch01
end
section
open scoped TensorProduct
namespace OddOrder.RepresentationTheory
universe uFrobeniusL uFrobeniusV uFrobeniusW
noncomputable def baseChangeRepresentation
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (K : Type*) [Field K] [Algebra F K]
    (ρ : Representation F G V) :
    Representation K G (TensorProduct F K V) where
  toFun g := TensorProduct.AlgebraTensorModule.map (R := F) (A := K)
    (M := K) (N := V) (P := K) (Q := V)
    (LinearMap.id : K →ₗ[K] K) (ρ g)
  map_one' := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a v
    simp
  map_mul' g h := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a v
    simp [map_mul]
theorem baseChangeRepresentation_faithful
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (K : Type*) [Field K] [Algebra F K] [Module.FaithfullyFlat F K]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ) :
    Function.Injective (baseChangeRepresentation K ρ) := by
  intro g h hgh
  apply hfaithful
  ext v
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := F) (B := K) V
  have hmap := congrArg
    (fun f : TensorProduct F K V →ₗ[K] TensorProduct F K V => f (1 ⊗ₜ[F] v)) hgh
  simpa [baseChangeRepresentation] using hmap
universe uBaseChangeF uBaseChangeK uBaseChangeC uBaseChangeV uBaseChangeW
end OddOrder.RepresentationTheory
end
section
open scoped commutatorElement
open scoped IsMulCommutative
namespace OddOrder.Isaacs.Ch05
open Pointwise
open scoped commutatorElement
variable {G : Type*} [Group G]
def HasNormalPComplement (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧
    ∀ P : Sylow p G, Subgroup.IsComplement' N (P : Subgroup G)
section
theorem hasNormalPComplement_of_sylow_normalizer_le_centralizer
    [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hP : Subgroup.normalizer (P : Set G) ≤
      Subgroup.centralizer ((P : Subgroup G) : Set G)) :
    HasNormalPComplement p G := by
  classical
  let N : Subgroup G := (MonoidHom.transferSylow P hP).ker
  have hNP : Subgroup.IsComplement' N (P : Subgroup G) := by
    simpa [N] using MonoidHom.ker_transferSylow_isComplement' P hP
  refine ⟨N, inferInstance, ?_⟩
  intro Q
  have hdisj : Disjoint N (Q : Subgroup G) := by
    simpa [N] using MonoidHom.ker_transferSylow_disjoint P hP
      (Q : Subgroup G) Q.isPGroup'
  have hcardQ : Nat.card (Q : Subgroup G) = Nat.card (P : Subgroup G) := by
    exact Nat.card_congr (Sylow.equiv Q P).toEquiv
  have hcard : Nat.card N * Nat.card (Q : Subgroup G) = Nat.card G := by
    rw [hcardQ]
    exact hNP.card_mul_card
  exact Subgroup.isComplement'_of_card_mul_and_disjoint hcard hdisj
end
end OddOrder.Isaacs.Ch05
end
section
namespace OddOrder.BG.Ch1.S02
open scoped Pointwise
open OddOrder.RepresentationTheory (baseChangeRepresentation 
  baseChangeRepresentation_faithful)
theorem rank_one_subquotients_of_finrank_two
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (W : Submodule F V) (hdim : Module.finrank F V = 2)
    (hW_ne_bot : W ≠ ⊥) (hW_ne_top : W ≠ ⊤) :
    Module.finrank F W = 1 ∧ Module.finrank F (V ⧸ W) = 1 := by
  have hW_pos : 1 ≤ Module.finrank F W := by
    rw [Submodule.one_le_finrank_iff]
    exact hW_ne_bot
  have hW_lt : Module.finrank F W < 2 := by
    have hlt : Module.finrank F W < Module.finrank F V :=
      Submodule.finrank_lt hW_ne_top
    simpa [hdim] using hlt
  have hdimW : Module.finrank F W = 1 := by
    omega
  have hsum : Module.finrank F (V ⧸ W) + Module.finrank F W = 2 := by
    simpa [hdim] using W.finrank_quotient_add_finrank
  refine ⟨hdimW, ?_⟩
  omega
private theorem complement_rank_one_right_subquotients_of_finrank_two
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (W U : Submodule F V) (hdim : Module.finrank F V = 2)
    (hcompl : IsCompl W U) (hWdim : Module.finrank F W = 1) :
    Module.finrank F U = 1 ∧ Module.finrank F (V ⧸ U) = 1 := by
  have hsum : Module.finrank F W + Module.finrank F U = Module.finrank F V := by
    simpa using Submodule.finrank_add_eq_of_isCompl hcompl
  have hUdim : Module.finrank F U = 1 := by
    omega
  have hU_ne_bot : U ≠ ⊥ := by
    rw [← Submodule.one_le_finrank_iff]
    omega
  have hU_ne_top : U ≠ ⊤ := by
    intro hU_top
    have h12 : (1 : ℕ) = 2 := by
      calc
        1 = Module.finrank F U := hUdim.symm
        _ = Module.finrank F (⊤ : Submodule F V) := by rw [hU_top]
        _ = Module.finrank F V := finrank_top F V
        _ = 2 := hdim
    omega
  exact ⟨hUdim,
    (rank_one_subquotients_of_finrank_two U hdim hU_ne_bot hU_ne_top).2⟩
private theorem eq_of_rank_one_submodules_inf_ne_bot
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {W U : Submodule F V}
    (hWdim : Module.finrank F W = 1) (hUdim : Module.finrank F U = 1)
    (hinf : W ⊓ U ≠ ⊥) :
    W = U := by
  have hinf_pos : 1 ≤ Module.finrank F (W ⊓ U : Submodule F V) := by
    rw [Submodule.one_le_finrank_iff]
    exact hinf
  have hinf_le_W :
      Module.finrank F (W ⊓ U : Submodule F V) ≤ Module.finrank F W :=
    Submodule.finrank_mono inf_le_left
  have hinf_le_U :
      Module.finrank F (W ⊓ U : Submodule F V) ≤ Module.finrank F U :=
    Submodule.finrank_mono inf_le_right
  have hinf_dim_W :
      Module.finrank F (W ⊓ U : Submodule F V) = Module.finrank F W := by
    omega
  have hinf_dim_U :
      Module.finrank F (W ⊓ U : Submodule F V) = Module.finrank F U := by
    omega
  have hW : W ⊓ U = W :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left hinf_dim_W
  have hU : W ⊓ U = U :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right hinf_dim_U
  exact hW.symm.trans hU
theorem rank_one_invariant_submodule_eq_left_or_right_of_distinct_scalars
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (W U L : Submodule F V) (f : Module.End F V)
    (hcompl : IsCompl W U)
    (hWdim : Module.finrank F W = 1) (hUdim : Module.finrank F U = 1)
    (hLdim : Module.finrank F L = 1)
    (hLstable : L ≤ L.comap f)
    (a b : F) (hab : a ≠ b)
    (hWscalar : ∀ w ∈ W, f w = a • w)
    (hUscalar : ∀ u ∈ U, f u = b • u) :
    L = W ∨ L = U := by
  have hL_ne_bot : L ≠ ⊥ := by
    rw [← Submodule.one_le_finrank_iff]
    omega
  rcases Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hL_ne_bot) with
    ⟨l, hl_ne_zero⟩
  let v : V := l
  have hvL : v ∈ L := l.2
  obtain ⟨w, u, hv, _huniq⟩ := Submodule.existsUnique_add_of_isCompl hcompl v
  have hab_sub : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba_sub : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hw_mem_L : (w : V) ∈ L := by
    have hdiff_mem : f v - b • v ∈ L :=
      L.sub_mem (hLstable hvL) (L.smul_mem b hvL)
    have hdiff_eq : f v - b • v = (a - b) • (w : V) := by
      rw [← hv, map_add, hWscalar (w : V) w.2, hUscalar (u : V) u.2]
      module
    have hscaled : (a - b) • (w : V) ∈ L := by
      simpa [hdiff_eq] using hdiff_mem
    exact (L.smul_mem_iff hab_sub).mp hscaled
  have hu_mem_L : (u : V) ∈ L := by
    have hdiff_mem : f v - a • v ∈ L :=
      L.sub_mem (hLstable hvL) (L.smul_mem a hvL)
    have hdiff_eq : f v - a • v = (b - a) • (u : V) := by
      rw [← hv, map_add, hWscalar (w : V) w.2, hUscalar (u : V) u.2]
      module
    have hscaled : (b - a) • (u : V) ∈ L := by
      simpa [hdiff_eq] using hdiff_mem
    exact (L.smul_mem_iff hba_sub).mp hscaled
  by_cases hw_zero : (w : V) = 0
  · right
    have hvU : v ∈ U := by
      rw [← hv, hw_zero, zero_add]
      exact u.2
    apply eq_of_rank_one_submodules_inf_ne_bot hLdim hUdim
    intro hbot
    have hv_inf : v ∈ L ⊓ U := ⟨hvL, hvU⟩
    have hv_zero : v = 0 := by
      have : v ∈ (⊥ : Submodule F V) := by simpa [hbot] using hv_inf
      simpa using this
    exact hl_ne_zero (Subtype.ext hv_zero)
  by_cases hu_zero : (u : V) = 0
  · left
    have hvW : v ∈ W := by
      rw [← hv, hu_zero, add_zero]
      exact w.2
    apply eq_of_rank_one_submodules_inf_ne_bot hLdim hWdim
    intro hbot
    have hv_inf : v ∈ L ⊓ W := ⟨hvL, hvW⟩
    have hv_zero : v = 0 := by
      have : v ∈ (⊥ : Submodule F V) := by simpa [hbot] using hv_inf
      simpa using this
    exact hl_ne_zero (Subtype.ext hv_zero)
  · have hLW : L = W := by
      apply eq_of_rank_one_submodules_inf_ne_bot hLdim hWdim
      intro hbot
      have hw_inf : (w : V) ∈ L ⊓ W := ⟨hw_mem_L, w.2⟩
      have hw_bot : (w : V) ∈ (⊥ : Submodule F V) := by
        simpa [hbot] using hw_inf
      exact hw_zero (by simpa using hw_bot)
    have hLU : L = U := by
      apply eq_of_rank_one_submodules_inf_ne_bot hLdim hUdim
      intro hbot
      have hu_inf : (u : V) ∈ L ⊓ U := ⟨hu_mem_L, u.2⟩
      have hu_bot : (u : V) ∈ (⊥ : Submodule F V) := by
        simpa [hbot] using hu_inf
      exact hu_zero (by simpa using hu_bot)
    have hWU : W = U := hLW.symm.trans hLU
    have hW_ne_bot : W ≠ ⊥ := by
      rw [← Submodule.one_le_finrank_iff]
      omega
    have hW_eq_bot : W = ⊥ := by
      have hWinf : W ⊓ U = W := by rw [hWU, inf_idem]
      simpa [hcompl.inf_eq_bot] using hWinf.symm
    exact False.elim (hW_ne_bot hW_eq_bot)
private noncomputable def scalarMonoidHomOfFinrankEqOne
    {F : Type*} [Field F] {G : Type*} [Monoid G]
    {M : Type*} [AddCommGroup M] [Module F M] [Module.Free F M]
    (hdim : Module.finrank F M = 1) (ρ : Representation F G M) : G →* F where
  toFun g := (LinearEquiv.smul_id_of_finrank_eq_one hdim).symm (ρ g)
  map_one' := by
    let e := LinearEquiv.smul_id_of_finrank_eq_one hdim
    apply e.injective
    ext m
    simp [e]
  map_mul' g h := by
    let e := LinearEquiv.smul_id_of_finrank_eq_one hdim
    let cg : F := e.symm (ρ g)
    let ch : F := e.symm (ρ h)
    have hg_apply : ∀ m : M, ρ g m = cg • m := by
      intro m
      have hg_eq : e cg = ρ g := by simp [cg]
      simpa [e] using congrArg (fun u : Module.End F M => u m) hg_eq.symm
    have hh_apply : ∀ m : M, ρ h m = ch • m := by
      intro m
      have hh_eq : e ch = ρ h := by simp [ch]
      simpa [e] using congrArg (fun u : Module.End F M => u m) hh_eq.symm
    apply e.injective
    change e (e.symm (ρ (g * h))) = e (cg * ch)
    rw [e.apply_symm_apply]
    ext m
    change ρ (g * h) m = (cg * ch) • m
    rw [map_mul]
    change ρ g (ρ h m) = (cg * ch) • m
    rw [hh_apply, hg_apply]
    exact (mul_smul cg ch m).symm
private theorem scalarMonoidHomOfFinrankEqOne_apply_smul
    {F : Type*} [Field F] {G : Type*} [Monoid G]
    {M : Type*} [AddCommGroup M] [Module F M] [Module.Free F M]
    (hdim : Module.finrank F M = 1) (ρ : Representation F G M) (g : G) (m : M) :
    ρ g m = (scalarMonoidHomOfFinrankEqOne hdim ρ g : F) • m := by
  let e := LinearEquiv.smul_id_of_finrank_eq_one hdim
  change ρ g m = e (e.symm (ρ g)) m
  rw [e.apply_symm_apply]
noncomputable def scalarCharacterOfFinrankEqOne
    {F : Type*} [Field F] {G : Type*} [Group G]
    {M : Type*} [AddCommGroup M] [Module F M] [Module.Free F M]
    (hdim : Module.finrank F M = 1) (ρ : Representation F G M) : G →* Fˣ :=
  let ψ := scalarMonoidHomOfFinrankEqOne hdim ρ
  { toFun := fun g =>
      { val := ψ g
        inv := ψ g⁻¹
        val_inv := by
          have h := map_mul ψ g g⁻¹
          simpa using h.symm
        inv_val := by
          have h := map_mul ψ g⁻¹ g
          simpa using h.symm }
    map_one' := by
      ext
      simp [ψ]
    map_mul' := by
      intro g h
      ext
      exact map_mul ψ g h }
theorem scalarCharacterOfFinrankEqOne_apply_smul
    {F : Type*} [Field F] {G : Type*} [Group G]
    {M : Type*} [AddCommGroup M] [Module F M] [Module.Free F M]
    (hdim : Module.finrank F M = 1) (ρ : Representation F G M) (g : G) (m : M) :
    ρ g m = (scalarCharacterOfFinrankEqOne hdim ρ g : F) • m :=
  scalarMonoidHomOfFinrankEqOne_apply_smul hdim ρ g m
theorem det_eq_scalar_of_finrank_eq_one
    {F : Type*} [Field F]
    {M : Type*} [AddCommGroup M] [Module F M] [Module.Free F M]
    (hdim : Module.finrank F M = 1) (f : Module.End F M) (c : F)
    (hf : ∀ m : M, f m = c • m) :
    LinearMap.det f = c := by
  have hf_eq : f = c • (LinearMap.id : Module.End F M) := by
    ext m
    simpa using hf m
  calc
    LinearMap.det f = LinearMap.det (c • (LinearMap.id : Module.End F M)) := by
      rw [hf_eq]
    _ = c := by
      simp [hdim]
private theorem neZero_nat_card_cast_of_forall_prime_not_char
    {F : Type*} [Field F] {K : Type*} [Group K] [Finite K]
    (hchar : ∀ q : ℕ, q.Prime → q ∣ Nat.card K → ¬ CharP F q) :
    NeZero (Nat.card K : F) := by
  rcases CharP.exists' F with hzero | hpos
  · have : CharZero F := hzero
    refine ⟨?_⟩
    intro hcast
    exact (Nat.card_pos (α := K)).ne' (Nat.cast_eq_zero.mp hcast)
  · rcases hpos with ⟨p, hp_prime, hp_char⟩
    have : CharP F p := hp_char
    refine NeZero.of_not_dvd (R := F) (p := p) (n := Nat.card K) ?_
    intro hp_dvd
    exact (hchar p hp_prime.out hp_dvd) hp_char
theorem neZero_nat_card_cast_of_subgroup_forall_prime_not_char
    {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
    (hchar : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → ¬ CharP F q)
    (K : Subgroup G) :
    NeZero (Nat.card K : F) := by
  exact neZero_nat_card_cast_of_forall_prime_not_char
    (F := F) (K := K)
    (fun q hq_prime hq_dvd =>
      hchar q hq_prime (hq_dvd.trans (Subgroup.card_subgroup_dvd_card K)))
private theorem exists_simple_submodule_of_neZero_card
    {F : Type*} [Field F]
    {K : Type*} [Group K] [Finite K]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V] [Nontrivial V]
    [NeZero (Nat.card K : F)]
    (σ : Representation F K V) :
    ∃ N : Submodule (MonoidAlgebra F K) σ.asModule,
      IsSimpleModule (MonoidAlgebra F K) N := by
  let : AddCommGroup σ.asModule := Representation.instAddCommGroupAsModule σ
  let : Module F σ.asModule := Representation.instModuleAsModule σ
  let : Module (MonoidAlgebra F K) σ.asModule :=
    Representation.instModuleMonoidAlgebraAsModule σ
  let : IsScalarTower F (MonoidAlgebra F K) σ.asModule := inferInstance
  have hnontriv : Nontrivial σ.asModule := by
    change Nontrivial V
    infer_instance
  have hsemi :
      @IsSemisimpleModule (MonoidAlgebra F K) inferInstance σ.asModule
        (Representation.instAddCommGroupAsModule σ)
        (Representation.instModuleMonoidAlgebraAsModule σ) := by
    infer_instance
  exact @IsSemisimpleModule.exists_simple_submodule
      (MonoidAlgebra F K) inferInstance σ.asModule
      (Representation.instAddCommGroupAsModule σ)
      (Representation.instModuleMonoidAlgebraAsModule σ) hsemi hnontriv
open scoped IsMulCommutative in
private theorem finrank_eq_one_of_simple_submodule_of_commutative_group
    {F : Type*} [Field F] [IsAlgClosed F] {K : Type*} [Group K]
    (hKcomm : Std.Commutative (· * · : K → K → K))
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (σ : Representation F K V)
    (N : Submodule (MonoidAlgebra F K) σ.asModule)
    (hNsimple : IsSimpleModule (MonoidAlgebra F K) N) :
    Module.finrank F (Subrepresentation.ofSubmodule' N).toSubmodule = 1 := by
  have : IsSimpleModule (MonoidAlgebra F K) N := hNsimple
  let : Module F N :=
    @Submodule.module' F (MonoidAlgebra F K) σ.asModule
      inferInstance inferInstance
      (Representation.instModuleMonoidAlgebraAsModule σ)
      N inferInstance inferInstance (Representation.instModuleAsModule σ) inferInstance
  let : IsScalarTower F (MonoidAlgebra F K) N :=
    @Submodule.isScalarTower F (MonoidAlgebra F K) σ.asModule
      inferInstance inferInstance (Representation.instModuleMonoidAlgebraAsModule σ)
      N inferInstance inferInstance inferInstance
  have hfiniteN : Module.Finite F N := by
    let NF : Submodule F σ.asModule :=
      @Submodule.restrictScalars F (MonoidAlgebra F K) σ.asModule
        inferInstance inferInstance inferInstance
        (Representation.instModuleAsModule σ)
        (Representation.instModuleMonoidAlgebraAsModule σ)
        inferInstance inferInstance N
    have hfiniteAs : Module.Finite F σ.asModule := .equiv σ.asModuleEquiv.symm
    have hfiniteTop : Module.Finite F (⊤ : Submodule F σ.asModule) :=
      @Module.Finite.top F σ.asModule inferInstance inferInstance
        (Representation.instModuleAsModule σ) hfiniteAs
    have hfiniteNF : Module.Finite F NF :=
      @Submodule.finiteDimensional_of_le F σ.asModule
        inferInstance inferInstance (Representation.instModuleAsModule σ)
        NF ⊤ hfiniteTop le_top
    exact hfiniteNF.equiv
      ((Submodule.restrictScalarsEquiv F (MonoidAlgebra F K) σ.asModule N).restrictScalars F)
  have : IsMulCommutative K := ⟨hKcomm⟩
  have : IsMulCommutative (MonoidAlgebra F K) := inferInstance
  have hNdim : Module.finrank F N = 1 :=
    @IsSimpleModule.finrank_eq_one_of_isMulCommutative
      (MonoidAlgebra F K) N F
      inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance
      inferInstance inferInstance hfiniteN inferInstance inferInstance
  let W : Subrepresentation σ := Subrepresentation.ofSubmodule' N
  change Module.finrank F W.toSubmodule = 1
  let eW : W.toSubmodule ≃ₗ[F] N :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eW.finrank_eq]
  exact hNdim
private theorem exists_rank_one_complement_subrepresentations_of_commutative_of_neZero_card
    {F : Type*} [Field F] [IsAlgClosed F]
    {K : Type*} [Group K] [Finite K]
    (hKcomm : Std.Commutative (· * · : K → K → K))
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V] [Nontrivial V]
    [NeZero (Nat.card K : F)]
    (σ : Representation F K V) (hdim : Module.finrank F V = 2) :
    ∃ W U : Subrepresentation σ,
      W ≠ ⊥ ∧ IsCompl W.toSubmodule U.toSubmodule ∧
        Module.finrank F W.toSubmodule = 1 ∧
        Module.finrank F (V ⧸ W.toSubmodule) = 1 := by
  let : AddCommGroup σ.asModule := Representation.instAddCommGroupAsModule σ
  let : Module F σ.asModule := Representation.instModuleAsModule σ
  let : Module (MonoidAlgebra F K) σ.asModule :=
    Representation.instModuleMonoidAlgebraAsModule σ
  let : IsScalarTower F (MonoidAlgebra F K) σ.asModule := inferInstance
  rcases exists_simple_submodule_of_neZero_card (K := K) σ with
    ⟨N, hNsimple⟩
  rcases (@MonoidAlgebra.Submodule.exists_isCompl F inferInstance K inferInstance
      inferInstance inferInstance σ.asModule (Representation.instAddCommGroupAsModule σ)
      (Representation.instModuleMonoidAlgebraAsModule σ) N) with
    ⟨Q, hNQ⟩
  let W : Subrepresentation σ := Subrepresentation.ofSubmodule' N
  let U : Subrepresentation σ := Subrepresentation.ofSubmodule' Q
  have hWdim :
      Module.finrank F W.toSubmodule = 1 :=
    finrank_eq_one_of_simple_submodule_of_commutative_group hKcomm σ N hNsimple
  have hsubrep_compl : IsCompl W U :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := σ)).symm.isCompl hNQ
  have hcompl : IsCompl W.toSubmodule U.toSubmodule := by
    refine IsCompl.of_eq ?_ ?_
    · have h := congrArg Subrepresentation.toSubmodule hsubrep_compl.inf_eq_bot
      rw [Subrepresentation.toSubmodule_inf] at h
      exact h
    · have h := congrArg Subrepresentation.toSubmodule hsubrep_compl.sup_eq_top
      rw [Subrepresentation.toSubmodule_sup] at h
      exact h
  have : IsSimpleModule (MonoidAlgebra F K) N := hNsimple
  have hW_ne_bot_sub : W.toSubmodule ≠ ⊥ := by
    have hN_nontrivial : Nontrivial N :=
      IsSimpleModule.nontrivial (MonoidAlgebra F K) N
    have hW_nontrivial : Nontrivial W.toSubmodule := by
      change Nontrivial N
      exact hN_nontrivial
    exact W.toSubmodule.nontrivial_iff_ne_bot.mp hW_nontrivial
  have hW_ne_bot : W ≠ ⊥ := by
    intro hW_bot
    exact hW_ne_bot_sub (congrArg Subrepresentation.toSubmodule hW_bot)
  have hW_ne_top_sub : W.toSubmodule ≠ ⊤ := by
    intro hW_top
    have h12 : (1 : ℕ) = 2 := by
      calc
        1 = Module.finrank F W.toSubmodule := hWdim.symm
        _ = Module.finrank F (⊤ : Submodule F V) := by rw [hW_top]
        _ = Module.finrank F V := finrank_top F V
        _ = 2 := hdim
    omega
  have hQdim :
      Module.finrank F (V ⧸ W.toSubmodule) = 1 :=
    (rank_one_subquotients_of_finrank_two W.toSubmodule hdim hW_ne_bot_sub
      hW_ne_top_sub).2
  exact ⟨W, U, hW_ne_bot, hcompl, hWdim, hQdim⟩
theorem exists_rank_one_KSubmodule_data_of_commutative_of_neZero_card
    {F : Type*} [Field F] [IsAlgClosed F]
    {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) (hdim : Module.finrank F V = 2)
    (K : Subgroup G) [NeZero (Nat.card K : F)]
    (hKcomm : Std.Commutative (· * · : K → K → K)) :
    ∃ W : Subrepresentation (ρ.comp K.subtype),
    ∃ U : Subrepresentation (ρ.comp K.subtype),
      Nonempty (Module.Free F W.toSubmodule) ∧
      Nonempty (Module.Free F U.toSubmodule) ∧
      Nonempty (Module.Finite F W.toSubmodule) ∧
      Nonempty (Module.Finite F U.toSubmodule) ∧
      Nonempty (Module.Free F (V ⧸ W.toSubmodule)) ∧
      Nonempty (Module.Free F (V ⧸ U.toSubmodule)) ∧
      IsCompl W.toSubmodule U.toSubmodule ∧
      Module.finrank F W.toSubmodule = 1 ∧
      Module.finrank F U.toSubmodule = 1 ∧
      Module.finrank F (V ⧸ W.toSubmodule) = 1 ∧
      Module.finrank F (V ⧸ U.toSubmodule) = 1 := by
  have hVpos : 0 < Module.finrank F V := by
    rw [hdim]
    norm_num
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (M := V) hVpos
  rcases exists_rank_one_complement_subrepresentations_of_commutative_of_neZero_card
      (F := F) (K := K) hKcomm (ρ.comp K.subtype) hdim with
    ⟨W, U, _hW_ne_bot, hcompl, hdimW, hdimQW⟩
  rcases complement_rank_one_right_subquotients_of_finrank_two
      W.toSubmodule U.toSubmodule hdim hcompl hdimW with
    ⟨hdimU, hdimQU⟩
  exact ⟨W, U, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩,
    ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, hcompl, hdimW,
    hdimU, hdimQW, hdimQU⟩
def conjugateSubrepresentationOfNormal
    {F : Type*} [Field F] {G : Type*} [Group G]
    (K : Subgroup G) (hKnormal : K.Normal)
    {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V)
    (W : Subrepresentation (ρ.comp K.subtype)) (g : G) :
    Subrepresentation (ρ.comp K.subtype) where
  toSubmodule := W.toSubmodule.map (ρ g)
  apply_mem_toSubmodule k {v} hv := by
    rcases Submodule.mem_map.mp hv with ⟨w, hw, rfl⟩
    let kg : K := ⟨g⁻¹ * (k : G) * g, hKnormal.conj_mem' (k : G) k.2 g⟩
    refine Submodule.mem_map.mpr ⟨ρ (kg : G) w, W.apply_mem_toSubmodule kg hw, ?_⟩
    have hmul : g * (kg : G) = (k : G) * g := by
      dsimp [kg]
      group
    calc
      ρ g (ρ (kg : G) w) = ρ (g * (kg : G)) w := by
        simp [← Module.End.mul_apply, ← map_mul]
      _ = ρ ((k : G) * g) w := by rw [hmul]
      _ = ρ (k : G) (ρ g w) := by
        simp [← Module.End.mul_apply, ← map_mul]
private theorem finrank_conjugateSubrepresentationOfNormal
    {F : Type*} [Field F] {G : Type*} [Group G]
    (K : Subgroup G) (hKnormal : K.Normal)
    {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V)
    (W : Subrepresentation (ρ.comp K.subtype)) (g : G) :
    Module.finrank F (conjugateSubrepresentationOfNormal K hKnormal ρ W g).toSubmodule =
      Module.finrank F W.toSubmodule := by
  let e : V ≃ₗ[F] V := LinearEquiv.ofBijective (ρ g) (ρ.apply_bijective g)
  have hcoe : (e : V →ₗ[F] V) = ρ g := LinearMap.ext fun x => by simp [e]
  have h := LinearEquiv.finrank_map_eq e W.toSubmodule
  rw [hcoe] at h
  exact h
theorem isCompl_conjugateSubrepresentationOfNormal
    {F : Type*} [Field F] {G : Type*} [Group G]
    (K : Subgroup G) (hKnormal : K.Normal)
    {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V)
    (W U : Subrepresentation (ρ.comp K.subtype)) (g : G)
    (hcompl : IsCompl W.toSubmodule U.toSubmodule) :
    IsCompl
      (conjugateSubrepresentationOfNormal K hKnormal ρ W g).toSubmodule
      (conjugateSubrepresentationOfNormal K hKnormal ρ U g).toSubmodule := by
  have hinj : Function.Injective (ρ g) := (ρ.apply_bijective g).1
  have hsurj : Function.Surjective (ρ g) := (ρ.apply_bijective g).2
  refine IsCompl.of_eq ?_ ?_
  · change W.toSubmodule.map (ρ g) ⊓ U.toSubmodule.map (ρ g) =
      (⊥ : Submodule F V)
    rw [← Submodule.map_inf (ρ g) hinj, hcompl.inf_eq_bot, Submodule.map_bot]
  · change W.toSubmodule.map (ρ g) ⊔ U.toSubmodule.map (ρ g) =
      (⊤ : Submodule F V)
    rw [← (Submodule.map_sup (p := W.toSubmodule) (p' := U.toSubmodule) (f := ρ g)),
      hcompl.sup_eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hsurj
theorem conjugateSubrepresentation_eq_left_or_right_of_rank_one_unique
    {F : Type*} [Field F] {G : Type*} [Group G]
    (K : Subgroup G) (hKnormal : K.Normal)
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V)
    (W U : Subrepresentation (ρ.comp K.subtype))
    (hWdim : Module.finrank F W.toSubmodule = 1)
    (hunique : ∀ L : Subrepresentation (ρ.comp K.subtype),
      Module.finrank F L.toSubmodule = 1 → L = W ∨ L = U)
    (g : G) :
    conjugateSubrepresentationOfNormal K hKnormal ρ W g = W ∨
      conjugateSubrepresentationOfNormal K hKnormal ρ W g = U := by
  apply hunique
  exact (finrank_conjugateSubrepresentationOfNormal K hKnormal ρ W g).trans hWdim
theorem le_comap_of_conjugateSubrepresentation_eq
    {F : Type*} [Field F] {G : Type*} [Group G]
    (K : Subgroup G) (hKnormal : K.Normal)
    {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V)
    (W T : Subrepresentation (ρ.comp K.subtype)) {g : G}
    (hconj : conjugateSubrepresentationOfNormal K hKnormal ρ W g = T) :
    W.toSubmodule ≤ T.toSubmodule.comap (ρ g) := by
  intro w hw
  have hmem :
      ρ g w ∈ (conjugateSubrepresentationOfNormal K hKnormal ρ W g).toSubmodule :=
    Submodule.mem_map.mpr ⟨w, hw, rfl⟩
  have hsub :=
    congrArg Subrepresentation.toSubmodule hconj
  simpa [hsub] using hmem
def fixedOnSubmoduleAndQuotientSubgroup
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (W : Submodule F V) (ρ : Representation F G V) : Subgroup G where
  carrier := {g | (∀ w ∈ W, ρ g w = w) ∧ (∀ v, ρ g v - v ∈ W)}
  one_mem' := by
    constructor
    · intro w _hw
      simp
    · intro v
      simp
  mul_mem' := by
    intro a b ha hb
    constructor
    · intro w hw
      simpa [map_mul, hb.1 w hw] using ha.1 w hw
    · intro v
      have haW : ρ a (ρ b v) - ρ b v ∈ W := ha.2 (ρ b v)
      have hbW : ρ b v - v ∈ W := hb.2 v
      have hsum : (ρ a (ρ b v) - ρ b v) + (ρ b v - v) ∈ W := W.add_mem haW hbW
      have htarget :
          ρ (a * b) v - v = (ρ a (ρ b v) - ρ b v) + (ρ b v - v) := by
        rw [map_mul]
        change ρ a (ρ b v) - v = (ρ a (ρ b v) - ρ b v) + (ρ b v - v)
        abel
      rwa [htarget]
  inv_mem' := by
    intro a ha
    constructor
    · intro w hw
      have hdiff : w - ρ a⁻¹ w ∈ W := by
        simpa [map_mul] using ha.2 (ρ a⁻¹ w)
      have hinvW : ρ a⁻¹ w ∈ W := by
        have htmp : w - (w - ρ a⁻¹ w) ∈ W := W.sub_mem hw hdiff
        convert htmp using 1
        abel
      have hleft : ρ a (ρ a⁻¹ w) = w := by
        calc
          ρ a (ρ a⁻¹ w) = ((ρ a) * (ρ a⁻¹)) w := rfl
          _ = ρ (a * a⁻¹) w := by rw [map_mul]
          _ = w := by simp
      have hfix := ha.1 (ρ a⁻¹ w) hinvW
      rw [hleft] at hfix
      exact hfix.symm
    · intro v
      have hdiff : v - ρ a⁻¹ v ∈ W := by
        simpa [map_mul] using ha.2 (ρ a⁻¹ v)
      simpa [sub_eq_add_neg, add_comm] using W.neg_mem hdiff
end OddOrder.BG.Ch1.S02
end
section
namespace OddOrder.BG.Ch1.S02
open scoped Pointwise
open OddOrder.RepresentationTheory (baseChangeRepresentation 
  baseChangeRepresentation_faithful)
private theorem mem_fixedOnSubmoduleAndQuotientSubgroup
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    {W : Submodule F V} {ρ : Representation F G V} {g : G} :
    g ∈ fixedOnSubmoduleAndQuotientSubgroup W ρ ↔
      (∀ w ∈ W, ρ g w = w) ∧ (∀ v, ρ g v - v ∈ W) :=
  Iff.rfl
private theorem commutator_le_ker_of_units_character
    {F : Type*} [Field F] {G : Type*} [Group G] (φ : G →* Fˣ) :
    commutator G ≤ φ.ker := by
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro x _hx y _hy
  rw [MonoidHom.mem_ker, map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm (φ x) (φ y))
def representationToGeneralLinearGroup
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) : G →* LinearMap.GeneralLinearGroup F V where
  toFun g :=
    { val := ρ g
      inv := ρ g⁻¹
      val_inv := by
        rw [← map_mul, mul_inv_cancel, map_one]
      inv_val := by
        rw [← map_mul, inv_mul_cancel, map_one] }
  map_one' := by
    apply Units.ext
    ext v
    simp
  map_mul' g h := by
    apply Units.ext
    ext v
    simp [map_mul]
noncomputable def determinantCharacterOfRepresentation
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) : G →* Fˣ :=
  (LinearEquiv.det : (V ≃ₗ[F] V) →* Fˣ).comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv F V).toMonoidHom.comp
      (representationToGeneralLinearGroup ρ))
noncomputable def determinantKernelSubgroup
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) : Subgroup G :=
  (determinantCharacterOfRepresentation ρ).ker
theorem mem_determinantKernelSubgroup
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    {ρ : Representation F G V} {g : G} :
    g ∈ determinantKernelSubgroup ρ ↔
      determinantCharacterOfRepresentation ρ g = 1 :=
  Iff.rfl
theorem determinantKernelSubgroup_normal
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) :
    (determinantKernelSubgroup ρ).Normal := by
  dsimp [determinantKernelSubgroup]
  infer_instance
private theorem determinantCharacter_eq_scalarCharacter_mul_quotient
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (W : Submodule F V) [Module.Free F W] [Module.Free F (V ⧸ W)]
    (ρ : Representation F G V) (hW : ∀ g : G, W ≤ W.comap (ρ g))
    (hdimW : Module.finrank F W = 1) (hdimQ : Module.finrank F (V ⧸ W) = 1)
    (g : G) :
    determinantCharacterOfRepresentation ρ g =
      scalarCharacterOfFinrankEqOne hdimW (ρ.subrepresentation W hW) g *
        scalarCharacterOfFinrankEqOne hdimQ (ρ.quotient W hW) g := by
  ext
  have hdet :
      LinearMap.det (ρ g) =
        LinearMap.det ((ρ g).restrict (hW g)) *
          LinearMap.det (W.mapQ W (ρ g) (hW g)) :=
    LinearMap.det_eq_det_mul_det W (ρ g) (hW g)
  have hdetW :
      LinearMap.det ((ρ g).restrict (hW g)) =
        (scalarCharacterOfFinrankEqOne hdimW (ρ.subrepresentation W hW) g : F) := by
    apply det_eq_scalar_of_finrank_eq_one hdimW
    intro w
    simpa [Representation.subrepresentation] using
      scalarCharacterOfFinrankEqOne_apply_smul hdimW
        (ρ.subrepresentation W hW) g w
  have hdetQ :
      LinearMap.det (W.mapQ W (ρ g) (hW g)) =
        (scalarCharacterOfFinrankEqOne hdimQ (ρ.quotient W hW) g : F) := by
    apply det_eq_scalar_of_finrank_eq_one hdimQ
    intro v
    simpa [Representation.quotient] using
      scalarCharacterOfFinrankEqOne_apply_smul hdimQ (ρ.quotient W hW) g v
  calc
    (determinantCharacterOfRepresentation ρ g : F) = LinearMap.det (ρ g) := by
      simp [determinantCharacterOfRepresentation, representationToGeneralLinearGroup]
    _ = LinearMap.det ((ρ g).restrict (hW g)) *
        LinearMap.det (W.mapQ W (ρ g) (hW g)) := hdet
    _ = (scalarCharacterOfFinrankEqOne hdimW (ρ.subrepresentation W hW) g : F) *
        (scalarCharacterOfFinrankEqOne hdimQ (ρ.quotient W hW) g : F) := by
      rw [hdetW, hdetQ]
private theorem scalarCharacters_mul_eq_one_of_mem_determinantKernel
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (W : Submodule F V) [Module.Free F W] [Module.Free F (V ⧸ W)]
    (ρ : Representation F G V) (hW : ∀ g : G, W ≤ W.comap (ρ g))
    (hdimW : Module.finrank F W = 1) (hdimQ : Module.finrank F (V ⧸ W) = 1)
    {g : G} (hg : g ∈ determinantKernelSubgroup ρ) :
    scalarCharacterOfFinrankEqOne hdimW (ρ.subrepresentation W hW) g *
        scalarCharacterOfFinrankEqOne hdimQ (ρ.quotient W hW) g = 1 := by
  have hdet :=
    determinantCharacter_eq_scalarCharacter_mul_quotient W ρ hW hdimW hdimQ g
  have hgdet : determinantCharacterOfRepresentation ρ g = 1 :=
    mem_determinantKernelSubgroup.mp hg
  simpa [hdet] using hgdet
private theorem scalarCharacter_quotient_eq_complement_of_isCompl
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (W U : Submodule F V) [Module.Free F U] [Module.Finite F U]
    [Module.Free F (V ⧸ W)]
    (ρ : Representation F G V)
    (hcompl : IsCompl W U)
    (hW : ∀ g : G, W ≤ W.comap (ρ g))
    (hU : ∀ g : G, U ≤ U.comap (ρ g))
    (hdimU : Module.finrank F U = 1) (hdimQ : Module.finrank F (V ⧸ W) = 1)
    (g : G) :
    scalarCharacterOfFinrankEqOne hdimQ (ρ.quotient W hW) g =
      scalarCharacterOfFinrankEqOne hdimU (ρ.subrepresentation U hU) g := by
  let φQ : G →* Fˣ := scalarCharacterOfFinrankEqOne hdimQ (ρ.quotient W hW)
  let φU : G →* Fˣ := scalarCharacterOfFinrankEqOne hdimU (ρ.subrepresentation U hU)
  have hU_ne_bot : U ≠ ⊥ := by
    rw [← Submodule.one_le_finrank_iff]
    omega
  rcases Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hU_ne_bot) with
    ⟨u, hu_ne_zero⟩
  have hmk_ne_zero :
      (Submodule.Quotient.mk (u : V) : V ⧸ W) ≠ 0 := by
    intro hmk
    have huW : (u : V) ∈ W := by
      simpa [Submodule.Quotient.mk_eq_zero] using hmk
    have huInf : (u : V) ∈ W ⊓ U := ⟨huW, u.2⟩
    have huBot : (u : V) ∈ (⊥ : Submodule F V) := by
      simpa [hcompl.inf_eq_bot] using huInf
    exact hu_ne_zero (Subtype.ext (by simpa using huBot))
  have hquot :=
    scalarCharacterOfFinrankEqOne_apply_smul hdimQ (ρ.quotient W hW) g
      (Submodule.Quotient.mk (u : V) : V ⧸ W)
  change
      (Submodule.Quotient.mk (ρ g (u : V)) : V ⧸ W) =
        (φQ g : F) • (Submodule.Quotient.mk (u : V) : V ⧸ W) at hquot
  have hsub :=
    scalarCharacterOfFinrankEqOne_apply_smul hdimU (ρ.subrepresentation U hU) g u
  have hsubV : ρ g (u : V) = (φU g : F) • (u : V) :=
    congrArg Subtype.val hsub
  have hscalar :
      (φU g : F) • (Submodule.Quotient.mk (u : V) : V ⧸ W) =
        (φQ g : F) • (Submodule.Quotient.mk (u : V) : V ⧸ W) := by
    simpa [hsubV] using hquot
  ext
  have hdiff :
      ((φU g : F) - (φQ g : F)) •
          (Submodule.Quotient.mk (u : V) : V ⧸ W) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact hscalar
  have hcoeff : (φU g : F) - (φQ g : F) = 0 := by
    exact (smul_eq_zero.mp hdiff).resolve_right hmk_ne_zero
  exact (sub_eq_zero.mp hcoeff).symm
private theorem scalarCharacters_complement_mul_eq_one_of_mem_determinantKernel
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (W U : Submodule F V) [Module.Free F W] [Module.Free F U] [Module.Free F (V ⧸ W)]
    (ρ : Representation F G V)
    (hcompl : IsCompl W U)
    (hW : ∀ g : G, W ≤ W.comap (ρ g))
    (hU : ∀ g : G, U ≤ U.comap (ρ g))
    (hdimW : Module.finrank F W = 1)
    (hdimU : Module.finrank F U = 1) (hdimQ : Module.finrank F (V ⧸ W) = 1)
    {g : G} (hg : g ∈ determinantKernelSubgroup ρ) :
    scalarCharacterOfFinrankEqOne hdimW (ρ.subrepresentation W hW) g *
        scalarCharacterOfFinrankEqOne hdimU (ρ.subrepresentation U hU) g = 1 := by
  have hprod :=
    scalarCharacters_mul_eq_one_of_mem_determinantKernel W ρ hW hdimW hdimQ hg
  have hquot_eq :=
    scalarCharacter_quotient_eq_complement_of_isCompl W U ρ hcompl hW hU
      hdimU hdimQ g
  simpa [hquot_eq] using hprod
private theorem scalarCharacters_ne_of_mem_determinantKernel_of_ne_one
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (W U : Submodule F V) [Module.Free F W] [Module.Free F U]
    [Module.Finite F U] [Module.Free F (V ⧸ W)]
    (ρ : Representation F G V)
    (hfaithful : Function.Injective ρ)
    (hcompl : IsCompl W U)
    (hW : ∀ g : G, W ≤ W.comap (ρ g))
    (hU : ∀ g : G, U ≤ U.comap (ρ g))
    (hdimW : Module.finrank F W = 1)
    (hdimU : Module.finrank F U = 1) (hdimQ : Module.finrank F (V ⧸ W) = 1)
    {g : G} (hgdet : g ∈ determinantKernelSubgroup ρ)
    (hoddg : Odd (orderOf g)) (hg_ne_one : g ≠ 1) :
    scalarCharacterOfFinrankEqOne hdimW (ρ.subrepresentation W hW) g ≠
      scalarCharacterOfFinrankEqOne hdimU (ρ.subrepresentation U hU) g := by
  let φW : G →* Fˣ := scalarCharacterOfFinrankEqOne hdimW (ρ.subrepresentation W hW)
  let φU : G →* Fˣ := scalarCharacterOfFinrankEqOne hdimU (ρ.subrepresentation U hU)
  intro hsame
  have hprod :
      φW g * φU g = 1 :=
    scalarCharacters_complement_mul_eq_one_of_mem_determinantKernel
      W U ρ hcompl hW hU hdimW hdimU hdimQ hgdet
  have hsq : (φW g) ^ 2 = 1 := by
    simpa [φW, φU, pow_two, hsame] using hprod
  have hpow_order : (φW g) ^ orderOf g = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have horder_dvd_two : orderOf (φW g) ∣ 2 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact hsq
  have horder_dvd_g : orderOf (φW g) ∣ orderOf g :=
    orderOf_dvd_of_pow_eq_one hpow_order
  have hodd_scalar : Odd (orderOf (φW g)) :=
    hoddg.of_dvd_nat horder_dvd_g
  have horder_pos : 0 < orderOf (φW g) := Odd.pos hodd_scalar
  have horder_le_two : orderOf (φW g) ≤ 2 :=
    Nat.le_of_dvd (by decide) horder_dvd_two
  have horder_ne_two : orderOf (φW g) ≠ 2 := by
    intro htwo
    rw [htwo] at hodd_scalar
    exact (by norm_num : ¬ Odd (2 : ℕ)) hodd_scalar
  have horder_one : orderOf (φW g) = 1 := by omega
  have hφW_one : φW g = 1 := orderOf_eq_one_iff.mp horder_one
  have hφU_one : φU g = 1 := by
    simpa [φW, φU, hsame] using hφW_one
  have hg_one : g = 1 := by
    apply hfaithful
    ext v
    obtain ⟨w, u, hv, _huniq⟩ := Submodule.existsUnique_add_of_isCompl hcompl v
    have hw_fix : ρ g (w : V) = (w : V) := by
      have hw_scalar :=
        scalarCharacterOfFinrankEqOne_apply_smul hdimW
          (ρ.subrepresentation W hW) g w
      calc
        ρ g (w : V) = (φW g : F) • (w : V) := congrArg Subtype.val hw_scalar
        _ = (w : V) := by simp [hφW_one]
    have hu_fix : ρ g (u : V) = (u : V) := by
      have hu_scalar :=
        scalarCharacterOfFinrankEqOne_apply_smul hdimU
          (ρ.subrepresentation U hU) g u
      calc
        ρ g (u : V) = (φU g : F) • (u : V) := congrArg Subtype.val hu_scalar
        _ = (u : V) := by simp [hφU_one]
    calc
      ρ g v = ρ g ((w : V) + (u : V)) := by rw [hv]
      _ = ρ g (w : V) + ρ g (u : V) := map_add (ρ g) (w : V) (u : V)
      _ = (w : V) + (u : V) := by rw [hw_fix, hu_fix]
      _ = v := hv
      _ = (ρ 1) v := by simp
  exact hg_ne_one hg_one
private theorem rank_one_subrepresentation_eq_left_or_right_of_determinantKernel_element
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V)
    (hfaithful : Function.Injective ρ)
    (W U : Subrepresentation ρ)
    [Module.Free F W.toSubmodule] [Module.Free F U.toSubmodule]
    [Module.Finite F U.toSubmodule] [Module.Free F (V ⧸ W.toSubmodule)]
    (hcompl : IsCompl W.toSubmodule U.toSubmodule)
    (hdimW : Module.finrank F W.toSubmodule = 1)
    (hdimU : Module.finrank F U.toSubmodule = 1)
    (hdimQ : Module.finrank F (V ⧸ W.toSubmodule) = 1)
    {x : G} (hxdet : x ∈ determinantKernelSubgroup ρ)
    (hoddx : Odd (orderOf x)) (hx_ne_one : x ≠ 1) :
    ∀ L : Subrepresentation ρ,
      Module.finrank F L.toSubmodule = 1 → L = W ∨ L = U := by
  have hW : ∀ g : G, W.toSubmodule ≤ W.toSubmodule.comap (ρ g) := by
    intro g v hv
    exact W.apply_mem_toSubmodule g hv
  have hU : ∀ g : G, U.toSubmodule ≤ U.toSubmodule.comap (ρ g) := by
    intro g v hv
    exact U.apply_mem_toSubmodule g hv
  let φW : G →* Fˣ :=
    scalarCharacterOfFinrankEqOne hdimW (ρ.subrepresentation W.toSubmodule hW)
  let φU : G →* Fˣ :=
    scalarCharacterOfFinrankEqOne hdimU (ρ.subrepresentation U.toSubmodule hU)
  have hdistinct_units : φW x ≠ φU x :=
    scalarCharacters_ne_of_mem_determinantKernel_of_ne_one
      W.toSubmodule U.toSubmodule ρ hfaithful hcompl hW hU hdimW hdimU hdimQ
      hxdet hoddx hx_ne_one
  have hdistinct : (φW x : F) ≠ (φU x : F) := by
    intro hval
    exact hdistinct_units (Units.ext hval)
  intro L hLdim
  have hLstable : L.toSubmodule ≤ L.toSubmodule.comap (ρ x) := by
    intro v hv
    exact L.apply_mem_toSubmodule x hv
  have hWscalar : ∀ w ∈ W.toSubmodule, ρ x w = (φW x : F) • w := by
    intro w hw
    have hw_scalar :=
      scalarCharacterOfFinrankEqOne_apply_smul hdimW
        (ρ.subrepresentation W.toSubmodule hW) x ⟨w, hw⟩
    exact congrArg Subtype.val hw_scalar
  have hUscalar : ∀ u ∈ U.toSubmodule, ρ x u = (φU x : F) • u := by
    intro u hu
    have hu_scalar :=
      scalarCharacterOfFinrankEqOne_apply_smul hdimU
        (ρ.subrepresentation U.toSubmodule hU) x ⟨u, hu⟩
    exact congrArg Subtype.val hu_scalar
  rcases rank_one_invariant_submodule_eq_left_or_right_of_distinct_scalars
      W.toSubmodule U.toSubmodule L.toSubmodule (ρ x)
      hcompl hdimW hdimU hLdim hLstable (φW x : F) (φU x : F)
      hdistinct hWscalar hUscalar with hLW | hLU
  · left
    exact Subrepresentation.toSubmodule_injective hLW
  · right
    exact Subrepresentation.toSubmodule_injective hLU
private theorem rank_one_subrepresentation_eq_left_or_right_of_determinantKernel_subgroup
    {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hodd : Odd (Nat.card G))
    (K : Subgroup G) (hKle : K ≤ determinantKernelSubgroup ρ)
    (W U : Subrepresentation (ρ.comp K.subtype))
    [Module.Free F W.toSubmodule] [Module.Free F U.toSubmodule]
    [Module.Finite F U.toSubmodule] [Module.Free F (V ⧸ W.toSubmodule)]
    (hcompl : IsCompl W.toSubmodule U.toSubmodule)
    (hdimW : Module.finrank F W.toSubmodule = 1)
    (hdimU : Module.finrank F U.toSubmodule = 1)
    (hdimQ : Module.finrank F (V ⧸ W.toSubmodule) = 1)
    {x : K} (hx_ne_one : x ≠ 1) :
    ∀ L : Subrepresentation (ρ.comp K.subtype),
      Module.finrank F L.toSubmodule = 1 → L = W ∨ L = U := by
  have hρK_faithful : Function.Injective (ρ.comp K.subtype) := by
    intro a b hab
    apply Subtype.ext
    exact hfaithful (by simpa using hab)
  have hxdet : x ∈ determinantKernelSubgroup (ρ.comp K.subtype) := by
    have hxdetG : (x : G) ∈ determinantKernelSubgroup ρ := hKle x.2
    rw [mem_determinantKernelSubgroup] at hxdetG ⊢
    simpa [determinantCharacterOfRepresentation, representationToGeneralLinearGroup] using hxdetG
  have hoddxG : Odd (orderOf (x : G)) :=
    hodd.of_dvd_nat (orderOf_dvd_natCard (x : G))
  have hoddx : Odd (orderOf x) := by
    simpa [Subgroup.orderOf_coe x] using hoddxG
  exact rank_one_subrepresentation_eq_left_or_right_of_determinantKernel_element
    (ρ.comp K.subtype) hρK_faithful W U hcompl hdimW hdimU hdimQ
    hxdet hoddx hx_ne_one
private theorem conjugateSubrepresentation_eq_left_or_right_of_determinantKernel_subgroup
    {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hodd : Odd (Nat.card G))
    (K : Subgroup G) (hKnormal : K.Normal) (hKle : K ≤ determinantKernelSubgroup ρ)
    (W U : Subrepresentation (ρ.comp K.subtype))
    [Module.Free F W.toSubmodule] [Module.Free F U.toSubmodule]
    [Module.Finite F U.toSubmodule] [Module.Free F (V ⧸ W.toSubmodule)]
    (hcompl : IsCompl W.toSubmodule U.toSubmodule)
    (hdimW : Module.finrank F W.toSubmodule = 1)
    (hdimU : Module.finrank F U.toSubmodule = 1)
    (hdimQ : Module.finrank F (V ⧸ W.toSubmodule) = 1)
    {x : K} (hx_ne_one : x ≠ 1) (g : G) :
    conjugateSubrepresentationOfNormal K hKnormal ρ W g = W ∨
      conjugateSubrepresentationOfNormal K hKnormal ρ W g = U := by
  exact conjugateSubrepresentation_eq_left_or_right_of_rank_one_unique
    K hKnormal ρ W U hdimW
    (rank_one_subrepresentation_eq_left_or_right_of_determinantKernel_subgroup
      ρ hfaithful hodd K hKle W U hcompl hdimW hdimU hdimQ hx_ne_one)
    g
private theorem conjugateSubrepresentations_stay_or_swap_of_determinantKernel_subgroup
    {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hodd : Odd (Nat.card G))
    (K : Subgroup G) (hKnormal : K.Normal) (hKle : K ≤ determinantKernelSubgroup ρ)
    (W U : Subrepresentation (ρ.comp K.subtype))
    [Module.Free F W.toSubmodule] [Module.Free F U.toSubmodule]
    [Module.Finite F W.toSubmodule] [Module.Finite F U.toSubmodule]
    [Module.Free F (V ⧸ W.toSubmodule)] [Module.Free F (V ⧸ U.toSubmodule)]
    (hcompl : IsCompl W.toSubmodule U.toSubmodule)
    (hdimW : Module.finrank F W.toSubmodule = 1)
    (hdimU : Module.finrank F U.toSubmodule = 1)
    (hdimQW : Module.finrank F (V ⧸ W.toSubmodule) = 1)
    (hdimQU : Module.finrank F (V ⧸ U.toSubmodule) = 1)
    {x : K} (hx_ne_one : x ≠ 1) (g : G) :
    (conjugateSubrepresentationOfNormal K hKnormal ρ W g = W ∧
      conjugateSubrepresentationOfNormal K hKnormal ρ U g = U) ∨
    (conjugateSubrepresentationOfNormal K hKnormal ρ W g = U ∧
      conjugateSubrepresentationOfNormal K hKnormal ρ U g = W) := by
  have hW_ne_bot : W.toSubmodule ≠ ⊥ := by
    rw [← Submodule.one_le_finrank_iff]
    omega
  have hU_ne_bot : U.toSubmodule ≠ ⊥ := by
    rw [← Submodule.one_le_finrank_iff]
    omega
  have hcomplg :
      IsCompl
        (conjugateSubrepresentationOfNormal K hKnormal ρ W g).toSubmodule
        (conjugateSubrepresentationOfNormal K hKnormal ρ U g).toSubmodule :=
    isCompl_conjugateSubrepresentationOfNormal K hKnormal ρ W U g hcompl
  rcases conjugateSubrepresentation_eq_left_or_right_of_determinantKernel_subgroup
      ρ hfaithful hodd K hKnormal hKle W U hcompl hdimW hdimU hdimQW
      hx_ne_one g with hWW | hWU
  · rcases conjugateSubrepresentation_eq_left_or_right_of_determinantKernel_subgroup
        ρ hfaithful hodd K hKnormal hKle U W hcompl.symm hdimU hdimW hdimQU
        hx_ne_one g with hUU | hUW
    · exact Or.inl ⟨hWW, hUU⟩
    · exfalso
      have hW_bot : W.toSubmodule = ⊥ := by
        have hleft := congrArg Subrepresentation.toSubmodule hWW
        have hright := congrArg Subrepresentation.toSubmodule hUW
        simpa [hleft, hright] using hcomplg.inf_eq_bot
      exact hW_ne_bot hW_bot
  · rcases conjugateSubrepresentation_eq_left_or_right_of_determinantKernel_subgroup
        ρ hfaithful hodd K hKnormal hKle U W hcompl.symm hdimU hdimW hdimQU
        hx_ne_one g with hUU | hUW
    · exfalso
      have hU_bot : U.toSubmodule = ⊥ := by
        have hleft := congrArg Subrepresentation.toSubmodule hWU
        have hright := congrArg Subrepresentation.toSubmodule hUU
        simpa [hleft, hright] using hcomplg.inf_eq_bot
      exact hU_ne_bot hU_bot
    · exact Or.inr ⟨hWU, hUW⟩
private theorem both_lines_le_comap_stay_or_swap_of_determinantKernel_subgroup
    {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hodd : Odd (Nat.card G))
    (K : Subgroup G) (hKnormal : K.Normal) (hKle : K ≤ determinantKernelSubgroup ρ)
    (W U : Subrepresentation (ρ.comp K.subtype))
    [Module.Free F W.toSubmodule] [Module.Free F U.toSubmodule]
    [Module.Finite F W.toSubmodule] [Module.Finite F U.toSubmodule]
    [Module.Free F (V ⧸ W.toSubmodule)] [Module.Free F (V ⧸ U.toSubmodule)]
    (hcompl : IsCompl W.toSubmodule U.toSubmodule)
    (hdimW : Module.finrank F W.toSubmodule = 1)
    (hdimU : Module.finrank F U.toSubmodule = 1)
    (hdimQW : Module.finrank F (V ⧸ W.toSubmodule) = 1)
    (hdimQU : Module.finrank F (V ⧸ U.toSubmodule) = 1)
    {x : K} (hx_ne_one : x ≠ 1) (g : G) :
    (W.toSubmodule ≤ W.toSubmodule.comap (ρ g) ∧
      U.toSubmodule ≤ U.toSubmodule.comap (ρ g)) ∨
    (W.toSubmodule ≤ U.toSubmodule.comap (ρ g) ∧
      U.toSubmodule ≤ W.toSubmodule.comap (ρ g)) := by
  rcases conjugateSubrepresentations_stay_or_swap_of_determinantKernel_subgroup
      ρ hfaithful hodd K hKnormal hKle W U hcompl hdimW hdimU hdimQW hdimQU
      hx_ne_one g with hstay | hswap
  · exact Or.inl
      ⟨le_comap_of_conjugateSubrepresentation_eq K hKnormal ρ W W hstay.1,
        le_comap_of_conjugateSubrepresentation_eq K hKnormal ρ U U hstay.2⟩
  · exact Or.inr
      ⟨le_comap_of_conjugateSubrepresentation_eq K hKnormal ρ W U hswap.1,
        le_comap_of_conjugateSubrepresentation_eq K hKnormal ρ U W hswap.2⟩
private theorem commutative_of_injective_units_character
    {F : Type*} [Field F] {G : Type*} [Group G] (φ : G →* Fˣ)
    (hφ : Function.Injective φ) :
    Std.Commutative (· * · : G → G → G) := by
  constructor
  intro x y
  apply hφ
  calc
    φ (x * y) = φ x * φ y := map_mul φ x y
    _ = φ y * φ x := by rw [mul_comm]
    _ = φ (y * x) := (map_mul φ y x).symm
private theorem determinantCharacter_injective_of_kernel_eq_bot
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (hker : determinantKernelSubgroup ρ = ⊥) :
    Function.Injective (determinantCharacterOfRepresentation ρ) :=
  (MonoidHom.ker_eq_bot_iff _).mp (by
    simpa [determinantKernelSubgroup] using hker)
theorem commutative_of_determinantKernel_eq_bot
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (hker : determinantKernelSubgroup ρ = ⊥) :
    Std.Commutative (· * · : G → G → G) :=
  commutative_of_injective_units_character (determinantCharacterOfRepresentation ρ)
    (determinantCharacter_injective_of_kernel_eq_bot ρ hker)
private theorem commutator_le_fixedOnSubmoduleAndQuotientSubgroup_of_rank_one_subquotients
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (W : Submodule F V) [Module.Free F W] [Module.Free F (V ⧸ W)]
    (ρ : Representation F G V) (hW : ∀ g : G, W ≤ W.comap (ρ g))
    (hdimW : Module.finrank F W = 1) (hdimQ : Module.finrank F (V ⧸ W) = 1) :
    commutator G ≤ fixedOnSubmoduleAndQuotientSubgroup W ρ := by
  let φW : G →* Fˣ :=
    scalarCharacterOfFinrankEqOne hdimW (ρ.subrepresentation W hW)
  let φQ : G →* Fˣ :=
    scalarCharacterOfFinrankEqOne hdimQ (ρ.quotient W hW)
  have hkerW : commutator G ≤ φW.ker :=
    commutator_le_ker_of_units_character φW
  have hkerQ : commutator G ≤ φQ.ker :=
    commutator_le_ker_of_units_character φQ
  intro g hg
  rw [mem_fixedOnSubmoduleAndQuotientSubgroup]
  constructor
  · intro w hw
    have hφW : φW g = 1 := MonoidHom.mem_ker.mp (hkerW hg)
    have hsub :=
      scalarCharacterOfFinrankEqOne_apply_smul hdimW
        (ρ.subrepresentation W hW) g ⟨w, hw⟩
    calc
      ρ g w = (φW g : F) • w := congrArg Subtype.val hsub
      _ = w := by simp [hφW]
  · intro v
    have hφQ : φQ g = 1 := MonoidHom.mem_ker.mp (hkerQ hg)
    have hq :=
      scalarCharacterOfFinrankEqOne_apply_smul hdimQ (ρ.quotient W hW) g
        (Submodule.Quotient.mk v : V ⧸ W)
    change Submodule.Quotient.mk (ρ g v) =
      (φQ g : F) • (Submodule.Quotient.mk v : V ⧸ W) at hq
    have hq_one :
        (Submodule.Quotient.mk (ρ g v) : V ⧸ W) =
          (Submodule.Quotient.mk v : V ⧸ W) := by
      simpa [hφQ] using hq
    simpa [Submodule.Quotient.eq] using hq_one
private theorem eq_one_of_mem_fixedOnSubmoduleAndQuotientSubgroup_of_preserves_complement
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (W U : Submodule F V) (ρ : Representation F G V)
    (hfaithful : Function.Injective ρ) (hcompl : IsCompl W U)
    (hU : ∀ g : G, U ≤ U.comap (ρ g))
    {g : G} (hg : g ∈ fixedOnSubmoduleAndQuotientSubgroup W ρ) :
    g = 1 := by
  apply hfaithful
  ext v
  obtain ⟨w, u, hv, _huniq⟩ := Submodule.existsUnique_add_of_isCompl hcompl v
  have hgW : ∀ w ∈ W, ρ g w = w :=
    (mem_fixedOnSubmoduleAndQuotientSubgroup.mp hg).1
  have hgQ : ∀ v, ρ g v - v ∈ W :=
    (mem_fixedOnSubmoduleAndQuotientSubgroup.mp hg).2
  have hfixU : ρ g (u : V) = (u : V) := by
    have hdiffW : ρ g (u : V) - (u : V) ∈ W := hgQ u
    have hdiffU : ρ g (u : V) - (u : V) ∈ U :=
      U.sub_mem (hU g u.2) u.2
    have hdiff_bot : ρ g (u : V) - (u : V) ∈ (⊥ : Submodule F V) := by
      simpa [hcompl.inf_eq_bot] using (show ρ g (u : V) - (u : V) ∈ W ⊓ U from
        ⟨hdiffW, hdiffU⟩)
    exact sub_eq_zero.mp (by simpa using hdiff_bot)
  calc
    ρ g v = ρ g ((w : V) + (u : V)) := by rw [hv]
    _ = ρ g (w : V) + ρ g (u : V) := map_add (ρ g) (w : V) (u : V)
    _ = (w : V) + (u : V) := by rw [hgW (w : V) w.2, hfixU]
    _ = v := hv
    _ = (ρ 1) v := by simp
private theorem commutative_of_faithful_representation_preserves_rank_one_complement
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (W U : Submodule F V) [Module.Free F W] [Module.Free F (V ⧸ W)]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hcompl : IsCompl W U) (hW : ∀ g : G, W ≤ W.comap (ρ g))
    (hU : ∀ g : G, U ≤ U.comap (ρ g))
    (hdimW : Module.finrank F W = 1)
    (hdimQ : Module.finrank F (V ⧸ W) = 1) :
    Std.Commutative (· * · : G → G → G) := by
  constructor
  intro x y
  rw [← commutatorElement_eq_one_iff_mul_comm]
  apply eq_one_of_mem_fixedOnSubmoduleAndQuotientSubgroup_of_preserves_complement
    W U ρ hfaithful hcompl hU
  exact commutator_le_fixedOnSubmoduleAndQuotientSubgroup_of_rank_one_subquotients
    W ρ hW hdimW hdimQ
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
private theorem preserves_of_stay_or_swap_rank_one_complement_of_odd
    {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (W U : Submodule F V) [Module.Finite F W]
    (ρ : Representation F G V)
    (hodd : Odd (Nat.card G)) (hcompl : IsCompl W U)
    (hstay_swap : ∀ g : G,
      (W ≤ W.comap (ρ g) ∧ U ≤ U.comap (ρ g)) ∨
      (W ≤ U.comap (ρ g) ∧ U ≤ W.comap (ρ g)))
    (hdimW : Module.finrank F W = 1) :
    ∀ g : G, W ≤ W.comap (ρ g) ∧ U ≤ U.comap (ρ g) := by
  intro g
  rcases hstay_swap g with hstay | hswap
  · exact hstay
  · exfalso
    have hW_ne_bot : W ≠ ⊥ := by
      rw [← Submodule.one_le_finrank_iff]
      omega
    have hg2W : W ≤ W.comap (ρ (g ^ 2)) := by
      intro w hw
      rw [pow_two, map_mul]
      exact hswap.2 (hswap.1 hw)
    have hpowW : ∀ n : ℕ, W ≤ W.comap (ρ ((g ^ 2) ^ n)) := by
      intro n
      induction n with
      | zero =>
          intro w hw
          simpa using hw
      | succ n ih =>
          intro w hw
          rw [pow_succ, map_mul]
          exact ih (hg2W hw)
    have hoddg : Odd (orderOf g) := hodd.of_dvd_nat (orderOf_dvd_natCard g)
    rcases hoddg with ⟨k, hk⟩
    have hg_pow_square : g = (g ^ 2) ^ (k + 1) := by
      calc
        g = g ^ (orderOf g + 1) := by
          rw [pow_succ, pow_orderOf_eq_one, one_mul]
        _ = g ^ (2 * (k + 1)) := by
          congr 1
          omega
        _ = (g ^ 2) ^ (k + 1) := by
          rw [pow_mul]
    have hgW : W ≤ W.comap (ρ g) := by
      rw [hg_pow_square]
      exact hpowW (k + 1)
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot with ⟨w, hwW, hw_ne_zero⟩
    have hρgw_bot : ρ g w ∈ (⊥ : Submodule F V) := by
      have hρgw_inf : ρ g w ∈ W ⊓ U := ⟨hgW hwW, hswap.1 hwW⟩
      simpa [hcompl.inf_eq_bot] using hρgw_inf
    have hρgw_zero : ρ g w = 0 := by
      simpa using hρgw_bot
    have hw_zero : w = 0 := by
      have hleft : ρ g⁻¹ (ρ g w) = w := by
        calc
          ρ g⁻¹ (ρ g w) = ((ρ g⁻¹) * (ρ g)) w := rfl
          _ = ρ (g⁻¹ * g) w := by rw [map_mul]
          _ = w := by simp
      simpa [hleft] using congrArg (ρ g⁻¹) hρgw_zero
    exact hw_ne_zero hw_zero
private theorem commutative_of_faithful_representation_stay_or_swap_rank_one_complement_of_odd
    {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (W U : Submodule F V) [Module.Free F W] [Module.Finite F W]
    [Module.Free F (V ⧸ W)]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hodd : Odd (Nat.card G)) (hcompl : IsCompl W U)
    (hstay_swap : ∀ g : G,
      (W ≤ W.comap (ρ g) ∧ U ≤ U.comap (ρ g)) ∨
      (W ≤ U.comap (ρ g) ∧ U ≤ W.comap (ρ g)))
    (hdimW : Module.finrank F W = 1)
    (hdimQ : Module.finrank F (V ⧸ W) = 1) :
    Std.Commutative (· * · : G → G → G) := by
  have hpreserve :=
    preserves_of_stay_or_swap_rank_one_complement_of_odd
      W U ρ hodd hcompl hstay_swap hdimW
  exact commutative_of_faithful_representation_preserves_rank_one_complement
    W U ρ hfaithful hcompl
    (fun g => (hpreserve g).1) (fun g => (hpreserve g).2) hdimW hdimQ
theorem commutative_of_determinantKernel_subgroup_rank_one_complement
    {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hodd : Odd (Nat.card G))
    (K : Subgroup G) (hKnormal : K.Normal) (hKle : K ≤ determinantKernelSubgroup ρ)
    (W U : Subrepresentation (ρ.comp K.subtype))
    [Module.Free F W.toSubmodule] [Module.Free F U.toSubmodule]
    [Module.Finite F W.toSubmodule] [Module.Finite F U.toSubmodule]
    [Module.Free F (V ⧸ W.toSubmodule)] [Module.Free F (V ⧸ U.toSubmodule)]
    (hcompl : IsCompl W.toSubmodule U.toSubmodule)
    (hdimW : Module.finrank F W.toSubmodule = 1)
    (hdimU : Module.finrank F U.toSubmodule = 1)
    (hdimQW : Module.finrank F (V ⧸ W.toSubmodule) = 1)
    (hdimQU : Module.finrank F (V ⧸ U.toSubmodule) = 1)
    {x : K} (hx_ne_one : x ≠ 1) :
    Std.Commutative (· * · : G → G → G) := by
  exact
    commutative_of_faithful_representation_stay_or_swap_rank_one_complement_of_odd
      W.toSubmodule U.toSubmodule ρ hfaithful hodd hcompl
      (fun g =>
        both_lines_le_comap_stay_or_swap_of_determinantKernel_subgroup
          ρ hfaithful hodd K hKnormal hKle W U hcompl hdimW hdimU hdimQW hdimQU
          hx_ne_one g)
      hdimW hdimQW
end OddOrder.BG.Ch1.S02
end
section
namespace OddOrder.BG.Ch1.S02
open scoped Pointwise
open OddOrder.RepresentationTheory (baseChangeRepresentation 
  baseChangeRepresentation_faithful)
theorem opCore_ne_bot_of_nontrivial_normal_pSubgroup
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite (Sylow p G)]
    {K : Subgroup G} [K.Normal] (hK : IsPGroup p K) (hK_ne_bot : K ≠ ⊥) :
    OddOrder.Isaacs.Ch01.opCore p G ≠ ⊥ := by
  intro hop_bot
  apply hK_ne_bot
  refine le_bot_iff.mp ?_
  intro x hx
  rw [← hop_bot]
  exact OddOrder.Isaacs.Ch01.normal_pgroup_le_opCore hK hx
theorem exists_prime_opCore_ne_bot_of_commutative
    {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hGcomm : Std.Commutative (· * · : G → G → G)) :
    ∃ r : ℕ, r.Prime ∧ OddOrder.Isaacs.Ch01.opCore r G ≠ ⊥ := by
  have hcard_ne_one : Nat.card G ≠ 1 := (Finite.one_lt_card (α := G)).ne'
  obtain ⟨r, hr_prime, hr_dvd⟩ :=
    Nat.exists_prime_and_dvd hcard_ne_one
  have : Fact r.Prime := ⟨hr_prime⟩
  have : Finite (Sylow r G) := inferInstance
  obtain ⟨P⟩ := Sylow.nonempty (p := r) (G := G)
  have hP_ne_bot : (P : Subgroup G) ≠ ⊥ := P.ne_bot_of_dvd_card hr_dvd
  have hPnormal : (P : Subgroup G).Normal := by
    refine ⟨fun x hx g => ?_⟩
    rw [hGcomm.comm g x]
    simpa [mul_assoc] using hx
  have : (P : Subgroup G).Normal := hPnormal
  exact ⟨r, hr_prime,
    opCore_ne_bot_of_nontrivial_normal_pSubgroup
      (G := G) (K := (P : Subgroup G)) P.2 hP_ne_bot⟩
end OddOrder.BG.Ch1.S02
end
section
namespace OddOrder.BG.Ch1.S02
open scoped Pointwise
open OddOrder.RepresentationTheory (baseChangeRepresentation 
  baseChangeRepresentation_faithful)
private theorem opCore_ne_bot_of_normal_subgroup_opCore_ne_bot
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite (Sylow p G)]
    (N : Subgroup G) [N.Normal]
    (hNcore : OddOrder.Isaacs.Ch01.opCore p N ≠ ⊥) :
    OddOrder.Isaacs.Ch01.opCore p G ≠ ⊥ := by
  let K : Subgroup G := (OddOrder.Isaacs.Ch01.opCore p N).map N.subtype
  have : (OddOrder.Isaacs.Ch01.opCore p N).Characteristic :=
    OddOrder.Isaacs.Ch01.opCore.characteristic p N
  have hKnormal : K.Normal := by
    dsimp [K]
    infer_instance
  have hKp : IsPGroup p K := by
    dsimp [K]
    exact (OddOrder.Isaacs.Ch01.opCore_isPGroup p N).map N.subtype
  have hK_ne_bot : K ≠ ⊥ := by
    intro hK_bot
    apply hNcore
    have hmap :
        (OddOrder.Isaacs.Ch01.opCore p N).map N.subtype =
          (⊥ : Subgroup N).map N.subtype := by
      simpa [K] using hK_bot
    exact (Subgroup.map_subtype_inj (H := N)).mp hmap
  exact opCore_ne_bot_of_nontrivial_normal_pSubgroup
    (G := G) (K := K) hKp hK_ne_bot
private theorem exists_nontrivial_normal_commutative_qSubgroup_of_opCore_ne_bot
    {q : ℕ} [Fact q.Prime] {G : Type*} [Group G] [Finite G] [Finite (Sylow q G)]
    (hcore_ne_bot : OddOrder.Isaacs.Ch01.opCore q G ≠ ⊥) :
    ∃ K : Subgroup G, K.Normal ∧ IsPGroup q K ∧ K ≠ ⊥ ∧
      Std.Commutative (· * · : K → K → K) := by
  set O : Subgroup G := OddOrder.Isaacs.Ch01.opCore q G with hO_def
  have hO_ne_bot : O ≠ ⊥ := by
    simpa [hO_def] using hcore_ne_bot
  have hO_p : IsPGroup q O := by
    rw [hO_def]
    exact OddOrder.Isaacs.Ch01.opCore_isPGroup q G
  have hO_nontrivial : Nontrivial O :=
    (Subgroup.nontrivial_iff_ne_bot O).mpr hO_ne_bot
  have : Nontrivial O := hO_nontrivial
  have hcenter_nontrivial : Nontrivial (Subgroup.center O) := by
    have htop_nontrivial : Nontrivial (⊤ : Subgroup O) :=
      (Subgroup.nontrivial_iff_ne_bot (⊤ : Subgroup O)).mpr top_ne_bot
    have h :=
      OddOrder.Isaacs.Ch01.IsPGroup.normal_inf_center_nontrivial
        (P := O) (p := q) (N := (⊤ : Subgroup O))
        hO_p htop_nontrivial
    simpa using h
  let Z : Subgroup G := (Subgroup.center O).map O.subtype
  have : O.Normal := by
    rw [hO_def]
    infer_instance
  have : (Subgroup.center O).Characteristic := Subgroup.centerCharacteristic
  have hZnormal : Z.Normal := by
    dsimp [Z]
    infer_instance
  have hZp : IsPGroup q Z := by
    dsimp [Z]
    exact (hO_p.to_subgroup (Subgroup.center O)).map O.subtype
  have hZ_ne_bot : Z ≠ ⊥ := by
    intro hZ_bot
    have hcenter_ne_bot : Subgroup.center O ≠ ⊥ :=
      (Subgroup.nontrivial_iff_ne_bot (Subgroup.center O)).mp hcenter_nontrivial
    apply hcenter_ne_bot
    have hmap :
        (Subgroup.center O).map O.subtype = (⊥ : Subgroup O).map O.subtype := by
      simpa [Z] using hZ_bot
    exact (Subgroup.map_subtype_inj (H := O)).mp hmap
  have hZcomm : Std.Commutative (· * · : Z → Z → Z) := by
    constructor
    intro x y
    apply Subtype.ext
    rcases x.property with ⟨xO, hxO_center, hx_eq⟩
    rcases y.property with ⟨yO, _hyO_center, hy_eq⟩
    change (x : G) * (y : G) = (y : G) * (x : G)
    rw [← hx_eq, ← hy_eq]
    simpa using (congr_arg Subtype.val
      (Subgroup.mem_center_iff.mp hxO_center yO)).symm
  exact ⟨Z, hZnormal, hZp, hZ_ne_bot, hZcomm⟩
private theorem exists_ambient_normal_commutative_qSubgroup_le_determinantKernel_of_opCore_ne_bot
    {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V)
    (hcore_ne_bot : OddOrder.Isaacs.Ch01.opCore q (determinantKernelSubgroup ρ) ≠ ⊥) :
    ∃ K : Subgroup G, K.Normal ∧ K ≤ determinantKernelSubgroup ρ ∧
      IsPGroup q K ∧ K ≠ ⊥ ∧ Std.Commutative (· * · : K → K → K) := by
  let Gstar : Subgroup G := determinantKernelSubgroup ρ
  let Ostar : Subgroup Gstar := OddOrder.Isaacs.Ch01.opCore q Gstar
  let Oamb : Subgroup G := Ostar.map Gstar.subtype
  have : Gstar.Normal := by
    dsimp [Gstar]
    exact determinantKernelSubgroup_normal ρ
  have : Ostar.Characteristic := by
    dsimp [Ostar]
    exact OddOrder.Isaacs.Ch01.opCore.characteristic q Gstar
  have hOamb_normal : Oamb.Normal := by
    dsimp [Oamb]
    infer_instance
  have hOamb_p : IsPGroup q Oamb := by
    dsimp [Oamb, Ostar]
    exact (OddOrder.Isaacs.Ch01.opCore_isPGroup q Gstar).map Gstar.subtype
  have hOamb_ne_bot : Oamb ≠ ⊥ := by
    intro hOamb_bot
    apply hcore_ne_bot
    have hmap :
        Ostar.map Gstar.subtype = (⊥ : Subgroup Gstar).map Gstar.subtype := by
      simpa [Oamb] using hOamb_bot
    exact (Subgroup.map_subtype_inj (H := Gstar)).mp hmap
  have hOamb_nontrivial : Nontrivial Oamb :=
    (Subgroup.nontrivial_iff_ne_bot Oamb).mpr hOamb_ne_bot
  have : Nontrivial Oamb := hOamb_nontrivial
  have hcenter_nontrivial : Nontrivial (Subgroup.center Oamb) := by
    have htop_nontrivial : Nontrivial (⊤ : Subgroup Oamb) :=
      (Subgroup.nontrivial_iff_ne_bot (⊤ : Subgroup Oamb)).mpr top_ne_bot
    have h :=
      OddOrder.Isaacs.Ch01.IsPGroup.normal_inf_center_nontrivial
        (P := Oamb) (p := q) (N := (⊤ : Subgroup Oamb))
        hOamb_p htop_nontrivial
    simpa using h
  let K : Subgroup G := (Subgroup.center Oamb).map Oamb.subtype
  have : Oamb.Normal := hOamb_normal
  have : (Subgroup.center Oamb).Characteristic := Subgroup.centerCharacteristic
  have hKnormal : K.Normal := by
    dsimp [K]
    infer_instance
  have hOamb_le_Gstar : Oamb ≤ Gstar := by
    intro x hx
    rcases hx with ⟨xstar, _hxstar, rfl⟩
    exact xstar.2
  have hK_le_Gstar : K ≤ Gstar := by
    intro x hx
    rcases hx with ⟨xO, _hxO_center, rfl⟩
    exact hOamb_le_Gstar xO.2
  have hKp : IsPGroup q K := by
    dsimp [K]
    exact (hOamb_p.to_subgroup (Subgroup.center Oamb)).map Oamb.subtype
  have hK_ne_bot : K ≠ ⊥ := by
    intro hK_bot
    have hcenter_ne_bot : Subgroup.center Oamb ≠ ⊥ :=
      (Subgroup.nontrivial_iff_ne_bot (Subgroup.center Oamb)).mp hcenter_nontrivial
    apply hcenter_ne_bot
    have hmap :
        (Subgroup.center Oamb).map Oamb.subtype =
          (⊥ : Subgroup Oamb).map Oamb.subtype := by
      simpa [K] using hK_bot
    exact (Subgroup.map_subtype_inj (H := Oamb)).mp hmap
  have hKcomm : Std.Commutative (· * · : K → K → K) := by
    constructor
    intro x y
    apply Subtype.ext
    rcases x.property with ⟨xO, hxO_center, hx_eq⟩
    rcases y.property with ⟨yO, _hyO_center, hy_eq⟩
    change (x : G) * (y : G) = (y : G) * (x : G)
    rw [← hx_eq, ← hy_eq]
    simpa using (congr_arg Subtype.val
      (Subgroup.mem_center_iff.mp hxO_center yO)).symm
  exact ⟨K, hKnormal, hK_le_Gstar, hKp, hK_ne_bot, hKcomm⟩
theorem commutative_of_determinantKernel_opCore_ne_bot_of_rankOneKSubmodules
    {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hodd : Odd (Nat.card G))
    (hcore_ne_bot : OddOrder.Isaacs.Ch01.opCore q (determinantKernelSubgroup ρ) ≠ ⊥)
    (hline : ∀ K : Subgroup G, K.Normal → K ≤ determinantKernelSubgroup ρ →
      IsPGroup q K → K ≠ ⊥ → Std.Commutative (· * · : K → K → K) →
      ∃ W : Subrepresentation (ρ.comp K.subtype),
      ∃ U : Subrepresentation (ρ.comp K.subtype),
        Nonempty (Module.Free F W.toSubmodule) ∧
        Nonempty (Module.Free F U.toSubmodule) ∧
        Nonempty (Module.Finite F W.toSubmodule) ∧
        Nonempty (Module.Finite F U.toSubmodule) ∧
        Nonempty (Module.Free F (V ⧸ W.toSubmodule)) ∧
        Nonempty (Module.Free F (V ⧸ U.toSubmodule)) ∧
        IsCompl W.toSubmodule U.toSubmodule ∧
        Module.finrank F W.toSubmodule = 1 ∧
        Module.finrank F U.toSubmodule = 1 ∧
        Module.finrank F (V ⧸ W.toSubmodule) = 1 ∧
        Module.finrank F (V ⧸ U.toSubmodule) = 1) :
    Std.Commutative (· * · : G → G → G) := by
  rcases exists_ambient_normal_commutative_qSubgroup_le_determinantKernel_of_opCore_ne_bot
      ρ hcore_ne_bot with
    ⟨K, hKnormal, hK_le_Gstar, hKq, hK_ne_bot, hKcomm⟩
  rcases hline K hKnormal hK_le_Gstar hKq hK_ne_bot hKcomm with
    ⟨W, U, hfreeW, hfreeU, hfiniteW, hfiniteU, hfreeQW, hfreeQU,
      hcompl, hdimW, hdimU, hdimQW, hdimQU⟩
  let : Module.Free F W.toSubmodule := hfreeW.some
  let : Module.Free F U.toSubmodule := hfreeU.some
  let : Module.Finite F W.toSubmodule := hfiniteW.some
  let : Module.Finite F U.toSubmodule := hfiniteU.some
  let : Module.Free F (V ⧸ W.toSubmodule) := hfreeQW.some
  let : Module.Free F (V ⧸ U.toSubmodule) := hfreeQU.some
  have : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr hK_ne_bot
  obtain ⟨x, hx_ne_one⟩ := exists_ne (1 : K)
  exact commutative_of_determinantKernel_subgroup_rank_one_complement
    ρ hfaithful hodd K hKnormal hK_le_Gstar W U hcompl
    hdimW hdimU hdimQW hdimQU hx_ne_one
private theorem commutative_of_determinantKernel_opCore_ne_bot_of_isAlgClosed_charAway
    {q : ℕ} [Fact q.Prime]
    {F : Type*} [Field F] [IsAlgClosed F]
    {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hodd : Odd (Nat.card G)) (hdim : Module.finrank F V = 2)
    (hchar : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → ¬ CharP F r)
    (hcore_ne_bot : OddOrder.Isaacs.Ch01.opCore q (determinantKernelSubgroup ρ) ≠ ⊥) :
    Std.Commutative (· * · : G → G → G) :=
  commutative_of_determinantKernel_opCore_ne_bot_of_rankOneKSubmodules
    ρ hfaithful hodd hcore_ne_bot
    (fun K _hKnormal _hKle _hKq _hK_ne_bot hKcomm =>
      letI : NeZero (Nat.card K : F) :=
        neZero_nat_card_cast_of_subgroup_forall_prime_not_char hchar K
      exists_rank_one_KSubmodule_data_of_commutative_of_neZero_card
        ρ hdim K hKcomm)
private theorem commutative_of_opCore_ne_bot_of_isAlgClosed_charAway_of_determinantKernel_eq_top
    {q : ℕ} [Fact q.Prime]
    {F : Type*} [Field F] [IsAlgClosed F]
    {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hodd : Odd (Nat.card G)) (hdim : Module.finrank F V = 2)
    (hchar : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → ¬ CharP F r)
    (hdet_top : determinantKernelSubgroup ρ = ⊤)
    (hcore_ne_bot : OddOrder.Isaacs.Ch01.opCore q G ≠ ⊥) :
    Std.Commutative (· * · : G → G → G) := by
  have : Finite (Sylow q G) := inferInstance
  rcases exists_nontrivial_normal_commutative_qSubgroup_of_opCore_ne_bot
      (q := q) (G := G) hcore_ne_bot with
    ⟨K, hKnormal, _hKq, hK_ne_bot, hKcomm⟩
  have hKle : K ≤ determinantKernelSubgroup ρ := by
    intro x _hx
    rw [hdet_top]
    trivial
  have : NeZero (Nat.card K : F) :=
    neZero_nat_card_cast_of_subgroup_forall_prime_not_char hchar K
  rcases exists_rank_one_KSubmodule_data_of_commutative_of_neZero_card
      ρ hdim K hKcomm with
    ⟨W, U, hfreeW, hfreeU, hfiniteW, hfiniteU, hfreeQW, hfreeQU,
      hcompl, hdimW, hdimU, hdimQW, hdimQU⟩
  let : Module.Free F W.toSubmodule := hfreeW.some
  let : Module.Free F U.toSubmodule := hfreeU.some
  let : Module.Finite F W.toSubmodule := hfiniteW.some
  let : Module.Finite F U.toSubmodule := hfiniteU.some
  let : Module.Free F (V ⧸ W.toSubmodule) := hfreeQW.some
  let : Module.Free F (V ⧸ U.toSubmodule) := hfreeQU.some
  have : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr hK_ne_bot
  obtain ⟨x, hx_ne_one⟩ := exists_ne (1 : K)
  exact commutative_of_determinantKernel_subgroup_rank_one_complement
    ρ hfaithful hodd K hKnormal hKle W U hcompl
    hdimW hdimU hdimQW hdimQU hx_ne_one
private theorem opCore_ne_bot_of_sylow_normalizer
    {q : ℕ} [Fact q.Prime] {G : Type*} [Group G] [Finite G] [Finite (Sylow q G)]
    (Q : Sylow q G) (hq_dvd : q ∣ Nat.card G) :
    OddOrder.Isaacs.Ch01.opCore q
      (Subgroup.normalizer (Q : Set G)) ≠ ⊥ := by
  let N : Subgroup G := Subgroup.normalizer (Q : Set G)
  let QN : Sylow q N := Q.subtype Q.le_normalizer
  have : Finite (Sylow q N) := inferInstance
  have : (QN : Subgroup N).Normal := by
    change ((Q : Subgroup G).subgroupOf N).Normal
    exact Subgroup.normal_subgroupOf_of_le_normalizer le_rfl
  have hQ_ne_bot : (Q : Subgroup G) ≠ ⊥ := Q.ne_bot_of_dvd_card hq_dvd
  have hQN_ne_bot : (QN : Subgroup N) ≠ ⊥ := by
    intro hbot
    apply hQ_ne_bot
    have hmap : ((QN : Subgroup N).map N.subtype) = (Q : Subgroup G) := by
      simp only [QN, Sylow.coe_subtype]
      exact Subgroup.map_subgroupOf_eq_of_le Q.le_normalizer
    rw [hbot, Subgroup.map_bot] at hmap
    exact hmap.symm
  exact opCore_ne_bot_of_nontrivial_normal_pSubgroup
    (G := N) (K := (QN : Subgroup N)) QN.2 hQN_ne_bot
private theorem determinantKernel_sylow_normalizer_commutative_of_isAlgClosed_charAway
    {q : ℕ} [Fact q.Prime]
    {F : Type*} [Field F] [IsAlgClosed F]
    {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hodd : Odd (Nat.card G)) (hdim : Module.finrank F V = 2)
    (hchar : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → ¬ CharP F r)
    (Q : Sylow q (determinantKernelSubgroup ρ))
    (hcore_ne_bot : OddOrder.Isaacs.Ch01.opCore q
      (Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
        Set (determinantKernelSubgroup ρ))) ≠ ⊥) :
    Std.Commutative
      (· * · :
        Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
          Set (determinantKernelSubgroup ρ)) →
        Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
          Set (determinantKernelSubgroup ρ)) →
        Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
          Set (determinantKernelSubgroup ρ))) := by
  let Gstar : Subgroup G := determinantKernelSubgroup ρ
  let H : Subgroup Gstar := Subgroup.normalizer ((Q : Subgroup Gstar) : Set Gstar)
  let ρH : Representation F H V := ρ.comp (Gstar.subtype.comp H.subtype)
  have hfaithfulH : Function.Injective ρH := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact hfaithful (by simpa [ρH] using hxy)
  have hH_dvd_Gstar : Nat.card H ∣ Nat.card Gstar :=
    Subgroup.card_subgroup_dvd_card H
  have hGstar_dvd_G : Nat.card Gstar ∣ Nat.card G :=
    Subgroup.card_subgroup_dvd_card Gstar
  have hoddH : Odd (Nat.card H) :=
    hodd.of_dvd_nat (hH_dvd_Gstar.trans hGstar_dvd_G)
  have hcharH :
      ∀ r : ℕ, r.Prime → r ∣ Nat.card H → ¬ CharP F r := by
    intro r hr_prime hr_dvd
    exact hchar r hr_prime (hr_dvd.trans (hH_dvd_Gstar.trans hGstar_dvd_G))
  have hdet_top : determinantKernelSubgroup ρH = ⊤ := by
    ext x
    constructor
    · intro _hx
      trivial
    · intro _hx
      rw [mem_determinantKernelSubgroup]
      have hxdetG : (((x : H) : Gstar) : G) ∈ determinantKernelSubgroup ρ :=
        ((x : H) : Gstar).2
      rw [mem_determinantKernelSubgroup] at hxdetG
      simpa [ρH, determinantCharacterOfRepresentation,
        representationToGeneralLinearGroup] using hxdetG
  simpa [H] using
    commutative_of_opCore_ne_bot_of_isAlgClosed_charAway_of_determinantKernel_eq_top
      (q := q) ρH hfaithfulH hoddH hdim hcharH hdet_top hcore_ne_bot
private theorem exists_prime_ne_dvd_card_of_not_isPGroup
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hnot_pgroup : ¬ IsPGroup p G) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ Nat.card G := by
  by_contra hnone
  apply hnot_pgroup
  rw [IsPGroup.iff_card]
  refine ⟨(Nat.card G).primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_⟩
  intro q hq_prime hq_dvd
  by_contra hq_ne_p
  exact hnone ⟨q, hq_prime, hq_ne_p, hq_dvd⟩
private theorem exists_prime_ne_sylow_normalizer_opCore_ne_bot_of_not_isPGroup
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hnot_pgroup : ¬ IsPGroup p G) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ Nat.card G ∧ ∃ Q : Sylow q G,
      OddOrder.Isaacs.Ch01.opCore q
        (Subgroup.normalizer (Q : Set G)) ≠ ⊥ := by
  rcases exists_prime_ne_dvd_card_of_not_isPGroup (p := p) (G := G) hnot_pgroup with
    ⟨q, hq_prime, hq_ne_p, hq_dvd⟩
  have : Fact q.Prime := ⟨hq_prime⟩
  have : Finite (Sylow q G) := inferInstance
  obtain ⟨Q⟩ := Sylow.nonempty (p := q) (G := G)
  exact ⟨q, hq_prime, hq_ne_p, hq_dvd, Q,
    opCore_ne_bot_of_sylow_normalizer Q hq_dvd⟩
private theorem hasNormalPComplement_of_sylow_normalizer_commutative
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (Q : Sylow p G)
    (hN_comm : Std.Commutative
      (· * · : Subgroup.normalizer (Q : Set G) →
        Subgroup.normalizer (Q : Set G) →
        Subgroup.normalizer (Q : Set G))) :
    OddOrder.Isaacs.Ch05.HasNormalPComplement p G := by
  refine OddOrder.Isaacs.Ch05.hasNormalPComplement_of_sylow_normalizer_le_centralizer
    Q ?_
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  exact (congr_arg Subtype.val
    (hN_comm.comm ⟨x, hx⟩ ⟨y, Q.le_normalizer hy⟩)).symm
private theorem exists_prime_opCore_ne_bot_of_hasNormalPComplement_induction
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] [Finite (Sylow p G)]
    (hp_dvd : p ∣ Nat.card G)
    (hcomp : OddOrder.Isaacs.Ch05.HasNormalPComplement p G)
    (hind : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≠ ⊤ →
      ∃ r : ℕ, r.Prime ∧ OddOrder.Isaacs.Ch01.opCore r N ≠ ⊥) :
    ∃ r : ℕ, r.Prime ∧ OddOrder.Isaacs.Ch01.opCore r G ≠ ⊥ := by
  rcases hcomp with ⟨N, hNnormal, hNcompl⟩
  by_cases hN_bot : N = ⊥
  · obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
    have hPtop : (P : Subgroup G) = ⊤ := by
      simpa [hN_bot] using hNcompl P
    have : (P : Subgroup G).Normal := by
      rw [hPtop]
      infer_instance
    exact ⟨p, Fact.out,
      opCore_ne_bot_of_nontrivial_normal_pSubgroup
        (G := G) (K := (P : Subgroup G)) P.2
        (P.ne_bot_of_dvd_card hp_dvd)⟩
  · have : N.Normal := hNnormal
    have hN_ne_top : N ≠ ⊤ := by
      intro hN_top
      obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
      have hP_ne_bot : (P : Subgroup G) ≠ ⊥ := P.ne_bot_of_dvd_card hp_dvd
      apply hP_ne_bot
      refine le_bot_iff.mp ?_
      have hP_le_N : (P : Subgroup G) ≤ N := by
        rw [hN_top]
        exact le_top
      have hP_le_inf : (P : Subgroup G) ≤ N ⊓ (P : Subgroup G) :=
        le_inf hP_le_N le_rfl
      simpa [(hNcompl P).isCompl.inf_eq_bot] using hP_le_inf
    rcases hind N hNnormal hN_bot hN_ne_top with ⟨r, hr_prime, hNcore_ne_bot⟩
    have : Fact r.Prime := ⟨hr_prime⟩
    have : Finite (Sylow r G) := inferInstance
    exact ⟨r, hr_prime,
      opCore_ne_bot_of_normal_subgroup_opCore_ne_bot
        (p := r) (G := G) N hNcore_ne_bot⟩
private theorem exists_prime_opCore_ne_bot_of_not_isPGroup_via_normalizers
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hnot_pgroup : ¬ IsPGroup p G)
    (hnormalizer : ∀ {q : ℕ} [Fact q.Prime], q ≠ p → (Q : Sylow q G) →
      OddOrder.Isaacs.Ch01.opCore q
        (Subgroup.normalizer (Q : Set G)) ≠ ⊥ →
      Std.Commutative
        (· * · : Subgroup.normalizer (Q : Set G) →
          Subgroup.normalizer (Q : Set G) →
          Subgroup.normalizer (Q : Set G)))
    (hind : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≠ ⊤ →
      ∃ r : ℕ, r.Prime ∧ OddOrder.Isaacs.Ch01.opCore r N ≠ ⊥) :
    ∃ r : ℕ, r.Prime ∧ OddOrder.Isaacs.Ch01.opCore r G ≠ ⊥ := by
  rcases exists_prime_ne_sylow_normalizer_opCore_ne_bot_of_not_isPGroup
      (p := p) (G := G) hnot_pgroup with
    ⟨q, hq_prime, hq_ne_p, hq_dvd, Q, hQcore_ne_bot⟩
  have : Fact q.Prime := ⟨hq_prime⟩
  have : Finite (Sylow q G) := inferInstance
  have hcomp : OddOrder.Isaacs.Ch05.HasNormalPComplement q G :=
    hasNormalPComplement_of_sylow_normalizer_commutative
      Q (hnormalizer hq_ne_p Q hQcore_ne_bot)
  exact exists_prime_opCore_ne_bot_of_hasNormalPComplement_induction
    (p := q) (G := G) hq_dvd hcomp hind
private theorem exists_prime_opCore_ne_bot_of_determinantKernel_ne_bot
    {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V)
    (hdet_ne_bot : determinantKernelSubgroup ρ ≠ ⊥)
    (hnormalizer : ∀ {q : ℕ} [Fact q.Prime], q ≠ p →
      (Q : Sylow q (determinantKernelSubgroup ρ)) →
      OddOrder.Isaacs.Ch01.opCore q
        (Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
          Set (determinantKernelSubgroup ρ))) ≠ ⊥ →
      Std.Commutative
        (· * · :
          Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
            Set (determinantKernelSubgroup ρ)) →
          Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
            Set (determinantKernelSubgroup ρ)) →
          Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
            Set (determinantKernelSubgroup ρ))))
    (hind : ∀ N : Subgroup (determinantKernelSubgroup ρ), N.Normal → N ≠ ⊥ → N ≠ ⊤ →
      ∃ r : ℕ, r.Prime ∧ OddOrder.Isaacs.Ch01.opCore r N ≠ ⊥) :
    ∃ r : ℕ, r.Prime ∧
      OddOrder.Isaacs.Ch01.opCore r (determinantKernelSubgroup ρ) ≠ ⊥ := by
  let Gstar : Subgroup G := determinantKernelSubgroup ρ
  have hGstar_ne_bot : Gstar ≠ ⊥ := by
    simpa [Gstar] using hdet_ne_bot
  by_cases hGstar_p : IsPGroup p Gstar
  · have : Finite (Sylow p Gstar) := inferInstance
    have : Nontrivial Gstar :=
      (Subgroup.nontrivial_iff_ne_bot Gstar).mpr hGstar_ne_bot
    exact ⟨p, Fact.out,
      opCore_ne_bot_of_nontrivial_normal_pSubgroup
        (G := Gstar) (K := (⊤ : Subgroup Gstar))
        (hGstar_p.to_subgroup ⊤) top_ne_bot⟩
  · exact exists_prime_opCore_ne_bot_of_not_isPGroup_via_normalizers
      (p := p) (G := Gstar) hGstar_p
      (fun {q} hq_prime hq_ne_p Q hQcore =>
        hnormalizer (q := q) hq_ne_p Q hQcore)
      hind
private theorem exists_prime_opCore_ne_bot_of_determinantKernel_ne_bot_charAway
    {F : Type*} [Field F]
    {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V)
    (hdet_ne_bot : determinantKernelSubgroup ρ ≠ ⊥)
    (hnormalizer : ∀ {q : ℕ} [Fact q.Prime],
      (Q : Sylow q (determinantKernelSubgroup ρ)) →
      OddOrder.Isaacs.Ch01.opCore q
        (Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
          Set (determinantKernelSubgroup ρ))) ≠ ⊥ →
      Std.Commutative
        (· * · :
          Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
            Set (determinantKernelSubgroup ρ)) →
          Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
            Set (determinantKernelSubgroup ρ)) →
          Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
            Set (determinantKernelSubgroup ρ))))
    (hind : ∀ N : Subgroup (determinantKernelSubgroup ρ), N.Normal → N ≠ ⊥ → N ≠ ⊤ →
      ∃ r : ℕ, r.Prime ∧ OddOrder.Isaacs.Ch01.opCore r N ≠ ⊥) :
    ∃ r : ℕ, r.Prime ∧
      OddOrder.Isaacs.Ch01.opCore r (determinantKernelSubgroup ρ) ≠ ⊥ := by
  let Gstar : Subgroup G := determinantKernelSubgroup ρ
  have hGstar_ne_bot : Gstar ≠ ⊥ := by
    simpa [Gstar] using hdet_ne_bot
  have : Nontrivial Gstar :=
    (Subgroup.nontrivial_iff_ne_bot Gstar).mpr hGstar_ne_bot
  obtain ⟨p, hp_prime, _hp_dvd⟩ :=
    Nat.exists_prime_and_dvd (Finite.one_lt_card (α := Gstar)).ne'
  have : Fact p.Prime := ⟨hp_prime⟩
  exact exists_prime_opCore_ne_bot_of_determinantKernel_ne_bot
    (p := p) ρ hdet_ne_bot
    (fun {q} _hq_prime _hq_ne_p Q hQcore =>
      hnormalizer (q := q) Q hQcore)
    hind
private theorem determinantKernelSubgroup_baseChangeRepresentation
    {F : Type*} [Field F] (K : Type*) [Field K] [Algebra F K]
    {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) :
    determinantKernelSubgroup (baseChangeRepresentation K ρ) =
      determinantKernelSubgroup ρ := by
  ext g
  rw [mem_determinantKernelSubgroup, mem_determinantKernelSubgroup]
  constructor
  · intro hg
    apply Units.ext
    apply (algebraMap F K).injective
    have hdetF :
        ((determinantCharacterOfRepresentation ρ g : F) =
          LinearMap.det (ρ g)) := by
      simp [determinantCharacterOfRepresentation, representationToGeneralLinearGroup]
    have hdetK :
        ((determinantCharacterOfRepresentation (baseChangeRepresentation K ρ) g : K) =
          LinearMap.det ((baseChangeRepresentation K ρ) g)) := by
      simp [determinantCharacterOfRepresentation, representationToGeneralLinearGroup]
    have hgK :
        ((determinantCharacterOfRepresentation (baseChangeRepresentation K ρ) g : K) =
          1) := by
      simpa using congrArg Units.val hg
    calc
      algebraMap F K ((determinantCharacterOfRepresentation ρ g : F))
          = algebraMap F K (LinearMap.det (ρ g)) := by rw [hdetF]
      _ = LinearMap.det ((ρ g).baseChange K) := by rw [LinearMap.det_baseChange]
      _ = LinearMap.det ((baseChangeRepresentation K ρ) g) := rfl
      _ = (determinantCharacterOfRepresentation (baseChangeRepresentation K ρ) g : K) :=
        hdetK.symm
      _ = 1 := hgK
      _ = algebraMap F K (1 : F) := by simp
  · intro hg
    apply Units.ext
    have hdetF :
        ((determinantCharacterOfRepresentation ρ g : F) =
          LinearMap.det (ρ g)) := by
      simp [determinantCharacterOfRepresentation, representationToGeneralLinearGroup]
    have hdetK :
        ((determinantCharacterOfRepresentation (baseChangeRepresentation K ρ) g : K) =
          LinearMap.det ((baseChangeRepresentation K ρ) g)) := by
      simp [determinantCharacterOfRepresentation, representationToGeneralLinearGroup]
    have hgF : ((determinantCharacterOfRepresentation ρ g : F) = 1) := by
      simpa using congrArg Units.val hg
    calc
      (determinantCharacterOfRepresentation (baseChangeRepresentation K ρ) g : K)
          = LinearMap.det ((baseChangeRepresentation K ρ) g) := hdetK
      _ = LinearMap.det ((ρ g).baseChange K) := rfl
      _ = algebraMap F K (LinearMap.det (ρ g)) := by rw [LinearMap.det_baseChange]
      _ = algebraMap F K ((determinantCharacterOfRepresentation ρ g : F)) := by rw [hdetF]
      _ = 1 := by simp [hgF]
private theorem not_charP_algebraicClosure_of_not_charP
    {F : Type*} [Field F] {q : ℕ} (hchar : ¬ CharP F q) :
    ¬ CharP (AlgebraicClosure F) q := by
  intro hq
  exact hchar ((Algebra.charP_iff F (AlgebraicClosure F) q).mpr hq)
private theorem charAway_algebraicClosure
    {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
    (hchar : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → ¬ CharP F q) :
    ∀ q : ℕ, q.Prime → q ∣ Nat.card G → ¬ CharP (AlgebraicClosure F) q :=
  fun q hq_prime hq_dvd =>
    not_charP_algebraicClosure_of_not_charP (hchar q hq_prime hq_dvd)
private theorem commutative_of_determinantKernel_opCore_ne_bot_of_algebraicClosure_charAway
    {q : ℕ} [Fact q.Prime]
    {F : Type*} [Field F]
    {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hodd : Odd (Nat.card G)) (hdim : Module.finrank F V = 2)
    (hchar : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → ¬ CharP F r)
    (hcore_ne_bot : OddOrder.Isaacs.Ch01.opCore q (determinantKernelSubgroup ρ) ≠ ⊥) :
    Std.Commutative (· * · : G → G → G) := by
  let ρK : Representation (AlgebraicClosure F) G
      (TensorProduct F (AlgebraicClosure F) V) :=
    baseChangeRepresentation (AlgebraicClosure F) ρ
  have hfaithfulK : Function.Injective ρK := by
    simpa [ρK] using
      baseChangeRepresentation_faithful (AlgebraicClosure F) ρ hfaithful
  have hdimK :
      Module.finrank (AlgebraicClosure F)
        (TensorProduct F (AlgebraicClosure F) V) = 2 := by
    exact
      (Module.finrank_baseChange (R := AlgebraicClosure F) (S := F) (M' := V)).trans hdim
  have hcoreK :
      OddOrder.Isaacs.Ch01.opCore q (determinantKernelSubgroup ρK) ≠ ⊥ := by
    change
      OddOrder.Isaacs.Ch01.opCore q
          (determinantKernelSubgroup (baseChangeRepresentation (AlgebraicClosure F) ρ)) ≠
        ⊥
    rw [determinantKernelSubgroup_baseChangeRepresentation (AlgebraicClosure F) ρ]
    exact hcore_ne_bot
  exact
    commutative_of_determinantKernel_opCore_ne_bot_of_isAlgClosed_charAway
      ρK hfaithfulK hodd hdimK (charAway_algebraicClosure hchar) hcoreK
private theorem commutative_of_determinantKernel_core_spine_charAway
    {F : Type*} [Field F]
    {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hodd : Odd (Nat.card G)) (hdim : Module.finrank F V = 2)
    (hchar : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → ¬ CharP F r)
    (hdet_ne_bot : determinantKernelSubgroup ρ ≠ ⊥)
    (hnormalizer : ∀ {q : ℕ} [Fact q.Prime],
      (Q : Sylow q (determinantKernelSubgroup ρ)) →
      OddOrder.Isaacs.Ch01.opCore q
        (Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
          Set (determinantKernelSubgroup ρ))) ≠ ⊥ →
      Std.Commutative
        (· * · :
          Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
            Set (determinantKernelSubgroup ρ)) →
          Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
            Set (determinantKernelSubgroup ρ)) →
          Subgroup.normalizer ((Q : Subgroup (determinantKernelSubgroup ρ)) :
            Set (determinantKernelSubgroup ρ))))
    (hind : ∀ N : Subgroup (determinantKernelSubgroup ρ), N.Normal → N ≠ ⊥ → N ≠ ⊤ →
      ∃ r : ℕ, r.Prime ∧ OddOrder.Isaacs.Ch01.opCore r N ≠ ⊥) :
    Std.Commutative (· * · : G → G → G) := by
  rcases exists_prime_opCore_ne_bot_of_determinantKernel_ne_bot_charAway
      ρ hdet_ne_bot hnormalizer hind with
    ⟨r, hr_prime, hcore_ne_bot⟩
  have : Fact r.Prime := ⟨hr_prime⟩
  exact commutative_of_determinantKernel_opCore_ne_bot_of_algebraicClosure_charAway
    ρ hfaithful hodd hdim hchar hcore_ne_bot
private theorem commutative_of_determinantKernel_core_spine_isAlgClosed_charAway
    {F : Type*} [Field F] [IsAlgClosed F]
    {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hodd : Odd (Nat.card G)) (hdim : Module.finrank F V = 2)
    (hchar : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → ¬ CharP F r)
    (hdet_ne_bot : determinantKernelSubgroup ρ ≠ ⊥)
    (hind : ∀ N : Subgroup (determinantKernelSubgroup ρ), N.Normal → N ≠ ⊥ → N ≠ ⊤ →
      ∃ r : ℕ, r.Prime ∧ OddOrder.Isaacs.Ch01.opCore r N ≠ ⊥) :
    Std.Commutative (· * · : G → G → G) :=
  commutative_of_determinantKernel_core_spine_charAway
    ρ hfaithful hodd hdim hchar hdet_ne_bot
    (fun {q} _hq_prime Q hQcore =>
      determinantKernel_sylow_normalizer_commutative_of_isAlgClosed_charAway
        (q := q) ρ hfaithful hodd hdim hchar Q hQcore)
    hind
theorem commutative_of_determinantKernel_core_spine_algebraicClosure_charAway
    {F : Type*} [Field F]
    {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hodd : Odd (Nat.card G)) (hdim : Module.finrank F V = 2)
    (hchar : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → ¬ CharP F r)
    (hdet_ne_bot : determinantKernelSubgroup ρ ≠ ⊥)
    (hind : ∀ N : Subgroup (determinantKernelSubgroup ρ), N.Normal → N ≠ ⊥ → N ≠ ⊤ →
      ∃ r : ℕ, r.Prime ∧ OddOrder.Isaacs.Ch01.opCore r N ≠ ⊥) :
    Std.Commutative (· * · : G → G → G) := by
  let ρK : Representation (AlgebraicClosure F) G
      (TensorProduct F (AlgebraicClosure F) V) :=
    baseChangeRepresentation (AlgebraicClosure F) ρ
  have hfaithfulK : Function.Injective ρK := by
    simpa [ρK] using
      baseChangeRepresentation_faithful (AlgebraicClosure F) ρ hfaithful
  have hdimK :
      Module.finrank (AlgebraicClosure F)
        (TensorProduct F (AlgebraicClosure F) V) = 2 := by
    exact
      (Module.finrank_baseChange (R := AlgebraicClosure F) (S := F) (M' := V)).trans hdim
  have hdetK_ne_bot : determinantKernelSubgroup ρK ≠ ⊥ := by
    change
      determinantKernelSubgroup (baseChangeRepresentation (AlgebraicClosure F) ρ) ≠ ⊥
    rw [determinantKernelSubgroup_baseChangeRepresentation (AlgebraicClosure F) ρ]
    exact hdet_ne_bot
  have hindK :
      ∀ N : Subgroup (determinantKernelSubgroup ρK),
        N.Normal → N ≠ ⊥ → N ≠ ⊤ →
          ∃ r : ℕ, r.Prime ∧ OddOrder.Isaacs.Ch01.opCore r N ≠ ⊥ := by
    change
      ∀ N : Subgroup
          (determinantKernelSubgroup
            (baseChangeRepresentation (AlgebraicClosure F) ρ)),
        N.Normal → N ≠ ⊥ → N ≠ ⊤ →
          ∃ r : ℕ, r.Prime ∧ OddOrder.Isaacs.Ch01.opCore r N ≠ ⊥
    rw [determinantKernelSubgroup_baseChangeRepresentation (AlgebraicClosure F) ρ]
    exact hind
  exact
    commutative_of_determinantKernel_core_spine_isAlgClosed_charAway
      ρK hfaithfulK hodd hdimK (charAway_algebraicClosure hchar)
      hdetK_ne_bot hindK
end OddOrder.BG.Ch1.S02
end
section
namespace OddOrder.BG.Ch1.S02
open scoped Pointwise
open OddOrder.RepresentationTheory (baseChangeRepresentation 
  baseChangeRepresentation_faithful)
private lemma subgroup_card_lt_of_lt_top
    {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : H < ⊤) :
    Nat.card H < Nat.card G := by
  have h_dvd : Nat.card H ∣ Nat.card G :=
    ⟨H.index, by rw [mul_comm, H.index_mul_card]⟩
  have h_le : Nat.card H ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos h_dvd
  have h_ne : Nat.card H ≠ Nat.card G := fun heq =>
    hH.ne (Subgroup.eq_top_of_card_eq _ heq)
  exact Nat.lt_of_le_of_ne h_le h_ne
private theorem odd_two_dim_abelian_strong_induction
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V] :
    ∀ n : ℕ, ∀ {G : Type*} [Group G] [Finite G],
      Nat.card G = n → Odd (Nat.card G) → Module.finrank F V = 2 →
      (ρ : Representation F G V) → Function.Injective ρ →
      (∀ q : ℕ, q.Prime → q ∣ Nat.card G → ¬ CharP F q) →
      Std.Commutative (· * · : G → G → G) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard hodd hdim ρ hfaithful hchar
    by_cases hdet_bot : determinantKernelSubgroup ρ = ⊥
    · exact commutative_of_determinantKernel_eq_bot ρ hdet_bot
    · refine
        commutative_of_determinantKernel_core_spine_algebraicClosure_charAway
          ρ hfaithful hodd hdim hchar hdet_bot ?_
      intro N hNnormal hN_ne_bot hN_ne_top
      let Gstar : Subgroup G := determinantKernelSubgroup ρ
      let ρN : Representation F N V := ρ.comp (Gstar.subtype.comp N.subtype)
      have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN_ne_bot
      have hfaithfulN : Function.Injective ρN := by
        intro x y hxy
        apply Subtype.ext
        apply Subtype.ext
        exact hfaithful (by simpa [ρN, Gstar] using hxy)
      have hN_dvd_Gstar : Nat.card N ∣ Nat.card Gstar :=
        Subgroup.card_subgroup_dvd_card N
      have hGstar_dvd_G : Nat.card Gstar ∣ Nat.card G :=
        Subgroup.card_subgroup_dvd_card Gstar
      have hoddN : Odd (Nat.card N) :=
        hodd.of_dvd_nat (hN_dvd_Gstar.trans hGstar_dvd_G)
      have hcharN :
          ∀ q : ℕ, q.Prime → q ∣ Nat.card N → ¬ CharP F q := by
        intro q hq_prime hq_dvd
        exact hchar q hq_prime (hq_dvd.trans (hN_dvd_Gstar.trans hGstar_dvd_G))
      have hN_card_lt_Gstar : Nat.card N < Nat.card Gstar := by
        have hN_lt_top : N < ⊤ := lt_top_iff_ne_top.mpr hN_ne_top
        exact subgroup_card_lt_of_lt_top hN_lt_top
      have hGstar_card_le_G : Nat.card Gstar ≤ Nat.card G :=
        Subgroup.card_le_card_group Gstar
      have hN_card_lt_G : Nat.card N < Nat.card G :=
        lt_of_lt_of_le hN_card_lt_Gstar hGstar_card_le_G
      have hNcomm : Std.Commutative (· * · : N → N → N) :=
        ih (Nat.card N) (by simpa [hcard] using hN_card_lt_G)
          (G := N) rfl hoddN hdim ρN hfaithfulN hcharN
      exact exists_prime_opCore_ne_bot_of_commutative hNcomm
theorem odd_two_dim_abelian
    {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G))
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (hdim : Module.finrank F V = 2) (ρ : Representation F G V)
    (hfaithful : Function.Injective ρ)
    (hchar : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → ¬ CharP F q) :
    Std.Commutative (· * · : G → G → G) :=
  odd_two_dim_abelian_strong_induction
    (F := F) (V := V) (Nat.card G) (G := G) rfl hodd hdim ρ hfaithful hchar
end OddOrder.BG.Ch1.S02
end

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 :=
  fun _ _ _ _ _ _ _ _ _ ρ ho hd hi hc a b =>
    (OddOrder.BG.Ch1.S02.odd_two_dim_abelian ho hd ρ hi hc).comm a b
