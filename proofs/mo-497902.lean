import OMAStatements.S_mo_497902
import Mathlib

namespace OMA.S_mo_497902

universe u

open Finset

variable {G : Type u} [Group G]

/-- Extension by zero of a function on `H`. -/
def ext0 (H : Subgroup G) [DecidablePred (· ∈ H)] (χ : ClassFun H) (g : G) : ℂ :=
  if hg : g ∈ H then χ.1 ⟨g, hg⟩ else 0

lemma ext0_conj (H : Subgroup G) [DecidablePred (· ∈ H)] (χ : ClassFun H) (g h : G)
    (hh : h ∈ H) : ext0 H χ (h⁻¹ * g * h) = ext0 H χ g := by
  have e : h⁻¹ * g * h ∈ H ↔ g ∈ H := by
    rw [H.mul_mem_cancel_right hh, H.mul_mem_cancel_left (H.inv_mem hh)]
  by_cases hg : g ∈ H
  · rw [ext0, dif_pos (e.2 hg), ext0, dif_pos hg, ← χ.2 _ ⟨h, hh⟩]
    exact congrArg χ.1 (Subtype.ext (by simp [mul_assoc]))
  · rw [ext0, dif_neg (mt e.1 hg), ext0, dif_neg hg]

lemma card_ne_zero' (G : Type*) [Group G] [Fintype G] : (Fintype.card G : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

lemma mem_conjSub (s : G) (H : Subgroup G) (g : G) : g ∈ conjSub s H ↔ s⁻¹ * g * s ∈ H :=
  Subgroup.mem_map_equiv

lemma ext0_conjCF (K H : Subgroup G) [DecidablePred (· ∈ H)] (s : G)
    [DecidablePred (· ∈ mackeySub K H s)] (χ : ClassFun H) (z : K) :
    ext0 (mackeySub K H s) (conjCF K H s χ) z = ext0 H χ (s⁻¹ * z.1 * s) := by
  by_cases hz : z ∈ mackeySub K H s
  · rw [ext0, dif_pos hz, ext0, dif_pos ((mem_conjSub s H z.1).1 hz)]; rfl
  · rw [ext0, dif_neg hz, ext0, dif_neg (mt (mem_conjSub s H z.1).2 hz)]

lemma sum_mk_eq [Fintype G] (H : Subgroup G) [Fintype H] [Fintype (G ⧸ H)] (F : G ⧸ H → ℂ) :
    ∑ x : G, F x = (Fintype.card H : ℂ) * ∑ q, F q :=
  (Fintype.sum_equiv Subgroup.groupEquivQuotientProdSubgroup _ (fun p => F p.1) fun _ => rfl).trans
    (by simp [Fintype.sum_prod_type, mul_sum])

variable [Fintype G] (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]

lemma ind_apply (χ : ClassFun H) (g : G) :
    (ind H χ).1 g = (Fintype.card H : ℂ)⁻¹ * ∑ x : G, ext0 H χ (x⁻¹ * g * x) := rfl

lemma sum_subgroup (φ : G → ℂ) : ∑ h : H, φ h = ∑ g : G, if g ∈ H then φ g else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) φ).symm

lemma sum_ext0_mul (χ : ClassFun H) (c : G → ℂ) :
    ∑ g : G, ext0 H χ g * c g = ∑ h : H, χ.1 h * c h := by
  rw [show ∑ h : H, χ.1 h * c h = ∑ h : H, ext0 H χ h * c h from
    sum_congr rfl fun h _ => by simp [ext0], sum_subgroup H fun g => ext0 H χ g * c g]
  exact sum_congr rfl fun g _ => by unfold ext0; split_ifs <;> simp

theorem part_perm [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] (g : G) :
    (ind H (oneCF H)).1 g = ((univ.filter fun q : G ⧸ H => g • q = q).card : ℂ) := by
  have h1 : ∀ x : G, ext0 H (oneCF H) (x⁻¹ * g * x) =
      if g • (x : G ⧸ H) = x then (1:ℂ) else 0 := fun x => by
    have e : g • (x : G ⧸ H) = x ↔ x⁻¹ * g * x ∈ H := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, eq_comm, QuotientGroup.eq, mul_assoc]
    by_cases hx : x⁻¹ * g * x ∈ H
    · rw [if_pos (e.2 hx)]; exact dif_pos hx
    · rw [if_neg (mt e.1 hx)]; exact dif_neg hx
  rw [ind_apply]
  simp only [h1]
  rw [sum_mk_eq H fun q => if g • q = q then (1:ℂ) else 0, inv_mul_cancel_left₀ (card_ne_zero' H),
    sum_boole]

lemma mackey_count (K : Subgroup G) [Fintype K] (s : G) [Fintype (mackeySub K H s)]
    [DecidablePred (· ∈ mackeySub K H s)] [∀ x, Decidable (∃ a ∈ K, ∃ b ∈ H, x = a * s * b)]
    (f : G → ℂ) (hf : ∀ x h, h ∈ H → f (x * h) = f x) :
    (Fintype.card (mackeySub K H s) : ℂ) *
        (∑ x : G, if (∃ a ∈ K, ∃ b ∈ H, x = a * s * b) then f x else 0)
      = (Fintype.card H : ℂ) * ∑ y : K, f (y.1 * s) := by
  have B3 : ∀ x : G, ∑ y : K, (if (y.1 * s)⁻¹ * x ∈ H then f x else 0) =
      (Fintype.card (mackeySub K H s) : ℂ) *
        if (∃ a ∈ K, ∃ b ∈ H, x = a * s * b) then f x else 0 := fun x => by
    split_ifs with hP
    · obtain ⟨a, ha, b, hb, rfl⟩ := hP
      have hiff : ∀ y : K, (y.1 * s)⁻¹ * (a * s * b) ∈ H ↔
          (⟨a, ha⟩ : K)⁻¹ * y ∈ mackeySub K H s := fun y => by
        rw [show (y.1 * s)⁻¹ * (a * s * b) = (s⁻¹ * (a⁻¹ * y) * s)⁻¹ * b by group,
          H.mul_mem_cancel_right hb, H.inv_mem_iff]
        exact (mem_conjSub s H _).symm
      simp only [hiff]
      rw [← Equiv.sum_comp (Equiv.mulLeft (⟨a, ha⟩ : K))]
      simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
      rw [← sum_subgroup (mackeySub K H s) fun _ => f (a * s * b)]
      simp
    · rw [mul_zero]
      exact sum_eq_zero fun y _ => if_neg fun hm => hP ⟨y.1, y.2, _, hm, by group⟩
  rw [mul_sum, ← sum_congr rfl fun x _ => B3 x, sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft (y.1 * s))]
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  rw [← sum_subgroup H fun x => f (y.1 * s * x)]
  simp [hf _ _ (Subtype.prop _)]

theorem main_proof : type_of% @main := fun G _ _ _ H K _ _ _ _ _ _ =>
  ⟨fun χ₁ χ₂ => Subtype.ext <| funext fun g => by
      simp only [ind, addCF, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by split_ifs <;> ring,
    fun c χ => Subtype.ext <| funext fun g => by
      simp only [ind, smulCF, mul_sum]
      exact sum_congr rfl fun x _ => by split_ifs <;> ring,
    fun χ ψ => by
      have key : ∀ x : G, ∑ g : G, ext0 H χ (x⁻¹ * g * x) * star (ψ.1 g) =
          ∑ g : G, ext0 H χ g * star (ψ.1 g) := fun x => by
        rw [← Equiv.sum_comp (MulAut.conj x).toEquiv]
        refine sum_congr rfl fun g _ => ?_
        simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply]
        rw [ψ.2 g x]
        congr 2
        group
      calc _ = (Fintype.card G : ℂ)⁻¹ * ((Fintype.card H : ℂ)⁻¹ *
            ∑ x : G, ∑ g : G, ext0 H χ (x⁻¹ * g * x) * star (ψ.1 g)) := by
            simp only [charInner, ind_apply, sum_mul, mul_sum, mul_assoc]; rw [sum_comm]
        _ = _ := by
            simp only [key, sum_const, card_univ, nsmul_eq_mul, charInner, res,
              sum_ext0_mul H χ fun g => star (ψ.1 g)]
            rw [mul_left_comm, inv_mul_cancel_left₀ (card_ne_zero' G)],
    fun χ ψ => Subtype.ext <| funext fun g => by
      simp only [ind, mulCF, res, mul_sum, sum_mul]
      exact sum_congr rfl fun x _ => by rw [← ψ.2 g x⁻¹, inv_inv]; split_ifs <;> ring,
    part_perm H, by simp [part_perm, Subgroup.index_eq_card],
    fun hle _ _ χ => by
      have T1 : ∀ y : G, ext0 K (ind (H.subgroupOf K) (toSubgroupOf H K χ)) y =
          (Fintype.card H : ℂ)⁻¹ * ∑ k : K, ext0 H χ ((k:G)⁻¹ * y * k) := fun y => by
        by_cases hy : y ∈ K
        · rw [ext0, dif_pos hy, ind_apply,
            Fintype.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
          congr 1
          exact sum_congr rfl fun k _ => by unfold ext0; split_ifs <;> first | rfl | contradiction
        · rw [ext0, dif_neg hy]
          exact (mul_eq_zero_of_right _ (sum_eq_zero fun k _ => dif_neg fun hm => hy (by
            simpa [mul_assoc] using K.mul_mem (K.mul_mem k.2 (hle hm)) (K.inv_mem k.2)))).symm
      refine Subtype.ext (funext fun g => ?_)
      have T2 : ∀ k : K, ∑ x : G, ext0 H χ ((k:G)⁻¹ * (x⁻¹ * g * x) * k) =
          ∑ x : G, ext0 H χ (x⁻¹ * g * x) := fun k => by
        rw [← Equiv.sum_comp (Equiv.mulRight (k:G)) fun x => ext0 H χ (x⁻¹ * g * x)]
        simp [mul_assoc]
      simp only [ind_apply, T1, ← mul_sum]
      rw [sum_comm]
      simp only [T2, sum_const, card_univ, nsmul_eq_mul]
      rw [mul_left_comm, inv_mul_cancel_left₀ (card_ne_zero' K)],
    fun χ k R hR instF instD => by
      classical
      set f : G → ℂ := fun x => ext0 H χ (x⁻¹ * k.1 * x) with hf_def
      have hf : ∀ x h, h ∈ H → f (x * h) = f x := fun x h hh => by
        simp only [hf_def]; rw [← ext0_conj H χ (x⁻¹ * k.1 * x) h hh]; congr 1; group
      have hsplit : ∑ x : G, f x =
          ∑ s ∈ R, ∑ x : G, if (∃ a ∈ K, ∃ b ∈ H, x = a * s * b) then f x else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        obtain ⟨r, ⟨hr, hp⟩, hu⟩ := hR x
        rw [sum_eq_single_of_mem r hr, if_pos hp]
        exact fun s hs hne => if_neg fun h => hne (hu s ⟨hs, h⟩)
      rw [show (res K (ind H χ)).1 k = (Fintype.card H : ℂ)⁻¹ * ∑ x : G, f x from rfl, hsplit,
        mul_sum]
      refine sum_congr rfl fun s _ => ?_
      have e : ∀ y : K, @ext0 K _ _ (instD s) (conjCF K H s χ) (y⁻¹ * k * y) = f (y.1 * s) :=
        fun y => by
          rw [@ext0_conjCF G _ K H _ s (instD s) χ]; simp only [hf_def]; congr 1; push_cast; group
      rw [@ind_apply K _ _ _ (instF s) (instD s), sum_congr rfl fun y _ => e y]
      have hc := @mackey_count G _ _ H _ _ K _ s (instF s) (instD s) _ f hf
      have h1 := card_ne_zero' H
      have h2 := @card_ne_zero' _ _ (instF s)
      field_simp
      linear_combination hc⟩

end OMA.S_mo_497902

theorem OMA.solution : type_of% @OMA.S_mo_497902.main := @OMA.S_mo_497902.main_proof
