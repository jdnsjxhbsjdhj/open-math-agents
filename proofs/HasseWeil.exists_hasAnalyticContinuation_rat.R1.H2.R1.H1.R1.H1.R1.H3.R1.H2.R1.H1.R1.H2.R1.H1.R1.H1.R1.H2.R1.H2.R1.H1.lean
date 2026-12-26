import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Finiteness of the narrow ray quotient

Choose a coprime inverse representative for each ordinary ideal class in
the image. Record a generator of the resulting principal product modulo
the conductor, and its sign at each real embedding. Equal records give
equivalent ideals after multiplying both generators by a common factor.
The quotient is finite and cancellative, hence a group.
-/

namespace Ray

open Filter NumberField
open scoped Classical Topology nonZeroDivisors
noncomputable section

def rayM {K : Type} [Field K] [NumberField K] (f : Ideal (𝓞 K)) :
    Submonoid (Ideal (𝓞 K)) where
  carrier := {J | IsCoprime J f}
  one_mem' := isCoprime_one_left
  mul_mem' := by
    intro I J hI hJ
    exact IsCoprime.mul_left hI hJ

def rayP {K : Type} [Field K] [NumberField K] (f : Ideal (𝓞 K)) (α : 𝓞 K) : Prop :=
  α ≠ 0 ∧ α - 1 ∈ f ∧ ∀ τ : K →+* ℝ, 0 < τ (α : K)

private lemma rayP_one {K : Type} [Field K] [NumberField K] (f : Ideal (𝓞 K)) :
    rayP f 1 := by
  refine ⟨one_ne_zero, by rw [sub_self]; exact f.zero_mem, ?_⟩
  intro τ
  change 0 < τ 1
  rw [map_one]
  exact zero_lt_one

private lemma rayP_mul {K : Type} [Field K] [NumberField K] {f : Ideal (𝓞 K)}
    {α β : 𝓞 K} (hα : rayP f α) (hβ : rayP f β) : rayP f (α * β) := by
  refine ⟨mul_ne_zero hα.1 hβ.1, ?_, ?_⟩
  · rw [show α * β - 1 = α * (β - 1) + (α - 1) by ring]
    exact f.add_mem (f.mul_mem_left α hβ.2.1) hα.2.1
  · intro τ
    change 0 < τ ((α : K) * (β : K))
    rw [map_mul]
    exact mul_pos (hα.2.2 τ) (hβ.2.2 τ)

def rayC {K : Type} [Field K] [NumberField K] (f : Ideal (𝓞 K)) :
    Con (rayM f) where
  r I J := ∃ α β : 𝓞 K, rayP f α ∧ rayP f β ∧
    Ideal.span {α} * I.1 = Ideal.span {β} * J.1
  iseqv := by
    constructor
    · intro I
      exact ⟨1, 1, rayP_one f, rayP_one f, rfl⟩
    · rintro I J ⟨α, β, hα, hβ, h⟩
      exact ⟨β, α, hβ, hα, h.symm⟩
    · rintro I J L ⟨α, β, hα, hβ, h⟩ ⟨γ, δ, hγ, hδ, g⟩
      refine ⟨γ * α, β * δ, rayP_mul hγ hα, rayP_mul hβ hδ, ?_⟩
      rw [← Ideal.span_singleton_mul_span_singleton,
        ← Ideal.span_singleton_mul_span_singleton, mul_assoc, h, mul_left_comm, g, mul_assoc]
  mul' := by
    rintro I J U V ⟨α, β, hα, hβ, h⟩ ⟨γ, δ, hγ, hδ, g⟩
    refine ⟨α * γ, β * δ, rayP_mul hα hγ, rayP_mul hβ hδ, ?_⟩
    change Ideal.span {α * γ} * (I.1 * U.1) = Ideal.span {β * δ} * (J.1 * V.1)
    rw [← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton, mul_mul_mul_comm, h, g, mul_mul_mul_comm]

-- Translation by an ideal class is injective by cancellation of the common
-- nonzero ideal. Finiteness then puts the identity in the image.
lemma ray_group {K : Type} [Field K] [NumberField K] {f : Ideal (𝓞 K)}
    (hf : f ≠ ⊤) [Finite (rayC f).Quotient] :
    ∀ x : (rayC f).Quotient, IsUnit x := by
  intro x
  refine Con.induction_on x ?_
  intro I
  have hI : I.1 ≠ 0 := by
    intro hz
    have hc : IsCoprime I.1 f := I.2
    apply hf
    simpa only [hz, Ideal.zero_eq_bot, bot_sup_eq] using hc.sup_eq
  have hinj : Function.Injective (fun y : (rayC f).Quotient => (I : (rayC f).Quotient) * y) := by
    intro y z
    refine Con.induction_on₂ y z ?_
    intro J L he
    change ((I * J : rayM f) : (rayC f).Quotient) =
      ((I * L : rayM f) : (rayC f).Quotient) at he
    obtain ⟨α, β, hα, hβ, h⟩ := (rayC f).eq.mp he
    apply (rayC f).eq.mpr
    refine ⟨α, β, hα, hβ, ?_⟩
    change Ideal.span {α} * (I.1 * J.1) = Ideal.span {β} * (I.1 * L.1) at h
    rw [mul_left_comm, mul_left_comm (Ideal.span {β})] at h
    exact mul_left_cancel₀ hI h
  exact isUnit_iff_exists_inv.mpr (Finite.surjective_of_injective hinj 1)

section RayFinite
variable {K : Type} [Field K] [NumberField K] {f : Ideal (𝓞 K)}

private lemma ray_nn (hf : f ≠ ⊤) (I : rayM f) : I.1 ≠ 0 := by
  intro h
  have hi : IsCoprime I.1 f := I.2
  apply hf
  simpa only [h, Ideal.zero_eq_bot, bot_sup_eq] using hi.sup_eq

private def ray_c (hf : f ≠ ⊤) : rayM f →* ClassGroup (𝓞 K) :=
  ClassGroup.mk0.comp ({
    toFun := fun I => ⟨I.1,mem_nonZeroDivisors_iff_ne_zero.mpr (ray_nn hf I)⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl } : rayM f →* (Ideal (𝓞 K))⁰)

private lemma ray_pair (hf : f ≠ ⊤) :
    ∃ B : ClassGroup (𝓞 K) → rayM f, ∀ I : rayM f,
      ∃ x : 𝓞 K, x ≠ 0 ∧ I.1 * (B (ray_c hf I)).1 = Ideal.span {x} := by
  let c := ray_c hf
  let B : ClassGroup (𝓞 K) → rayM f := fun t =>
    if h : ∃ J, t = (c J)⁻¹ then h.choose else 1
  refine ⟨B,fun I => ?_⟩
  have he : ∃ J, c I = (c J)⁻¹ := by
    let n := Nat.card (ClassGroup (𝓞 K))
    have hn : 0 < n := Nat.card_pos
    refine ⟨(I : rayM f) ^ (n-1), ?_⟩
    rw [map_pow,eq_inv_iff_mul_eq_one,← pow_succ',Nat.sub_add_cancel hn]
    exact pow_card_eq_one'
  have hval : c I = (c (B (c I)))⁻¹ := by
    dsimp only [B]
    rw [dif_pos he]
    exact he.choose_spec
  exact (ClassGroup.mk0_eq_mk0_inv_iff
    (I := ⟨I.1,mem_nonZeroDivisors_iff_ne_zero.mpr (ray_nn hf I)⟩)
    (J := ⟨(B (c I)).1,mem_nonZeroDivisors_iff_ne_zero.mpr (ray_nn hf _)⟩)).mp hval

private lemma ray_inv_res (hf : f ≠ ⊤) (x : 𝓞 K)
    (hc : IsCoprime (Ideal.span {x}) f) :
    ∃ z : 𝓞 K, z ≠ 0 ∧ Ideal.Quotient.mk f x * Ideal.Quotient.mk f z = 1 := by
  have h : (1 : 𝓞 K) ∈ Ideal.span {x} ⊔ f := by rw [hc.sup_eq];trivial
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hu
  have hz : Ideal.Quotient.mk f x * Ideal.Quotient.mk f z = 1 := by
    have hh := congrArg (Ideal.Quotient.mk f) he
    rwa [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hv,add_zero,map_one] at hh
  refine ⟨z,?_,hz⟩
  intro he'
  rw [he',map_zero,mul_zero] at hz
  exact hf (f.eq_top_iff_one.mpr (Ideal.Quotient.eq_zero_iff_mem.mp
    (show Ideal.Quotient.mk f 1 = 0 by rw [map_one,← hz])))

private lemma ray_residues (hf : f ≠ ⊤) (x y : 𝓞 K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : IsCoprime (Ideal.span {x}) f)
    (hxy : Ideal.Quotient.mk f x = Ideal.Quotient.mk f y)
    (hsgn : ∀ τ : K →+* ℝ, 0 < τ (x : K) ↔ 0 < τ (y : K)) :
    ∃ t : 𝓞 K, rayP f (t*x) ∧ rayP f (t*y) := by
  obtain ⟨z,hz,hxz⟩ := ray_inv_res hf x hc
  let t := x*z^2
  have ht : t ≠ 0 := mul_ne_zero hx (pow_ne_zero 2 hz)
  have hres : Ideal.Quotient.mk f t * Ideal.Quotient.mk f x = 1 := by
    rw [show t = x*z^2 from rfl, map_mul,map_pow,
      show Ideal.Quotient.mk f x * Ideal.Quotient.mk f z ^ 2 * Ideal.Quotient.mk f x =
        (Ideal.Quotient.mk f x * Ideal.Quotient.mk f z)^2 by ring,hxz,one_pow]
  have hpos (v : 𝓞 K) (hv : v ≠ 0) (he : ∀ τ : K →+* ℝ, 0 < τ (x : K) ↔ 0 < τ (v : K)) :
      ∀ τ : K →+* ℝ, 0 < τ ((t * v : 𝓞 K) : K) := by
    intro τ
    have nz (w : 𝓞 K) (hw : w ≠ 0) : τ (w : K) ≠ 0 := by
      intro h
      exact hw (RingOfIntegers.ext (τ.injective (h.trans (map_zero τ).symm)))
    change 0 < τ (((x : K)*(z : K)^2)*(v : K))
    rw [map_mul,map_mul,map_pow,mul_right_comm]
    refine mul_pos ?_ (sq_pos_of_ne_zero (nz z hz))
    rcases lt_or_gt_of_ne (nz x hx) with h|h
    · exact mul_pos_of_neg_of_neg h (lt_of_le_of_ne (le_of_not_gt
        (mt (he τ).mpr (not_lt.mpr h.le))) (nz v hv))
    · exact mul_pos h ((he τ).mp h)
  refine ⟨t,⟨mul_ne_zero ht hx,?_,hpos x hx (fun _ => Iff.rfl)⟩,
    mul_ne_zero ht hy,?_,hpos y hy hsgn⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,hres,map_one,sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,← hxy,hres,map_one,sub_self]

end RayFinite

section RayInj

variable {K : Type} [Field K] [NumberField K] {f : Ideal (𝓞 K)}

private lemma ray_finite (hf0 : f ≠ ⊥) (hf : f ≠ ⊤) : Finite (rayC f).Quotient := by
  letI : Finite (𝓞 K ⧸ f) := (Ideal.absNorm_ne_zero_iff f).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hf0)
  obtain ⟨B,hB⟩ := ray_pair hf
  choose x hx he using hB
  let c := ray_c hf
  let tag : rayM f → ClassGroup (𝓞 K) × (𝓞 K ⧸ f) × ((K →+* ℝ) → Bool) :=
    fun I => (c I,Ideal.Quotient.mk f (x I),fun τ => decide (0 < τ (x I : K)))
  have heq (I J : rayM f) (h : tag I = tag J) :
      (I : (rayC f).Quotient) = (J : (rayC f).Quotient) := by
    obtain ⟨hc,hx',hs⟩ := show c I = c J ∧
        Ideal.Quotient.mk f (x I) = Ideal.Quotient.mk f (x J) ∧
        (fun τ : K →+* ℝ => decide (0 < τ (x I : K))) =
        (fun τ : K →+* ℝ => decide (0 < τ (x J : K))) from by
      simpa only [tag,Prod.mk.injEq] using h
    have hsign (τ : K →+* ℝ) : 0 < τ (x I : K) ↔ 0 < τ (x J : K) := by
      simpa only [decide_eq_decide] using congrFun hs τ
    have hm : IsCoprime (Ideal.span {x I}) f := by
      rw [← he I]
      exact (show IsCoprime I.1 f from I.2).mul_left (B (c I)).2
    obtain ⟨t,ht,ht'⟩ := ray_residues hf _ _ (hx I) (hx J) hm hx' hsign
    apply (rayC f).eq.mpr
    refine ⟨t*x J,t*x I,ht',ht,?_⟩
    change Ideal.span {t*x J} * I.1 = Ideal.span {t*x I} * J.1
    rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,
      ← he I,← he J]
    change Ideal.span {t} * (J.1 * (B (c J)).1) * I.1 =
      Ideal.span {t} * (I.1 * (B (c I)).1) * J.1
    rw [hc]
    ac_rfl
  choose rep hrep using (show ∀ z : (rayC f).Quotient,
      ∃ I : rayM f, (I : (rayC f).Quotient) = z from fun z =>
        Con.induction_on z (fun I => ⟨I,rfl⟩))
  apply Finite.of_injective (fun z => tag (rep z))
  intro y z h
  exact (hrep y).symm.trans ((heq (rep y) (rep z) h).trans (hrep z))

end RayInj

theorem ray_class : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro K _ _ f hf0 hf
  let G := (rayC f).Quotient
  letI : Finite G := ray_finite hf0 hf
  letI : CommGroup G := commGroupOfIsUnit (ray_group hf)
  let φ : Ideal (𝓞 K) → G := fun I =>
    if h : IsCoprime I f then (⟨I,h⟩ : rayM f) else 1
  refine ⟨G,inferInstance,inferInstance,φ,?_,?_,?_,?_,?_⟩
  · intro g
    refine Con.induction_on g ?_
    intro I
    have hi : IsCoprime I.1 f := I.2
    exact ⟨I.1,hi,by dsimp only [φ]; rw [dif_pos hi]⟩
  · dsimp only [φ]
    rw [dif_pos isCoprime_one_left]
    rfl
  · intro I J hi hj
    dsimp only [φ]
    rw [dif_pos (hi.mul_left hj),dif_pos hi,dif_pos hj]
    rfl
  · intro α hn hm hp
    dsimp only [φ]
    split
    · rename_i hc
      change ((⟨Ideal.span {α},hc⟩ : rayM f) : (rayC f).Quotient) =
        ((1 : rayM f) : (rayC f).Quotient)
      apply (rayC f).eq.mpr
      refine ⟨1,α,rayP_one f,⟨hn,hm,hp⟩,?_⟩
      change Ideal.span {(1 : 𝓞 K)} * Ideal.span {α} = Ideal.span {α} * 1
      simp
    · rfl
  · intro I J hi hj he
    dsimp only [φ] at he
    rw [dif_pos hi,dif_pos hj] at he
    obtain ⟨α,β,⟨ha,ha',ha''⟩,⟨hb,hb',hb''⟩,eq⟩ := (rayC f).eq.mp he
    exact ⟨α,β,ha,hb,ha',hb',ha'',hb'',eq⟩

end

end Ray

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := Ray.ray_class
