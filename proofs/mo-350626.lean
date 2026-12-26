import OMAStatements.S_mo_350626
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_350626

theorem split {R A T : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup T]
    [Module R T] (a : A →ₗ[R] T) (h : T →ₗ[R] A) (hh : a.comp h = LinearMap.id) :
    Nonempty (A ≃ₗ[R] (LinearMap.ker a × T)) := by
  have hx : ∀ t, a (h t) = t := fun t => LinearMap.congr_fun hh t
  refine ⟨LinearEquiv.ofLinear
    (LinearMap.prod ((LinearMap.id - h.comp a).codRestrict (LinearMap.ker a)
      (fun x => by simp [hx])) a)
    (LinearMap.coprod (LinearMap.ker a).subtype h) ?_ ?_⟩
  · apply LinearMap.ext
    rintro ⟨⟨k, hk⟩, t⟩
    have hk' : a k = 0 := hk
    apply Prod.ext
    · apply Subtype.ext
      simp [hx, hk']
    · simp [hx, hk']
  · apply LinearMap.ext
    intro x
    simp

theorem bij {R A T : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup T]
    [Module R T] (a : A →ₗ[R] T) (ha : Function.Surjective a) :
    Nonempty ({h : T →ₗ[R] A // a.comp h = LinearMap.id} ≃
      {ω : A →ₗ[R] LinearMap.ker a // ω.comp (LinearMap.ker a).subtype = LinearMap.id}) := by
  refine ⟨Equiv.ofBijective (fun h => ⟨(LinearMap.id - h.1.comp a).codRestrict (LinearMap.ker a)
      (fun x => by
        have := LinearMap.congr_fun h.2 (a x)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
        simp [this]), ?_⟩) ⟨?_, ?_⟩⟩
  · apply LinearMap.ext
    rintro ⟨k, hk⟩
    have hk' : a k = 0 := hk
    apply Subtype.ext
    simp [hk']
  · intro h h' e
    apply Subtype.ext
    apply LinearMap.ext
    intro t
    obtain ⟨x, rfl⟩ := ha t
    have := congrArg Subtype.val (LinearMap.congr_fun (congrArg Subtype.val e) x)
    simpa using this
  · rintro ⟨ω, hω⟩
    have hk : ∀ k : LinearMap.ker a, ω k = k := fun k => LinearMap.congr_fun hω k
    have key : ∀ x y, a x = a y → x - (ω x : A) = y - (ω y : A) := by
      intro x y hxy
      have h1 := congrArg Subtype.val (hk ⟨x - y, by simp [hxy]⟩)
      simp only [map_sub, Submodule.coe_sub] at h1
      rw [sub_eq_sub_iff_sub_eq_sub]
      exact h1.symm
    have hs := Function.surjInv_eq ha
    have hker : ∀ x, a (ω x : A) = 0 := fun x => (ω x).2
    let h : T →ₗ[R] A :=
      { toFun := fun t => Function.surjInv ha t - (ω (Function.surjInv ha t) : A)
        map_add' := fun s t => by
          rw [key _ (Function.surjInv ha s + Function.surjInv ha t) (by simp [hs])]
          simp only [map_add, Submodule.coe_add]
          abel
        map_smul' := fun r t => by
          rw [key _ (r • Function.surjInv ha t) (by simp [hs])]
          simp [smul_sub] }
    have hdef : ∀ t, h t = Function.surjInv ha t - (ω (Function.surjInv ha t) : A) :=
      fun _ => rfl
    refine ⟨⟨h, ?_⟩, ?_⟩
    · apply LinearMap.ext
      intro t
      simp [hdef, hs, hker]
    · apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      have := key (Function.surjInv ha (a x)) x (hs _)
      simp [hdef, this]

theorem gauge {S : Type*} [Ring S] (D : GradDeriv S) (g : Sˣ) (A : S)
    (h0 : D.isDeg0 g.val) (h0' : D.isDeg0 g.inv) (hA : D.isDeg1 A) :
    D.d g.inv = -(g.inv * D.d g.val * g.inv) ∧
    curv D (gaugeAct D g A) = g.val * curv D A * g.inv ∧
    (curv D A = 0 ↔ curv D (gaugeAct D g A) = 0) := by
  obtain ⟨g, g', h1, h2⟩ := g
  simp only at h0 h0'
  have c : ∀ x, g' * (g * x) = x := fun x => by rw [← mul_assoc, h2, one_mul]
  have e1 : D.d g' = -(g' * D.d g * g') := by
    have h := D.leibniz00 h0 h0'
    rw [h1, D.d_one] at h
    have h3 := congrArg (g' * ·) h
    simp only [mul_zero, mul_add, c] at h3
    rw [mul_assoc]
    exact (neg_eq_of_add_eq_zero_right h3.symm).symm
  have dsub : ∀ x y, D.d (x - y) = D.d x - D.d y := fun x y => by
    have := D.d_add (x - y) y
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have e2 : curv D (gaugeAct D ⟨g, g', h1, h2⟩ A) = g * curv D A * g' := by
    simp only [curv, gaugeAct]
    rw [dsub, D.leibniz10 (D.mul_deg01 h0 hA) h0', D.leibniz01 h0 hA,
      D.leibniz10 (D.d_deg0 h0) h0', D.d_sq_zero h0, e1]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, mul_neg, neg_mul, c, zero_mul]
    abel
  refine ⟨e1, e2, ?_⟩
  rw [e2]
  constructor
  · intro h
    rw [h, mul_zero, zero_mul]
  · intro h
    have h3 := congrArg (fun x => g' * x * g) h
    simpa only [mul_assoc, c, h2, mul_one, mul_zero, zero_mul] using h3

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_350626.main := by
  refine ⟨?_, ?_⟩
  · intro R _ A T _ _ _ _ a ha
    exact ⟨OMA_Helpers.bij a ha, fun h => OMA_Helpers.split a h.1 h.2⟩
  · intro S _ D g A h0 h0' hA
    exact OMA_Helpers.gauge D g A h0 h0' hA
