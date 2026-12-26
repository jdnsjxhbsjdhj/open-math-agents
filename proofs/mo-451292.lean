import OMAStatements.S_mo_451292

namespace OMA.P_mo_451292

open OMA.S_mo_451292

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]

lemma fn_const (c : k) : fn (algebraMap k A c) = algebraMap k (Dop k A) c :=
  (RingQuot.mkAlgHom_rel k (Rel.const c)).trans (AlgHom.commutes _ _)

lemma fn_add (a b : A) : (fn (a + b) : Dop k A) = fn a + fn b :=
  (RingQuot.mkAlgHom_rel k (Rel.add a b)).trans (map_add _ _ _)

lemma fn_mul (a b : A) : (fn (a * b) : Dop k A) = fn a * fn b :=
  (RingQuot.mkAlgHom_rel k (Rel.mul a b)).trans (map_mul _ _ _)

lemma vf_add (v w : Derivation k A A) : vf (v + w) = vf v + vf w :=
  (RingQuot.mkAlgHom_rel k (Rel.vadd v w)).trans (map_add _ _ _)

lemma vf_smul (a : A) (v : Derivation k A A) : vf (a • v) = fn a * vf v :=
  (RingQuot.mkAlgHom_rel k (Rel.smul a v)).trans (map_mul _ _ _)

lemma vf_fn (v : Derivation k A A) (a : A) : vf v * fn a = fn a * vf v + fn (v a) := by
  have h := RingQuot.mkAlgHom_rel k (Rel.leibniz v a)
  rw [map_mul, map_add, map_mul] at h
  exact h

lemma vf_vf (v w : Derivation k A A) : vf v * vf w = vf w * vf v + vf ⁅v, w⁆ := by
  have h := RingQuot.mkAlgHom_rel k (Rel.bracket v w)
  rw [map_mul, map_add, map_mul] at h
  exact h

lemma fn_comm (a b : A) : (fn a * fn b : Dop k A) = fn b * fn a := by
  rw [← fn_mul, ← fn_mul, mul_comm]

lemma fn_zero : (fn 0 : Dop k A) = 0 := by
  have h := fn_const (A := A) (0 : k)
  rw [map_zero, map_zero] at h
  exact h

lemma hom_ext {B : Type} [Ring B] [Algebra k B] {f g : Dop k A →ₐ[k] B} (h1 : ∀ a, f (fn a) = g (fn a))
    (h2 : ∀ v, f (vf v) = g (vf v)) : f = g := by
  refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
  rcases x with a | v
  · exact h1 a
  · exact h2 v

/-- The universal property. -/
lemma exists_hom {B : Type} [Ring B] [Algebra k B] (f : A → B) (δ : Derivation k A A → B)
    (h1 : ∀ c, f (algebraMap k A c) = algebraMap k B c) (h2 : ∀ a b, f (a + b) = f a + f b)
    (h3 : ∀ a b, f (a * b) = f a * f b) (h4 : ∀ v w, δ (v + w) = δ v + δ w) (h5 : ∀ a v, δ (a • v) = f a * δ v)
    (h6 : ∀ v a, δ v * f a = f a * δ v + f (v a)) (h7 : ∀ v w, δ v * δ w = δ w * δ v + δ ⁅v, w⁆) :
    ∃ F : Dop k A →ₐ[k] B, (∀ a, F (fn a) = f a) ∧ ∀ v, F (vf v) = δ v := by
  let L : Gen k A →ₐ[k] B := FreeAlgebra.lift k (Sum.elim f δ)
  have hf : ∀ a, L (gf a) = f a := fun a => FreeAlgebra.lift_ι_apply _ _
  have hv : ∀ v, L (gv v) = δ v := fun v => FreeAlgebra.lift_ι_apply _ _
  have hrel : ∀ ⦃x y⦄, Rel k A x y → L x = L y := by
    intro x y h
    cases h with
    | const c => rw [hf, AlgHom.commutes, h1]
    | add a b => rw [map_add, hf, hf, hf, h2]
    | mul a b => rw [map_mul, hf, hf, hf, h3]
    | vadd v w => rw [map_add, hv, hv, hv, h4]
    | smul a v => rw [map_mul, hv, hv, hf, h5]
    | leibniz v a => rw [map_add, map_mul, map_mul, hv, hf, hf, h6]
    | bracket v w => rw [map_add, map_mul, map_mul, hv, hv, hv, h7]
  refine ⟨RingQuot.liftAlgHom k ⟨L, hrel⟩, fun a => ?_, fun v => ?_⟩
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply k L hrel _).trans (hf a)
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply k L hrel _).trans (hv v)

lemma exists_twist_hom {α : Derivation k A A →ₗ[A] A} (hα : Closed α) :
    ∃ F : Dop k A →ₐ[k] Dop k A, (∀ a, F (fn a) = fn a) ∧ ∀ v, F (vf v) = vf v + fn (α v) := by
  refine exists_hom fn (fun v => vf v + fn (α v)) fn_const fn_add fn_mul (fun v w => ?_) (fun a v => ?_) (fun v a => ?_)
    (fun v w => ?_)
  · rw [vf_add, map_add, fn_add]; abel
  · rw [vf_smul, map_smul, smul_eq_mul, fn_mul, mul_add]
  · rw [add_mul, mul_add, vf_fn, fn_comm (α v) a]; abel
  · have e : fn (v (α w)) = (fn (α ⁅v, w⁆) : Dop k A) + fn (w (α v)) := by
      rw [← fn_add, hα v w, sub_add_cancel]
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, vf_fn, vf_fn, vf_vf v w, fn_comm (α v) (α w), e]
    abel

lemma closed_neg {α : Derivation k A A →ₗ[A] A} (hα : Closed α) : Closed (-α) := by
  intro v w
  rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, hα v w, map_neg, map_neg]
  ring

lemma part1 {α : Derivation k A A →ₗ[A] A} (hα : Closed α) : ∃! τ : Dop k A ≃ₐ[k] Dop k A, IsTwist α τ := by
  obtain ⟨F, hF, hF'⟩ := exists_twist_hom hα
  obtain ⟨G, hG, hG'⟩ := exists_twist_hom (closed_neg hα)
  have hc : ∀ v, (fn (α v) : Dop k A) + fn ((-α) v) = 0 := by
    intro v
    rw [← fn_add, LinearMap.neg_apply, add_neg_cancel, fn_zero]
  have h1 : F.comp G = AlgHom.id k _ := by
    refine hom_ext (fun a => ?_) fun v => ?_
    · show F (G (fn a)) = fn a
      rw [hG, hF]
    · show F (G (vf v)) = vf v
      rw [hG', map_add, hF', hF, add_assoc, hc, add_zero]
  have h2 : G.comp F = AlgHom.id k _ := by
    refine hom_ext (fun a => ?_) fun v => ?_
    · show G (F (fn a)) = fn a
      rw [hF, hG]
    · show G (F (vf v)) = vf v
      rw [hF', map_add, hG', hG, add_assoc, add_comm (fn ((-α) v)), hc, add_zero]
  refine ⟨AlgEquiv.ofAlgHom F G h1 h2, ⟨hF, hF'⟩, fun τ hτ => ?_⟩
  have h3 : (τ : Dop k A →ₐ[k] Dop k A) = F :=
    hom_ext (fun a => (hτ.1 a).trans (hF a).symm) fun v => (hτ.2 v).trans (hF' v).symm
  exact AlgEquiv.ext fun x => DFunLike.congr_fun h3 x

lemma part2 (α β : Derivation k A A →ₗ[A] A) (σ τ : Dop k A ≃ₐ[k] Dop k A) (hσ : IsTwist α σ) (hτ : IsTwist β τ) :
    IsTwist (α + β) (σ.trans τ) := by
  refine ⟨fun a => ?_, fun v => ?_⟩
  · rw [AlgEquiv.trans_apply, hσ.1, hτ.1]
  · rw [AlgEquiv.trans_apply, hσ.2, map_add, hτ.1, hτ.2, LinearMap.add_apply, fn_add]
    abel

lemma part3 : ∃! ρ : Dop k A →ₐ[k] Module.End k A, IsStandard ρ := by
  obtain ⟨F, hF, hF'⟩ := exists_hom (k := k) (A := A) (B := Module.End k A) (fun a => LinearMap.mulLeft k a)
    (fun v => (v : A →ₗ[k] A))
    (fun c => LinearMap.ext fun s => by
      rw [LinearMap.mulLeft_apply, Module.algebraMap_end_apply, Algebra.smul_def])
    (fun a b => LinearMap.ext fun s => add_mul a b s)
    (fun a b => LinearMap.ext fun s => mul_assoc a b s)
    (fun v w => rfl) (fun a v => rfl)
    (fun v a => LinearMap.ext fun s => by
      show v (a * s) = a * v s + v a * s
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm s])
    (fun v w => LinearMap.ext fun s => by
      show v (w s) = w (v s) + ⁅v, w⁆ s
      rw [Derivation.commutator_apply]; ring)
  refine ⟨F, ⟨fun a s => by rw [hF]; rfl, fun v s => by rw [hF']; rfl⟩, fun ρ hρ => ?_⟩
  refine hom_ext (fun a => LinearMap.ext fun s => ?_) fun v => LinearMap.ext fun s => ?_
  · rw [hρ.1, hF]; rfl
  · rw [hρ.2, hF']; rfl

/-- Operators can be checked on generators. -/
lemma dop_induction {p : Dop k A → Prop} (h1 : ∀ a, p (fn a)) (h2 : ∀ v, p (vf v)) (h3 : ∀ x y, p x → p y → p (x + y))
    (h4 : ∀ x y, p x → p y → p (x * y)) (x : Dop k A) : p x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k A) x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, ← fn_const]
    exact h1 _
  | grade1 z =>
    rcases z with a | v
    · exact h1 a
    · exact h2 v
  | mul a b ha hb => rw [map_mul]; exact h4 _ _ ha hb
  | add a b ha hb => rw [map_add]; exact h3 _ _ ha hb

lemma dlog_closed (g : Aˣ) : Closed (dlog (k := k) g) := by
  have hinv : ∀ v : Derivation k A A, v ((g⁻¹ : Aˣ) : A) = -(((g⁻¹ : Aˣ) : A) * ((g⁻¹ : Aˣ) : A) * v g) := by
    intro v
    have h := v.leibniz (g : A) ((g⁻¹ : Aˣ) : A)
    rw [Units.mul_inv, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    have hg : ((g⁻¹ : Aˣ) : A) * (g : A) = 1 := Units.inv_mul g
    linear_combination (-((g⁻¹ : Aˣ) : A)) * h - v ((g⁻¹ : Aˣ) : A) * hg
  intro v w
  show ((g⁻¹ : Aˣ) : A) * ⁅v, w⁆ g = v (((g⁻¹ : Aˣ) : A) * w g) - w (((g⁻¹ : Aˣ) : A) * v g)
  rw [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz, hinv, hinv]
  simp only [smul_eq_mul]
  ring

lemma part4 {ρ : Dop k A →ₐ[k] Module.End k A} (hρ : IsStandard ρ) (g : Aˣ) (τ : Dop k A ≃ₐ[k] Dop k A)
    (hτ : IsTwist (dlog g) τ) (P : Dop k A) : ∀ s : A, ρ P (g * s) = g * ρ (τ P) s := by
  induction P using dop_induction with
  | h1 a => intro s; rw [hτ.1, hρ.1, hρ.1]; ring
  | h2 v =>
    intro s
    rw [hτ.2, map_add, LinearMap.add_apply, hρ.2, hρ.2, hρ.1, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    show (g : A) * v s + s * v g = g * (v s + ((g⁻¹ : Aˣ) : A) * v g * s)
    have hg : (g : A) * ((g⁻¹ : Aˣ) : A) = 1 := Units.mul_inv g
    linear_combination (-(v g * s)) * hg
  | h3 x y hx hy => intro s; rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy, mul_add]
  | h4 x y hx hy => intro s; rw [map_mul ρ x y, map_mul τ x y, map_mul ρ (τ x) (τ y), Module.End.mul_apply, Module.End.mul_apply, hy, hx]

lemma part5 {ρ : Dop k A →ₐ[k] Module.End k A} (hρ : IsStandard ρ) (ρ' : Dop k A →ₐ[k] Module.End k A)
    (h : ∀ a s, ρ' (fn a) s = a * s) :
    ∃! ω : Derivation k A A →ₗ[A] A, Closed ω ∧ ∀ τ : Dop k A ≃ₐ[k] Dop k A, IsTwist ω τ → ∀ P, ρ' P = ρ (τ P) := by
  let ω : Derivation k A A →ₗ[A] A :=
    { toFun := fun v => ρ' (vf v) 1
      map_add' := fun v w => by rw [vf_add, map_add, LinearMap.add_apply]
      map_smul' := fun a v => by
        rw [vf_smul, map_mul, Module.End.mul_apply, h, smul_eq_mul, RingHom.id_apply] }
  have hω : ∀ v s, ρ' (vf v) s = v s + ω v * s := by
    intro v s
    have h1 := congrArg (fun P => ρ' P 1) (vf_fn v s)
    simp only [map_mul, map_add, Module.End.mul_apply, LinearMap.add_apply, h, mul_one] at h1
    rw [h1]
    show s * ω v + v s = _
    ring
  have hcl : Closed ω := by
    intro v w
    have h1 := congrArg (fun P => ρ' P 1) (vf_vf v w)
    simp only [map_mul, map_add, Module.End.mul_apply, LinearMap.add_apply] at h1
    rw [hω w 1, hω v 1, Derivation.map_one_eq_zero, Derivation.map_one_eq_zero, hω, hω, hω ⁅v, w⁆ 1,
      Derivation.map_one_eq_zero] at h1
    simp only [mul_one, zero_add] at h1
    linear_combination -h1
  refine ⟨ω, ⟨hcl, fun τ hτ P => ?_⟩, ?_⟩
  · have e : ρ' = ρ.comp (τ : Dop k A →ₐ[k] Dop k A) := by
      refine hom_ext (fun a => LinearMap.ext fun s => ?_) fun v => LinearMap.ext fun s => ?_
      · show ρ' (fn a) s = ρ (τ (fn a)) s
        rw [hτ.1, h, hρ.1]
      · show ρ' (vf v) s = ρ (τ (vf v)) s
        rw [hτ.2, hω, map_add, LinearMap.add_apply, hρ.1, hρ.2]
    rw [e]; rfl
  · rintro ω' ⟨hc', h'⟩
    obtain ⟨τ, hτ, -⟩ := part1 hc'
    refine LinearMap.ext fun v => ?_
    have h1 := congrArg (fun F : Module.End k A => F 1) (h' τ hτ (vf v))
    simp only [hτ.2, map_add, LinearMap.add_apply, hρ.1, hρ.2, Derivation.map_one_eq_zero, zero_add, mul_one] at h1
    exact h1.symm

end OMA.P_mo_451292

open OMA.S_mo_451292 OMA.P_mo_451292 in
theorem OMA.solution : type_of% @OMA.S_mo_451292.main := by
  intro k A _ _ _
  refine ⟨fun α hα => part1 hα, ⟨⟨fun a => rfl, fun v => ?_⟩, part2⟩, part3, fun ρ hρ =>
    ⟨fun g => ⟨dlog_closed g, fun τ hτ P s => part4 hρ g τ hτ P s⟩, fun ρ' h => part5 hρ ρ' h⟩⟩
  rw [LinearMap.zero_apply, fn_zero, add_zero]
  rfl
