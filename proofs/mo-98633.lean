import OMAStatements.S_mo_98633
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_98633 TensorProduct

lemma exp_lT {U W : Type} [AddCommGroup U] [AddCommGroup W] [Module ℚ U] [Module ℚ W]
    (F : Module.End ℚ W) (hF : IsNilpotent F) :
    IsNilpotent.exp (A := Module.End ℚ (U ⊗[ℚ] W)) (F.lTensor U)
      = (IsNilpotent.exp F).lTensor U :=
  (hF.map_exp (Module.End.lTensorAlgHom ℚ W U)).symm

lemma exp_rT {U W : Type} [AddCommGroup U] [AddCommGroup W] [Module ℚ U] [Module ℚ W]
    (F : Module.End ℚ U) (hF : IsNilpotent F) :
    IsNilpotent.exp (A := Module.End ℚ (U ⊗[ℚ] W)) (F.rTensor W)
      = (IsNilpotent.exp F).rTensor W :=
  (hF.map_exp (Module.End.rTensorAlgHom ℚ U W)).symm

variable {B V : Type} [CommRing B] [Algebra ℚ B] [AddCommGroup V] [Module B V] [Module ℚ V]
  {n : ℕ}

lemma field_apply (h : Fin n → B) (N : Fin n → Module.End ℚ V) (v : V) :
    field h N v = ∑ i, h i • N i v := by
  simp [field, LinearMap.sum_apply]

lemma pullback_apply (D : Fin n → Derivation ℚ B B) (h : Fin n → B) (f : B) :
    pullback D h f = ∑ i, h i * D i f := by
  simp [pullback, LinearMap.sum_apply]

lemma pullback_eq (D : Fin n → Derivation ℚ B B) (h : Fin n → B) :
    pullback D h = field h (fun i => (D i).toLinearMap) := by
  ext f
  rw [pullback_apply, field_apply]
  rfl

lemma field_single (e : B) (i : Fin n) (N : Fin n → Module.End ℚ V) (v : V) :
    field (Pi.single i e) N v = e • N i v := by
  rw [field_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

lemma field_commute (N : Fin n → Module.End ℚ V) (hc : ∀ i j, Commute (N i) (N j))
    (h k : Fin n → B) (hh : ∀ i j v, N i (h j • v) = h j • N i v)
    (hk : ∀ i j v, N i (k j • v) = k j • N i v) : Commute (field h N) (field k N) := by
  unfold field
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  refine LinearMap.ext fun v => ?_
  have h1 : N i (N j v) = N j (N i v) := LinearMap.congr_fun (hc i j).eq v
  change h i • N i (k j • N j v) = k j • N j (h i • N i v)
  rw [hk, hh, h1, smul_comm]

lemma field_nil (N : Fin n → Module.End ℚ V) (hc : ∀ i j, Commute (N i) (N j))
    (h : Fin n → B) (hn : ∀ i, IsNilpotent (h i))
    (hh : ∀ i j v, N i (h j • v) = h j • N i v) : IsNilpotent (field h N) := by
  unfold field
  refine Commute.isNilpotent_sum (fun i _ => ?_) (fun i j _ _ => ?_)
  · obtain ⟨m, hm⟩ := hn i
    refine ⟨m, ?_⟩
    have key : ∀ (m : ℕ) (v : V),
        (((DistribSMul.toLinearMap ℚ V (h i)).comp (N i)) ^ m) v = (h i) ^ m • (N i ^ m) v := by
      intro m
      induction m with
      | zero => intro v; simp
      | succ m ih =>
        intro v
        have hp : ∀ (m : ℕ) (w : V), (N i) (h i ^ m • w) = h i ^ m • N i w := by
          intro m
          induction m with
          | zero => intro w; simp
          | succ m ih => intro w; rw [pow_succ, mul_smul, ih, hh, mul_smul]
        rw [pow_succ', pow_succ' (N i), Module.End.mul_apply, Module.End.mul_apply, ih]
        change h i • N i (h i ^ m • (N i ^ m) v) = _
        rw [hp, smul_smul, pow_succ']
    refine LinearMap.ext fun v => ?_
    rw [key, hm]
    simp
  · refine LinearMap.ext fun v => ?_
    have h1 : N i (N j v) = N j (N i v) := LinearMap.congr_fun (hc i j).eq v
    change h i • N i (h j • N j v) = h j • N j (h i • N i v)
    rw [hh, hh, h1, smul_comm]

lemma exp_leibniz [IsScalarTower ℚ B V] (P : Module.End ℚ B) (F : Module.End ℚ V)
    (hP : IsNilpotent P) (hF : IsNilpotent F)
    (hl : ∀ f v, F (f • v) = P f • v + f • F v) (f : B) (v : V) :
    IsNilpotent.exp F (f • v) = IsNilpotent.exp P f • IsNilpotent.exp F v := by
  let L : Module.End ℚ (B ⊗[ℚ] V) := F.lTensor B
  let R : Module.End ℚ (B ⊗[ℚ] V) := P.rTensor V
  have hL : IsNilpotent L := hF.map (Module.End.lTensorAlgHom ℚ V B)
  have hR : IsNilpotent R := hP.map (Module.End.rTensorAlgHom ℚ B V)
  have hc : Commute R L := by
    refine TensorProduct.ext' fun x y => ?_
    simp [L, R]
  let m : B ⊗[ℚ] V →ₗ[ℚ] V := TensorProduct.lift (Algebra.lsmul ℚ ℚ V).toLinearMap
  have hm : ∀ x y, m (x ⊗ₜ y) = x • y := fun x y => by simp [m]
  have h1 : IsNilpotent.exp F ∘ₗ m = m ∘ₗ IsNilpotent.exp (R + L) := by
    apply Module.End.commute_exp_left_of_commute (hc.isNilpotent_add hR hL) hF
    refine TensorProduct.ext' fun x y => ?_
    simp [L, R, hm, hl]
  have h2 : IsNilpotent.exp L = (IsNilpotent.exp F).lTensor B := exp_lT F hF
  have h3 : IsNilpotent.exp R = (IsNilpotent.exp P).rTensor V := exp_rT P hP
  have h4 := LinearMap.congr_fun h1 (f ⊗ₜ v)
  rw [IsNilpotent.exp_add_of_commute hc hR hL, h2, h3] at h4
  simpa [hm] using h4

lemma transport_single (D : Fin n → Derivation ℚ B B) (N : Fin n → Module.End ℚ V)
    (hl : ∀ i (f : B) (v : V), N i (f • v) = D i f • v + f • N i v)
    (e : B) (i : Fin n) (v : V) (he : e * e = 0) :
    transport (Pi.single i e) N v = v + e • N i v := by
  have h1 : e * D i e = 0 := by
    have h := congrArg (D i) he
    rw [Derivation.leibniz, map_zero, smul_eq_mul, ← two_smul ℚ] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have h2 : field (Pi.single i e) N ^ 2 = 0 := by
    refine LinearMap.ext fun w => ?_
    rw [pow_two, Module.End.mul_apply, field_single, field_single, hl, smul_add, smul_smul,
      smul_smul, h1, he]
    simp
  rw [transport, IsNilpotent.exp_eq_sum h2]
  simp [Finset.sum_range_succ, field_single]

end OMA_Helpers

open OMA.S_mo_98633 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_98633.main := by
  intro B V _ _ _ _ _ _ n D N hl hD
  have hcon : ∀ h : Fin n → B, Displacement D h → ∀ i j (v : V),
      N i (h j • v) = h j • N i v := by
    intro h hh i j v
    rw [hl, hh.2, zero_smul, zero_add]
  refine ⟨fun hc => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro h k hh hk
    have hadd : field (h + k) N = field h N + field k N := by
      refine LinearMap.ext fun v => ?_
      simp [field_apply, add_smul, Finset.sum_add_distrib]
    rw [transport, hadd]
    exact IsNilpotent.exp_add_of_commute
      (field_commute N hc h k (hcon h hh) (hcon k hk))
      (field_nil N hc h hh.1 (hcon h hh)) (field_nil N hc k hk.1 (hcon k hk))
  · have h0 : field (0 : Fin n → B) N = 0 := by
      refine LinearMap.ext fun v => ?_
      simp [field_apply]
    rw [transport, h0, IsNilpotent.exp_zero]
  · intro h hh f v
    refine exp_leibniz _ _ ?_ (field_nil N hc h hh.1 (hcon h hh)) ?_ f v
    · rw [pullback_eq]
      refine field_nil _ hD h hh.1 fun i j v => ?_
      change D i (h j * v) = h j * D i v
      rw [Derivation.leibniz, hh.2]
      simp
    · intro f v
      simp only [field_apply, pullback_apply, hl, smul_add, Finset.sum_add_distrib,
        Finset.sum_smul, Finset.smul_sum, smul_smul]
      simp only [mul_comm]
  · intro e i v he
    exact transport_single D N hl e i v he
  · intro e d i j v he hd hDe hDd
    simp only [transport_single D N hl _ _ _ he, transport_single D N hl _ _ _ hd, map_add, hl,
      hDe, hDd, zero_smul, zero_add, smul_add, smul_sub, smul_smul]
    rw [mul_comm d e]
    abel
  · intro M φ hN hM hφ h hn _ _ h1 h2 v
    have key := Module.End.commute_exp_left_of_commute (R := ℚ) (g := φ.restrictScalars ℚ)
      (field_nil N hN h hn h1) (field_nil M hM h hn h2) (by
        refine LinearMap.ext fun w => ?_
        simp [field_apply, hφ])
    exact (LinearMap.congr_fun key v).symm
