import OMAStatements.S_mo_431208
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_431208

section
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {x d : Module.End k V}

lemma comm (h : Supported x d) (v : V) : x (d v) = d (x v) - v := by
  have := congrArg (fun f : Module.End k V => f v) h.1
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply] at this
  nth_rw 3 [← this]
  abel

lemma x_dpow (h : Supported x d) (u : V) (hu : x u = 0) (n : ℕ) :
    x ((d ^ (n + 1)) u) = -((n : k) + 1) • (d ^ n) u := by
  induction n with
  | zero => simp [comm h, hu]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, comm h, ih, map_smul, ← Module.End.mul_apply,
      ← pow_succ']
    push_cast
    module

lemma xpow_d (h : Supported x d) (v : V) (n : ℕ) :
    (x ^ (n + 1)) (d v) = d ((x ^ (n + 1)) v) - ((n : k) + 1) • (x ^ n) v := by
  induction n with
  | zero => simp [comm h]
  | succ n ih =>
    have h1 : ∀ (m : ℕ) (w : V), (x ^ (m + 1)) w = x ((x ^ m) w) := fun m w => by
      rw [pow_succ', Module.End.mul_apply]
    rw [h1 (n + 1) (d v), ih, map_sub, comm h, map_smul, ← h1, ← h1]
    push_cast
    module

/-- the comparison map -/
noncomputable def E (x d : Module.End k V) : (ℕ →₀ LinearMap.ker x) →ₗ[k] V :=
  Finsupp.lsum k (fun n => (d ^ n) ∘ₗ (LinearMap.ker x).subtype)

lemma E_single (n : ℕ) (u : LinearMap.ker x) : E x d (Finsupp.single n u) = (d ^ n) u.1 := by
  simp [E]

/-- antiderivative -/
noncomputable def S (K : Type) [AddCommGroup K] [Module k K] : (ℕ →₀ K) →ₗ[k] (ℕ →₀ K) :=
  Finsupp.lsum k (fun n => (-((n : k) + 1)⁻¹) • Finsupp.lsingle (n + 1))

/-- shift -/
noncomputable def T (K : Type) [AddCommGroup K] [Module k K] : Module.End k (ℕ →₀ K) :=
  Finsupp.lsum k (fun n => (-(n : k)) • Finsupp.lsingle (n - 1))

lemma S_single (K : Type) [AddCommGroup K] [Module k K] (n : ℕ) (u : K) :
    S (k := k) K (Finsupp.single n u) = (-((n : k) + 1)⁻¹) • Finsupp.single (n + 1) u := by
  simp [S]

lemma T_single (K : Type) [AddCommGroup K] [Module k K] (n : ℕ) (u : K) :
    T (k := k) K (Finsupp.single n u) = (-(n : k)) • Finsupp.single (n - 1) u := by
  simp [T]

lemma E_S [CharZero k] (h : Supported x d) (f : ℕ →₀ LinearMap.ker x) :
    x (E x d (S (k := k) _ f)) = E x d f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single n u =>
    have hn : (n : k) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [S_single, map_smul, map_smul, E_single, E_single, x_dpow h _ u.2, smul_smul]
    rw [show -((n : k) + 1)⁻¹ * -((n : k) + 1) = 1 by field_simp, one_smul]

lemma E_T (h : Supported x d) (f : ℕ →₀ LinearMap.ker x) :
    E x d (T (k := k) _ f) = x (E x d f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single n u =>
    rw [T_single, map_smul, E_single, E_single]
    cases n with
    | zero => simp
    | succ n => rw [x_dpow h _ u.2]; simp

lemma S_T [CharZero k] (K : Type) [AddCommGroup K] [Module k K] (f : ℕ →₀ K) :
    S (k := k) K (T (k := k) K f) + Finsupp.single 0 (f 0) = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, Finsupp.add_apply, Finsupp.single_add, add_add_add_comm, hf, hg]
  | single n u =>
    rw [T_single, map_smul, S_single]
    cases n with
    | zero => simp
    | succ n =>
      have hn : (n : k) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      rw [Nat.add_sub_cancel, smul_smul]
      push_cast
      rw [show -((n : k) + 1) * -((n : k) + 1)⁻¹ = 1 by field_simp, one_smul]
      simp

lemma T_nil (K : Type) [AddCommGroup K] [Module k K] (f : ℕ →₀ K) :
    ∃ N : ℕ, ((T (k := k) K) ^ N) f = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨a + b, ?_⟩
    have h1 : ((T (k := k) K) ^ (a + b)) f = 0 := by
      rw [add_comm, pow_add, Module.End.mul_apply, ha, map_zero]
    have h2 : ((T (k := k) K) ^ (a + b)) g = 0 := by
      rw [pow_add, Module.End.mul_apply, hb, map_zero]
    rw [map_add, h1, h2, add_zero]
  | single n u =>
    refine ⟨n + 1, ?_⟩
    induction n with
    | zero => simp [T_single]
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, T_single, map_smul, Nat.add_sub_cancel, ih, smul_zero]

lemma E_inj [CharZero k] (h : Supported x d) : Function.Injective (E x d) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨N, hN⟩ := T_nil (k := k) _ f
  induction N generalizing f with
  | zero => simpa using hN
  | succ N ih =>
    have h1 : T (k := k) _ f = 0 := by
      apply ih
      · rw [E_T h, hf, map_zero]
      · rwa [pow_succ, Module.End.mul_apply] at hN
    have h2 := S_T (k := k) _ f
    rw [h1, map_zero, zero_add] at h2
    rw [← h2, E_single] at hf
    have h3 : f 0 = 0 := Subtype.ext (by simpa using hf)
    rw [← h2, h3, Finsupp.single_zero]

lemma E_surj [CharZero k] (h : Supported x d) : Function.Surjective (E x d) := by
  intro v
  obtain ⟨n, hn⟩ := h.2 v
  induction n generalizing v with
  | zero => exact ⟨0, by simpa using hn.symm⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih (x v) (by rwa [pow_succ, Module.End.mul_apply] at hn)
    have hk : v - E x d (S (k := k) _ g) ∈ LinearMap.ker x := by
      rw [LinearMap.mem_ker, map_sub, E_S h, hg, sub_self]
    refine ⟨S (k := k) _ g + Finsupp.single 0 ⟨_, hk⟩, ?_⟩
    rw [map_add, E_single]
    simp

lemma x_surj [CharZero k] (h : Supported x d) : Function.Surjective x := by
  intro v
  obtain ⟨g, rfl⟩ := E_surj h v
  exact ⟨_, E_S h g⟩

end

lemma fin_kill {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (s : Finset R)
    (hs : ∀ r ∈ s, ∀ m : M, ∃ n : ℕ, r ^ n • m = 0) (hM : ∃ m : M, m ≠ 0) :
    ∃ m : M, m ≠ 0 ∧ ∀ r ∈ s, r • m = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s _ ih =>
    obtain ⟨m, hm, hk⟩ := ih fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hex := hs a (Finset.mem_insert_self a s) m
    have h1 := Nat.find_spec hex
    have h2 : ∀ j < Nat.find hex, ¬ a ^ j • m = 0 := fun j hj => Nat.find_min hex hj
    generalize Nat.find hex = n at h1 h2
    cases n with
    | zero => exact absurd (by simpa using h1) hm
    | succ n =>
      refine ⟨a ^ n • m, h2 n (Nat.lt_succ_self n), fun r hr => ?_⟩
      rcases Finset.mem_insert.1 hr with rfl | hr
      · rwa [smul_smul, ← pow_succ']
      · rw [smul_comm, hk r hr, smul_zero]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_431208.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ _ V _ _ x d h
    exact ⟨x_surj h, LinearEquiv.ofBijective (E x d) ⟨E_inj h, E_surj h⟩,
      fun n u => E_single n u⟩
  · intro k _ _ U V W _ _ _ _ _ _ xU dU xV dV xW dW hU hV hW f g fx fd gx gd gf
    constructor
    · intro H v hv hg
      obtain ⟨u, hu⟩ := H v hg
      obtain ⟨n, hn⟩ := hU.2 u
      replace hn : (xU ^ (n + 1)) u = 0 := by
        rw [pow_succ', Module.End.mul_apply, hn, map_zero]
      induction n generalizing u with
      | zero => exact ⟨u, by simpa using hn, hu⟩
      | succ n ih =>
        have hc : (n : k) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
        have key : (xU ^ (n + 1)) (u + ((n : k) + 1)⁻¹ • dU (xU u)) = 0 := by
          rw [map_add, map_smul, xpow_d hU, ← Module.End.mul_apply (xU ^ (n + 1)), ← pow_succ, hn,
            ← Module.End.mul_apply (xU ^ n), ← pow_succ, map_zero, zero_sub, smul_neg, smul_smul,
            inv_mul_cancel₀ hc, one_smul, add_neg_cancel]
        refine ih (u + ((n : k) + 1)⁻¹ • dU (xU u)) ?_ key
        rw [map_add, map_smul, fd, fx, hu, hv, map_zero, smul_zero, add_zero]
    · intro H v hg
      obtain ⟨n, hn⟩ := hV.2 v
      induction n generalizing v with
      | zero => exact ⟨0, by simpa using hn.symm⟩
      | succ n ih =>
        obtain ⟨u', hu'⟩ := ih (xV v) (by rw [gx, hg, map_zero])
          (by rwa [pow_succ, Module.End.mul_apply] at hn)
        obtain ⟨u, rfl⟩ := x_surj hU u'
        obtain ⟨w, -, hw⟩ := H (v - f u) (by rw [map_sub, ← fx, hu', sub_self])
          (by rw [map_sub, hg, gf, sub_self])
        exact ⟨w + u, by rw [map_add, hw, sub_add_cancel]⟩
  · intro R M _ _ _ s hs hM
    obtain ⟨m, hm, hk⟩ := fin_kill s hs hM
    refine ⟨m, hm, fun r hr => ?_⟩
    induction hr using Submodule.span_induction with
    | mem r hr => exact hk r hr
    | zero => exact zero_smul _ _
    | add a b _ _ ha hb => rw [add_smul, ha, hb, add_zero]
    | smul a b _ hb => rw [smul_eq_mul, mul_smul, hb, smul_zero]
