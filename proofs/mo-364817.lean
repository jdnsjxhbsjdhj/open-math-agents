import OMAStatements.S_mo_364817

open OMA.S_mo_364817

namespace OMA.P_mo_364817

open Polynomial

variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma separate (f g : Module.Dual ℂ V) (hf : f ≠ 0)
    (hg : ∀ c : ℂ, g ≠ c • f) : ∃ x, f x = 0 ∧ g x ≠ 0 := by
  by_contra! h
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra! hf'
    exact hf (LinearMap.ext fun y => hf' y)
  apply hg (g y / f y)
  ext x
  have hz := h (f y • x - f x • y) (by
    simp only [map_sub, map_smul, smul_eq_mul]
    ring)
  simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hz
  change g x = g y / f y * f x
  field_simp
  linear_combination hz

lemma powerRelation {ι : Type} [DecidableEq ι] (e : ι → Module.Dual ℂ V)
    (sep : ∀ i j, i ≠ j → ∃ x, e j x = 0 ∧ e i x ≠ 0)
    (hne : ∀ i, e i ≠ 0) (m : ℕ) (s : Finset ι) (hs : s.card ≤ m + 1)
    (c : ι → ℂ) (h : ∀ v, ∑ i ∈ s, c i * (e i v) ^ m = 0)
    (i : ι) (hi : i ∈ s) : c i = 0 := by
  induction m generalizing s c with
  | zero =>
    have hc := Finset.eq_of_card_le_one_of_sum_eq (by simpa using hs) (h 0) i hi
    simpa using hc
  | succ m ih =>
    by_cases hc : s.card ≤ 1
    · obtain ⟨v, hv⟩ : ∃ v, e i v ≠ 0 := by
        by_contra! hv
        exact hne i (LinearMap.ext fun v => hv v)
      exact (mul_eq_zero.mp (Finset.eq_of_card_le_one_of_sum_eq hc (h v) i hi)).resolve_right
        (pow_ne_zero _ hv)
    obtain ⟨j, hj, hij⟩ : ∃ j ∈ s, i ≠ j := by
      by_contra! hn
      apply hc
      exact Finset.card_le_one.2 fun a ha b hb => (hn a ha).symm.trans (hn b hb)
    obtain ⟨x, hxj, hxi⟩ := sep i j hij
    have hd (v : V) : ∑ k ∈ s, (c k * (m + 1 : ℂ) * e k x) * (e k v) ^ m = 0 := by
      let p (k : ι) : ℂ[X] := C (e k v) + C (e k x) * X
      have hp : ∑ k ∈ s, C (c k) * p k ^ (m + 1) = 0 := by
        apply Polynomial.funext
        intro t
        simpa [p, eval_finsetSum, map_add, map_smul, smul_eq_mul, mul_comm t] using h (v + t • x)
      have ht := congrArg (fun q : ℂ[X] => (derivative q).eval 0) hp
      change (derivative (∑ k ∈ s, C (c k) * p k ^ (m + 1))).eval 0 = _ at ht
      rw [map_sum, eval_finsetSum] at ht
      simp only [derivative_zero, eval_zero] at ht
      rw [← ht]
      apply Finset.sum_congr rfl
      intro k hk
      simp [p, derivative_C_mul, derivative_pow_succ, derivative_add, derivative_C,
        derivative_C_mul_X]
      ring
    have hs' : (s.erase j).card ≤ m + 1 := by
      rw [Finset.card_erase_of_mem hj]
      omega
    have hr (v : V) :
        ∑ k ∈ s.erase j, (c k * (m + 1 : ℂ) * e k x) * (e k v) ^ m = 0 := by
      have he := Finset.sum_erase_add s
        (fun k => (c k * (m + 1 : ℂ) * e k x) * (e k v) ^ m) hj
      simpa [hxj, hd v] using he
    have hz := ih (s.erase j) hs' (fun k => c k * (m + 1 : ℂ) * e k x)
      hr (Finset.mem_erase.2 ⟨hij, hi⟩)
    have hm : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hxi)).resolve_right hm

end OMA.P_mo_364817

open OMA.P_mo_364817

theorem OMA.solution : type_of% @OMA.S_mo_364817.main := by
  classical
  intro V _ _ _ n e hne hprop
  have sep (i j : Fin n) (hij : i ≠ j) : ∃ x, e j x = 0 ∧ e i x ≠ 0 :=
    separate (e j) (e i) (hne j) (hprop i j hij)
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c h i
    obtain ⟨v, hv, hvi⟩ :=
      Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (LinearMap.ker (e i))
        (fun j : {j : Fin n // j ≠ i} => e j) (fun j => by
          obtain ⟨x, hx, hx'⟩ := sep j i j.property
          exact ⟨x, LinearMap.mem_ker.2 hx, hx'⟩)
    have hz : ∑ k : Fin n, c k * (∏ j ∈ Finset.univ.erase k, e j v) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun h v
    rw [Finset.sum_eq_single i] at hz
    · exact (mul_eq_zero.mp hz).resolve_right (Finset.prod_ne_zero_iff.2 fun j hj =>
        hvi ⟨j, (Finset.mem_erase.1 hj).1⟩)
    · intro k hk hki
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hki, Finset.mem_univ _⟩)
        (LinearMap.mem_ker.1 hv), mul_zero]
    · simp
  · rw [Fintype.linearIndependent_iff]
    intro c h i
    apply powerRelation e sep hne (n - 1) Finset.univ (by simp; omega) c _ i (Finset.mem_univ _)
    intro v
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun h v
