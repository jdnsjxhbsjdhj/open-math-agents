import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R3
/-!
# Quadratic coercivity from Northcott by integer division

Credit: @Rexarrior. Builds on the Kimi canonical-height work in #732773
and the arbitrary-independent-family formulation from #146167.

Fix M larger than every coefficient in a bounded canonical-height box.
Divide the coordinates of M times the point by its i-th coefficient k.
The remainder has height at most D k². If the original height was at
most k²/M², the quotient would have bounded height and i-th coordinate
exactly M, a contradiction. This rounds a rational direction directly
and needs no positivity assumption on a real extension of the form.
-/

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R3

namespace IntegerRounding

variable {A : Type*} [AddCommGroup A]

theorem coercive {g : A → ℝ} (hn : ∀ x, 0 ≤ g x)
    (hq : ∀ x y, g (x+y) + g (x-y) = 2 * (g x + g y))
    (hf : ∀ B : ℝ, {x | g x ≤ B}.Finite) {d : ℕ} (v : Fin d → A)
    (hv : LinearIndependent ℤ v) :
    ∃ α : ℝ, 0 < α ∧ ∀ (n : Fin d → ℤ) (i : Fin d),
      α * (n i : ℝ)^2 ≤ g (∑ j, n j • v j) := by
  let f (z : Fin d → ℤ) := ∑ j, z j • v j
  have inj : Function.Injective f :=
    fun z w e => funext (Fintype.linearIndependent_iffₛ.mp hv z w e)
  obtain ⟨D,hD,hbox⟩ := round_box hn hq v
  let S := f ⁻¹' {x | g x ≤ 2 * (1 + D)}
  have fs : S.Finite := (hf _).preimage inj.injOn
  obtain ⟨b,hb⟩ := ((fs.prod (Set.finite_univ (α := Fin d))).image
    (fun p => p.1 p.2)).bddAbove
  let M := max b 0 + 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  refine ⟨1 / (M : ℝ)^2, by positivity, fun n i => ?_⟩
  by_cases hk : n i = 0
  · simpa only [hk, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using hn (f n)
  by_contra! hsmall
  let k := n i
  have hkp : 0 < (k : ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hk)
  let a (j : Fin d) := M * n j
  let q (j : Fin d) := a j / k
  have e : f a = M • f n := by simp only [f, a, Finset.smul_sum, mul_smul]
  have hs : g (f a) ≤ (k : ℝ)^2 := by
    rw [e, quad_int hq]
    apply le_of_lt
    rw [mul_comm, ← lt_div_iff₀ (by positivity)]
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul, f, k] using hsmall
  have hr : g (f a - k • f q) ≤ D * (k : ℝ)^2 := hbox k hk a
  have hqS : q ∈ S := by
    change g (f q) ≤ 2 * (1+D)
    apply le_of_mul_le_mul_left _ hkp
    have ep := hq (f a) (f a - k • f q)
    rw [sub_sub_cancel, quad_int hq] at ep
    linarith [hn (f a + (f a - k • f q))]
  have lo : q i ≤ b := hb ⟨(q,i),⟨hqS,Set.mem_univ _⟩,rfl⟩
  have hi : q i = M := Int.mul_ediv_cancel M hk
  exact (show b < M by dsimp [M]; omega).not_ge (hi ▸ lo)

theorem shift {g : A → ℝ} (hq : ∀ x y, g (x+y) + g (x-y) = 2 * (g x + g y))
    (x t : A) (ht : ∃ m : ℤ, m ≠ 0 ∧ m • t = 0) : g (x+t) = g x := by
  obtain ⟨m,hm,e⟩ := ht
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (m : ℝ) ≠ 0 by exact_mod_cast hm))
  rw [← quad_int hq, ← quad_int hq, smul_add, e, add_zero]

end IntegerRounding

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R3.H2 := by
  intro E _ d v hv
  let h (x : E.Point) := Height.logHeight x.xRep
  obtain ⟨C,hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law E
  obtain ⟨g,hn,hq,D,hD,hd⟩ :=
    exists_canonical h (fun x => Height.logHeight_nonneg _) hC
  have hf (B : ℝ) : {x | g x ≤ B}.Finite := by
    apply (finite_logHeight_le (W := E) inferInstance (B+D)).subset
    intro x hx
    change g x ≤ B at hx
    change h x ≤ B+D
    linarith [(abs_le.mp (hd x)).1]
  obtain ⟨α,hα,hbound⟩ := IntegerRounding.coercive hn hq hf v hv
  refine ⟨α,D,hα,hD,fun n t ht i => ?_⟩
  let x := ∑ j, n j • v j
  have e := (abs_le.mp (hd (x+t))).2
  rw [IntegerRounding.shift hq x t ht] at e
  change α * (n i : ℝ)^2 - D ≤ h (x+t)
  have he : α * (n i : ℝ)^2 ≤ g x := hbound n i
  linarith

