import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Proof of HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @drdedge

/-!
# Hensel lifting onto the smooth locus

Let `(u, w)` be a nonsingular point of the reduced curve. One partial derivative is
nonzero there, say the one in `y`. Lift `u` to an integral `x` that inertia fixes
(a Teichmüller lift: `k` is finite, so `u ^ m = 1` with `m` prime to `p`). Then `w`
is a simple root of the reduced quadratic in `y`.

Elements with a residue form a subring, and residues give a ring map on it. Roots
of a monic polynomial with such coefficients have residues too (clear a common
denominator and use integrality), so the reduction of the polynomial is the product
of `X - z̄` over its roots `z`. Hence the quadratic has exactly one root `y` with
residue `w`. Inertia fixes the quadratic and preserves residues, so it fixes `y`.
The point `(x, y)` lies in the identity component and reduces to `(u, w)`. The case
of the `x`-derivative uses the cubic in `x` in the same way.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2

section
open Polynomial
open scoped Classical

variable {L K : Type} [Field L] [Field K]

section
variable {B : Subalgebra ℤ L} {ψ : B →+* K}

lemma rAdd {z z' : L} {u u' : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u)
    (h' : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z' = a.val ∧ ψ a = ψ b * u') :
    ∃ a b : B, ψ b ≠ 0 ∧ b.val * (z + z') = a.val ∧ ψ a = ψ b * (u + u') := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
  · simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
    linear_combination b'.val * e + b.val * e'
  · simp only [map_add, map_mul]
    linear_combination ψ b' * f + ψ b * f'

lemma rMul {z z' : L} {u u' : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u)
    (h' : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z' = a.val ∧ ψ a = ψ b * u') :
    ∃ a b : B, ψ b ≠ 0 ∧ b.val * (z * z') = a.val ∧ ψ a = ψ b * (u * u') := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
  · simp only [Subalgebra.coe_mul]
    linear_combination (b'.val * z') * e + a.val * e'
  · simp only [map_mul]
    linear_combination ψ a' * f + (ψ b * u) * f'

lemma rNeg {z : L} {u : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u) :
    ∃ a b : B, ψ b ≠ 0 ∧ b.val * (-z) = a.val ∧ ψ a = ψ b * (-u) := by
  obtain ⟨a, b, hb, e, f⟩ := h
  refine ⟨-a, b, hb, ?_, ?_⟩
  · simp only [Subalgebra.coe_neg]
    linear_combination -e
  · rw [map_neg]
    linear_combination -f

lemma rUniq {z : L} {u u' : K}
    (h : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u)
    (h' : ∃ a b : B, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * u') : u = u' := by
  obtain ⟨a, b, hb, e, f⟩ := h
  obtain ⟨a', b', hb', e', f'⟩ := h'
  have hB : a * b' = b * a' := Subtype.ext (by
    simp only [Subalgebra.coe_mul]
    linear_combination b'.val * e.symm - b.val * e'.symm)
  have hK := congrArg ψ hB
  simp only [map_mul] at hK
  have : ψ b * ψ b' * (u - u') = 0 := by linear_combination (-ψ b') * f + ψ b * f' + hK
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 (mul_ne_zero hb hb')
  · exact sub_eq_zero.mp h0

end

variable (ψ : integralClosure ℤ L →+* K)

/-- The elements with a residue: the local ring at the kernel of `ψ`. -/
def Rg : Subring L where
  carrier := {z | ∃ u : K, ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * z = a.val ∧
    ψ a = ψ b * u}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, rMul h h'⟩
  one_mem' := ⟨1, 1, 1, by simp, by simp, by simp⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, rAdd h h'⟩
  zero_mem' := ⟨0, 0, 1, by simp, by simp, by simp⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, rNeg h⟩

lemma mem_Rg {z : L} : z ∈ Rg ψ ↔ ∃ u : K, ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧
    b.val * z = a.val ∧ ψ a = ψ b * u := Iff.rfl

/-- The residue of an element of `Rg`. -/
noncomputable def phiF (z : Rg ψ) : K := ((mem_Rg ψ).mp z.2).choose

lemma phiF_spec (z : Rg ψ) : ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * z.val = a.val ∧
    ψ a = ψ b * phiF ψ z := ((mem_Rg ψ).mp z.2).choose_spec

lemma phiF_eq (z : Rg ψ) {t : K} (h : ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧
    b.val * z.val = a.val ∧ ψ a = ψ b * t) : phiF ψ z = t := rUniq (phiF_spec ψ z) h

/-- The residue map on `Rg`. -/
noncomputable def phi : Rg ψ →+* K where
  toFun := phiF ψ
  map_one' := phiF_eq ψ 1 ⟨1, 1, by simp, by simp, by simp⟩
  map_mul' x y := phiF_eq ψ (x * y) (rMul (phiF_spec ψ x) (phiF_spec ψ y))
  map_zero' := phiF_eq ψ 0 ⟨0, 1, by simp, by simp, by simp⟩
  map_add' x y := phiF_eq ψ (x + y) (rAdd (phiF_spec ψ x) (phiF_spec ψ y))

lemma root_mem (f : L[X]) (hf : f.Monic) (hc : ∀ i, f.coeff i ∈ Rg ψ) (z : L)
    (hz : f.IsRoot z) : z ∈ Rg ψ := by
  have hb : ∀ i, ∃ b : integralClosure ℤ L, ψ b ≠ 0 ∧
      b.val * f.coeff i ∈ integralClosure ℤ L := by
    intro i
    obtain ⟨_, a, b, hb, e, -⟩ := hc i
    exact ⟨b, hb, e ▸ a.2⟩
  choose b hb0 hbi using hb
  let s := ∏ i ∈ Finset.range (f.natDegree + 1), b i
  have hs0 : ψ s ≠ 0 := by
    simp only [s, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hb0 i
  have hsc : ∀ i, s.val * f.coeff i ∈ integralClosure ℤ L := by
    intro i
    by_cases hi : i ∈ Finset.range (f.natDegree + 1)
    · have e : s = b i * ∏ j ∈ (Finset.range (f.natDegree + 1)).erase i, b j :=
        (Finset.mul_prod_erase _ _ hi).symm
      have e2 : s.val * f.coeff i =
          (∏ j ∈ (Finset.range (f.natDegree + 1)).erase i, b j).val * ((b i).val * f.coeff i) := by
        rw [e, Subalgebra.coe_mul]; ring
      rw [e2]
      exact mul_mem (Subtype.prop _) (hbi i)
    · have : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by simp at hi; omega)
      rw [this, mul_zero]
      exact zero_mem _
  have hl : scaleRoots f s.val ∈ lifts (algebraMap (integralClosure ℤ L) L) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    rw [coeff_scaleRoots]
    have hm : f.coeff j * s.val ^ (f.natDegree - j) ∈ integralClosure ℤ L := by
      by_cases hj : j < f.natDegree
      · obtain ⟨m, hm⟩ : ∃ m, f.natDegree - j = m + 1 := ⟨f.natDegree - j - 1, by omega⟩
        rw [hm, pow_succ]
        have : f.coeff j * (s.val ^ m * s.val) = s.val ^ m * (s.val * f.coeff j) := by ring
        rw [this]
        exact mul_mem (pow_mem s.2 _) (hsc j)
      · by_cases hj' : j = f.natDegree
        · rw [hj', ← leadingCoeff, hf.leadingCoeff, Nat.sub_self, pow_zero, mul_one]
          exact one_mem _
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
          exact zero_mem _
    exact ⟨⟨_, hm⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hl ((monic_scaleRoots_iff _).2 hf)
  have hint : IsIntegral (integralClosure ℤ L) (s.val * z) := by
    refine ⟨q, hqm, ?_⟩
    rw [← eval_map, hq, scaleRoots_eval_mul, hz.eq_zero, mul_zero]
  have hint' : IsIntegral ℤ (s.val * z) := isIntegral_trans _ hint
  refine ⟨ψ ⟨_, hint'⟩ / ψ s, ⟨_, hint'⟩, s, hs0, rfl, ?_⟩
  rw [mul_div_cancel₀ _ hs0]

lemma factor [IsAlgClosed L] (f : L[X]) (g : K[X]) (hf : f.Monic)
    (hc : ∀ i, ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * f.coeff i = a.val ∧
      ψ a = ψ b * g.coeff i) :
    ∃ s : Multiset (Rg ψ), s.map Subtype.val = f.roots ∧
      g = (s.map fun a => X - C (phi ψ a)).prod := by
  have hm : ∀ i, f.coeff i ∈ Rg ψ := fun i => ⟨_, hc i⟩
  have hr : ∀ z ∈ f.roots, z ∈ Rg ψ := fun z hz =>
    root_mem ψ f hf hm z ((mem_roots hf.ne_zero).mp hz)
  let s : Multiset (Rg ψ) := f.roots.attach.map fun z => ⟨z.1, hr z.1 z.2⟩
  have hs : s.map Subtype.val = f.roots := by
    simp only [s, Multiset.map_map]
    exact Multiset.attach_map_val f.roots
  refine ⟨s, hs, ?_⟩
  let F : (Rg ψ)[X] := (s.map fun a => X - C a).prod
  have hF : F.map (Rg ψ).subtype = f := by
    simp only [F, Polynomial.map_multiset_prod, Multiset.map_map]
    have : ((Polynomial.map (Rg ψ).subtype) ∘ fun a : Rg ψ => X - C a) =
        (fun z : L => X - C z) ∘ Subtype.val := by
      funext a
      simp
    rw [this, ← Multiset.map_map, hs]
    exact ((IsAlgClosed.splits f).eq_prod_roots_of_monic hf).symm
  have hg : g = F.map (phi ψ) := by
    ext i
    rw [coeff_map]
    have h1 : (F.coeff i).val = f.coeff i := by
      conv_rhs => rw [← hF]
      rw [coeff_map]
      rfl
    have h2 := hc i
    rw [← h1] at h2
    exact (phiF_eq ψ (F.coeff i) h2).symm
  rw [hg]
  simp only [F, Polynomial.map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  simp

lemma exists_root [IsAlgClosed L] (f : L[X]) (g : K[X]) (hf : f.Monic)
    (hc : ∀ i, ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * f.coeff i = a.val ∧
      ψ a = ψ b * g.coeff i) (r : K) (hr : g.IsRoot r) :
    ∃ z, f.IsRoot z ∧ ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * z = a.val ∧
      ψ a = ψ b * r := by
  obtain ⟨s, hs, hg⟩ := factor ψ f g hf hc
  rw [hg, IsRoot, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at hr
  obtain ⟨a, ha, h0⟩ := Multiset.mem_map.mp hr
  simp only [Function.comp, eval_sub, eval_X, eval_C] at h0
  refine ⟨a.val, (mem_roots hf.ne_zero).mp (hs ▸ Multiset.mem_map_of_mem _ ha), ?_⟩
  rw [sub_eq_zero.mp h0]
  exact phiF_spec ψ a

lemma uniq_root [IsAlgClosed L] (f : L[X]) (g : K[X]) (hf : f.Monic)
    (hc : ∀ i, ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * f.coeff i = a.val ∧
      ψ a = ψ b * g.coeff i) (r : K) (hd : g.derivative.eval r ≠ 0) (z z' : L)
    (hz : f.IsRoot z) (hz' : f.IsRoot z')
    (hzr : ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * r)
    (hz'r : ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * z' = a.val ∧ ψ a = ψ b * r) :
    z = z' := by
  by_contra hne
  obtain ⟨s, hs, hg⟩ := factor ψ f g hf hc
  have mz : z ∈ s.map Subtype.val := hs ▸ (mem_roots hf.ne_zero).mpr hz
  have mz' : z' ∈ s.map Subtype.val := hs ▸ (mem_roots hf.ne_zero).mpr hz'
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp mz
  obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.mp mz'
  have hne' : a' ≠ a := fun h => hne (h ▸ rfl)
  have pa : phi ψ a = r := phiF_eq ψ a hzr
  have pa' : phi ψ a' = r := phiF_eq ψ a' hz'r
  have h1 : s = a ::ₘ a' ::ₘ (s.erase a).erase a' := by
    rw [Multiset.cons_erase ((Multiset.mem_erase_of_ne hne').mpr ha'), Multiset.cons_erase ha]
  rw [h1] at hg
  simp only [Multiset.map_cons, Multiset.prod_cons, pa, pa'] at hg
  apply hd
  rw [hg]
  simp [derivative_mul]

end

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum Polynomial

/-- Every residue has an integral lift that inertia fixes (a Teichmüller lift). -/
def H1 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    ∀ u, ∃ x : integralClosure ℤ (AlgebraicClosure ℚ), ψ x = u ∧
      ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
        τ x.val = x.val

/-- A root of the reduction of a monic polynomial is the residue of one of its roots. -/
def H2 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    ∀ (f : (AlgebraicClosure ℚ)[X]) (g : (AlgebraicClosure k)[X]), f.Monic →
      (∀ i, res (f.coeff i) (g.coeff i)) →
      ∀ r, g.IsRoot r → ∃ z, f.IsRoot z ∧ res z r

/-- A simple root of the reduction is the residue of at most one root. -/
def H3 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (ψ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))),
    RingHom.ker ψ = Q →
    let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
    let res := fun (z : AlgebraicClosure ℚ) (u : AlgebraicClosure k) =>
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u
    ∀ (f : (AlgebraicClosure ℚ)[X]) (g : (AlgebraicClosure k)[X]), f.Monic →
      (∀ i, res (f.coeff i) (g.coeff i)) →
      ∀ r, g.derivative.eval r ≠ 0 →
      ∀ z z', f.IsRoot z → f.IsRoot z' → res z r → res z' r → z = z'

lemma quadc {L K : Type} [Field L] [Field K] (P : L → K → Prop) (h0 : P 0 0) (h1 : P 1 1)
    {b1 b0 : L} {e1 e0 : K} (r1 : P b1 e1) (r0 : P b0 e0) (i : ℕ) :
    P ((X ^ 2 + C b1 * X + C b0 : L[X]).coeff i) ((X ^ 2 + C e1 * X + C e0 : K[X]).coeff i) := by
  rcases i with _ | _ | _ | i <;> simp [coeff_X_pow, coeff_X, coeff_C] <;> assumption

lemma cubc {L K : Type} [Field L] [Field K] (P : L → K → Prop) (h0 : P 0 0) (h1 : P 1 1)
    {b2 b1 b0 : L} {e2 e1 e0 : K} (r2 : P b2 e2) (r1 : P b1 e1) (r0 : P b0 e0) (i : ℕ) :
    P ((X ^ 3 + C b2 * X ^ 2 + C b1 * X + C b0 : L[X]).coeff i)
      ((X ^ 3 + C e2 * X ^ 2 + C e1 * X + C e0 : K[X]).coeff i) := by
  rcases i with _ | _ | _ | _ | i <;> simp [coeff_X_pow, coeff_X, coeff_C] <;> assumption

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hlift hex huniq v Q ψ hψ W D hW k cres c1 c2 c3 c4 c6 res Xp Yp U red hch T
  have := hW
  let L := AlgebraicClosure ℚ
  let K := AlgebraicClosure k
  let p := primesEquiv v
  let fact : Fact p.val.Prime := ⟨p.property⟩
  let e := IsLocalRing.ResidueField.mapAlgEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv
  let e' := e.toRingEquiv.trans (PadicInt.residueField (p := p.val))
  have ne (d : ℤ) (hd : ¬ (p.val : ℤ) ∣ d) : ψ (d : integralClosure ℤ L) ≠ 0 := by
    rw [map_intCast]
    intro h0
    have h1 : algebraMap k K (d : k) = 0 := by rw [map_intCast]; exact h0
    have h2 : (d : k) = 0 := (algebraMap k K).injective (by rw [h1, map_zero])
    have h3 : e' (d : k) = 0 := by rw [h2, map_zero]
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
    exact hd h3
  have conv (z : L) (t : K) (h : res z t) :
      ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * t := by
    obtain ⟨a, b, hb, h1, h2⟩ := h
    exact ⟨a, b, fun h0 => hb (by rw [← hψ]; exact h0), h1, h2⟩
  have unconv (z : L) (t : K)
      (h : ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * z = a.val ∧ ψ a = ψ b * t) :
      res z t := by
    obtain ⟨a, b, hb, h1, h2⟩ := h
    exact ⟨a, b, fun hm => hb (by rw [← hψ] at hm; exact hm), h1, h2⟩
  have coef (q : ℚ) (t : k) (h : cres q t) :
      ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * (algebraMap ℚ L q) = a.val ∧
        ψ a = ψ b * algebraMap k K t := by
    obtain ⟨n, d, hd, h1, h2⟩ := h
    refine ⟨(n : integralClosure ℤ L), (d : integralClosure ℤ L), ne d hd, ?_, ?_⟩
    · simp only [SubringClass.coe_intCast]
      rw [← map_intCast (algebraMap ℚ L), ← map_intCast (algebraMap ℚ L), ← map_mul, h1]
    · rw [map_intCast, map_intCast, ← map_intCast (algebraMap k K), ← map_intCast (algebraMap k K),
        ← map_mul, h2]
  have r0 : res 0 0 := ⟨0, 1, by rw [← hψ, RingHom.mem_ker, map_one]; exact one_ne_zero,
    by simp, by simp⟩
  have r1 : res 1 1 := ⟨1, 1, by rw [← hψ, RingHom.mem_ker, map_one]; exact one_ne_zero,
    by simp, by simp⟩
  have relt (a : integralClosure ℤ L) : res a.val (ψ a) :=
    ⟨a, 1, by rw [← hψ, RingHom.mem_ker, map_one]; exact one_ne_zero, by simp, by simp⟩
  -- inertia preserves integrality and residues
  have lift (τ : L ≃ₐ[ℚ] L)
      (hτ : ∀ x y : integralClosure ℤ L, τ x.val = y.val → y - x ∈ Q)
      (a : integralClosure ℤ L) :
      ∃ a' : integralClosure ℤ L, a'.val = τ a.val ∧ ψ a' = ψ a := by
    have hi : τ a.val ∈ integralClosure ℤ L :=
      IsIntegral.map (τ.toAlgHom.restrictScalars ℤ) a.2
    refine ⟨⟨_, hi⟩, rfl, ?_⟩
    have h := hτ a ⟨_, hi⟩ rfl
    rw [← hψ, RingHom.mem_ker, map_sub, sub_eq_zero] at h
    exact h
  have rTau (τ : L ≃ₐ[ℚ] L)
      (hτ : ∀ x y : integralClosure ℤ L, τ x.val = y.val → y - x ∈ Q)
      (z : L) (t : K) (h : res z t) : res (τ z) t := by
    obtain ⟨a, b, hb, e1, f1⟩ := h
    obtain ⟨a', ha', ea⟩ := lift τ hτ a
    obtain ⟨b', hb', eb⟩ := lift τ hτ b
    refine ⟨a', b', ?_, ?_, ?_⟩
    · intro hm
      apply hb
      rw [← hψ, RingHom.mem_ker] at hm ⊢
      rwa [eb] at hm
    · rw [ha', hb', ← map_mul, e1]
    · rw [ea, eb]; exact f1
  have fixr (f : L[X]) (g : K[X]) (r : K) (z : L) (hf : f.Monic)
      (hc : ∀ i, res (f.coeff i) (g.coeff i)) (hd : g.derivative.eval r ≠ 0)
      (hz : f.IsRoot z) (hzr : res z r) (τ : L ≃ₐ[ℚ] L)
      (hτ : ∀ x y : integralClosure ℤ L, τ x.val = y.val → y - x ∈ Q)
      (hfτ : f.map (τ : L →+* L) = f) : τ z = z := by
    refine huniq v Q ψ hψ f g hf hc r hd (τ z) z ?_ hz (rTau τ hτ z r hzr) hzr
    have h : (f.map (τ : L →+* L)).IsRoot ((τ : L →+* L) z) := by
      rw [IsRoot, eval_map, eval₂_at_apply, hz.eq_zero, map_zero]
    rwa [hfτ] at h
  rcases T with _ | ⟨u, w, hn⟩
  · exact ⟨0, map_zero red⟩
  -- a fixed point with the right residues lies in `U` and reduces to `(u, w)`
  have fin (x y : L) (h : (W.toAffine.baseChange L).Nonsingular x y)
      (hx : res x u) (hy : res y w)
      (hfix : ∀ τ : L ≃ₐ[ℚ] L, (∀ x y : integralClosure ℤ L, τ x.val = y.val → y - x ∈ Q) →
        τ x = x ∧ τ y = y) :
      ∃ P : U, red P = Affine.Point.some u w hn := by
    have mem : Affine.Point.some x y h ∈ U := by
      refine (hch.1 _).mpr ⟨fun τ hτ => ?_, fun x' y' h' u' w' he hx' hy' => ?_⟩
      · obtain ⟨h1, h2⟩ := hfix τ hτ
        rw [Affine.Point.map_some]
        simp only [Affine.Point.some.injEq, AlgEquiv.coe_toAlgHom]
        exact ⟨h1, h2⟩
      · injection he with hx1 hy1
        subst hx1 hy1
        have eu := rUniq (conv _ _ hx) (conv _ _ hx')
        have ew := rUniq (conv _ _ hy) (conv _ _ hy')
        subst eu ew
        exact hn
    obtain ⟨hn', e2⟩ := (hch.2 ⟨_, mem⟩ x y h rfl).1 u w hx hy
    exact ⟨⟨_, mem⟩, e2⟩
  have hns (x y : L) (hE : (W.toAffine.baseChange L).Equation x y) :
      (W.toAffine.baseChange L).Nonsingular x y :=
    (Affine.equation_iff_nonsingular (W := (W.map (algebraMap ℚ L)).toAffine)).mp hE
  obtain ⟨hE, hXY⟩ := (Affine.nonsingular_iff' u w).mp hn
  rw [Affine.equation_iff] at hE
  simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆] at hE hXY
  have q1 := coef _ _ c1
  have q2 := coef _ _ c2
  have q3 := coef _ _ c3
  have q4 := coef _ _ c4
  have q6 := coef _ _ c6
  have tq (τ : L ≃ₐ[ℚ] L) (q : ℚ) : τ (algebraMap ℚ L q) = algebraMap ℚ L q := τ.commutes q
  rcases hXY with hX | hY
  · -- the `x`-derivative is nonzero: lift `w`, solve the cubic in `x`
    obtain ⟨y0, hy0, hyf⟩ := hlift v Q ψ hψ w
    let y := y0.val
    have hy : res y w := hy0 ▸ relt y0
    let b2 := algebraMap ℚ L W.a₂
    let b1 := algebraMap ℚ L W.a₄ + -(algebraMap ℚ L W.a₁ * y)
    let b0 := algebraMap ℚ L W.a₆ + -(y * y + algebraMap ℚ L W.a₃ * y)
    let e2 := algebraMap k K D.a₂
    let e1 := algebraMap k K D.a₄ + -(algebraMap k K D.a₁ * w)
    let e0 := algebraMap k K D.a₆ + -(w * w + algebraMap k K D.a₃ * w)
    let f : L[X] := X ^ 3 + C b2 * X ^ 2 + C b1 * X + C b0
    let g : K[X] := X ^ 3 + C e2 * X ^ 2 + C e1 * X + C e0
    have hf : f.Monic := by simp only [f]; monicity!
    have hc : ∀ i, res (f.coeff i) (g.coeff i) := cubc res r0 r1
      (unconv _ _ q2)
      (unconv _ _ (rAdd q4 (rNeg (rMul q1 (conv _ _ hy)))))
      (unconv _ _ (rAdd q6 (rNeg (rAdd (rMul (conv _ _ hy) (conv _ _ hy)) (rMul q3 (conv _ _ hy))))))
    have hroot : g.IsRoot u := by
      simp only [g, e2, e1, e0, IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C]
      linear_combination -hE
    have hd : g.derivative.eval u ≠ 0 := by
      have : g.derivative.eval u = -(algebraMap k K D.a₁ * w -
          (3 * u ^ 2 + 2 * algebraMap k K D.a₂ * u + algebraMap k K D.a₄)) := by
        simp only [g, e2, e1, e0, derivative_add, derivative_X_pow, derivative_C_mul_X_pow,
          derivative_C_mul_X, derivative_C, eval_add, eval_mul, eval_C, eval_pow, eval_X,
          eval_zero]
        push_cast
        ring
      rw [this]
      exact neg_ne_zero.mpr hX
    obtain ⟨x, hxr, hxres⟩ := hex v Q ψ hψ f g hf hc u hroot
    have hEq : (W.toAffine.baseChange L).Equation x y := by
      rw [Affine.equation_iff]
      simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
        WeierstrassCurve.map_a₆]
      have h := hxr.eq_zero
      simp only [f, b2, b1, b0, eval_add, eval_pow, eval_X, eval_mul, eval_C] at h
      linear_combination -h
    refine fin x y (hns x y hEq) hxres hy fun τ hτ => ?_
    have hyτ : τ y = y := hyf τ hτ
    refine ⟨fixr f g u x hf hc hd hxr hxres τ hτ ?_, hyτ⟩
    simp only [f, b2, b1, b0, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_neg, RingHom.coe_coe, map_add, map_neg,
      map_mul, tq, hyτ]
  · -- the `y`-derivative is nonzero: lift `u`, solve the quadratic in `y`
    obtain ⟨x0, hx0, hxf⟩ := hlift v Q ψ hψ u
    let x := x0.val
    have hx : res x u := hx0 ▸ relt x0
    let b1 := algebraMap ℚ L W.a₁ * x + algebraMap ℚ L W.a₃
    let b0 := -(x * x * x + algebraMap ℚ L W.a₂ * x * x + algebraMap ℚ L W.a₄ * x +
      algebraMap ℚ L W.a₆)
    let e1 := algebraMap k K D.a₁ * u + algebraMap k K D.a₃
    let e0 := -(u * u * u + algebraMap k K D.a₂ * u * u + algebraMap k K D.a₄ * u +
      algebraMap k K D.a₆)
    let f : L[X] := X ^ 2 + C b1 * X + C b0
    let g : K[X] := X ^ 2 + C e1 * X + C e0
    have hf : f.Monic := by simp only [f]; monicity!
    have cx := conv _ _ hx
    have hc : ∀ i, res (f.coeff i) (g.coeff i) := quadc res r0 r1
      (unconv _ _ (rAdd (rMul q1 cx) q3))
      (unconv _ _ (rNeg (rAdd (rAdd (rAdd (rMul (rMul cx cx) cx) (rMul (rMul q2 cx) cx))
        (rMul q4 cx)) q6)))
    have hroot : g.IsRoot w := by
      simp only [g, e1, e0, IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C]
      linear_combination hE
    have hd : g.derivative.eval w ≠ 0 := by
      have : g.derivative.eval w = 2 * w + algebraMap k K D.a₁ * u + algebraMap k K D.a₃ := by
        simp only [g, e1, e0, derivative_add, derivative_X_pow, derivative_C_mul_X,
          derivative_C, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero]
        push_cast
        ring
      rw [this]
      exact hY
    obtain ⟨y, hyr, hyres⟩ := hex v Q ψ hψ f g hf hc w hroot
    have hEq : (W.toAffine.baseChange L).Equation x y := by
      rw [Affine.equation_iff]
      simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
        WeierstrassCurve.map_a₆]
      have h := hyr.eq_zero
      simp only [f, b1, b0, eval_add, eval_pow, eval_X, eval_mul, eval_C] at h
      linear_combination h
    refine fin x y (hns x y hEq) hx hyres fun τ hτ => ?_
    have hxτ : τ x = x := hxf τ hτ
    refine ⟨hxτ, fixr f g w y hf hc hd hyr hyres τ hτ ?_⟩
    simp only [f, b1, b0, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_neg, RingHom.coe_coe, map_add, map_neg,
      map_mul, tq, hxτ]


theorem p1 : H1 := by
  intro v Q ψ hψ u
  let L := AlgebraicClosure ℚ
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
  let K := AlgebraicClosure k
  by_cases hu : u = 0
  · exact ⟨0, by rw [map_zero, hu], fun τ _ => by simp⟩
  let p := primesEquiv v
  have fact : Fact p.val.Prime := ⟨p.property⟩
  let e := IsLocalRing.ResidueField.mapAlgEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv
  let e' := e.toRingEquiv.trans (PadicInt.residueField (p := p.val))
  have : Finite k := Finite.of_equiv _ e'.toEquiv.symm
  let F := IntermediateField.adjoin k ({u} : Set K)
  have : FiniteDimensional k F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral u)
  have : Finite F := Module.finite_of_finite k
  let _ : Fintype F := Fintype.ofFinite F
  let u' : F := ⟨u, IntermediateField.mem_adjoin_simple_self k u⟩
  have hu' : u' ≠ 0 := fun h => hu (congrArg Subtype.val h)
  let m := Fintype.card F - 1
  have hpow : u ^ m = 1 := congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one u' hu')
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have hm0 : m ≠ 0 := by omega
  have hmF : (m : F) ≠ 0 := by
    simp only [m]
    rw [Nat.cast_sub (by omega), FiniteField.cast_card_eq_zero]
    simp
  have hmK : (m : K) ≠ 0 := by
    intro h
    apply hmF
    apply (algebraMap F K).injective
    rw [map_natCast, map_zero]
    exact h
  let P : ℤ[X] := X ^ m - C 1
  have hP : P.Monic := monic_X_pow_sub_C 1 hm0
  let f := P.map (Int.castRingHom L)
  let g := P.map (Int.castRingHom K)
  have hc : ∀ i, ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * f.coeff i = a.val ∧
      ψ a = ψ b * g.coeff i := by
    intro i
    refine ⟨(P.coeff i : integralClosure ℤ L), 1, by simp, ?_, ?_⟩
    · simp [f]
    · simp [g]
  have hroot : g.IsRoot u := by simp [g, P, hpow]
  have hd : g.derivative.eval u ≠ 0 := by
    simp [g, P, derivative_X_pow]
    exact ⟨hmK, fun h => absurd h hu⟩
  have hfm : f.Monic := hP.map _
  obtain ⟨z, hz, hzr⟩ := exists_root ψ f g hfm hc u hroot
  have zint : IsIntegral ℤ z := by
    refine ⟨P, hP, ?_⟩
    rw [← eval_map, Subsingleton.elim (algebraMap ℤ L) (Int.castRingHom L)]
    exact hz
  refine ⟨⟨z, zint⟩, ?_, fun τ hτ => ?_⟩
  · obtain ⟨a, b, hb, e1, e2⟩ := hzr
    have hab : a = b * ⟨z, zint⟩ := Subtype.ext (by rw [Subalgebra.coe_mul]; exact e1.symm)
    have h3 : ψ a = ψ b * ψ ⟨z, zint⟩ := hab ▸ ψ.map_mul b ⟨z, zint⟩
    exact mul_left_cancel₀ hb (h3.symm.trans e2)
  · have lift : ∀ a : integralClosure ℤ L, ∃ a' : integralClosure ℤ L,
        a'.val = τ a.val ∧ ψ a' = ψ a := by
      intro a
      have hi : τ a.val ∈ integralClosure ℤ L :=
        IsIntegral.map (τ.toAlgHom.restrictScalars ℤ) a.2
      refine ⟨⟨_, hi⟩, rfl, ?_⟩
      have h := hτ a ⟨_, hi⟩ rfl
      rw [← hψ, RingHom.mem_ker, map_sub, sub_eq_zero] at h
      exact h
    have hτr : ∃ a b : integralClosure ℤ L, ψ b ≠ 0 ∧ b.val * τ z = a.val ∧
        ψ a = ψ b * u := by
      obtain ⟨a, b, hb, e1, e2⟩ := hzr
      obtain ⟨a', ha', ea⟩ := lift a
      obtain ⟨b', hb', eb⟩ := lift b
      refine ⟨a', b', by rw [eb]; exact hb, ?_, by rw [ea, eb]; exact e2⟩
      rw [ha', hb', ← map_mul, e1]
    have hτz : f.IsRoot (τ z) := by
      have h : (f.map (τ : L →+* L)).IsRoot ((τ : L →+* L) z) := by
        rw [IsRoot, eval_map, eval₂_at_apply, hz.eq_zero, map_zero]
      have hf : f.map (τ : L →+* L) = f := by
        simp only [f, Polynomial.map_map]
        congr 1
        exact Subsingleton.elim _ _
      rwa [hf] at h
    exact uniq_root ψ f g hfm hc u hd (τ z) z hτz hz hτr hzr

theorem p2 : H2 := by
  intro v Q ψ hψ k res f g hf hc r hr
  have hc' : ∀ i, ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), ψ b ≠ 0 ∧
      b.val * f.coeff i = a.val ∧ ψ a = ψ b * g.coeff i := fun i => by
    obtain ⟨a, b, hb, e1, e2⟩ := hc i
    exact ⟨a, b, fun h0 => hb (by rw [← hψ]; exact h0), e1, e2⟩
  obtain ⟨z, hz, a, b, hb, e1, e2⟩ := exists_root ψ f g hf hc' r hr
  exact ⟨z, hz, a, b, fun hm => hb (by rw [← hψ] at hm; exact hm), e1, e2⟩

theorem p3 : H3 := by
  intro v Q ψ hψ k res f g hf hc r hd z z' hz hz' hzr hz'r
  have cv : ∀ (y : AlgebraicClosure ℚ) (t : AlgebraicClosure k), res y t →
      ∃ a b : integralClosure ℤ (AlgebraicClosure ℚ), ψ b ≠ 0 ∧ b.val * y = a.val ∧
        ψ a = ψ b * t := fun y t h => by
    obtain ⟨a, b, hb, e1, e2⟩ := h
    exact ⟨a, b, fun h0 => hb (by rw [← hψ]; exact h0), e1, e2⟩
  exact uniq_root ψ f g hf (fun i => cv _ _ (hc i)) r hd z z' hz hz' (cv _ _ hzr) (cv _ _ hz'r)

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2.main OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2.p1 OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2.p2 OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2.p3
