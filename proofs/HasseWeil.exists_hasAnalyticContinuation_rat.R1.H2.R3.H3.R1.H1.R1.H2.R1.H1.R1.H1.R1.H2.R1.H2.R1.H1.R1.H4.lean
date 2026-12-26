import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Two anticommuting axes

Conjugation by the second axis negates the first axis and its product
with any common centraliser element. Both traces vanish. The polarised
Cayley–Hamilton identity in dimension two then determines the centraliser.
-/

namespace TwoAxes

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

private lemma trace_zero {P B : M} (hb : IsUnit B) (h : P * B = -(B * P)) :
    P.trace = 0 := by
  obtain ⟨u, rfl⟩ := hb
  have ht := Matrix.trace_units_conj' u P
  rw [mul_assoc, h, mul_neg, ← mul_assoc, Units.inv_mul, one_mul, Matrix.trace_neg] at ht
  have h2 : (2 : ℂ) * P.trace = 0 := by
    rw [two_mul, ← neg_eq_iff_add_eq_zero]
    exact ht
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma polar {A C : M} (h : A.trace = 0) (ht : (C * A).trace = 0) :
    A * C + C * A = C.trace • A := by
  rw [Matrix.trace_fin_two] at h
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at ht
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  have two (k : Fin 2) : k = 0 ∨ k = 1 := by omega
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
  · linear_combination ht - C 1 1 * h
  · linear_combination C 0 1 * h
  · linear_combination C 1 0 * h
  · linear_combination ht - C 0 0 * h

theorem central {A B C : M} (ha : IsUnit A) (hb : IsUnit B)
    (hab : A * B = -(B * A)) (hca : C * A = A * C) (hcb : C * B = B * C) :
    ∃ z : ℂ, C = z • (1 : M) := by
  have ht : (C * A).trace = 0 := by
    apply trace_zero hb
    rw [mul_assoc, hab, mul_neg, ← mul_assoc, hcb, mul_assoc]
  have hp := polar (trace_zero hb hab) ht
  rw [← hca, ← two_smul ℂ] at hp
  have hs : (2 : ℂ) • C = C.trace • (1 : M) := by
    apply ha.mul_right_cancel
    rw [Matrix.smul_mul, Matrix.smul_mul, one_mul, hp]
  refine ⟨(2 : ℂ)⁻¹ * C.trace, ?_⟩
  rw [mul_smul, ← hs, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

-- If C and X have the same sign against A, the quotient T commutes with A.
end TwoAxes

namespace NormalAxes

private lemma scale_one {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsUnit A) (hB : IsUnit B) (h : A * B = -(B * A)) :
    ∃ a : ℂ, a ≠ 0 ∧ (a • A) * (a • A) = 1 := by
  have ht : A.trace = 0 := by
    have ht' := Matrix.trace_conj' hB A
    rw [mul_assoc, h, mul_neg,
      Matrix.nonsing_inv_mul_cancel_left B A ((Matrix.isUnit_iff_isUnit_det B).mp hB),
      Matrix.trace_neg] at ht'
    exact CharZero.neg_eq_self_iff.mp ht'
  have hs : A * A = (-A.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hc := Matrix.aeval_self_charpoly A
    rw [Matrix.charpoly_fin_two, ht, map_zero, zero_mul, sub_zero, map_add, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, pow_two] at hc
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hc
  have hd : -A.det ≠ 0 := neg_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-A.det)⁻¹ (by decide : 0 < 2)
  refine ⟨a, ?_, ?_⟩
  · intro e
    rw [e, zero_pow (by decide)] at ha
    exact inv_ne_zero hd ha.symm
  · rw [smul_mul_assoc, mul_smul_comm, hs, smul_smul, ← pow_two, ha, smul_smul,
      inv_mul_cancel₀ hd, one_smul]

theorem anticommute {U V : Matrix (Fin 2) (Fin 2) ℂ} (h : U * V = -(V * U)) :
    let X := ![U, V, Complex.I • (U * V)]
    ∀ i j : Fin 3, i ≠ j → X i * X j = -(X j * X i) := by
  let Z := Complex.I • (U * V)
  have hvu : V * U = -(U * V) := by rw [h, neg_neg]
  have hzu : Z * U = -(U * Z) := by
    unfold Z
    rw [smul_mul_assoc, mul_smul_comm, mul_assoc U V U, hvu, mul_neg, smul_neg]
  have hvz : V * Z = -(Z * V) := by
    unfold Z
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc V U V, hvu, neg_mul, smul_neg]
  have huz : U * Z = -(Z * U) := by rw [hzu, neg_neg]
  have hzv : Z * V = -(V * Z) := by rw [hvz, neg_neg]
  intro X i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h
  · exact huz
  · exact hvu
  · exact (hij rfl).elim
  · exact hvz
  · exact hzu
  · exact hzv
  · exact (hij rfl).elim

-- Taking the anticommutator with X i isolates twice the i-th coefficient.
private lemma independent (X : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hs : ∀ i, X i * X i = 1)
    (ha : ∀ i j, i ≠ j → X i * X j = -(X j * X i)) :
    LinearIndependent ℂ X := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have off (j : Fin 3) (_ : j ∈ Finset.univ) (hne : j ≠ i) :
      (g j • X j) * X i + X i * (g j • X j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ha j i hne, smul_neg, neg_add_cancel]
  have h : (∑ j, g j • X j) * X i + X i * (∑ j, g j • X j) = 0 := by
    rw [hg, zero_mul, mul_zero, add_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) off,
    smul_mul_assoc, mul_smul_comm, hs i, ← add_smul] at h
  exact add_self_eq_zero.mp ((smul_eq_zero.mp h).resolve_right one_ne_zero)

theorem normalize (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsUnit A) (hB : IsUnit B)
    (hAB : A * B = -(B * A)) :
    ∃ (X : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ),
      a ≠ 0 ∧ b ≠ 0 ∧ X 0 = a • A ∧ X 1 = b • B ∧
      X 2 = Complex.I • (X 0 * X 1) ∧ (∀ i, X i * X i = 1) ∧ LinearIndependent ℂ X := by
  obtain ⟨a, ha, hu⟩ := scale_one hA hB hAB
  obtain ⟨b, hb, hv⟩ := scale_one hB hA (by rw [hAB, neg_neg])
  let U := a • A
  let V := b • B
  have huv : U * V = -(V * U) := by
    unfold U V
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_smul, hAB, smul_neg, mul_comm a b]
  change U * U = 1 at hu
  change V * V = 1 at hv
  have hp : (U * V) * (U * V) = -1 := by
    have hvu : V * U = -(U * V) := by rw [huv, neg_neg]
    rw [← mul_assoc (U * V) U V, mul_assoc U V U, hvu, mul_neg, ← mul_assoc U U V, hu,
      one_mul, neg_mul, hv]
  let X : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![U, V, Complex.I • (U * V)]
  have hs (i : Fin 3) : X i * X i = 1 := by
    fin_cases i
    · exact hu
    · exact hv
    · change (Complex.I • (U * V)) * (Complex.I • (U * V)) = 1
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, hp, neg_neg]
  exact ⟨X, a, b, ha, hb, rfl, rfl, rfl, hs, independent X hs (anticommute huv)⟩

end NormalAxes

namespace OctAction

noncomputable section

private abbrev sign (a : ℂ) : Prop := a = 1 ∨ a = -1

private lemma sign_mul {a b : ℂ} (ha : sign a) (hb : sign b) : sign (a*b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [sign]

/-- Representatives of the four diagonals with positive first coordinate. -/
private def vertex (i : Fin 4) (j : Fin 3) : ℂ :=
  if j.val = 0 then 1 else
    if j.val = 1 then (if i.val < 2 then 1 else -1)
    else (if i.val % 2 = 0 then 1 else -1)

private lemma vertex_sign (i : Fin 4) (k : Fin 3) : sign (vertex i k) := by
  unfold vertex
  split_ifs <;> simp [sign]

private lemma normalise (f : Fin 3 → ℂ) (hf : ∀ k, sign (f k)) :
    ∃ (i : Fin 4) (a : ℂ), sign a ∧ ∀ j, f j = a * vertex i j := by
  have h0 : f 0 * f 0 = 1 := by rcases hf 0 with h | h <;> simp [h]
  have hex : ∃ i, ∀ j, f 0 * f j = vertex i j := by
    rcases sign_mul (hf 0) (hf 1) with h1 | h1 <;>
      rcases sign_mul (hf 0) (hf 2) with h2 | h2
    · exact ⟨0, by intro j; fin_cases j; exact h0; exact h1; exact h2⟩
    · exact ⟨1, by intro j; fin_cases j; exact h0; exact h1; exact h2⟩
    · exact ⟨2, by intro j; fin_cases j; exact h0; exact h1; exact h2⟩
    · exact ⟨3, by intro j; fin_cases j; exact h0; exact h1; exact h2⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, f 0, hf 0, fun j => ?_⟩
  rw [← hi, ← mul_assoc, h0, one_mul]

private lemma unique {i k : Fin 4} {a b : ℂ} (ha : sign a)
    (h : ∀ j, a * vertex i j = b * vertex k j) : i = k := by
  have e : a = b := by simpa [vertex] using h 0
  subst b
  have hn : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  have h1 := mul_left_cancel₀ hn (h 1)
  have h2 := mul_left_cancel₀ hn (h 2)
  fin_cases i <;> fin_cases k
  all_goals first | rfl | solve | norm_num [vertex] at h1 | norm_num [vertex] at h2

private def image (S : Fin 3 → Fin 3 → ℂ) (i : Fin 4) (j : Fin 3) : ℂ :=
  ∑ k, S k j * vertex i k

private lemma scalar_image {S : Fin 3 → Fin 3 → ℂ} {a : ℂ}
    (h : ∀ i j, S i j = if i = j then a else 0) (i : Fin 4) (j : Fin 3) :
    image S i j = a * vertex i j := by
  unfold image
  rw [Fintype.sum_eq_single j, h, if_pos rfl]
  intro k hk
  rw [h, if_neg hk, zero_mul]

private lemma compose {S T U : Fin 3 → Fin 3 → ℂ}
    (hm : ∀ i j, U i j = ∑ k, T i k * S k j) {i l : Fin 4} {a : ℂ}
    (h : ∀ j, image T i j = a * vertex l j) (j : Fin 3) :
    image U i j = a * image S l j := by
  unfold image at h ⊢
  simp only [hm, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show a * (S k j * vertex l k) = (a * vertex l k) * S k j by ring,
    ← h k, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => by ring

set_option maxHeartbeats 650000 in
/-- The unique relation among the four vertices forces a common eigenvalue. -/
private lemma scalar_of_fixed (S : Fin 3 → Fin 3 → ℂ) (a : Fin 4 → ℂ)
    (h : ∀ i j, image S i j = a i * vertex i j) :
    ∀ i j, S i j = if i = j then a 0 else 0 := by
  have rel (j : Fin 3) :
      a 0 * vertex 0 j - a 1 * vertex 1 j - a 2 * vertex 2 j + a 3 * vertex 3 j = 0 := by
    simp only [← h]
    norm_num [image, vertex, Fin.sum_univ_three] <;> ring
  have r0 := rel 0
  have r1 := rel 1
  have r2 := rel 2
  norm_num [vertex] at r0 r1 r2
  have ht : (2 : ℂ) ≠ 0 := by norm_num
  have ha1 : a 1 = a 0 := by
    apply mul_left_cancel₀ ht
    linear_combination -r0 - r1
  have ha2 : a 2 = a 0 := by
    apply mul_left_cancel₀ ht
    linear_combination -r0 - r2
  intro i j
  have h0 := h 0 j
  have h1 := h 1 j
  have h2 := h 2 j
  rw [ha1] at h1
  rw [ha2] at h2
  fin_cases i
  · fin_cases j <;> simp +decide [image, vertex, Fin.sum_univ_three] at h1 h2 ⊢ <;>
      apply mul_left_cancel₀ ht <;>
      linear_combination h1 + h2
  · fin_cases j <;> simp +decide [image, vertex, Fin.sum_univ_three] at h0 h2 ⊢ <;>
      apply mul_left_cancel₀ ht <;>
      linear_combination h0 - h2
  · fin_cases j <;> simp +decide [image, vertex, Fin.sum_univ_three] at h0 h1 ⊢ <;>
      apply mul_left_cancel₀ ht <;>
      linear_combination h0 - h1

/-- The signed permutation action on four diagonals has scalar kernel.
Row i records the coefficients of the image of the i-th axis. -/
theorem realize (G : Type) [Group G] (s : G → Fin 3 → Fin 3 → ℂ)
    (hs : ∀ g, ∃ (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → ℂ),
      (∀ i, e i = 1 ∨ e i = -1) ∧ ∀ i j, s g i j = if σ i = j then e i else 0)
    (hid : ∀ i j, s 1 i j = if i = j then 1 else 0)
    (hm : ∀ g h i j, s (g*h) i j = ∑ k, s h i k * s g k j) :
    ∃ τ : G →* Equiv.Perm (Fin 4), ∀ g, τ g = 1 ↔
      (∃ a : ℂ, (a = 1 ∨ a = -1) ∧ ∀ i j, s g i j = if i = j then a else 0) := by
  have hi (g : G) (i : Fin 4) (j : Fin 3) : sign (image (s g) i j) := by
    obtain ⟨σ, e, he, h⟩ := hs g
    obtain ⟨k, rfl⟩ := σ.surjective j
    unfold image
    rw [Fintype.sum_eq_single k, h, if_pos rfl]
    · exact sign_mul (he k) (vertex_sign i k)
    · intro m hm'
      rw [h, if_neg (σ.injective.ne hm'), zero_mul]
  choose t a ha h using fun (g : G) (i : Fin 4) => normalise _ (hi g i)
  have one (i) : t 1 i = i := by
    apply unique (b := 1) (ha 1 i)
    intro j
    rw [← h]
    exact scalar_image hid i j
  have mul (g h' : G) (i) : t (g*h') i = t g (t h' i) := by
    apply unique (b := a h' i * a g (t h' i)) (ha (g*h') i)
    intro j
    rw [← h (g*h') i, compose (hm g h') (h h' i), h g (t h' i), mul_assoc]
  letI : MulAction G (Fin 4) := { smul := t, one_smul := one, mul_smul := mul }
  refine ⟨MulAction.toPermHom G (Fin 4), fun g => ⟨?_, ?_⟩⟩
  · intro he
    refine ⟨a g 0, ha g 0, scalar_of_fixed (s g) (a g) ?_⟩
    intro i j
    have e : t g i = i := congrArg (fun σ : Equiv.Perm (Fin 4) => σ i) he
    rw [h, e]
  · rintro ⟨b, _, hb⟩
    apply Equiv.ext
    intro i
    change t g i = i
    apply unique (b := b) (ha g i)
    intro j
    rw [← h]
    exact scalar_image hb i j

end

end OctAction

namespace SignedAxes

open TwoAxes
open scoped Classical

private lemma unique {X : Fin 3 → M} (h : LinearIndependent ℂ X)
    {i j : Fin 3} {a b : ℂ} (ha : a ≠ 0) (e : a • X i = b • X j) :
    i = j ∧ a = b := by
  have eq := Fintype.linearIndependent_iffₛ.mp h
    (fun t => if i = t then a else 0) (fun t => if j = t then b else 0) (by
      simpa only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] using e) i
  simp only [if_true] at eq
  split_ifs at eq with hx
  · exact ⟨hx.symm, eq⟩
  · exact (ha eq).elim

private lemma sign {x y g : M} (hx : x*x = 1) (hy : y*y = 1)
    (hg : IsUnit g) {e : ℂ} (h : g*x = e • (y*g)) : e = 1 ∨ e = -1 := by
  have he : (e ^ 2) • g = (1 : ℂ) • g := by
    calc
      _ = e • (e • (y * y * g)) := by rw [hy, one_mul, smul_smul, pow_two]
      _ = e • (y * (g * x)) := by rw [h, Matrix.mul_smul, mul_assoc]
      _ = g * x * x := by rw [← mul_assoc, ← Matrix.smul_mul, ← h]
      _ = _ := by rw [mul_assoc, hx, mul_one, one_smul]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by
    rw [one_pow]
    exact smul_left_injective ℂ hg.ne_zero he)

private lemma cancel {x y g : M} {a b : ℂ} (hg : IsUnit g)
    (h : a • (x * g) = b • (y * g)) : a • x = b • y := by
  apply hg.mul_left_inj.mp
  rw [Matrix.smul_mul, Matrix.smul_mul, h]

private theorem diagonals (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ))
    (X : Fin 3 → M) (hi : LinearIndependent ℂ X) (hs : ∀ i, X i * X i = 1)
    (hp : ∀ (g : Γ) i, ∃ (j : Fin 3) (e : ℂ), g.val.val * X i = e • (X j * g.val.val)) :
    ∃ τ : Γ →* Equiv.Perm (Fin 4), ∀ g : Γ, τ g = 1 ↔
      ∃ a : ℂ, (a = 1 ∨ a = -1) ∧ ∀ i, g.val.val * X i = a • (X i * g.val.val) := by
  let m : Γ →* M := (Units.coeHom M).comp Γ.subtype
  have hu (g : Γ) : IsUnit (m g) := g.val.isUnit
  choose σ e h using hp
  change ∀ g i, m g * X i = e g i • (X (σ g i) * m g) at h
  have he (g : Γ) (i : Fin 3) : e g i = 1 ∨ e g i = -1 :=
    sign (hs i) (hs _) (hu g) (h g i)
  have hn (g : Γ) i : e g i ≠ 0 := by
    rcases he g i with hh | hh <;> simp [hh]
  have inj (g : Γ) : Function.Injective (σ g) := by
    intro i j hij
    apply (unique hi (hn g j) (b := e g i) ?_).1
    apply (hu g).mul_right_inj.mp
    rw [Matrix.mul_smul, Matrix.mul_smul, h, h, hij, smul_comm]
  let s (g : Γ) (i j : Fin 3) := if σ g i = j then e g i else 0
  have signed (g : Γ) : ∃ (p : Equiv.Perm (Fin 3)) (z : Fin 3 → ℂ),
      (∀ i, z i = 1 ∨ z i = -1) ∧ ∀ i j, s g i j = if p i = j then z i else 0 :=
    ⟨Equiv.ofBijective (σ g) (Finite.injective_iff_bijective.mp (inj g)), e g, he g, fun _ _ => rfl⟩
  have row (g : Γ) (i : Fin 3) (a : ℂ) (j : Fin 3)
      (hij : m g * X i = a • (X j * m g)) :
      ∀ k, s g i k = if j = k then a else 0 := by
    obtain ⟨h₁, h₂⟩ := unique hi (hn g i) (cancel (hu g) ((h g i).symm.trans hij))
    intro k
    simp only [s,h₁,h₂]
  have hid (i j : Fin 3) : s 1 i j = if i = j then 1 else 0 :=
    row 1 i 1 i (by simp) j
  have hm (g r : Γ) (i j : Fin 3) :
      s (g*r) i j = ∑ k, s r i k * s g k j := by
    have hc : m (g*r) * X i =
        (e r i * e g (σ r i)) • (X (σ g (σ r i)) * m (g*r)) := by
      rw [map_mul, mul_assoc, h, Matrix.mul_smul, ← mul_assoc, h, Matrix.smul_mul,
        mul_assoc, smul_smul]
    rw [row (g*r) i _ _ hc j, Fintype.sum_eq_single (σ r i)]
    · simp [s, mul_ite]
    · intro k hk
      simp [s, Ne.symm hk]
  obtain ⟨τ,hτ⟩ := OctAction.realize Γ s signed hid hm
  refine ⟨τ, fun g => (hτ g).trans ?_⟩
  constructor
  · rintro ⟨a, ha, hh⟩
    refine ⟨a, ha, fun i => ?_⟩
    have eq := hh i (σ g i)
    simp only [s, if_true] at eq
    split_ifs at eq with hσ
    · change m g * X i = a • (X i * m g)
      rw [h, eq, ← hσ]
    · exact (hn g i eq).elim
  · rintro ⟨a, ha, hh⟩
    exact ⟨a, ha, fun i => row g i a i (hh i)⟩

private lemma sign_on_product {x y g : M} (hg : IsUnit g) (hu : IsUnit (x*y))
    (a : ℂ) (ha : a = 1 ∨ a = -1)
    (hx : g * x = a • (x*g)) (hy : g * y = a • (y*g))
    (hp : g * (x*y) = a • (x*y*g)) : a = 1 := by
  have hh : a • (x*y*g) = (1 : ℂ) • (x*y*g) := by
    rw [← hp, ← mul_assoc, hx, Matrix.smul_mul, mul_assoc x, hy, Matrix.mul_smul,
      smul_smul, ← mul_assoc]
    rcases ha with rfl | rfl <;> simp
  exact smul_left_injective ℂ (hu.mul hg).ne_zero hh

private lemma unscale {g x : M} {b : ℂ} (hb : b ≠ 0) (a : ℂ)
    (h : g * (b • x) = a • ((b • x) * g)) : g * x = a • (x*g) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm a b] at h
  exact (smul_right_injective M hb) h

end SignedAxes

open TwoAxes SignedAxes
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  rintro Γ ⟨A,B,hA,hB,hab,hg⟩
  obtain ⟨X,a,b,ha,hb,h₀,h₁,h₂,hs,hi⟩ := NormalAxes.normalize A B hA hB hab
  let c := Complex.I * (a*b)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (mul_ne_zero ha hb)
  have h₂' : X 2 = c • (A*B) := by
    rw [h₂,h₀,h₁,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,mul_assoc]
  let V : Set M := {A,B,A*B}
  have hx (i : Fin 3) : ∃ Y ∈ V, ∃ d : ℂ, X i = d • Y := by
    fin_cases i
    · exact ⟨A, by simp [V], a, h₀⟩
    · exact ⟨B, by simp [V], b, h₁⟩
    · exact ⟨A*B, by simp [V], c, h₂'⟩
  have hy (Y : M) (hY : Y ∈ V) : ∃ (j : Fin 3) (d : ℂ), Y = d • X j := by
    simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl | rfl
    · exact ⟨0, a⁻¹, by rw [h₀, inv_smul_smul₀ ha]⟩
    · exact ⟨1, b⁻¹, by rw [h₁, inv_smul_smul₀ hb]⟩
    · exact ⟨2, c⁻¹, by rw [h₂', inv_smul_smul₀ hc]⟩
  obtain ⟨τ, hτ⟩ := diagonals Γ X hi hs (by
    intro g i
    obtain ⟨Y,hY,d,hd⟩ := hx i
    obtain ⟨Z,hZ,z,hz⟩ := hg g Y hY
    obtain ⟨j,t,ht⟩ := hy Z hZ
    refine ⟨j, d * (z*t), ?_⟩
    rw [hd, Matrix.mul_smul, hz, ht, Matrix.smul_mul, smul_smul z t, smul_smul])
  refine ⟨τ, fun g => (hτ g).trans ?_⟩
  constructor
  · rintro ⟨s,hsg,h⟩
    have h0 := unscale ha s (x := A) (g := g.val.val) (by rw [← h₀]; exact h 0)
    have h1 := unscale hb s (x := B) (g := g.val.val) (by rw [← h₁]; exact h 1)
    have h2 := unscale hc s (x := A*B) (g := g.val.val) (by rw [← h₂']; exact h 2)
    have he := sign_on_product g.val.isUnit (hA.mul hB) s hsg h0 h1 h2
    rw [he, one_smul] at h0 h1
    exact central hA hB hab h0 h1
  · rintro ⟨z,hz⟩
    refine ⟨1, Or.inl rfl, fun i => ?_⟩
    rw [hz, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, one_smul]
