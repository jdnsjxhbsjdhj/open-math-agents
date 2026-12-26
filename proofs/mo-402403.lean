import OMAStatements.S_mo_402403

namespace OMA.P_mo_402403

open OMA.S_mo_402403 Filter Topology
open scoped CStarAlgebra ComplexOrder

noncomputable section

/-! ### normalized trace -/

def tr {n : ℕ} : Mat n →ₗ[ℂ] ℂ where
  toFun M := (n : ℂ)⁻¹ * ∑ i, M i i
  map_add' M N := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' c M := by simp only [CStarMatrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring

lemma tr_apply {n : ℕ} (M : Mat n) : tr M = (n : ℂ)⁻¹ * ∑ i, M i i := rfl

lemma tr_norm {n : ℕ} (M : Mat n) : ‖tr M‖ ≤ ‖M‖ := by
  rw [tr_apply, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∑ i, M i i‖ ≤ n * ‖M‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => CStarMatrix.norm_entry_le_norm (M := M) (i := i) (j := i)).trans ?_
    simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [inv_mul_le_iff₀ hn']; exact h1

lemma tr_comm {n : ℕ} (M N : Mat n) : tr (M * N) = tr (N * M) := by
  simp only [tr_apply, CStarMatrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

lemma tr_one {n : ℕ} (hn : 0 < n) : tr (1 : Mat n) = 1 := by
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [tr_apply, this]

lemma sq_of_nonneg {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {b : B} (hb : 0 ≤ b) :
    ∃ c, b = star c * c := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hb

lemma tr_pos {n : ℕ} {M : Mat n} (hM : 0 ≤ M) : 0 ≤ tr M := by
  obtain ⟨C, rfl⟩ := sq_of_nonneg hM
  rw [tr_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  rw [CStarMatrix.mul_apply]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [CStarMatrix.star_apply]
  exact star_mul_self_nonneg _

lemma norm_one_le' {B : Type} [CStarAlgebra B] : ‖(1 : B)‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := (1 : B))
  rw [star_one, one_mul] at h
  nlinarith [norm_nonneg (1 : B)]

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma cp_star {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (f : A →CP B) (a : A) :
    f (star a) = star (f a) := map_star (PositiveLinearMap.ofClass f) a

lemma cp_norm {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (f : A →CP B) (a : A) (h : 0 ≤ a) :
    ‖f a‖ ≤ ‖f 1‖ * ‖a‖ := PositiveLinearMap.norm_apply_le_of_nonneg (.ofClass f) a h

lemma ucp_bound {n : ℕ} (f : A →CP Mat n) (h1 : f 1 = 1) (a : A) (h : ‖f (star a * a) - f (star a) * f a‖ < 1) :
    ‖f a‖ ≤ ‖a‖ + 1 := by
  have e1 : ‖f (star a * a)‖ ≤ ‖a‖ * ‖a‖ := by
    have := cp_norm f (star a * a) (star_mul_self_nonneg a)
    rw [h1, CStarRing.norm_star_mul_self] at this
    refine this.trans ?_
    calc _ ≤ 1 * (‖a‖ * ‖a‖) := by gcongr; exact norm_one_le'
      _ = _ := one_mul _
  have e2 : f (star a) = star (f a) := cp_star f a
  rw [e2] at h
  have e3 : ‖f a‖ * ‖f a‖ ≤ ‖a‖ * ‖a‖ + 1 := by
    rw [← CStarRing.norm_star_mul_self (x := f a)]
    have := norm_sub_norm_le (star (f a) * f a) (f (star a * a))
    rw [norm_sub_rev] at this
    linarith
  nlinarith [norm_nonneg a, norm_nonneg (f a)]

lemma trace_exists [Nontrivial A] (hQ : IsQuasidiagonal A) :
    ∃ T : A →ₗ[ℂ] ℂ, T 1 = 1 ∧ (∀ a, 0 ≤ T (star a * a)) ∧ ∀ a b, T (a * b) = T (b * a) := by
  classical
  choose n f f1 fm fn using fun i : Finset A × ℕ => hQ i.1 (1 / ((i.2 : ℝ) + 1)) (by positivity)
  let U : Ultrafilter (Finset A × ℕ) := Ultrafilter.of atTop
  have hU : (U : Filter (Finset A × ℕ)) ≤ atTop := Ultrafilter.of_le _
  have ev : ∀ S : Finset A, ∀ᶠ i in (U : Filter (Finset A × ℕ)), S ⊆ i.1 := fun S =>
    hU (Filter.eventually_atTop.2 ⟨(S, 0), fun i hi => hi.1⟩)
  have small : ∀ i : Finset A × ℕ, 1 / ((i.2 : ℝ) + 1) ≤ 1 := fun i => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i.2 : (0 : ℝ) ≤ i.2)]
  have hlim0 : Tendsto (fun i : Finset A × ℕ => 1 / ((i.2 : ℝ) + 1)) U (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_snd.mono_left (by rw [← prod_atTop_atTop_eq]))).mono_left hU
  have hlim : ∀ a : A, ∃ t : ℂ, Tendsto (fun i => tr (f i a)) U (𝓝 t) := by
    intro a
    have hb : ∀ᶠ i in (U : Filter (Finset A × ℕ)), tr (f i a) ∈ Metric.closedBall (0 : ℂ) (‖a‖ + 1) := by
      filter_upwards [ev {star a, a}] with i hi
      rw [mem_closedBall_zero_iff]
      refine (tr_norm _).trans (ucp_bound (f i) (f1 i) a ?_)
      exact (fm i _ (hi (by simp)) _ (hi (by simp))).trans_le (small i)
    obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : ℂ) (‖a‖ + 1)).ultrafilter_le_nhds (U.map fun i => tr (f i a))
      (by rw [le_principal_iff]; exact hb)
    exact ⟨t, ht⟩
  choose T hT using hlim
  refine ⟨{ toFun := T, map_add' := fun a b => ?_, map_smul' := fun c a => ?_ }, ?_, fun a => ?_, fun a b => ?_⟩
  · refine tendsto_nhds_unique (hT (a + b)) (((hT a).add (hT b)).congr fun i => ?_)
    rw [map_add, map_add]
  · refine tendsto_nhds_unique (hT (c • a)) (((hT a).const_smul c).congr fun i => ?_)
    rw [map_smul, map_smul]
  · change T 1 = 1
    refine tendsto_nhds_unique (hT 1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [ev {1}] with i hi
    rw [f1 i, tr_one]
    rcases Nat.eq_zero_or_pos (n i) with h0 | h0
    · exfalso
      have h2 := fn i 1 (hi (by simp))
      rw [CStarRing.norm_one] at h2
      have h3 : ‖f i 1‖ = 0 := by
        have : IsEmpty (Fin (n i)) := by rw [h0]; infer_instance
        rw [show f i 1 = 0 from CStarMatrix.ext fun x => isEmptyElim x, norm_zero]
      rw [h3] at h2
      linarith [small i]
    · exact h0
  · change 0 ≤ T (star a * a)
    exact ge_of_tendsto' (hT _) fun i => tr_pos (map_nonneg (f i) (star_mul_self_nonneg a))
  · change T (a * b) = T (b * a)
    have h1 : Tendsto (fun i => tr (f i (a * b)) - tr (f i (b * a))) U (𝓝 (T (a * b) - T (b * a))) := (hT _).sub (hT _)
    have h2 : Tendsto (fun i => tr (f i (a * b)) - tr (f i (b * a))) U (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun i => 2 * (1 / ((i.2 : ℝ) + 1))) ?_ (by simpa using hlim0.const_mul 2)
      filter_upwards [ev {a, b}] with i hi
      have ha : a ∈ i.1 := hi (by simp)
      have hb : b ∈ i.1 := hi (by simp)
      have e : tr (f i (a * b)) - tr (f i (b * a)) =
          tr (f i (a * b) - f i a * f i b) - tr (f i (b * a) - f i b * f i a) := by
        rw [map_sub, map_sub, tr_comm (f i a)]; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have := (tr_norm _).trans (fm i a ha b hb).le
      have := (tr_norm _).trans (fm i b hb a ha).le
      linarith
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)

/-! ### stable finiteness -/

lemma fin_key {R : Type} [NormedRing R] [HasSummableGeomSeries R] [IsDedekindFiniteMonoid R] (h1 : ‖(1 : R)‖ ≤ 1)
    (X Y : R) (h : ‖X * Y - 1‖ ≤ 1 / 2) : ‖Y * X - 1‖ ≤ 2 * ‖X * Y - 1‖ * (‖Y‖ * ‖X‖) := by
  set E := X * Y - 1 with hE
  have hu : IsUnit (X * Y) := by
    have : X * Y = 1 - (-E) := by rw [hE]; abel
    rw [this]
    exact isUnit_one_sub_of_norm_lt_one (by rw [norm_neg]; linarith)
  obtain ⟨u, hu⟩ := hu
  set Z : R := ↑u⁻¹ with hZ
  have hZ1 : X * Y * Z = 1 := by rw [← hu]; simp [hZ]
  have hZ2 : Z * (X * Y) = 1 := by rw [← hu]; simp [hZ]
  have h2 : Y * Z * X = 1 := mul_eq_one_symm (by rw [← mul_assoc]; exact hZ1)
  have h3 : 1 - Z = Z * E := by rw [hE, mul_sub, hZ2, mul_one]
  have hZn : ‖Z‖ ≤ 2 := by
    have : Z = 1 - Z * E := by rw [← h3]; abel
    have h4 : ‖Z‖ ≤ ‖(1 : R)‖ + ‖Z‖ * ‖E‖ := by
      calc ‖Z‖ = ‖1 - Z * E‖ := by rw [← this]
        _ ≤ _ := (norm_sub_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    nlinarith [norm_nonneg Z]
  have h5 : Y * X - 1 = Y * (Z * E) * X := by
    rw [← h3, mul_sub, mul_one, sub_mul, h2]
  rw [h5]
  calc ‖Y * (Z * E) * X‖ ≤ ‖Y‖ * (‖Z‖ * ‖E‖) * ‖X‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ ‖Y‖ * (2 * ‖E‖) * ‖X‖ := by gcongr
    _ = _ := by ring

section linf
local instance {B : Type} [NormedRing B] {k : ℕ} : NormedRing (Matrix (Fin k) (Fin k) B) := Matrix.linftyOpNormedRing
local instance {B : Type} [NormedRing B] [NormedSpace ℂ B] {k : ℕ} : NormedSpace ℂ (Matrix (Fin k) (Fin k) B) :=
  Matrix.linftyOpNormedSpace

lemma entry_le {B : Type} [NormedRing B] {k : ℕ} (M : Matrix (Fin k) (Fin k) B) (i j : Fin k) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def, ← coe_nnnorm, NNReal.coe_le_coe]
  refine le_trans ?_ (Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => ‖M i j‖₊) (fun _ _ => by positivity) (Finset.mem_univ j)

lemma le_entry {B : Type} [NormedRing B] {k : ℕ} (M : Matrix (Fin k) (Fin k) B) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j, ‖M i j‖ ≤ r) : ‖M‖ ≤ k * r := by
  lift r to NNReal using hr
  rw [Matrix.linfty_opNorm_def]
  have : ((Finset.univ.sup fun i => ∑ j, ‖M i j‖₊ : NNReal)) ≤ (k : NNReal) * r := by
    refine Finset.sup_le fun i _ => ?_
    refine (Finset.sum_le_sum fun j _ => (show ‖M i j‖₊ ≤ r from h i j)).trans ?_
    simp
  exact_mod_cast this

lemma stably_finite (hQ : IsQuasidiagonal A) (k : ℕ) (x y : Matrix (Fin k) (Fin k) A) (hxy : x * y = 1) :
    y * x = 1 := by
  classical
  by_contra hne
  obtain ⟨p, q, hpq⟩ : ∃ p q, (y * x - 1) p q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (sub_eq_zero.1 (Matrix.ext hcon))
  set d : A := (y * x - 1) p q with hd
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 hpq
  set b : ℝ := (∑ i, ∑ j, ‖x i j‖) + (∑ i, ∑ j, ‖y i j‖) + 1 with hb
  have hxs : ∀ i j, ‖x i j‖ ≤ ∑ i, ∑ j, ‖x i j‖ := fun i j =>
    (Finset.single_le_sum (f := fun j => ‖x i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖x i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))
  have hys : ∀ i j, ‖y i j‖ ≤ ∑ i, ∑ j, ‖y i j‖ := fun i j =>
    (Finset.single_le_sum (f := fun j => ‖y i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖y i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))
  have hbx : ∀ i j, ‖x i j‖ + 1 ≤ b := fun i j => by have := hxs i j; have := (norm_nonneg _).trans (hys i j); linarith
  have hby : ∀ i j, ‖y i j‖ + 1 ≤ b := fun i j => by have := hys i j; have := (norm_nonneg _).trans (hxs i j); linarith
  have hb0 : 0 ≤ b := by positivity
  set C : ℝ := 1 + k + 2 * (k * (k * 1)) * ((k * b) * (k * b)) with hC
  have hC0 : 0 < C := by positivity
  set e : ℝ := min 1 (min (1 / (2 * (k * (k * 1) + 1))) (‖d‖ / C)) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : k * (k * e) ≤ 1 / 2 := by
    have : e ≤ 1 / (2 * (k * (k * 1) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have he3 : e * C ≤ ‖d‖ := by
    have : e ≤ ‖d‖ / C := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ hC0] at this
  let S : Finset A := (Finset.univ.image fun i : Fin k × Fin k => x i.1 i.2) ∪
    (Finset.univ.image fun i : Fin k × Fin k => y i.1 i.2) ∪
    (Finset.univ.image fun i : Fin k × Fin k => star (x i.1 i.2)) ∪
    (Finset.univ.image fun i : Fin k × Fin k => star (y i.1 i.2)) ∪ {d}
  have sx : ∀ i j, x i j ∈ S := fun i j => by
    simp only [S, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inl (Or.inl (Or.inl ⟨(i, j), Finset.mem_univ _, rfl⟩)))
  have sy : ∀ i j, y i j ∈ S := fun i j => by
    simp only [S, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, j), Finset.mem_univ _, rfl⟩)))
  have sx' : ∀ i j, star (x i j) ∈ S := fun i j => by
    simp only [S, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inl (Or.inr ⟨(i, j), Finset.mem_univ _, rfl⟩))
  have sy' : ∀ i j, star (y i j) ∈ S := fun i j => by
    simp only [S, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have sd : d ∈ S := by simp [S]
  obtain ⟨n, f, f1, fm, fn⟩ := hQ S e he0
  let X : Matrix (Fin k) (Fin k) (Mat n) := fun i j => f (x i j)
  let Y : Matrix (Fin k) (Fin k) (Mat n) := fun i j => f (y i j)
  have hX : ‖X‖ ≤ k * b := le_entry X hb0 fun i j =>
    (ucp_bound f f1 _ ((fm _ (sx' i j) _ (sx i j)).trans_le he1)).trans (hbx i j)
  have hY : ‖Y‖ ≤ k * b := le_entry Y hb0 fun i j =>
    (ucp_bound f f1 _ ((fm _ (sy' i j) _ (sy i j)).trans_le he1)).trans (hby i j)
  have prodest : ∀ (u v : Matrix (Fin k) (Fin k) A), (∀ i j, u i j ∈ S) → (∀ i j, v i j ∈ S) → ∀ i l,
      ‖(∑ j, f (u i j) * f (v j l)) - f ((u * v) i l)‖ ≤ k * e := by
    intro u v hu hv i l
    rw [Matrix.mul_apply, map_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => ?_).trans (by simp : ∑ _j : Fin k, e ≤ k * e)
    rw [norm_sub_rev]
    exact (fm _ (hu i j) _ (hv j l)).le
  have fone : ∀ i l, f ((1 : Matrix (Fin k) (Fin k) A) i l) = (1 : Matrix (Fin k) (Fin k) (Mat n)) i l := by
    intro i l
    by_cases h : i = l
    · subst h; simp [f1]
    · simp [Matrix.one_apply_ne h]
  have hE : ‖X * Y - 1‖ ≤ k * (k * e) := by
    refine le_entry _ (by positivity) fun i l => ?_
    have := prodest x y sx sy i l
    rw [hxy, fone] at this
    rw [Matrix.sub_apply, Matrix.mul_apply]
    exact this
  have h1 : ‖(1 : Matrix (Fin k) (Fin k) (Mat n))‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    have : (Finset.univ.sup fun i => ∑ j, ‖(1 : Matrix (Fin k) (Fin k) (Mat n)) i j‖₊ : NNReal) ≤ 1 := by
      refine Finset.sup_le fun i _ => ?_
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, nnnorm_zero]) (by simp),
        Matrix.one_apply_eq]
      exact norm_one_le' (B := Mat n)
    exact_mod_cast this
  have : IsStablyFiniteRing (Mat n) := inferInstanceAs (IsStablyFiniteRing (Matrix (Fin n) (Fin n) ℂ))
  have : IsDedekindFiniteMonoid (Matrix (Fin k) (Fin k) (Mat n)) := inferInstance
  have fd : Module.Finite ℂ (Mat n) := inferInstanceAs (Module.Finite ℂ (Matrix (Fin n) (Fin n) ℂ))
  have fd' : Module.Finite ℂ (Matrix (Fin k) (Fin k) (Mat n)) := inferInstance
  have cs := FiniteDimensional.complete ℂ (Matrix (Fin k) (Fin k) (Mat n))
  have h2 := fin_key h1 X Y (hE.trans he2)
  have h3 : ‖(Y * X - 1) p q‖ ≤ 2 * (k * (k * e)) * ((k * b) * (k * b)) := by
    refine (entry_le _ p q).trans (h2.trans ?_)
    gcongr
  have h4 := prodest y x sy sx p q
  have h5 : f d = f ((y * x) p q) - (1 : Matrix (Fin k) (Fin k) (Mat n)) p q := by
    rw [hd, Matrix.sub_apply, map_sub, fone]
  have h6 : f d = (Y * X - 1) p q - ((∑ j, f (y p j) * f (x j q)) - f ((y * x) p q)) := by
    have h6' : (Y * X) p q = ∑ j, f (y p j) * f (x j q) := Matrix.mul_apply
    rw [h5, Matrix.sub_apply, h6']; abel
  have h7 : ‖f d‖ ≤ 2 * (k * (k * e)) * ((k * b) * (k * b)) + k * e := by
    rw [h6]
    exact (norm_sub_le _ _).trans (add_le_add h3 h4)
  have h8 := fn d sd
  have h9 : e * C = e + k * e + 2 * (k * (k * e)) * ((k * b) * (k * b)) := by rw [hC]; ring
  linarith

end linf

/-! ### residually finite dimensional algebras -/

lemma cfc_kill {B : Type} [CStarAlgebra B] (p : A →⋆ₐ[ℂ] B) (a : A) {m : ℝ} (hm0 : 0 ≤ m) (hcon : ‖p a‖ ≤ m) :
    p (cfc (fun t : ℝ => max (t - m ^ 2) 0) (star a * a)) = 0 := by
  have hbs : IsSelfAdjoint (star a * a) := .star_mul_self a
  have hps : IsSelfAdjoint (p (star a * a)) := hbs.map p
  rw [StarAlgHom.map_cfc p (fun t : ℝ => max (t - m ^ 2) 0) (star a * a)]
  have : cfc (fun t : ℝ => max (t - m ^ 2) 0) (p (star a * a)) = cfc (fun _ => (0 : ℝ)) (p (star a * a)) := by
    refine cfc_congr fun t ht => ?_
    have h1 : ‖t‖ ≤ ‖p (star a * a)‖ * ‖(1 : B)‖ := spectrum.norm_le_norm_mul_of_mem ht
    have h2 : ‖p (star a * a)‖ = ‖p a‖ * ‖p a‖ := by rw [map_mul, map_star, CStarRing.norm_star_mul_self]
    have h3 : ‖p (star a * a)‖ * ‖(1 : B)‖ ≤ ‖p (star a * a)‖ * 1 := by gcongr; exact norm_one_le'
    have h4 : t ≤ m ^ 2 := by
      have := le_abs_self t
      rw [Real.norm_eq_abs] at h1
      nlinarith [norm_nonneg (p a)]
    exact max_eq_right (by linarith)
  rw [this, cfc_const_zero]

lemma rfd_norm [Nontrivial A] (h : ∀ a : A, a ≠ 0 → ∃ (n : ℕ) (p : A →⋆ₐ[ℂ] Mat n), p a ≠ 0) (a : A) (e : ℝ) (he : 0 < e) :
    ∃ (n : ℕ) (p : A →⋆ₐ[ℂ] Mat n), ‖a‖ - e < ‖p a‖ := by
  by_cases hs : ‖a‖ < e
  · obtain ⟨n, p, -⟩ := h 1 one_ne_zero
    exact ⟨n, p, by have := norm_nonneg (p a); linarith⟩
  push Not at hs
  set m := ‖a‖ - e with hm
  have hm0 : 0 ≤ m := by linarith
  let g : ℝ → ℝ := fun t => max (t - m ^ 2) 0
  have hg : Continuous g := by fun_prop
  have hb : 0 ≤ star a * a := star_mul_self_nonneg a
  have hbs : IsSelfAdjoint (star a * a) := .of_nonneg hb
  have hne : cfc g (star a * a) ≠ 0 := by
    intro h0
    have h1 : ‖star a * a‖ ∈ spectrum ℝ (star a * a) := CStarAlgebra.norm_mem_spectrum_of_nonneg hb
    have h2 : g ‖star a * a‖ ∈ spectrum ℝ (cfc g (star a * a)) := by
      rw [cfc_map_spectrum g (star a * a) hbs hg.continuousOn]
      exact ⟨_, h1, rfl⟩
    rw [h0, spectrum.zero_eq, Set.mem_singleton_iff, CStarRing.norm_star_mul_self] at h2
    have h3 : ‖a‖ * ‖a‖ - m ^ 2 ≤ 0 := by rw [← h2]; exact le_max_left _ _
    nlinarith
  obtain ⟨n, p, hp⟩ := h _ hne
  refine ⟨n, p, ?_⟩
  by_contra hcon
  push Not at hcon
  apply hp
  exact cfc_kill p a hm0 hcon

/-- direct sum of matrix representations -/
def dsum {ι : Type} [Fintype ι] [DecidableEq ι] {B : Type} [CStarAlgebra B] (n : ι → ℕ) (p : ∀ i, B →⋆ₐ[ℂ] Mat (n i)) :
    B →⋆ₐ[ℂ] CStarMatrix (Σ i, Fin (n i)) (Σ i, Fin (n i)) ℂ where
  toFun b := CStarMatrix.ofMatrix (Matrix.blockDiagonal'RingHom (fun i => Fin (n i)) ℂ
    fun i => (CStarMatrix.ofMatrix.symm (p i b)))
  map_one' := by
    simp only [map_one]
    exact map_one (Matrix.blockDiagonal'RingHom (fun i => Fin (n i)) ℂ)
  map_mul' x y := by
    simp only [map_mul]
    exact map_mul (Matrix.blockDiagonal'RingHom (fun i => Fin (n i)) ℂ)
      (fun i => (CStarMatrix.ofMatrix.symm (p i x))) (fun i => (CStarMatrix.ofMatrix.symm (p i y)))
  map_zero' := by
    simp only [map_zero]
    exact map_zero (Matrix.blockDiagonal'RingHom (fun i => Fin (n i)) ℂ)
  map_add' x y := by
    simp only [map_add]
    exact map_add (Matrix.blockDiagonal'RingHom (fun i => Fin (n i)) ℂ)
      (fun i => (CStarMatrix.ofMatrix.symm (p i x))) (fun i => (CStarMatrix.ofMatrix.symm (p i y)))
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    exact (Matrix.blockDiagonal'_smul c (fun i => (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ))).trans
      (congrArg (c • ·) (map_one (Matrix.blockDiagonal'RingHom (fun i => Fin (n i)) ℂ)))
  map_star' x := by
    simp only [map_star]
    exact (Matrix.blockDiagonal'_conjTranspose (fun i => (CStarMatrix.ofMatrix.symm (p i x)))).symm

lemma dsum_norm {ι : Type} [Fintype ι] [DecidableEq ι] {B : Type} [CStarAlgebra B] (n : ι → ℕ)
    (p : ∀ i, B →⋆ₐ[ℂ] Mat (n i)) (b : B) (i : ι) : ‖p i b‖ ≤ ‖dsum n p b‖ := by
  let q : ∀ i, (∀ i, Mat (n i)) →⋆ₐ[ℂ] Mat (n i) := fun i => Pi.evalStarAlgHom ℂ (fun i => Mat (n i)) i
  have hinj : Function.Injective (dsum n q) := by
    intro x y hxy
    funext j
    exact congrFun (Matrix.blockDiagonal'_injective hxy) j
  have h1 : dsum n p b = dsum n q (fun i => p i b) := rfl
  rw [h1, NonUnitalStarAlgHom.norm_map (dsum n q) hinj]
  exact norm_le_pi_norm (fun i => p i b) i

lemma rfd_qd [Nontrivial A] (h : ∀ a : A, a ≠ 0 → ∃ (n : ℕ) (p : A →⋆ₐ[ℂ] Mat n), p a ≠ 0) : IsQuasidiagonal A := by
  classical
  intro S e he
  choose n p hp using fun a : S => rfd_norm h (a : A) e he
  let N := Fintype.card (Σ a : S, Fin (n a))
  let r := CStarMatrix.reindexₐ ℂ ℂ (Fintype.equivFin (Σ a : S, Fin (n a)))
  let F : A →⋆ₐ[ℂ] Mat N := (r : _ →⋆ₐ[ℂ] _).comp (dsum n p)
  refine ⟨N, CompletelyPositiveMapClass.toCompletelyPositiveLinearMap F, map_one F, fun a _ b _ => ?_, fun a ha => ?_⟩
  · change ‖F (a * b) - F a * F b‖ < e
    rw [map_mul, sub_self, norm_zero]; exact he
  · change ‖a‖ - e < ‖F a‖
    have : ‖F a‖ = ‖dsum n p a‖ := StarAlgEquiv.norm_map r _
    rw [this]
    exact (hp ⟨a, ha⟩).trans_le (dsum_norm n p a ⟨a, ha⟩)

lemma comm_sep {A : Type} [CommCStarAlgebra A] (a : A) (ha : a ≠ 0) : ∃ (n : ℕ) (p : A →⋆ₐ[ℂ] Mat n), p a ≠ 0 := by
  have h1 : WeakDual.gelfandTransform ℂ A a ≠ 0 := fun h =>
    ha ((gelfandTransform_isometry A).injective (h.trans (map_zero _).symm))
  obtain ⟨c, hc⟩ : ∃ c, WeakDual.gelfandTransform ℂ A a c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h1 (ContinuousMap.ext hcon)
  let c' : A →⋆ₐ[ℂ] ℂ := StarAlgHomClass.toStarAlgHom c
  have hn : Nontrivial (Mat 1) := inferInstanceAs (Nontrivial (Matrix (Fin 1) (Fin 1) ℂ))
  refine ⟨1, (StarAlgHom.ofId ℂ (Mat 1)).comp c', fun h => hc ?_⟩
  have h2 : algebraMap ℂ (Mat 1) (c a) = 0 := h
  exact (map_eq_zero (algebraMap ℂ (Mat 1))).1 h2

end

end OMA.P_mo_402403

open OMA.P_mo_402403 OMA.S_mo_402403

theorem OMA.solution : type_of% @OMA.S_mo_402403.main := by
  intro A _ _ _ _
  refine ⟨fun hQ => ⟨trace_exists hQ, stably_finite hQ⟩, rfd_qd, fun hc => rfd_qd fun a ha => ?_⟩
  let i : CommCStarAlgebra A := { ‹CStarAlgebra A› with mul_comm := hc }
  exact comm_sep a ha
