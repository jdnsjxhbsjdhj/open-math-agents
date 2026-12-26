import OMAReductions.R_mo_120452_R1

-- Credit: @bigdegenenergy

/-!
Rank one: the assignment `E ↦ -F K`, `F ↦ -K⁻¹ E`, `K ↦ K⁻¹`, `K⁻¹ ↦ K` respects the defining
relations of `U_q(sl₂)`, and so does `E ↦ -K⁻¹ F`, `F ↦ -E K`, `K ↦ K⁻¹`, `K⁻¹ ↦ K`. The two
algebra maps are inverse to each other, which gives an algebra automorphism `T`. With one simple
root every braid relator is trivial, so `PresentedGroup.toGroup` sends the generator to `T`.
-/

open OMA.S_mo_120452

namespace RankOneLusztigAction

/-- The rank-one relations for a tuple `(e, f, k, l)` with scalars `a`, `b`, `c`. -/
private abbrev Rels {R : Type} [Ring R] [Algebra ℂ R] (a b c : ℂ) (e f k l : R) : Prop :=
  k * l = 1 ∧ l * k = 1 ∧ k * e = a • (e * k) ∧ k * f = b • (f * k) ∧
    e * f - f * e = c • (k - l)

private theorem xk {R : Type} [Ring R] [Algebra ℂ R] (x k : R) (s s' : ℂ)
    (hs : s' * s = 1) (h : k * x = s • (x * k)) : x * k = s' • (k * x) := by
  rw [h, smul_smul, hs, one_smul]

private theorem xl {R : Type} [Ring R] [Algebra ℂ R] (x k l : R) (s : ℂ)
    (hkl : k * l = 1) (hlk : l * k = 1) (h : k * x = s • (x * k)) :
    x * l = s • (l * x) := by
  calc x * l = l * k * x * l := by rw [hlk, one_mul]
    _ = l * (k * x) * l := by rw [mul_assoc l k x]
    _ = l * (s • (x * k)) * l := by rw [h]
    _ = s • (l * x * (k * l)) := by simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = s • (l * x) := by rw [hkl, mul_one]

private theorem lx {R : Type} [Ring R] [Algebra ℂ R] (x k l : R) (s s' : ℂ)
    (hs : s' * s = 1) (hkl : k * l = 1) (hlk : l * k = 1) (h : k * x = s • (x * k)) :
    l * x = s' • (x * l) := by
  rw [xl x k l s hkl hlk h, smul_smul, hs, one_smul]

private theorem lxk {R : Type} [Ring R] [Algebra ℂ R] (x k l : R) (s s' : ℂ)
    (hs : s' * s = 1) (hlk : l * k = 1) (h : k * x = s • (x * k)) :
    l * x * k = s' • x := by
  calc l * x * k = l * (x * k) := mul_assoc _ _ _
    _ = l * (s' • (k * x)) := by rw [xk x k s s' hs h]
    _ = s' • (l * k * x) := by simp only [mul_smul_comm, mul_assoc]
    _ = s' • x := by rw [hlk, one_mul]

private theorem conjA {R : Type} [Ring R] [Algebra ℂ R] (x k l : R) (s' : ℂ)
    (hkl : k * l = 1) (hlxk : l * x * k = s' • x) :
    l * -(x * k) = s' • (-(x * k) * l) := by
  rw [mul_neg, neg_mul, smul_neg, neg_inj, ← mul_assoc, hlxk, mul_assoc x k l, hkl, mul_one]

private theorem conjB {R : Type} [Ring R] [Algebra ℂ R] (x l : R) (s' : ℂ)
    (hlx : l * x = s' • (x * l)) :
    l * -(l * x) = s' • (-(l * x) * l) := by
  rw [mul_neg, neg_mul, smul_neg, neg_inj]
  calc l * (l * x) = l * (s' • (x * l)) := by rw [hlx]
    _ = s' • (l * x * l) := by simp only [mul_smul_comm, mul_assoc]

private theorem lfek {R : Type} [Ring R] [Algebra ℂ R] (e f k l : R) (a b : ℂ)
    (hab : a * b = 1) (hlk : l * k = 1)
    (hLF : l * f = a • (f * l)) (hEK : e * k = b • (k * e)) :
    l * f * e * k = f * e := by
  calc l * f * e * k = l * f * (e * k) := by simp only [mul_assoc]
    _ = a • (f * l) * (b • (k * e)) := by rw [hLF, hEK]
    _ = (a * b) • (f * (l * k) * e) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        rw [mul_comm b a]
    _ = f * e := by rw [hab, one_smul, hlk, mul_one]

private theorem comT {R : Type} [Ring R] [Algebra ℂ R] (e f k l : R) (c : ℂ)
    (hkl : k * l = 1) (hlk : l * k = 1) (hef : e * f - f * e = c • (k - l))
    (hlfek : l * f * e * k = f * e) :
    -(f * k) * -(l * e) - -(l * e) * -(f * k) = c • (l - k) := by
  have hef' : e * f = f * e + c • (k - l) := by
    rw [← hef]
    abel
  have h1 : f * k * (l * e) = f * e := by
    calc f * k * (l * e) = f * (k * l) * e := by simp only [mul_assoc]
      _ = f * e := by rw [hkl, mul_one]
  have h2 : l * e * (f * k) = f * e + c • (k - l) := by
    calc l * e * (f * k) = l * (e * f) * k := by simp only [mul_assoc]
      _ = l * (f * e + c • (k - l)) * k := by rw [hef']
      _ = l * f * e * k + c • (l * k * k - l * (l * k)) := by
          simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
            mul_assoc]
      _ = f * e + c • (k - l) := by rw [hlfek, hlk, one_mul, mul_one]
  rw [neg_mul_neg, neg_mul_neg, h1, h2, sub_add_cancel_left, ← smul_neg, neg_sub]

private theorem comS {R : Type} [Ring R] [Algebra ℂ R] (e f k l : R) (c : ℂ)
    (hkl : k * l = 1) (hef : e * f - f * e = c • (k - l))
    (hlfek : l * f * e * k = f * e) :
    -(l * f) * -(e * k) - -(e * k) * -(l * f) = c • (l - k) := by
  have h1 : l * f * (e * k) = f * e := by
    rw [← mul_assoc]
    exact hlfek
  have h2 : e * k * (l * f) = e * f := by
    calc e * k * (l * f) = e * (k * l) * f := by simp only [mul_assoc]
      _ = e * f := by rw [hkl, mul_one]
  rw [neg_mul_neg, neg_mul_neg, h1, h2, ← neg_sub (e * f) (f * e), hef, ← smul_neg, neg_sub]

private theorem cancelR {R : Type} [Ring R] (x k l : R) (hkl : k * l = 1) :
    -(-(x * k) * l) = x := by
  rw [neg_mul, neg_neg, mul_assoc, hkl, mul_one]

private theorem cancelL {R : Type} [Ring R] (x k l : R) (hkl : k * l = 1) :
    -(k * -(l * x)) = x := by
  rw [mul_neg, neg_neg, ← mul_assoc, hkl, one_mul]

/-- The images of Lusztig's `T` satisfy the rank-one relations again. -/
private theorem rels_T {R : Type} [Ring R] [Algebra ℂ R] {a b c : ℂ} {e f k l : R}
    (hab : a * b = 1) (hba : b * a = 1) (h : Rels a b c e f k l) :
    Rels a b c (-(f * k)) (-(l * e)) l k := by
  obtain ⟨hkl, hlk, hke, hkf, hef⟩ := h
  exact ⟨hlk, hkl,
    conjA f k l a hkl (lxk f k l b a hab hlk hkf),
    conjB e l b (lx e k l a b hba hkl hlk hke),
    comT e f k l c hkl hlk hef
      (lfek e f k l a b hab hlk (lx f k l b a hab hkl hlk hkf) (xk e k a b hba hke))⟩

/-- The images of the inverse of `T` satisfy the rank-one relations again. -/
private theorem rels_S {R : Type} [Ring R] [Algebra ℂ R] {a b c : ℂ} {e f k l : R}
    (hab : a * b = 1) (hba : b * a = 1) (h : Rels a b c e f k l) :
    Rels a b c (-(l * f)) (-(e * k)) l k := by
  obtain ⟨hkl, hlk, hke, hkf, hef⟩ := h
  exact ⟨hlk, hkl,
    conjB f l a (lx f k l b a hab hkl hlk hkf),
    conjA e k l b hkl (lxk e k l a b hba hlk hke),
    comS e f k l c hkl hef
      (lfek e f k l a b hab hlk (lx f k l b a hab hkl hlk hkf) (xk e k a b hba hke))⟩

private def swapGen {I : Type} {R : Type} (e f k l : R) : Gen I → R
  | .E _ => e
  | .F _ => f
  | .K _ => k
  | .Kinv _ => l

private theorem respects {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I)
    {R : Type} [Ring R] [Algebra ℂ R] (e f k l : R)
    (h : Rels (q ^ ((d i : ℤ) * A i i)) (q ^ (-((d i : ℤ) * A i i)))
      ((q ^ d i - (q ^ d i)⁻¹)⁻¹) e f k l) :
    ∀ ⦃x y⦄, Rel A d q x y →
      FreeAlgebra.lift ℂ (swapGen e f k l) x = FreeAlgebra.lift ℂ (swapGen e f k l) y := by
  obtain ⟨hkl, hlk, hke, hkf, hef⟩ := h
  intro x y hxy
  cases hxy with
  | K_Kinv j =>
      simp only [map_mul, map_one, X, FreeAlgebra.lift_ι_apply, swapGen]
      exact hkl
  | Kinv_K j =>
      simp only [map_mul, map_one, X, FreeAlgebra.lift_ι_apply, swapGen]
      exact hlk
  | K_K j j' => simp only [map_mul, X, FreeAlgebra.lift_ι_apply, swapGen]
  | K_E j j' =>
      simp only [map_mul, map_smul, X, FreeAlgebra.lift_ι_apply, swapGen]
      rw [Subsingleton.elim j' j, Subsingleton.elim j i]
      exact hke
  | K_F j j' =>
      simp only [map_mul, map_smul, X, FreeAlgebra.lift_ι_apply, swapGen]
      rw [Subsingleton.elim j' j, Subsingleton.elim j i]
      exact hkf
  | E_F j j' =>
      simp only [if_pos (Subsingleton.elim j j'), map_sub, map_mul, map_smul, X,
        FreeAlgebra.lift_ι_apply, swapGen]
      rw [Subsingleton.elim j i]
      exact hef
  | serre_E j j' hne => exact (hne (Subsingleton.elim j j')).elim
  | serre_F j j' hne => exact (hne (Subsingleton.elim j j')).elim

/-- Universal property of the rank-one algebra. -/
private noncomputable def homOf {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I)
    {R : Type} [Ring R] [Algebra ℂ R] (e f k l : R)
    (h : Rels (q ^ ((d i : ℤ) * A i i)) (q ^ (-((d i : ℤ) * A i i)))
      ((q ^ d i - (q ^ d i)⁻¹)⁻¹) e f k l) :
    Uq A d q →ₐ[ℂ] R :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (swapGen e f k l), respects A d q i e f k l h⟩

private theorem homOf_gen {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I)
    {R : Type} [Ring R] [Algebra ℂ R] (e f k l : R)
    (h : Rels (q ^ ((d i : ℤ) * A i i)) (q ^ (-((d i : ℤ) * A i i)))
      ((q ^ d i - (q ^ d i)⁻¹)⁻¹) e f k l) (g : Gen I) :
    homOf A d q i e f k l h (gen A d q g) = swapGen e f k l g := by
  rw [homOf, gen, RingQuot.liftAlgHom_mkAlgHom_apply, X, FreeAlgebra.lift_ι_apply]

/-- The generators of `Uq` satisfy the rank-one relations. -/
private theorem uq_rels {I : Type} [DecidableEq I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) :
    Rels (q ^ ((d i : ℤ) * A i i)) (q ^ (-((d i : ℤ) * A i i)))
      ((q ^ d i - (q ^ d i)⁻¹)⁻¹)
      (gen A d q (.E i)) (gen A d q (.F i)) (gen A d q (.K i)) (gen A d q (.Kinv i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := RingQuot.mkAlgHom_rel ℂ (Rel.K_Kinv i : Rel A d q _ _)
    rw [map_mul, map_one] at h
    exact h
  · have h := RingQuot.mkAlgHom_rel ℂ (Rel.Kinv_K i : Rel A d q _ _)
    rw [map_mul, map_one] at h
    exact h
  · have h := RingQuot.mkAlgHom_rel ℂ (Rel.K_E i i : Rel A d q _ _)
    rw [map_mul, map_smul, map_mul] at h
    exact h
  · have h := RingQuot.mkAlgHom_rel ℂ (Rel.K_F i i : Rel A d q _ _)
    rw [map_mul, map_smul, map_mul] at h
    exact h
  · have h := RingQuot.mkAlgHom_rel ℂ (Rel.E_F i i : Rel A d q _ _)
    rw [if_pos rfl, map_sub, map_mul, map_mul, map_smul, map_sub] at h
    exact h

private theorem uq_KL {I : Type} [DecidableEq I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) :
    gen A d q (.K i) * gen A d q (.Kinv i) = 1 := by
  obtain ⟨hkl, _⟩ := uq_rels A d q i
  exact hkl

private theorem coef_ab {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I)
    (hq : q ≠ 0) :
    q ^ ((d i : ℤ) * A i i) * q ^ (-((d i : ℤ) * A i i)) = 1 := by
  rw [zpow_neg]
  exact mul_inv_cancel₀ (zpow_ne_zero _ hq)

private theorem coef_ba {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I)
    (hq : q ≠ 0) :
    q ^ (-((d i : ℤ) * A i i)) * q ^ ((d i : ℤ) * A i i) = 1 := by
  rw [zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ hq)

/-- Lusztig's map `T` as an algebra endomorphism. -/
private noncomputable def fwd {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (hq : q ≠ 0) :
    Uq A d q →ₐ[ℂ] Uq A d q :=
  homOf A d q i (-(gen A d q (.F i) * gen A d q (.K i)))
    (-(gen A d q (.Kinv i) * gen A d q (.E i))) (gen A d q (.Kinv i)) (gen A d q (.K i))
    (rels_T (coef_ab A d q i hq) (coef_ba A d q i hq) (uq_rels A d q i))

/-- The inverse of `T` as an algebra endomorphism. -/
private noncomputable def bwd {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (hq : q ≠ 0) :
    Uq A d q →ₐ[ℂ] Uq A d q :=
  homOf A d q i (-(gen A d q (.Kinv i) * gen A d q (.F i)))
    (-(gen A d q (.E i) * gen A d q (.K i))) (gen A d q (.Kinv i)) (gen A d q (.K i))
    (rels_S (coef_ab A d q i hq) (coef_ba A d q i hq) (uq_rels A d q i))

private theorem fwd_E {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (hq : q ≠ 0) :
    fwd A d q i hq (gen A d q (.E i)) = -(gen A d q (.F i) * gen A d q (.K i)) := by
  rw [fwd, homOf_gen]
  rfl

private theorem fwd_F {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (hq : q ≠ 0) :
    fwd A d q i hq (gen A d q (.F i)) = -(gen A d q (.Kinv i) * gen A d q (.E i)) := by
  rw [fwd, homOf_gen]
  rfl

private theorem fwd_K {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (hq : q ≠ 0) :
    fwd A d q i hq (gen A d q (.K i)) = gen A d q (.Kinv i) := by
  rw [fwd, homOf_gen]
  rfl

private theorem fwd_L {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (hq : q ≠ 0) :
    fwd A d q i hq (gen A d q (.Kinv i)) = gen A d q (.K i) := by
  rw [fwd, homOf_gen]
  rfl

private theorem bwd_E {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (hq : q ≠ 0) :
    bwd A d q i hq (gen A d q (.E i)) = -(gen A d q (.Kinv i) * gen A d q (.F i)) := by
  rw [bwd, homOf_gen]
  rfl

private theorem bwd_F {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (hq : q ≠ 0) :
    bwd A d q i hq (gen A d q (.F i)) = -(gen A d q (.E i) * gen A d q (.K i)) := by
  rw [bwd, homOf_gen]
  rfl

private theorem bwd_K {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (hq : q ≠ 0) :
    bwd A d q i hq (gen A d q (.K i)) = gen A d q (.Kinv i) := by
  rw [bwd, homOf_gen]
  rfl

private theorem bwd_L {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (hq : q ≠ 0) :
    bwd A d q i hq (gen A d q (.Kinv i)) = gen A d q (.K i) := by
  rw [bwd, homOf_gen]
  rfl

/-- Two algebra endomorphisms of `Uq` that agree on the generators are equal. -/
private theorem hom_ext_gen {I : Type} [DecidableEq I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (φ ψ : Uq A d q →ₐ[ℂ] Uq A d q)
    (h : ∀ g : Gen I, φ (gen A d q g) = ψ (gen A d q g)) : φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext g
  exact h g

private theorem bwd_fwd {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (hq : q ≠ 0) :
    (bwd A d q i hq).comp (fwd A d q i hq) = AlgHom.id ℂ (Uq A d q) := by
  apply hom_ext_gen A d q
  intro g
  show bwd A d q i hq (fwd A d q i hq (gen A d q g)) = gen A d q g
  cases g with
  | E j =>
      rw [Subsingleton.elim j i, fwd_E, map_neg, map_mul, bwd_F, bwd_K]
      exact cancelR _ _ _ (uq_KL A d q i)
  | F j =>
      rw [Subsingleton.elim j i, fwd_F, map_neg, map_mul, bwd_L, bwd_E]
      exact cancelL _ _ _ (uq_KL A d q i)
  | K j => rw [Subsingleton.elim j i, fwd_K, bwd_L]
  | Kinv j => rw [Subsingleton.elim j i, fwd_L, bwd_K]

private theorem fwd_bwd {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (hq : q ≠ 0) :
    (fwd A d q i hq).comp (bwd A d q i hq) = AlgHom.id ℂ (Uq A d q) := by
  apply hom_ext_gen A d q
  intro g
  show fwd A d q i hq (bwd A d q i hq (gen A d q g)) = gen A d q g
  cases g with
  | E j =>
      rw [Subsingleton.elim j i, bwd_E, map_neg, map_mul, fwd_L, fwd_F]
      exact cancelL _ _ _ (uq_KL A d q i)
  | F j =>
      rw [Subsingleton.elim j i, bwd_F, map_neg, map_mul, fwd_E, fwd_K]
      exact cancelR _ _ _ (uq_KL A d q i)
  | K j => rw [Subsingleton.elim j i, bwd_K, fwd_L]
  | Kinv j => rw [Subsingleton.elim j i, bwd_L, fwd_K]

/-- Lusztig's automorphism `T` in rank one. -/
private noncomputable def lusztigT {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (hq : q ≠ 0) :
    Uq A d q ≃ₐ[ℂ] Uq A d q :=
  AlgEquiv.ofAlgHom (fwd A d q i hq) (bwd A d q i hq) (fwd_bwd A d q i hq) (bwd_fwd A d q i hq)

private theorem lusztigT_apply {I : Type} [DecidableEq I] [Subsingleton I]
    (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i : I) (hq : q ≠ 0) (x : Uq A d q) :
    lusztigT A d q i hq x = fwd A d q i hq x := rfl

end RankOneLusztigAction

open RankOneLusztigAction in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_120452_R1.H2 := by
  intro I _ _ A d q hA hsub hq _
  have : Subsingleton I := hsub
  obtain ⟨i⟩ := hA.2.2.2.2.2.1
  have hrel : ∀ r ∈ braidRels A,
      FreeGroup.lift (fun _ : I => lusztigT A d q i hq) r = 1 := by
    intro r hr
    obtain ⟨⟨j, j'⟩, rfl⟩ : ∃ p : I × I,
        alt p.1 p.2 (coxeterNum A p.1 p.2) * (alt p.2 p.1 (coxeterNum A p.1 p.2))⁻¹ = r := hr
    have hjj : j' = j := Subsingleton.elim j' j
    rw [hjj]
    simp only [mul_inv_cancel, map_one]
  refine ⟨PresentedGroup.toGroup hrel, ?_⟩
  intro j
  rw [Subsingleton.elim j i, PresentedGroup.toGroup.of]
  refine ⟨(lusztigT_apply A d q i hq _).trans (fwd_E A d q i hq),
    (lusztigT_apply A d q i hq _).trans (fwd_F A d q i hq),
    (lusztigT_apply A d q i hq _).trans (fwd_K A d q i hq),
    (lusztigT_apply A d q i hq _).trans (fwd_L A d q i hq), ?_⟩
  intro j' hne
  exact (hne (Subsingleton.elim j' i)).elim
