import OMAReductions.R_minc_integer_regular_minimum_permanent_R1
import Mathlib

open scoped BigOperators
open Finset

namespace GurvitsPermanent

private def PosHomog {k : ℕ} (d : ℕ) (p : MvPolynomial (Fin k) ℝ) : Prop :=
  (∀ m : Fin k →₀ ℕ, (∑ j : Fin k, m j) = d → 0 < p.coeff m) ∧
  (∀ m : Fin k →₀ ℕ, (∑ j : Fin k, m j) ≠ d → p.coeff m = 0)

private def StrongStable {k : ℕ} (p : MvPolynomial (Fin k) ℝ) : Prop :=
  ∀ z : Fin k → ℂ, (∀ i, 0 ≤ (z i).im) → (∃ i, 0 < (z i).im) → MvPolynomial.aeval z p ≠ 0

private def CapGe {k : ℕ} (C : ℝ) (p : MvPolynomial (Fin k) ℝ) : Prop :=
  ∀ x : Fin k → ℝ, (∀ i, 0 < x i) → C * (∏ i, x i) ≤ MvPolynomial.eval x p

private lemma aeval_finSuccEquiv {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {k : ℕ} (p : MvPolynomial (Fin (k + 1)) R) (w : S) (z : Fin k → S) :
    Polynomial.eval w ((MvPolynomial.finSuccEquiv R k p).map (MvPolynomial.aeval z).toRingHom) =
      MvPolynomial.aeval (Fin.cons w z) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]
    congr 1
    refine Fin.cases ?_ ?_ i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · intro j
      simp [MvPolynomial.finSuccEquiv_X_succ]

private lemma eval_finSuccEquiv {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ)
    (w : ℝ) (x : Fin k → ℝ) :
    Polynomial.eval w ((MvPolynomial.finSuccEquiv ℝ k p).map (MvPolynomial.eval x)) =
      MvPolynomial.eval (Fin.cons w x) p := by
  simpa [MvPolynomial.aeval_def] using aeval_finSuccEquiv (R := ℝ) (S := ℝ) p w x

private lemma finSuccEquiv_coeff_coeff_eq {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ)
    (i : ℕ) (m : Fin k →₀ ℕ) :
    ((MvPolynomial.finSuccEquiv ℝ k p).coeff i).coeff m = p.coeff (Finsupp.cons i m) := by
  simpa using MvPolynomial.finSuccEquiv_coeff_coeff m p i

private lemma sum_finsupp_cons {k : ℕ} (i : ℕ) (m : Fin k →₀ ℕ) :
    (∑ j : Fin (k + 1), (Finsupp.cons i m) j) = i + ∑ j : Fin k, m j := by
  rw [Fin.sum_univ_succ]
  simp

private lemma posHomog_coeff_one {k : ℕ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hp : PosHomog (k + 1) p) :
    PosHomog k ((MvPolynomial.finSuccEquiv ℝ k p).coeff 1) := by
  constructor
  · intro m hm
    rw [finSuccEquiv_coeff_coeff_eq]
    exact hp.1 (Finsupp.cons 1 m) (by rw [sum_finsupp_cons, hm]; omega)
  · intro m hm
    rw [finSuccEquiv_coeff_coeff_eq]
    exact hp.2 (Finsupp.cons 1 m) (by rw [sum_finsupp_cons]; omega)

private lemma posHomog_eval_pos {k d : ℕ} {p : MvPolynomial (Fin k) ℝ}
    (hk : 0 < k ∨ d = 0) (hp : PosHomog d p) {x : Fin k → ℝ} (hx : ∀ i, 0 < x i) :
    0 < MvPolynomial.eval x p := by
  rw [MvPolynomial.eval_eq']
  have hnonneg : ∀ m ∈ p.support, 0 ≤ p.coeff m * ∏ i, x i ^ m i := by
    intro m _
    have hc : 0 ≤ p.coeff m := by
      by_cases hd : (∑ j : Fin k, m j) = d
      · exact le_of_lt (hp.1 m hd)
      · rw [hp.2 m hd]
    exact mul_nonneg hc (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hx i)) _)
  obtain ⟨m0, hm0⟩ : ∃ m0 : Fin k →₀ ℕ, (∑ j : Fin k, m0 j) = d := by
    rcases hk with hkpos | rfl
    · refine ⟨Finsupp.single ⟨0, hkpos⟩ d, ?_⟩
      simp
    · exact ⟨0, by simp⟩
  have hpos0 : 0 < p.coeff m0 * ∏ i, x i ^ m0 i :=
    mul_pos (hp.1 m0 hm0) (Finset.prod_pos fun i _ => pow_pos (hx i) _)
  have hmem0 : m0 ∈ p.support := MvPolynomial.mem_support_iff.mpr (ne_of_gt (hp.1 m0 hm0))
  exact lt_of_lt_of_le hpos0 (Finset.single_le_sum hnonneg hmem0)

private lemma finSuccEquiv_coeff_top {k : ℕ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hp : PosHomog (k + 1) p) :
    (MvPolynomial.finSuccEquiv ℝ k p).coeff (k + 1) =
      MvPolynomial.C (p.coeff (Finsupp.single 0 (k + 1))) ∧
    0 < p.coeff (Finsupp.single 0 (k + 1)) ∧
    ∀ i > k + 1, (MvPolynomial.finSuccEquiv ℝ k p).coeff i = 0 := by
  have htop_pos : 0 < p.coeff (Finsupp.single 0 (k + 1)) := by
    apply hp.1
    rw [Fintype.sum_eq_single (0 : Fin (k + 1))]
    · simp
    · intro j hj; simp [hj]
  refine ⟨?_, htop_pos, ?_⟩
  · ext m
    rw [finSuccEquiv_coeff_coeff_eq, MvPolynomial.coeff_C]
    by_cases hm : m = 0
    · subst hm
      have hcons : Finsupp.cons (k + 1) (0 : Fin k →₀ ℕ) = Finsupp.single 0 (k + 1) := by
        ext j
        refine Fin.cases ?_ ?_ j <;> simp
      simp [hcons]
    · have hsum_pos : 0 < ∑ j : Fin k, m j := by
        by_contra h0
        push Not at h0
        have hall : ∀ j : Fin k, m j = 0 := fun j => by
          have hle : m j ≤ ∑ i : Fin k, m i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        exact hm (Finsupp.ext hall)
      simp only [if_neg (Ne.symm hm)]
      exact hp.2 _ (by rw [sum_finsupp_cons]; omega)
  · intro i hi
    ext m
    rw [finSuccEquiv_coeff_coeff_eq, MvPolynomial.coeff_zero]
    exact hp.2 _ (by rw [sum_finsupp_cons]; omega)

private lemma prod_X_sub_C_eval_zero_and_coeff_one (s : Multiset ℂ) (hs : ∀ ρ ∈ s, ρ ≠ 0) :
    let Q : Polynomial ℂ := (s.map fun ρ => Polynomial.X - Polynomial.C ρ).prod
    Q.eval 0 ≠ 0 ∧ Q.coeff 1 = Q.eval 0 * (s.map fun ρ => (-ρ)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [Polynomial.coeff_one]
  | cons ρ t ih =>
    have hρ : ρ ≠ 0 := hs ρ (Multiset.mem_cons_self ρ t)
    have ht : ∀ r ∈ t, r ≠ 0 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    obtain ⟨hQt_nz, hQt_c1⟩ := ih ht
    set Qt : Polynomial ℂ := (t.map fun r => Polynomial.X - Polynomial.C r).prod
    have hQ : ((ρ ::ₘ t).map fun r => Polynomial.X - Polynomial.C r).prod =
        (Polynomial.X - Polynomial.C ρ) * Qt := by
      simp [Qt]
    rw [hQ]
    have hne : -ρ ≠ 0 := neg_ne_zero.mpr hρ
    refine ⟨?_, ?_⟩
    · simp [Polynomial.eval_mul, hρ, hQt_nz]
    · have hc1 : ((Polynomial.X - Polynomial.C ρ) * Qt).coeff 1 =
          Qt.coeff 0 + (-ρ) * Qt.coeff 1 := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
        ring
      have hev0 : ((Polynomial.X - Polynomial.C ρ) * Qt).eval 0 = (-ρ) * Qt.eval 0 := by
        simp [Polynomial.eval_mul]
      rw [hc1, hev0, hQt_c1, Polynomial.coeff_zero_eq_eval_zero, Multiset.map_cons,
          Multiset.sum_cons, mul_add]
      have hcancel : (-ρ) * Qt.eval 0 * (-ρ)⁻¹ = Qt.eval 0 := by
        field_simp [hne]
      rw [hcancel]
      ring

private lemma strongStable_coeff_one {k : ℕ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hp : PosHomog (k + 1) p) (hs : StrongStable p) :
    StrongStable ((MvPolynomial.finSuccEquiv ℝ k p).coeff 1) := by
  intro z hz_ge ⟨i0, hi0⟩
  let P := MvPolynomial.finSuccEquiv ℝ k p
  let f : Polynomial ℂ := P.map (MvPolynomial.aeval z).toRingHom
  obtain ⟨htop_eq, htop_pos, habove⟩ := finSuccEquiv_coeff_top hp
  have hf_top : f.coeff (k + 1) = Complex.ofReal (p.coeff (Finsupp.single (0 : Fin (k + 1)) (k + 1))) := by
    simp [f, P, Polynomial.coeff_map, htop_eq]
  have hf_top_ne : f.coeff (k + 1) ≠ 0 := by
    rw [hf_top]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt htop_pos)
  have hf_deg_le : f.natDegree ≤ k + 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    simp [f, P, Polynomial.coeff_map, habove i hi]
  have hf_deg : f.natDegree = k + 1 :=
    le_antisymm hf_deg_le (Polynomial.le_natDegree_of_ne_zero hf_top_ne)
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hf_top_ne
    exact hf_top_ne rfl
  have hf_nz_upper : ∀ w : ℂ, 0 ≤ w.im → f.eval w ≠ 0 := by
    intro w hw
    have hev : f.eval w = MvPolynomial.aeval (Fin.cons w z) p := aeval_finSuccEquiv p w z
    rw [hev]
    apply hs (Fin.cons w z)
    · intro j
      refine Fin.cases ?_ ?_ j
      · simpa using hw
      · intro i; simpa using hz_ge i
    · exact ⟨i0.succ, by simpa using hi0⟩
  have hroots_im : ∀ ρ ∈ f.roots, ρ.im < 0 := by
    intro ρ hρ
    have hroot : f.eval ρ = 0 := Polynomial.isRoot_of_mem_roots hρ
    by_contra hge
    push Not at hge
    exact hf_nz_upper ρ hge hroot
  have hroots_nz : ∀ ρ ∈ f.roots, ρ ≠ 0 := by
    intro ρ hρ h0
    have := hroots_im ρ hρ
    rw [h0] at this
    simp at this
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hfact : f = Polynomial.C f.leadingCoeff *
      (f.roots.map fun ρ => Polynomial.X - Polynomial.C ρ).prod :=
    hsplits.eq_prod_roots
  have hcard : f.roots.card = k + 1 := by
    rw [← hf_deg]
    exact hsplits.natDegree_eq_card_roots.symm
  obtain ⟨hQ_nz, hQ_c1⟩ := prod_X_sub_C_eval_zero_and_coeff_one f.roots hroots_nz
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hf_c1 : f.coeff 1 = f.eval 0 * (f.roots.map fun ρ => (-ρ)⁻¹).sum := by
    conv_lhs => rw [hfact]
    rw [Polynomial.coeff_C_mul, hQ_c1]
    have hev0 : f.eval 0 = f.leadingCoeff *
        ((f.roots.map fun ρ => Polynomial.X - Polynomial.C ρ).prod).eval 0 := by
      conv_lhs => rw [hfact]
      simp [Polynomial.eval_mul]
    rw [hev0, mul_assoc]
  have hsum_im_neg : ((f.roots.map fun ρ => (-ρ)⁻¹).sum).im < 0 := by
    have hterm : ∀ ρ ∈ f.roots, ((-ρ)⁻¹).im < 0 := by
      intro ρ hρ
      have him : ρ.im < 0 := hroots_im ρ hρ
      have hnsq : 0 < Complex.normSq (-ρ) := Complex.normSq_pos.mpr (neg_ne_zero.mpr (hroots_nz ρ hρ))
      rw [Complex.inv_im, Complex.neg_im, neg_neg]
      exact div_neg_of_neg_of_pos him hnsq
    have hmap_im : ((f.roots.map fun ρ => (-ρ)⁻¹).sum).im =
        (f.roots.map fun ρ => ((-ρ)⁻¹).im).sum := by
      have : ∀ s : Multiset ℂ, (s.sum).im = (s.map Complex.im).sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih => simp [ih]
      rw [this, Multiset.map_map]
      rfl
    rw [hmap_im]
    have hne_empty : f.roots ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hcard
      omega
    obtain ⟨ρ0, hρ0⟩ := Multiset.exists_mem_of_ne_zero hne_empty
    have hsplit_s : f.roots = ρ0 ::ₘ (f.roots.erase ρ0) := (Multiset.cons_erase hρ0).symm
    rw [hsplit_s, Multiset.map_cons, Multiset.sum_cons]
    have hrest_le : ((f.roots.erase ρ0).map fun ρ => ((-ρ)⁻¹).im).sum ≤ 0 := by
      have : ∀ s : Multiset ℝ, (∀ r ∈ s, r ≤ 0) → s.sum ≤ 0 := by
        intro s hs'
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          rw [Multiset.sum_cons]
          exact add_nonpos (hs' a (Multiset.mem_cons_self _ _))
            (ih fun r hr => hs' r (Multiset.mem_cons_of_mem hr))
      apply this
      intro r hr
      obtain ⟨ρ, hρ_er, rfl⟩ := Multiset.mem_map.mp hr
      exact le_of_lt (hterm ρ (Multiset.mem_of_mem_erase hρ_er))
    linarith [hterm ρ0 hρ0]
  have hsum_ne : (f.roots.map fun ρ => (-ρ)⁻¹).sum ≠ 0 := by
    intro h0
    rw [h0] at hsum_im_neg
    simp at hsum_im_neg
  have hf_c1_ne : f.coeff 1 ≠ 0 := by
    rw [hf_c1]
    exact mul_ne_zero (hf_nz_upper 0 (by simp)) hsum_ne
  simpa [f, P, Polynomial.coeff_map] using hf_c1_ne

private lemma eval_map_ofReal (g : Polynomial ℝ) (t : ℝ) :
    (g.map (algebraMap ℝ ℂ)).eval (Complex.ofReal t) = Complex.ofReal (g.eval t) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | monomial n a =>
    simp [Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma list_sum_fin (L : List ℝ) (f : ℝ → ℝ) :
    (L.map f).sum = ∑ i : Fin L.length, f (L.get i) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      List.get_eq_getElem]
    exact congrArg (f a + ·) ih

private lemma list_prod_fin (L : List ℝ) (f : ℝ → ℝ) :
    (L.map f).prod = ∏ i : Fin L.length, f (L.get i) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ,
      List.get_eq_getElem]
    exact congrArg (f a * ·) ih

private lemma eval_map_ofReal_conj (g : Polynomial ℝ) (w : ℂ) :
    (g.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ w) =
      starRingEnd ℂ ((g.map (algebraMap ℝ ℂ)).eval w) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | monomial n a =>
    simp [Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma capGe_step_zero' {C : ℝ} {p : MvPolynomial (Fin 1) ℝ}
    (hp : PosHomog 1 p) (hcap : CapGe C p) :
    CapGe ((((0 : ℕ) : ℝ) / ((0 + 1 : ℕ) : ℝ)) ^ 0 * C) ((MvPolynomial.finSuccEquiv ℝ 0 p).coeff 1) := by
  intro x _
  simp only [Nat.cast_zero, zero_div, pow_zero, one_mul, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one]
  have h1 := hcap (fun _ => 1) (fun _ => zero_lt_one)
  simp only [Finset.prod_const_one, mul_one] at h1
  have hP0 : (MvPolynomial.finSuccEquiv ℝ 0 p).coeff 0 = 0 := by
    ext m
    rw [finSuccEquiv_coeff_coeff_eq, MvPolynomial.coeff_zero]
    exact hp.2 _ (by rw [sum_finsupp_cons]; simp)
  obtain ⟨_htop_eq, _, habove⟩ := finSuccEquiv_coeff_top hp
  have hev1 : MvPolynomial.eval (fun _ : Fin 1 => (1 : ℝ)) p =
      MvPolynomial.eval x ((MvPolynomial.finSuccEquiv ℝ 0 p).coeff 1) := by
    have hcons : (fun _ : Fin 1 => (1 : ℝ)) = Fin.cons (1 : ℝ) x := by
      ext i
      fin_cases i
      rfl
    rw [hcons, ← eval_finSuccEquiv]
    let g := (MvPolynomial.finSuccEquiv ℝ 0 p).map (MvPolynomial.eval x)
    have hg_deg : g.natDegree ≤ 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      simp [g, Polynomial.coeff_map, habove i hi]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hg_deg)]
    simp [g, Finset.sum_range_succ, Polynomial.coeff_map, hP0]
  linarith

private lemma capGe_step_pos {k : ℕ} (hk_pos : 0 < k) {C : ℝ} (_hC : 0 < C)
    {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hp : PosHomog (k + 1) p) (hs : StrongStable p) (hcap : CapGe C p) :
    CapGe (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k * C) ((MvPolynomial.finSuccEquiv ℝ k p).coeff 1) := by
  intro x hx
  set Xprod : ℝ := ∏ i : Fin k, x i
  have hXprod : 0 < Xprod := Finset.prod_pos fun i _ => hx i
  let P := MvPolynomial.finSuccEquiv ℝ k p
  let g : Polynomial ℝ := P.map (MvPolynomial.eval x)
  obtain ⟨htop_eq, htop_pos, habove⟩ := finSuccEquiv_coeff_top hp
  have hg_top : g.coeff (k + 1) = p.coeff (Finsupp.single 0 (k + 1)) := by
    simp [g, P, Polynomial.coeff_map, htop_eq]
  have hg_deg_le : g.natDegree ≤ k + 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    simp [g, P, Polynomial.coeff_map, habove i hi]
  have hg_deg : g.natDegree = k + 1 :=
    le_antisymm hg_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hg_top]; exact ne_of_gt htop_pos))
  have hg_coeff_pos : ∀ j ≤ k + 1, 0 < g.coeff j := by
    intro j hj
    simp only [g, P, Polynomial.coeff_map]
    apply posHomog_eval_pos (d := k + 1 - j) (Or.inl hk_pos)
    · constructor
      · intro mm hmm
        rw [finSuccEquiv_coeff_coeff_eq]
        exact hp.1 _ (by rw [sum_finsupp_cons, hmm]; omega)
      · intro mm hmm
        rw [finSuccEquiv_coeff_coeff_eq]
        exact hp.2 _ (by rw [sum_finsupp_cons]; omega)
    · exact hx
  have hg_nonneg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g.eval t := by
    intro t ht
    rw [Polynomial.eval_eq_sum_range' (by omega : g.natDegree < k + 2)]
    have h0_mem : 0 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
    have h0_pos : 0 < g.coeff 0 * t ^ 0 := by
      simpa using hg_coeff_pos 0 (Nat.zero_le _)
    have hnn : ∀ j ∈ Finset.range (k + 2), 0 ≤ g.coeff j * t ^ j := by
      intro j hj
      have hj' : j ≤ k + 1 := by have := Finset.mem_range.mp hj; omega
      exact mul_nonneg (le_of_lt (hg_coeff_pos j hj')) (pow_nonneg ht j)
    exact lt_of_lt_of_le h0_pos (Finset.single_le_sum hnn h0_mem)
  let gC : Polynomial ℂ := g.map (algebraMap ℝ ℂ)
  have hgC_eval : ∀ w : ℂ, gC.eval w = MvPolynomial.aeval (Fin.cons w (fun i => (x i : ℂ))) p := by
    intro w
    have hmap : gC = P.map (MvPolynomial.aeval (fun i => (x i : ℂ))).toRingHom := by
      dsimp [gC, g]
      rw [Polynomial.map_map]
      congr 1
      ext a
      · simp
      · simp
    rw [hmap]
    exact aeval_finSuccEquiv p w (fun i => (x i : ℂ))
  have hroots_real : ∀ ρ ∈ gC.roots, ρ.im = 0 ∧ ρ.re < 0 := by
    intro ρ hρ
    have hroot : gC.eval ρ = 0 := Polynomial.isRoot_of_mem_roots hρ
    have him0 : ρ.im = 0 := by
      rcases lt_trichotomy ρ.im 0 with hneg | hzero | hpos
      · exfalso
        have hconj_pos : 0 < (starRingEnd ℂ ρ).im := by simp [hneg]
        have hnz : gC.eval (starRingEnd ℂ ρ) ≠ 0 := by
          rw [hgC_eval]
          apply hs
          · intro j
            refine Fin.cases ?_ ?_ j
            · simpa using le_of_lt hconj_pos
            · intro i; simp
          · exact ⟨0, by simpa using hconj_pos⟩
        have hzero' : gC.eval (starRingEnd ℂ ρ) = 0 := by
          rw [eval_map_ofReal_conj, hroot, map_zero]
        exact hnz hzero'
      · exact hzero
      · exfalso
        have hnz : gC.eval ρ ≠ 0 := by
          rw [hgC_eval]
          apply hs
          · intro j
            refine Fin.cases ?_ ?_ j
            · simpa using le_of_lt hpos
            · intro i; simp
          · exact ⟨0, by simpa using hpos⟩
        exact hnz hroot
    have hρ_eq : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simp [him0])
    have hg_zero : g.eval ρ.re = 0 := by
      have : ((g.eval ρ.re : ℝ) : ℂ) = 0 := by
        rw [← eval_map_ofReal, ← hρ_eq]
        exact hroot
      exact Complex.ofReal_eq_zero.mp this
    have hre_neg : ρ.re < 0 := by
      by_contra hge
      push Not at hge
      exact ne_of_gt (hg_nonneg_pos ρ.re hge) hg_zero
    exact ⟨him0, hre_neg⟩
  have hsplits : gC.Splits := IsAlgClosed.splits gC
  have hgC_deg : gC.natDegree = k + 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hg_deg]
  have hgC_lc : gC.leadingCoeff = (g.leadingCoeff : ℂ) :=
    Polynomial.leadingCoeff_map_of_injective (show Function.Injective (algebraMap ℝ ℂ) from Complex.ofReal_injective) g
  have hfact : gC = Polynomial.C (g.leadingCoeff : ℂ) *
      (gC.roots.map fun ρ => Polynomial.X - Polynomial.C ρ).prod := by
    rw [← hgC_lc]
    exact hsplits.eq_prod_roots
  have hcard : gC.roots.card = k + 1 := by
    rw [← hgC_deg]
    exact hsplits.natDegree_eq_card_roots.symm
  have hroots_nz : ∀ ρ ∈ gC.roots, ρ ≠ 0 := by
    intro ρ hρ h0
    have := (hroots_real ρ hρ).2
    rw [h0] at this
    simp at this
  set Λ : Multiset ℝ := gC.roots.map fun ρ => -ρ.re
  have hΛ_card : Λ.card = k + 1 := by simp [Λ, hcard]
  have hΛ_pos : ∀ r ∈ Λ, 0 < r := by
    intro r hr
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hr
    linarith [(hroots_real ρ hρ).2]
  have hg_eval_prod : ∀ t : ℝ, g.eval t = g.leadingCoeff * (Λ.map fun r => t + r).prod := by
    intro t
    apply Complex.ofReal_injective
    have hlhs : ((g.eval t : ℝ) : ℂ) = gC.eval (t : ℂ) := (eval_map_ofReal g t).symm
    rw [hlhs, hfact]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
      Complex.ofReal_mul]
    congr 1
    have hmap_eq : (gC.roots.map fun ρ => (t : ℂ) - ρ) =
        (Λ.map fun r => ((t + r : ℝ) : ℂ)) := by
      dsimp [Λ]
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun ρ hρ => ?_
      have him0 := (hroots_real ρ hρ).1
      apply Complex.ext
      · simp [sub_eq_add_neg]
      · simp [him0]
    rw [hmap_eq]
    have hprod_cast : ((Λ.map fun r => t + r).prod : ℂ) =
        ((Λ.map fun r => t + r).map (algebraMap ℝ ℂ)).prod :=
      map_multiset_prod (algebraMap ℝ ℂ) _
    rw [hprod_cast]
    conv_rhs => rw [Multiset.map_map]
    rfl
  have hg0_pos : 0 < g.eval 0 := hg_nonneg_pos 0 (le_refl 0)
  have hΛ_prod_pos : 0 < Λ.prod := by
    have : ∀ s : Multiset ℝ, (∀ r ∈ s, 0 < r) → 0 < s.prod := by
      intro s hs'
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        rw [Multiset.prod_cons]
        exact mul_pos (hs' a (Multiset.mem_cons_self _ _))
          (ih fun r hr => hs' r (Multiset.mem_cons_of_mem hr))
    exact this Λ hΛ_pos
  have hg_eval_ratio : ∀ t : ℝ, g.eval t = g.eval 0 * (Λ.map fun r => 1 + t * r⁻¹).prod := by
    intro t
    rw [hg_eval_prod t, hg_eval_prod 0]
    simp only [zero_add, Multiset.map_id', mul_assoc]
    congr 1
    have hmul_prod : ∀ s : Multiset ℝ, (∀ r ∈ s, r ≠ 0) →
        s.prod * (s.map fun r => 1 + t * r⁻¹).prod = (s.map fun r => t + r).prod := by
      intro s hs'
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a u ih =>
        have ha : a ≠ 0 := hs' a (Multiset.mem_cons_self _ _)
        simp only [Multiset.map_cons, Multiset.prod_cons]
        rw [show a * u.prod * ((1 + t * a⁻¹) * (u.map fun r => 1 + t * r⁻¹).prod) =
            (a * (1 + t * a⁻¹)) * (u.prod * (u.map fun r => 1 + t * r⁻¹).prod) by ring]
        rw [ih fun r hr => hs' r (Multiset.mem_cons_of_mem hr)]
        congr 1
        field_simp [ha]
        ring
    exact (hmul_prod Λ (fun r hr => ne_of_gt (hΛ_pos r hr))).symm
  set S : ℝ := (Λ.map fun r => r⁻¹).sum
  have hg_c1 : g.coeff 1 = g.eval 0 * S := by
    apply Complex.ofReal_injective
    have hlhs : ((g.coeff 1 : ℝ) : ℂ) = gC.coeff 1 := by simp [gC, Polynomial.coeff_map]
    rw [hlhs]
    obtain ⟨_, hQ_c1⟩ := prod_X_sub_C_eval_zero_and_coeff_one gC.roots hroots_nz
    have hgC_c1 : gC.coeff 1 = gC.eval 0 * (gC.roots.map fun ρ => (-ρ)⁻¹).sum := by
      conv_lhs => rw [hfact]
      rw [Polynomial.coeff_C_mul, hQ_c1]
      have hev0 : gC.eval 0 = (g.leadingCoeff : ℂ) *
          ((gC.roots.map fun ρ => Polynomial.X - Polynomial.C ρ).prod).eval 0 := by
        conv_lhs => rw [hfact]
        simp [Polynomial.eval_mul]
      rw [hev0, mul_assoc]
    rw [hgC_c1]
    have hev0C : gC.eval 0 = ((g.eval 0 : ℝ) : ℂ) := by
      have h0 := eval_map_ofReal g 0
      simpa only [Complex.ofReal_zero] using h0
    have hSC : (gC.roots.map fun ρ => (-ρ)⁻¹).sum = (S : ℂ) := by
      have hsum_cast : (S : ℂ) = ((Λ.map fun r => r⁻¹).map (algebraMap ℝ ℂ)).sum :=
        map_multiset_sum (algebraMap ℝ ℂ) _
      rw [hsum_cast]
      dsimp [Λ]
      rw [Multiset.map_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun ρ hρ => ?_
      have hρ_eq : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simp [(hroots_real ρ hρ).1])
      conv_lhs => rw [hρ_eq]
      simp [Function.comp_def]
    rw [hev0C, hSC, Complex.ofReal_mul]
  have hS_pos : 0 < S := by
    have hg1_pos : 0 < g.coeff 1 := hg_coeff_pos 1 (by omega)
    nlinarith
  set t : ℝ := ((k + 1 : ℕ) : ℝ) / ((k : ℝ) * S)
  have ht_pos : 0 < t := by positivity
  have hcap_t : C * (t * Xprod) ≤ g.eval t := by
    have hcons_pos : ∀ j : Fin (k + 1), 0 < (Fin.cons t x : Fin (k + 1) → ℝ) j := by
      intro j
      cases j using Fin.cases with
      | zero => simpa using ht_pos
      | succ i => simpa using hx i
    have h := hcap (Fin.cons t x) hcons_pos
    rw [Fin.prod_univ_succ] at h
    simpa [Xprod, eval_finSuccEquiv, g, P] using h
  -- AM-GM on Λ (size k + 1)
  let L : List ℝ := Λ.toList
  have hL_len : L.length = k + 1 := by
    dsimp [L]
    rw [Multiset.length_toList, hΛ_card]
  let lam : Fin (k + 1) → ℝ := fun i => L.get (i.cast hL_len.symm)
  have hlam_mem : ∀ i : Fin (k + 1), lam i ∈ Λ := by
    intro i
    exact Multiset.mem_toList.mp (List.get_mem L _)
  have hlam_pos : ∀ i : Fin (k + 1), 0 < lam i := fun i => hΛ_pos _ (hlam_mem i)
  have hsum_lam : ∑ i : Fin (k + 1), (lam i)⁻¹ = S := by
    have h1 : S = (L.map fun r => r⁻¹).sum := by
      dsimp [S, L]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [h1, list_sum_fin]
    refine Finset.sum_equiv (finCongr hL_len.symm) (by simp) fun i _ => ?_
    rfl
  have hprod_lam : ∏ i : Fin (k + 1), (1 + t * (lam i)⁻¹) =
      (Λ.map fun r => 1 + t * r⁻¹).prod := by
    have h1 : (Λ.map fun r => 1 + t * r⁻¹).prod = (L.map fun r => 1 + t * r⁻¹).prod := by
      dsimp [L]
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [h1, list_prod_fin]
    refine Finset.prod_equiv (finCongr hL_len.symm) (by simp) fun i _ => ?_
    rfl
  have hamgm : (∏ i : Fin (k + 1), (1 + t * (lam i)⁻¹)) ≤
      (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) := by
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ)⁻¹) :=
      fun _ _ => by positivity
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin (k + 1))), (((k + 1 : ℕ) : ℝ)⁻¹) = 1 := by
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hk1_ne]
    have hz_nn : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), 0 ≤ 1 + t * (lam i)⁻¹ :=
      fun i _ => by have := hlam_pos i; positivity
    have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ => (((k + 1 : ℕ) : ℝ)⁻¹)) (fun i => 1 + t * (lam i)⁻¹) hw_nn hw_sum hz_nn
    have havg : ∑ i : Fin (k + 1), (((k + 1 : ℕ) : ℝ)⁻¹) * (1 + t * (lam i)⁻¹) =
        ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsum_lam]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hS_ne : S ≠ 0 := ne_of_gt hS_pos
      dsimp [t]
      field_simp [hk_ne, hk1_ne, hS_ne]
      push_cast
      ring
    rw [havg] at h1
    have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ =>
      Real.rpow_nonneg (hz_nn i (Finset.mem_univ i)) _) h1 (k + 1)
    have hlhs_pow : (∏ i : Fin (k + 1), (1 + t * (lam i)⁻¹) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) ^ (k + 1) =
        ∏ i : Fin (k + 1), (1 + t * (lam i)⁻¹) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hz_nn i (Finset.mem_univ i))]
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [inv_mul_cancel₀ hk1_ne, Real.rpow_one]
    rw [hlhs_pow] at hpow
    exact hpow
  have hbound : C * (t * Xprod) ≤ g.eval 0 * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) := by
    calc C * (t * Xprod) ≤ g.eval t := hcap_t
      _ = g.eval 0 * (Λ.map fun r => 1 + t * r⁻¹).prod := hg_eval_ratio t
      _ = g.eval 0 * (∏ i : Fin (k + 1), (1 + t * (lam i)⁻¹)) := by rw [hprod_lam]
      _ ≤ g.eval 0 * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hamgm (le_of_lt hg0_pos)
  have hcoeff1_eq : g.coeff 1 = MvPolynomial.eval x (P.coeff 1) := by
    simp [g, Polynomial.coeff_map]
  rw [← hcoeff1_eq, hg_c1]
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk1_pos_r : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hmul_pos : 0 < ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) * S := by positivity
  have hfinal := mul_le_mul_of_nonneg_left hbound (le_of_lt hmul_pos)
  have hlhs_simp : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) * S * (C * (t * Xprod)) =
      ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k * C * Xprod := by
    dsimp [t]
    rw [pow_succ]
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos_r
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk1_pos_r
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    field_simp [hk_ne, hk1_ne, hS_ne]
  have hrhs_simp : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) * S *
      (g.eval 0 * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1)) = g.eval 0 * S := by
    have hinv : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) *
        (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) = 1 := by
      rw [← mul_pow]
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos_r
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk1_pos_r
      rw [show (k : ℝ) / ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) = 1 by
        field_simp [hk_ne, hk1_ne]]
      simp
    calc ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) * S *
          (g.eval 0 * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1))
        = (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) *
            (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1)) * (g.eval 0 * S) := by ring
      _ = 1 * (g.eval 0 * S) := by rw [hinv]
      _ = g.eval 0 * S := one_mul _
  rw [hlhs_simp, hrhs_simp] at hfinal
  exact hfinal

private lemma capGe_step {k : ℕ} {C : ℝ} (hC : 0 < C) {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hp : PosHomog (k + 1) p) (hs : StrongStable p) (hcap : CapGe C p) :
    CapGe (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k * C) ((MvPolynomial.finSuccEquiv ℝ k p).coeff 1) := by
  cases k with
  | zero => exact capGe_step_zero' hp hcap
  | succ m => exact capGe_step_pos (Nat.succ_pos m) hC hp hs hcap

private noncomputable def onesFinsupp (k : ℕ) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

private lemma onesFinsupp_apply (k : ℕ) (i : Fin k) : onesFinsupp k i = 1 := by
  simp [onesFinsupp]

private lemma onesFinsupp_succ (k : ℕ) :
    Finsupp.cons 1 (onesFinsupp k) = onesFinsupp (k + 1) := by
  ext j
  refine Fin.cases ?_ ?_ j <;> simp [onesFinsupp]

private lemma gurvits_induct : ∀ (k : ℕ) (p : MvPolynomial (Fin k) ℝ) (C : ℝ),
    0 < C → PosHomog k p → StrongStable p → CapGe C p →
    (k.factorial : ℝ) / (k : ℝ) ^ k * C ≤ p.coeff (onesFinsupp k) := by
  intro k
  induction k with
  | zero =>
    intro p C _ _ _ hcap
    have h0 := hcap Fin.elim0 (fun i => Fin.elim0 i)
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Nat.factorial_zero, Nat.cast_one,
      Nat.cast_zero, pow_zero, div_one, one_mul] at h0 ⊢
    have hev : MvPolynomial.eval Fin.elim0 p = p.coeff (onesFinsupp 0) := by
      rw [MvPolynomial.eval_eq']
      have hsub : Subsingleton (Fin 0 →₀ ℕ) :=
        ⟨fun a b => Finsupp.ext fun i => Fin.elim0 i⟩
      have h0eq : onesFinsupp 0 = 0 := Subsingleton.elim _ _
      rw [h0eq]
      by_cases hmem : (0 : Fin 0 →₀ ℕ) ∈ p.support
      · have hsup : p.support = {0} := by
          ext m
          simp [Subsingleton.elim m 0, hmem]
        rw [hsup, Finset.sum_singleton]
        simp
      · have hsup : p.support = ∅ := by
          ext m
          simp [Subsingleton.elim m 0, hmem]
        rw [hsup, Finset.sum_empty]
        exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    linarith
  | succ k ih =>
    intro p C hC hp hs hcap
    let p' := (MvPolynomial.finSuccEquiv ℝ k p).coeff 1
    have hp' : PosHomog k p' := posHomog_coeff_one hp
    have hs' : StrongStable p' := strongStable_coeff_one hp hs
    have hcap' : CapGe (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k * C) p' := capGe_step hC hp hs hcap
    have hC' : 0 < ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k * C := by
      cases k with
      | zero => simpa using hC
      | succ m => positivity
    have hih := ih p' (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k * C) hC' hp' hs' hcap'
    have hcoeff : p'.coeff (onesFinsupp k) = p.coeff (onesFinsupp (k + 1)) := by
      dsimp [p']
      rw [finSuccEquiv_coeff_coeff_eq, onesFinsupp_succ]
    rw [hcoeff] at hih
    have htel : (k.factorial : ℝ) / (k : ℝ) ^ k * (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k * C) =
        (((k + 1).factorial : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (k + 1)) * C := by
      cases k with
      | zero => simp
      | succ m =>
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Nat.factorial_succ (m + 1), Nat.cast_mul, pow_succ, div_pow]
        field_simp [hm1_ne, hm2_ne]
        push_cast
        ring
    rw [htel] at hih
    exact hih

private lemma exists_fun_with_counts {n : ℕ} (m : Fin n →₀ ℕ) (hm : (∑ i : Fin n, m i) = n) :
    ∃ f : Fin n → Fin n, ∀ i : Fin n, (Finset.univ.filter fun j => f j = i).card = m i := by
  have hlist : ∃ L : List (Fin n), L.length = n ∧ ∀ i : Fin n, L.count i = m i := by
    let L : List (Fin n) := (List.finRange n).flatMap fun i => List.replicate (m i) i
    refine ⟨L, ?_, ?_⟩
    · dsimp [L]
      rw [List.length_flatMap]
      simp only [List.length_replicate]
      rw [← Fin.sum_univ_def]
      exact hm
    · intro i
      dsimp [L]
      rw [List.count_flatMap]
      simp only [Function.comp_def]
      have hsum : (List.map (fun x => (List.replicate (m x) x).count i) (List.finRange n)).sum =
          ∑ x : Fin n, (List.replicate (m x) x).count i := (Fin.sum_univ_def _).symm
      rw [hsum]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        simp [List.count_replicate, hbi]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  obtain ⟨L, hlen, hcnt⟩ := hlist
  refine ⟨fun j => L.get (j.cast hlen.symm), fun i => ?_⟩
  rw [← hcnt i]
  rw [List.count_eq_length_filter]
  have hcard : (Finset.univ.filter fun j : Fin n => L.get (j.cast hlen.symm) = i).card =
      (Finset.univ.filter fun j : Fin L.length => L.get j = i).card := by
    refine Finset.card_bij (fun j _ => j.cast hlen.symm) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro j1 _ j2 _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro j hj
      refine ⟨j.cast hlen, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa using hj
  rw [hcard]
  have hlen_filt : (L.filter (· == i)).length =
      (Finset.univ.filter fun j : Fin L.length => L.get j = i).card := by
    clear hcard hcnt hlen hm m
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons, List.length_cons]
      rw [Fin.card_filter_univ_succ]
      by_cases h : a = i
      · subst h
        simp [ih]
      · have hb : (a == i) = false := beq_false_of_ne h
        simp [hb, h, ih]
  exact hlen_filt.symm

private lemma permanent_ge_of_pos_doubly_stochastic {n : ℕ} (_hn : 1 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hpos : ∀ i j, 0 < B i j)
    (hrow : ∀ i, ∑ j, B i j = 1)
    (hcol : ∀ j, ∑ i, B i j = 1) :
    (n.factorial : ℝ) / (n : ℝ) ^ n ≤ B.permanent := by
  let p : MvPolynomial (Fin n) ℝ :=
    ∏ j : Fin n, ∑ i : Fin n, MvPolynomial.C (B i j) * MvPolynomial.X i
  have hp_expand : p = ∑ f : Fin n → Fin n,
      MvPolynomial.monomial (∑ j : Fin n, Finsupp.single (f j) 1) (∏ j : Fin n, B (f j) j) := by
    dsimp [p]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod]
    have hX : (∏ j : Fin n, (MvPolynomial.X (f j) : MvPolynomial (Fin n) ℝ)) =
        MvPolynomial.monomial (∑ j : Fin n, Finsupp.single (f j) 1) 1 := by
      have : ∀ s : Finset (Fin n),
          (∏ j ∈ s, (MvPolynomial.X (f j) : MvPolynomial (Fin n) ℝ)) =
            MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (f j) 1) 1 := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
              MvPolynomial.monomial_mul, one_mul]
      exact this Finset.univ
    rw [hX, MvPolynomial.C_mul_monomial, mul_one]
  have hp_coeff : ∀ m : Fin n →₀ ℕ,
      p.coeff m = ∑ f ∈ (Finset.univ.filter fun f : Fin n → Fin n =>
        (∑ j : Fin n, Finsupp.single (f j) 1) = m), ∏ j : Fin n, B (f j) j := by
    intro m
    rw [hp_expand, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [← Finset.sum_filter]
  have hp_homog : PosHomog n p := by
    constructor
    · intro m hm
      rw [hp_coeff]
      obtain ⟨f0, hf0⟩ := exists_fun_with_counts m hm
      have hf0_eq : (∑ j : Fin n, Finsupp.single (f0 j) 1) = m := by
        ext i
        rw [Finsupp.finsetSum_apply]
        simp only [Finsupp.single_apply]
        rw [Finset.sum_boole]
        exact_mod_cast hf0 i
      have hmem : f0 ∈ Finset.univ.filter (fun f : Fin n → Fin n =>
          (∑ j : Fin n, Finsupp.single (f j) 1) = m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0_eq⟩
      have hpos0 : 0 < ∏ j : Fin n, B (f0 j) j := Finset.prod_pos fun j _ => hpos _ _
      exact lt_of_lt_of_le hpos0
        (Finset.single_le_sum (f := fun f : Fin n → Fin n => ∏ j : Fin n, B (f j) j)
          (fun f _ => Finset.prod_nonneg fun j _ => le_of_lt (hpos (f j) j)) hmem)
    · intro m hm
      rw [hp_coeff]
      apply Finset.sum_eq_zero
      intro f hf
      have heq := (Finset.mem_filter.mp hf).2
      exfalso
      apply hm
      rw [← heq]
      simp only [Finsupp.finsetSum_apply]
      rw [Finset.sum_comm]
      simp
  have hp_stable : StrongStable p := by
    intro z hz_ge ⟨i0, hi0⟩
    dsimp [p]
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rw [map_sum]
    intro hzero
    have him0 : (∑ i : Fin n, MvPolynomial.aeval z (MvPolynomial.C (B i j) * MvPolynomial.X i)).im = 0 := by
      rw [hzero]; simp
    have him_eq : (∑ i : Fin n, MvPolynomial.aeval z (MvPolynomial.C (B i j) * MvPolynomial.X i)).im =
        ∑ i : Fin n, B i j * (z i).im := by
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Complex.mul_im]
    rw [him_eq] at him0
    have hpos_i0 : 0 < B i0 j * (z i0).im := mul_pos (hpos i0 j) hi0
    have hle := Finset.single_le_sum (f := fun i => B i j * (z i).im)
      (fun i _ => mul_nonneg (le_of_lt (hpos i j)) (hz_ge i)) (Finset.mem_univ i0)
    linarith
  have hp_cap : CapGe 1 p := by
    intro x hx
    rw [one_mul]
    dsimp [p]
    rw [map_prod]
    have hrow_amgm : ∀ j : Fin n,
        ∏ i : Fin n, (x i) ^ (B i j) ≤ MvPolynomial.eval x (∑ i : Fin n, MvPolynomial.C (B i j) * MvPolynomial.X i) := by
      intro j
      rw [map_sum]
      simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun i => B i j) x
        (fun i _ => le_of_lt (hpos i j)) (hcol j) (fun i _ => le_of_lt (hx i))
    have hprod_le : (∏ j : Fin n, ∏ i : Fin n, (x i) ^ (B i j)) ≤
        ∏ j : Fin n, MvPolynomial.eval x (∑ i : Fin n, MvPolynomial.C (B i j) * MvPolynomial.X i) :=
      Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun i _ => Real.rpow_nonneg (le_of_lt (hx i)) _)
        (fun j _ => hrow_amgm j)
    have hswap : (∏ j : Fin n, ∏ i : Fin n, (x i) ^ (B i j)) = ∏ i : Fin n, x i := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_sum_of_pos (hx i), hrow i, Real.rpow_one]
    linarith
  have hmain := gurvits_induct n p 1 zero_lt_one hp_homog hp_stable hp_cap
  rw [mul_one] at hmain
  have hperm_eq : p.coeff (onesFinsupp n) = B.permanent := by
    rw [hp_coeff]
    change _ = ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n, B (σ j) j
    refine Finset.sum_bij (fun f hf => Equiv.ofBijective f ?_) ?_ ?_ ?_ ?_
    · have heq := (Finset.mem_filter.mp hf).2
      have hcnt : ∀ i : Fin n, (Finset.univ.filter fun j : Fin n => f j = i).card = 1 := by
        intro i
        have h1 := congrArg (fun m : Fin n →₀ ℕ => m i) heq
        rw [Finsupp.finsetSum_apply, onesFinsupp_apply] at h1
        simp only [Finsupp.single_apply] at h1
        rw [Finset.sum_boole] at h1
        exact_mod_cast h1
      have hsurj : Function.Surjective f := by
        intro i
        have h1 := hcnt i
        have hne : (Finset.univ.filter fun j : Fin n => f j = i).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨j, hj⟩ := hne
        exact ⟨j, (Finset.mem_filter.mp hj).2⟩
      exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    · intro _ _; exact Finset.mem_univ _
    · intro f1 _ f2 _ heq
      funext j
      exact congrArg (fun σ : Equiv.Perm (Fin n) => σ j) heq
    · intro σ _
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · ext i
        rw [Finsupp.finsetSum_apply, onesFinsupp_apply]
        simp only [Finsupp.single_apply]
        rw [Finset.sum_eq_single (σ.symm i)]
        · simp
        · intro b _ hb
          have : σ b ≠ i := fun h => hb (by rw [← h, Equiv.symm_apply_apply])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · ext j; rfl
    · intro f _; rfl
  rw [hperm_eq] at hmain
  exact hmain

end GurvitsPermanent

theorem OMA.solution : OMA.R_minc_integer_regular_minimum_permanent_R1.H1 := by
  intro n hn A ⟨hrow, hcol⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun ε i j =>
    (1 - ε) * ((A i j : ℝ) / (n : ℝ)) + ε / (n : ℝ)
  have hB_ge : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, (n.factorial : ℝ) / (n : ℝ) ^ n ≤ (B ε).permanent := by
    intro ε ⟨hε0, hε1⟩
    refine GurvitsPermanent.permanent_ge_of_pos_doubly_stochastic hn (B ε) ?_ ?_ ?_
    · intro i j
      dsimp [B]
      have h1 : 0 ≤ (1 - ε) * ((A i j : ℝ) / (n : ℝ)) := by positivity
      have h2 : 0 < ε / (n : ℝ) := div_pos hε0 hn_pos
      linarith
    · intro i
      dsimp [B]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div]
      have hr : (∑ j : Fin n, (A i j : ℝ)) = (n : ℝ) := by exact_mod_cast hrow i
      rw [hr, div_self hn_ne, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel_left₀ _ hn_ne]
      ring
    · intro j
      dsimp [B]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div]
      have hc : (∑ i : Fin n, (A i j : ℝ)) = (n : ℝ) := by exact_mod_cast hcol j
      rw [hc, div_self hn_ne, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel_left₀ _ hn_ne]
      ring
  have hcont : Continuous (fun ε : ℝ => (B ε).permanent) := by
    have hfun : (fun ε : ℝ => (B ε).permanent) =
        fun ε => ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n, B ε (σ j) j := rfl
    rw [hfun]
    refine continuous_finsetSum _ fun σ _ => continuous_finsetProd _ fun j _ => ?_
    dsimp [B]
    fun_prop
  have htend : Filter.Tendsto (fun ε : ℝ => (B ε).permanent)
      (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) (nhds ((B 0).permanent)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioo 0 1),
      (n.factorial : ℝ) / (n : ℝ) ^ n ≤ (B ε).permanent :=
    eventually_nhdsWithin_of_forall hB_ge
  have hnebot : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    exact closure_Ioo (by norm_num : (0 : ℝ) ≠ 1) |>.symm ▸ Set.left_mem_Icc.mpr (by norm_num)
  have h0_ge : (n.factorial : ℝ) / (n : ℝ) ^ n ≤ (B 0).permanent :=
    ge_of_tendsto htend hmem
  have hB0_perm : (B 0).permanent = (A.permanent : ℝ) / (n : ℝ) ^ n := by
    change (∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n, B 0 (σ j) j) =
      ((∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n, A (σ j) j : ℕ) : ℝ) / (n : ℝ) ^ n
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp [B]
    simp only [sub_zero, one_mul, zero_div, add_zero, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hB0_perm] at h0_ge
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hn_pos n
  have hreal : (n.factorial : ℝ) ≤ (A.permanent : ℝ) := by
    exact (div_le_div_iff_of_pos_right hpow_pos).mp h0_ge
  exact_mod_cast hreal
