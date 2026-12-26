-- Credit: @GusEllerm
-- Credit: @longvvy
import OMAReductions.R_mo_468040_R1

open MvPolynomial
open OMA.S_mo_468040 (graphPolynomial completeMultipartite)

namespace OMA.P_mo_468040_R1_H2

abbrev VV (k : ℕ) := Fin k ×ₗ Fin 2

/-- ordered vertex pairs lying in increasing parts -/
def EE (k : ℕ) : Finset (VV k × VV k) :=
  Finset.univ.filter fun p => (ofLex p.1).1 < (ofLex p.2).1

/-- pairs of increasing parts -/
def ss (k : ℕ) : Finset (Fin k × Fin k) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 < p.2

theorem edgeCondition {k n : ℕ} (v w : Fin k ×ₗ Fin n) :
    (v < w ∧ (completeMultipartite k n).Adj v w) ↔ (ofLex v).1 < (ofLex w).1 := by
  simp only [completeMultipartite, SimpleGraph.fromRel_adj, Prod.Lex.lt_iff]
  constructor
  · rintro ⟨hlt, _, hn⟩
    rcases hlt with hlt | ⟨heq, _⟩
    · exact hlt
    · exact ((hn.elim (fun h => h heq) (fun h => h heq.symm))).elim
  · intro h
    refine ⟨Or.inl h, ?_, Or.inl (ne_of_lt h)⟩
    intro e
    exact (ne_of_lt h) (congrArg (fun x => (ofLex x).1) e)

theorem graph_eq (k : ℕ) : graphPolynomial (completeMultipartite k 2) =
    ∏ p ∈ EE k, (X p.1 - X p.2 : MvPolynomial (VV k) ℤ) := by
  classical
  unfold graphPolynomial
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [EE, Finset.mem_filter, Finset.mem_univ, true_and, edgeCondition]

def emb (k : ℕ) : ((Fin k × Fin k) × (Fin 2 × Fin 2)) ↪ VV k × VV k where
  toFun p := (toLex (p.1.1, p.2.1), toLex (p.1.2, p.2.2))
  inj' := by
    rintro ⟨⟨i, j⟩, a, b⟩ ⟨⟨i', j'⟩, a', b'⟩ e
    dsimp only at e
    simp only [Prod.mk.injEq] at e
    have h₁ : (i, a) = (i', a') := congrArg ofLex e.1
    have h₂ : (j, b) = (j', b') := congrArg ofLex e.2
    simp only [Prod.mk.injEq] at h₁ h₂ ⊢
    tauto

theorem emb_apply (k : ℕ) (q : (Fin k × Fin k) × (Fin 2 × Fin 2)) :
    emb k q = (toLex (q.1.1, q.2.1), toLex (q.1.2, q.2.2)) := rfl

theorem EE_eq (k : ℕ) :
    EE k = ((ss k) ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2))).map (emb k) := by
  ext p
  simp only [EE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro h
    refine ⟨(((ofLex p.1).1, (ofLex p.2).1), ((ofLex p.1).2, (ofLex p.2).2)), ?_, ?_⟩
    · simp [ss, h]
    · simp [emb_apply]
  · rintro ⟨q, hq, rfl⟩
    have := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
    simpa [emb_apply] using this

theorem prod_EE {M : Type*} [CommMonoid M] (k : ℕ) (g : Fin k → Fin k → M) :
    ∏ p ∈ EE k, g (ofLex p.1).1 (ofLex p.2).1 = (∏ q ∈ ss k, g q.1 q.2) ^ 4 := by
  rw [EE_eq, Finset.prod_map, Finset.prod_product, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro q _
  simp [emb_apply]

theorem card_EE (k : ℕ) : (EE k).card = k.choose 2 * 4 := by
  rw [EE_eq, Finset.card_map, Finset.card_product]
  have hs : (ss k).card = k.choose 2 :=
    (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin k)))).trans (by simp)
  rw [hs]
  simp

theorem choose_two_mul (k : ℕ) : k.choose 2 * 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]
  have he : 2 ∣ k * (k - 1) := by
    rcases Nat.even_or_odd k with h | h
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
    · obtain ⟨r, hr⟩ := h
      apply dvd_mul_of_dvd_right
      exact ⟨r, by omega⟩
  exact Nat.div_mul_cancel he

theorem supp_sum (k : ℕ) (d : VV k →₀ ℕ)
    (hd : d ∈ (graphPolynomial (completeMultipartite k 2)).support) :
    ∑ v, d v = k.choose 2 * 4 := by
  classical
  have hh : (graphPolynomial (completeMultipartite k 2)).IsHomogeneous ((EE k).card) := by
    rw [graph_eq]
    have hh' := IsHomogeneous.prod (EE k) (fun p => (X p.1 - X p.2 : MvPolynomial (VV k) ℤ))
      (fun _ => 1) (fun p _ => (isHomogeneous_X ℤ p.1).sub (isHomogeneous_X ℤ p.2))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hh'
    simpa using hh'
  have hdg : Finsupp.weight (fun _ : VV k => (1 : ℕ)) d = (EE k).card :=
    hh (mem_support_iff.mp hd)
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at hdg
  rw [hdg, card_EE]

theorem balanced (k : ℕ) (d : VV k →₀ ℕ)
    (hd : d ∈ (graphPolynomial (completeMultipartite k 2)).support)
    (hdiv : ∀ v, k ∣ d v + 1) : ∀ v, d v = k - 1 := by
  have hsum := supp_sum k d hd
  have hle : ∀ v ∈ (Finset.univ : Finset (VV k)), k - 1 ≤ d v := by
    intro v _
    have := Nat.le_of_dvd (Nat.succ_pos _) (hdiv v)
    omega
  have hcard : Fintype.card (VV k) = k * 2 := by simp [Fintype.card_prod]
  have hs2 : ∑ _v : VV k, (k - 1) = ∑ v, d v := by
    rw [hsum, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
    have := choose_two_mul k
    calc k * 2 * (k - 1) = (k * (k - 1)) * 2 := by ring
      _ = (k.choose 2 * 2) * 2 := by rw [this]
      _ = k.choose 2 * 4 := by ring
  intro v
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hs2 v (Finset.mem_univ v)).symm

theorem geom {k : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k) (m : ℕ) :
    ∑ r : Fin k, (ζ ^ (r : ℕ)) ^ m = if k ∣ m then (k : ℂ) else 0 := by
  have h1 : ∑ r : Fin k, (ζ ^ (r : ℕ)) ^ m = ∑ r ∈ Finset.range k, (ζ ^ m) ^ r := by
    rw [← Fin.sum_univ_eq_sum_range (fun r => (ζ ^ m) ^ r) k]
    apply Finset.sum_congr rfl
    intro r _
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h1]
  by_cases hd : k ∣ m
  · have : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd m).mpr hd
    simp [this, hd]
  · have hne : ζ ^ m ≠ 1 := fun h => hd ((hζ.pow_eq_one_iff_dvd m).mp h)
    rw [geom_sum_eq hne, if_neg hd]
    have : (ζ ^ m) ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [this]
    simp

theorem expand (k : ℕ) (z : Fin k → ℂ) (P : MvPolynomial (VV k) ℤ) :
    ∑ f : VV k → Fin k, (∏ v, z (f v)) * eval₂ (Int.castRingHom ℂ) (fun v => z (f v)) P =
      ∑ d ∈ P.support, ((P.coeff d : ℤ) : ℂ) * ∏ v : VV k, ∑ r : Fin k, z r ^ (d v + 1) := by
  classical
  have h1 : ∀ f : VV k → Fin k, (∏ v, z (f v)) *
      eval₂ (Int.castRingHom ℂ) (fun v => z (f v)) P =
      ∑ d ∈ P.support, ((P.coeff d : ℤ) : ℂ) * ∏ v, z (f v) ^ (d v + 1) := by
    intro f
    rw [eval₂_eq', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp only [eq_intCast]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    rw [pow_succ, mul_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.mul_sum]
  congr 1
  have := Finset.prod_univ_sum (fun _ : VV k => (Finset.univ : Finset (Fin k)))
    (fun v r => z r ^ (d v + 1))
  rw [Fintype.piFinset_univ] at this
  exact this.symm

theorem eval_phi (k : ℕ) (x : VV k → ℂ) :
    eval₂ (Int.castRingHom ℂ) x (graphPolynomial (completeMultipartite k 2)) =
      ∏ p ∈ EE k, (x p.1 - x p.2) := by
  rw [graph_eq]
  change eval₂Hom (Int.castRingHom ℂ) x _ = _
  rw [map_prod]
  simp

/-- the colourings with one colour per part -/
def FF (k : ℕ) (σ : Equiv.Perm (Fin k)) : VV k → Fin k := fun v => σ (ofLex v).1

theorem FF_inj (k : ℕ) : Function.Injective (FF k) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have := congrFun h (toLex (i, 0))
  simpa [FF] using this

theorem proper_form (k : ℕ) (f : VV k → Fin k) (hf : ∀ p ∈ EE k, f p.1 ≠ f p.2) :
    ∃ σ : Equiv.Perm (Fin k), FF k σ = f := by
  have hmem : ∀ v w : VV k, (ofLex v).1 < (ofLex w).1 → f v ≠ f w := by
    intro v w h
    exact hf (v, w) (by simp [EE, h])
  have hne : ∀ v w : VV k, (ofLex v).1 ≠ (ofLex w).1 → f v ≠ f w := by
    intro v w h
    rcases lt_or_gt_of_ne h with h' | h'
    · exact hmem v w h'
    · exact (hmem w v h').symm
  let τ : Fin k → Fin k := fun i => f (toLex (i, 0))
  have hinj : Function.Injective τ := by
    intro i j hij
    by_contra hne'
    exact hne (toLex (i, 0)) (toLex (j, 0)) (by simpa using hne') hij
  have hbij : Function.Bijective τ := Finite.injective_iff_bijective.mp hinj
  refine ⟨Equiv.ofBijective τ hbij, ?_⟩
  funext v
  obtain ⟨⟨i, a⟩, rfl⟩ : ∃ q, v = toLex q := ⟨ofLex v, rfl⟩
  fin_cases a
  · simp [FF, τ]
  · obtain ⟨j, hj⟩ := hbij.2 (f (toLex (i, 1)))
    by_cases hij : j = i
    · subst hij
      simp [FF, τ] at hj ⊢
      exact hj
    · exfalso
      exact hne (toLex (j, 0)) (toLex (i, 1)) (by simpa using hij) hj

theorem A_pow4 (k : ℕ) (b : Fin k → ℂ) :
    (∏ q ∈ ss k, (b q.1 - b q.2)) ^ 4 = (Matrix.vandermonde b).det ^ 4 := by
  have hD : (Matrix.vandermonde b).det = ∏ i, ∏ j ∈ Finset.Ioi i, (b j - b i) :=
    Matrix.det_vandermonde b
  have hI : ∀ (i : Fin k) (g : Fin k → ℂ),
      ∏ j ∈ Finset.Ioi i, g j = ∏ j, if i < j then g j else 1 := by
    intro i g
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp
  have hA : ∏ q ∈ ss k, (b q.1 - b q.2) = ∏ i, ∏ j ∈ Finset.Ioi i, (b i - b j) := by
    unfold ss
    rw [Finset.prod_filter, Finset.prod_product]
    apply Finset.prod_congr rfl
    intro i _
    rw [hI i]
  have h2 : (∏ q ∈ ss k, (b q.1 - b q.2)) ^ 2 = (Matrix.vandermonde b).det ^ 2 := by
    rw [hA, hD]
    simp_rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    ring
  calc (∏ q ∈ ss k, (b q.1 - b q.2)) ^ 4 = ((∏ q ∈ ss k, (b q.1 - b q.2)) ^ 2) ^ 2 := by ring
    _ = ((Matrix.vandermonde b).det ^ 2) ^ 2 := by rw [h2]
    _ = (Matrix.vandermonde b).det ^ 4 := by ring

theorem det_perm4 (k : ℕ) (z : Fin k → ℂ) (σ : Equiv.Perm (Fin k)) :
    (Matrix.vandermonde (fun i => z (σ i))).det ^ 4 = (Matrix.vandermonde z).det ^ 4 := by
  have : Matrix.vandermonde (fun i => z (σ i)) = (Matrix.vandermonde z).submatrix σ id := by
    ext i j
    simp [Matrix.vandermonde_apply]
  rw [this, Matrix.det_permute, mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> norm_num [h]

theorem main : OMA.R_mo_468040_R1.H2 := by
  intro k hk2 hk3
  classical
  have hk0 : 0 < k := by omega
  have hkne : k ≠ 0 := by omega
  by_contra hzero
  set P := graphPolynomial (completeMultipartite k 2) with hP
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / k) with hζdef
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hkne
  set z : Fin k → ℂ := fun r => ζ ^ (r : ℕ) with hzdef
  have hzinj : Function.Injective z := fun a b h => Fin.ext (hζ.pow_inj a.2 b.2 h)
  have hz0 : ∀ r, z r ≠ 0 := fun r => pow_ne_zero _ (hζ.ne_zero hkne)
  set S := ∑ f : VV k → Fin k, (∏ v, z (f v)) *
    eval₂ (Int.castRingHom ℂ) (fun v => z (f v)) P with hS
  have hS1 : S = ∑ d ∈ P.support, ((P.coeff d : ℤ) : ℂ) *
      ∏ v : VV k, (if k ∣ d v + 1 then (k : ℂ) else 0) := by
    rw [hS, expand]
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    exact geom hζ (d v + 1)
  have hS0 : S = 0 := by
    rw [hS1]
    apply Finset.sum_eq_zero
    intro d hd
    by_cases hdiv : ∀ v, k ∣ d v + 1
    · have hdd := balanced k d hd hdiv
      have : d = Finsupp.equivFunOnFinite.symm (fun _ : VV k => k - 1) := by
        ext v
        simp [hdd v]
      rw [this, hzero]
      simp
    · push_neg at hdiv
      obtain ⟨v, hv⟩ := hdiv
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), mul_zero]
  have hterm_zero : ∀ f : VV k → Fin k, f ∉ Finset.univ.image (FF k) →
      (∏ v, z (f v)) * eval₂ (Int.castRingHom ℂ) (fun v => z (f v)) P = 0 := by
    intro f hf
    by_contra hne
    have hφ : eval₂ (Int.castRingHom ℂ) (fun v => z (f v)) P ≠ 0 := right_ne_zero_of_mul hne
    rw [hP, eval_phi] at hφ
    have hproper : ∀ p ∈ EE k, f p.1 ≠ f p.2 := by
      intro p hp heq
      apply hφ
      exact Finset.prod_eq_zero hp (by simp [heq])
    obtain ⟨σ, hσ⟩ := proper_form k f hproper
    exact hf (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, hσ⟩)
  have hT : ∀ σ : Equiv.Perm (Fin k),
      (∏ v, z (FF k σ v)) * eval₂ (Int.castRingHom ℂ) (fun v => z (FF k σ v)) P =
        (∏ i, z i) ^ 2 * (Matrix.vandermonde z).det ^ 4 := by
    intro σ
    rw [hP, eval_phi]
    have hw : ∏ v : VV k, z (FF k σ v) = (∏ i, z i) ^ 2 := by
      have h1 : ∏ v : VV k, z (FF k σ v) = ∏ q : Fin k × Fin 2, z (σ q.1) :=
        Fintype.prod_equiv ofLex _ _ (fun _ => rfl)
      rw [h1, Fintype.prod_prod_type]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_pow, Equiv.prod_comp σ z]
    have hp : ∏ p ∈ EE k, (z (FF k σ p.1) - z (FF k σ p.2)) =
        (Matrix.vandermonde z).det ^ 4 := by
      have := prod_EE k (fun i j => z (σ i) - z (σ j))
      simp only [FF]
      rw [this, A_pow4 k (fun i => z (σ i)), det_perm4]
    rw [hw, hp]
  have hSne : S ≠ 0 := by
    have hsub := Finset.sum_subset (Finset.subset_univ (Finset.univ.image (FF k)))
      (f := fun f : VV k → Fin k => (∏ v, z (f v)) *
        eval₂ (Int.castRingHom ℂ) (fun v => z (f v)) P)
      (fun f _ hf => hterm_zero f hf)
    rw [hS, ← hsub, Finset.sum_image (fun σ _ τ _ h => FF_inj k h)]
    rw [Finset.sum_congr rfl (fun σ _ => hT σ), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) (mul_ne_zero ?_ ?_)
    · exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun i _ => hz0 i))
    · exact pow_ne_zero _ ((Matrix.det_vandermonde_ne_zero_iff).mpr hzinj)
  exact hSne hS0

end OMA.P_mo_468040_R1_H2

theorem OMA.solution : OMA.R_mo_468040_R1.H2 :=
  OMA.P_mo_468040_R1_H2.main
