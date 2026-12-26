import OMAStatements.S_mo_132894

open OMA.S_mo_132894 MvPolynomial

namespace W132894

abbrev P : Type := MvPolynomial Var ℂ
abbrev Ex : Type := Var →₀ ℕ

lemma wt (d : Ex) : Finsupp.weight bideg d =
    ((d (Sum.inr 0) : ℤ) + d (Sum.inr 1),
      (∑ i, (d (Sum.inl i) : ℤ)) - 2 * d (Sum.inr 0) - 3 * d (Sum.inr 1)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type,
    Fin.sum_univ_two]
  refine Prod.ext ?_ ?_
  · simp [bideg, Prod.fst_sum]
  · simp [bideg, Prod.snd_sum]
    ring

/-- Exponent vectors from their two parts. -/
noncomputable def mk (g : Fin 6 → ℕ) (h : Fin 2 → ℕ) : Ex := Finsupp.equivFunOnFinite.symm (Sum.elim g h)

@[simp] lemma mk_inl (g h i) : mk g h (Sum.inl i) = g i := rfl
@[simp] lemma mk_inr (g h i) : mk g h (Sum.inr i) = h i := rfl

lemma ex_ext {d e : Ex} (h1 : ∀ i, d (Sum.inl i) = e (Sum.inl i)) (h2 : d (Sum.inr 0) = e (Sum.inr 0))
    (h3 : d (Sum.inr 1) = e (Sum.inr 1)) : d = e := by
  ext v
  rcases v with i | i
  · exact h1 i
  · fin_cases i
    · exact h2
    · exact h3

lemma wt_iff (d : Ex) (m n : ℤ) : Finsupp.weight bideg d = (m, n) ↔
    (d (Sum.inr 0) : ℤ) + d (Sum.inr 1) = m ∧
    (∑ i, (d (Sum.inl i) : ℤ)) - 2 * d (Sum.inr 0) - 3 * d (Sum.inr 1) = n := by
  rw [wt, Prod.mk.injEq]

/-! ### Splitting monomials -/

lemma choose_sub (f : Fin 6 → ℕ) : ∀ m, m ≤ ∑ i, f i → ∃ g : Fin 6 → ℕ, (∀ i, g i ≤ f i) ∧ ∑ i, g i = m := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨0, fun _ => Nat.zero_le _, by simp⟩
  | succ m ih =>
    intro h
    obtain ⟨g, hg, hs⟩ := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i, g i < f i := by
      by_contra hc
      push Not at hc
      have : ∑ i, f i ≤ ∑ i, g i := Finset.sum_le_sum fun i _ => hc i
      omega
    refine ⟨g + Pi.single i 1, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simpa using hi
      · simpa [hj] using hg j
    · simp [Finset.sum_add_distrib, hs]

lemma split (d : Ex) (hd : Finsupp.weight bideg d = (2, -2)) : ∃ d1 d2 : Ex, d = d1 + d2 ∧
    Finsupp.weight bideg d1 = (1, -1) ∧ Finsupp.weight bideg d2 = (1, -1) := by
  have hd' := (wt_iff _ _ _).1 hd
  obtain ⟨h1, h2⟩ := hd'
  have h2' : ((∑ i, d (Sum.inl i) : ℕ) : ℤ) - 2 * d (Sum.inr 0) - 3 * d (Sum.inr 1) = -2 := by
    push_cast; exact h2
  obtain ⟨g, h, hle, hle2, hw⟩ : ∃ (g : Fin 6 → ℕ) (h : Fin 2 → ℕ), (∀ i, g i ≤ d (Sum.inl i)) ∧
      (∀ i, h i ≤ d (Sum.inr i)) ∧ Finsupp.weight bideg (mk g h) = (1, -1) := by
    by_cases h0 : d (Sum.inr 0) = 0
    · obtain ⟨g, hg, hs⟩ := choose_sub (fun i => d (Sum.inl i)) 2 (by change 2 ≤ ∑ i, d (Sum.inl i); omega)
      refine ⟨g, ![0, 1], hg, ?_, ?_⟩
      · intro i; fin_cases i
        · exact Nat.zero_le _
        · change 1 ≤ d (Sum.inr 1); omega
      · rw [wt_iff]
        have : (∑ i, (g i : ℤ)) = 2 := by exact_mod_cast hs
        simp [this]
    · obtain ⟨g, hg, hs⟩ := choose_sub (fun i => d (Sum.inl i)) 1 (by change 1 ≤ ∑ i, d (Sum.inl i); omega)
      refine ⟨g, ![1, 0], hg, ?_, ?_⟩
      · intro i; fin_cases i
        · change 1 ≤ d (Sum.inr 0); omega
        · exact Nat.zero_le _
      · rw [wt_iff]
        have : (∑ i, (g i : ℤ)) = 1 := by exact_mod_cast hs
        simp [this]
  have hle' : mk g h ≤ d := by
    intro v
    rcases v with i | i
    · exact hle i
    · exact hle2 i
  refine ⟨mk g h, d - mk g h, (add_tsub_cancel_of_le hle').symm, hw, ?_⟩
  have := congrArg (Finsupp.weight bideg) (add_tsub_cancel_of_le hle')
  rw [map_add, hw, hd] at this
  have e := eq_sub_of_add_eq' this
  rw [e]; rfl

section
variable (Q K : MvPolynomial (Fin 6) ℂ)

noncomputable abbrev q : P →ₐ[ℂ] JacRing Q K := Ideal.Quotient.mkₐ ℂ (jac Q K)

lemma mem_piece {d : ℤ × ℤ} {p : P} (h : p.IsWeightedHomogeneous bideg d) : q Q K p ∈ piece Q K d :=
  ⟨p, h, rfl⟩

lemma prod : piece Q K (2, -2) = piece Q K (1, -1) * piece Q K (1, -1) := by
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    change q Q K p ∈ _
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    obtain ⟨d1, d2, rfl, h1, h2⟩ := split d (hp (mem_support_iff.1 hd))
    have : monomial (d1 + d2) (coeff (d1 + d2) p) = monomial d1 (coeff (d1 + d2) p) * monomial d2 (1 : ℂ) := by
      rw [monomial_mul, mul_one]
    rw [this, map_mul]
    exact Submodule.mul_mem_mul (mem_piece Q K (isWeightedHomogeneous_monomial _ _ _ h1))
      (mem_piece Q K (isWeightedHomogeneous_monomial _ _ _ h2))
  · rw [Submodule.mul_le]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b, IsWeightedHomogeneous.mul ha hb, map_mul (q Q K) a b⟩

lemma dual (l : Module.Dual ℂ (piece Q K (2, -2)))
    (h : ∀ a ∈ piece Q K (1, -1), ∀ b ∈ piece Q K (1, -1), ∀ c : piece Q K (2, -2),
        (c : JacRing Q K) = a * b → l c = 0) : l = 0 := by
  have hp := prod Q K
  have key : ∀ x ∈ piece Q K (1, -1) * piece Q K (1, -1), ∀ hx : x ∈ piece Q K (2, -2), l ⟨x, hx⟩ = 0 := by
    intro x hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb => exact fun hx => h a ha b hb _ rfl
    | add x hx y hy ihx ihy =>
      intro hxy
      have hx' : x ∈ piece Q K (2, -2) := by rw [hp]; exact hx
      have hy' : y ∈ piece Q K (2, -2) := by rw [hp]; exact hy
      have e : (⟨x + y, hxy⟩ : piece Q K (2, -2)) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
      rw [e, map_add, ihx hx', ihy hy', add_zero]
  ext ⟨x, hx⟩
  exact key x (hp ▸ hx) hx

/-! ### The piece of bidegree (1, -1) before taking the quotient -/

lemma card_exp : Nat.card {d : Ex | Finsupp.weight bideg d = (1, -1)} = 27 := by
  let e : {d : Ex | Finsupp.weight bideg d = (1, -1)} ≃
      ({g : Fin 6 → ℕ // ∑ i, g i = 1} ⊕ {g : Fin 6 → ℕ // ∑ i, g i = 2}) :=
    Equiv.symm <| Equiv.ofBijective
      (Sum.elim (fun g => ⟨mk g.1 ![1, 0], (wt_iff _ _ _).2 (by
          have : (∑ i, (g.1 i : ℤ)) = 1 := by exact_mod_cast g.2
          simp [this])⟩)
        (fun g => ⟨mk g.1 ![0, 1], (wt_iff _ _ _).2 (by
          have : (∑ i, (g.1 i : ℤ)) = 2 := by exact_mod_cast g.2
          simp [this])⟩)) (by
      constructor
      · rintro (g | g) (g' | g') h
        · have h' := congrArg Subtype.val h
          congr 1
          exact Subtype.ext (funext fun i => DFunLike.congr_fun h' (Sum.inl i))
        · have h' := DFunLike.congr_fun (congrArg Subtype.val h) (Sum.inr 0)
          simp at h'
        · have h' := DFunLike.congr_fun (congrArg Subtype.val h) (Sum.inr 0)
          simp at h'
        · have h' := congrArg Subtype.val h
          congr 1
          exact Subtype.ext (funext fun i => DFunLike.congr_fun h' (Sum.inl i))
      · rintro ⟨d, hd⟩
        obtain ⟨h1, h2⟩ := (wt_iff _ _ _).1 hd
        have h2' : ((∑ i, d (Sum.inl i) : ℕ) : ℤ) - 2 * d (Sum.inr 0) - 3 * d (Sum.inr 1) = -1 := by
          push_cast; exact h2
        by_cases h0 : d (Sum.inr 0) = 0
        · exact ⟨Sum.inr ⟨fun i => d (Sum.inl i), by change ∑ i, d (Sum.inl i) = 2; omega⟩, Subtype.ext
            (ex_ext (fun _ => rfl) h0.symm (by change 1 = d (Sum.inr 1); omega))⟩
        · exact ⟨Sum.inl ⟨fun i => d (Sum.inl i), by change ∑ i, d (Sum.inl i) = 1; omega⟩, Subtype.ext
            (ex_ext (fun _ => rfl) (by change 1 = d (Sum.inr 0); omega)
              (by change 0 = d (Sum.inr 1); omega))⟩)
  have c : ∀ n, Nat.card {g : Fin 6 → ℕ // ∑ i, g i = n} = Nat.multichoose 6 n := by
    intro n
    rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin 6) n), Nat.card_eq_fintype_card,
      Sym.card_sym_eq_multichoose, Fintype.card_fin]
  haveI : ∀ n, Finite {g : Fin 6 → ℕ // ∑ i, g i = n} := fun n =>
    Finite.of_equiv _ (Sym.equivNatSumOfFintype (Fin 6) n)
  rw [Nat.card_congr e, Nat.card_sum, c, c, Nat.multichoose_eq, Nat.multichoose_eq]
  decide

abbrev A : Submodule ℂ P := weightedHomogeneousSubmodule ℂ bideg (1, -1)

lemma finrankA : Module.finrank ℂ A = 27 := by
  have h := Module.finrank_eq_nat_card_basis
    (basisRestrictSupport ℂ {d : Ex | Finsupp.weight bideg d = (1, -1)})
  rw [card_exp] at h
  rw [A, weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact h

instance : Module.Finite ℂ A := Module.finite_of_finrank_pos (by rw [finrankA]; norm_num)

/-! ### The Jacobian ideal in bidegree (1, -1) -/

lemma pd_inl (i : Fin 6) : pderiv (Sum.inl i) (cayley Q K) =
    X (Sum.inr 0) * rename Sum.inl (pderiv i Q) + X (Sum.inr 1) * rename Sum.inl (pderiv i K) := by
  rw [cayley, map_add, pderiv_mul, pderiv_mul, pderiv_rename Sum.inl_injective,
    pderiv_rename Sum.inl_injective, pderiv_X_of_ne (by simp), pderiv_X_of_ne (by simp)]
  ring

lemma pd_rename (j : Fin 2) (p : MvPolynomial (Fin 6) ℂ) :
    pderiv (Sum.inr j) (rename Sum.inl p : P) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  have := vars_rename (Sum.inl : Fin 6 → Var) p h
  simp at this

lemma pd_inr0 : pderiv (Sum.inr 0) (cayley Q K) = rename Sum.inl Q := by
  rw [cayley, map_add, pderiv_mul, pderiv_mul, pd_rename, pd_rename, pderiv_X_self,
    pderiv_X_of_ne (by simp)]
  ring

lemma pd_inr1 : pderiv (Sum.inr 1) (cayley Q K) = rename Sum.inl K := by
  rw [cayley, map_add, pderiv_mul, pderiv_mul, pd_rename, pd_rename, pderiv_X_self,
    pderiv_X_of_ne (by simp)]
  ring

variable {Q K}

lemma hom_rename {p : MvPolynomial (Fin 6) ℂ} {n : ℕ} (h : p.IsHomogeneous n) :
    (rename Sum.inl p : P).IsWeightedHomogeneous bideg (0, (n : ℤ)) := by
  rw [p.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [rename_monomial]
  apply isWeightedHomogeneous_monomial
  have h1 : ∑ i, d i = n := by
    have := h (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  have hl : ∀ i, (Finsupp.mapDomain Sum.inl d : Ex) (Sum.inl i) = d i := fun i =>
    Finsupp.mapDomain_apply Sum.inl_injective d i
  have hr : ∀ j, (Finsupp.mapDomain Sum.inl d : Ex) (Sum.inr j) = 0 := fun j =>
    Finsupp.mapDomain_notin_range d _ (by simp)
  rw [wt_iff]
  simp only [hl, hr]
  constructor
  · simp
  · rw [← h1]; push_cast; ring

/-- Bidegrees of the partial derivatives. -/
def dg : Var → ℤ × ℤ := Sum.elim (fun _ => (1, -1)) ![(0, 2), (0, 3)]

lemma hom_pd (hQ : Q.IsHomogeneous 2) (hK : K.IsHomogeneous 3) (v : Var) :
    (pderiv v (cayley Q K)).IsWeightedHomogeneous bideg (dg v) := by
  rcases v with i | i
  · rw [pd_inl]
    have h1 := (isWeightedHomogeneous_X ℂ bideg (Sum.inr 0)).mul (hom_rename (hQ.pderiv (i := i)))
    have h2 := (isWeightedHomogeneous_X ℂ bideg (Sum.inr 1)).mul (hom_rename (hK.pderiv (i := i)))
    have e1 : bideg (Sum.inr 0) + (0, ((2 - 1 : ℕ) : ℤ)) = (1, -1) := by simp [bideg]
    have e2 : bideg (Sum.inr 1) + (0, ((3 - 1 : ℕ) : ℤ)) = (1, -1) := by simp [bideg]
    rw [e1] at h1
    rw [e2] at h2
    exact h1.add h2
  · fin_cases i
    · change (pderiv (Sum.inr 0) (cayley Q K)).IsWeightedHomogeneous bideg _
      rw [pd_inr0]; exact hom_rename hQ
    · change (pderiv (Sum.inr 1) (cayley Q K)).IsWeightedHomogeneous bideg _
      rw [pd_inr1]; exact hom_rename hK

lemma comp_mul (g φ : P) {f m : ℤ × ℤ} (hφ : φ.IsWeightedHomogeneous bideg f) :
    weightedHomogeneousComponent bideg m (g * φ) = weightedHomogeneousComponent bideg (m - f) g * φ := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial d c =>
    have h0 := isWeightedHomogeneous_monomial (R := ℂ) bideg d c rfl
    rw [weightedHomogeneousComponent_of_mem (h0.mul hφ), weightedHomogeneousComponent_of_mem h0]
    by_cases h : m = Finsupp.weight bideg d + f
    · simp [h]
    · rw [if_neg h, if_neg (fun h' => h (by rw [← h', sub_add_cancel])), zero_mul]
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]

lemma pd_comm (i j : Fin 6) (p : MvPolynomial (Fin 6) ℂ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  by_cases h : i = j
  · rw [h]
  · ext m
    rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv, add_right_comm]
    simp [h, Ne.symm h]
    ring

lemma eq_mono {p : P} {m : ℤ × ℤ} (hp : p.IsWeightedHomogeneous bideg m) (d0 : Ex)
    (h : ∀ d : Ex, Finsupp.weight bideg d = m → d = d0) : p = monomial d0 (coeff d0 p) := by
  classical
  ext d
  rw [coeff_monomial]
  split_ifs with hd
  · rw [hd]
  · by_contra hc
    exact hd (h d (hp hc)).symm

variable (Q K) in
/-- The part of the Jacobian ideal of bidegree (1, -1). -/
noncomputable def L : (Fin 6 → ℂ) × ℂ →ₗ[ℂ] P :=
  (∑ i, (LinearMap.toSpanSingleton ℂ P (pderiv (Sum.inl i) (cayley Q K))) ∘ₗ
    (LinearMap.proj i ∘ₗ LinearMap.fst ℂ (Fin 6 → ℂ) ℂ)) +
  (LinearMap.toSpanSingleton ℂ P (X (Sum.inr 1) * rename Sum.inl Q)) ∘ₗ LinearMap.snd ℂ (Fin 6 → ℂ) ℂ

lemma L_apply (a : Fin 6 → ℂ) (b : ℂ) : L Q K (a, b) =
    ∑ i, a i • pderiv (Sum.inl i) (cayley Q K) + b • (X (Sum.inr 1) * rename Sum.inl Q) := by
  simp [L, LinearMap.sum_apply]

lemma range_L (hQ : Q.IsHomogeneous 2) (hK : K.IsHomogeneous 3) :
    LinearMap.range (L Q K) = A ⊓ (jac Q K).restrictScalars ℂ := by
  classical
  apply le_antisymm
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    rw [L_apply]
    constructor
    · refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (hom_pd hQ hK (Sum.inl i))) (Submodule.smul_mem _ _ ?_)
      have := (isWeightedHomogeneous_X ℂ bideg (Sum.inr 1)).mul (hom_rename hQ)
      have e : bideg (Sum.inr 1) + (0, ((2 : ℕ) : ℤ)) = (1, -1) := by simp [bideg]
      rw [e] at this
      exact this
    · refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Ideal.subset_span ⟨_, rfl⟩)) (Submodule.smul_mem _ _ ?_)
      refine Ideal.mul_mem_left _ _ ?_
      rw [← pd_inr0 Q K]
      exact Ideal.subset_span ⟨_, rfl⟩
  · rintro p ⟨hp, hj⟩
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hj
    have h1 : p = ∑ v, weightedHomogeneousComponent bideg ((1, -1) - dg v) (g v) *
        pderiv v (cayley Q K) := by
      rw [← weightedHomogeneousComponent_eq_self hp, ← hg, map_sum]
      exact Finset.sum_congr rfl fun v _ => comp_mul _ _ (hom_pd hQ hK v)
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at h1
    have c0 : ∀ i, ∃ c : ℂ, weightedHomogeneousComponent bideg ((1, -1) - dg (Sum.inl i)) (g (Sum.inl i)) =
        C c := by
      intro i
      refine ⟨_, eq_mono (weightedHomogeneousComponent_isWeightedHomogeneous _ _) 0 ?_⟩
      intro d hd
      have e : ((1, -1) : ℤ × ℤ) - dg (Sum.inl i) = (0, 0) := by simp only [dg, Sum.elim_inl]; rfl
      rw [e, wt_iff] at hd
      obtain ⟨h1, h2⟩ := hd
      have h2' : ((∑ i, d (Sum.inl i) : ℕ) : ℤ) - 2 * d (Sum.inr 0) - 3 * d (Sum.inr 1) = 0 := by
        push_cast; exact h2
      have h3 : ∑ i, d (Sum.inl i) = 0 := by omega
      refine ex_ext (fun i => ?_) (by change _ = 0; omega) (by change _ = 0; omega)
      exact (Finset.sum_eq_zero_iff.1 h3) i (Finset.mem_univ i)
    have c1 : ∃ c : ℂ, weightedHomogeneousComponent bideg ((1, -1) - dg (Sum.inr 0)) (g (Sum.inr 0)) =
        C c * X (Sum.inr 1) := by
      refine ⟨_, (eq_mono (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
        (Finsupp.single (Sum.inr 1) 1) ?_).trans (by rw [C_mul_X_eq_monomial])⟩
      intro d hd
      have e : ((1, -1) : ℤ × ℤ) - dg (Sum.inr 0) = (1, -3) := by simp [dg]
      rw [e, wt_iff] at hd
      obtain ⟨h1, h2⟩ := hd
      have h2' : ((∑ i, d (Sum.inl i) : ℕ) : ℤ) - 2 * d (Sum.inr 0) - 3 * d (Sum.inr 1) = -3 := by
        push_cast; exact h2
      have h3 : ∑ i, d (Sum.inl i) = 0 := by omega
      refine ex_ext (fun i => ?_) ?_ ?_
      · rw [(Finset.sum_eq_zero_iff.1 h3) i (Finset.mem_univ i)]; simp
      · simp; omega
      · simp; omega
    have c2 : weightedHomogeneousComponent bideg ((1, -1) - dg (Sum.inr 1)) (g (Sum.inr 1)) = 0 := by
      have e : ((1, -1) : ℤ × ℤ) - dg (Sum.inr 1) = (1, -4) := by simp [dg]
      rw [e]
      apply weightedHomogeneousComponent_eq_zero'
      intro d _ hd
      rw [wt_iff] at hd
      obtain ⟨h1, h2⟩ := hd
      have h2' : ((∑ i, d (Sum.inl i) : ℕ) : ℤ) - 2 * d (Sum.inr 0) - 3 * d (Sum.inr 1) = -4 := by
        push_cast; exact h2
      omega
    choose a ha using c0
    obtain ⟨b, hb⟩ := c1
    refine ⟨(a, b), ?_⟩
    rw [L_apply, h1, hb, c2, pd_inr0]
    simp only [ha, smul_eq_C_mul]
    ring

lemma inj_L (h : SmoothCI Q K) : Function.Injective (L Q K) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, b⟩ h0
  rw [L_apply] at h0
  have ev : ∀ (x : Fin 6 → ℂ) (y : Fin 2 → ℂ), y 0 * (∑ i, a i * eval x (pderiv i Q)) +
      y 1 * (∑ i, a i * eval x (pderiv i K) + b * eval x Q) = 0 := by
    intro x y
    have hr : ∀ p : MvPolynomial (Fin 6) ℂ, eval (Sum.elim x y) (rename Sum.inl p : P) = eval x p := by
      intro p
      rw [eval_rename]; rfl
    have := congrArg (eval (Sum.elim x y)) h0
    simp only [pd_inl, map_add, map_sum, map_zero, smul_eval, map_mul, eval_X, hr, Sum.elim_inr] at this
    rw [← this]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have e1 : ∀ i, y 0 * (a i * eval x (pderiv i Q)) = a i * (y 0 * eval x (pderiv i Q)) := fun i => by ring
    have e2 : ∀ i, y 1 * (a i * eval x (pderiv i K)) = a i * (y 1 * eval x (pderiv i K)) := fun i => by ring
    simp only [e1, e2]
    ring
  have hq : ∀ x, ∑ i, a i * eval x (pderiv i Q) = 0 := fun x => by simpa using ev x ![1, 0]
  have hk : ∀ x, ∑ i, a i * eval x (pderiv i K) + b * eval x Q = 0 := fun x => by simpa using ev x ![0, 1]
  have euler : ∀ (p : MvPolynomial (Fin 6) ℂ) (n : ℕ), p.IsHomogeneous n →
      ∑ i, a i * eval a (pderiv i p) = n * eval a p := by
    intro p n hp
    have := congrArg (eval a) hp.sum_X_mul_pderiv
    simpa using this
  have ha : a = 0 := by
    by_contra hne
    have hQa : eval a Q = 0 := by
      have := euler Q 2 h.quadric
      rw [hq a] at this
      simpa using this.symm
    have hKa : eval a K = 0 := by
      have := euler K 3 h.cubic
      have h2 := hk a
      rw [this, hQa] at h2
      simpa using h2
    have hpoly : ∑ i, C (a i) * pderiv i Q = 0 := by
      apply MvPolynomial.funext
      intro x
      simpa using hq x
    have hgrad : ∀ j, eval a (pderiv j Q) = 0 := by
      intro j
      have h1 := congrArg (fun p => eval a (pderiv j p)) hpoly
      simp only [map_sum, pderiv_C_mul, map_zero, map_mul, eval_C] at h1
      have h2 := euler (pderiv j Q) 1 h.quadric.pderiv
      rw [Nat.cast_one, one_mul] at h2
      rw [← h2, ← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pd_comm i j Q]
    refine (h.smooth a hne hQa hKa).ne_zero (0 : Fin 2) ?_
    rw [Matrix.cons_val_zero]
    funext j
    exact hgrad j
  subst ha
  have hb : b = 0 := by
    by_contra hne
    apply h.quadric_ne
    apply MvPolynomial.funext
    intro x
    have := hk x
    simp [hne] at this
    simpa using this
  rw [hb]; rfl

theorem dim20 (h : SmoothCI Q K) : Module.finrank ℂ (piece Q K (1, -1)) = 20 := by
  let f : A →ₗ[ℂ] JacRing Q K := (q Q K).toLinearMap ∘ₗ A.subtype
  have h1 : LinearMap.range f = piece Q K (1, -1) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]; rfl
  have h2 : (LinearMap.ker f).map A.subtype = LinearMap.range (L Q K) := by
    rw [range_L h.quadric h.cubic]
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, Ideal.Quotient.eq_zero_iff_mem.1 hx⟩
    · rintro ⟨hp, hj⟩
      exact ⟨⟨p, hp⟩, Ideal.Quotient.eq_zero_iff_mem.2 hj, rfl⟩
  have h3 : Module.finrank ℂ (LinearMap.ker f) = 7 := by
    rw [← Submodule.finrank_map_subtype_eq, h2, LinearMap.finrank_range_of_inj (inj_L h),
      Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  have h4 := LinearMap.finrank_range_add_finrank_ker f
  rw [h1, h3, finrankA] at h4
  omega

end

end W132894

theorem OMA.solution : type_of% @OMA.S_mo_132894.main := fun Q K h =>
  ⟨W132894.dim20 h, W132894.prod Q K, W132894.dual Q K⟩
