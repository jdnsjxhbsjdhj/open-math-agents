import OMAStatements.S_mo_341361

namespace OMA.S_mo_341361

section abstract_index

variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem index_aux [FiniteDimensional k W] (φ : V →ₗ[k] W) (P Q D : Submodule k V)
    (hP : ∀ w, ∃ v ∈ P, φ v = w) (hQ : ∀ w, ∃ v ∈ Q, φ v = w)
    (hD : D = (LinearMap.ker φ ⊓ P) ⊔ (LinearMap.ker φ ⊓ Q))
    [FiniteDimensional k ↥(P ⊓ Q)] [FiniteDimensional k (V ⧸ (P ⊔ Q))] :
    FiniteDimensional k (LinearMap.ker φ ⧸ D.submoduleOf (LinearMap.ker φ)) ∧
    FiniteDimensional k ↥(LinearMap.ker φ ⊓ (P ⊓ Q)) ∧
    (Module.finrank k ↥(LinearMap.ker φ ⊓ (P ⊓ Q)) : ℤ)
      - Module.finrank k (LinearMap.ker φ ⧸ D.submoduleOf (LinearMap.ker φ))
      = Module.finrank k ↥(P ⊓ Q) - Module.finrank k (V ⧸ (P ⊔ Q)) - Module.finrank k W := by
  obtain ⟨s, hs⟩ := (φ.domRestrict P).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun w => by
      obtain ⟨v, hv, h⟩ := hP w; exact ⟨⟨v, hv⟩, h⟩)
  obtain ⟨t, ht⟩ := (φ.domRestrict Q).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun w => by
      obtain ⟨v, hv, h⟩ := hQ w; exact ⟨⟨v, hv⟩, h⟩)
  have hs' : ∀ w, φ (s w) = w := fun w => LinearMap.congr_fun hs w
  have ht' : ∀ w, φ (t w) = w := fun w => LinearMap.congr_fun ht w
  set K := LinearMap.ker φ with hK
  let β0 : W →ₗ[k] K := LinearMap.codRestrict K (P.subtype ∘ₗ s - Q.subtype ∘ₗ t)
    (fun w => by simp [hK, hs', ht'])
  let β : W →ₗ[k] (K ⧸ D.submoduleOf K) := (D.submoduleOf K).mkQ ∘ₗ β0
  have hDle : D ≤ P ⊔ Q := by
    rw [hD]; exact sup_le_sup inf_le_right inf_le_right
  let γ : (K ⧸ D.submoduleOf K) →ₗ[k] (V ⧸ (P ⊔ Q)) :=
    (D.submoduleOf K).mapQ (P ⊔ Q) K.subtype (fun x hx => hDle hx)
  have hβ0 : ∀ w, ((β0 w : K) : V) = s w - t w := fun w => rfl
  have kerβ : LinearMap.ker β = (P ⊓ Q).map φ := by
    ext w
    have h0 : w ∈ LinearMap.ker β ↔ (s w - t w : V) ∈ D := by
      rw [LinearMap.mem_ker]; exact Submodule.Quotient.mk_eq_zero _
    rw [h0, hD, Submodule.mem_sup, Submodule.mem_map]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      refine ⟨s w - a, ⟨P.sub_mem (s w).2 ha.2, ?_⟩, ?_⟩
      · have : (s w : V) - a = t w + b := by
          rw [sub_eq_iff_eq_add]
          have := sub_eq_iff_eq_add.1 hab.symm
          rw [this]; abel
        rw [this]; exact Q.add_mem (t w).2 hb.2
      · rw [map_sub, hs', LinearMap.mem_ker.1 ha.1, sub_zero]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨s (φ y) - y, ⟨by simp [hK, hs'], P.sub_mem (s _).2 hy.1⟩,
        y - t (φ y), ⟨by simp [hK, ht'], Q.sub_mem hy.2 (t _).2⟩, by abel⟩
  have kerγ : LinearMap.ker γ = LinearMap.range β := by
    ext x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [γ, β, LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.subtype_apply]
    constructor
    · intro hx
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
      have hφ : φ a + φ b = 0 := by rw [← map_add, hab]; exact x.2
      refine ⟨φ a, ?_⟩
      rw [Submodule.Quotient.eq]
      change ((β0 (φ a) - x : K) : V) ∈ D
      rw [hD, Submodule.coe_sub, hβ0, ← hab]
      refine Submodule.mem_sup.2 ⟨s (φ a) - a, ⟨by simp [hK, hs'], P.sub_mem (s _).2 ha⟩,
        -(t (φ a) + b), ⟨?_, Q.neg_mem (Q.add_mem (t _).2 hb)⟩, by abel⟩
      change φ _ = 0
      rw [map_neg, map_add, ht', hφ, neg_zero]
    · rintro ⟨w, hw⟩
      rw [Submodule.Quotient.eq] at hw
      have h1 : ((β0 w - x : K) : V) ∈ P ⊔ Q := hDle hw
      have h2 : (β0 w : V) ∈ P ⊔ Q := by
        rw [hβ0]; exact Submodule.sub_mem _ (Submodule.mem_sup_left (s w).2)
          (Submodule.mem_sup_right (t w).2)
      have := Submodule.sub_mem _ h2 h1
      simpa using this
  have surjγ : LinearMap.range γ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨Submodule.Quotient.mk ⟨v - s (φ v), by simp [hK, hs']⟩, ?_⟩
    simp only [γ, Submodule.mapQ_apply, Submodule.subtype_apply]
    rw [Submodule.Quotient.eq]
    simpa using Submodule.mem_sup_left (s (φ v)).2
  have f1 : FiniteDimensional k (LinearMap.ker γ) := by rw [kerγ]; infer_instance
  have f2 : FiniteDimensional k (K ⧸ D.submoduleOf K) := by
    have : FiniteDimensional k ((K ⧸ D.submoduleOf K) ⧸ LinearMap.ker γ) :=
      Module.Finite.equiv (γ.quotKerEquivRange).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker γ)
  have f3 : FiniteDimensional k ↥(K ⊓ (P ⊓ Q)) :=
    Submodule.finiteDimensional_of_le (inf_le_right : K ⊓ (P ⊓ Q) ≤ P ⊓ Q)
  refine ⟨f2, f3, ?_⟩
  have r1 := γ.finrank_range_add_finrank_ker
  rw [surjγ, finrank_top, kerγ] at r1
  have r2 := β.finrank_range_add_finrank_ker
  rw [kerβ] at r2
  have r3 := (φ.domRestrict (P ⊓ Q)).finrank_range_add_finrank_ker
  have e1 : LinearMap.range (φ.domRestrict (P ⊓ Q)) = (P ⊓ Q).map φ := by
    rw [LinearMap.domRestrict, LinearMap.range_comp, Submodule.range_subtype]
  have e2 : Module.finrank k (LinearMap.ker (φ.domRestrict (P ⊓ Q)))
      = Module.finrank k ↥(K ⊓ (P ⊓ Q)) := by
    have : LinearMap.ker (φ.domRestrict (P ⊓ Q)) = K.submoduleOf (P ⊓ Q) := rfl
    rw [this]
    have h := (Submodule.submoduleOfEquivOfLe (inf_le_right : K ⊓ (P ⊓ Q) ≤ P ⊓ Q)).finrank_eq
    have h' : K.submoduleOf (P ⊓ Q) = (K ⊓ (P ⊓ Q)).submoduleOf (P ⊓ Q) := by
      ext y; exact ⟨fun h => ⟨h, y.2⟩, fun h => h.1⟩
    rw [h']
    exact h
  rw [e1, e2] at r3
  omega

theorem fin_aux [FiniteDimensional k W] (φ : V →ₗ[k] W) (P : Submodule k V)
    (h : Module.Finite k ↥(LinearMap.ker φ ⊓ P)) : FiniteDimensional k P := by
  have h1 : FiniteDimensional k (LinearMap.ker (φ.domRestrict P)) := by
    have : LinearMap.ker (φ.domRestrict P) = (LinearMap.ker φ ⊓ P).submoduleOf P := by
      ext y; exact ⟨fun h => ⟨h, y.2⟩, fun h => h.1⟩
    rw [this]
    exact Module.Finite.equiv (Submodule.submoduleOfEquivOfLe inf_le_right).symm
  have h2 : FiniteDimensional k (P ⧸ LinearMap.ker (φ.domRestrict P)) :=
    Module.Finite.equiv ((φ.domRestrict P).quotKerEquivRange).symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker (φ.domRestrict P))

end abstract_index

variable {k : Type} [Field k] {g r : ℕ}

theorem evalAt_single (a : k) (x : Fin r × ℤ) (c : k) (j : Fin r) :
    evalAt a (Finsupp.single x c) j = if j = x.1 then c * a ^ x.2 else 0 := by
  simp only [evalAt, Finsupp.linearCombination_single, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_zero]

theorem interp {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → k) (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0) (c : ι → Fin r → k) (N : ℤ) :
    ∃ v : Laurent k r, (∀ y ∈ v.support, -N ≤ y.2 ∧ y.2 < Fintype.card ι - N) ∧
      ∀ i, evalAt (x i) v = c i := by
  classical
  let F : Fin r → Polynomial k := fun j =>
    Lagrange.interpolate Finset.univ x fun i => c i j * x i ^ N
  have hF : ∀ i j, (F j).eval (x i) = c i j * x i ^ N := fun i j =>
    Lagrange.eval_interpolate_at_node _ hx.injOn (Finset.mem_univ i)
  have hdeg : ∀ j, ∀ n ∈ (F j).support, n < Fintype.card ι := by
    intro j n hn
    have h1 := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := x)
      (fun i => c i j * x i ^ N) hx.injOn
    have h2 := Polynomial.le_degree_of_mem_supp n hn
    exact_mod_cast lt_of_le_of_lt h2 h1
  refine ⟨∑ j, ∑ n ∈ (F j).support, Finsupp.single (j, (n : ℤ) - N) ((F j).coeff n), ?_, ?_⟩
  · intro y hy
    have h1 := Finsupp.support_finsetSum hy
    simp only [Finset.mem_biUnion] at h1
    obtain ⟨j, -, hj⟩ := h1
    have h2 := Finsupp.support_finsetSum hj
    simp only [Finset.mem_biUnion] at h2
    obtain ⟨n, hn, hn'⟩ := h2
    have h3 := Finsupp.support_single_subset hn'
    rw [Finset.mem_singleton] at h3
    have := hdeg j n hn
    subst h3
    constructor
    · simp
    · simp only []; omega
  · intro i
    funext l
    simp only [map_sum, Finset.sum_apply, evalAt_single]
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [if_true]
    have h1 := hF i l
    rw [Polynomial.eval_eq_sum, Polynomial.sum] at h1
    have h2 : ∀ n : ℕ, (F l).coeff n * x i ^ ((n : ℤ) - N) =
        ((F l).coeff n * x i ^ n) * (x i ^ N)⁻¹ := by
      intro n
      rw [zpow_sub₀ (h0 i), zpow_natCast, div_eq_mul_inv, mul_assoc]
    simp only [h2]
    rw [← Finset.sum_mul, h1, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ (h0 i)), mul_one]

theorem defect_surj (p q : Fin g → k) (Λ : Fin g → Matrix (Fin r) (Fin r) k)
    (hinj : Function.Injective (Sum.elim p q)) (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0)
    (N : ℤ) (w : Fin g → Fin r → k) :
    ∃ v : Laurent k r, (∀ y ∈ v.support, -N ≤ y.2 ∧ y.2 < 2 * g - N) ∧ defect p q Λ v = w := by
  obtain ⟨v, hv, he⟩ := interp (Sum.elim p q) hinj (by rintro (i | i); exacts [hp i, hq i])
    (Sum.elim (fun _ => 0) w) N
  refine ⟨v, fun y hy => ?_, ?_⟩
  · have := hv y hy
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    push_cast at this
    omega
  · funext i
    have h1 := he (Sum.inl i)
    have h2 := he (Sum.inr i)
    simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
    simp [defect, h1, h2]

theorem fin_supp (s : Set (Fin r × ℤ)) (hs : s.Finite) :
    FiniteDimensional k (Finsupp.supported k k s) ∧
      Module.finrank k (Finsupp.supported k k s) = Nat.card s := by
  have := hs.fintype
  refine ⟨Module.Finite.equiv (Finsupp.supportedEquivFinsupp s).symm, ?_⟩
  rw [(Finsupp.supportedEquivFinsupp s).finrank_eq, Module.finrank_finsupp_self,
    Nat.card_eq_fintype_card]

theorem quot_supp (s : Set (Fin r × ℤ)) (hs : sᶜ.Finite) :
    FiniteDimensional k (Laurent k r ⧸ Finsupp.supported k k s) ∧
      Module.finrank k (Laurent k r ⧸ Finsupp.supported k k s) = Nat.card ↥sᶜ := by
  have hc : IsCompl (Finsupp.supported k k s) (Finsupp.supported k k sᶜ) := by
    refine ⟨Finsupp.disjoint_supported_supported disjoint_compl_right, ?_⟩
    rw [codisjoint_iff, ← Finsupp.supported_union, Set.union_compl_self, Finsupp.supported_univ]
  have e := Submodule.quotientEquivOfIsCompl _ _ hc
  obtain ⟨h1, h2⟩ := fin_supp (k := k) sᶜ hs
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, h2]⟩

theorem card_aux (lo hi : Fin r → ℤ) (s : Set (Fin r × ℤ))
    (hs : ∀ x, x ∈ s ↔ lo x.1 ≤ x.2 ∧ x.2 ≤ hi x.1) :
    s.Finite ∧ Nat.card s = ∑ j, (hi j + 1 - lo j).toNat := by
  classical
  let e : s ≃ Σ j : Fin r, ↥(Finset.Icc (lo j) (hi j)) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, Finset.mem_Icc.2 ((hs _).1 x.2)⟩
      invFun := fun y => ⟨(y.1, y.2.1), (hs _).2 (Finset.mem_Icc.1 y.2.2)⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  have hf : Finite s := Finite.of_equiv _ e.symm
  refine ⟨Set.toFinite s, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun j _ => by simp

end OMA.S_mo_341361

open OMA.S_mo_341361 in
theorem OMA.solution : type_of% @OMA.S_mo_341361.main := by
  intro k _ g r p q Λ d hinj hp hq
  set φ := defect (r := r) p q Λ with hφ
  set P := Finsupp.supported k k {x : Fin r × ℤ | 0 ≤ x.2} with hPdef
  set Q := Finsupp.supported k k {x : Fin r × ℤ | x.2 ≤ d x.1} with hQdef
  have hP : ∀ w, ∃ v ∈ P, φ v = w := by
    intro w
    obtain ⟨v, hv, h⟩ := defect_surj p q Λ hinj hp hq 0 w
    refine ⟨v, (Finsupp.mem_supported k v).2 fun y hy => ?_, h⟩
    have := (hv y hy).1
    simpa using this
  have hQ : ∀ w, ∃ v ∈ Q, φ v = w := by
    intro w
    obtain ⟨v, hv, h⟩ := defect_surj p q Λ hinj hp hq (2 * g + ∑ j, |d j|) w
    refine ⟨v, (Finsupp.mem_supported k v).2 fun y hy => ?_, h⟩
    have h1 := (hv y hy).2
    have h2 := Finset.single_le_sum (f := fun j => |d j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ y.1)
    have h3 := neg_abs_le (d y.1)
    simp only [Set.mem_ofPred_eq] at *
    linarith
  have hr : LinearMap.range (cech p q Λ d) = (LinearMap.ker φ ⊓ P) ⊔ (LinearMap.ker φ ⊓ Q) := by
    rw [cech, LinearMap.range_coprod, LinearMap.range_neg, Submodule.range_subtype,
      Submodule.range_subtype]
    rfl
  obtain ⟨c1, c2⟩ := card_aux (fun _ => 0) d ({x | 0 ≤ x.2} ∩ {x | x.2 ≤ d x.1})
    (fun x => Iff.rfl)
  obtain ⟨c3, c4⟩ := card_aux (fun j => d j + 1) (fun _ => -1)
    ({x : Fin r × ℤ | 0 ≤ x.2} ∪ {x | x.2 ≤ d x.1})ᶜ (fun x => by
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq]; omega)
  have ePQ : P ⊓ Q = Finsupp.supported k k ({x : Fin r × ℤ | 0 ≤ x.2} ∩ {x | x.2 ≤ d x.1}) :=
    (Finsupp.supported_inter _ _).symm
  have ePQ' : P ⊔ Q = Finsupp.supported k k ({x : Fin r × ℤ | 0 ≤ x.2} ∪ {x | x.2 ≤ d x.1}) :=
    (Finsupp.supported_union _ _).symm
  obtain ⟨a1, a2⟩ := fin_supp (k := k) _ c1
  obtain ⟨b1, b2⟩ := quot_supp (k := k) _ c3
  rw [← ePQ] at a1 a2
  rw [← ePQ'] at b1 b2
  obtain ⟨i1, i2, i3⟩ := index_aux φ P Q _ hP hQ hr
  let e : LinearMap.ker (cech p q Λ d) ≃ₗ[k] ↥(LinearMap.ker φ ⊓ (P ⊓ Q)) :=
    { toFun := fun x => ⟨x.1.1, by
        have h := x.2
        have h' : (x.1.1 : Laurent k r) = x.1.2 := by
          have : (x.1.1 : Laurent k r) + -(x.1.2 : Laurent k r) = 0 := h
          exact (add_neg_eq_zero.1 this)
        exact ⟨x.1.1.2.1, x.1.1.2.2, h' ▸ x.1.2.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨(⟨y.1, y.2.1, y.2.2.1⟩, ⟨y.1, y.2.1, y.2.2.2⟩), by
        change (y.1 : Laurent k r) + -(y.1 : Laurent k r) = 0
        exact add_neg_cancel _⟩
      left_inv := fun x => by
        have h' : (x.1.1 : Laurent k r) = x.1.2 := by
          have : (x.1.1 : Laurent k r) + -(x.1.2 : Laurent k r) = 0 := x.2
          exact (add_neg_eq_zero.1 this)
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact Subtype.ext h'
      right_inv := fun _ => rfl }
  refine ⟨?_, ?_, Module.Finite.equiv e.symm, i1, ?_⟩
  · intro hr0 hfin
    have hS : sec1 p q Λ = LinearMap.ker φ ⊓ P := rfl
    rw [hS] at hfin
    have h3 : FiniteDimensional k P := fin_aux φ P hfin
    have h4 := Module.Finite.equiv
      (Finsupp.supportedEquivFinsupp (M := k) (R := k) {x : Fin r × ℤ | 0 ≤ x.2})
    have h5 : Finite {x : Fin r × ℤ | 0 ≤ x.2} :=
      Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k))
    have h6 : Function.Injective
        (fun n : ℕ => (⟨(⟨0, hr0⟩, (n : ℤ)), by simp⟩ : {x : Fin r × ℤ | 0 ≤ x.2})) := by
      intro a b hab
      simpa using hab
    exact not_injective_infinite_finite _ h6
  · rw [hr]
    exact sup_le inf_le_left inf_le_left
  · rw [show Module.finrank k (H0 p q Λ d) = _ from e.finrank_eq]
    refine i3.trans ?_
    rw [a2, b2, c2, c4]
    have : ∀ j, ((d j + 1 - 0).toNat : ℤ) - ((-1 + 1 - (d j + 1)).toNat : ℤ) = d j + 1 := by
      intro j; omega
    have key : ((∑ j, (d j + 1 - 0).toNat : ℕ) : ℤ)
        - ((∑ j, (-1 + 1 - (d j + 1)).toNat : ℕ) : ℤ) = ∑ j, d j + r := by
      rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      simp only [this, Finset.sum_add_distrib]
      simp
    have dimW : (Module.finrank k (Fin g → Fin r → k) : ℤ) = g * r := by
      simp [Module.finrank_pi_fintype]
    rw [key, dimW]
    ring
