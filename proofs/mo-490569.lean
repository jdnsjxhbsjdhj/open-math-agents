import OMAStatements.S_mo_490569

namespace OMA.S_mo_490569

open MvPolynomial

variable {p r : ℕ}

lemma mem_inv (f : MvPolynomial (Fin p ⊕ Fin r) ℂ) : f ∈ invariants p r ↔ invol p r f = f := by
  simp [invariants]

/-- Total degree in the negated block. -/
def zdeg (d : Fin p ⊕ Fin r →₀ ℕ) : ℕ := ∑ j, d (Sum.inr j)

lemma invol_monomial (d : Fin p ⊕ Fin r →₀ ℕ) (c : ℂ) :
    invol p r (monomial d c) = (-1) ^ zdeg d * monomial d c := by
  have h : monomial d c = C c * ((∏ i, X (Sum.inl i) ^ d (Sum.inl i)) *
      ∏ j, (X (Sum.inr j) : MvPolynomial (Fin p ⊕ Fin r) ℂ) ^ d (Sum.inr j)) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  rw [h]
  simp only [invol, map_mul, map_prod, map_pow, aeval_C, aeval_X, Sum.elim_inl, Sum.elim_inr,
    algebraMap_eq]
  have : (∏ j, (-X (Sum.inr j) : MvPolynomial (Fin p ⊕ Fin r) ℂ) ^ d (Sum.inr j))
      = (-1) ^ zdeg d * ∏ j, (X (Sum.inr j) : MvPolynomial (Fin p ⊕ Fin r) ℂ) ^ d (Sum.inr j) := by
    rw [zdeg, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => neg_pow _ _
  rw [this]
  ring

lemma coeff_invol (f : MvPolynomial (Fin p ⊕ Fin r) ℂ) (d : Fin p ⊕ Fin r →₀ ℕ) :
    coeff d (invol p r f) = (-1) ^ zdeg d * coeff d f := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [invol_monomial]
    have : ((-1 : MvPolynomial (Fin p ⊕ Fin r) ℂ)) ^ zdeg e = C ((-1) ^ zdeg e) := by simp
    rw [this, coeff_C_mul, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  | add a b ha hb => rw [map_add, coeff_add, coeff_add, ha, hb, mul_add]

/-- The generators. -/
noncomputable def gen : Fin p ⊕ {a : Fin r × Fin r // a.1 ≤ a.2} → MvPolynomial (Fin p ⊕ Fin r) ℂ :=
  Sum.elim (fun i => X (Sum.inl i)) (fun a => X (Sum.inr a.1.1) * X (Sum.inr a.1.2))

/-- The exponent of each generator. -/
noncomputable def expo : Fin p ⊕ {a : Fin r × Fin r // a.1 ≤ a.2} → (Fin p ⊕ Fin r →₀ ℕ) :=
  Sum.elim (fun i => Finsupp.single (Sum.inl i) 1)
    (fun a => Finsupp.single (Sum.inr a.1.1) 1 + Finsupp.single (Sum.inr a.1.2) 1)

lemma gen_eq (k : Fin p ⊕ {a : Fin r × Fin r // a.1 ≤ a.2}) : gen k = monomial (expo k) 1 := by
  rcases k with i | a
  · rfl
  · simp only [gen, expo, Sum.elim_inr, X, monomial_mul, one_mul]

lemma expo_inj : Function.Injective (expo (p := p) (r := r)) := by
  rintro (i | ⟨⟨a, b⟩, hab⟩) (j | ⟨⟨c, d⟩, hcd⟩) h
  · have := Finsupp.single_left_injective one_ne_zero h
    simpa using this
  · have := DFunLike.congr_fun h (Sum.inl i)
    simp [expo] at this
  · have := DFunLike.congr_fun h (Sum.inl j)
    simp [expo] at this
  · have hm : ({a, b} : Multiset (Fin r)) = {c, d} := by
      apply Multiset.ext.mpr
      intro x
      have := DFunLike.congr_fun h (Sum.inr x)
      simp only [expo, Sum.elim_inr, Finsupp.add_apply, Finsupp.single_apply,
        Sum.inr.injEq] at this
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
        eq_comm (a := x)]
      omega
    have ha : a = c ∨ a = d := by
      have : a ∈ ({c, d} : Multiset (Fin r)) := by rw [← hm]; simp
      simpa using this
    have hb : b = c ∨ b = d := by
      have : b ∈ ({c, d} : Multiset (Fin r)) := by rw [← hm]; simp
      simpa using this
    have hc : c = a ∨ c = b := by
      have : c ∈ ({a, b} : Multiset (Fin r)) := by rw [hm]; simp
      simpa using this
    have hd : d = a ∨ d = b := by
      have : d ∈ ({a, b} : Multiset (Fin r)) := by rw [hm]; simp
      simpa using this
    have h1 : a = c ∧ b = d := by
      simp only at hab hcd
      omega
    obtain ⟨rfl, rfl⟩ := h1
    rfl

lemma gen_mem (k : Fin p ⊕ {a : Fin r × Fin r // a.1 ≤ a.2}) : gen k ∈ invariants p r := by
  rw [mem_inv]
  rcases k with i | a
  · simp [gen, invol]
  · simp [gen, invol]

lemma monomial_mem (d : Fin p ⊕ Fin r →₀ ℕ) (h : Even (zdeg d)) :
    monomial d (1 : ℂ) ∈ Algebra.adjoin ℂ (Set.range (gen (p := p) (r := r))) := by
  induction hn : d.sum (fun _ e => e) using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    have step : ∀ (k : Fin p ⊕ {a : Fin r × Fin r // a.1 ≤ a.2}), expo k ≤ d →
        Even (zdeg (d - expo k)) → (expo k).sum (fun _ e => e) ≠ 0 →
        monomial d (1 : ℂ) ∈ Algebra.adjoin ℂ (Set.range (gen (p := p) (r := r))) := by
      intro k hle hev hpos
      have hd : d - expo k + expo k = d := tsub_add_cancel_of_le hle
      have hmul : monomial d (1 : ℂ) = monomial (d - expo k) 1 * gen k := by
        rw [gen_eq, monomial_mul, one_mul, hd]
      rw [hmul]
      refine mul_mem (ih _ ?_ _ hev rfl) (Algebra.subset_adjoin ⟨k, rfl⟩)
      have := Finsupp.sum_add_index' (f := d - expo k) (g := expo k)
        (h := fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)
      rw [hd] at this
      omega
    have zadd : ∀ a b : Fin p ⊕ Fin r →₀ ℕ, zdeg (a + b) = zdeg a + zdeg b := by
      intro a b
      simp [zdeg, Finset.sum_add_distrib]
    have evsub : ∀ k : Fin p ⊕ {a : Fin r × Fin r // a.1 ≤ a.2}, expo k ≤ d →
        Even (zdeg (expo (p := p) (r := r) k)) → Even (zdeg (d - expo k)) := by
      intro k hle hk
      have := zadd (d - expo k) (expo k)
      rw [tsub_add_cancel_of_le hle] at this
      rw [this, Nat.even_add] at h
      exact h.mpr hk
    by_cases hy : ∃ i, d (Sum.inl i) ≠ 0
    · obtain ⟨i, hi⟩ := hy
      have hle : expo (r := r) (Sum.inl i) ≤ d := by
        simp only [expo, Sum.elim_inl, Finsupp.single_le_iff]
        omega
      refine step (Sum.inl i) hle (evsub _ hle ?_) ?_
      · simp [expo, zdeg]
      · simp [expo]
    push Not at hy
    by_cases hz : ∃ j, d (Sum.inr j) ≠ 0
    swap
    · push Not at hz
      have : d = 0 := by
        ext (i | j)
        · simp [hy i]
        · simp [hz j]
      subst this
      exact one_mem _
    obtain ⟨j, hj⟩ := hz
    have two : ∃ j', Finsupp.single (Sum.inr j) 1 + Finsupp.single (Sum.inr j') 1 ≤ d := by
      by_cases h2 : 2 ≤ d (Sum.inr j)
      · refine ⟨j, ?_⟩
        rw [← Finsupp.single_add]
        simpa [Finsupp.single_le_iff] using h2
      · have h1 : d (Sum.inr j) = 1 := by omega
        have : ∃ j', j' ≠ j ∧ d (Sum.inr j') ≠ 0 := by
          by_contra hc
          push Not at hc
          have : zdeg d = 1 := by
            rw [zdeg, Finset.sum_eq_single j (fun b _ hb => hc b hb) (by simp), h1]
          rw [this] at h
          exact Nat.not_even_one h
        obtain ⟨j', hne, hj'⟩ := this
        refine ⟨j', fun x => ?_⟩
        rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
        split_ifs with a b b
        · exact absurd (Sum.inr.inj (b.trans a.symm)) hne
        · subst a; omega
        · subst b; omega
        · omega
    obtain ⟨j', hle'⟩ := two
    obtain ⟨k, hk⟩ : ∃ k : Fin p ⊕ {a : Fin r × Fin r // a.1 ≤ a.2},
        expo k = Finsupp.single (Sum.inr j) 1 + Finsupp.single (Sum.inr j') 1 := by
      rcases le_total j j' with hjj | hjj
      · exact ⟨Sum.inr ⟨(j, j'), hjj⟩, rfl⟩
      · exact ⟨Sum.inr ⟨(j', j), hjj⟩, add_comm _ _⟩
    have hle : expo k ≤ d := hk ▸ hle'
    refine step k hle (evsub _ hle ?_) ?_
    · rw [hk, zadd]
      have one : ∀ a : Fin r, zdeg (p := p) (Finsupp.single (Sum.inr a) 1) = 1 := by
        intro a
        simp [zdeg, Finsupp.single_apply]
      rw [one, one]
      exact even_two
    · rw [hk, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp

lemma adjoin_gen : Algebra.adjoin ℂ (Set.range (gen (p := p) (r := r))) = invariants p r := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    exact gen_mem k
  · intro f hf
    rw [mem_inv] at hf
    rw [f.as_sum]
    refine sum_mem fun d hd => ?_
    have hc : coeff d f ≠ 0 := mem_support_iff.mp hd
    have hev : Even (zdeg d) := by
      by_contra h
      rw [Nat.not_even_iff_odd] at h
      have := coeff_invol f d
      rw [hf, h.neg_one_pow] at this
      apply hc
      linear_combination this / 2
    have : monomial d (coeff d f) = coeff d f • monomial d 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this]
    exact Subalgebra.smul_mem _ (monomial_mem d hev) _

/-- Coefficients of the generator monomials. -/
noncomputable def L : MvPolynomial (Fin p ⊕ Fin r) ℂ →ₗ[ℂ]
    (Fin p ⊕ {a : Fin r × Fin r // a.1 ≤ a.2} → ℂ) :=
  LinearMap.pi fun k => lcoeff ℂ (expo k)

lemma L_apply (f : MvPolynomial (Fin p ⊕ Fin r) ℂ) (k) : L f k = coeff (expo k) f := rfl

lemma odd_coeff (f : MvPolynomial (Fin p ⊕ Fin r) ℂ) (hf : f ∈ invariants p r) (j : Fin r) :
    coeff (Finsupp.single (Sum.inr j) 1) f = 0 := by
  have := coeff_invol f (Finsupp.single (Sum.inr j) 1)
  have h1 : zdeg (p := p) (Finsupp.single (Sum.inr j) 1) = 1 := by
    simp [zdeg, Finsupp.single_apply]
  rw [(mem_inv f).mp hf, h1] at this
  linear_combination this / 2

lemma L_mul (f g : MvPolynomial (Fin p ⊕ Fin r) ℂ) (hf : f ∈ invariants p r)
    (hg : g ∈ invariants p r) : L (f * g) = coeff 0 f • L g + coeff 0 g • L f := by
  classical
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, L_apply]
  rcases k with i | ⟨⟨a, b⟩, hab⟩
  · have : expo (r := r) (Sum.inl i) = Finsupp.single (Sum.inl i) 1 := rfl
    rw [this, coeff_mul, Finsupp.antidiagonal_single,
      Finset.sum_map]
    simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    ring
  · set e : Fin p ⊕ Fin r →₀ ℕ := Finsupp.single (Sum.inr a) 1 + Finsupp.single (Sum.inr b) 1
      with he
    have hexp : expo (p := p) (Sum.inr ⟨(a, b), hab⟩) = e := rfl
    rw [hexp, coeff_mul]
    have h0e : ((0 : Fin p ⊕ Fin r →₀ ℕ), e) ≠ (e, 0) := by
      intro h
      have := DFunLike.congr_fun (congrArg Prod.fst h) (Sum.inr a)
      simp [he] at this
      omega
    rw [Finset.sum_eq_add_of_mem (0, e) (e, 0) (by simp) (by simp) h0e]
    · ring
    rintro ⟨u, v⟩ huv ⟨hu, hv⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have hu0 : u ≠ 0 := by
      rintro rfl
      apply hu
      rw [zero_add] at huv
      exact Prod.ext rfl huv
    have hv0 : v ≠ 0 := by
      rintro rfl
      apply hv
      rw [add_zero] at huv
      exact Prod.ext huv rfl
    have : ∃ j, u = Finsupp.single (Sum.inr j) 1 := by
      have deg : ∀ w : Fin p ⊕ Fin r →₀ ℕ, w ≠ 0 → 1 ≤ w.sum (fun _ n => n) := by
        intro w hw
        obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hw
        have : w x ≤ w.sum (fun _ n => n) :=
          Finset.single_le_sum (f := fun y => w y) (fun _ _ => Nat.zero_le _) hx
        have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
        omega
      have htot := Finsupp.sum_add_index' (f := u) (g := v) (h := fun _ n => n)
        (fun _ => rfl) (fun _ _ _ => rfl)
      rw [huv, he, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at htot
      have h1 := deg u hu0
      have h2 := deg v hv0
      have hu1 : u.sum (fun _ n => n) = 1 := by omega
      obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hu0
      have hx1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
      have hsingle : Finsupp.single x 1 ≤ u := by
        rw [Finsupp.single_le_iff]; omega
      have hrest : u - Finsupp.single x 1 = 0 := by
        by_contra hc
        have h3 := deg _ hc
        have h4 := Finsupp.sum_add_index' (f := u - Finsupp.single x 1)
          (g := Finsupp.single x 1) (h := fun _ n => n) (fun _ => rfl) (fun _ _ _ => rfl)
        rw [tsub_add_cancel_of_le hsingle, Finsupp.sum_single_index rfl] at h4
        omega
      have hux : u = Finsupp.single x 1 :=
        le_antisymm (tsub_eq_zero_iff_le.mp hrest) hsingle
      rcases x with i | j
      · have := DFunLike.congr_fun huv (Sum.inl i)
        rw [hux] at this
        simp [he] at this
      · exact ⟨j, hux⟩
    obtain ⟨j, rfl⟩ := this
    rw [odd_coeff f hf, zero_mul]

lemma L_gen (k : Fin p ⊕ {a : Fin r × Fin r // a.1 ≤ a.2}) : L (gen k) = Pi.single k 1 := by
  classical
  funext l
  rw [L_apply, gen_eq, coeff_monomial, Pi.single_apply]
  by_cases h : l = k
  · subst h; simp
  · rw [if_neg h, if_neg (fun e => h (expo_inj e).symm)]

lemma lower (s : Finset (MvPolynomial (Fin p ⊕ Fin r) ℂ))
    (hs : Algebra.adjoin ℂ (s : Set (MvPolynomial (Fin p ⊕ Fin r) ℂ)) = invariants p r) :
    Fintype.card (Fin p ⊕ {a : Fin r × Fin r // a.1 ≤ a.2}) ≤ s.card := by
  classical
  let V := Submodule.span ℂ (s.image L : Set (Fin p ⊕ {a : Fin r × Fin r // a.1 ≤ a.2} → ℂ))
  have key : ∀ f ∈ Algebra.adjoin ℂ (s : Set (MvPolynomial (Fin p ⊕ Fin r) ℂ)), L f ∈ V := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩)
    | algebraMap c =>
      have : L (algebraMap ℂ (MvPolynomial (Fin p ⊕ Fin r) ℂ) c) = 0 := by
        funext k
        rw [L_apply, algebraMap_eq, coeff_C, if_neg]
        · rfl
        intro h
        rcases k with i | a
        · have := DFunLike.congr_fun h (Sum.inl i)
          simp [expo] at this
        · have := DFunLike.congr_fun h (Sum.inr a.1.1)
          simp [expo] at this
          all_goals omega
      rw [this]
      exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [L_mul x y (hs ▸ hx') (hs ▸ hy')]
      exact add_mem (V.smul_mem _ hy) (V.smul_mem _ hx)
  have htop : V = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℂ (Fin p ⊕ {a : Fin r × Fin r // a.1 ≤ a.2})).span_eq,
      Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [Pi.basisFun_apply, ← L_gen k]
    exact key _ (hs.symm ▸ gen_mem k)
  have h1 : Module.finrank ℂ V ≤ (s.image L).card := finrank_span_finset_le_card _
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  exact h1.trans Finset.card_image_le

lemma card_pairs (r : ℕ) : Fintype.card {a : Fin r × Fin r // a.1 ≤ a.2} = r * (r + 1) / 2 := by
  have e : {a : Fin r × Fin r // a.1 ≤ a.2} ≃ Sym2 (Fin r) :=
    { toFun := fun a => s(a.1.1, a.1.2)
      invFun := fun z => ⟨(z.inf, z.sup), Sym2.inf_le_sup z⟩
      left_inv := fun ⟨(a, b), h⟩ => by
        simp only at h
        ext <;> simp [h]
      right_inv := fun z => by
        induction z using Sym2.inductionOn with
        | hf a b =>
          rcases le_total a b with h | h
          · simp [h]
          · simp [h, Sym2.eq_swap] }
  rw [Fintype.card_congr e, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

end OMA.S_mo_490569

theorem OMA.solution : type_of% @OMA.S_mo_490569.main := by
  intro p r
  classical
  have hcard : Fintype.card (Fin p ⊕ {a : Fin r × Fin r // a.1 ≤ a.2}) = p + r * (r + 1) / 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, OMA.S_mo_490569.card_pairs]
  constructor
  · refine ⟨Finset.univ.image (OMA.S_mo_490569.gen (p := p) (r := r)), ?_, ?_⟩
    · rw [Finset.card_image_of_injective, Finset.card_univ, hcard]
      intro a b h
      rw [OMA.S_mo_490569.gen_eq, OMA.S_mo_490569.gen_eq] at h
      exact OMA.S_mo_490569.expo_inj (MvPolynomial.monomial_left_injective one_ne_zero h)
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, OMA.S_mo_490569.adjoin_gen]
  · rintro N ⟨s, rfl, hs⟩
    rw [← hcard]
    exact OMA.S_mo_490569.lower s hs
