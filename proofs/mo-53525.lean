import OMAStatements.S_mo_53525

namespace OMA.P_mo_53525

open OMA.S_mo_53525 Topology MvPolynomial

variable {n : ℕ}

/-! ### Conjugation and classes -/

/-- g x g⁻¹ -/
def cj (g : G n) (x : Mat n) : Mat n := (g : Mat n) * x * ((g⁻¹ : G n) : Mat n)

lemma cj_mul (g h : G n) (x : Mat n) : cj (g * h) x = cj g (cj h x) := by
  simp only [cj, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

lemma cj_one (x : Mat n) : cj 1 x = x := by simp [cj]

lemma cj_inv (g : G n) (x : Mat n) : cj g⁻¹ (cj g x) = x := by rw [← cj_mul, inv_mul_cancel, cj_one]

lemma cj_inv' (g : G n) (x : Mat n) : cj g (cj g⁻¹ x) = x := by rw [← cj_mul, mul_inv_cancel, cj_one]

/-- Upper triangular matrices. -/
def upr (n : ℕ) : Submodule ℂ (Mat n) where
  carrier := {b | ∀ i j, j < i → b i j = 0}
  zero_mem' := fun i j _ => rfl
  add_mem' := fun ha hb i j h => by simp [ha i j h, hb i j h]
  smul_mem' := fun c x hx i j h => by simp [hx i j h]

lemma upr_one : ((1 : G n) : Mat n) ∈ upr n := fun i j h => by
  rw [Units.val_one, Matrix.one_apply_ne h.ne']

lemma upr_mul {a b : G n} (ha : (a : Mat n) ∈ upr n) (hb : (b : Mat n) ∈ upr n) : ((a * b : G n) : Mat n) ∈ upr n := by
  intro i j h
  rw [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge l i with hl | hl
  · rw [ha i l hl, zero_mul]
  · rw [hb l j (h.trans_le hl), mul_zero]

lemma upr_inv {a : G n} (ha : (a : Mat n) ∈ upr n) : ((a⁻¹ : G n) : Mat n) ∈ upr n := by
  have h : Matrix.BlockTriangular (a : Mat n) id := fun i j h => ha i j h
  letI := a.invertible
  have h2 := Matrix.blockTriangular_inv_of_blockTriangular h
  intro i j hij
  rw [Matrix.coe_units_inv]
  exact h2 hij

lemma cls_iff {g g' : G n} : (Quot.mk (sameClass n) g = Quot.mk _ g') ↔ sameClass n g g' := by
  constructor
  · intro h
    have h1 := Quot.eqvGen_exact h
    clear h
    induction h1 with
    | rel _ _ h => exact h
    | refl x => exact ⟨1, upr_one, (mul_one x).symm⟩
    | symm x y _ ih =>
      obtain ⟨b, hb, rfl⟩ := ih
      exact ⟨b⁻¹, upr_inv hb, by group⟩
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨b, hb, rfl⟩ := ih1
      obtain ⟨c, hc, rfl⟩ := ih2
      exact ⟨b * c, upr_mul hb hc, by group⟩
  · exact fun h => Quot.sound h

lemma cls_mul {g g' : G n} (h : G n) (e : Quot.mk (sameClass n) g = Quot.mk _ g') :
    Quot.mk (sameClass n) (h * g) = Quot.mk _ (h * g') := by
  obtain ⟨b, hb, rfl⟩ := cls_iff.1 e
  exact Quot.sound ⟨b, hb, by group⟩

/-! ### The saturation -/

variable {S : Set (Flag n × Mat n)}

lemma sat_act (h : G n) {g : G n} {x : Mat n} (hp : (Quot.mk _ g, x) ∈ saturation S) :
    (Quot.mk _ (h * g), cj h x) ∈ saturation S := by
  obtain ⟨h0, g0, x0, hs, e⟩ := hp
  have e1 : Quot.mk (sameClass n) g = Quot.mk _ (h0 * g0) := congrArg Prod.fst e
  have e2 : x = cj h0 x0 := congrArg Prod.snd e
  refine ⟨h * h0, g0, x0, hs, ?_⟩
  refine Prod.ext ?_ ?_
  · show Quot.mk (sameClass n) (h * g) = Quot.mk _ (h * h0 * g0)
    rw [mul_assoc]
    exact cls_mul h e1
  · show cj h x = cj (h * h0) x0
    rw [e2, cj_mul]

lemma sat_iff {g : G n} {x : Mat n} : (Quot.mk _ g, x) ∈ saturation S ↔ cj g⁻¹ x ∈ fibre (saturation S) := by
  constructor
  · intro h
    have := sat_act g⁻¹ h
    rwa [inv_mul_cancel] at this
  · intro h
    have := sat_act g (g := 1) h
    rwa [mul_one, cj_inv'] at this

lemma fib_act {b : G n} (hb : (b : Mat n) ∈ upr n) {x : Mat n} (hx : x ∈ fibre (saturation S)) :
    cj b x ∈ fibre (saturation S) := by
  have h := sat_act b (g := 1) hx
  have e : Quot.mk (sameClass n) (1 : G n) = Quot.mk _ (b * 1) := Quot.sound ⟨b, hb, by group⟩
  rw [← e] at h
  exact h

/-! ### Zariski topologies -/

lemma sub_eval {σ τ : Type} (s : σ → MvPolynomial τ ℂ) (v : τ → ℂ) (P : MvPolynomial σ ℂ) :
    eval v (aeval s P) = eval (fun i => eval v (s i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

/-- x ↦ (g, x) is continuous. -/
lemma slice_cont (g : G n) : Continuous[zarM n, zarGM n] (fun x => (g, x)) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨P, rfl⟩
  refine TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨aeval (fun p : Fin 3 × Fin n × Fin n =>
      (![C ((g : Mat n) p.2.1 p.2.2), C (((g⁻¹ : G n) : Mat n) p.2.1 p.2.2), X p.2] p.1 :
        MvPolynomial (Fin n × Fin n) ℂ)) P, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, sub_eval, reg]
  refine not_congr (Eq.congr_left ?_)
  congr 2
  funext p
  obtain ⟨a, i, j⟩ := p
  fin_cases a <;> simp

/-- (g, x) ↦ g x g⁻¹ or g⁻¹ x g is given by polynomials. -/
noncomputable def cjp (a b : Fin 3) (i j : Fin n) : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ :=
  ∑ l, (∑ k, X (a, i, k) * X (2, k, l)) * X (b, l, j)

lemma cjp_eval (g : G n) (x : Mat n) (i j : Fin n) :
    eval (fun p => (![(g : Mat n), ((g⁻¹ : G n) : Mat n), x] p.1) p.2.1 p.2.2) (cjp 0 1 i j) = cj g x i j ∧
    eval (fun p => (![(g : Mat n), ((g⁻¹ : G n) : Mat n), x] p.1) p.2.1 p.2.2) (cjp 1 0 i j) = cj g⁻¹ x i j := by
  constructor <;> simp [cjp, cj, Matrix.mul_apply, map_sum]

lemma cj_cont : Continuous[zarGM n, zarM n] (fun p => cj p.1 p.2) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨P, rfl⟩
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨aeval (fun p => cjp 0 1 p.1 p.2) P, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, reg, sub_eval, (cjp_eval _ _ _ _).1]

lemma cji_cont : Continuous[zarGM n, zarM n] (fun p => cj p.1⁻¹ p.2) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨P, rfl⟩
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨aeval (fun p => cjp 1 0 p.1 p.2) P, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, reg, sub_eval, (cjp_eval _ _ _ _).2]

lemma shear_cont : Continuous[zarGM n, zarGM n] (fun p => (p.1, cj p.1 p.2)) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨P, rfl⟩
  refine TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨aeval (fun p : Fin 3 × Fin n × Fin n =>
      (![X (0, p.2), X (1, p.2), cjp 0 1 p.2.1 p.2.2] p.1 : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ)) P, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, reg, sub_eval]
  refine not_congr (Eq.congr_left ?_)
  congr 2
  funext p
  obtain ⟨a, i, j⟩ := p
  fin_cases a
  · simp
  · simp
  · exact ((cjp_eval x.1 x.2 i j).1).symm

lemma nb {u : Set (G n × Mat n)} (hu : IsOpen[zarGM n] u) {p : G n × Mat n} (hp : p ∈ u) :
    ∃ P, reg P p.1 p.2 ≠ 0 ∧ ∀ q : G n × Mat n, reg P q.1 q.2 ≠ 0 → q ∈ u := by
  have hu' : TopologicalSpace.GenerateOpen _ u := hu
  clear hu
  induction hu' with
  | basic s hs =>
    obtain ⟨P, rfl⟩ := hs
    exact ⟨P, hp, fun _ h => h⟩
  | univ => exact ⟨1, by simp [reg], fun _ _ => trivial⟩
  | inter s t _ _ h1 h2 =>
    obtain ⟨P, hP, hP'⟩ := h1 hp.1
    obtain ⟨Q, hQ, hQ'⟩ := h2 hp.2
    have hm : ∀ g x, reg (P * Q) g x = reg P g x * reg Q g x := fun g x => map_mul _ _ _
    refine ⟨P * Q, by rw [hm]; exact mul_ne_zero hP hQ, fun q hq => ?_⟩
    rw [hm] at hq
    exact ⟨hP' q (left_ne_zero_of_mul hq), hQ' q (right_ne_zero_of_mul hq)⟩
  | sUnion T _ ih =>
    obtain ⟨s, hs, hps⟩ := hp
    obtain ⟨P, hP, hP'⟩ := ih s hs hps
    exact ⟨P, hP, fun q hq => ⟨s, hs, hP' q hq⟩⟩

/-- The invertible matrices in a linear space of matrices are irreducible. -/
lemma irr (E : Submodule ℂ (Mat n)) {u v : Set (G n × Mat n)} (hu : IsOpen[zarGM n] u) (hv : IsOpen[zarGM n] v)
    {x y : Mat n} {g0 g1 : G n} (h0 : (g0 : Mat n) ∈ E) (h1 : (g1 : Mat n) ∈ E) (hxu : (g0, x) ∈ u) (hyv : (g1, y) ∈ v) :
    ∃ g : G n, (g : Mat n) ∈ E ∧ (g, x) ∈ u ∧ (g, y) ∈ v := by
  obtain ⟨P, hP, hP'⟩ := nb hu hxu
  obtain ⟨Q, hQ, hQ'⟩ := nb hv hyv
  let N : Matrix (Fin n) (Fin n) (Polynomial ℂ) := fun i j =>
    Polynomial.C ((g0 : Mat n) i j) + Polynomial.X * Polynomial.C ((g1 : Mat n) i j - (g0 : Mat n) i j)
  let γ : ℂ → Mat n := fun t => (Polynomial.evalRingHom t).mapMatrix N
  have hγ : ∀ t, γ t = (g0 : Mat n) + t • ((g1 : Mat n) - (g0 : Mat n)) := by
    intro t; ext i j
    show Polynomial.eval t (Polynomial.C ((g0 : Mat n) i j) + Polynomial.X * Polynomial.C ((g1 : Mat n) i j - (g0 : Mat n) i j)) = _
    simp
  have hγ0 : γ 0 = g0 := by rw [hγ]; simp
  have hγ1 : γ 1 = g1 := by rw [hγ]; simp
  have hdet : ∀ t, (γ t).det = N.det.eval t := fun t => (RingHom.map_det (Polynomial.evalRingHom t) N).symm
  have hadj : ∀ t i j, (γ t).adjugate i j = (N.adjugate i j).eval t := by
    intro t i j
    have := RingHom.map_adjugate (Polynomial.evalRingHom t) N
    exact (congrFun (congrFun this i) j).symm
  let Ω : Set ℂ := {t | N.det.eval t ≠ 0}
  have hΩ0 : (0 : ℂ) ∈ Ω := by
    show N.det.eval 0 ≠ 0
    rw [← hdet, hγ0]
    exact (Matrix.isUnit_iff_isUnit_det _).1 g0.isUnit |>.ne_zero
  have hΩ1 : (1 : ℂ) ∈ Ω := by
    show N.det.eval 1 ≠ 0
    rw [← hdet, hγ1]
    exact (Matrix.isUnit_iff_isUnit_det _).1 g1.isUnit |>.ne_zero
  have hNd : N.det ≠ 0 := fun h => hΩ0 (by rw [h, Polynomial.eval_zero])
  have hfin : (Ωᶜ).Finite := by
    refine (Polynomial.finite_setOfPred_isRoot hNd).subset fun t ht => ?_
    exact not_not.1 ht
  have hΩo : IsOpen Ω := by rw [← compl_compl Ω]; exact hfin.isClosed.isOpen_compl
  have hΩc : IsPreconnected Ω := by
    have := (hfin.countable.isPathConnected_compl_of_one_lt_rank (E := ℂ)
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
    rwa [compl_compl] at this
  let F : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ → Mat n → ℂ → ℂ := fun P x t =>
    eval (fun p => (![γ t, (γ t)⁻¹, x] p.1) p.2.1 p.2.2) P
  have hF : ∀ P x, AnalyticOnNhd ℂ (F P x) Ω := by
    intro P x
    refine DifferentiableOn.analyticOnNhd ?_ hΩo
    induction P using MvPolynomial.induction_on with
    | C a => simp only [F, eval_C]; exact differentiableOn_const _
    | add p q hp hq => simp only [F, map_add]; exact hp.add hq
    | mul_X p i hp =>
      simp only [F, map_mul, eval_X]
      refine hp.mul ?_
      obtain ⟨a, i, j⟩ := i
      fin_cases a
      · show DifferentiableOn ℂ (fun t => (N i j).eval t) Ω
        exact (N i j).differentiable.differentiableOn
      · show DifferentiableOn ℂ (fun t => (γ t)⁻¹ i j) Ω
        have : (fun t => (γ t)⁻¹ i j) = fun t => (N.det.eval t)⁻¹ * (N.adjugate i j).eval t := by
          funext t
          rw [Matrix.inv_def, Matrix.smul_apply, hadj, hdet, Ring.inverse_eq_inv', smul_eq_mul]
        rw [this]
        exact (N.det.differentiable.differentiableOn.inv fun t ht => ht).mul
          (N.adjugate i j).differentiable.differentiableOn
      · show DifferentiableOn ℂ (fun _ => x i j) Ω
        exact differentiableOn_const _
  have hreg : ∀ P x t (g : G n), (g : Mat n) = γ t → F P x t = reg P g x := by
    intro P x t g hg
    simp only [F, reg, ← hg, Matrix.coe_units_inv]
  by_contra hcon
  have hmul : ∀ t ∈ Ω, F P x t * F Q y t = 0 := by
    intro t ht
    by_contra hne
    have hd : (γ t).det ≠ 0 := by rw [hdet]; exact ht
    let g : G n := Matrix.GeneralLinearGroup.mkOfDetNeZero (γ t) hd
    have hg : (g : Mat n) = γ t := rfl
    refine hcon ⟨g, ?_, hP' (g, x) ?_, hQ' (g, y) ?_⟩
    · rw [hg, hγ]
      exact E.add_mem h0 (E.smul_mem _ (E.sub_mem h1 h0))
    · rw [← hreg P x t g hg]; exact left_ne_zero_of_mul hne
    · rw [← hreg Q y t g hg]; exact right_ne_zero_of_mul hne
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (hF P x) (hF Q y) hmul hΩc with h | h
  · exact hP (by rw [← hreg P x 0 g0 hγ0.symm]; exact h 0 hΩ0)
  · exact hQ (by rw [← hreg Q y 1 g1 hγ1.symm]; exact h 1 hΩ1)

/-! ### The theorem -/

lemma mk_cont : Continuous[zarGM n, zarFM n] (fun p : G n × Mat n => ((Quot.mk _ p.1 : Flag n), p.2)) :=
  continuous_coinduced_rng

lemma irr_iff (S : Set (Flag n × Mat n)) :
    @IsIrreducible _ (zarFM n) (saturation S) ↔ @IsIrreducible _ (zarM n) (fibre (saturation S)) := by
  constructor
  · rintro ⟨⟨⟨c, x⟩, hx⟩, hI⟩
    induction c using Quot.ind with
    | mk g =>
    refine ⟨⟨_, sat_iff.1 hx⟩, ?_⟩
    intro W1 W2 hW1 hW2 hy1 hy2
    obtain ⟨y1, hy1, hyW1⟩ := hy1
    obtain ⟨y2, hy2, hyW2⟩ := hy2
    -- the open set of the points whose conjugates by B meet W
    let U : Set (Mat n) → Set (Flag n × Mat n) := fun W =>
      {p | ∃ g : G n, Quot.mk _ g = p.1 ∧ ∃ b : G n, (b : Mat n) ∈ upr n ∧ cj b (cj g⁻¹ p.2) ∈ W}
    have hU : ∀ W, IsOpen[zarM n] W → IsOpen[zarFM n] (U W) := by
      intro W hW
      refine isOpen_coinduced.2 ?_
      have : (fun p : G n × Mat n => ((Quot.mk _ p.1 : Flag n), p.2)) ⁻¹' (U W) =
          ⋃ b : {b : G n // (b : Mat n) ∈ upr n}, (fun p : G n × Mat n => cj p.1⁻¹ p.2) ⁻¹'
            ((fun x => (b.1, x)) ⁻¹' ((fun p : G n × Mat n => cj p.1 p.2) ⁻¹' W)) := by
        ext ⟨g, x⟩
        simp only [Set.mem_preimage, Set.mem_iUnion]
        constructor
        · rintro ⟨g', hg', b, hb, h⟩
          obtain ⟨c, hc, hc'⟩ := cls_iff.1 hg'
          have hc' : g = g' * c := hc'
          refine ⟨⟨b * c, upr_mul hb hc⟩, ?_⟩
          have e : cj (b * c) (cj g⁻¹ x) = cj b (cj g'⁻¹ x) := by
            rw [← cj_mul, ← cj_mul, hc']
            congr 1
            group
          show cj (b * c) (cj g⁻¹ x) ∈ W
          rw [e]; exact h
        · rintro ⟨⟨b, hb⟩, h⟩
          exact ⟨g, rfl, b, hb, h⟩
      rw [this]
      exact @isOpen_iUnion _ _ (zarGM n) _ fun b =>
        continuous_def.1 cji_cont _ (continuous_def.1 (slice_cont b.1) _ (continuous_def.1 cj_cont _ hW))
    have hmem : ∀ W y, y ∈ W → ((Quot.mk _ 1 : Flag n), y) ∈ U W := by
      intro W y hy
      refine ⟨1, rfl, 1, upr_one, ?_⟩
      simpa [cj_one] using hy
    obtain ⟨⟨c, z⟩, hz, ⟨g1, hg1, b1, hb1, h1⟩, ⟨g2, hg2, b2, hb2, h2⟩⟩ :=
      hI (U W1) (U W2) (hU W1 hW1) (hU W2 hW2) ⟨_, hy1, hmem W1 y1 hyW1⟩ ⟨_, hy2, hmem W2 y2 hyW2⟩
    simp only at hg1 hg2 h1 h2
    subst hg1
    obtain ⟨c, hc, hc'⟩ := cls_iff.1 hg2
    -- both conjugates are conjugates of one point of the fibre
    have e : cj b2 (cj g2⁻¹ z) = cj (b2 * c) (cj g1⁻¹ z) := by
      rw [← cj_mul, ← cj_mul, hc']
      congr 1
      group
    rw [e] at h2
    have hw := sat_iff.1 hz
    obtain ⟨b, hb, hbu, hbv⟩ := irr (upr n) (continuous_def.1 cj_cont _ hW1) (continuous_def.1 cj_cont _ hW2)
      (x := cj g1⁻¹ z) (y := cj g1⁻¹ z) hb1 (upr_mul hb2 hc) h1 h2
    exact ⟨cj b (cj g1⁻¹ z), fib_act hb hw, hbu, hbv⟩
  · rintro ⟨⟨x, hx⟩, hI⟩
    refine ⟨⟨_, hx⟩, ?_⟩
    intro W1 W2 hW1 hW2 hy1 hy2
    obtain ⟨⟨c1, y1⟩, hy1, hyW1⟩ := hy1
    obtain ⟨⟨c2, y2⟩, hy2, hyW2⟩ := hy2
    induction c1 using Quot.ind with
    | mk g1 =>
    induction c2 using Quot.ind with
    | mk g2 =>
    let R : Set (Flag n × Mat n) → Set (G n × Mat n) := fun W =>
      (fun p => (p.1, cj p.1 p.2)) ⁻¹' ((fun p : G n × Mat n => ((Quot.mk _ p.1 : Flag n), p.2)) ⁻¹' W)
    have hR : ∀ W, IsOpen[zarFM n] W → IsOpen[zarGM n] (R W) := fun W hW =>
      continuous_def.1 shear_cont _ (continuous_def.1 mk_cont _ hW)
    have h1 : cj g1⁻¹ y1 ∈ (fun x => (g1, x)) ⁻¹' (R W1) := by
      show ((Quot.mk _ g1 : Flag n), cj g1 (cj g1⁻¹ y1)) ∈ W1
      rw [cj_inv']; exact hyW1
    have h2 : cj g2⁻¹ y2 ∈ (fun x => (g2, x)) ⁻¹' (R W2) := by
      show ((Quot.mk _ g2 : Flag n), cj g2 (cj g2⁻¹ y2)) ∈ W2
      rw [cj_inv']; exact hyW2
    obtain ⟨z, hz, hz1, hz2⟩ := hI _ _ (continuous_def.1 (slice_cont g1) _ (hR W1 hW1))
      (continuous_def.1 (slice_cont g2) _ (hR W2 hW2)) ⟨_, sat_iff.1 hy1, h1⟩ ⟨_, sat_iff.1 hy2, h2⟩
    obtain ⟨g, -, hg1, hg2⟩ := irr ⊤ (hR W1 hW1) (hR W2 hW2) (x := z) (y := z) trivial trivial hz1 hz2
    exact ⟨((Quot.mk _ g : Flag n), cj g z), sat_iff.2 (by rw [cj_inv]; exact hz), hg1, hg2⟩

lemma closed_iff (S : Set (Flag n × Mat n)) :
    @IsClosed _ (zarFM n) (saturation S) ↔ @IsClosed _ (zarM n) (fibre (saturation S)) := by
  have e : (fun p : G n × Mat n => ((Quot.mk _ p.1 : Flag n), p.2)) ⁻¹' (saturation S) =
      (fun p : G n × Mat n => cj p.1⁻¹ p.2) ⁻¹' (fibre (saturation S)) := by
    ext p
    exact sat_iff
  have h1 : @IsClosed _ (zarFM n) (saturation S) ↔ @IsClosed _ (zarGM n)
      ((fun p : G n × Mat n => ((Quot.mk _ p.1 : Flag n), p.2)) ⁻¹' (saturation S)) := isClosed_coinduced
  rw [h1]
  constructor
  · intro h
    exact (@continuous_iff_isClosed _ _ (zarM n) (zarGM n) _).1 (slice_cont (1 : G n)) _ h
  · intro h
    rw [e]
    exact (@continuous_iff_isClosed _ _ (zarGM n) (zarM n) _).1 cji_cont _ h

theorem main : type_of% @OMA.S_mo_53525.main := fun n S => ⟨irr_iff S, closed_iff S⟩

end OMA.P_mo_53525

theorem OMA.solution : type_of% @OMA.S_mo_53525.main := by
  exact OMA.P_mo_53525.main
