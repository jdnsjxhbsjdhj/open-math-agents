import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1.H2`:
random orientation concentration on an undirected graph `G`.
Orient each edge of `G` independently and uniformly at random over `E → Bool`.
For every vertex `u` and test set `L i`, the incident edges `{s(u, v) | v ∈ N_G(u) ∩ L i}`
are pairwise distinct; for every ordered pair `x ≠ y`, the 2-path edge pairs
`{s(x, z), s(z, y)}` for `z ∈ N_G(x) ∩ N_G(y)` are pairwise disjoint.
Hoeffding's MGF lemma (`(1 - p) e^{-p s} + p e^{(1 - p) s} ≤ e^{s^2 / 8}`) plus a
union bound yields an orientation satisfying all degree and 2-path estimates strictly.
-/

namespace OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H2

open Finset SimpleGraph Real
open scoped Classical

lemma hoeffding_mgf (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    (1 - p) * exp (-p * s) + p * exp ((1 - p) * s) ≤ exp (s ^ 2 / 8) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · simp only [sub_zero, one_mul, neg_zero, zero_mul, exp_zero, add_zero]
    exact Real.one_le_exp (by positivity)
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · simp only [sub_self, zero_mul, one_mul, exp_zero, zero_add]
    exact Real.one_le_exp (by positivity)
  let g : ℝ → ℝ := fun x => (1 - p) * exp (-p * x) + p * exp ((1 - p) * x)
  have hg_pos : ∀ x, 0 < g x := fun x => by
    dsimp only [g]
    positivity
  let q : ℝ → ℝ := fun x => p * exp ((1 - p) * x) / g x
  have hq0 : ∀ x, 0 ≤ q x := fun x => by
    dsimp only [q]
    have := hg_pos x
    positivity
  have hq1 : ∀ x, q x ≤ 1 := fun x => by
    dsimp only [q]
    rw [div_le_one (hg_pos x)]
    dsimp only [g]
    have hnonneg : 0 ≤ (1 - p) * exp (-p * x) := by positivity
    linarith
  have hg_deriv : ∀ x, HasDerivAt g (g x * (q x - p)) x := by
    intro x
    have h1 : HasDerivAt (fun t => -p * t) (-p) x := by
      simpa using (hasDerivAt_id x).const_mul (-p)
    have h2 : HasDerivAt (fun t => (1 - p) * t) (1 - p) x := by
      simpa using (hasDerivAt_id x).const_mul (1 - p)
    have h3 : HasDerivAt (fun t => (1 - p) * exp (-p * t)) ((1 - p) * (exp (-p * x) * (-p))) x :=
      (h1.exp).const_mul (1 - p)
    have h4 : HasDerivAt (fun t => p * exp ((1 - p) * t)) (p * (exp ((1 - p) * x) * (1 - p))) x :=
      (h2.exp).const_mul p
    have hsum : HasDerivAt g
        ((1 - p) * (exp (-p * x) * (-p)) + p * (exp ((1 - p) * x) * (1 - p))) x := h3.add h4
    have heq : (1 - p) * (exp (-p * x) * (-p)) + p * (exp ((1 - p) * x) * (1 - p)) =
        g x * (q x - p) := by
      have hne : g x ≠ 0 := (hg_pos x).ne'
      dsimp only [q]
      field_simp [hne]
      dsimp only [g]
      ring
    rwa [heq] at hsum
  have hlog_deriv : ∀ x, HasDerivAt (fun t => Real.log (g t)) (q x - p) x := by
    intro x
    have hne : g x ≠ 0 := (hg_pos x).ne'
    have h := (hg_deriv x).log hne
    have heq : g x * (q x - p) / g x = q x - p := mul_div_cancel_left₀ (q x - p) hne
    rwa [heq] at h
  have hq_deriv : ∀ x, HasDerivAt q (q x * (1 - q x)) x := by
    intro x
    have hne : g x ≠ 0 := (hg_pos x).ne'
    have hnum : HasDerivAt (fun t => p * exp ((1 - p) * t))
        (p * (exp ((1 - p) * x) * (1 - p))) x := by
      have h2 : HasDerivAt (fun t => (1 - p) * t) (1 - p) x := by
        simpa using (hasDerivAt_id x).const_mul (1 - p)
      exact (h2.exp).const_mul p
    have hdiv := hnum.div (hg_deriv x) hne
    have heq : (p * (exp ((1 - p) * x) * (1 - p)) * g x -
        p * exp ((1 - p) * x) * (g x * (q x - p))) / g x ^ 2 = q x * (1 - q x) := by
      have hqg : g x * q x = p * exp ((1 - p) * x) := mul_div_cancel₀ _ hne
      have hsqne : g x ^ 2 ≠ 0 := pow_ne_zero 2 hne
      rw [div_eq_iff hsqne]
      calc
        p * (exp ((1 - p) * x) * (1 - p)) * g x -
            p * exp ((1 - p) * x) * (g x * (q x - p))
            = (g x * q x) * (1 - p) * g x - (g x * q x) * (g x * (q x - p)) := by
              have h1 : p * (exp ((1 - p) * x) * (1 - p)) = (p * exp ((1 - p) * x)) * (1 - p) := by ring
              rw [h1, ← hqg]
        _ = q x * (1 - q x) * g x ^ 2 := by ring
    rwa [heq] at hdiv
  let f : ℝ → ℝ := fun x => x ^ 2 / 8 - Real.log (g x)
  let f' : ℝ → ℝ := fun x => x / 4 - (q x - p)
  have hf_deriv : ∀ x, HasDerivAt f (f' x) x := by
    intro x
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (x / 4) x := by
      have h := (hasDerivAt_pow 2 x).div_const 8
      have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 8 = x / 4 := by
        norm_num
        ring
      rwa [heq] at h
    exact hsq.sub (hlog_deriv x)
  have hf'_deriv : ∀ x, HasDerivAt f' (1 / 4 - q x * (1 - q x)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    have hsub : HasDerivAt (fun t => q t - p) (q x * (1 - q x)) x :=
      (hq_deriv x).sub_const p
    exact hlin.sub hsub
  have hf'_mono : Monotone f' := by
    refine monotone_of_deriv_nonneg (fun x => (hf'_deriv x).differentiableAt) (fun x => ?_)
    rw [(hf'_deriv x).deriv]
    have h0 := hq0 x
    have h1 := hq1 x
    nlinarith [sq_nonneg (q x - 1 / 2)]
  have hf'_zero : f' 0 = 0 := by
    simp only [f', q, g, zero_div, mul_zero, exp_zero, mul_one]
    have h1 : (1 - p) + p = 1 := by ring
    rw [h1, div_one]
    ring
  have hf_zero : f 0 = 0 := by
    simp only [f, g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      mul_zero, exp_zero, mul_one]
    have h1 : (1 - p) + p = 1 := by ring
    rw [h1, Real.log_one, sub_self]
  have hf_nonneg : 0 ≤ f s := by
    rcases le_total 0 s with hs | hs
    · have hmono : MonotoneOn f (Set.Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hf_deriv x).hasDerivWithinAt)
          (fun x hx => by
            rw [interior_Ici] at hx
            rw [← hf'_zero]
            exact hf'_mono (le_of_lt hx))
      simpa [hf_zero] using hmono (Set.mem_Ici.mpr le_rfl) hs hs
    · have hanti : AntitoneOn f (Set.Iic 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
          (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hf_deriv x).hasDerivWithinAt)
          (fun x hx => by
            rw [interior_Iic] at hx
            rw [← hf'_zero]
            exact hf'_mono (le_of_lt hx))
      simpa [hf_zero] using hanti hs (Set.mem_Iic.mpr le_rfl) hs
  have hlog_le : Real.log (g s) ≤ s ^ 2 / 8 := by
    dsimp only [f] at hf_nonneg
    linarith
  calc
    g s = exp (Real.log (g s)) := (Real.exp_log (hg_pos s)).symm
    _ ≤ exp (s ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le

noncomputable def avg {E : Type*} [Fintype E] [DecidableEq E] (h : (E → Bool) → ℝ) : ℝ :=
  (∑ ω : E → Bool, h ω) / (Fintype.card (E → Bool) : ℝ)

lemma card_fun_bool_pos (E : Type*) [Fintype E] [DecidableEq E] :
    (0 : ℝ) < (Fintype.card (E → Bool) : ℝ) := by
  have : 0 < Fintype.card (E → Bool) := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  exact_mod_cast this

lemma avg_const {E : Type*} [Fintype E] [DecidableEq E] (c : ℝ) : avg (E := E) (fun _ => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ c (card_fun_bool_pos E).ne']

lemma avg_mul_of_disjoint_supp {E : Type*} [Fintype E] [DecidableEq E]
    (A : Finset E) (g₁ g₂ : (E → Bool) → ℝ)
    (h1 : ∀ ω₁ ω₂ : E → Bool, (∀ e ∈ A, ω₁ e = ω₂ e) → g₁ ω₁ = g₁ ω₂)
    (h2 : ∀ ω₁ ω₂ : E → Bool, (∀ e : E, e ∉ A → ω₁ e = ω₂ e) → g₂ ω₁ = g₂ ω₂) :
    avg (fun ω => g₁ ω * g₂ ω) = avg g₁ * avg g₂ := by
  let Ω₁ := {x : E // x ∈ A} → Bool
  let Ω₂ := {x : E // x ∉ A} → Bool
  let e : (E → Bool) ≃ Ω₁ × Ω₂ :=
    { toFun := fun ω => (fun x => ω x.1, fun x => ω x.1)
      invFun := fun p x => if hx : x ∈ A then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
      left_inv := fun ω => by funext x; by_cases hx : x ∈ A <;> simp [hx]
      right_inv := fun p => by
        ext ⟨x, hx⟩
        · simp [hx]
        · simp [hx] }
  let G₁ : Ω₁ → ℝ := fun ω₁ => g₁ (e.symm (ω₁, fun _ => false))
  let G₂ : Ω₂ → ℝ := fun ω₂ => g₂ (e.symm (fun _ => false, ω₂))
  have hg1 : ∀ p : Ω₁ × Ω₂, g₁ (e.symm p) = G₁ p.1 := fun p =>
    h1 _ _ (fun x hx => by simp [e, hx])
  have hg2 : ∀ p : Ω₁ × Ω₂, g₂ (e.symm p) = G₂ p.2 := fun p =>
    h2 _ _ (fun x hx => by simp [e, hx])
  have hsum12 : (∑ ω : E → Bool, g₁ ω * g₂ ω) = (∑ ω₁ : Ω₁, G₁ ω₁) * (∑ ω₂ : Ω₂, G₂ ω₂) := by
    rw [← e.symm.sum_comp]
    simp_rw [hg1, hg2]
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  have hsum1 : (∑ ω : E → Bool, g₁ ω) = (∑ ω₁ : Ω₁, G₁ ω₁) * (Fintype.card Ω₂ : ℝ) := by
    rw [← e.symm.sum_comp]
    simp_rw [hg1]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, mul_comm]
  have hsum2 : (∑ ω : E → Bool, g₂ ω) = (Fintype.card Ω₁ : ℝ) * (∑ ω₂ : Ω₂, G₂ ω₂) := by
    rw [← e.symm.sum_comp]
    simp_rw [hg2]
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card (E → Bool) : ℝ) = (Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ) := by
    have hc : Fintype.card (E → Bool) = Fintype.card Ω₁ * Fintype.card Ω₂ := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    exact_mod_cast hc
  have hpos1 : (Fintype.card Ω₁ : ℝ) ≠ 0 := (card_fun_bool_pos {x : E // x ∈ A}).ne'
  have hpos2 : (Fintype.card Ω₂ : ℝ) ≠ 0 := (card_fun_bool_pos {x : E // x ∉ A}).ne'
  unfold avg
  rw [hsum12, hsum1, hsum2, hcard]
  field_simp [hpos1, hpos2]

lemma avg_prod_of_disjoint_supp {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (S : Finset ι) (supp : ι → Finset E) (f : ι → (E → Bool) → ℝ)
    (hdisj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → Disjoint (supp j₁) (supp j₂))
    (hdep : ∀ j ∈ S, ∀ ω₁ ω₂ : E → Bool, (∀ e ∈ supp j, ω₁ e = ω₂ e) → f j ω₁ = f j ω₂) :
    avg (fun ω => ∏ j ∈ S, f j ω) = ∏ j ∈ S, avg (f j) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [avg_const]
  | @insert a S ha ih =>
    have hdisj' : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → Disjoint (supp j₁) (supp j₂) :=
      fun j₁ h1 j₂ h2 hne => hdisj j₁ (mem_insert_of_mem h1) j₂ (mem_insert_of_mem h2) hne
    have hdep' : ∀ j ∈ S, ∀ ω₁ ω₂ : E → Bool, (∀ e ∈ supp j, ω₁ e = ω₂ e) → f j ω₁ = f j ω₂ :=
      fun j hj => hdep j (mem_insert_of_mem hj)
    have hmul : avg (fun ω => ∏ j ∈ insert a S, f j ω) =
        avg (f a) * avg (fun ω => ∏ j ∈ S, f j ω) := by
      simp_rw [Finset.prod_insert ha]
      apply avg_mul_of_disjoint_supp (supp a) (f a) (fun ω => ∏ j ∈ S, f j ω)
      · exact hdep a (mem_insert_self a S)
      · intro ω₁ ω₂ heq
        apply Finset.prod_congr rfl
        intro j hj
        apply hdep' j hj
        intro e he
        have hnot : e ∉ supp a := by
          have hd := hdisj a (mem_insert_self a S) j (mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
          exact Finset.disjoint_right.mp hd he
        exact heq e hnot
    rw [hmul, ih hdisj' hdep', Finset.prod_insert ha]

lemma avg_single_coord {E : Type*} [Fintype E] [DecidableEq E]
    (e₀ : E) (φ : Bool → ℝ) :
    avg (fun ω : E → Bool => φ (ω e₀)) = (φ true + φ false) / 2 := by
  let Ω' := {x : E // x ≠ e₀} → Bool
  let eqv : (E → Bool) ≃ Bool × Ω' :=
    { toFun := fun ω => (ω e₀, fun x => ω x.1)
      invFun := fun p x => if hx : x = e₀ then p.1 else p.2 ⟨x, hx⟩
      left_inv := fun ω => by funext x; by_cases hx : x = e₀ <;> simp [hx]
      right_inv := fun p => by
        ext
        · simp
        · rename_i x
          simp [x.2] }
  have hsum : (∑ ω : E → Bool, φ (ω e₀)) = (φ true + φ false) * (Fintype.card Ω' : ℝ) := by
    rw [← eqv.symm.sum_comp]
    have hev : ∀ p : Bool × Ω', φ (eqv.symm p e₀) = φ p.1 := fun p => by simp [eqv]
    simp_rw [hev]
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, nsmul_eq_mul, add_mul]
    ring
  have hcard : (Fintype.card (E → Bool) : ℝ) = 2 * (Fintype.card Ω' : ℝ) := by
    have hc : Fintype.card (E → Bool) = 2 * Fintype.card Ω' := by
      rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_bool]
    exact_mod_cast hc
  have hpos : (Fintype.card Ω' : ℝ) ≠ 0 := (card_fun_bool_pos {x : E // x ≠ e₀}).ne'
  unfold avg
  rw [hsum, hcard]
  field_simp [hpos]

lemma avg_two_coords {E : Type*} [Fintype E] [DecidableEq E]
    (e₁ e₂ : E) (hne : e₁ ≠ e₂) (φ : Bool → Bool → ℝ) :
    avg (fun ω : E → Bool => φ (ω e₁) (ω e₂)) =
      (φ true true + φ true false + φ false true + φ false false) / 4 := by
  let Ω' := {x : E // x ≠ e₁ ∧ x ≠ e₂} → Bool
  let eqv : (E → Bool) ≃ (Bool × Bool) × Ω' :=
    { toFun := fun ω => ((ω e₁, ω e₂), fun x => ω x.1)
      invFun := fun p x =>
        if hx1 : x = e₁ then p.1.1 else if hx2 : x = e₂ then p.1.2 else p.2 ⟨x, hx1, hx2⟩
      left_inv := fun ω => by
        funext x
        by_cases hx1 : x = e₁
        · simp [hx1]
        · by_cases hx2 : x = e₂
          · dsimp only
            rw [dif_neg hx1, dif_pos hx2, hx2]
          · simp [hx1, hx2]
      right_inv := fun p => by
        rcases p with ⟨⟨b₁, b₂⟩, g⟩
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · simp
        · simp [hne.symm]
        · funext ⟨x, hx1, hx2⟩
          simp [hx1, hx2] }
  have hsum : (∑ ω : E → Bool, φ (ω e₁) (ω e₂)) =
      (φ true true + φ true false + φ false true + φ false false) * (Fintype.card Ω' : ℝ) := by
    rw [← eqv.symm.sum_comp]
    have hev : ∀ p : (Bool × Bool) × Ω', φ (eqv.symm p e₁) (eqv.symm p e₂) = φ p.1.1 p.1.2 := by
      intro p
      simp [eqv, hne.symm]
    simp_rw [hev]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard : (Fintype.card (E → Bool) : ℝ) = 4 * (Fintype.card Ω' : ℝ) := by
    have hc : Fintype.card (E → Bool) = 4 * Fintype.card Ω' := by
      rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
    exact_mod_cast hc
  have hpos : (Fintype.card Ω' : ℝ) ≠ 0 := (card_fun_bool_pos {x : E // x ≠ e₁ ∧ x ≠ e₂}).ne'
  unfold avg
  rw [hsum, hcard]
  field_simp [hpos]

lemma markov_exp_bound {E : Type*} [Fintype E] [DecidableEq E]
    (X : (E → Bool) → ℝ) (t lam B : ℝ) (hlam : 0 ≤ lam)
    (hmgf : avg (fun ω => exp (lam * X ω)) ≤ B) :
    ((univ.filter (fun ω : E → Bool => t ≤ X ω)).card : ℝ) / (Fintype.card (E → Bool) : ℝ) ≤
      exp (-lam * t) * B := by
  let bad := univ.filter (fun ω : E → Bool => t ≤ X ω)
  have hpos := card_fun_bool_pos E
  have hle1 : exp (lam * t) * (bad.card : ℝ) ≤ ∑ ω ∈ bad, exp (lam * X ω) := by
    calc
      exp (lam * t) * (bad.card : ℝ) = ∑ _ω ∈ bad, exp (lam * t) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ω ∈ bad, exp (lam * X ω) := by
        apply Finset.sum_le_sum
        intro ω hω
        have ht : t ≤ X ω := (mem_filter.mp hω).2
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hlam)
  have hle2 : ∑ ω ∈ bad, exp (lam * X ω) ≤ ∑ ω : E → Bool, exp (lam * X ω) :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
  have hle3 : exp (lam * t) * ((bad.card : ℝ) / (Fintype.card (E → Bool) : ℝ)) ≤ B := by
    rw [← mul_div_assoc]
    have hdiv : (exp (lam * t) * (bad.card : ℝ)) / (Fintype.card (E → Bool) : ℝ) ≤
        avg (fun ω => exp (lam * X ω)) :=
      div_le_div_of_nonneg_right (hle1.trans hle2) hpos.le
    exact hdiv.trans hmgf
  have hmul := mul_le_mul_of_nonneg_left hle3 (Real.exp_pos (-lam * t)).le
  have hcancel : exp (-lam * t) * (exp (lam * t) * ((bad.card : ℝ) / (Fintype.card (E → Bool) : ℝ))) =
      (bad.card : ℝ) / (Fintype.card (E → Bool) : ℝ) := by
    rw [← mul_assoc, ← Real.exp_add]
    have hz : -lam * t + lam * t = 0 := by ring
    rw [hz, Real.exp_zero, one_mul]
  rwa [hcancel] at hmul

lemma two_sided_hoeffding {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (S : Finset ι) (supp : ι → Finset E) (f : ι → (E → Bool) → ℝ)
    (m : ℕ) (hm : 0 < m) (hcard : S.card ≤ m) (t : ℝ) (ht : 0 ≤ t)
    (hdisj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → Disjoint (supp j₁) (supp j₂))
    (hdep : ∀ j ∈ S, ∀ ω₁ ω₂ : E → Bool, (∀ e ∈ supp j, ω₁ e = ω₂ e) → f j ω₁ = f j ω₂)
    (hmgf : ∀ j ∈ S, ∀ s : ℝ, avg (fun ω => exp (s * f j ω)) ≤ exp (s ^ 2 / 8)) :
    ((univ.filter (fun ω : E → Bool => t ≤ |∑ j ∈ S, f j ω|)).card : ℝ) /
      (Fintype.card (E → Bool) : ℝ) ≤ 2 * exp (-t ^ 2 / ((m : ℝ) / 2)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let lam : ℝ := 4 * t / (m : ℝ)
  have hlam : 0 ≤ lam := by positivity
  have hexp_bound : ∀ (sgn : ℝ), sgn ^ 2 = 1 →
      avg (fun ω => exp (lam * (sgn * ∑ j ∈ S, f j ω))) ≤ exp ((m : ℝ) * lam ^ 2 / 8) := by
    intro sgn hsgn
    have hprod : (fun ω => exp (lam * (sgn * ∑ j ∈ S, f j ω))) =
        (fun ω => ∏ j ∈ S, exp ((lam * sgn) * f j ω)) := by
      funext ω
      rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hprod]
    rw [avg_prod_of_disjoint_supp S supp (fun j ω => exp ((lam * sgn) * f j ω)) hdisj
      (fun j hj ω₁ ω₂ heq => by rw [hdep j hj ω₁ ω₂ heq])]
    have hle_prod : ∏ j ∈ S, avg (fun ω => exp ((lam * sgn) * f j ω)) ≤
        ∏ _j ∈ S, exp ((lam * sgn) ^ 2 / 8) := by
      apply Finset.prod_le_prod
      · intro j _
        unfold avg
        exact div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (card_fun_bool_pos E).le
      · intro j hj
        exact hmgf j hj (lam * sgn)
    have hprod_eq : ∏ _j ∈ S, exp ((lam * sgn) ^ 2 / 8) = exp ((S.card : ℝ) * (lam ^ 2 / 8)) := by
      rw [Finset.prod_const, ← Real.exp_nat_mul]
      congr 1
      have : (lam * sgn) ^ 2 = lam ^ 2 := by
        calc
          (lam * sgn) ^ 2 = lam ^ 2 * sgn ^ 2 := mul_pow lam sgn 2
          _ = lam ^ 2 := by rw [hsgn, mul_one]
      rw [this]
    have hcard_r : (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard
    have hle_m : exp ((S.card : ℝ) * (lam ^ 2 / 8)) ≤ exp ((m : ℝ) * lam ^ 2 / 8) := by
      apply Real.exp_le_exp.mpr
      have hnonneg : 0 ≤ lam ^ 2 / 8 := by positivity
      have := mul_le_mul_of_nonneg_right hcard_r hnonneg
      linarith
    exact hle_prod.trans (hprod_eq ▸ hle_m)
  have hcal : exp (-lam * t) * exp ((m : ℝ) * lam ^ 2 / 8) = exp (-t ^ 2 / ((m : ℝ) / 2)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [lam]
    field_simp [hm_pos.ne']
    ring
  have hpos_tail := markov_exp_bound (fun ω => ∑ j ∈ S, f j ω) t lam (exp ((m : ℝ) * lam ^ 2 / 8))
    hlam (by simpa using hexp_bound 1 (by norm_num))
  have hneg_tail := markov_exp_bound (fun ω => -(∑ j ∈ S, f j ω)) t lam (exp ((m : ℝ) * lam ^ 2 / 8))
    hlam (by simpa using hexp_bound (-1) (by norm_num))
  rw [hcal] at hpos_tail hneg_tail
  have hsub : univ.filter (fun ω : E → Bool => t ≤ |∑ j ∈ S, f j ω|) ⊆
      univ.filter (fun ω : E → Bool => t ≤ ∑ j ∈ S, f j ω) ∪
      univ.filter (fun ω : E → Bool => t ≤ -(∑ j ∈ S, f j ω)) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
    exact le_abs.mp hω
  have hcard_le : ((univ.filter (fun ω : E → Bool => t ≤ |∑ j ∈ S, f j ω|)).card : ℝ) ≤
      ((univ.filter (fun ω : E → Bool => t ≤ ∑ j ∈ S, f j ω)).card : ℝ) +
      ((univ.filter (fun ω : E → Bool => t ≤ -(∑ j ∈ S, f j ω))).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hpos := card_fun_bool_pos E
  calc
    ((univ.filter (fun ω : E → Bool => t ≤ |∑ j ∈ S, f j ω|)).card : ℝ) /
        (Fintype.card (E → Bool) : ℝ)
        ≤ (((univ.filter (fun ω : E → Bool => t ≤ ∑ j ∈ S, f j ω)).card : ℝ) +
          ((univ.filter (fun ω : E → Bool => t ≤ -(∑ j ∈ S, f j ω))).card : ℝ)) /
            (Fintype.card (E → Bool) : ℝ) :=
      div_le_div_of_nonneg_right hcard_le hpos.le
    _ = ((univ.filter (fun ω : E → Bool => t ≤ ∑ j ∈ S, f j ω)).card : ℝ) /
          (Fintype.card (E → Bool) : ℝ) +
        ((univ.filter (fun ω : E → Bool => t ≤ -(∑ j ∈ S, f j ω))).card : ℝ) /
          (Fintype.card (E → Bool) : ℝ) := add_div _ _ _
    _ ≤ exp (-t ^ 2 / ((m : ℝ) / 2)) + exp (-t ^ 2 / ((m : ℝ) / 2)) :=
      add_le_add hpos_tail hneg_tail
    _ = 2 * exp (-t ^ 2 / ((m : ℝ) / 2)) := by ring

end OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H2

open Finset SimpleGraph Real
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1.H2 := by
  intro n I _ G L t ht hbudget
  by_cases hn : n = 0
  · subst hn
    exact ⟨fun u => u.elim0, fun u => u.elim0, fun u => u.elim0, fun u => u.elim0, fun x => x.elim0⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let E := {e : Sym2 (Fin n) // e ∈ G.edgeFinset}
  let mkE : ∀ {u v : Fin n}, G.Adj u v → E := fun {u v} h =>
    ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h⟩
  let D : (E → Bool) → Fin n → Finset (Fin n) := fun ω u =>
    univ.filter (fun v => ∃ h : G.Adj u v, ω (mkE h) = decide (u < v))
  have hD_asym : ∀ ω u v, v ∈ D ω u → u ∉ D ω v := by
    intro ω u v hv hu
    obtain ⟨huv, h1⟩ := (mem_filter.mp hv).2
    obtain ⟨hvu, h2⟩ := (mem_filter.mp hu).2
    have hne : u ≠ v := G.ne_of_adj huv
    have hmk : mkE hvu = mkE huv := Subtype.ext Sym2.eq_swap
    rw [hmk] at h2
    have hdec : decide (u < v) ≠ decide (v < u) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnot : ¬ v < u := not_lt.mpr hlt.le
        simp [hlt, hnot]
      · have hnot : ¬ u < v := not_lt.mpr hgt.le
        simp [hgt, hnot]
    exact hdec (h1.symm.trans h2)
  have hD_cover : ∀ ω u v, (v ∈ D ω u ∨ u ∈ D ω v) ↔ G.Adj u v := by
    intro ω u v
    constructor
    · rintro (h | h)
      · exact (mem_filter.mp h).2.1
      · exact (mem_filter.mp h).2.1.symm
    · intro huv
      have hne : u ≠ v := G.ne_of_adj huv
      have hmk : mkE huv.symm = mkE huv := Subtype.ext Sym2.eq_swap
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · cases hb : ω (mkE huv)
        · right
          refine mem_filter.mpr ⟨mem_univ _, huv.symm, ?_⟩
          rw [hmk, hb]
          have hnot : ¬ v < u := not_lt.mpr hlt.le
          simp [hnot]
        · left
          refine mem_filter.mpr ⟨mem_univ _, huv, ?_⟩
          rw [hb]
          simp [hlt]
      · cases hb : ω (mkE huv)
        · left
          refine mem_filter.mpr ⟨mem_univ _, huv, ?_⟩
          rw [hb]
          have hnot : ¬ u < v := not_lt.mpr hgt.le
          simp [hnot]
        · right
          refine mem_filter.mpr ⟨mem_univ _, huv.symm, ?_⟩
          rw [hmk, hb]
          simp [hgt]
  let bad1 : Fin n × I → Finset (E → Bool) := fun p =>
    univ.filter (fun ω =>
      t ≤ |((D ω p.1 ∩ L p.2).card : ℝ) - ((G.neighborFinset p.1 ∩ L p.2).card : ℝ) / 2|)
  let bad2 : Fin n × Fin n → Finset (E → Bool) := fun p =>
    if p.1 = p.2 then ∅ else
    univ.filter (fun ω =>
      t ≤ |((univ.filter fun z => z ∈ D ω p.1 ∧ p.2 ∈ D ω z).card : ℝ) -
        ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card : ℝ) / 4|)
  have hbad1 : ∀ p : Fin n × I,
      ((bad1 p).card : ℝ) / (Fintype.card (E → Bool) : ℝ) ≤ 2 * exp (-t ^ 2 / ((n : ℝ) / 2)) := by
    rintro ⟨u, i⟩
    let S := G.neighborFinset u ∩ L i
    let S' : Finset {v : Fin n // v ∈ S} := Finset.univ
    have hadj_S : ∀ v : {v : Fin n // v ∈ S}, G.Adj u v.1 := fun v =>
      (SimpleGraph.mem_neighborFinset G u v.1).mp (mem_inter.mp v.2).1
    let edge_v (v : {v : Fin n // v ∈ S}) : E := mkE (hadj_S v)
    let supp (v : {v : Fin n // v ∈ S}) : Finset E := {edge_v v}
    let f (v : {v : Fin n // v ∈ S}) (ω : E → Bool) : ℝ :=
      (if ω (edge_v v) = decide (u < v.1) then (1 : ℝ) else 0) - 1 / 2
    have hsum_eq : ∀ ω : E → Bool,
        ((D ω u ∩ L i).card : ℝ) - ((G.neighborFinset u ∩ L i).card : ℝ) / 2 =
          ∑ v ∈ S', f v ω := by
      intro ω
      have hcard_inter : ((D ω u ∩ L i).card : ℝ) =
          ∑ v ∈ S', if ω (edge_v v) = decide (u < v.1) then (1 : ℝ) else 0 := by
        have hsub : D ω u ∩ L i = (S'.filter (fun v => ω (edge_v v) = decide (u < v.1))).image Subtype.val := by
          ext x
          simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and, D, S', S]
          constructor
          · rintro ⟨⟨hux, hω⟩, hxL⟩
            exact ⟨⟨x, mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u x).mpr hux, hxL⟩⟩, hω, rfl⟩
          · rintro ⟨⟨x', hx'⟩, hω, rfl⟩
            exact ⟨⟨(SimpleGraph.mem_neighborFinset G u x').mp (mem_inter.mp hx').1, hω⟩, (mem_inter.mp hx').2⟩
        rw [hsub, Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_filter]
        simp
      have hcard_S : ((G.neighborFinset u ∩ L i).card : ℝ) / 2 = ∑ _v ∈ S', (1 / 2 : ℝ) := by
        simp only [S', S, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        ring
      rw [hcard_inter, hcard_S, ← Finset.sum_sub_distrib]
    have hbad_eq : bad1 (u, i) = univ.filter (fun ω : E → Bool => t ≤ |∑ v ∈ S', f v ω|) := by
      ext ω
      simp only [bad1, mem_filter, mem_univ, true_and, hsum_eq]
    rw [hbad_eq]
    refine OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H2.two_sided_hoeffding
      S' supp f n hn_pos ?_ t ht ?_ ?_ ?_
    · have h1 : S'.card = S.card := by simp [S']
      have h2 : S.card ≤ (Finset.univ : Finset (Fin n)).card := card_le_card (subset_univ _)
      simp only [Finset.card_univ, Fintype.card_fin] at h2
      omega
    · intro v₁ _ v₂ _ hne
      rw [Finset.disjoint_singleton]
      intro heq
      have hsym : s(u, v₁.1) = s(u, v₂.1) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨_, hvv⟩ | ⟨huv2, _⟩
      · exact hne (Subtype.ext hvv)
      · exact G.ne_of_adj (hadj_S v₂) huv2
    · intro v _ ω₁ ω₂ heq
      dsimp only [f]
      rw [heq (edge_v v) (mem_singleton_self _)]
    · intro v _ s
      have havg := OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H2.avg_single_coord
        (edge_v v) (fun b => exp (s * ((if b = decide (u < v.1) then (1 : ℝ) else 0) - 1 / 2)))
      have heval : OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H2.avg
          (fun ω => exp (s * f v ω)) =
          (1 - (1 / 2 : ℝ)) * exp (-(1 / 2 : ℝ) * s) + (1 / 2 : ℝ) * exp ((1 - (1 / 2 : ℝ)) * s) := by
        rw [show (fun ω => exp (s * f v ω)) =
          (fun ω => exp (s * ((if ω (edge_v v) = decide (u < v.1) then (1 : ℝ) else 0) - 1 / 2))) from rfl]
        rw [havg]
        cases decide (u < v.1) <;>
          simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] <;> ring_nf
      rw [heval]
      exact OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H2.hoeffding_mgf
        (1 / 2) (by norm_num) (by norm_num) s
  have hbad2 : ∀ p : Fin n × Fin n,
      ((bad2 p).card : ℝ) / (Fintype.card (E → Bool) : ℝ) ≤ 2 * exp (-t ^ 2 / ((n : ℝ) / 2)) := by
    rintro ⟨x, y⟩
    by_cases hxy : x = y
    · simp only [bad2, if_pos hxy, card_empty, Nat.cast_zero, zero_div]
      positivity
    · simp only [bad2, if_neg hxy]
      let S := G.neighborFinset x ∩ G.neighborFinset y
      let S' : Finset {z : Fin n // z ∈ S} := Finset.univ
      have hadj_x : ∀ z : {z : Fin n // z ∈ S}, G.Adj x z.1 := fun z =>
        (SimpleGraph.mem_neighborFinset G x z.1).mp (mem_inter.mp z.2).1
      have hadj_y : ∀ z : {z : Fin n // z ∈ S}, G.Adj z.1 y := fun z =>
        ((SimpleGraph.mem_neighborFinset G y z.1).mp (mem_inter.mp z.2).2).symm
      let e1 (z : {z : Fin n // z ∈ S}) : E := mkE (hadj_x z)
      let e2 (z : {z : Fin n // z ∈ S}) : E := mkE (hadj_y z)
      have he12_ne : ∀ z : {z : Fin n // z ∈ S}, e1 z ≠ e2 z := by
        intro z heq
        have hsym : s(x, z.1) = s(z.1, y) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hsym with ⟨hxz, _⟩ | ⟨hxy', _⟩
        · exact G.ne_of_adj (hadj_x z) hxz
        · exact hxy hxy'
      let supp (z : {z : Fin n // z ∈ S}) : Finset E := {e1 z, e2 z}
      let f (z : {z : Fin n // z ∈ S}) (ω : E → Bool) : ℝ :=
        (if ω (e1 z) = decide (x < z.1) ∧ ω (e2 z) = decide (z.1 < y) then (1 : ℝ) else 0) - 1 / 4
      have hsum_eq : ∀ ω : E → Bool,
          ((univ.filter fun z => z ∈ D ω x ∧ y ∈ D ω z).card : ℝ) -
            ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) / 4 = ∑ z ∈ S', f z ω := by
        intro ω
        have hcard_f : ((univ.filter fun z => z ∈ D ω x ∧ y ∈ D ω z).card : ℝ) =
            ∑ z ∈ S', if ω (e1 z) = decide (x < z.1) ∧ ω (e2 z) = decide (z.1 < y) then (1 : ℝ) else 0 := by
          have hsub : (univ.filter fun z => z ∈ D ω x ∧ y ∈ D ω z) =
              (S'.filter (fun z => ω (e1 z) = decide (x < z.1) ∧ ω (e2 z) = decide (z.1 < y))).image Subtype.val := by
            ext z
            simp only [mem_filter, mem_univ, true_and, mem_image, D, S', S]
            constructor
            · rintro ⟨⟨hxz, hω1⟩, ⟨hzy, hω2⟩⟩
              exact ⟨⟨z, mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x z).mpr hxz,
                (SimpleGraph.mem_neighborFinset G y z).mpr hzy.symm⟩⟩, ⟨hω1, hω2⟩, rfl⟩
            · rintro ⟨⟨z', hz'⟩, ⟨hω1, hω2⟩, rfl⟩
              exact ⟨⟨(SimpleGraph.mem_neighborFinset G x z').mp (mem_inter.mp hz').1, hω1⟩,
                ⟨((SimpleGraph.mem_neighborFinset G y z').mp (mem_inter.mp hz').2).symm, hω2⟩⟩
          rw [hsub, Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_filter]
          simp
        have hcard_S : ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) / 4 =
            ∑ _z ∈ S', (1 / 4 : ℝ) := by
          simp only [S', S, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          ring
        rw [hcard_f, hcard_S, ← Finset.sum_sub_distrib]
      have hbad_eq : univ.filter (fun ω : E → Bool =>
          t ≤ |((univ.filter fun z => z ∈ D ω x ∧ y ∈ D ω z).card : ℝ) -
            ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) / 4|) =
          univ.filter (fun ω : E → Bool => t ≤ |∑ z ∈ S', f z ω|) := by
        ext ω
        simp only [mem_filter, mem_univ, true_and, hsum_eq]
      rw [hbad_eq]
      refine OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H2.two_sided_hoeffding
        S' supp f n hn_pos ?_ t ht ?_ ?_ ?_
      · have h1 : S'.card = S.card := by simp [S']
        have h2 : S.card ≤ (Finset.univ : Finset (Fin n)).card := card_le_card (subset_univ _)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        omega
      · intro z₁ _ z₂ _ hne
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [supp, mem_insert, mem_singleton] at he1 he2
        rcases he1 with rfl | rfl <;> rcases he2 with heq | heq
        · have hsym : s(x, z₁.1) = s(x, z₂.1) := congrArg Subtype.val heq
          rcases Sym2.eq_iff.mp hsym with ⟨_, hzz⟩ | ⟨hxz2, _⟩
          · exact hne (Subtype.ext hzz)
          · exact G.ne_of_adj (hadj_x z₂) hxz2
        · have hsym : s(x, z₁.1) = s(z₂.1, y) := congrArg Subtype.val heq
          rcases Sym2.eq_iff.mp hsym with ⟨hxz2, _⟩ | ⟨hxy', _⟩
          · exact G.ne_of_adj (hadj_x z₂) hxz2
          · exact hxy hxy'
        · have hsym : s(z₁.1, y) = s(x, z₂.1) := congrArg Subtype.val heq
          rcases Sym2.eq_iff.mp hsym with ⟨hz1x, _⟩ | ⟨_, hyx⟩
          · exact G.ne_of_adj (hadj_x z₁) hz1x.symm
          · exact hxy hyx.symm
        · have hsym : s(z₁.1, y) = s(z₂.1, y) := congrArg Subtype.val heq
          rcases Sym2.eq_iff.mp hsym with ⟨hzz, _⟩ | ⟨_, hyz2⟩
          · exact hne (Subtype.ext hzz)
          · exact G.ne_of_adj (hadj_y z₂) hyz2.symm
      · intro z _ ω₁ ω₂ heq
        dsimp only [f]
        rw [heq (e1 z) (mem_insert_self _ _),
            heq (e2 z) (mem_insert_of_mem (mem_singleton_self _))]
      · intro z _ s
        have havg := OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H2.avg_two_coords
          (e1 z) (e2 z) (he12_ne z)
          (fun b₁ b₂ => exp (s * ((if b₁ = decide (x < z.1) ∧ b₂ = decide (z.1 < y) then (1 : ℝ) else 0) - 1 / 4)))
        have heval : OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H2.avg
            (fun ω => exp (s * f z ω)) =
            (1 - (1 / 4 : ℝ)) * exp (-(1 / 4 : ℝ) * s) + (1 / 4 : ℝ) * exp ((1 - (1 / 4 : ℝ)) * s) := by
          rw [show (fun ω => exp (s * f z ω)) =
            (fun ω => exp (s * ((if ω (e1 z) = decide (x < z.1) ∧ ω (e2 z) = decide (z.1 < y)
              then (1 : ℝ) else 0) - 1 / 4))) from rfl]
          rw [havg]
          cases decide (x < z.1) <;> cases decide (z.1 < y) <;>
            simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_true,
              and_false, ite_true, ite_false] <;> ring_nf
        rw [heval]
        exact OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H2.hoeffding_mgf
          (1 / 4) (by norm_num) (by norm_num) s
  let badAll : Finset (E → Bool) :=
    (Finset.univ.biUnion bad1) ∪ (Finset.univ.biUnion bad2)
  have hpos := OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H2.card_fun_bool_pos E
  have hbad_lt : (badAll.card : ℝ) < (Fintype.card (E → Bool) : ℝ) := by
    have hcard_union : (badAll.card : ℝ) ≤
        (∑ p : Fin n × I, ((bad1 p).card : ℝ)) + (∑ p : Fin n × Fin n, ((bad2 p).card : ℝ)) := by
      have h1 : badAll.card ≤ (Finset.univ.biUnion bad1).card + (Finset.univ.biUnion bad2).card :=
        card_union_le _ _
      have h2 : (Finset.univ.biUnion bad1).card ≤ ∑ p : Fin n × I, (bad1 p).card := card_biUnion_le
      have h3 : (Finset.univ.biUnion bad2).card ≤ ∑ p : Fin n × Fin n, (bad2 p).card := card_biUnion_le
      exact_mod_cast h1.trans (Nat.add_le_add h2 h3)
    have hfrac : (badAll.card : ℝ) / (Fintype.card (E → Bool) : ℝ) ≤
        ((n * Fintype.card I + n * n : ℕ) : ℝ) * 2 * exp (-t ^ 2 / ((n : ℝ) / 2)) := by
      calc
        (badAll.card : ℝ) / (Fintype.card (E → Bool) : ℝ)
            ≤ ((∑ p : Fin n × I, ((bad1 p).card : ℝ)) +
              (∑ p : Fin n × Fin n, ((bad2 p).card : ℝ))) / (Fintype.card (E → Bool) : ℝ) :=
          div_le_div_of_nonneg_right hcard_union hpos.le
        _ = (∑ p : Fin n × I, ((bad1 p).card : ℝ) / (Fintype.card (E → Bool) : ℝ)) +
            (∑ p : Fin n × Fin n, ((bad2 p).card : ℝ) / (Fintype.card (E → Bool) : ℝ)) := by
          rw [add_div, Finset.sum_div, Finset.sum_div]
        _ ≤ (∑ _p : Fin n × I, 2 * exp (-t ^ 2 / ((n : ℝ) / 2))) +
            (∑ _p : Fin n × Fin n, 2 * exp (-t ^ 2 / ((n : ℝ) / 2))) :=
          add_le_add (Finset.sum_le_sum fun p _ => hbad1 p) (Finset.sum_le_sum fun p _ => hbad2 p)
        _ = ((n * Fintype.card I + n * n : ℕ) : ℝ) * 2 * exp (-t ^ 2 / ((n : ℝ) / 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
          ring
    have hlt1 : (badAll.card : ℝ) / (Fintype.card (E → Bool) : ℝ) < 1 := hfrac.trans_lt hbudget
    exact (div_lt_one hpos).mp hlt1
  have hex_good : ∃ ω : E → Bool, ω ∉ badAll := by
    by_contra hno
    push Not at hno
    have hcov : (Finset.univ : Finset (E → Bool)) ⊆ badAll := fun ω _ => hno ω
    have hc : Fintype.card (E → Bool) ≤ badAll.card := by
      simpa using card_le_card hcov
    have hcr : (Fintype.card (E → Bool) : ℝ) ≤ (badAll.card : ℝ) := by exact_mod_cast hc
    linarith
  obtain ⟨ω, hω⟩ := hex_good
  refine ⟨D ω, hD_asym ω, hD_cover ω, ?_, ?_⟩
  · intro u i
    by_contra hge
    push Not at hge
    have hmem : ω ∈ bad1 (u, i) := mem_filter.mpr ⟨mem_univ _, hge⟩
    exact hω (mem_union_left _ (mem_biUnion.mpr ⟨(u, i), mem_univ _, hmem⟩))
  · intro x y hne
    by_contra hge
    push Not at hge
    have hmem : ω ∈ bad2 (x, y) := by
      simp only [bad2, if_neg hne, mem_filter, mem_univ, true_and]
      exact hge
    exact hω (mem_union_right _ (mem_biUnion.mpr ⟨(x, y), mem_univ _, hmem⟩))
