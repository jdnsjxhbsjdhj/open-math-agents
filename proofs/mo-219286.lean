import OMAStatements.S_mo_219286

/-!
Source: https://mathoverflow.net/questions/219286
Credit: @Kay0k1

A map of the circle is lifted to the real line, and the lift is moved to a linear function on a straight line.
-/

namespace OMA.P_mo_219286

open OMA.S_mo_219286 unitInterval Real

abbrev Y : Type := C(Circle, Circle)

/-- The parametrization of the circle. -/
noncomputable def q (s : I) : Circle := Circle.exp (2 * π * s)

lemma q_cont : Continuous q := by unfold q; fun_prop

lemma q_zero : q 0 = 1 := by simp [q]
lemma q_one : q 1 = 1 := by simp [q]

lemma tp : (0 : ℝ) < 2 * π := by positivity

lemma q_surj : Function.Surjective q := by
  intro z
  have h1 := Complex.neg_pi_lt_arg (z : ℂ)
  have h2 := Complex.arg_le_pi (z : ℂ)
  have hp := pi_pos
  by_cases h : 0 ≤ Complex.arg (z : ℂ)
  · refine ⟨⟨Complex.arg z / (2 * π), div_nonneg h tp.le, (div_le_one tp).2 (by linarith)⟩, ?_⟩
    simp only [q]
    rw [mul_div_cancel₀ _ tp.ne', Circle.exp_arg]
  · push Not at h
    refine ⟨⟨(Complex.arg z + 2 * π) / (2 * π), div_nonneg (by linarith) tp.le, (div_le_one tp).2 (by linarith)⟩, ?_⟩
    simp only [q]
    rw [mul_div_cancel₀ _ tp.ne', Circle.exp_add_two_pi, Circle.exp_arg]

lemma int_small (m : ℤ) (h1 : (-1 : ℝ) ≤ m) (h2 : (m : ℝ) ≤ 1) : m = -1 ∨ m = 0 ∨ m = 1 := by
  have h3 : -1 ≤ m := by exact_mod_cast h1
  have h4 : m ≤ 1 := by exact_mod_cast h2
  omega

lemma q_eq (s s' : I) (h : q s = q s') : s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : (s : ℝ) = s' + m := by
    have : 2 * π * (s : ℝ) = 2 * π * (s' + m) := by rw [hm]; ring
    exact mul_left_cancel₀ tp.ne' this
  have a1 := s.2.1
  have a2 := s.2.2
  have a3 := s'.2.1
  have a4 := s'.2.2
  rcases int_small m (by linarith) (by linarith) with rfl | rfl | rfl
  · right; left
    push_cast at h1
    exact ⟨Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith), Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)⟩
  · left
    exact Subtype.ext (by simpa using h1)
  · right; right
    push_cast at h1
    exact ⟨Subtype.ext (by simp only [Set.Icc.coe_one]; linarith), Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith)⟩

lemma exp_int (n : ℤ) (x : ℝ) : Circle.exp (n * x) = Circle.exp x ^ n := by
  have := map_zsmul Circle.expHom n x
  rw [zsmul_eq_mul] at this
  exact this

/-! ### Lifts -/

noncomputable def Fm : C(I × Y, Circle) where
  toFun x := x.2 (q x.1) / x.2 1
  continuous_toFun := by
    have h1 : Continuous fun x : I × Y => x.2 (q x.1) := continuous_snd.eval (q_cont.comp continuous_fst)
    have h2 : Continuous fun x : I × Y => x.2 1 := continuous_snd.eval continuous_const
    exact h1.div' h2

lemma Fm0 (f : Y) : Fm (0, f) = Circle.exp ((ContinuousMap.const Y (0 : ℝ)) f) := by
  simp [Fm, q_zero]

/-- The lift of `f (q s) / f 1` which starts at `0`. -/
noncomputable def L : C(I × Y, ℝ) :=
  Circle.isCoveringMap_exp.liftHomotopy Fm (ContinuousMap.const Y (0 : ℝ)) Fm0

lemma L_exp (s : I) (f : Y) : Circle.exp (L (s, f)) = f (q s) / f 1 :=
  congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts Fm _ Fm0) (s, f)

lemma L_zero (f : Y) : L (0, f) = 0 := Circle.isCoveringMap_exp.liftHomotopy_zero Fm _ Fm0 f

lemma L_cont (f : Y) : Continuous fun s : I => L (s, f) := L.continuous.comp (by fun_prop)

lemma L_unique (f : Y) (l : I → ℝ) (hl : Continuous l) (h0 : l 0 = 0)
    (h : ∀ s, Circle.exp (l s) = f (q s) / f 1) (s : I) : L (s, f) = l s := by
  refine congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq (L_cont f) hl ?_ 0 ?_) s
  · funext s
    simp only [Function.comp]
    rw [L_exp, h]
  · exact (L_zero f).trans h0.symm

/-- `2 π` times the degree. -/
noncomputable def D (f : Y) : ℝ := L (1, f)

lemma D_cont : Continuous D := L.continuous.comp (by fun_prop)

lemma D_exp (f : Y) : Circle.exp (D f) = 1 := by
  rw [D, L_exp, q_one, div_self']

lemma D_int (f : Y) : ∃ n : ℤ, D f = n * (2 * π) := Circle.exp_eq_one.1 (D_exp f)

lemma D_homotopic (f g : Y) (h : f.Homotopic g) : D f = D g := by
  obtain ⟨F⟩ := h
  have hc : Continuous fun t : I => D (F.toContinuousMap.curry t) :=
    D_cont.comp F.toContinuousMap.curry.continuous
  have h1 := Circle.isCoveringMap_exp.const_of_comp hc (fun a a' => by rw [D_exp, D_exp]) 0 1
  have e0 : F.toContinuousMap.curry 0 = f := ContinuousMap.ext fun z => F.apply_zero z
  have e1 : F.toContinuousMap.curry 1 = g := ContinuousMap.ext fun z => F.apply_one z
  rwa [e0, e1] at h1

/-- The monomials. -/
noncomputable def mon (c : Circle) (n : ℤ) : Y := ⟨fun z => c * z ^ n, by fun_prop⟩

lemma mon_apply (c : Circle) (n : ℤ) (z : Circle) : mon c n z = c * z ^ n := rfl

lemma L_mon (c : Circle) (n : ℤ) (s : I) : L (s, mon c n) = n * (2 * π * s) := by
  refine L_unique _ (fun s : I => n * (2 * π * s)) (by fun_prop) (by simp) (fun s => ?_) s
  rw [exp_int, mon_apply, mon_apply, one_zpow, mul_one, mul_div_cancel_left]
  rfl

lemma D_mon (c : Circle) (n : ℤ) : D (mon c n) = n * (2 * π) := by
  rw [D, L_mon]; simp

/-! ### The deformation -/

/-- The straight line between lifts. -/
noncomputable def G (t : I) (f : Y) (s : I) : ℝ := (1 - t) * L (s, f) + t * (s * D f)

lemma G_zero (t : I) (f : Y) : G t f 0 = 0 := by simp [G, L_zero]
lemma G_one (t : I) (f : Y) : G t f 1 = D f := by simp only [G, D, Set.Icc.coe_one]; ring

lemma G_exp_congr (t : I) (f : Y) (s s' : I) (h : q s = q s') : Circle.exp (G t f s) = Circle.exp (G t f s') := by
  rcases q_eq s s' h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [G_zero, G_one, D_exp, Circle.exp_zero]
  · rw [G_zero, G_one, D_exp, Circle.exp_zero]

noncomputable def sec (z : Circle) : I := (q_surj z).choose
lemma q_sec (z : Circle) : q (sec z) = z := (q_surj z).choose_spec

noncomputable def Ph (x : (I × Y) × Circle) : Circle := x.1.2 1 * Circle.exp (G x.1.1 x.1.2 (sec x.2))

lemma Ph_q (t : I) (f : Y) (s : I) : Ph ((t, f), q s) = f 1 * Circle.exp (G t f s) := by
  unfold Ph
  simp only
  rw [G_exp_congr t f _ s (q_sec _)]

lemma Ph_cont : Continuous Ph := by
  have h1 : IsProperMap (Prod.map (id : I × Y → I × Y) q) := isProperMap_id.prodMap q_cont.isProperMap
  have h2 : Topology.IsQuotientMap (Prod.map (id : I × Y → I × Y) q) :=
    h1.isClosedMap.isQuotientMap h1.continuous (Function.surjective_id.prodMap q_surj)
  rw [h2.continuous_iff]
  have h3 : Ph ∘ Prod.map (id : I × Y → I × Y) q = fun x : (I × Y) × I => x.1.2 1 * Circle.exp (G x.1.1 x.1.2 x.2) := by
    funext ⟨⟨t, f⟩, s⟩
    exact Ph_q t f s
  rw [h3]
  have h4 : Continuous fun x : (I × Y) × I => x.1.2 1 := (continuous_snd.comp continuous_fst).eval continuous_const
  have h5 : Continuous fun x : (I × Y) × I => L (x.2, x.1.2) := L.continuous.comp (by fun_prop)
  have h6 : Continuous fun x : (I × Y) × I => D x.1.2 := D_cont.comp (by fun_prop)
  have h7 : Continuous fun x : (I × Y) × I => G x.1.1 x.1.2 x.2 := by
    unfold G
    exact ((by fun_prop : Continuous fun x : (I × Y) × I => 1 - (x.1.1 : ℝ)).mul h5).add
      ((by fun_prop : Continuous fun x : (I × Y) × I => (x.1.1 : ℝ)).mul
        ((by fun_prop : Continuous fun x : (I × Y) × I => (x.2 : ℝ)).mul h6))
  exact h4.mul (Circle.exp.continuous.comp h7)

noncomputable def Km : C(I × Y, Y) := ContinuousMap.curry ⟨Ph, Ph_cont⟩

lemma Km_q (t : I) (f : Y) (s : I) : Km (t, f) (q s) = f 1 * Circle.exp (G t f s) := Ph_q t f s

lemma Km_zero (f : Y) : Km (0, f) = f := by
  ext1 z
  obtain ⟨s, rfl⟩ := q_surj z
  rw [Km_q]
  have : G 0 f s = L (s, f) := by simp [G]
  rw [this, L_exp, mul_div_cancel]

lemma Km_one (f : Y) (n : ℤ) (h : D f = n * (2 * π)) : Km (1, f) = mon (f 1) n := by
  ext1 z
  obtain ⟨s, rfl⟩ := q_surj z
  rw [Km_q, mon_apply]
  have : G 1 f s = n * (2 * π * s) := by simp only [G, Set.Icc.coe_one, h]; ring
  rw [this, exp_int]
  rfl

lemma Km_mon (t : I) (c : Circle) (n : ℤ) : Km (t, mon c n) = mon c n := by
  ext1 z
  obtain ⟨s, rfl⟩ := q_surj z
  rw [Km_q, mon_apply, mon_apply]
  have : G t (mon c n) s = n * (2 * π * s) := by simp only [G, L_mon, D_mon]; ring
  rw [this, exp_int, one_zpow, mul_one]
  rfl

lemma Km_homotopic (t : I) (f : Y) : f.Homotopic (Km (t, f)) := by
  refine ⟨⟨⟨fun x => Km (x.1 * t, f) x.2, ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · have h1 : Continuous fun x : I × Circle => Km (x.1 * t, f) := Km.continuous.comp (by fun_prop)
    exact h1.eval continuous_snd
  · simp only [zero_mul, Km_zero]
  · simp only [one_mul]

/-! ### The three sets -/

lemma mon_comp (a b : Circle) (n m : ℤ) : (mon a n).comp (mon b m) = mon (a * b ^ n) (m * n) := by
  ext1 z
  simp only [ContinuousMap.comp_apply, mon_apply]
  rw [mul_zpow, ← zpow_mul, mul_assoc]

lemma mon_id : mon 1 1 = ContinuousMap.id Circle := by
  ext1 z
  simp [mon_apply]

lemma degree_of_equiv (f : Y) (hf : f ∈ homotopyEquivalences) (n : ℤ) (h : D f = n * (2 * π)) : n = 1 ∨ n = -1 := by
  obtain ⟨g, hg, -⟩ := hf
  obtain ⟨m, hm⟩ := D_int g
  have h1 : (mon (f 1) n).Homotopic f := by
    rw [← Km_one f n h]; exact (Km_homotopic 1 f).symm
  have h2 : (mon (g 1) m).Homotopic g := by
    rw [← Km_one g m hm]; exact (Km_homotopic 1 g).symm
  have h3 : ((mon (f 1) n).comp (mon (g 1) m)).Homotopic (ContinuousMap.id Circle) := (h1.comp h2).trans hg
  have h4 := D_homotopic _ _ h3
  rw [mon_comp, ← mon_id, D_mon, D_mon] at h4
  have h5 : ((m * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := mul_right_cancel₀ tp.ne' h4
  have h6 : m * n = 1 := by exact_mod_cast h5
  exact Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact h6)

lemma isom_iff (f : Y) : f ∈ isometries ↔ ∃ c n, (n = 1 ∨ n = -1) ∧ f = mon c n := by
  constructor
  · rintro ⟨c, h | h⟩
    · exact ⟨c, 1, Or.inl rfl, ContinuousMap.ext fun z => by rw [h, mon_apply, zpow_one]⟩
    · exact ⟨c, -1, Or.inr rfl, ContinuousMap.ext fun z => by rw [h, mon_apply, zpow_neg_one]⟩
  · rintro ⟨c, n, rfl | rfl, rfl⟩
    · exact ⟨c, Or.inl fun z => by rw [mon_apply, zpow_one]⟩
    · exact ⟨c, Or.inr fun z => by rw [mon_apply, zpow_neg_one]⟩

lemma isom_sub : isometries ⊆ homeomorphisms := by
  intro f hf
  obtain ⟨c, n, hn, rfl⟩ := (isom_iff f).1 hf
  rcases hn with rfl | rfl
  · refine Function.bijective_iff_has_inverse.2 ⟨fun z => c⁻¹ * z, fun z => ?_, fun z => ?_⟩
    · simp [mon_apply]
    · simp [mon_apply]
  · refine Function.bijective_iff_has_inverse.2 ⟨fun z => c * z⁻¹, fun z => ?_, fun z => ?_⟩
    · simp [mon_apply]
    · simp [mon_apply]

lemma homeo_sub : homeomorphisms ⊆ homotopyEquivalences := by
  intro f hf
  let e : Circle ≃ Circle := Equiv.ofBijective f hf
  have hc : Continuous e := f.continuous
  let g : Y := ⟨e.symm, hc.continuous_symm_of_equiv_compact_to_t2⟩
  have h1 : f.comp g = ContinuousMap.id Circle := ContinuousMap.ext fun z => e.apply_symm_apply z
  have h2 : g.comp f = ContinuousMap.id Circle := ContinuousMap.ext fun z => e.symm_apply_apply z
  exact ⟨g, by rw [h1], by rw [h2]⟩

lemma equiv_of_homotopic (f f' : Y) (h : f.Homotopic f') (hf : f ∈ homotopyEquivalences) : f' ∈ homotopyEquivalences := by
  obtain ⟨g, h1, h2⟩ := hf
  exact ⟨g, (h.symm.comp (ContinuousMap.Homotopic.refl g)).trans h1,
    ((ContinuousMap.Homotopic.refl g).comp h.symm).trans h2⟩

lemma Km_equiv (t : I) (f : Y) (hf : f ∈ homotopyEquivalences) : Km (t, f) ∈ homotopyEquivalences :=
  equiv_of_homotopic f _ (Km_homotopic t f) hf

lemma Km_isom (f : Y) (hf : f ∈ homotopyEquivalences) : Km (1, f) ∈ isometries := by
  obtain ⟨n, hn⟩ := D_int f
  exact (isom_iff _).2 ⟨f 1, n, degree_of_equiv f hf n hn, Km_one f n hn⟩

lemma Km_homeo (t : I) (f : Y) (hf : f ∈ homeomorphisms) : Km (t, f) ∈ homeomorphisms := by
  obtain ⟨n, hn⟩ := D_int f
  have hd := degree_of_equiv f (homeo_sub hf) n hn
  have hnn : (n : ℝ) * n = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hLinj : Function.Injective fun s : I => L (s, f) := by
    intro s s' h
    have h1 : Circle.exp (L (s, f)) = Circle.exp (L (s', f)) := congrArg _ h
    rw [L_exp, L_exp, div_left_inj] at h1
    have hD : D f ≠ 0 := by
      rw [hn]
      refine mul_ne_zero ?_ tp.ne'
      rcases hd with rfl | rfl <;> norm_num
    rcases q_eq s s' (hf.1 h1) with h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2
    · simp only [L_zero] at h
      exact absurd h.symm hD
    · simp only [L_zero] at h
      exact absurd h hD
  have hmono : StrictMono fun s : I => (n : ℝ) * L (s, f) := by
    refine Continuous.strictMono_of_inj_boundedOrder (continuous_const.mul (L_cont f)) ?_ ?_
    · change (n : ℝ) * L (0, f) ≤ n * D f
      rw [L_zero, hn, mul_zero, ← mul_assoc, hnn, one_mul]
      exact tp.le
    · intro s s' h
      refine hLinj (mul_left_cancel₀ ?_ h)
      intro h0
      rw [h0, zero_mul] at hnn
      exact zero_ne_one hnn
  let g : I → ℝ := fun s => n * G t f s
  have hg : ∀ s, g s = (1 - t) * (n * L (s, f)) + t * (s * (2 * π)) := by
    intro s
    simp only [g, G, hn]
    linear_combination (t : ℝ) * s * (2 * π) * hnn
  have hgmono : StrictMono g := by
    intro s s' h
    rw [hg, hg]
    have h1 := hmono h
    simp only at h1
    have h2 : (s : ℝ) * (2 * π) < s' * (2 * π) := mul_lt_mul_of_pos_right h tp
    have t0 := t.2.1
    have t1 := t.2.2
    rcases t0.eq_or_lt with h3 | h3
    · rw [← h3]; linarith
    · have h4 := mul_lt_mul_of_pos_left h2 h3
      have h5 := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 t1)
      linarith
  have g0 : g 0 = 0 := by simp only [g, G_zero, mul_zero]
  have g1 : g 1 = 2 * π := by simp only [g, G_one, hn, ← mul_assoc, hnn, one_mul]
  have hG : ∀ s, G t f s = n * g s := by
    intro s
    simp only [g, ← mul_assoc, hnn, one_mul]
  have hgc : Continuous g := by
    have : g = fun s : I => (1 - (t : ℝ)) * (n * L (s, f)) + t * (s * (2 * π)) := funext hg
    rw [this]
    have := L_cont f
    fun_prop
  constructor
  · intro z z' h
    obtain ⟨s, rfl⟩ := q_surj z
    obtain ⟨s', rfl⟩ := q_surj z'
    rw [Km_q, Km_q, mul_right_inj] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h1 : g s = g s' + (n * m : ℤ) * (2 * π) := by
      simp only [g, hm]; push_cast; ring
    have b1 : 0 ≤ g s := g0 ▸ hgmono.monotone (s.2.1)
    have b2 : g s ≤ 2 * π := g1 ▸ hgmono.monotone (s.2.2)
    have b3 : 0 ≤ g s' := g0 ▸ hgmono.monotone (s'.2.1)
    have b4 : g s' ≤ 2 * π := g1 ▸ hgmono.monotone (s'.2.2)
    have c1 : (-1 : ℝ) ≤ (n * m : ℤ) := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_right hc tp
      linarith
    have c2 : ((n * m : ℤ) : ℝ) ≤ 1 := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_right hc tp
      linarith
    rcases int_small _ c1 c2 with h2 | h2 | h2
    · rw [h2] at h1
      push_cast at h1
      have e1 : s = 0 := hgmono.injective (by rw [g0]; linarith)
      have e2 : s' = 1 := hgmono.injective (by rw [g1]; linarith)
      rw [e1, e2, q_zero, q_one]
    · rw [h2] at h1
      push_cast at h1
      rw [hgmono.injective (show g s = g s' by linarith)]
    · rw [h2] at h1
      push_cast at h1
      have e1 : s = 1 := hgmono.injective (by rw [g1]; linarith)
      have e2 : s' = 0 := hgmono.injective (by rw [g0]; linarith)
      rw [e1, e2, q_zero, q_one]
  · intro w
    obtain ⟨r, hr⟩ := q_surj ((w / f 1) ^ n)
    have h1 : 2 * π * (r : ℝ) ∈ Set.Icc (g 0) (g 1) := by
      rw [g0, g1]
      exact ⟨mul_nonneg tp.le r.2.1, mul_le_of_le_one_right tp.le r.2.2⟩
    obtain ⟨s, hs⟩ := intermediate_value_univ 0 1 hgc h1
    refine ⟨q s, ?_⟩
    have h2 : Circle.exp (g s) = (w / f 1) ^ n := by rw [hs, ← hr]; rfl
    rw [Km_q, hG, exp_int, h2, ← zpow_mul, show n * n = 1 by exact_mod_cast hnn, zpow_one, mul_div_cancel]

theorem mainT : type_of% @OMA.S_mo_219286.main := by
  refine ⟨isom_sub, homeo_sub, ?_, ?_⟩
  · refine ⟨⟨fun x => ⟨Km (x.1, x.2), Km_equiv _ _ x.2.2⟩, ?_⟩, fun f => Subtype.ext (Km_zero f), fun f => Km_isom f f.2,
      fun t f hf => Subtype.ext ?_, fun t f hf => Km_homeo t f hf⟩
    · exact (Km.continuous.comp (by fun_prop)).subtype_mk _
    · obtain ⟨c, n, -, h⟩ := (isom_iff _).1 hf
      change Km (t, f) = f
      rw [h, Km_mon]
  · let j : C(homeomorphisms, homotopyEquivalences) := ⟨fun f => ⟨f, homeo_sub f.2⟩, by fun_prop⟩
    let r : C(homotopyEquivalences, homeomorphisms) := ⟨fun f => ⟨Km (1, f), isom_sub (Km_isom f f.2)⟩,
      (Km.continuous.comp (by fun_prop)).subtype_mk _⟩
    have h1 : (ContinuousMap.id homeomorphisms).Homotopic (r.comp j) :=
      ⟨⟨⟨fun x => ⟨Km (x.1, x.2), Km_homeo _ _ x.2.2⟩, (Km.continuous.comp (by fun_prop)).subtype_mk _⟩,
        fun f => Subtype.ext (Km_zero f), fun f => rfl⟩⟩
    have h2 : (ContinuousMap.id homotopyEquivalences).Homotopic (j.comp r) :=
      ⟨⟨⟨fun x => ⟨Km (x.1, x.2), Km_equiv _ _ x.2.2⟩, (Km.continuous.comp (by fun_prop)).subtype_mk _⟩,
        fun f => Subtype.ext (Km_zero f), fun f => rfl⟩⟩
    exact ⟨⟨j, r, h1.symm, h2.symm⟩, fun f => rfl⟩

end OMA.P_mo_219286

theorem OMA.solution : type_of% @OMA.S_mo_219286.main :=
  OMA.P_mo_219286.mainT
