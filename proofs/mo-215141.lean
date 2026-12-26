import OMAStatements.S_mo_215141
import Mathlib

namespace OMA_Helpers
open Polynomial OMA.S_mo_215141 OMA.S_mo_215141.StableGluing

variable {k V H : Type} [Field k] [Fintype H] [DecidableEq V] [DecidableEq H]
  (C : StableGluing k V H) (n : ℕ)

lemma mem_br {v : V} {h : H} : h ∈ C.branches v ↔ C.comp h = v := by simp [branches]

noncomputable def D (h : H) : k :=
  (∏ j ∈ (C.branches (C.comp h)).erase h, (C.pos h - C.pos j)) ^ n

lemma D_ne (h : H) : D C n h ≠ 0 := by
  unfold D
  apply pow_ne_zero
  rw [Finset.prod_ne_zero_iff]
  intro j hj h0
  rw [Finset.mem_erase, mem_br] at hj
  exact hj.1 (C.pos_injective _ _ hj.2 (sub_eq_zero.mp h0).symm)

lemma lead_eq (h : H) (p : k[X]) : C.lead n h p = p.eval (C.pos h) / D C n h := rfl

lemma card3 (v : V) : 3 ≤ (C.branches v).card := C.stable v

lemma deg2 (hn : 2 ≤ n) (v : V) : (C.branches v).card ≤ C.deg n v + 1 := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (card3 C v)
  have : C.deg n v = n * (c + 1) := by unfold deg; rw [hc]; congr 1; omega
  rw [this, hc]; nlinarith

lemma deg3 (hn : 3 ≤ n) (v : V) : (C.branches v).card ≤ C.deg n v := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (card3 C v)
  have : C.deg n v = n * (c + 1) := by unfold deg; rw [hc]; congr 1; omega
  rw [this, hc]; nlinarith

lemma deg4 (hn : 3 ≤ n) (v : V) (h4 : 4 ≤ (C.branches v).card) :
    (C.branches v).card + 1 ≤ C.deg n v := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h4
  have : C.deg n v = n * (c + 2) := by unfold deg; rw [hc]; congr 1; omega
  rw [this, hc]; nlinarith

lemma interp (e : H → k) : ∃ r : V → k[X], (∀ v, (r v).natDegree < (C.branches v).card) ∧
    ∀ h, (r (C.comp h)).eval (C.pos h) = e h := by
  have inj : ∀ v, Set.InjOn C.pos (C.branches v : Set H) := by
    intro v a ha b hb hab
    rw [Finset.mem_coe, mem_br] at ha hb
    exact C.pos_injective _ _ (ha.trans hb.symm) hab
  refine ⟨fun v => Lagrange.interpolate (C.branches v) C.pos e, fun v => ?_, fun h => ?_⟩
  · by_cases h0 : Lagrange.interpolate (C.branches v) C.pos e = 0
    · have := card3 C v
      simp only [h0, natDegree_zero]; omega
    · exact (natDegree_lt_iff_degree_lt h0).2 (Lagrange.degree_interpolate_lt _ (inj v))
  · exact Lagrange.eval_interpolate_at_node _ (inj _) ((mem_br C).2 rfl)

lemma glues_zero (p : V → k[X]) (h0 : ∀ h, (p (C.comp h)).eval (C.pos h) = 0) : C.Glues n p := by
  intro h
  simp [lead_eq, h0]

lemma sgn : ((-1 : k) ^ n) * (-1) ^ n = 1 := by
  rw [← mul_pow]; simp

lemma extend (hn : 2 ≤ n) (v : V) (q : k[X]) (hq : q.natDegree ≤ C.deg n v)
    (h0 : ∀ h, C.comp h = v → C.comp (C.σ h) = v → q.eval (C.pos h) = 0) :
    ∃ p, C.IsSection n p ∧ p v = q := by
  obtain ⟨r, hr, hr2⟩ := interp C
    (fun h => (if C.comp (C.σ h) = v then (-1) ^ n * C.lead n (C.σ h) q else 0) * D C n h)
  have e1 : ∀ h, C.comp h = v → C.lead n h (Function.update r v q (C.comp h)) = C.lead n h q := by
    intro h hh; rw [hh, Function.update_self]
  have e2 : ∀ h, C.comp h ≠ v → C.lead n h (Function.update r v q (C.comp h)) =
      if C.comp (C.σ h) = v then (-1) ^ n * C.lead n (C.σ h) q else 0 := by
    intro h hh
    rw [Function.update_of_ne hh, lead_eq, hr2, mul_div_cancel_right₀ _ (D_ne C n h)]
  refine ⟨Function.update r v q, ⟨fun w => ?_, fun h => ?_⟩, Function.update_self ..⟩
  · by_cases hw : w = v
    · subst hw; simpa using hq
    · rw [Function.update_of_ne hw]
      have := hr w; have := deg2 C n hn w; omega
  · by_cases h1 : C.comp h = v <;> by_cases h2 : C.comp (C.σ h) = v
    · rw [e1 h h1, e1 _ h2, lead_eq, lead_eq, h0 h h1 h2, h0 (C.σ h) h2 (by rwa [C.σ_σ])]
      simp
    · rw [e1 h h1, e2 _ h2, C.σ_σ, if_pos h1, ← mul_assoc, sgn, one_mul]
    · rw [e2 h h1, e1 _ h2, if_pos h2]
    · rw [e2 h h1, e2 _ h2, C.σ_σ, if_neg h1, if_neg h2, mul_zero]

lemma exT (hn : 3 ≤ n) (v : V) : ∃ T ⊆ C.branches v, T.card + 1 ≤ C.deg n v ∧
    ∀ h, C.comp h = v → C.comp (C.σ h) = v → h ∈ T := by
  by_cases h4 : 4 ≤ (C.branches v).card
  · exact ⟨_, subset_rfl, deg4 C n hn v h4, fun h hh _ => (mem_br C).2 hh⟩
  have c3 : (C.branches v).card = 3 := by have := card3 C v; omega
  have : ∃ j ∈ C.branches v, C.comp (C.σ j) ≠ v := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_involution (s := C.branches v) (f := fun _ => (1 : ZMod 2))
      (fun a _ => C.σ a) (fun _ _ => by decide) (fun a _ _ => C.σ_ne a)
      (fun a ha => (mem_br C).2 (hcon a ha)) (fun a _ => C.σ_σ a)
    rw [Finset.sum_const, c3] at this
    revert this; decide
  obtain ⟨j, hj, hj2⟩ := this
  refine ⟨(C.branches v).erase j, Finset.erase_subset _ _, ?_, fun h h1 h2 => ?_⟩
  · rw [Finset.card_erase_of_mem hj]
    have := deg3 C n hn v; omega
  · refine Finset.mem_erase.2 ⟨?_, (mem_br C).2 h1⟩
    rintro rfl; exact hj2 h2

noncomputable def Q (T : Finset H) : k[X] := ∏ h ∈ T, (X - Polynomial.C (C.pos h))

lemma Q_monic (T : Finset H) : (Q C T).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma Q_deg (T : Finset H) : (Q C T).natDegree = T.card := by
  unfold Q
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp

lemma Q_zero {T : Finset H} {h : H} (hh : h ∈ T) : (Q C T).eval (C.pos h) = 0 := by
  unfold Q; rw [eval_prod]; exact Finset.prod_eq_zero hh (by simp)

lemma Q_ne {T : Finset H} {z : k} (hh : ∀ h ∈ T, z ≠ C.pos h) : (Q C T).eval z ≠ 0 := by
  unfold Q; rw [eval_prod, Finset.prod_ne_zero_iff]
  intro h hT; simpa [sub_eq_zero] using hh h hT

lemma Q_der {v : V} {T : Finset H} (hT : T ⊆ C.branches v) {h : H} (hh : h ∈ T) :
    (derivative (Q C T)).eval (C.pos h) ≠ 0 := by
  have : Q C T = (X - Polynomial.C (C.pos h)) * Q C (T.erase h) :=
    (Finset.mul_prod_erase T _ hh).symm
  rw [this, derivative_mul]
  have h2 : (Q C (T.erase h)).eval (C.pos h) ≠ 0 := by
    apply Q_ne
    intro j hj hp
    rw [Finset.mem_erase] at hj
    exact hj.1 (C.pos_injective _ _ (((mem_br C).1 (hT hj.2)).trans
      ((mem_br C).1 (hT hh)).symm) hp.symm)
  simpa using h2

lemma coeff_top (T : Finset H) (z : k) (d : ℕ) (hd : T.card ≤ d) :
    (Q C T * (X - Polynomial.C z) ^ (d - T.card)).natDegree = d ∧
    (Q C T * (X - Polynomial.C z) ^ (d - T.card)).coeff d = 1 := by
  have m := (Q_monic C T).mul ((monic_X_sub_C z).pow (d - T.card))
  have e : (Q C T * (X - Polynomial.C z) ^ (d - T.card)).natDegree = d := by
    rw [(Q_monic C T).natDegree_mul ((monic_X_sub_C z).pow _), Q_deg,
      (monic_X_sub_C z).natDegree_pow, natDegree_X_sub_C]; omega
  refine ⟨e, ?_⟩
  have := m.coeff_natDegree
  rwa [e] at this

lemma h1 (hn : 2 ≤ n) : C.H1Vanishes n := by
  intro f hf
  choose q m hq using hf
  let M : V → k[X] := fun v => Q C (C.branches v) ^ m v
  have hM : ∀ v, (M v).Monic := fun v => (Q_monic C _).pow _
  have hq' : ∀ v, f v = algebraMap k[X] (RatFunc k) (q v) / algebraMap k[X] (RatFunc k) (M v) := by
    intro v; rw [hq v]; simp only [M, Q, map_pow]
  have hM0 : ∀ v, algebraMap k[X] (RatFunc k) (M v) ≠ 0 := fun v =>
    RatFunc.algebraMap_ne_zero (hM v).ne_zero
  obtain ⟨r, hr, hr2⟩ := interp C (fun h => -((q (C.comp h) /ₘ M (C.comp h)).eval (C.pos h)))
  let a : V → k[X] := fun v => q v /ₘ M v + r v
  let R : V → k[X] := fun v => r v * M v - q v %ₘ M v
  have key : ∀ v, algebraMap k[X] (RatFunc k) (a v) - f v =
      algebraMap k[X] (RatFunc k) (R v) / algebraMap k[X] (RatFunc k) (M v) := by
    intro v
    rw [hq' v, eq_div_iff (hM0 v), sub_mul, div_mul_cancel₀ _ (hM0 v), ← map_mul, ← map_sub]
    congr 1
    have := modByMonic_add_div (q v) (M v)
    simp only [a, R]
    linear_combination this
  refine ⟨fun v => algebraMap k[X] (RatFunc k) (a v),
    fun v => algebraMap k[X] (RatFunc k) (a v) - f v, ⟨a, ?_, fun v => rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · apply glues_zero
    intro h; simp only [a, eval_add, hr2]; ring
  · intro v
    refine ⟨R v, m v, (key v).trans ?_⟩
    simp only [M, Q, map_pow]
  · intro v
    dsimp only
    rw [key]
    by_cases hR : R v = 0
    · left; rw [hR]; simp
    right
    rw [div_eq_mul_inv, RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero hR)
      (inv_ne_zero (hM0 v)), RatFunc.intDegree_inv, RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial]
    have h1 : (R v).natDegree ≤ C.deg n v + (M v).natDegree := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        have := hr v; have := deg2 C n hn v; omega
      · exact (natDegree_modByMonic_le _ (hM v)).trans (by omega)
    omega
  · funext v; simp

lemma value_congr {p p' : V → k[X]} {v : V} (h : p v = p' v) (x : Option k) :
    C.value n p v x = C.value n p' v x := by cases x <;> simp [value, h]

lemma slope_congr {p p' : V → k[X]} {v : V} (h : p v = p' v) (x : Option k) :
    C.slope n p v x = C.slope n p' v x := by cases x <;> simp [StableGluing.slope, h]

lemma interp0 (hn : 3 ≤ n) (e : H → k) (v : V) (x : Option k) (hx : C.IsSmoothPoint v x) :
    ∃ p : V → k[X], (∀ v, (p v).natDegree ≤ C.deg n v) ∧
      (∀ h, (p (C.comp h)).eval (C.pos h) = e h) ∧ C.value n p v x = 0 := by
  cases x with
  | none =>
    obtain ⟨r, hr, hr2⟩ := interp C e
    have hd : ∀ w, (r w).natDegree < C.deg n w := fun w => (hr w).trans_le (deg3 C n hn w)
    exact ⟨r, fun w => (hd w).le, hr2, coeff_eq_zero_of_natDegree_lt (hd v)⟩
  | some z =>
    obtain ⟨r, hr, hr2⟩ := interp C (fun h => if C.comp h = v then e h / (C.pos h - z) else e h)
    refine ⟨Function.update r v (r v * (X - Polynomial.C z)), fun w => ?_, fun h => ?_, ?_⟩
    · have h1 := hr w
      have h2 := deg3 C n hn w
      by_cases hw : w = v
      · subst hw
        rw [Function.update_self]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_X_sub_C]; omega
      · rw [Function.update_of_ne hw]; omega
    · have h1 := hr2 h
      by_cases hw : C.comp h = v
      · have h3 : C.pos h - z ≠ 0 := by
          intro h0; exact hx h hw (by rw [sub_eq_zero.mp h0])
        rw [if_pos hw, hw] at h1
        rw [hw, Function.update_self, eval_mul, h1]
        simp [div_mul_cancel₀ _ h3]
      · rw [if_neg hw] at h1
        rw [Function.update_of_ne hw, h1]
    · simp [value]

lemma node_section (h : H) (p : V → k[X]) (hd : ∀ v, (p v).natDegree ≤ C.deg n v)
    (hp : ∀ g, (p (C.comp g)).eval (C.pos g) =
      (if g = h then 1 else if g = C.σ h then (-1) ^ n else 0) * D C n g) : C.IsSection n p := by
  refine ⟨hd, fun g => ?_⟩
  rw [lead_eq, lead_eq, hp, hp, mul_div_cancel_right₀ _ (D_ne C n _),
    mul_div_cancel_right₀ _ (D_ne C n _)]
  by_cases h1 : g = h
  · subst h1; rw [if_pos rfl, if_neg (C.σ_ne g), if_pos rfl, sgn]
  by_cases h2 : g = C.σ h
  · subst h2; rw [if_neg h1, if_pos rfl, C.σ_σ, if_pos rfl, mul_one]
  have h3 : C.σ g ≠ h := by rintro rfl; exact h2 (C.σ_σ g).symm
  have h4 : C.σ g ≠ C.σ h := by
    intro h5; apply h1; rw [← C.σ_σ g, h5, C.σ_σ]
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, mul_zero]

lemma single_section (hn : 3 ≤ n) (w : V) (q : k[X]) (hq : q.natDegree ≤ C.deg n w)
    (h0 : ∀ h, C.comp h = w → q.eval (C.pos h) = 0) :
    C.IsSection n (Function.update (fun _ => 0) w q) := by
  refine ⟨fun v => ?_, glues_zero C n _ fun h => ?_⟩
  · by_cases hw : v = w
    · subst hw; simpa using hq
    · simp [Function.update_of_ne hw]
  · by_cases hw : C.comp h = w
    · rw [hw, Function.update_self]; exact h0 h hw
    · simp [Function.update_of_ne hw]

lemma sepP (hn : 3 ≤ n) : C.SeparatesPoints n := by
  rintro ⟨v, x⟩ ⟨w, y⟩ hne
  dsimp only
  by_cases hy : C.IsSmoothPoint w y
  · by_cases hx : v = w ∧ C.IsSmoothPoint v x
    · obtain ⟨rfl, hx⟩ := hx
      obtain ⟨T, hT, hc, hs⟩ := exT C n hn v
      suffices hh : ∃ q : k[X], q.natDegree ≤ C.deg n v ∧ (∀ h ∈ T, q.eval (C.pos h) = 0) ∧
          C.value n (fun _ => q) v x = 0 ∧ C.value n (fun _ => q) v y ≠ 0 by
        obtain ⟨q, q1, q2, q3, q4⟩ := hh
        obtain ⟨p, p1, p2⟩ := extend C n (by omega) v q q1 fun h a b => q2 h (hs h a b)
        refine ⟨p, p1, ?_, ?_⟩
        · rwa [value_congr C n (p' := fun _ => q) p2]
        · rwa [value_congr C n (p' := fun _ => q) p2]
      cases x with
      | none =>
        cases y with
        | none => exact absurd (Or.inl rfl) hne
        | some z =>
          have hd : (Q C T).natDegree < C.deg n v := by rw [Q_deg]; omega
          refine ⟨Q C T, hd.le, fun h hh => Q_zero C hh,
            coeff_eq_zero_of_natDegree_lt hd, Q_ne C ?_⟩
          intro h hh e
          exact hy h ((mem_br C).1 (hT hh)) (by rw [e])
      | some z =>
        cases y with
        | none =>
          obtain ⟨t1, t2⟩ := coeff_top C T z (C.deg n v) (by omega)
          refine ⟨_, t1.le, fun h hh => by rw [eval_mul, Q_zero C hh, zero_mul], ?_, ?_⟩
          · have : C.deg n v - T.card ≠ 0 := by omega
            simp [value, this]
          · simp only [value]; rw [t2]; exact one_ne_zero
        | some z' =>
          refine ⟨Q C T * (X - Polynomial.C z), ?_, fun h hh => by rw [eval_mul, Q_zero C hh, zero_mul],
            by simp [value], ?_⟩
          · refine natDegree_mul_le.trans ?_
            rw [Q_deg, natDegree_X_sub_C]; exact hc
          · simp only [value, eval_mul]
            refine mul_ne_zero (Q_ne C ?_) ?_
            · intro h hh e
              exact hy h ((mem_br C).1 (hT hh)) (by rw [e])
            · simp only [eval_sub, eval_X, eval_C]
              intro h0
              exact hne (Or.inl (by rw [sub_eq_zero.mp h0]))
    · have hd := deg3 C n hn w
      suffices hh : ∃ q : k[X], q.natDegree ≤ C.deg n w ∧
          (∀ h, C.comp h = w → q.eval (C.pos h) = 0) ∧ C.value n (fun _ => q) w y ≠ 0 by
        obtain ⟨q, q1, q2, q3⟩ := hh
        refine ⟨_, single_section C n hn w q q1 q2, ?_, ?_⟩
        · by_cases hv : v = w
          · subst hv
            have : ¬ C.IsSmoothPoint v x := fun h => hx ⟨rfl, h⟩
            unfold IsSmoothPoint at this
            push Not at this
            obtain ⟨h, h1, rfl⟩ := this
            simpa [value] using q2 h h1
          · rw [value_congr C n (p' := fun _ => 0) (Function.update_of_ne hv _ _)]
            cases x <;> simp [value]
        · rwa [value_congr C n (p' := fun _ => q) (Function.update_self ..)]
      cases y with
      | none =>
        obtain ⟨t1, t2⟩ := coeff_top C (C.branches w) 0 (C.deg n w) hd
        refine ⟨_, t1.le, fun h hh => by rw [eval_mul, Q_zero C ((mem_br C).2 hh), zero_mul], ?_⟩
        simp only [value]; rw [t2]; exact one_ne_zero
      | some z =>
        refine ⟨Q C (C.branches w), by rw [Q_deg]; exact hd,
          fun h hh => Q_zero C ((mem_br C).2 hh), Q_ne C ?_⟩
        intro h hh e
        exact hy h ((mem_br C).1 hh) (by rw [e])
  · unfold IsSmoothPoint at hy
    push Not at hy
    obtain ⟨h, rfl, rfl⟩ := hy
    let e : H → k := fun g => (if g = h then 1 else if g = C.σ h then (-1) ^ n else 0) * D C n g
    have fin : ∀ p : V → k[X], (∀ g, (p (C.comp g)).eval (C.pos g) = e g) →
        C.value n p (C.comp h) (some (C.pos h)) ≠ 0 := by
      intro p hp
      simp only [value]
      rw [hp h]; simp [e, D_ne]
    by_cases hx : C.IsSmoothPoint v x
    · obtain ⟨p, p1, p2, p3⟩ := interp0 C n hn e v x hx
      exact ⟨p, node_section C n h p p1 p2, p3, fin p p2⟩
    · unfold IsSmoothPoint at hx
      push Not at hx
      obtain ⟨g, rfl, rfl⟩ := hx
      obtain ⟨p, p1, p2⟩ := interp C e
      refine ⟨p, node_section C n h p (fun v => ?_) p2, ?_, fin p p2⟩
      · exact (p1 v).le.trans (deg3 C n hn v)
      · simp only [value]
        rw [p2 g]
        have g1 : g ≠ h := by rintro rfl; exact hne (Or.inl rfl)
        have g2 : g ≠ C.σ h := by
          rintro rfl; exact hne (Or.inr ⟨C.σ h, rfl, by rw [C.σ_σ]⟩)
        simp [e, g1, g2]

lemma sepT (hn : 3 ≤ n) : C.SeparatesTangents n := by
  constructor
  · intro v z hz
    obtain ⟨T, hT, hc, hs⟩ := exT C n hn v
    suffices hh : ∃ q : k[X], q.natDegree ≤ C.deg n v ∧ (∀ h ∈ T, q.eval (C.pos h) = 0) ∧
        C.value n (fun _ => q) v z = 0 ∧ C.slope n (fun _ => q) v z ≠ 0 by
      obtain ⟨q, q1, q2, q3, q4⟩ := hh
      obtain ⟨p, p1, p2⟩ := extend C n (by omega) v q q1 fun h a b => q2 h (hs h a b)
      refine ⟨p, p1, ?_, ?_⟩
      · rwa [value_congr C n (p' := fun _ => q) p2]
      · rwa [slope_congr C n (p' := fun _ => q) p2]
    cases z with
    | none =>
      obtain ⟨t1, t2⟩ := coeff_top C T 0 (C.deg n v - 1) (by omega)
      have hd := t1.trans_lt (show C.deg n v - 1 < C.deg n v by omega)
      refine ⟨_, hd.le, fun h hh => by rw [eval_mul, Q_zero C hh, zero_mul],
        coeff_eq_zero_of_natDegree_lt hd, ?_⟩
      simp only [StableGluing.slope]; rw [t2]; exact one_ne_zero
    | some z =>
      refine ⟨Q C T * (X - Polynomial.C z), ?_, fun h hh => by rw [eval_mul, Q_zero C hh, zero_mul],
        by simp [value], ?_⟩
      · refine natDegree_mul_le.trans ?_
        rw [Q_deg, natDegree_X_sub_C]; exact hc
      · have : (Q C T).eval z ≠ 0 := Q_ne C fun h hh e =>
          hz h ((mem_br C).1 (hT hh)) (by rw [e])
        simpa [StableGluing.slope, derivative_mul] using this
  · intro h α β
    by_cases hv : C.comp (C.σ h) = C.comp h
    · obtain ⟨T, hT, hc, hs⟩ := exT C n hn (C.comp h)
      have m1 : h ∈ T := hs h rfl hv
      have m2 : C.σ h ∈ T := hs _ hv (by rw [C.σ_σ])
      have d1 := Q_der C hT m1
      have d2 := Q_der C hT m2
      have hab : C.pos h - C.pos (C.σ h) ≠ 0 := fun h0 =>
        C.σ_ne h (C.pos_injective _ _ hv (sub_eq_zero.mp h0).symm)
      have za := Q_zero C m1
      have zb := Q_zero C m2
      obtain ⟨L, Ld, La, Lb⟩ : ∃ L : k[X], L.natDegree ≤ 1 ∧
          L.eval (C.pos h) = α / (derivative (Q C T)).eval (C.pos h) ∧
          L.eval (C.pos (C.σ h)) = β / (derivative (Q C T)).eval (C.pos (C.σ h)) := by
        generalize α / (derivative (Q C T)).eval (C.pos h) = A
        generalize β / (derivative (Q C T)).eval (C.pos (C.σ h)) = B
        refine ⟨Polynomial.C ((A - B) / (C.pos h - C.pos (C.σ h))) * X +
          Polynomial.C (A - (A - B) / (C.pos h - C.pos (C.σ h)) * C.pos h),
          natDegree_linear_le, by simp, ?_⟩
        simp only [eval_add, eval_mul, eval_C, eval_X]
        have := div_mul_cancel₀ (A - B) hab
        linear_combination -this
      obtain ⟨p, p1, p2⟩ := extend C n (by omega) (C.comp h) (Q C T * L) (by
        refine natDegree_mul_le.trans ?_
        rw [Q_deg]; omega) (fun g g1 g2 => by rw [eval_mul, Q_zero C (hs g g1 g2), zero_mul])
      refine ⟨p, p1, ?_, ?_, ?_, ?_⟩
      · simp only [value]; rw [p2, eval_mul, za, zero_mul]
      · simp only [value]; rw [hv, p2, eval_mul, zb, zero_mul]
      · simp only [StableGluing.slope]
        rw [p2, derivative_mul, eval_add, eval_mul, eval_mul, za, La, zero_mul, add_zero]
        exact mul_div_cancel₀ _ d1
      · simp only [StableGluing.slope]
        rw [hv, p2, derivative_mul, eval_add, eval_mul, eval_mul, zb, Lb, zero_mul, add_zero]
        exact mul_div_cancel₀ _ d2
    · let c : V → k := fun v => if v = C.comp h
        then α / (derivative (Q C (C.branches (C.comp h)))).eval (C.pos h)
        else β / (derivative (Q C (C.branches (C.comp (C.σ h))))).eval (C.pos (C.σ h))
      have hz : ∀ g, (Polynomial.C (c (C.comp g)) * Q C (C.branches (C.comp g))).eval (C.pos g) = 0 := by
        intro g; rw [eval_mul, Q_zero C ((mem_br C).2 rfl), mul_zero]
      refine ⟨fun v => Polynomial.C (c v) * Q C (C.branches v), ⟨fun v => ?_, glues_zero C n _ hz⟩,
        hz h, hz _, ?_, ?_⟩
      · refine (natDegree_C_mul_le _ _).trans ?_
        rw [Q_deg]; exact deg3 C n hn v
      · have := Q_der C (subset_refl (C.branches (C.comp h))) ((mem_br C).2 rfl)
        simp only [StableGluing.slope, derivative_C_mul, eval_mul, eval_C, c, if_true]
        exact div_mul_cancel₀ _ this
      · have := Q_der C (subset_refl (C.branches (C.comp (C.σ h)))) ((mem_br C).2 rfl)
        simp only [StableGluing.slope, derivative_C_mul, eval_mul, eval_C, c, if_neg hv]
        exact div_mul_cancel₀ _ this

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_215141.main := by
  intro k V H _ _ _ _ _ C n
  exact ⟨fun hn => OMA_Helpers.h1 C n hn,
    fun hn => ⟨OMA_Helpers.sepP C n hn, OMA_Helpers.sepT C n hn⟩⟩
