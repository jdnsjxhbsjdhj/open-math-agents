import OMAStatements.S_mo_309740

open OMA.S_mo_309740 MvPolynomial

namespace BalancedAux

/-- Product of an edge function along a walk. -/
def wp {V M : Type} [CommGroup M] {G : SimpleGraph V} (g : V → V → M) :
    {u v : V} → G.Walk u v → M
  | _, _, .nil => 1
  | u, _, .cons (v := w) _ p => g u w * wp g p

theorem wp_append {V M : Type} [CommGroup M] {G : SimpleGraph V} (g : V → V → M) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : wp g (p.append q) = wp g p * wp g q := by
  induction p with
  | nil => simp [wp]
  | cons h p ih => simp [wp, ih, mul_assoc]

/-- On a tree every antisymmetric edge function is a coboundary. -/
theorem potential {V M : Type} [CommGroup M] {G : SimpleGraph V} (hG : G.IsTree)
    (g : V → V → M) (hg : ∀ v w, g w v = (g v w)⁻¹) :
    ∃ c : V → M, ∀ v w, G.Adj v w → c w = c v * g v w := by
  classical
  obtain ⟨root⟩ := hG.connected.nonempty
  choose f hf hu using hG.existsUnique_path root
  refine ⟨fun w => wp g (f w), fun v w h => ?_⟩
  change wp g (f w) = wp g (f v) * g v w
  by_cases hw : w ∈ (f v).support
  · have h1 : (f v).takeUntil w hw = f w := hu w _ ((hf v).takeUntil hw)
    have h3 : (SimpleGraph.Walk.cons h.symm SimpleGraph.Walk.nil : G.Walk w v).IsPath := by
      simp [h.ne']
    have h2 : (f v).dropUntil w hw = SimpleGraph.Walk.cons h.symm SimpleGraph.Walk.nil :=
      (hG.existsUnique_path w v).unique ((hf v).dropUntil hw) h3
    have h4 := congrArg (wp g) ((f v).take_spec hw)
    rw [wp_append, h1, h2] at h4
    simp only [wp, mul_one] at h4
    rw [hg v w] at h4
    rw [← h4, inv_mul_cancel_right]
  · have h1 : (f v).concat h = f w := hu w _ ((hf v).concat hw h)
    rw [← h1, SimpleGraph.Walk.concat_eq_append, wp_append]
    simp [wp]

variable {K : Type} [Field K]

theorem eval_lin (x : Fin 2 → K) (q : P1 K) :
    eval x (lin q) = q.rep 0 * x 1 - q.rep 1 * x 0 := by
  simp [lin]

theorem eq_of_eval_lin (x : Fin 2 → K) (hx : x ≠ 0) (q : P1 K) (h : eval x (lin q) = 0) :
    q = Projectivization.mk K x hx := by
  rw [eval_lin] at h
  rw [← q.mk_rep, Projectivization.mk_eq_mk_iff']
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro h1
      apply hx
      funext i
      fin_cases i
      · exact h0
      · exact h1
    have hq : q.rep 0 = 0 := by
      rw [h0, mul_zero, sub_zero] at h
      exact (mul_eq_zero.1 h).resolve_right h1
    refine ⟨q.rep 1 / x 1, ?_⟩
    funext i
    fin_cases i
    · simp [h0, hq]
    · simp [h1]
  · refine ⟨q.rep 0 / x 0, ?_⟩
    funext i
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h

theorem eval_divForm_ne (x : Fin 2 → K) (hx : x ≠ 0) (D : Multiset (P1 K))
    (h : Projectivization.mk K x hx ∉ D) : eval x (divForm D) ≠ 0 := by
  induction D using Multiset.induction_on with
  | empty => simp [divForm]
  | cons a s ih =>
    rw [Multiset.mem_cons, not_or] at h
    have e : divForm (a ::ₘ s) = lin a * divForm s := by simp [divForm]
    rw [e, map_mul]
    exact mul_ne_zero (fun h0 => h.1 (eq_of_eval_lin x hx a h0).symm) (ih h.2)

theorem eval_divForm_rep_ne (p : P1 K) (D : Multiset (P1 K)) (h : p ∉ D) :
    eval p.rep (divForm D) ≠ 0 :=
  eval_divForm_ne p.rep p.rep_nonzero D (by rwa [p.mk_rep])

theorem lin_homog (q : P1 K) : (lin q).IsHomogeneous 1 := by
  have h : ∀ (a : K) (i : Fin 2), (C a * X i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    intro a i
    simpa using (isHomogeneous_C (Fin 2) a).mul (isHomogeneous_X K i)
  exact (h _ _).sub (h _ _)

theorem lin_ne (q : P1 K) : lin q ≠ 0 := by
  intro h
  apply q.rep_nonzero
  have h1 := eval_lin ![0, 1] q
  have h2 := eval_lin ![1, 0] q
  rw [h] at h1 h2
  simp at h1 h2
  funext i
  fin_cases i
  · exact h1.symm
  · exact h2

theorem divForm_homog (D : Multiset (P1 K)) : (divForm D).IsHomogeneous D.card := by
  induction D using Multiset.induction_on with
  | empty => simpa [divForm] using isHomogeneous_one (Fin 2) K
  | cons a s ih =>
    have e : divForm (a ::ₘ s) = lin a * divForm s := by simp [divForm]
    rw [e, Multiset.card_cons, add_comm]
    exact (lin_homog a).mul ih

theorem divForm_ne (D : Multiset (P1 K)) : divForm D ≠ 0 := by
  unfold divForm
  intro h
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
  obtain ⟨q, _, hq⟩ := h
  exact lin_ne q hq

theorem assoc_iff (F P : MvPolynomial (Fin 2) K) :
    Associated F P ↔ ∃ c : Kˣ, F = C (c : K) * P := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h.symm
    obtain ⟨c, hc, hcu⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
    refine ⟨hc.unit, ?_⟩
    rw [← hu, hcu, mul_comm]
    rfl
  · rintro ⟨c, rfl⟩
    refine Associated.symm ⟨Units.map (C : K →+* MvPolynomial (Fin 2) K).toMonoidHom c, ?_⟩
    rw [mul_comm]
    rfl

theorem C_unit_ne (c : Kˣ) : (C (c : K) : MvPolynomial (Fin 2) K) ≠ 0 := by
  rw [Ne, C_eq_zero]
  exact c.ne_zero

theorem homog_C_mul {n : ℕ} (a : K) {F : MvPolynomial (Fin 2) K} (h : F.IsHomogeneous n) :
    (C a * F).IsHomogeneous n := by
  simpa using (isHomogeneous_C (Fin 2) a).mul h

theorem walk_prop {V : Type} {G : SimpleGraph V} {ι : Type} (u : V → ι → Kˣ)
    (h : ∀ v w, G.Adj v w → ∃ s : Kˣ, ∀ i, u w i = s * u v i) {x y : V} (p : G.Walk x y) :
    ∃ s : Kˣ, ∀ i, u y i = s * u x i := by
  induction p with
  | nil => exact ⟨1, fun i => (one_mul _).symm⟩
  | cons hadj p ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨s', hs'⟩ := h _ _ hadj
    exact ⟨s * s', fun i => by rw [hs, hs', mul_assoc]⟩

theorem card_eq {V : Type} {r : ℕ} {T : LineTree K V} {d : V → ℕ}
    {F : V → Fin (r + 1) → MvPolynomial (Fin 2) K} {D : V → Fin (r + 1) → Multiset (P1 K)}
    (hF : IsMap T d F) (hD : HasDivisors F D) (v : V) (i : Fin (r + 1)) :
    (D v i).card = d v := by
  obtain ⟨c, hc⟩ := (assoc_iff _ _).1 (hD v i)
  have h1 : (F v i).IsHomogeneous (D v i).card := by
    rw [hc]
    exact homog_C_mul _ (divForm_homog _)
  refine h1.inj_right (hF.homog v i) ?_
  rw [hc]
  exact mul_ne_zero (C_unit_ne c) (divForm_ne _)

theorem exists_map {V : Type} {r : ℕ} (T : LineTree K V)
    (D : V → Fin (r + 1) → Multiset (P1 K))
    (hnode : ∀ v w, T.graph.Adj v w → ∀ i, T.node v w ∉ D v i)
    (hbp : ∀ v p, ∃ i, p ∉ D v i)
    (hbal : ∀ v i j, (D v i).card = (D v j).card) :
    ∃ (d : V → ℕ) (F : V → Fin (r + 1) → MvPolynomial (Fin 2) K),
      IsMap T d F ∧ HasDivisors F D := by
  classical
  let e : V → V → Fin (r + 1) → Kˣ := fun v w i =>
    if h : eval (T.node v w).rep (divForm (D v i)) ≠ 0 then Units.mk0 _ h else 1
  have he : ∀ v w, T.graph.Adj v w → ∀ i,
      ((e v w i : Kˣ) : K) = eval (T.node v w).rep (divForm (D v i)) := by
    intro v w h i
    have h0 := eval_divForm_rep_ne _ _ (hnode v w h i)
    simp only [e, dif_pos h0, Units.val_mk0]
  obtain ⟨c, hc⟩ := potential T.isTree (fun v w => e v w / e w v)
    (fun v w => (inv_div _ _).symm)
  refine ⟨fun v => (D v 0).card, fun v i => C ((c v i : Kˣ) : K) * divForm (D v i), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro v i
      rw [hbal v 0 i]
      exact homog_C_mul _ (divForm_homog _)
    · intro v x hx
      obtain ⟨i, hi⟩ := hbp v (Projectivization.mk K x hx)
      refine ⟨i, ?_⟩
      rw [map_mul, eval_C]
      exact mul_ne_zero (c v i).ne_zero (eval_divForm_ne x hx _ hi)
    · intro v w h
      refine ⟨1, fun i => ?_⟩
      rw [map_mul, map_mul, eval_C, eval_C, ← he v w h i, ← he w v h.symm i]
      have h1 : c w i = c v i * (e v w i / e w v i) := congrFun (hc v w h) i
      have h2 : c v i * e v w i = c w i * e w v i := by
        rw [h1, mul_assoc, div_mul_cancel]
      rw [Units.val_one, one_mul]
      exact_mod_cast congrArg Units.val h2
  · intro v i
    exact (assoc_iff _ _).2 ⟨c v i, rfl⟩

theorem act_isMap {V : Type} {r : ℕ} {T : LineTree K V} {d : V → ℕ}
    {F : V → Fin (r + 1) → MvPolynomial (Fin 2) K} (hF : IsMap T d F)
    (t : Fin (r + 1) → Kˣ) : IsMap T d (act t F) := by
  refine ⟨fun v i => homog_C_mul _ (hF.homog v i), ?_, ?_⟩
  · intro v x hx
    obtain ⟨i, hi⟩ := hF.basePointFree v x hx
    refine ⟨i, ?_⟩
    change eval x (C (t i : K) * F v i) ≠ 0
    rw [map_mul, eval_C]
    exact mul_ne_zero (t i).ne_zero hi
  · intro v w h
    obtain ⟨μ, hμ⟩ := hF.glue v w h
    refine ⟨μ, fun i => ?_⟩
    change eval (T.node v w).rep (C (t i : K) * F v i) =
      (μ : K) * eval (T.node w v).rep (C (t i : K) * F w i)
    rw [map_mul, map_mul, eval_C, eval_C, hμ i]
    ring

theorem act_div {V : Type} {r : ℕ}
    {F : V → Fin (r + 1) → MvPolynomial (Fin 2) K} {D : V → Fin (r + 1) → Multiset (P1 K)}
    (hD : HasDivisors F D) (t : Fin (r + 1) → Kˣ) : HasDivisors (act t F) D := by
  intro v i
  exact ((assoc_iff _ _).2 ⟨t i, rfl⟩ : Associated (act t F v i) (F v i)).trans (hD v i)

theorem unique_map {V : Type} {r : ℕ} {T : LineTree K V}
    {D : V → Fin (r + 1) → Multiset (P1 K)}
    (hnode : ∀ v w, T.graph.Adj v w → ∀ i, T.node v w ∉ D v i)
    {d d' : V → ℕ} {F F' : V → Fin (r + 1) → MvPolynomial (Fin 2) K}
    (hF : IsMap T d F) (hD : HasDivisors F D) (hF' : IsMap T d' F') (hD' : HasDivisors F' D) :
    ∃ t : Fin (r + 1) → Kˣ, SameMap (act t F) F' := by
  choose a ha using fun v i => (assoc_iff _ _).1 (hD v i)
  choose b hb using fun v i => (assoc_iff _ _).1 (hD' v i)
  obtain ⟨root⟩ := T.isTree.connected.nonempty
  have key : ∀ v w, T.graph.Adj v w →
      ∃ s : Kˣ, ∀ i, b w i / a w i = s * (b v i / a v i) := by
    intro v w h
    obtain ⟨μ, hμ⟩ := hF.glue w v h.symm
    obtain ⟨ν, hν⟩ := hF'.glue w v h.symm
    refine ⟨ν / μ, fun i => ?_⟩
    have h1 := hμ i
    have h2 := hν i
    rw [ha, ha v i, map_mul, map_mul, eval_C, eval_C] at h1
    rw [hb, hb v i, map_mul, map_mul, eval_C, eval_C] at h2
    have n1 := eval_divForm_rep_ne _ _ (hnode w v h.symm i)
    have n2 := eval_divForm_rep_ne _ _ (hnode v w h i)
    generalize eval (T.node w v).rep (divForm (D w i)) = p at h1 h2 n1
    generalize eval (T.node v w).rep (divForm (D v i)) = q at h1 h2 n2
    apply Units.ext
    push_cast
    have a1 := (a w i).ne_zero
    have a2 := (a v i).ne_zero
    have a3 := μ.ne_zero
    rw [div_mul_div_comm, div_eq_div_iff a1 (mul_ne_zero a3 a2)]
    apply mul_right_cancel₀ (mul_ne_zero n1 n2)
    linear_combination (μ : K) * (a v i : K) * q * h2 - (ν : K) * (b v i : K) * q * h1
  refine ⟨fun i => b root i / a root i, fun v => ?_⟩
  obtain ⟨p⟩ := T.isTree.connected.preconnected root v
  obtain ⟨s, hs⟩ := walk_prop (fun v i => b v i / a v i) key p
  refine ⟨s, fun i => ?_⟩
  have h1 : b v i = s * (b root i / a root i) * a v i := by
    rw [← hs i, div_mul_cancel]
  change F' v i = C (s : K) * (C ((b root i / a root i : Kˣ) : K) * F v i)
  rw [hb, ha v i, h1]
  simp only [Units.val_mul, map_mul, mul_assoc]

end BalancedAux

open BalancedAux in
theorem OMA.solution : type_of% @OMA.S_mo_309740.main := by
  intro K _ _ V _ r T D hnode hbp
  refine ⟨⟨?_, exists_map T D hnode hbp⟩, ?_⟩
  · rintro ⟨d, F, hF, hD⟩ v i j
    rw [card_eq hF hD, card_eq hF hD]
  · intro d F hF hD
    refine ⟨card_eq hF hD, fun t => ⟨act_isMap hF t, act_div hD t⟩,
      fun d' F' hF' hD' => unique_map hnode hF hD hF' hD', fun t => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨root⟩ := T.isTree.connected.nonempty
      obtain ⟨s, hs⟩ := h root
      refine ⟨s, fun i => ?_⟩
      have h1 : C (t i : K) * F root i = C (s : K) * F root i := hs i
      have h2 : F root i ≠ 0 := by
        obtain ⟨c, hc⟩ := (assoc_iff _ _).1 (hD root i)
        rw [hc]
        exact mul_ne_zero (C_unit_ne c) (divForm_ne _)
      exact Units.ext (C_injective _ _ (mul_right_cancel₀ h2 h1))
    · rintro ⟨s, hs⟩ v
      refine ⟨s, fun i => ?_⟩
      change C (t i : K) * F v i = _
      rw [hs i]
