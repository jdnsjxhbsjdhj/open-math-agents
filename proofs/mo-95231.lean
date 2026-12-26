import OMAStatements.S_mo_95231

open OMA.S_mo_95231 MeasureTheory

namespace OMA.P95231

abbrev Enum := ℕ → Option (List (ℕ × ℕ))

/-- Closure under a computable change of the indices. -/
structure Good (C : Enum → Prop) : Prop where
  map : ∀ (g : Enum) (e : ℕ → ℕ), Computable e → C g →
    C fun n => (g n).map (List.map fun q => (e q.1, q.2))

lemma good_comp : Good fun g => Computable g := by
  refine ⟨fun g e he hg => ?_⟩
  have h1 : Computable fun p : List (ℕ × ℕ) => p.map fun q => (e q.1, q.2) := by
    have h2 : Computable fun p : List (ℕ × ℕ) =>
        Nat.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun n r =>
          (p[n]?).casesOn r fun q => r ++ [(e q.1, q.2)]) p.length := by
      refine Computable.nat_rec (f := fun p : List (ℕ × ℕ) => p.length)
        (g := fun _ => ([] : List (ℕ × ℕ)))
        (h := fun (p : List (ℕ × ℕ)) (s : ℕ × List (ℕ × ℕ)) =>
          (p[s.1]?).casesOn s.2 fun q => s.2 ++ [(e q.1, q.2)])
        Computable.list_length (Computable.const _) ?_
      refine Computable.option_casesOn
        (o := fun a : List (ℕ × ℕ) × ℕ × List (ℕ × ℕ) => a.1[a.2.1]?)
        (f := fun a => a.2.2) (g := fun a q => a.2.2 ++ [(e q.1, q.2)]) ?_ ?_ ?_
      · exact Computable.list_getElem?.comp Computable.fst
          (Computable.fst.comp Computable.snd)
      · exact Computable.snd.comp Computable.snd
      · refine Computable.list_append.comp
          (Computable.snd.comp (Computable.snd.comp Computable.fst)) ?_
        refine Computable.list_cons.comp ?_ (Computable.const [])
        exact (he.comp (Computable.fst.comp Computable.snd)).pair
          (Computable.snd.comp Computable.snd)
    refine h2.of_eq fun p => ?_
    have key : ∀ n ≤ p.length, Nat.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun n r =>
          (p[n]?).casesOn r fun q => r ++ [(e q.1, q.2)]) n =
        (p.take n).map fun q => (e q.1, q.2) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have hn' : n < p.length := hn
        show (p[n]?).casesOn (motive := fun _ => List (ℕ × ℕ)) _ _ = _
        rw [ih (by omega), List.getElem?_eq_getElem hn', List.take_succ_eq_append_getElem hn',
          List.map_append]
        rfl
    rw [key p.length le_rfl, List.take_length]
  exact Computable.option_map hg (h1.comp Computable.snd).to₂

lemma pair_even (x y : Baire) (n : ℕ) : pair x y (2 * n) = x n := by
  simp [pair]

lemma pair_odd (x y : Baire) (n : ℕ) : pair x y (2 * n + 1) = y n := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [pair, h1, h2]

lemma reindex {C} (hC : Good C) (k : ℕ) : ∀ A ∈ Sig C k, ∀ e : ℕ → ℕ, Computable e →
    {x : Baire | (fun n => x (e n)) ∈ A} ∈ Sig C k := by
  induction k with
  | zero =>
    rintro _ ⟨g, hg, rfl⟩ e he
    refine ⟨_, hC.map g e he hg, ?_⟩
    ext x
    constructor
    · rintro ⟨n, p, hp, h⟩
      refine ⟨n, p.map fun q => (e q.1, q.2), by simp [hp], ?_⟩
      intro q hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact h q' hq'
    · rintro ⟨n, p, hp, h⟩
      obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.1 hp
      exact ⟨n, p', hp', fun q hq => h _ (List.mem_map.2 ⟨q, hq, rfl⟩)⟩
  | succ k ih =>
    rintro _ ⟨B, hB, rfl⟩ e he
    let e' : ℕ → ℕ := fun n => if n % 2 = 0 then 2 * e (n / 2) else n
    have he' : Computable e' := by
      have h1 : Computable fun n : ℕ => 2 * e (n / 2) :=
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp.comp
          (he.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp)
      have h2 : Computable fun n : ℕ => decide (n % 2 = 0) :=
        (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
          (Primrec.const 0)).decide.to_comp
      refine (Computable.cond h2 h1 Computable.id).of_eq fun n => ?_
      by_cases h : n % 2 = 0 <;> simp [e', h]
    refine ⟨{z | (fun n => z (e' n)) ∈ B}, ih _ hB e' he', ?_⟩
    ext x
    refine exists_congr fun y => ?_
    have : (fun n => pair x y (e' n)) = pair (fun n => x (e n)) y := by
      funext n
      by_cases h : n % 2 = 0
      · simp only [e', h, if_true, pair_even]
        simp [pair, h]
      · simp [e', h, pair]
    show _ ∈ B ↔ (fun n => pair x y (e' n)) ∈ B
    rw [this]

lemma universal (k : ℕ) : ∃ U ∈ Sig (fun g => Computable g) k, ∀ A ∈ Sig (fun _ => True) k,
    ∃ z, ∀ x, x ∈ A ↔ pair z x ∈ U := by
  induction k with
  | zero =>
    let f : List (ℕ × ℕ) → List (ℕ × ℕ) := List.map fun q => (2 * q.1 + 1, q.2)
    let g : Enum := fun m => (Encodable.decode (α := List (ℕ × ℕ)) m.unpair.2).map fun p =>
      (2 * m.unpair.1, Encodable.encode (some p)) :: f p
    have hf : Primrec f := by
      refine Primrec.list_map Primrec.id ?_
      exact ((Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.fst.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.snd)).to₂
    have hg : Primrec g := by
      refine Primrec.option_map (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair)) ?_
      refine Primrec.list_cons.comp ?_ (hf.comp Primrec.snd)
      exact (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))).pair
        (Primrec.encode.comp (Primrec.option_some.comp Primrec.snd))
    refine ⟨_, ⟨g, hg.to_comp, rfl⟩, ?_⟩
    rintro _ ⟨g', -, rfl⟩
    refine ⟨fun n => Encodable.encode (g' n), fun x => ?_⟩
    constructor
    · rintro ⟨n, p, hp, h⟩
      refine ⟨Nat.pair n (Encodable.encode p),
        (2 * n, Encodable.encode (some p)) :: f p, by simp [g], ?_⟩
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · show pair _ x (2 * n) = _
        rw [pair_even, hp]
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
        show pair _ x (2 * q'.1 + 1) = _
        rw [pair_odd]; exact h q' hq'
    · rintro ⟨m, l, hl, h⟩
      obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 hl
      have h1 : pair (fun n => Encodable.encode (g' n)) x (2 * m.unpair.1) =
        Encodable.encode (some p) := h (2 * m.unpair.1, _) List.mem_cons_self
      rw [pair_even] at h1
      refine ⟨m.unpair.1, p, Encodable.encode_injective h1, fun q hq => ?_⟩
      have h2 : pair (fun n => Encodable.encode (g' n)) x (2 * q.1 + 1) = q.2 :=
        h (2 * q.1 + 1, q.2) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨q, hq, rfl⟩))
      rwa [pair_odd] at h2
  | succ k ih =>
    obtain ⟨U, hU, hUA⟩ := ih
    let e : ℕ → ℕ := fun n => if n % 2 = 0 then 2 * n else
      if (n / 2) % 2 = 0 then 2 * (2 * (n / 2 / 2) + 1) else 2 * (n / 2 / 2) + 1
    have he : Computable e := by
      have h2 : Primrec fun n : ℕ => n / 2 := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
      have hm : PrimrecPred fun n : ℕ => n % 2 = 0 :=
        Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
      have hd : Primrec fun n : ℕ => 2 * n := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
      have ho : Primrec fun n : ℕ => 2 * (n / 2 / 2) + 1 :=
        Primrec.succ.comp (hd.comp (h2.comp h2))
      exact (Primrec.ite hm hd (Primrec.ite (hm.comp h2) (hd.comp ho) ho)).to_comp
    have hpair : ∀ z x y, (fun n => pair (pair z x) y (e n)) = pair z (pair x y) := by
      intro z x y
      funext n
      by_cases h : n % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
        simp only [e, h, if_true, pair_even]
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        have h2 : (2 * m + 1) / 2 = m := by omega
        rw [pair_odd]
        by_cases h' : m % 2 = 0
        · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i := ⟨m / 2, by omega⟩
          have h3 : 2 * i / 2 = i := by omega
          simp only [e, h, if_false, h2, h', if_true, h3, pair_even, pair_odd]
        · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 1 := ⟨m / 2, by omega⟩
          have h3 : (2 * i + 1) / 2 = i := by omega
          simp only [e, h, if_false, h2, h', h3, pair_odd]
    refine ⟨{w | ∃ y, pair w y ∈ {t : Baire | (fun n => t (e n)) ∈ U}ᶜ}, ⟨_, ?_, rfl⟩, ?_⟩
    · rw [compl_compl]; exact reindex good_comp k U hU e he
    · rintro _ ⟨B, hB, rfl⟩
      obtain ⟨z, hz⟩ := hUA _ hB
      refine ⟨z, fun x => exists_congr fun y => ?_⟩
      show _ ↔ ¬ (fun n => pair (pair z x) y (e n)) ∈ U
      rw [hpair, ← hz, Set.mem_compl_iff, not_not]


/-! ### Boldface sets and sections -/

/-- Substitution of constants and variables. -/
def sub (c : ℕ → ℕ ⊕ ℕ) (x : Baire) : Baire := fun n => Sum.elim id x (c n)

lemma sub_mem (k : ℕ) : ∀ A ∈ Bold k, ∀ c : ℕ → ℕ ⊕ ℕ, {x | sub c x ∈ A} ∈ Bold k := by
  classical
  induction k with
  | zero =>
    rintro _ ⟨g, -, rfl⟩ c
    let h : List (ℕ × ℕ) → List (ℕ × ℕ) := fun p => p.filterMap fun q =>
      Sum.elim (fun _ => none) (fun i => some (i, q.2)) (c q.1)
    let g' : Enum := fun n => (g n).bind fun p =>
      if ∀ q ∈ p, ∀ v, c q.1 = Sum.inl v → v = q.2 then some (h p) else none
    refine ⟨g', trivial, ?_⟩
    have key : ∀ (p : List (ℕ × ℕ)) (x : Baire), (∀ q ∈ p, sub c x q.1 = q.2) ↔
        (∀ q ∈ p, ∀ v, c q.1 = Sum.inl v → v = q.2) ∧ ∀ q ∈ h p, x q.1 = q.2 := by
      intro p x
      constructor
      · intro H
        refine ⟨fun q hq v hv => ?_, fun q hq => ?_⟩
        · have := H q hq
          simpa [sub, hv] using this
        · obtain ⟨r, hr, hrq⟩ := List.mem_filterMap.1 hq
          have := H r hr
          rcases hc : c r.1 with v | i
          · simp [hc] at hrq
          · simp only [hc, Sum.elim_inr, Option.some.injEq] at hrq
            subst hrq
            simpa [sub, hc] using this
      · rintro ⟨H1, H2⟩ q hq
        rcases hc : c q.1 with v | i
        · simpa [sub, hc] using H1 q hq v hc
        · have := H2 (i, q.2) (List.mem_filterMap.2 ⟨q, hq, by simp [hc]⟩)
          simpa [sub, hc] using this
    ext x
    constructor
    · rintro ⟨n, p, hp, H⟩
      have H' := (key p x).1 H
      refine ⟨n, h p, ?_, H'.2⟩
      show (g n).bind _ = _
      rw [hp, Option.bind_some, if_pos H'.1]
    · rintro ⟨n, p', hp', H⟩
      obtain ⟨p, hp, hpp⟩ := Option.bind_eq_some_iff.1 hp'
      split_ifs at hpp with h1
      rw [Option.some.injEq] at hpp
      subst hpp
      exact ⟨n, p, hp, (key p x).2 ⟨h1, H⟩⟩
  | succ k ih =>
    rintro _ ⟨B, hB, rfl⟩ c
    let c' : ℕ → ℕ ⊕ ℕ := fun n => if n % 2 = 0 then Sum.map id (fun i => 2 * i) (c (n / 2))
      else Sum.inr n
    refine ⟨{z | sub c' z ∈ B}, ih _ hB c', ?_⟩
    ext x
    refine exists_congr fun y => ?_
    have : sub c' (pair x y) = pair (sub c x) y := by
      funext n
      by_cases h : n % 2 = 0
      · rcases hc : c (n / 2) with v | i
        · simp [sub, c', h, hc, pair]
        · simp [sub, c', h, hc, pair]
      · simp [sub, c', h, pair]
    show pair (sub c x) y ∈ B ↔ sub c' (pair x y) ∈ B
    rw [this]

lemma light_sub_bold (k : ℕ) : Light k ⊆ Bold k := by
  induction k with
  | zero => rintro _ ⟨g, -, rfl⟩; exact ⟨g, trivial, rfl⟩
  | succ k ih => rintro _ ⟨B, hB, rfl⟩; exact ⟨B, ih hB, rfl⟩

lemma bold_eq (k : ℕ) : Bold k = ⋃ a, Rel a k := by
  ext A
  rw [Set.mem_iUnion]
  constructor
  · intro hA
    obtain ⟨U, hU, hUA⟩ := universal k
    obtain ⟨z, hz⟩ := hUA A hA
    exact ⟨z, U, hU, Set.ext hz⟩
  · rintro ⟨a, B, hB, rfl⟩
    have h := sub_mem k B (light_sub_bold k hB) fun n =>
      if n % 2 = 0 then Sum.inl (a (n / 2)) else Sum.inr (n / 2)
    have e : ∀ x, sub (fun n => if n % 2 = 0 then Sum.inl (a (n / 2)) else Sum.inr (n / 2)) x =
        pair a x := by
      intro x
      funext n
      by_cases h : n % 2 = 0 <;> simp [sub, pair, h]
    simpa only [e] using h

/-! ### Countability -/

lemma countable_computable : {g : Enum | Computable g}.Countable := by
  have h : ∀ g : {g : Enum | Computable g}, ∃ c : Nat.Partrec.Code,
      c.eval = fun n => Part.some (Encodable.encode (g.1 n)) := by
    intro g
    exact Nat.Partrec.Code.exists_code.1
      (Partrec.nat_iff.1 (Computable.encode.comp (show Computable g.1 from g.2)))
  choose c hc using h
  have hinj : Function.Injective c := by
    intro g g' hgg
    apply Subtype.ext
    funext n
    have h1 := congrFun (hc g) n
    rw [hgg, congrFun (hc g') n] at h1
    exact (Encodable.encode_injective (Part.some_injective h1)).symm
  exact Set.countable_coe_iff.1 hinj.countable

lemma light_countable (k : ℕ) : (Light k).Countable := by
  induction k with
  | zero =>
    refine (countable_computable.image openSet).mono ?_
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, hg, rfl⟩
  | succ k ih =>
    refine (ih.image fun D : Set Baire => {x | ∃ y, pair x y ∈ Dᶜ}).mono ?_
    rintro _ ⟨B, hB, rfl⟩
    refine ⟨Bᶜ, hB, ?_⟩
    show {x | ∃ y, pair x y ∈ Bᶜᶜ} = _
    rw [compl_compl]

/-! ### The measure -/

lemma measurable_pair : Measurable fun p : Baire × Baire => pair p.1 p.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  by_cases h : n % 2 = 0
  · simp only [pair, h, if_true]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [pair, h, if_false]
    exact (measurable_pi_apply _).comp measurable_snd

lemma prod_range_two (F : ℕ → ENNReal) (N : ℕ) : ∏ i ∈ Finset.range (2 * N), F i =
    (∏ i ∈ Finset.range N, F (2 * i)) * ∏ i ∈ Finset.range N, F (2 * i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 from rfl, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, Finset.prod_range_succ]
    ring

instance (ν : Measure ℕ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (prodMeas ν) := by
  unfold prodMeas; infer_instance

lemma preserving (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : Baire × Baire => pair p.1 p.2) ((prodMeas ν).prod (prodMeas ν))
      (prodMeas ν) := by
  classical
  refine ⟨measurable_pair, ?_⟩
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => ν) fun s t ht => ?_
  let t' : ℕ → Set ℕ := fun i => if i ∈ s then t i else Set.univ
  have ht' : ∀ i, MeasurableSet (t' i) := fun i => MeasurableSet.of_discrete
  obtain ⟨N, hN⟩ : ∃ N, ∀ i ∈ s, i < 2 * N := by
    refine ⟨s.sup id + 1, fun i hi => ?_⟩
    have : i ≤ s.sup id := Finset.le_sup (f := id) hi
    omega
  have e1 : (Set.pi (s : Set ℕ) t : Set Baire) = Set.pi (Finset.range (2 * N) : Set ℕ) t' := by
    ext x
    simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range, t']
    constructor
    · intro h i _
      split_ifs with hi
      · exact h i hi
      · trivial
    · intro h i hi
      have := h i (hN i hi)
      rwa [if_pos hi] at this
  have e2 : ∏ i ∈ s, ν (t i) = ∏ i ∈ Finset.range (2 * N), ν (t' i) := by
    rw [← Finset.prod_subset (s₁ := s) (fun i hi => Finset.mem_range.2 (hN i hi))]
    · exact Finset.prod_congr rfl fun i hi => by simp [t', hi]
    · intro i _ hi
      simp [t', hi]
  have e3 : (fun p : Baire × Baire => pair p.1 p.2) ⁻¹' (Set.pi (Finset.range (2 * N) : Set ℕ) t') =
      (Set.pi (Finset.range N : Set ℕ) fun i => t' (2 * i)) ×ˢ
      (Set.pi (Finset.range N : Set ℕ) fun i => t' (2 * i + 1)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have := h (2 * i) (by omega)
        rwa [pair_even] at this
      · have := h (2 * i + 1) (by omega)
        rwa [pair_odd] at this
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · rw [pair_even]; exact h1 j (by omega)
      · rw [pair_odd]; exact h2 j (by omega)
  have hm : MeasurableSet (Set.pi (Finset.range (2 * N) : Set ℕ) t' : Set Baire) :=
    MeasurableSet.pi (Finset.countable_toSet _) fun i _ => ht' i
  rw [e1, e2, Measure.map_apply measurable_pair hm, e3, Measure.prod_prod, prod_range_two]
  unfold prodMeas
  rw [Measure.infinitePi_pi _ fun i _ => ht' _, Measure.infinitePi_pi _ fun i _ => ht' _]

lemma ae_section (ν : Measure ℕ) [IsProbabilityMeasure ν] {B : Set Baire}
    (hB : NullMeasurableSet B (prodMeas ν)) :
    ∀ᵐ a ∂(prodMeas ν), NullMeasurableSet {x | pair a x ∈ B} (prodMeas ν) := by
  have h1 := hB.preimage (preserving ν).quasiMeasurePreserving
  obtain ⟨t, ht, hBt⟩ := h1
  have h2 := Measure.ae_ae_of_ae_prod (Filter.eventuallyEq_set.1 hBt)
  filter_upwards [h2] with a ha
  have h3 : MeasurableSet {x : Baire | (a, x) ∈ t} := measurable_prodMk_left ht
  refine h3.nullMeasurableSet.congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [ha] with x hx
  exact hx.symm

end OMA.P95231

open OMA.P95231

theorem OMA.solution : type_of% @OMA.S_mo_95231.main := by
  refine ⟨fun ν _ k h => ?_, bold_eq, light_countable⟩
  have h1 : ∀ᵐ a ∂(prodMeas ν), ∀ B ∈ Light k, NullMeasurableSet {x | pair a x ∈ B} (prodMeas ν) :=
    (ae_ball_iff (light_countable k)).2 fun B hB => ae_section ν (h B hB)
  filter_upwards [h1] with a ha
  rintro _ ⟨B, hB, rfl⟩
  exact ha B hB
