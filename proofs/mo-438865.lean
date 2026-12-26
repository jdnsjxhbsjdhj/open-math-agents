import OMAStatements.S_mo_438865

open FirstOrder FirstOrder.Language OMA.S_mo_438865

namespace P438865

variable {M : Type} {E : M → M → Prop}

lemma pair_set {p x y : M} (h : IsPair E p x y) : {z | E z p} = ({x, y} : Set M) := by
  ext z; exact h z

lemma pair_uniq {p x y x' y' : M} (h : IsPair E p x y) (h' : IsPair E p x' y') :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') :=
  Set.pair_eq_pair_iff.1 ((pair_set h).symm.trans (pair_set h'))

lemma opair_uniq {q x y x' y' : M} (h : IsOPair E q x y) (h' : IsOPair E q x' y') :
    x = x' ∧ y = y' := by
  obtain ⟨s, t, hs, ht, hq⟩ := h
  obtain ⟨s', t', hs', ht', hq'⟩ := h'
  rcases pair_uniq hq hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 := pair_uniq hs hs'
    have h2 := pair_uniq ht ht'
    aesop
  · have h1 := pair_uniq hs ht'
    have h2 := pair_uniq ht hs'
    aesop

variable {Emb : Set (M → M)}

lemma exists_opair (hU : Universe E Emb) (x y : M) : ∃ q, IsOPair E q x y := by
  obtain ⟨s, hs⟩ := hU.pair x x
  obtain ⟨t, ht⟩ := hU.pair x y
  obtain ⟨q, hq⟩ := hU.pair s t
  exact ⟨q, s, t, hs, ht, hq⟩

lemma map_opair (hU : Universe E Emb) {j : M → M} (hj : j ∈ Emb) {q x y : M}
    (h : IsOPair E q x y) : IsOPair E (j q) (j x) (j y) := by
  obtain ⟨s, t, hs, ht, hq⟩ := h
  exact ⟨j s, j t, hU.map_pair j hj _ _ _ hs, hU.map_pair j hj _ _ _ ht,
    hU.map_pair j hj _ _ _ hq⟩

/-- Application on members of the graph: (j k)(j a) = j (k a). -/
lemma app_apply (hU : Universe E Emb) {j k l : M → M} (hj : j ∈ Emb)
    (h : Graph E l = Plus E j (Graph E k)) (a : M) : l (j a) = j (k a) := by
  obtain ⟨q, hq⟩ := exists_opair hU a (k a)
  obtain ⟨s, hs⟩ := hU.pair q q
  have h1 : j q ∈ Plus E j (Graph E k) := by
    refine ⟨s, fun w hw => ?_, (hU.mem_iff j hj _ _).2 ((hs q).2 (Or.inl rfl))⟩
    rcases (hs w).1 hw with rfl | rfl <;> exact ⟨a, hq⟩
  rw [← h] at h1
  obtain ⟨u, hu⟩ := h1
  obtain ⟨h2, h3⟩ := opair_uniq hu (map_opair hU hj hq)
  rw [← h2, h3]

lemma surj_id (hU : Universe E Emb) {j : M → M} (hj : j ∈ Emb) (hs : Function.Surjective j) :
    j = id := by
  funext x
  refine hU.induction j hj (fun x hx => hU.ext _ _ fun z => ⟨fun h => ?_, fun h => ?_⟩) x
  · obtain ⟨w, rfl⟩ := hs z
    have hw := (hU.mem_iff j hj _ _).1 h
    rwa [hx w hw]
  · rw [← hx z h]; exact (hU.mem_iff j hj _ _).2 h

lemma inj (hU : Universe E Emb) {j : M → M} (hj : j ∈ Emb) : Function.Injective j := by
  intro x y h
  refine hU.ext _ _ fun z => ?_
  rw [← hU.mem_iff j hj, h, hU.mem_iff j hj]

lemma plus_id (hU : Universe E Emb) (K : Set M) : Plus E id K = K := by
  ext z
  constructor
  · rintro ⟨s, hs, hz⟩; exact hs z hz
  · intro hz
    obtain ⟨s, hs⟩ := hU.pair z z
    refine ⟨s, fun w hw => ?_, (hs z).2 (Or.inl rfl)⟩
    rcases (hs w).1 hw with rfl | rfl <;> exact hz

lemma graph_inj (hU : Universe E Emb) {k l : M → M} (h : Graph E k = Graph E l) : k = l := by
  funext a
  obtain ⟨q, hq⟩ := exists_opair hU a (k a)
  have h1 : q ∈ Graph E l := by rw [← h]; exact ⟨a, hq⟩
  obtain ⟨u, hu⟩ := h1
  obtain ⟨rfl, h2⟩ := opair_uniq hu hq
  exact h2.symm

theorem part1 (hU : Universe E Emb) : (∃ J, Generated E Emb J) ↔ ∀ j ∈ Emb, j = id := by
  constructor
  · rintro ⟨J, hJ, hc, ha, hall⟩
    have h1 : ∀ x, J x = id → J .gen = id := by
      intro x
      induction x with
      | gen => exact id
      | comp x y ihx _ =>
        intro h
        refine ihx (surj_id hU (hJ x) fun z => ⟨J y z, ?_⟩)
        have := congrFun ((hc x y).symm.trans h) z
        exact this
      | app x y _ ihy =>
        intro h
        refine ihy (funext fun a => inj hU (hJ x) ?_)
        rw [← app_apply hU (hJ x) (ha x y) a, h]; rfl
    obtain ⟨x0, hx0⟩ := hall id hU.id_mem
    have hg := h1 x0 hx0.symm
    have h2 : ∀ x, J x = id := by
      intro x
      induction x with
      | gen => exact hg
      | comp x y ihx ihy => rw [hc, ihx, ihy]; rfl
      | app x y ihx ihy =>
        refine graph_inj hU ?_
        rw [ha, ihx, ihy, plus_id hU]
    intro j hj
    obtain ⟨x, rfl⟩ := hall j hj
    exact h2 x
  · intro h
    exact ⟨fun _ => id, fun _ => hU.id_mem, fun _ _ => rfl, fun _ _ => (plus_id hU _).symm,
      fun j hj => ⟨.gen, h j hj⟩⟩

end P438865

open P438865 in
theorem OMA.solution : type_of% @OMA.S_mo_438865.main := by
  refine ⟨fun M E Emb hU => part1 hU, ?_, ?_⟩
  · intro M _ E Emb hU h
    obtain ⟨a⟩ := ‹Nonempty M›
    refine ⟨{p | p.2 ∈ Graph E id}, fun j hj => ⟨a, ?_⟩⟩
    rw [h j hj]; rfl
  · intro L M _ On lt htri hleast J code hcode q hq
    -- the ordinals moved by some coded embedding
    let θ : L.Formula (Fin 1) := Formula.iExs Unit
      ((code.relabel (fun _ => Sum.inr ())) ⊓
        ∼(J.relabel (![Sum.inr (), Sum.inl 0, Sum.inl 0] : Fin 3 → Fin 1 ⊕ Unit)))
    have hθ : ∀ x : M, θ.Realize ![x] ↔ ∃ q : M, code.Realize ![q] ∧ ¬ J.Realize ![q, x, x] := by
      intro x
      simp only [θ, Formula.realize_iExs, Formula.realize_inf, Formula.realize_not,
        Formula.realize_relabel]
      have e1 : ∀ w : Unit → M, (fun a => Sum.elim ![x] w a) ∘
          (fun _ => Sum.inr () : Fin 1 → Fin 1 ⊕ Unit) = ![w ()] := by
        intro w; funext i; fin_cases i; rfl
      have e2 : ∀ w : Unit → M, (fun a => Sum.elim ![x] w a) ∘
          (![Sum.inr (), Sum.inl 0, Sum.inl 0] : Fin 3 → Fin 1 ⊕ Unit) = ![w (), x, x] := by
        intro w; funext i; fin_cases i <;> rfl
      simp only [e1, e2]
      exact ⟨fun ⟨w, hw⟩ => ⟨w (), hw⟩, fun ⟨q, hq⟩ => ⟨fun _ => q, hq⟩⟩
    obtain ⟨j, hj, a, ha, hja⟩ := hcode q hq
    obtain ⟨c, hcO, hcθ, hmin⟩ := hleast θ
      ⟨a, ha, (hθ a).2 ⟨q, hq, fun h => hja ((hj _ _).1 h)⟩⟩
    obtain ⟨q', hq', hqc⟩ := (hθ c).1 hcθ
    obtain ⟨j', hj', -⟩ := hcode q' hq'
    have hmove : j' c ≠ c := fun h => hqc ((hj' _ _).2 h)
    -- c is the unique solution of a formula
    let χ : L.Formula (Fin 1) := On ⊓ (θ ⊓ Formula.iAlls Unit
      ((On.relabel (fun _ => Sum.inr ())) ⟹ ((θ.relabel (fun _ => Sum.inr ())) ⟹
        ∼(lt.relabel (![Sum.inr (), Sum.inl 0] : Fin 2 → Fin 1 ⊕ Unit)))))
    have hχ : ∀ x : M, χ.Realize ![x] ↔ On.Realize ![x] ∧ θ.Realize ![x] ∧
        ∀ b : M, On.Realize ![b] → θ.Realize ![b] → ¬ lt.Realize ![b, x] := by
      intro x
      simp only [χ, Formula.realize_iAlls, Formula.realize_inf, Formula.realize_not,
        Formula.realize_imp, Formula.realize_relabel]
      have e1 : ∀ w : Unit → M, (fun a => Sum.elim ![x] w a) ∘
          (fun _ => Sum.inr () : Fin 1 → Fin 1 ⊕ Unit) = ![w ()] := by
        intro w; funext i; fin_cases i; rfl
      have e2 : ∀ w : Unit → M, (fun a => Sum.elim ![x] w a) ∘
          (![Sum.inr (), Sum.inl 0] : Fin 2 → Fin 1 ⊕ Unit) = ![w (), x] := by
        intro w; funext i; fin_cases i <;> rfl
      simp only [e1, e2]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun b => h3 fun _ => b⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun w => h3 (w ())⟩⟩
    have h1 : χ.Realize ![c] := (hχ c).2 ⟨hcO, hcθ, hmin⟩
    have h2 : χ.Realize ![j' c] := by
      rw [← j'.map_formula] at h1
      convert h1 using 1
      funext i; fin_cases i; rfl
    obtain ⟨h3, h4, h5⟩ := (hχ _).1 h2
    rcases htri _ _ h3 hcO with h | h | h
    · exact hmin _ h3 h4 h
    · exact hmove h
    · exact h5 _ hcO hcθ h
