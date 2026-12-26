import OMAStatements.S_mo_319231

open FirstOrder FirstOrder.Language OMA.S_mo_319231

namespace P319231

variable {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]

/-- Transfer of a uniform equivalence below c along an elementary embedding. -/
lemma transfer [LinearOrder M] {N : Type} [L.Structure N] [LinearOrder N]
    (lt : L.Formula (Fin 2)) (hltM : ∀ a b : M, lt.Realize ![a, b] ↔ a < b)
    (hltN : ∀ a b : N, lt.Realize ![a, b] ↔ a < b) (j : N ↪ₑ[L] M) {α : Type} [Finite α]
    {n : ℕ} (φ : L.Formula (α ⊕ Fin n)) (c : N) (y z : Fin n → N)
    (h : ∀ a : α → N, (∀ i, a i < c) →
      (φ.Realize (Sum.elim a y) ↔ φ.Realize (Sum.elim a z))) :
    ∀ a : α → M, (∀ i, a i < j c) →
      (φ.Realize (Sum.elim a (j ∘ y)) ↔ φ.Realize (Sum.elim a (j ∘ z))) := by
  let ψ : L.Formula (Unit ⊕ (Fin n ⊕ Fin n)) := Formula.iAlls α
    ((Formula.iInf fun i : α => lt.relabel
        (![Sum.inr i, Sum.inl (Sum.inl ())] : Fin 2 → (Unit ⊕ (Fin n ⊕ Fin n)) ⊕ α)) ⟹
      ((φ.relabel (Sum.elim Sum.inr (fun i => Sum.inl (Sum.inr (Sum.inl i)))) :
          L.Formula ((Unit ⊕ (Fin n ⊕ Fin n)) ⊕ α)).iff
        (φ.relabel (Sum.elim Sum.inr (fun i => Sum.inl (Sum.inr (Sum.inr i)))))))
  have key : ∀ {K : Type} [L.Structure K] [LinearOrder K]
      (_ : ∀ a b : K, lt.Realize ![a, b] ↔ a < b) (c : K) (y z : Fin n → K),
      ψ.Realize (Sum.elim (fun _ => c) (Sum.elim y z)) ↔
        ∀ a : α → K, (∀ i, a i < c) →
          (φ.Realize (Sum.elim a y) ↔ φ.Realize (Sum.elim a z)) := by
    intro K _ _ hlt c y z
    simp only [ψ, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iInf,
      Formula.realize_relabel, Formula.realize_iff]
    refine forall_congr' fun a => ?_
    have e1 : ∀ i : α, (fun b => Sum.elim (Sum.elim (fun _ => c) (Sum.elim y z)) a b) ∘
        (![Sum.inr i, Sum.inl (Sum.inl ())] : Fin 2 → (Unit ⊕ (Fin n ⊕ Fin n)) ⊕ α) = ![a i, c] := by
      intro i; funext u; fin_cases u <;> rfl
    have e2 : (fun b => Sum.elim (Sum.elim (fun _ => c) (Sum.elim y z)) a b) ∘
        (Sum.elim Sum.inr (fun i => Sum.inl (Sum.inr (Sum.inl i))) :
          α ⊕ Fin n → (Unit ⊕ (Fin n ⊕ Fin n)) ⊕ α) = Sum.elim a y := by
      funext u; rcases u with u | u <;> rfl
    have e3 : (fun b => Sum.elim (Sum.elim (fun _ => c) (Sum.elim y z)) a b) ∘
        (Sum.elim Sum.inr (fun i => Sum.inl (Sum.inr (Sum.inr i))) :
          α ⊕ Fin n → (Unit ⊕ (Fin n ⊕ Fin n)) ⊕ α) = Sum.elim a z := by
      funext u; rcases u with u | u <;> rfl
    simp only [e1, e2, e3, hlt]
  have h1 := (key hltN c y z).2 h
  rw [← j.map_formula] at h1
  refine (key hltM (j c) (j ∘ y) (j ∘ z)).1 ?_
  convert h1 using 1
  funext u; rcases u with u | u | u <;> rfl

lemma iter_transfer [LinearOrder M] (hlt : OrderDefinable L M) (j : M ↪ₑ[L] M) {k : ℕ → M}
    (hk : ∀ n, k (n + 1) = j (k n)) {α : Type} [Finite α] {n : ℕ} (φ : L.Formula (α ⊕ Fin n))
    (s t : Fin n → ℕ)
    (h : ∀ a : α → M, (∀ i, a i < k 0) →
      (φ.Realize (Sum.elim a (k ∘ s)) ↔ φ.Realize (Sum.elim a (k ∘ t)))) (r : ℕ) :
    ∀ a : α → M, (∀ i, a i < k r) →
      (φ.Realize (Sum.elim a (k ∘ fun i => s i + r)) ↔
        φ.Realize (Sum.elim a (k ∘ fun i => t i + r))) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    have h1 := transfer hlt.choose hlt.choose_spec hlt.choose_spec j φ (k r) _ _ ih
    rw [← hk r] at h1
    have e : ∀ w : Fin n → ℕ, (j ∘ (k ∘ fun i => w i + r)) = k ∘ fun i => w i + (r + 1) := by
      intro w; funext i; simp only [Function.comp]; rw [← hk]; congr 1
    rwa [e, e] at h1

lemma good_zero [LinearOrder M] (hlt : OrderDefinable L M) (j : M ↪ₑ[L] M) {k : ℕ → M}
    (hk : ∀ n, k (n + 1) = j (k n)) (hfix : ∀ x < k 0, j x = x) (hmono : StrictMono k) (n : ℕ) :
    ∀ {α : Type} [Finite α] (φ : L.Formula (α ⊕ Fin n)) (s : Fin n → ℕ), StrictMono s →
      ∀ a : α → M, (∀ i, a i < k 0) →
        (φ.Realize (Sum.elim a (k ∘ s)) ↔ φ.Realize (Sum.elim a (k ∘ fun i => (i : ℕ)))) := by
  induction n with
  | zero =>
    intro α _ φ s _ a _
    have : (k ∘ s) = (k ∘ fun i : Fin 0 => (i : ℕ)) := by funext i; exact i.elim0
    rw [this]
  | succ n ih =>
    intro α _ φ s hs a ha
    let φ' : L.Formula ((α ⊕ Unit) ⊕ Fin n) :=
      φ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) (Fin.cases (Sum.inl (Sum.inr ())) Sum.inr))
    have hφ' : ∀ (x : M) (y : Fin n → M),
        φ'.Realize (Sum.elim (Sum.elim a fun _ => x) y) ↔ φ.Realize (Sum.elim a (Fin.cons x y)) := by
      intro x y
      simp only [φ', Formula.realize_relabel]
      refine iff_of_eq (congrArg _ ?_)
      funext u
      rcases u with u | u
      · rfl
      · refine Fin.cases rfl (fun i => rfl) u
    -- all tails after s 0 give the same truth value
    let v : Fin n → ℕ := fun i => s i.succ - (s 0 + 1)
    have hv : ∀ i, v i + (s 0 + 1) = s i.succ := by
      intro i
      have : s 0 < s i.succ := hs (Fin.succ_pos i)
      simp only [v]; omega
    have hvm : StrictMono v := by
      intro i i' h
      have h1 : s i.succ < s i'.succ := hs (Fin.succ_lt_succ_iff.2 h)
      have := hv i; have := hv i'; omega
    have h1 := iter_transfer hlt j hk φ' v (fun i => (i : ℕ)) (fun b hb => ih φ' v hvm b hb)
      (s 0 + 1) (Sum.elim a fun _ => k (s 0)) (by
        rintro (i | i)
        · exact (ha i).trans_le (hmono.monotone (Nat.zero_le _))
        · exact hmono (Nat.lt_succ_self _))
    rw [hφ', hφ'] at h1
    have e1 : (Fin.cons (k (s 0)) (k ∘ fun i => v i + (s 0 + 1)) : Fin (n + 1) → M) = k ∘ s := by
      funext u
      refine Fin.cases rfl (fun i => ?_) u
      simp only [Fin.cons_succ, Function.comp, hv]
    have e2 : (Fin.cons (k (s 0)) (k ∘ fun i : Fin n => (i : ℕ) + (s 0 + 1)) : Fin (n + 1) → M) =
        k ∘ fun i : Fin (n + 1) => (i : ℕ) + s 0 := by
      funext u
      refine Fin.cases (by simp) (fun i => ?_) u
      simp only [Fin.cons_succ, Function.comp, Fin.val_succ]
      congr 1; omega
    rw [e1, e2] at h1
    rw [h1]
    -- shift back by powers of j
    generalize s 0 = r
    induction r with
    | zero => simp
    | succ r ihr =>
      refine Iff.trans ?_ ihr
      rw [← j.map_formula φ (Sum.elim a (k ∘ fun i : Fin (n + 1) => (i : ℕ) + r))]
      refine iff_of_eq (congrArg _ ?_)
      funext u
      rcases u with u | u
      · exact (hfix _ (ha u)).symm
      · simp only [Sum.elim_inr, Function.comp]; rw [← hk]; congr 1

theorem part1 [LinearOrder M] [WellFoundedLT M] (hlt : OrderDefinable L M) (j : M ↪ₑ[L] M)
    (hj : ∃ x, j x ≠ x) :
    ∃ k : ℕ → M, (∀ x < k 0, j x = x) ∧ k 0 < j (k 0) ∧ (∀ n, k (n + 1) = j (k n)) ∧
        GoodIndiscernible L k := by
  have hmj : ∀ a b : M, a < b → j a < j b := by
    obtain ⟨lt, hl⟩ := hlt
    intro a b h
    rw [← hl] at h ⊢
    rw [← j.map_formula] at h
    convert h using 1
    funext u; fin_cases u <;> rfl
  let c := WellFounded.min (wellFounded_lt (α := M)) {x | j x ≠ x} hj
  have hc : j c ≠ c := WellFounded.min_mem (wellFounded_lt (α := M)) {x | j x ≠ x} hj
  have hmin : ∀ x < c, j x = x := by
    intro x hx
    by_contra h
    exact WellFounded.not_lt_min (wellFounded_lt (α := M)) {x | j x ≠ x} h hx
  have hcj : c < j c := by
    rcases lt_or_gt_of_ne hc with h | h
    · exact absurd (j.injective (hmin _ h)) hc
    · exact h
  let k : ℕ → M := fun n => (j : M → M)^[n] c
  have hk : ∀ n, k (n + 1) = j (k n) := fun n => Function.iterate_succ_apply' _ _ _
  have hmono : StrictMono k := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    induction n with
    | zero => exact hcj
    | succ n ih => rw [hk (n + 1), hk n]; exact hmj _ _ (by rw [← hk]; exact ih)
  refine ⟨k, hmin, hcj, hk, hmono, ?_⟩
  intro m n φ r a s t hs ht hrs hrt ha
  have hs' : StrictMono fun i => s i - r := by
    intro i i' h; have := hs h; have := hrs i; simp only; omega
  have ht' : StrictMono fun i => t i - r := by
    intro i i' h; have := ht h; have := hrt i; simp only; omega
  have h := iter_transfer hlt j hk φ (fun i => s i - r) (fun i => t i - r)
    (fun b hb => (good_zero hlt j hk hmin hmono n φ _ hs' b hb).trans
      (good_zero hlt j hk hmin hmono n φ _ ht' b hb).symm) r a ha
  have e1 : (fun i => s i - r + r) = s := by funext i; have := hrs i; omega
  have e2 : (fun i => t i - r + r) = t := by funext i; have := hrt i; omega
  rwa [e1, e2] at h

/-- A formula uses only finitely many of its left variables. -/
lemma finite_left {A γ : Type} (Θ : L.Formula (A ⊕ γ)) :
    ∃ (n : ℕ) (θ : L.Formula (Fin n ⊕ γ)) (e : Fin n → A), ∀ (v : A → M) (g : γ → M),
      Θ.Realize (Sum.elim v g) ↔ θ.Realize (Sum.elim (v ∘ e) g) := by
  classical
  let s : Finset A := Θ.freeVarFinset.biUnion (Sum.elim (fun a => {a}) fun _ => ∅)
  have hs : ∀ a, Sum.inl a ∈ Θ.freeVarFinset → a ∈ s := by
    intro a ha
    exact Finset.mem_biUnion.2 ⟨_, ha, by simp⟩
  let f : Θ.freeVarFinset → Fin s.card ⊕ γ := fun x =>
    match x with
    | ⟨Sum.inl a, h⟩ => Sum.inl (s.equivFin ⟨a, hs a h⟩)
    | ⟨Sum.inr c, _⟩ => Sum.inr c
  refine ⟨s.card, BoundedFormula.restrictFreeVar Θ f, fun i => (s.equivFin.symm i : A), ?_⟩
  intro v g
  refine (BoundedFormula.realize_restrictFreeVar (Sum.elim v g) ?_).symm
  rintro ⟨a | c, h⟩
  · simp [f]
  · simp [f]

/-- Substituting definitions into a formula. -/
lemma combine {γ : Type} {n : ℕ} (ψ : Fin n → L.Formula (ℕ ⊕ Unit)) (θ : L.Formula (Fin n ⊕ γ)) :
    ∃ Θ : L.Formula (ℕ ⊕ γ), ∀ (v : ℕ → M) (g : γ → M), Θ.Realize (Sum.elim v g) ↔
      ∃ z : Fin n → M, (∀ i, (ψ i).Realize (Sum.elim v fun _ => z i)) ∧
        θ.Realize (Sum.elim z g) := by
  refine ⟨Formula.iExs (Fin n) ((Formula.iInf fun i => (ψ i).relabel
      (Sum.elim (Sum.inl ∘ Sum.inl) fun _ => Sum.inr i)) ⊓
      θ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))), ?_⟩
  intro v g
  simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_relabel]
  refine exists_congr fun z => and_congr (forall_congr' fun i => ?_) ?_
  · refine iff_of_eq (congrArg _ ?_)
    funext u; rcases u with u | u <;> rfl
  · refine iff_of_eq (congrArg _ ?_)
    funext u; rcases u with u | u <;> rfl

lemma indisc_nat [LinearOrder M] {k : ℕ → M} (hk : Indiscernible L k) {γ : Type} [IsEmpty γ]
    (Θ : L.Formula (ℕ ⊕ γ)) (g : γ → M) :
    Θ.Realize (Sum.elim k g) ↔ Θ.Realize (Sum.elim (k ∘ Nat.succ) g) := by
  obtain ⟨n, θ, e, he⟩ := finite_left (M := M) Θ
  rw [he, he]
  let N := (Finset.univ.sup e) + 1
  have hN : ∀ i, e i < N := fun i => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  let φ : L.Formula (Fin N) := θ.relabel (Sum.elim (fun i => ⟨e i, hN i⟩) fun x => isEmptyElim x)
  have h := hk.2 N φ (fun i => (i : ℕ)) (fun i => (i : ℕ) + 1) (fun _ _ h => h)
    (fun _ _ h => Nat.succ_lt_succ h)
  simp only [φ, Formula.realize_relabel] at h
  convert h using 2
  · funext u; rcases u with u | u
    · rfl
    · exact isEmptyElim u
  · funext u; rcases u with u | u
    · rfl
    · exact isEmptyElim u

lemma meets [LinearOrder M] [WellFoundedLT M] (hlt : OrderDefinable L M) (k : ℕ → M) :
    L.MeetsDefinable (Hull L k) := by
  obtain ⟨lt, hlt⟩ := hlt
  intro D hD hdef
  obtain ⟨φ, hφ⟩ := (Set.definable_iff_exists_formula_sum (L := L)).1 hdef
  obtain ⟨n, θ, e, he⟩ := finite_left (M := M) φ
  have hDθ : ∀ y, y ∈ D ↔ θ.Realize (Sum.elim ((↑) ∘ e) fun _ => y) := by
    intro y
    rw [← he]
    have := Set.ext_iff.1 hφ fun _ => y
    simpa using this
  let y0 := WellFounded.min (wellFounded_lt (α := M)) D hD
  have hy0 : y0 ∈ D := WellFounded.min_mem _ _ _
  have hmin : ∀ y ∈ D, ¬ y < y0 := fun y hy => WellFounded.not_lt_min _ _ hy
  let θ' : L.Formula (Fin n ⊕ Fin 1) := θ ⊓ Formula.iAlls Unit
    ((lt.relabel (![Sum.inr (), Sum.inl (Sum.inr 0)] : Fin 2 → (Fin n ⊕ Fin 1) ⊕ Unit)) ⟹
      ∼(θ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) fun _ => Sum.inr ())))
  have hθ' : ∀ (z : Fin n → M) (y : M), θ'.Realize (Sum.elim z fun _ => y) ↔
      θ.Realize (Sum.elim z fun _ => y) ∧ ∀ y' < y, ¬ θ.Realize (Sum.elim z fun _ => y') := by
    intro z y
    simp only [θ', Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
      Formula.realize_relabel, Formula.realize_not]
    refine and_congr Iff.rfl ⟨fun h y' hy' => ?_, fun h w hw => ?_⟩
    · have h1 := h fun _ => y'
      convert h1 ?_ using 2
      · funext u; rcases u with u | u <;> rfl
      · rw [← hlt] at hy'
        convert hy' using 1
        funext u; fin_cases u <;> rfl
    · have h1 := h (w ()) (by
        rw [← hlt]
        convert hw using 1
        funext u; fin_cases u <;> rfl)
      convert h1 using 2
      funext u; rcases u with u | u <;> rfl
  choose ψ hψ using fun i => (e i).2
  obtain ⟨Θ, hΘ⟩ := combine (M := M) ψ θ'
  refine ⟨y0, hy0, Θ.relabel (Sum.map id fun _ => ()), fun y => ?_⟩
  have e0 : (Θ.relabel (Sum.map id fun _ => ()) : L.Formula (ℕ ⊕ Unit)).Realize
      (Sum.elim k fun _ => y) ↔ Θ.Realize (Sum.elim k fun _ => y) := by
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext u; rcases u with u | u <;> rfl
  rw [e0, hΘ]
  constructor
  · rintro ⟨z, hz, hy⟩
    have : z = (↑) ∘ e := by funext i; exact (hψ i _).1 (hz i)
    subst this
    rw [hθ'] at hy
    have h1 : y ∈ D := (hDθ y).2 hy.1
    rcases lt_trichotomy y y0 with h | h | h
    · exact absurd h (hmin _ h1)
    · exact h
    · exact absurd ((hDθ y0).1 hy0) (hy.2 _ h)
  · rintro rfl
    refine ⟨(↑) ∘ e, fun i => (hψ i _).2 rfl, ?_⟩
    rw [hθ']
    exact ⟨(hDθ _).1 hy0, fun y' h' h => hmin y' ((hDθ _).2 h) h'⟩

lemma mem_hull (k : ℕ → M) (n : ℕ) : k n ∈ Hull L k :=
  ⟨Term.equal (Term.var (Sum.inr ())) (Term.var (Sum.inl n)), fun y => by simp⟩

theorem part2 [LinearOrder M] [WellFoundedLT M] (hlt : OrderDefinable L M) (k : ℕ → M)
    (hk : Indiscernible L k) :
      ∃ S : L.ElementarySubstructure M, (S : Set M) = Hull L k ∧
        ∃ j : S ↪ₑ[L] S, ∀ (n : ℕ) (x : S), (x : M) = k n → (j x : M) = k (n + 1) := by
  have hm := meets hlt k
  refine ⟨hm.toElementarySubstructure, hm.closure_eq_self, ?_⟩
  have hS : ∀ x : hm.toElementarySubstructure, (x : M) ∈ Hull L k := by
    intro x
    exact (Set.ext_iff.1 hm.closure_eq_self (x : M)).1 x.2
  have hS' : ∀ x ∈ Hull L k, x ∈ hm.toElementarySubstructure := by
    intro x hx
    exact (Set.ext_iff.1 hm.closure_eq_self x).2 hx
  generalize hm.toElementarySubstructure = S at hS hS' ⊢
  choose ψ hψ using hS
  have hex : ∀ x : S, ∃ y, ∀ y', (ψ x).Realize (Sum.elim (k ∘ Nat.succ) fun _ => y') ↔ y' = y := by
    intro x
    have h0 : (Formula.iExsUnique Unit (ψ x)).Realize k := by
      rw [Formula.realize_iExsUnique]
      refine ⟨fun _ => x, (hψ x _).2 rfl, fun w hw => ?_⟩
      funext u; exact (hψ x (w ())).1 hw
    have h1 := (indisc_nat hk (γ := Empty)
      ((Formula.iExsUnique Unit (ψ x)).relabel Sum.inl) (fun e => e.elim))
    simp only [Formula.realize_relabel, Sum.elim_comp_inl] at h1
    rw [h1, Formula.realize_iExsUnique] at h0
    obtain ⟨w, hw, hu⟩ := h0
    refine ⟨w (), fun y' => ⟨fun h => ?_, ?_⟩⟩
    · exact congrFun (hu (fun _ => y') h) ()
    · rintro rfl; exact hw
  choose f hf using hex
  have hfH : ∀ x, f x ∈ S := by
    intro x
    refine hS' _ ⟨(ψ x).relabel (Sum.map Nat.succ id), fun y => ?_⟩
    rw [← hf x y, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext u; rcases u with u | u <;> rfl
  have key : ∀ (n : ℕ) (θ : L.Formula (Fin n)) (x : Fin n → S),
      θ.Realize (fun i => f (x i)) ↔ θ.Realize fun i => (x i : M) := by
    intro n θ x
    obtain ⟨Θ, hΘ⟩ := combine (M := M) (γ := Empty) (fun i => ψ (x i)) (θ.relabel Sum.inl)
    have h := indisc_nat hk Θ (fun e => e.elim)
    rw [hΘ, hΘ] at h
    simp only [Formula.realize_relabel, Sum.elim_comp_inl] at h
    constructor
    · intro h1
      obtain ⟨z, hz, h2⟩ := h.2 ⟨_, fun i => (hf (x i) _).2 rfl, h1⟩
      have : z = fun i => (x i : M) := by funext i; exact (hψ _ _).1 (hz i)
      rwa [this] at h2
    · intro h1
      obtain ⟨z, hz, h2⟩ := h.1 ⟨_, fun i => (hψ (x i) _).2 rfl, h1⟩
      have : z = fun i => f (x i) := by funext i; exact (hf _ _).1 (hz i)
      rwa [this] at h2
  refine ⟨⟨fun x => ⟨f x, hfH x⟩, fun n φ x => ?_⟩, ?_⟩
  · rw [← S.subtype.map_formula, ← S.subtype.map_formula]
    exact key n φ x
  · intro n x hx
    have h1 : (ψ x).Realize (Sum.elim k fun _ => k n) := (hψ x _).2 hx.symm
    let χ : L.Formula (ℕ ⊕ Empty) := (ψ x).relabel (Sum.elim Sum.inl fun _ => Sum.inl n)
    have h := indisc_nat hk χ (fun e => e.elim)
    simp only [χ, Formula.realize_relabel] at h
    have e1 : (Sum.elim k (fun e : Empty => (e.elim : M))) ∘
        (Sum.elim Sum.inl fun _ => Sum.inl n : ℕ ⊕ Unit → ℕ ⊕ Empty) =
        Sum.elim k fun _ => k n := by
      funext u; rcases u with u | u <;> rfl
    have e2 : (Sum.elim (k ∘ Nat.succ) (fun e : Empty => (e.elim : M))) ∘
        (Sum.elim Sum.inl fun _ => Sum.inl n : ℕ ⊕ Unit → ℕ ⊕ Empty) =
        Sum.elim (k ∘ Nat.succ) fun _ => k (n + 1) := by
      funext u; rcases u with u | u <;> rfl
    rw [e1, e2] at h
    exact ((hf x _).1 (h.1 h1)).symm

lemma good_indisc [LinearOrder M] {k : ℕ → M} (h : GoodIndiscernible L k) : Indiscernible L k := by
  refine ⟨h.1, fun n φ s t hs ht => ?_⟩
  have h1 := h.2 0 n (φ.relabel Sum.inr) 0 (fun i => i.elim0) s t hs ht (fun _ => Nat.zero_le _)
    (fun _ => Nat.zero_le _) (fun i => i.elim0)
  simpa only [Formula.realize_relabel, Sum.elim_comp_inr] using h1

theorem sub_good [LinearOrder M] [WellFoundedLT M] (hlt : OrderDefinable L M)
    (S : L.ElementarySubstructure M) (j : S ↪ₑ[L] S) (hj : ∃ x, j x ≠ x) :
    ∃ k : ℕ → M, Indiscernible L k := by
  have hltS : OrderDefinable L S := by
    obtain ⟨lt, hl⟩ := hlt
    refine ⟨lt, fun a b => ?_⟩
    rw [← S.subtype.map_formula, ← Subtype.coe_lt_coe, ← hl]
    refine iff_of_eq (congrArg _ ?_)
    funext u; fin_cases u <;> rfl
  obtain ⟨k, -, -, -, hk⟩ := part1 hltS j hj
  have hk := good_indisc hk
  refine ⟨fun n => k n, fun a b h => hk.1 h, fun n φ s t hs ht => ?_⟩
  have h := hk.2 n φ s t hs ht
  rw [← S.subtype.map_formula, ← S.subtype.map_formula φ (k ∘ t)] at h
  exact h

end P319231

open P319231 in
theorem OMA.solution : type_of% @OMA.S_mo_319231.main := by
  intro L M _ _ _ hlt
  have hback : ∀ k : ℕ → M, Indiscernible L k →
      ∃ (S : L.ElementarySubstructure M) (j : S ↪ₑ[L] S), ∃ x, j x ≠ x := by
    intro k hk
    obtain ⟨S, hS, j, hj⟩ := part2 hlt k hk
    have h0 : k 0 ∈ S := by
      have : k 0 ∈ (S : Set M) := by rw [hS]; exact mem_hull k 0
      exact this
    refine ⟨S, j, ⟨k 0, h0⟩, fun h => ?_⟩
    have h1 := hj 0 ⟨k 0, h0⟩ rfl
    rw [h] at h1
    exact absurd h1 (hk.1 Nat.zero_lt_one).ne
  refine ⟨part1 hlt, part2 hlt, ⟨fun ⟨S, j, hj⟩ => sub_good hlt S j hj, fun ⟨k, hk⟩ => hback k hk⟩,
    ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ⟨k, good_indisc hk⟩⟩⟩
  obtain ⟨S, j, hj⟩ := hback k hk
  obtain ⟨lt, hl⟩ := hlt
  have hlS : ∀ a b : S, lt.Realize ![a, b] ↔ a < b := by
    intro a b
    rw [← S.subtype.map_formula, ← Subtype.coe_lt_coe, ← hl]
    refine iff_of_eq (congrArg _ ?_)
    funext u; fin_cases u <;> rfl
  obtain ⟨k, -, -, -, hk⟩ := part1 ⟨lt, hlS⟩ j hj
  refine ⟨fun n => k n, fun a b h => hk.1 h, ?_⟩
  intro m n φ r a s t hs ht hrs hrt ha
  exact transfer lt hl hlS S.subtype φ (k r) (k ∘ s) (k ∘ t)
    (fun b hb => hk.2 m n φ r b s t hs ht hrs hrt hb) a ha
