import OMAStatements.S_erdos_1170
/-!
Disproof of Erdős Problem 1170 (`¬ OMA.S_erdos_1170.main`).
Mathematical proof strategy adapted from DotCSV's ZFC refutation
`ω₂ ↛ (ω₁ · ω₁ + ω · ω)²₂` (PALOMAR-2026-12-20-000132, MIT license):
- Source: https://github.com/dotcsv/ErdosProblems (problems/1170, MIT license)
- Internalized into an arbitrary countable model `E` of first-order ZFC (`ModelsZFC E`).
-/
open FirstOrder FirstOrder.Language OMA.S_erdos_1170
namespace OMA_Disproof_1170
open Classical
@[simp] lemma fin_cons_zero {n : ℕ} (x : ℕ) (v : Fin n → ℕ) : Fin.cons (α := fun _ => ℕ) x v 0 = x := rfl
@[simp] lemma fin_cons_one {n : ℕ} (x : ℕ) (v : Fin (n + 1) → ℕ) : Fin.cons (α := fun _ => ℕ) x v 1 = v 0 := rfl
@[simp] lemma fin_cons_two {n : ℕ} (x : ℕ) (v : Fin (n + 2) → ℕ) : Fin.cons (α := fun _ => ℕ) x v 2 = v 1 := rfl
@[simp] lemma fin_cons_three {n : ℕ} (x : ℕ) (v : Fin (n + 3) → ℕ) : Fin.cons (α := fun _ => ℕ) x v 3 = v 2 := rfl
@[simp] lemma fin_cons_four {n : ℕ} (x : ℕ) (v : Fin (n + 4) → ℕ) : Fin.cons (α := fun _ => ℕ) x v 4 = v 3 := rfl
@[simp] lemma fin_cons_five {n : ℕ} (x : ℕ) (v : Fin (n + 5) → ℕ) : Fin.cons (α := fun _ => ℕ) x v 5 = v 4 := rfl
@[simp] lemma fin_comp_succ_zero {n : ℕ} (v : Fin (n + 2) → ℕ) : (v ∘ Fin.succ) 0 = v 1 := rfl
@[simp] lemma fin_comp_succ_one {n : ℕ} (v : Fin (n + 3) → ℕ) : (v ∘ Fin.succ) 1 = v 2 := rfl
@[simp] lemma fin_comp_vec1 (v : Fin 2 → ℕ) : (v ∘ ![1]) 0 = v 1 := rfl
@[simp] lemma fin_comp_vec2 (v : Fin 3 → ℕ) : (v ∘ ![2]) 0 = v 2 := rfl
/-- A `k`-ary relation on `ℕ` definable by a first-order formula with finitely many parameters. -/
def DS (E : Membership) (k : ℕ) (P : (Fin k → ℕ) → Prop) : Prop :=
  ∃ (m : ℕ) (φ : setLanguage.Formula (Fin (k + m))) (ps : Fin m → ℕ),
    ∀ xs : Fin k → ℕ, Satisfies E φ (Fin.append xs ps) ↔ P xs
/-- A `k`-ary operation whose graph is first-order definable with parameters. -/
def DT (E : Membership) (k : ℕ) (t : (Fin k → ℕ) → ℕ) : Prop :=
  DS E (k + 1) (fun v => v 0 = t (v ∘ Fin.succ))
section Definability
variable {E : Membership}
lemma DS.of_iff {k : ℕ} {P Q : (Fin k → ℕ) → Prop}
    (hP : DS E k P) (h : ∀ xs, P xs ↔ Q xs) : DS E k Q := by
  rcases hP with ⟨m, φ, ps, hφ⟩
  exact ⟨m, φ, ps, fun xs => (hφ xs).trans (h xs)⟩
lemma DS.false {k : ℕ} : DS E k (fun _ => False) :=
  ⟨0, BoundedFormula.falsum, Fin.elim0, fun xs => by
    let _ := setStructure E
    change Formula.Realize (BoundedFormula.falsum : setLanguage.Formula (Fin (k + 0)))
      (Fin.append xs Fin.elim0) ↔ False
    exact ⟨fun h => h, False.elim⟩⟩
lemma DS.not {k : ℕ} {P : (Fin k → ℕ) → Prop} (hP : DS E k P) :
    DS E k (fun xs => ¬ P xs) := by
  rcases hP with ⟨m, φ, ps, hφ⟩
  refine ⟨m, φ.not, ps, fun xs => ?_⟩
  let _ := setStructure E
  change φ.not.Realize (Fin.append xs ps) ↔ ¬ P xs
  rw [Formula.realize_not]
  exact not_congr (hφ xs)
lemma DS.true {k : ℕ} : DS E k (fun _ => True) :=
  DS.false.not.of_iff (fun _ => by simp)
lemma DS.const_prop {k : ℕ} (p : Prop) : DS E k (fun _ => p) := by
  by_cases hp : p
  · exact DS.true.of_iff (fun _ => (iff_true_intro hp).symm)
  · exact DS.false.of_iff (fun _ => (iff_false_intro hp).symm)
lemma DS.eq {k : ℕ} (i j : Fin k) : DS E k (fun xs => xs i = xs j) := by
  refine ⟨0, Term.equal (Term.var (Fin.castAdd 0 i)) (Term.var (Fin.castAdd 0 j)), Fin.elim0, ?_⟩
  intro xs
  let _ := setStructure E
  change (Term.equal _ _).Realize (Fin.append xs Fin.elim0) ↔ xs i = xs j
  rw [Formula.realize_equal]
  simp [Term.realize]
lemma DS.mem {k : ℕ} (i j : Fin k) : DS E k (fun xs => E (xs i) (xs j)) := by
  let φ : setLanguage.Formula (Fin (k + 0)) :=
    Relations.formula₂ MembershipSymbol.mem
      (Term.var (Fin.castAdd 0 i)) (Term.var (Fin.castAdd 0 j))
  refine ⟨0, φ, Fin.elim0, fun xs => ?_⟩
  let _ := setStructure E
  change E (Fin.append xs Fin.elim0 (Fin.castAdd 0 i))
    (Fin.append xs Fin.elim0 (Fin.castAdd 0 j)) ↔ E (xs i) (xs j)
  simp
lemma DS.const_eq {k : ℕ} (i : Fin k) (c : ℕ) : DS E k (fun xs => xs i = c) := by
  refine ⟨1, Term.equal (Term.var (Fin.castAdd 1 i)) (Term.var (Fin.natAdd k 0)), ![c], ?_⟩
  intro xs
  let _ := setStructure E
  change (Term.equal _ _).Realize (Fin.append xs ![c]) ↔ xs i = c
  rw [Formula.realize_equal]
  simp [Term.realize, Fin.append_left, Fin.append_right]
lemma DS.reindex {k k' : ℕ} (f : Fin k' → Fin k) {P : (Fin k' → ℕ) → Prop}
    (hP : DS E k' P) : DS E k (fun xs => P (xs ∘ f)) := by
  rcases hP with ⟨m, φ, ps, hφ⟩
  let g : Fin (k' + m) → Fin (k + m) :=
    Fin.addCases (fun i => Fin.castAdd m (f i)) (fun j => Fin.natAdd k j)
  refine ⟨m, φ.relabel g, ps, fun xs => ?_⟩
  let _ := setStructure E
  have hrel : (Fin.append xs ps) ∘ g = Fin.append (xs ∘ f) ps := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro a; simp [g, Fin.append_left]
    · intro b; simp [g, Fin.append_right]
  change (φ.relabel g).Realize (Fin.append xs ps) ↔ P (xs ∘ f)
  rw [Formula.realize_relabel, hrel]
  exact hφ (xs ∘ f)
lemma DS.imp {k : ℕ} {P Q : (Fin k → ℕ) → Prop}
    (hP : DS E k P) (hQ : DS E k Q) : DS E k (fun xs => P xs → Q xs) := by
  rcases hP with ⟨m₁, φ₁, ps₁, hφ₁⟩
  rcases hQ with ⟨m₂, φ₂, ps₂, hφ₂⟩
  let g₁ : Fin (k + m₁) → Fin (k + (m₁ + m₂)) :=
    Fin.addCases (fun i => Fin.castAdd (m₁ + m₂) i)
      (fun j => Fin.natAdd k (Fin.castAdd m₂ j))
  let g₂ : Fin (k + m₂) → Fin (k + (m₁ + m₂)) :=
    Fin.addCases (fun i => Fin.castAdd (m₁ + m₂) i)
      (fun j => Fin.natAdd k (Fin.natAdd m₁ j))
  refine ⟨m₁ + m₂, (φ₁.relabel g₁).imp (φ₂.relabel g₂), Fin.append ps₁ ps₂, fun xs => ?_⟩
  let _ := setStructure E
  have h1 : (Fin.append xs (Fin.append ps₁ ps₂)) ∘ g₁ = Fin.append xs ps₁ := by
    ext i; refine Fin.addCases ?_ ?_ i
    · intro a; simp [g₁, Fin.append_left]
    · intro b; simp [g₁, Fin.append_right, Fin.append_left]
  have h2 : (Fin.append xs (Fin.append ps₁ ps₂)) ∘ g₂ = Fin.append xs ps₂ := by
    ext i; refine Fin.addCases ?_ ?_ i
    · intro a; simp [g₂, Fin.append_left]
    · intro b; simp [g₂, Fin.append_right, Fin.append_right]
  change ((φ₁.relabel g₁).Realize (Fin.append xs (Fin.append ps₁ ps₂)) →
      (φ₂.relabel g₂).Realize (Fin.append xs (Fin.append ps₁ ps₂))) ↔ (P xs → Q xs)
  rw [Formula.realize_relabel, Formula.realize_relabel, h1, h2]
  exact imp_congr (hφ₁ xs) (hφ₂ xs)
lemma DS.and {k : ℕ} {P Q : (Fin k → ℕ) → Prop}
    (hP : DS E k P) (hQ : DS E k Q) : DS E k (fun xs => P xs ∧ Q xs) :=
  (hP.imp hQ.not).not.of_iff (fun _ => by tauto)
lemma DS.or {k : ℕ} {P Q : (Fin k → ℕ) → Prop}
    (hP : DS E k P) (hQ : DS E k Q) : DS E k (fun xs => P xs ∨ Q xs) :=
  (hP.not.imp hQ).of_iff (fun _ => by tauto)
lemma DS.iff {k : ℕ} {P Q : (Fin k → ℕ) → Prop}
    (hP : DS E k P) (hQ : DS E k Q) : DS E k (fun xs => P xs ↔ Q xs) :=
  ((hP.imp hQ).and (hQ.imp hP)).of_iff (fun _ => iff_iff_implies_and_implies.symm)
lemma DS.forall {k : ℕ} {P : (Fin (k + 1) → ℕ) → Prop}
    (hP : DS E (k + 1) P) : DS E k (fun xs => ∀ x, P (Fin.cons x xs)) := by
  rcases hP with ⟨m, φ, ps, hφ⟩
  let g : Fin ((k + 1) + m) → Fin (k + m) ⊕ Fin 1 :=
    Fin.addCases
      (Fin.cases (Sum.inr 0) (fun i => Sum.inl (Fin.castAdd m i)))
      (fun j => Sum.inl (Fin.natAdd k j))
  let ψ : setLanguage.Formula (Fin (k + m)) :=
    BoundedFormula.all (BoundedFormula.relabel g φ)
  refine ⟨m, ψ, ps, fun xs => ?_⟩
  let _ := setStructure E
  change (∀ x, (BoundedFormula.relabel g φ).Realize (Fin.append xs ps) (Fin.snoc ![] x)) ↔
    (∀ x, P (Fin.cons x xs))
  refine forall_congr' fun x => ?_
  rw [BoundedFormula.realize_relabel]
  have happ : Sum.elim (Fin.append xs ps)
      (Fin.snoc (α := fun _ => ℕ) ![] x ∘ Fin.castAdd 0) ∘ g =
      Fin.append (Fin.cons x xs) ps := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro a
      refine Fin.cases ?_ ?_ a
      · simp [g, Fin.append_left]
      · intro a'; simp [g, Fin.append_left]
    · intro b
      simp [g, Fin.append_right]
  have h0 : (Fin.snoc (α := fun _ => ℕ) ![] x ∘ Fin.natAdd 1) = ![] := by
    ext i; exact Fin.elim0 i
  rw [happ, h0]
  exact hφ (Fin.cons x xs)
lemma DS.exists {k : ℕ} {P : (Fin (k + 1) → ℕ) → Prop}
    (hP : DS E (k + 1) P) : DS E k (fun xs => ∃ x, P (Fin.cons x xs)) :=
  hP.not.forall.not.of_iff (fun _ => by simp)
/-- Separation from `DS E 1`. -/
lemma DS.sep (hZ : ModelsZFC E) {P : ℕ → Prop} (hP : DS E 1 (fun v => P (v 0))) (a : ℕ) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ P x := by
  rcases hP with ⟨m, φ, ps, hφ⟩
  let e : Fin (1 + m) → Fin (m + 1) :=
    Fin.addCases (fun _ => 0) (fun j => j.succ)
  obtain ⟨b, hb⟩ := hZ.2.2.2.2.2.2.2.1 m (φ.relabel e) ps a
  refine ⟨b, fun x => ?_⟩
  rw [hb x]
  refine and_congr_right fun _ => ?_
  let _ := setStructure E
  have he : (Fin.cons x ps) ∘ e = Fin.append ![x] ps := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro a'
      have ha' : a' = 0 := Subsingleton.elim a' 0
      subst ha'; simp [e, Fin.append_left]
    · intro j; simp [e, Fin.append_right]
  change (φ.relabel e).Realize (Fin.cons x ps) ↔ P x
  rw [Formula.realize_relabel, he]
  exact hφ ![x]
/-- Replacement from `DS E 2`. -/
lemma DS.repl (hZ : ModelsZFC E) {R : ℕ → ℕ → Prop}
    (hR : DS E 2 (fun v => R (v 0) (v 1))) (a : ℕ)
    (huniq : ∀ x, E x a → ∃! y, R x y) :
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ R x y := by
  rcases hR with ⟨m, φ, ps, hφ⟩
  let e : Fin (2 + m) → Fin (m + 2) :=
    Fin.addCases (Fin.cases 0 (fun _ => 1)) (fun j => j.succ.succ)
  have hreal : ∀ x y, Satisfies E (φ.relabel e) (Fin.cons x (Fin.cons y ps)) ↔ R x y := by
    intro x y
    let _ := setStructure E
    have he : (Fin.cons x (Fin.cons y ps)) ∘ e = Fin.append ![x, y] ps := by
      ext i
      refine Fin.addCases ?_ ?_ i
      · intro a'
        refine Fin.cases ?_ (fun b' => ?_) a'
        · simp [e, Fin.append_left]
        · have hb' : b' = 0 := Subsingleton.elim b' 0
          subst hb'; rfl
      · intro j; simp [e, Fin.append_right]
    change (φ.relabel e).Realize (Fin.cons x (Fin.cons y ps)) ↔ R x y
    rw [Formula.realize_relabel, he]
    exact hφ ![x, y]
  obtain ⟨b, hb⟩ := hZ.2.2.2.2.2.2.2.2.1 m (φ.relabel e) ps a (fun x hx => by
    obtain ⟨y, hy, huy⟩ := huniq x hx
    exact ⟨y, (hreal x y).mpr hy, fun y' hy' => huy y' ((hreal x y').mp hy')⟩)
  refine ⟨b, fun y => ?_⟩
  rw [hb y]
  exact exists_congr fun x => and_congr_right fun _ => hreal x y
lemma DT.of_eq {k : ℕ} {t₁ t₂ : (Fin k → ℕ) → ℕ}
    (ht : DT E k t₁) (h : ∀ xs, t₁ xs = t₂ xs) : DT E k t₂ :=
  ht.of_iff (fun v => by simp [h])
lemma DT.var {k : ℕ} (i : Fin k) : DT E k (fun xs => xs i) :=
  DS.eq 0 i.succ
lemma DT.const {k : ℕ} (c : ℕ) : DT E k (fun _ => c) :=
  DS.const_eq 0 c
lemma DT.reindex {k k' : ℕ} (f : Fin k' → Fin k) {t : (Fin k' → ℕ) → ℕ}
    (ht : DT E k' t) : DT E k (fun xs => t (xs ∘ f)) := by
  let g : Fin (k' + 1) → Fin (k + 1) := Fin.cases 0 (fun i => (f i).succ)
  refine (DS.reindex g ht).of_iff fun v => ?_
  have h1 : (v ∘ g) ∘ Fin.succ = (v ∘ Fin.succ) ∘ f := by ext i; rfl
  simp [g, h1]
lemma DT.lift {k : ℕ} {t : (Fin k → ℕ) → ℕ} (ht : DT E k t) :
    DT E (k + 1) (fun v => t (v ∘ Fin.succ)) :=
  ht.reindex Fin.succ
lemma DS.lift {k : ℕ} {P : (Fin k → ℕ) → Prop} (hP : DS E k P) :
    DS E (k + 1) (fun v => P (v ∘ Fin.succ)) :=
  hP.reindex Fin.succ
lemma DT.eq {k : ℕ} {t₁ t₂ : (Fin k → ℕ) → ℕ}
    (h₁ : DT E k t₁) (h₂ : DT E k t₂) :
    DS E k (fun xs => t₁ xs = t₂ xs) :=
  (DS.exists (h₁.and h₂)).of_iff fun xs => by
    constructor
    · rintro ⟨y, hy₁, hy₂⟩; exact hy₁.symm.trans hy₂
    · intro h; exact ⟨t₁ xs, rfl, h⟩
lemma DT.mem {k : ℕ} {t₁ t₂ : (Fin k → ℕ) → ℕ}
    (h₁ : DT E k t₁) (h₂ : DT E k t₂) :
    DS E k (fun xs => E (t₁ xs) (t₂ xs)) := by
  have h : DS E (k + 2) (fun v => v 0 = t₂ (v ∘ Fin.succ ∘ Fin.succ) ∧
      v 1 = t₁ (v ∘ Fin.succ ∘ Fin.succ) ∧ E (v 1) (v 0)) := by
    have ht₂ : DS E (k + 2) (fun v => v 0 = t₂ (v ∘ Fin.succ ∘ Fin.succ)) :=
      (DS.reindex (Fin.cases 0 (fun i => i.succ.succ)) h₂).of_iff fun v => by
        have : (v ∘ Fin.cases 0 (fun i : Fin k => i.succ.succ)) ∘ Fin.succ =
            v ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
        simp [this]
    have ht₁ : DS E (k + 2) (fun v => v 1 = t₁ (v ∘ Fin.succ ∘ Fin.succ)) :=
      (DS.reindex (Fin.cases 1 (fun i => i.succ.succ)) h₁).of_iff fun v => by
        have : (v ∘ Fin.cases 1 (fun i : Fin k => i.succ.succ)) ∘ Fin.succ =
            v ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
        simp [this]
    exact ht₂.and (ht₁.and (DS.mem 1 0))
  exact (h.exists.exists).of_iff fun xs => by
    constructor
    · rintro ⟨y₁, y₂, h2, h1, hm⟩
      have h1' : y₁ = t₁ xs := h1
      have h2' : y₂ = t₂ xs := h2
      rw [← h1', ← h2']; exact hm
    · intro hm
      exact ⟨t₁ xs, t₂ xs, rfl, rfl, hm⟩
lemma DS.comp1 {k : ℕ} {P : ℕ → Prop} (hP : DS E 1 (fun v => P (v 0)))
    {t : (Fin k → ℕ) → ℕ} (ht : DT E k t) :
    DS E k (fun xs => P (t xs)) := by
  have hP' : DS E (k + 1) (fun v => P (v 0)) := DS.reindex (fun _ => 0) hP
  exact (DS.exists (ht.and hP')).of_iff fun xs => by
    constructor
    · rintro ⟨y, hy, hp⟩
      have hy' : y = t xs := hy
      rw [← hy']; exact hp
    · intro h; exact ⟨t xs, rfl, h⟩
lemma DS.comp2 {k : ℕ} {P : ℕ → ℕ → Prop} (hP : DS E 2 (fun v => P (v 0) (v 1)))
    {t₁ t₂ : (Fin k → ℕ) → ℕ} (h₁ : DT E k t₁) (h₂ : DT E k t₂) :
    DS E k (fun xs => P (t₁ xs) (t₂ xs)) := by
  have hP' : DS E (k + 2) (fun v => P (v 1) (v 0)) :=
    (DS.reindex ![1, 0] hP).of_iff fun v => by rfl
  have ht₂ : DS E (k + 2) (fun v => v 0 = t₂ (v ∘ Fin.succ ∘ Fin.succ)) :=
    (DS.reindex (Fin.cases 0 (fun i => i.succ.succ)) h₂).of_iff fun v => by
      have : (v ∘ Fin.cases 0 (fun i : Fin k => i.succ.succ)) ∘ Fin.succ =
          v ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
      simp [this]
  have ht₁ : DS E (k + 2) (fun v => v 1 = t₁ (v ∘ Fin.succ ∘ Fin.succ)) :=
    (DS.reindex (Fin.cases 1 (fun i => i.succ.succ)) h₁).of_iff fun v => by
      have : (v ∘ Fin.cases 1 (fun i : Fin k => i.succ.succ)) ∘ Fin.succ =
          v ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
      simp [this]
  exact ((ht₂.and (ht₁.and hP')).exists.exists).of_iff fun xs => by
    constructor
    · rintro ⟨y₁, y₂, h2, h1, hp⟩
      have h1' : y₁ = t₁ xs := h1
      have h2' : y₂ = t₂ xs := h2
      rw [← h1', ← h2']; exact hp
    · intro hp; exact ⟨t₁ xs, t₂ xs, rfl, rfl, hp⟩
lemma DS.comp3 {k : ℕ} {P : ℕ → ℕ → ℕ → Prop}
    (hP : DS E 3 (fun v => P (v 0) (v 1) (v 2)))
    {t₁ t₂ t₃ : (Fin k → ℕ) → ℕ}
    (h₁ : DT E k t₁) (h₂ : DT E k t₂) (h₃ : DT E k t₃) :
    DS E k (fun xs => P (t₁ xs) (t₂ xs) (t₃ xs)) := by
  have hP' : DS E (k + 3) (fun v => P (v 2) (v 1) (v 0)) :=
    (DS.reindex ![2, 1, 0] hP).of_iff fun v => by rfl
  have ht₃ : DS E (k + 3) (fun v => v 0 = t₃ (v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)) :=
    (DS.reindex (Fin.cases 0 (fun i => i.succ.succ.succ)) h₃).of_iff fun v => by
      have : (v ∘ Fin.cases 0 (fun i : Fin k => i.succ.succ.succ)) ∘ Fin.succ =
          v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
      simp [this]
  have ht₂ : DS E (k + 3) (fun v => v 1 = t₂ (v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)) :=
    (DS.reindex (Fin.cases 1 (fun i => i.succ.succ.succ)) h₂).of_iff fun v => by
      have : (v ∘ Fin.cases 1 (fun i : Fin k => i.succ.succ.succ)) ∘ Fin.succ =
          v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
      simp [this]
  have ht₁ : DS E (k + 3) (fun v => v 2 = t₁ (v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)) :=
    (DS.reindex (Fin.cases 2 (fun i => i.succ.succ.succ)) h₁).of_iff fun v => by
      have : (v ∘ Fin.cases 2 (fun i : Fin k => i.succ.succ.succ)) ∘ Fin.succ =
          v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
      simp [this]
  exact ((ht₃.and (ht₂.and (ht₁.and hP'))).exists.exists.exists).of_iff fun xs => by
    constructor
    · rintro ⟨y₁, y₂, y₃, h3, h2, h1, hp⟩
      have h1' : y₁ = t₁ xs := h1
      have h2' : y₂ = t₂ xs := h2
      have h3' : y₃ = t₃ xs := h3
      rw [← h1', ← h2', ← h3']; exact hp
    · intro hp; exact ⟨t₁ xs, t₂ xs, t₃ xs, rfl, rfl, rfl, hp⟩
lemma DT.comp1 {k : ℕ} {op : ℕ → ℕ} (hop : DT E 1 (fun v => op (v 0)))
    {t : (Fin k → ℕ) → ℕ} (ht : DT E k t) : DT E k (fun xs => op (t xs)) :=
  DS.comp2 (P := fun a b => a = op b)
    (hop.of_iff fun v => by simp [Fin.succ]) (DT.var 0) ht.lift
lemma DT.comp2 {k : ℕ} {op : ℕ → ℕ → ℕ} (hop : DT E 2 (fun v => op (v 0) (v 1)))
    {t₁ t₂ : (Fin k → ℕ) → ℕ} (h₁ : DT E k t₁) (h₂ : DT E k t₂) :
    DT E k (fun xs => op (t₁ xs) (t₂ xs)) :=
  DS.comp3 (P := fun a b c => a = op b c)
    (hop.of_iff fun v => by simp [Fin.succ]) (DT.var 0) h₁.lift h₂.lift
lemma DT.ite {k : ℕ} {P : (Fin k → ℕ) → Prop} [DecidablePred P]
    (hP : DS E k P) {t₁ t₂ : (Fin k → ℕ) → ℕ}
    (h₁ : DT E k t₁) (h₂ : DT E k t₂) :
    DT E k (fun xs => if P xs then t₁ xs else t₂ xs) :=
  ((hP.lift.and h₁).or (hP.lift.not.and h₂)).of_iff fun v => by
    by_cases hp : P (v ∘ Fin.succ) <;> simp [hp]
/-- Extensionality turns any definable membership predicate into a `DT`. -/
lemma DT.of_mem_iff (hZ : ModelsZFC E) {k : ℕ} {t : (Fin k → ℕ) → ℕ}
    (h : DS E (k + 1) (fun v => E (v 0) (t (v ∘ Fin.succ)))) :
    DT E k t := by
  have h1 : DS E (k + 2) (fun v => E (v 0) (v 1)) := DS.mem 0 1
  have h2 : DS E (k + 2) (fun v => E (v 0) (t (v ∘ Fin.succ ∘ Fin.succ))) :=
    (DS.reindex (Fin.cases 0 (fun i => i.succ.succ)) h).of_iff fun v => by
      have : (v ∘ Fin.cases 0 (fun i : Fin k => i.succ.succ)) ∘ Fin.succ =
          v ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
      simp [this]
  exact (DS.forall (h1.iff h2)).of_iff fun v => by
    constructor
    · intro hall; exact hZ.1 (v 0) (t (v ∘ Fin.succ)) hall
    · intro heq x
      change E x (v 0) ↔ E x (t (v ∘ Fin.succ))
      rw [heq]
lemma def_IsEmptySet : DS E 1 (fun v => IsEmptySet E (v 0)) :=
  (DS.forall (DS.mem 0 1).not).of_iff fun _ => Iff.rfl
lemma def_IsSubset : DS E 2 (fun v => IsSubset E (v 0) (v 1)) :=
  (DS.forall ((DS.mem 0 1).imp (DS.mem 0 2))).of_iff fun _ => Iff.rfl
lemma def_IsPair : DS E 3 (fun v => IsPair E (v 0) (v 1) (v 2)) :=
  (DS.forall ((DS.mem 0 1).iff ((DS.eq 0 2).or (DS.eq 0 3)))).of_iff fun _ => Iff.rfl
lemma def_IsUnion : DS E 2 (fun v => IsUnion E (v 0) (v 1)) :=
  (DS.forall ((DS.mem 0 1).iff
    (DS.exists ((DS.mem 0 3).and (DS.mem 1 0))))).of_iff fun _ => Iff.rfl
lemma def_IsSuccessor : DS E 2 (fun v => IsSuccessor E (v 0) (v 1)) :=
  (DS.forall ((DS.mem 0 1).iff ((DS.mem 0 2).or (DS.eq 0 2)))).of_iff fun _ => Iff.rfl
lemma def_IsOrderedPair : DS E 3 (fun v => IsOrderedPair E (v 0) (v 1) (v 2)) := by
  have h : DS E 5 (fun v =>
      IsPair E (v 1) (v 3) (v 3) ∧ IsPair E (v 0) (v 3) (v 4) ∧ IsPair E (v 2) (v 1) (v 0)) :=
    (DS.comp3 def_IsPair (DT.var 1) (DT.var 3) (DT.var 3)).and
      ((DS.comp3 def_IsPair (DT.var 0) (DT.var 3) (DT.var 4)).and
       (DS.comp3 def_IsPair (DT.var 2) (DT.var 1) (DT.var 0)))
  exact h.exists.exists.of_iff fun v => Iff.rfl
lemma def_GraphValue : DS E 3 (fun v => GraphValue E (v 0) (v 1) (v 2)) :=
  (DS.exists ((DS.mem 0 1).and
    (DS.comp3 def_IsOrderedPair (DT.var 0) (DT.var 2) (DT.var 3)))).of_iff
    fun _ => Iff.rfl
lemma def_IsFunction : DS E 3 (fun v => IsFunction E (v 0) (v 1) (v 2)) := by
  have h1 : DS E 3 (fun v =>
      ∀ p, E p (v 0) → ∃ x y, E x (v 1) ∧ E y (v 2) ∧ IsOrderedPair E p x y) := by
    have body : DS E 6 (fun v =>
        E (v 1) (v 4) ∧ E (v 0) (v 5) ∧ IsOrderedPair E (v 2) (v 1) (v 0)) :=
      (DS.mem 1 4).and ((DS.mem 0 5).and
        (DS.comp3 def_IsOrderedPair (DT.var 2) (DT.var 1) (DT.var 0)))
    exact DS.forall ((DS.mem 0 1).imp body.exists.exists)
  have h2 : DS E 3 (fun v =>
      ∀ x, E x (v 1) → ∃ y, (E y (v 2) ∧ GraphValue E (v 0) x y) ∧
        ∀ y', (E y' (v 2) ∧ GraphValue E (v 0) x y') → y' = y) := by
    have uniq : DS E 6 (fun v =>
        (E (v 0) (v 5) ∧ GraphValue E (v 3) (v 2) (v 0)) → v 0 = v 1) :=
      ((DS.mem 0 5).and
        (DS.comp3 def_GraphValue (DT.var 3) (DT.var 2) (DT.var 0))).imp
        (DS.eq 0 1)
    have body : DS E 5 (fun v =>
        (E (v 0) (v 4) ∧ GraphValue E (v 2) (v 1) (v 0)) ∧
        ∀ y', (E y' (v 4) ∧ GraphValue E (v 2) (v 1) y') → y' = v 0) :=
      ((DS.mem 0 4).and
        (DS.comp3 def_GraphValue (DT.var 2) (DT.var 1) (DT.var 0))).and
        uniq.forall
    exact DS.forall ((DS.mem 0 2).imp body.exists)
  exact (h1.and h2).of_iff fun v => by simp [IsFunction, ExistsUnique]
lemma def_HasBijection : DS E 2 (fun v => HasBijection E (v 0) (v 1)) := by
  have surj : DS E 3 (fun v =>
      ∀ y, E y (v 2) → ∃ x, (E x (v 1) ∧ GraphValue E (v 0) x y) ∧
        ∀ x', (E x' (v 1) ∧ GraphValue E (v 0) x' y) → x' = x) := by
    have uniq : DS E 6 (fun v =>
        (E (v 0) (v 4) ∧ GraphValue E (v 3) (v 0) (v 2)) → v 0 = v 1) :=
      ((DS.mem 0 4).and
        (DS.comp3 def_GraphValue (DT.var 3) (DT.var 0) (DT.var 2))).imp
        (DS.eq 0 1)
    have body : DS E 5 (fun v =>
        (E (v 0) (v 3) ∧ GraphValue E (v 2) (v 0) (v 1)) ∧
        ∀ x', (E x' (v 3) ∧ GraphValue E (v 2) x' (v 1)) → x' = v 0) :=
      (((DS.mem 0 3).and
        (DS.comp3 def_GraphValue (DT.var 2) (DT.var 0) (DT.var 1))).and
        uniq.forall).of_iff fun v => by simp
    exact (DS.forall ((DS.mem 0 3).imp body.exists)).of_iff fun _ => by simp
  exact (DS.exists ((DS.comp3 def_IsFunction (DT.var 0) (DT.var 1) (DT.var 2)).and surj)).of_iff
    fun _ => by simp [HasBijection, ExistsUnique]
lemma def_IsTransitiveSet : DS E 1 (fun v => IsTransitiveSet E (v 0)) :=
  (DS.forall (DS.forall (((DS.mem 1 2).and (DS.mem 0 1)).imp (DS.mem 0 2)))).of_iff
    fun _ => by simp [IsTransitiveSet, and_imp]
lemma def_IsOrdinal : DS E 1 (fun v => IsOrdinal E (v 0)) := by
  have h1 := def_IsTransitiveSet (E := E)
  have h2 : DS E 1 (fun v => ∀ x, E x (v 0) → IsTransitiveSet E x) :=
    DS.forall ((DS.mem 0 1).imp (DS.comp1 def_IsTransitiveSet (DT.var 0)))
  have h3 : DS E 1 (fun v => ∀ x y, E x (v 0) → E y (v 0) → x = y ∨ E x y ∨ E y x) :=
    (DS.forall (DS.forall (((DS.mem 1 2).and (DS.mem 0 2)).imp
      ((DS.eq 1 0).or ((DS.mem 1 0).or (DS.mem 0 1)))))).of_iff
      fun _ => by simp [and_imp]
  exact (h1.and (h2.and h3)).of_iff fun v => by simp [IsOrdinal]
lemma def_IsCardinal : DS E 1 (fun v => IsCardinal E (v 0)) :=
  (def_IsOrdinal.and
    (DS.forall ((DS.mem 0 1).imp
      (DS.comp2 def_HasBijection (DT.var 0) (DT.var 1)).not))).of_iff
    fun v => by simp [IsCardinal]
end Definability
section ZFC
variable {E : Membership} (hZ : ModelsZFC E)
include hZ
noncomputable def zEmpty : ℕ := Classical.choose hZ.2.1
lemma isEmpty_zEmpty : IsEmptySet E (zEmpty hZ) := Classical.choose_spec hZ.2.1
lemma not_mem_zEmpty (x : ℕ) : ¬ E x (zEmpty hZ) := isEmpty_zEmpty hZ x
lemma zExt {a b : ℕ} (h : ∀ x, E x a ↔ E x b) : a = b := hZ.1 a b h
lemma zFound {a : ℕ} (hne : ∃ x, E x a) : ∃ x, E x a ∧ ∀ y, E y a → ¬ E y x :=
  hZ.2.2.2.2.2.2.1 a hne
noncomputable def zPair (a b : ℕ) : ℕ := Classical.choose (hZ.2.2.1 a b)
lemma mem_zPair {a b x : ℕ} : E x (zPair hZ a b) ↔ x = a ∨ x = b :=
  Classical.choose_spec (hZ.2.2.1 a b) x
noncomputable def zSing (a : ℕ) : ℕ := zPair hZ a a
lemma mem_zSing {a x : ℕ} : E x (zSing hZ a) ↔ x = a := by
  simp [zSing, mem_zPair]
noncomputable def zUnion (a : ℕ) : ℕ := Classical.choose (hZ.2.2.2.1 a)
lemma mem_zUnion {a x : ℕ} : E x (zUnion hZ a) ↔ ∃ y, E y a ∧ E x y :=
  Classical.choose_spec (hZ.2.2.2.1 a) x
noncomputable def zBUnion (a b : ℕ) : ℕ := zUnion hZ (zPair hZ a b)
lemma mem_zBUnion {a b x : ℕ} : E x (zBUnion hZ a b) ↔ E x a ∨ E x b := by
  simp only [zBUnion, mem_zUnion, mem_zPair]
  constructor
  · rintro ⟨y, rfl | rfl, hxy⟩ <;> [exact Or.inl hxy; exact Or.inr hxy]
  · rintro (h | h) <;> [exact ⟨a, Or.inl rfl, h⟩; exact ⟨b, Or.inr rfl, h⟩]
noncomputable def zSucc (a : ℕ) : ℕ := zBUnion hZ a (zSing hZ a)
lemma mSucc {a x : ℕ} : E x (zSucc hZ a) ↔ E x a ∨ x = a := by
  simp [zSucc, mem_zBUnion, mem_zSing]
lemma isSucc_zSucc (a : ℕ) : IsSuccessor E (zSucc hZ a) a := fun _ => mSucc hZ
noncomputable def zPow (a : ℕ) : ℕ := Classical.choose (hZ.2.2.2.2.1 a)
lemma mem_zPow {a x : ℕ} : E x (zPow hZ a) ↔ IsSubset E x a :=
  Classical.choose_spec (hZ.2.2.2.2.1 a) x
noncomputable def zOP (a b : ℕ) : ℕ := zPair hZ (zSing hZ a) (zPair hZ a b)
lemma isOPair_zOPair (a b : ℕ) : IsOrderedPair E (zOP hZ a b) a b :=
  ⟨zSing hZ a, zPair hZ a b, fun _ => mem_zPair hZ, fun _ => mem_zPair hZ, fun _ => mem_zPair hZ⟩
lemma zIrrefl (x : ℕ) : ¬ E x x := by
  obtain ⟨m, hm, hmin⟩ := zFound hZ ⟨x, (mem_zSing hZ).mpr rfl⟩
  rw [mem_zSing hZ] at hm; subst hm
  exact hmin m ((mem_zSing hZ).mpr rfl)
lemma zAsymm {x y : ℕ} (hxy : E x y) (hyx : E y x) : False := by
  obtain ⟨m, hm, hmin⟩ := zFound hZ ⟨x, (mem_zPair hZ).mpr (Or.inl rfl)⟩
  rcases (mem_zPair hZ).mp hm with rfl | rfl
  · exact hmin y ((mem_zPair hZ).mpr (Or.inr rfl)) hyx
  · exact hmin x ((mem_zPair hZ).mpr (Or.inl rfl)) hxy
lemma zOPair_unique {p a b : ℕ} (h : IsOrderedPair E p a b) : p = zOP hZ a b := by
  rcases h with ⟨l, r, hl, hr, hp⟩
  have hl' : l = zSing hZ a := zExt hZ fun x => (hl x).trans (mem_zPair hZ).symm
  have hr' : r = zPair hZ a b := zExt hZ fun x => (hr x).trans (mem_zPair hZ).symm
  subst hl'; subst hr'
  exact zExt hZ fun x => (hp x).trans (mem_zPair hZ).symm
lemma opInj {a b a' b' : ℕ} (h : zOP hZ a b = zOP hZ a' b') : a = a' ∧ b = b' := by
  have ha : a = a' := by
    have h1 : E (zSing hZ a) (zOP hZ a' b') := h ▸ (mem_zPair hZ).mpr (Or.inl rfl)
    rcases (mem_zPair hZ).mp h1 with heq | heq
    · have : E a (zSing hZ a') := heq ▸ (mem_zSing hZ).mpr rfl
      exact (mem_zSing hZ).mp this
    · have : E a' (zSing hZ a) := heq.symm ▸ (mem_zPair hZ).mpr (Or.inl rfl)
      exact ((mem_zSing hZ).mp this).symm
  subst ha
  refine ⟨rfl, ?_⟩
  by_cases hba : b = a
  · subst hba
    have h1 : E (zPair hZ b b') (zOP hZ b b) := h.symm ▸ (mem_zPair hZ).mpr (Or.inr rfl)
    have h2 : zPair hZ b b' = zSing hZ b := by
      rcases (mem_zPair hZ).mp h1 with heq | heq <;> exact heq
    have : E b' (zSing hZ b) := h2 ▸ (mem_zPair hZ).mpr (Or.inr rfl)
    exact ((mem_zSing hZ).mp this).symm
  · have h1 : E (zPair hZ a b) (zOP hZ a b') := h ▸ (mem_zPair hZ).mpr (Or.inr rfl)
    rcases (mem_zPair hZ).mp h1 with heq | heq
    · have : E b (zSing hZ a) := heq ▸ (mem_zPair hZ).mpr (Or.inr rfl)
      exact False.elim (hba ((mem_zSing hZ).mp this))
    · have : E b (zPair hZ a b') := heq ▸ (mem_zPair hZ).mpr (Or.inr rfl)
      rcases (mem_zPair hZ).mp this with rfl | rfl
      · exact False.elim (hba rfl)
      · rfl
lemma isOPair_iff {p a b : ℕ} : IsOrderedPair E p a b ↔ p = zOP hZ a b :=
  ⟨zOPair_unique hZ, fun h => h ▸ isOPair_zOPair hZ a b⟩
lemma gvIff {f a b : ℕ} : GraphValue E f a b ↔ E (zOP hZ a b) f := by
  constructor
  · rintro ⟨p, hp, h⟩; rwa [zOPair_unique hZ h] at hp
  · intro h; exact ⟨zOP hZ a b, h, isOPair_zOPair hZ a b⟩
lemma defT_zEmpty : DT E 0 (fun _ => zEmpty hZ) :=
  DT.const (zEmpty hZ)
lemma defT_zPair : DT E 2 (fun v => zPair hZ (v 0) (v 1)) :=
  DT.of_mem_iff hZ (((DS.eq 0 1).or (DS.eq 0 2)).of_iff fun v => by
    simp [mem_zPair])
lemma defT_zSing : DT E 1 (fun v => zSing hZ (v 0)) :=
  DT.comp2 (defT_zPair hZ) (DT.var 0) (DT.var 0)
lemma defT_zUnion : DT E 1 (fun v => zUnion hZ (v 0)) :=
  DT.of_mem_iff hZ ((DS.exists ((DS.mem 0 2).and (DS.mem 1 0))).of_iff fun v => by
    simp [mem_zUnion])
lemma defT_zBUnion : DT E 2 (fun v => zBUnion hZ (v 0) (v 1)) :=
  DT.comp1 (defT_zUnion hZ) (defT_zPair hZ)
lemma defT_zSucc : DT E 1 (fun v => zSucc hZ (v 0)) :=
  DT.comp2 (defT_zBUnion hZ) (DT.var 0) (defT_zSing hZ)
lemma defT_zPow : DT E 1 (fun v => zPow hZ (v 0)) :=
  DT.of_mem_iff hZ ((DS.comp2 def_IsSubset (DT.var 0) (DT.var 1)).of_iff fun v => by
    simp [mem_zPow])
lemma dTOP : DT E 2 (fun v => zOP hZ (v 0) (v 1)) :=
  DT.comp2 (defT_zPair hZ)
    (DT.comp1 (defT_zSing hZ) (DT.var 0))
    (DT.comp2 (defT_zPair hZ) (DT.var 0) (DT.var 1))
noncomputable def zSep (a : ℕ) (P : ℕ → Prop) (hP : DS E 1 (fun v => P (v 0))) : ℕ :=
  Classical.choose (hP.sep hZ a)
lemma mSep {a : ℕ} {P : ℕ → Prop} {hP : DS E 1 (fun v => P (v 0))} {x : ℕ} :
    E x (zSep hZ a P hP) ↔ E x a ∧ P x :=
  Classical.choose_spec (hP.sep hZ a) x
noncomputable def zInter (a b : ℕ) : ℕ :=
  zSep hZ a (fun x => E x b) (DS.comp2 (DS.mem 0 1) (DT.var 0) (DT.const b))
lemma mem_zInter {a b x : ℕ} : E x (zInter hZ a b) ↔ E x a ∧ E x b := mSep hZ
noncomputable def zDiff (a b : ℕ) : ℕ :=
  zSep hZ a (fun x => ¬ E x b) (DS.comp2 (DS.mem 0 1) (DT.var 0) (DT.const b)).not
lemma mem_zDiff {a b x : ℕ} : E x (zDiff hZ a b) ↔ E x a ∧ ¬ E x b := mSep hZ
lemma defT_zInter : DT E 2 (fun v => zInter hZ (v 0) (v 1)) :=
  DT.of_mem_iff hZ (((DS.mem 0 1).and (DS.mem 0 2)).of_iff fun v => by
    simp [mem_zInter])
lemma defT_zDiff : DT E 2 (fun v => zDiff hZ (v 0) (v 1)) :=
  DT.of_mem_iff hZ (((DS.mem 0 1).and (DS.mem 0 2).not).of_iff fun v => by
    simp [mem_zDiff])
noncomputable def zProd (a b : ℕ) : ℕ :=
  zSep hZ (zPow hZ (zPow hZ (zBUnion hZ a b)))
    (fun p => ∃ x y, E x a ∧ E y b ∧ p = zOP hZ x y)
    (by
      have h : DS E 3 (fun v => E (v 1) a ∧ E (v 0) b ∧ v 2 = zOP hZ (v 1) (v 0)) :=
        (DT.mem (DT.var 1) (DT.const a)).and
          ((DT.mem (DT.var 0) (DT.const b)).and
           (DT.eq (DT.var 2)
             (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))))
      exact h.exists.exists.of_iff fun v => Iff.rfl)
lemma mProd {a b p : ℕ} :
    E p (zProd hZ a b) ↔ ∃ x y, E x a ∧ E y b ∧ p = zOP hZ x y := by
  rw [zProd, mSep hZ]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨x, y, hx, hy, rfl⟩
  rw [mem_zPow hZ]
  intro z hz
  rw [mem_zPow hZ]
  intro w hw
  rcases (mem_zPair hZ).mp hz with rfl | rfl
  · rw [mem_zSing hZ] at hw; subst hw; exact (mem_zBUnion hZ).mpr (Or.inl hx)
  · rcases (mem_zPair hZ).mp hw with rfl | rfl
    · exact (mem_zBUnion hZ).mpr (Or.inl hx)
    · exact (mem_zBUnion hZ).mpr (Or.inr hy)
lemma defT_zProd : DT E 2 (fun v => zProd hZ (v 0) (v 1)) :=
  DT.of_mem_iff hZ (by
    have h : DS E 5 (fun v =>
        E (v 1) (v 3) ∧ E (v 0) (v 4) ∧ v 2 = zOP hZ (v 1) (v 0)) :=
      (DS.mem 1 3).and ((DS.mem 0 4).and
        (DT.eq (DT.var 2)
          (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))))
    exact h.exists.exists.of_iff fun v => by simp [mProd])
noncomputable def zFunSpace (a b : ℕ) : ℕ :=
  zSep hZ (zPow hZ (zProd hZ a b)) (fun f => IsFunction E f a b)
    (DS.comp3 def_IsFunction (DT.var 0) (DT.const a) (DT.const b))
lemma mem_zFunSpace {a b f : ℕ} : E f (zFunSpace hZ a b) ↔ IsFunction E f a b := by
  rw [zFunSpace, mSep hZ]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [mem_zPow hZ]
  intro p hp
  obtain ⟨x, y, hx, hy, hop⟩ := h.1 p hp
  exact (mProd hZ).mpr ⟨x, y, hx, hy, zOPair_unique hZ hop⟩
lemma defT_zFunSpace : DT E 2 (fun v => zFunSpace hZ (v 0) (v 1)) :=
  DT.of_mem_iff hZ ((DS.comp3 def_IsFunction (DT.var 0) (DT.var 1) (DT.var 2)).of_iff
    fun v => by simp [mem_zFunSpace])
/-- Function application inside `E`: unique `y` with `⟨x, y⟩ ∈_E f`, or `∅` if none/ambiguous. -/
noncomputable def zApp (f x : ℕ) : ℕ :=
  if h : ∃! y, E (zOP hZ x y) f then Classical.choose h.exists else zEmpty hZ
lemma zApp_eq {f a b x y : ℕ} (hf : IsFunction E f a b) (hx : E x a)
    (hy : GraphValue E f x y) : zApp hZ f x = y := by
  obtain ⟨y₀, ⟨hy₀b, hgv₀⟩, huniq⟩ := hf.2 x hx
  have hex : ∃! z, E (zOP hZ x z) f := by
    refine ⟨y₀, (gvIff hZ).mp hgv₀, fun z hz => ?_⟩
    obtain ⟨x', z', _, hz', hop⟩ := hf.1 _ hz
    obtain ⟨rfl, rfl⟩ := opInj hZ (zOPair_unique hZ hop)
    exact huniq z ⟨hz', (gvIff hZ).mpr hz⟩
  have hspec : E (zOP hZ x (Classical.choose hex.exists)) f := Classical.choose_spec hex.exists
  have h1 : Classical.choose hex.exists = y₀ := hex.unique hspec ((gvIff hZ).mp hgv₀)
  have h2 : y = y₀ := hex.unique ((gvIff hZ).mp hy) ((gvIff hZ).mp hgv₀)
  simp only [zApp, dif_pos hex, h1, h2]
lemma appM {f a b x : ℕ} (hf : IsFunction E f a b) (hx : E x a) :
    E (zApp hZ f x) b := by
  obtain ⟨y, ⟨hyb, hgv⟩, _⟩ := hf.2 x hx
  rwa [zApp_eq hZ hf hx hgv]
lemma graphValue_zApp {f a b x : ℕ} (hf : IsFunction E f a b) (hx : E x a) :
    GraphValue E f x (zApp hZ f x) := by
  obtain ⟨y, ⟨_, hgv⟩, _⟩ := hf.2 x hx
  rwa [zApp_eq hZ hf hx hgv]
lemma zApp_graphValue_iff {f a b x y : ℕ} (hf : IsFunction E f a b) (hx : E x a) :
    GraphValue E f x y ↔ y = zApp hZ f x :=
  ⟨fun h => (zApp_eq hZ hf hx h).symm, fun h => h ▸ graphValue_zApp hZ hf hx⟩
lemma dTApp : DT E 2 (fun v => zApp hZ (v 0) (v 1)) := by
  have hex : DS E 2 (fun v => ∃! y, E (zOP hZ (v 1) y) (v 0)) := by
    have hmem : DS E 3 (fun v => E (zOP hZ (v 2) (v 0)) (v 1)) :=
      DT.mem (DT.comp2 (dTOP hZ) (DT.var 2) (DT.var 0)) (DT.var 1)
    have huniq : DS E 4 (fun v => E (zOP hZ (v 3) (v 0)) (v 2) → v 0 = v 1) :=
      (DT.mem (DT.comp2 (dTOP hZ) (DT.var 3) (DT.var 0)) (DT.var 2)).imp
        (DS.eq 0 1)
    exact (DS.exists (hmem.and huniq.forall)).of_iff fun v => by
      simp [ExistsUnique]
  have hcond : DS E 3 (fun v =>
      (∃! y, E (zOP hZ (v 2) y) (v 1)) ∧ E (zOP hZ (v 2) (v 0)) (v 1) ∨
      ¬ (∃! y, E (zOP hZ (v 2) y) (v 1)) ∧ v 0 = zEmpty hZ) :=
    (((DS.reindex ![1, 2] hex).and
      (DT.mem (DT.comp2 (dTOP hZ) (DT.var 2) (DT.var 0)) (DT.var 1))).or
    ((DS.reindex ![1, 2] hex).not.and
      (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))).of_iff fun _ => Iff.rfl
  refine hcond.of_iff fun v => ?_
  by_cases h : ∃! y, E (zOP hZ (v 2) y) (v 1)
  · simp only [zApp, fin_comp_succ_zero, fin_comp_succ_one]
    rw [dif_pos h]
    simp only [h, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · intro hv0; exact h.unique hv0 (Classical.choose_spec h.exists)
    · intro heq; rw [heq]; exact Classical.choose_spec h.exists
  · simp only [zApp, fin_comp_succ_zero, fin_comp_succ_one]
    rw [dif_neg h]
    simp only [h, false_and, not_false_eq_true, true_and, false_or]
/-- Build an internal function `a →_E b` from a definable term `t : ℕ → ℕ`. -/
lemma zMkFun {a b : ℕ} {t : ℕ → ℕ} (ht : DT E 1 (fun v => t (v 0)))
    (hmem : ∀ x, E x a → E (t x) b) :
    ∃ f, IsFunction E f a b ∧ ∀ x, E x a → zApp hZ f x = t x := by
  have hP : DS E 1 (fun v => ∃ x, E x a ∧ v 0 = zOP hZ x (t x)) := by
    have body : DS E 2 (fun v => E (v 0) a ∧ v 1 = zOP hZ (v 0) (t (v 0))) :=
      (DT.mem (DT.var 0) (DT.const a)).and
        (DT.eq (DT.var 1)
          (DT.comp2 (dTOP hZ) (DT.var 0) (DT.comp1 ht (DT.var 0))))
    exact body.exists.of_iff fun v => by simp
  let f := zSep hZ (zProd hZ a b) (fun p => ∃ x, E x a ∧ p = zOP hZ x (t x)) hP
  have hf : IsFunction E f a b := by
    refine ⟨fun p hp => ?_, fun x hx => ?_⟩
    · rcases ((mSep hZ).mp hp).2 with ⟨x, hxa, rfl⟩
      exact ⟨x, t x, hxa, hmem x hxa, isOPair_zOPair hZ x (t x)⟩
    · refine ⟨t x, ⟨hmem x hx, (gvIff hZ).mpr ((mSep hZ).mpr
        ⟨(mProd hZ).mpr ⟨x, t x, hx, hmem x hx, rfl⟩, ⟨x, hx, rfl⟩⟩)⟩, ?_⟩
      rintro y ⟨_, hgv⟩
      rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨x', _, heq⟩
      obtain ⟨rfl, rfl⟩ := opInj hZ heq
      rfl
  refine ⟨f, hf, fun x hx => zApp_eq hZ hf hx ?_⟩
  exact (gvIff hZ).mpr ((mSep hZ).mpr
    ⟨(mProd hZ).mpr ⟨x, t x, hx, hmem x hx, rfl⟩, ⟨x, hx, rfl⟩⟩)
/-- Image of a set `a` under a definable term `t : ℕ → ℕ`. -/
lemma zImage {a : ℕ} {t : ℕ → ℕ} (ht : DT E 1 (fun v => t (v 0))) :
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ y = t x := by
  have hR : DS E 2 (fun v => v 1 = t (v 0)) :=
    (DS.reindex ![1, 0] ht).of_iff fun v => by simp [Fin.succ]
  exact hR.repl hZ a (fun x _ => ⟨t x, rfl, fun y hy => hy⟩)
lemma ord_trans {α x y : ℕ} (hα : IsOrdinal E α) (hxy : E x y) (hyα : E y α) : E x α :=
  hα.1 y x hyα hxy
lemma ord_mem_isOrd {α x : ℕ} (hα : IsOrdinal E α) (hx : E x α) : IsOrdinal E x := by
  refine ⟨hα.2.1 x hx, fun y hy => hα.2.1 y (hα.1 x y hx hy),
    fun y z hy hz => hα.2.2 y z (hα.1 x y hx hy) (hα.1 x z hx hz)⟩
lemma ord_succ {α : ℕ} (hα : IsOrdinal E α) : IsOrdinal E (zSucc hZ α) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    rcases (mSucc hZ).mp hx with h | rfl
    · exact (mSucc hZ).mpr (Or.inl (hα.1 x y h hy))
    · exact (mSucc hZ).mpr (Or.inl hy)
  · intro x hx
    rcases (mSucc hZ).mp hx with h | rfl
    · exact hα.2.1 x h
    · exact hα.1
  · intro x y hx hy
    rcases (mSucc hZ).mp hx with hx' | rfl <;>
    rcases (mSucc hZ).mp hy with hy' | rfl
    · exact hα.2.2 x y hx' hy'
    · exact Or.inr (Or.inl hx')
    · exact Or.inr (Or.inr hy')
    · exact Or.inl rfl
lemma ord_trichotomy {α β : ℕ} (hα : IsOrdinal E α) (hβ : IsOrdinal E β) :
    α = β ∨ E α β ∨ E β α := by
  let γ := zInter hZ α β
  have hγ_ord : IsOrdinal E γ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y hx hy
      rcases (mem_zInter hZ).mp hx with ⟨hxα, hxβ⟩
      exact (mem_zInter hZ).mpr ⟨hα.1 x y hxα hy, hβ.1 x y hxβ hy⟩
    · intro x hx; exact hα.2.1 x ((mem_zInter hZ).mp hx).1
    · intro x y hx hy
      exact hα.2.2 x y ((mem_zInter hZ).mp hx).1 ((mem_zInter hZ).mp hy).1
  have hsub_mem : ∀ {δ : ℕ}, IsOrdinal E δ → IsSubset E γ δ → γ = δ ∨ E γ δ := by
    intro δ hδ hsub
    by_cases heq : γ = δ
    · exact Or.inl heq
    · right
      have hne : ∃ x, E x (zDiff hZ δ γ) := by
        by_contra h
        push Not at h
        apply heq; refine zExt hZ fun x => ⟨fun hx => hsub x hx, fun hx => ?_⟩
        by_contra hng; exact h x ((mem_zDiff hZ).mpr ⟨hx, hng⟩)
      obtain ⟨m, hm, hmin⟩ := zFound hZ hne
      rcases (mem_zDiff hZ).mp hm with ⟨hmδ, hmg⟩
      have hm_eq : m = γ := by
        refine zExt hZ fun x => ⟨fun hxm => ?_, fun hxg => ?_⟩
        · have hxδ := hδ.1 m x hmδ hxm
          by_contra hxg
          exact hmin x ((mem_zDiff hZ).mpr ⟨hxδ, hxg⟩) hxm
        · rcases hδ.2.2 x m (hsub x hxg) hmδ with rfl | hxm | hmx
          · exact False.elim (hmg hxg)
          · exact hxm
          · exact False.elim (hmg (hγ_ord.1 x m hxg hmx))
      rwa [← hm_eq]
  rcases hsub_mem hα (fun x hx => ((mem_zInter hZ).mp hx).1) with hγα | hγα <;>
  rcases hsub_mem hβ (fun x hx => ((mem_zInter hZ).mp hx).2) with hγβ | hγβ
  · exact Or.inl (hγα.symm.trans hγβ)
  · exact Or.inr (Or.inl (hγα ▸ hγβ))
  · exact Or.inr (Or.inr (hγβ ▸ hγα))
  · exact False.elim (zIrrefl hZ γ ((mem_zInter hZ).mpr ⟨hγα, hγβ⟩))
lemma ord_mem_of_subset {α β : ℕ} (hα : IsOrdinal E α) (hβ : IsOrdinal E β)
    (hsub : IsSubset E α β) : α = β ∨ E α β := by
  rcases ord_trichotomy hZ hα hβ with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (zIrrefl hZ β (hsub β h))
lemma ord_subset_of_mem {α β : ℕ} (hβ : IsOrdinal E β) (h : E α β) : IsSubset E α β :=
  fun x hx => hβ.1 α x h hx
/-- Definable transfinite induction on an ordinal `α`. -/
lemma ord_ind {α : ℕ} (hα : IsOrdinal E α) {P : ℕ → Prop}
    (hP : DS E 1 (fun v => P (v 0)))
    (hstep : ∀ t, E t α → (∀ s, E s t → P s) → P t) :
    ∀ t, E t α → P t := by
  by_contra h
  push Not at h
  rcases h with ⟨t₀, ht₀, hnt₀⟩
  let B := zSep hZ α (fun x => ¬ P x) hP.not
  have hB : ∀ x, E x B ↔ E x α ∧ ¬ P x := fun _ => mSep hZ
  obtain ⟨m, hm, hmin⟩ := zFound hZ ⟨t₀, (hB t₀).mpr ⟨ht₀, hnt₀⟩⟩
  rcases (hB m).mp hm with ⟨hmα, hnm⟩
  apply hnm
  apply hstep m hmα
  intro s hsm
  by_contra hns
  exact hmin s ((hB s).mpr ⟨hα.1 m s hmα hsm, hns⟩) hsm
/-- Minimum element of a nonempty definable subset of an ordinal `α`. -/
lemma ord_min {α : ℕ} (hα : IsOrdinal E α) {P : ℕ → Prop}
    (hP : DS E 1 (fun v => P (v 0)))
    (hne : ∃ x, E x α ∧ P x) :
    ∃ m, E m α ∧ P m ∧ ∀ y, E y α → P y → m = y ∨ E m y := by
  rcases hne with ⟨x₀, hx₀, hPx₀⟩
  let B := zSep hZ α P hP
  have hB : ∀ x, E x B ↔ E x α ∧ P x := fun _ => mSep hZ
  obtain ⟨m, hm, hmin⟩ := zFound hZ ⟨x₀, (hB x₀).mpr ⟨hx₀, hPx₀⟩⟩
  rcases (hB m).mp hm with ⟨hmα, hPm⟩
  refine ⟨m, hmα, hPm, fun y hyα hPy => ?_⟩
  rcases hα.2.2 m y hmα hyα with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (hmin y ((hB y).mpr ⟨hyα, hPy⟩) h)
/-- Restriction of a function `f` to a subset `a` of its domain. -/
noncomputable def zRestrict (f a : ℕ) : ℕ :=
  zSep hZ f (fun p => ∃ x y, E x a ∧ p = zOP hZ x y) (by
    have h : DS E 3 (fun v => E (v 1) a ∧ v 2 = zOP hZ (v 1) (v 0)) :=
      (DT.mem (DT.var 1) (DT.const a)).and
        (DT.eq (DT.var 2)
          (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))
    exact h.exists.exists.of_iff fun _ => by simp)
lemma mem_zRestrict {f a p : ℕ} :
    E p (zRestrict hZ f a) ↔ E p f ∧ ∃ x y, E x a ∧ p = zOP hZ x y := mSep hZ
lemma defT_zRestrict : DT E 2 (fun v => zRestrict hZ (v 0) (v 1)) :=
  DT.of_mem_iff hZ (by
    have h : DS E 5 (fun v => E (v 1) (v 4) ∧ v 2 = zOP hZ (v 1) (v 0)) :=
      (DS.mem 1 4).and
        (DT.eq (DT.var 2)
          (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))
    exact ((DS.mem 0 1).and h.exists.exists).of_iff fun _ => by
      simp [mem_zRestrict])
/-- Transfinite Recursion on an ordinal `α`. -/
lemma ord_rec {α : ℕ} (hα : IsOrdinal E α) {step : ℕ → ℕ → ℕ}
    (hstep : DT E 2 (fun v => step (v 0) (v 1))) :
    ∃ F B, IsFunction E F α B ∧
      ∀ t, E t α → zApp hZ F t = step t (zRestrict hZ F t) := by
  let IsFnDom (g β : ℕ) : Prop :=
    (∀ p, E p g → ∃ x y, E x β ∧ p = zOP hZ x y) ∧
    (∀ x, E x β → ∃! y, E (zOP hZ x y) g)
  let Attempt (β g : ℕ) : Prop :=
    IsOrdinal E β ∧ IsSubset E β α ∧ IsFnDom g β ∧
    ∀ t, E t β → zApp hZ g t = step t (zRestrict hZ g t)
  have hdef_IsFnDom : DS E 2 (fun v => IsFnDom (v 0) (v 1)) := by
    have h1 : DS E 2 (fun v => ∀ p, E p (v 0) → ∃ x y, E x (v 1) ∧ p = zOP hZ x y) := by
      have body : DS E 5 (fun v => E (v 1) (v 4) ∧ v 2 = zOP hZ (v 1) (v 0)) :=
        (DS.mem 1 4).and (DT.eq (DT.var 2)
          (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))
      exact (DS.forall ((DS.mem 0 1).imp body.exists.exists)).of_iff fun _ => by
        simp
    have h2 : DS E 2 (fun v => ∀ x, E x (v 1) → ∃! y, E (zOP hZ x y) (v 0)) := by
      have uniq : DS E 5 (fun v => E (zOP hZ (v 2) (v 0)) (v 3) → v 0 = v 1) :=
        (DT.mem (DT.comp2 (dTOP hZ) (DT.var 2) (DT.var 0)) (DT.var 3)).imp
          (DS.eq 0 1)
      have body : DS E 4 (fun v => E (zOP hZ (v 1) (v 0)) (v 2) ∧
          ∀ y', E (zOP hZ (v 1) y') (v 2) → y' = v 0) :=
        ((DT.mem (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)) (DT.var 2)).and
          uniq.forall).of_iff fun _ => by simp
      exact (DS.forall ((DS.mem 0 2).imp body.exists)).of_iff fun _ => by
        simp [ExistsUnique]
    exact h1.and h2
  have hdef_Attempt : DS E 2 (fun v => Attempt (v 0) (v 1)) := by
    have h1 : DS E 2 (fun v => IsOrdinal E (v 0)) := DS.comp1 def_IsOrdinal (DT.var 0)
    have h2 : DS E 2 (fun v => IsSubset E (v 0) α) := DS.comp2 def_IsSubset (DT.var 0) (DT.const α)
    have h3 : DS E 2 (fun v => IsFnDom (v 1) (v 0)) := DS.comp2 hdef_IsFnDom (DT.var 1) (DT.var 0)
    have h4 : DS E 2 (fun v => ∀ t, E t (v 0) → zApp hZ (v 1) t = step t (zRestrict hZ (v 1) t)) :=
      (DS.forall ((DS.mem 0 1).imp
        (DT.eq
          (DT.comp2 (dTApp hZ) (DT.var 2) (DT.var 0))
          (DT.comp2 hstep (DT.var 0)
            (DT.comp2 (defT_zRestrict hZ) (DT.var 2) (DT.var 0)))))).of_iff fun v => by
        simp
    exact (h1.and (h2.and (h3.and h4))).of_iff fun v => by simp [Attempt]
  have app_mem_dom : ∀ {g β x}, IsFnDom g β → E x β → E (zOP hZ x (zApp hZ g x)) g := by
    intro g β x hg hx
    have hex := hg.2 x hx
    simp only [zApp, dif_pos hex]
    exact Classical.choose_spec hex.exists
  have app_eq_dom : ∀ {g β x y}, IsFnDom g β → E x β → E (zOP hZ x y) g → zApp hZ g x = y := by
    intro g β x y hg hx hmem
    have hex := hg.2 x hx
    simp only [zApp, dif_pos hex]
    exact hex.unique (Classical.choose_spec hex.exists) hmem
  have attempt_agree : ∀ {β₁ g₁ β₂ g₂}, Attempt β₁ g₁ → Attempt β₂ g₂ →
      ∀ t, E t β₁ → E t β₂ → zApp hZ g₁ t = zApp hZ g₂ t := by
    intro β₁ g₁ β₂ g₂ ha₁ ha₂
    have hP : DS E 1 (fun v => E (v 0) β₂ → zApp hZ g₁ (v 0) = zApp hZ g₂ (v 0)) :=
      (DT.mem (DT.var 0) (DT.const β₂)).imp
        (DT.eq (DT.comp2 (dTApp hZ) (DT.const g₁) (DT.var 0))
                    (DT.comp2 (dTApp hZ) (DT.const g₂) (DT.var 0)))
    exact ord_ind hZ ha₁.1 hP fun t ht₁ ih ht₂ => by
      rw [ha₁.2.2.2 t ht₁, ha₂.2.2.2 t ht₂]
      congr 1
      refine zExt hZ fun p => ?_
      simp only [mem_zRestrict hZ]
      constructor
      · rintro ⟨hp, x, y, hxt, rfl⟩
        have hx₁ := ha₁.1.1 t x ht₁ hxt
        have hx₂ := ha₂.1.1 t x ht₂ hxt
        have hy : y = zApp hZ g₁ x := (app_eq_dom ha₁.2.2.1 hx₁ hp).symm
        rw [hy, ih x hxt hx₂]
        exact ⟨app_mem_dom ha₂.2.2.1 hx₂, x, zApp hZ g₂ x, hxt, rfl⟩
      · rintro ⟨hp, x, y, hxt, rfl⟩
        have hx₁ := ha₁.1.1 t x ht₁ hxt
        have hx₂ := ha₂.1.1 t x ht₂ hxt
        have hy : y = zApp hZ g₂ x := (app_eq_dom ha₂.2.2.1 hx₂ hp).symm
        rw [hy, ← ih x hxt hx₂]
        exact ⟨app_mem_dom ha₁.2.2.1 hx₁, x, zApp hZ g₁ x, hxt, rfl⟩
  have attempt_unique : ∀ {β g₁ g₂}, Attempt β g₁ → Attempt β g₂ → g₁ = g₂ := by
    intro β g₁ g₂ ha₁ ha₂
    refine zExt hZ fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨x, y, hx, rfl⟩ := ha₁.2.2.1.1 p hp
      have hy := app_eq_dom ha₁.2.2.1 hx hp
      rw [← hy, attempt_agree ha₁ ha₂ x hx hx]
      exact app_mem_dom ha₂.2.2.1 hx
    · obtain ⟨x, y, hx, rfl⟩ := ha₂.2.2.1.1 p hp
      have hy := app_eq_dom ha₂.2.2.1 hx hp
      rw [← hy, ← attempt_agree ha₁ ha₂ x hx hx]
      exact app_mem_dom ha₁.2.2.1 hx
  have hExSucc : ∀ β, E β α → ∃ g, Attempt (zSucc hZ β) g := by
    have hP : DS E 1 (fun v => ∃ g, Attempt (zSucc hZ (v 0)) g) :=
      (DS.comp2 hdef_Attempt
        (DT.comp1 (defT_zSucc hZ) (DT.var 1)) (DT.var 0)).exists.of_iff
        fun v => by simp
    exact ord_ind hZ hα hP fun β hβα ih => by
      have hβ_ord := ord_mem_isOrd hZ hα hβα
      have hR : DS E 2 (fun v => Attempt (zSucc hZ (v 0)) (v 1)) :=
        DS.comp2 hdef_Attempt (DT.comp1 (defT_zSucc hZ) (DT.var 0)) (DT.var 1)
      obtain ⟨fam, hfam⟩ := hR.repl hZ β fun γ hγβ => by
        obtain ⟨g, hg⟩ := ih γ hγβ
        exact ⟨g, hg, fun g' hg' => attempt_unique hg' hg⟩
      let g_lt := zUnion hZ fam
      have hg_lt_dom : IsFnDom g_lt β := by
        refine ⟨?_, ?_⟩
        · intro p hp
          obtain ⟨g, hgfam, hpg⟩ := (mem_zUnion hZ).mp hp
          obtain ⟨γ, hγβ, hg⟩ := (hfam g).mp hgfam
          obtain ⟨x, y, hx, rfl⟩ := hg.2.2.1.1 p hpg
          have hxβ : E x β := by
            rcases (mSucc hZ).mp hx with h | rfl
            · exact hβ_ord.1 γ x hγβ h
            · exact hγβ
          exact ⟨x, y, hxβ, rfl⟩
        · intro x hxβ
          obtain ⟨gx, hgx⟩ := ih x hxβ
          have hgx_fam : E gx fam := (hfam gx).mpr ⟨x, hxβ, hgx⟩
          have hx_s : E x (zSucc hZ x) := (mSucc hZ).mpr (Or.inr rfl)
          refine ⟨zApp hZ gx x, (mem_zUnion hZ).mpr ⟨gx, hgx_fam, app_mem_dom hgx.2.2.1 hx_s⟩, ?_⟩
          intro y hy
          obtain ⟨g, hgfam, hpg⟩ := (mem_zUnion hZ).mp hy
          obtain ⟨γ, hγβ, hg⟩ := (hfam g).mp hgfam
          obtain ⟨x', y', hx', heq⟩ := hg.2.2.1.1 _ hpg
          obtain ⟨rfl, rfl⟩ := opInj hZ heq
          rw [← app_eq_dom hg.2.2.1 hx' hpg]
          exact attempt_agree hg hgx x hx' hx_s
      have hg_lt : Attempt β g_lt := by
        refine ⟨hβ_ord, ord_subset_of_mem hZ hα hβα, hg_lt_dom, ?_⟩
        intro t htβ
        obtain ⟨gt, hgt⟩ := ih t htβ
        have hgt_fam : E gt fam := (hfam gt).mpr ⟨t, htβ, hgt⟩
        have ht_s : E t (zSucc hZ t) := (mSucc hZ).mpr (Or.inr rfl)
        have h1 : zApp hZ g_lt t = zApp hZ gt t :=
          app_eq_dom hg_lt_dom htβ ((mem_zUnion hZ).mpr ⟨gt, hgt_fam, app_mem_dom hgt.2.2.1 ht_s⟩)
        rw [h1, hgt.2.2.2 t ht_s]
        congr 1
        refine zExt hZ fun p => ?_
        simp only [mem_zRestrict hZ]
        constructor
        · rintro ⟨hp, x, y, hxt, rfl⟩
          exact ⟨(mem_zUnion hZ).mpr ⟨gt, hgt_fam, hp⟩, x, y, hxt, rfl⟩
        · rintro ⟨hp, x, y, hxt, rfl⟩
          obtain ⟨g, hgfam, hpg⟩ := (mem_zUnion hZ).mp hp
          obtain ⟨γ, hγβ, hg⟩ := (hfam g).mp hgfam
          obtain ⟨x', y', hx', heq⟩ := hg.2.2.1.1 _ hpg
          obtain ⟨rfl, rfl⟩ := opInj hZ heq
          have hx_ts : E x (zSucc hZ t) := (mSucc hZ).mpr (Or.inl hxt)
          have hy : y = zApp hZ gt x :=
            (app_eq_dom hg.2.2.1 hx' hpg).symm.trans (attempt_agree hg hgt x hx' hx_ts)
          rw [hy]
          exact ⟨app_mem_dom hgt.2.2.1 hx_ts, x, zApp hZ gt x, hxt, rfl⟩
      let g_new := zBUnion hZ g_lt (zSing hZ (zOP hZ β (step β g_lt)))
      have hg_new_dom : IsFnDom g_new (zSucc hZ β) := by
        refine ⟨?_, ?_⟩
        · intro p hp
          rcases (mem_zBUnion hZ).mp hp with hp' | hp'
          · obtain ⟨x, y, hx, rfl⟩ := hg_lt.2.2.1.1 p hp'
            exact ⟨x, y, (mSucc hZ).mpr (Or.inl hx), rfl⟩
          · rw [mem_zSing hZ] at hp'; subst hp'
            exact ⟨β, step β g_lt, (mSucc hZ).mpr (Or.inr rfl), rfl⟩
        · intro x hx
          rcases (mSucc hZ).mp hx with hxβ | rfl
          · obtain ⟨y, hy, huniq⟩ := hg_lt.2.2.1.2 x hxβ
            refine ⟨y, (mem_zBUnion hZ).mpr (Or.inl hy), fun y' hy' => ?_⟩
            rcases (mem_zBUnion hZ).mp hy' with h1 | h2
            · exact huniq y' h1
            · rw [mem_zSing hZ] at h2; obtain ⟨hxb, _⟩ := opInj hZ h2
              exact False.elim (zIrrefl hZ _ (hxb ▸ hxβ))
          · refine ⟨step x g_lt, (mem_zBUnion hZ).mpr (Or.inr ((mem_zSing hZ).mpr rfl)), fun y' hy' => ?_⟩
            rcases (mem_zBUnion hZ).mp hy' with h1 | h2
            · obtain ⟨x', _, hx'β, heq⟩ := hg_lt.2.2.1.1 _ h1
              obtain ⟨rfl, _⟩ := opInj hZ heq; exact False.elim (zIrrefl hZ _ hx'β)
            · rw [mem_zSing hZ] at h2; exact (opInj hZ h2).2
      refine ⟨g_new, ord_succ hZ hβ_ord, ?_, hg_new_dom, ?_⟩
      · intro x hx
        rcases (mSucc hZ).mp hx with h | rfl
        · exact hα.1 β x hβα h
        · exact hβα
      · intro t ht
        rcases (mSucc hZ).mp ht with htβ | rfl
        · have happ : zApp hZ g_new t = zApp hZ g_lt t :=
            app_eq_dom hg_new_dom ht ((mem_zBUnion hZ).mpr (Or.inl (app_mem_dom hg_lt.2.2.1 htβ)))
          rw [happ, hg_lt.2.2.2 t htβ]
          congr 1
          refine zExt hZ fun p => ?_
          simp only [mem_zRestrict hZ]
          constructor
          · rintro ⟨hp, x, y, hxt, rfl⟩
            exact ⟨(mem_zBUnion hZ).mpr (Or.inl hp), x, y, hxt, rfl⟩
          · rintro ⟨hp, x, y, hxt, rfl⟩
            rcases (mem_zBUnion hZ).mp hp with h1 | h2
            · exact ⟨h1, x, y, hxt, rfl⟩
            · rw [mem_zSing hZ] at h2; obtain ⟨rfl, _⟩ := opInj hZ h2
              exact False.elim (zAsymm hZ htβ hxt)
        · have happ : zApp hZ g_new t = step t g_lt :=
            app_eq_dom hg_new_dom ht ((mem_zBUnion hZ).mpr (Or.inr ((mem_zSing hZ).mpr rfl)))
          rw [happ]
          congr 1
          refine zExt hZ fun p => ?_
          simp only [mem_zRestrict hZ]
          constructor
          · intro hp
            obtain ⟨x, y, hxβ, rfl⟩ := hg_lt.2.2.1.1 p hp
            exact ⟨(mem_zBUnion hZ).mpr (Or.inl hp), x, y, hxβ, rfl⟩
          · rintro ⟨hp, x, y, hxβ, rfl⟩
            rcases (mem_zBUnion hZ).mp hp with h1 | h2
            · exact h1
            · rw [mem_zSing hZ] at h2; obtain ⟨rfl, _⟩ := opInj hZ h2
              exact False.elim (zIrrefl hZ _ hxβ)
  have hR : DS E 2 (fun v => Attempt (zSucc hZ (v 0)) (v 1)) :=
    DS.comp2 hdef_Attempt (DT.comp1 (defT_zSucc hZ) (DT.var 0)) (DT.var 1)
  obtain ⟨fam, hfam⟩ := hR.repl hZ α fun β hβα => by
    obtain ⟨g, hg⟩ := hExSucc β hβα
    exact ⟨g, hg, fun g' hg' => attempt_unique hg' hg⟩
  let F := zUnion hZ fam
  have hF_dom : IsFnDom F α := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨g, hgfam, hpg⟩ := (mem_zUnion hZ).mp hp
      obtain ⟨β, hβα, hg⟩ := (hfam g).mp hgfam
      obtain ⟨x, y, hx, rfl⟩ := hg.2.2.1.1 p hpg
      exact ⟨x, y, by rcases (mSucc hZ).mp hx with h | rfl; exact hα.1 β x hβα h; exact hβα, rfl⟩
    · intro x hxα
      obtain ⟨gx, hgx⟩ := hExSucc x hxα
      have hx_s : E x (zSucc hZ x) := (mSucc hZ).mpr (Or.inr rfl)
      refine ⟨zApp hZ gx x, (mem_zUnion hZ).mpr ⟨gx, (hfam gx).mpr ⟨x, hxα, hgx⟩,
        app_mem_dom hgx.2.2.1 hx_s⟩, ?_⟩
      intro y hy
      obtain ⟨g, hgfam, hpg⟩ := (mem_zUnion hZ).mp hy
      obtain ⟨β, hβα, hg⟩ := (hfam g).mp hgfam
      obtain ⟨x', y', hx', heq⟩ := hg.2.2.1.1 _ hpg
      obtain ⟨rfl, rfl⟩ := opInj hZ heq
      rw [← app_eq_dom hg.2.2.1 hx' hpg]
      exact attempt_agree hg hgx x hx' hx_s
  obtain ⟨B, hB⟩ := zImage hZ (a := α) (t := fun t => zApp hZ F t)
    (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))
  refine ⟨F, B, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨x, y, hxα, rfl⟩ := hF_dom.1 p hp
    have hy : y = zApp hZ F x := (app_eq_dom hF_dom hxα hp).symm
    exact ⟨x, y, hxα, (hB y).mpr ⟨x, hxα, hy⟩, isOPair_zOPair hZ x y⟩
  · intro x hxα
    refine ⟨zApp hZ F x, ⟨(hB _).mpr ⟨x, hxα, rfl⟩, (gvIff hZ).mpr (app_mem_dom hF_dom hxα)⟩, ?_⟩
    rintro y ⟨_, hgv⟩
    exact (app_eq_dom hF_dom hxα ((gvIff hZ).mp hgv)).symm
  · intro t htα
    obtain ⟨gt, hgt⟩ := hExSucc t htα
    have ht_s : E t (zSucc hZ t) := (mSucc hZ).mpr (Or.inr rfl)
    have hgt_fam : E gt fam := (hfam gt).mpr ⟨t, htα, hgt⟩
    have happ : zApp hZ F t = zApp hZ gt t :=
      app_eq_dom hF_dom htα ((mem_zUnion hZ).mpr ⟨gt, hgt_fam, app_mem_dom hgt.2.2.1 ht_s⟩)
    rw [happ, hgt.2.2.2 t ht_s]
    congr 1
    refine zExt hZ fun p => ?_
    simp only [mem_zRestrict hZ]
    constructor
    · rintro ⟨hp, x, y, hxt, rfl⟩
      exact ⟨(mem_zUnion hZ).mpr ⟨gt, hgt_fam, hp⟩, x, y, hxt, rfl⟩
    · rintro ⟨hp, x, y, hxt, rfl⟩
      obtain ⟨g, hgfam, hpg⟩ := (mem_zUnion hZ).mp hp
      obtain ⟨β, hβα, hg⟩ := (hfam g).mp hgfam
      obtain ⟨x', y', hx', heq⟩ := hg.2.2.1.1 _ hpg
      obtain ⟨rfl, rfl⟩ := opInj hZ heq
      have hx_ts : E x (zSucc hZ t) := (mSucc hZ).mpr (Or.inl hxt)
      have hy : y = zApp hZ gt x :=
        (app_eq_dom hg.2.2.1 hx' hpg).symm.trans (attempt_agree hg hgt x hx' hx_ts)
      rw [hy]
      exact ⟨app_mem_dom hgt.2.2.1 hx_ts, x, zApp hZ gt x, hxt, rfl⟩
/-- Internal injection `f : a ↪_E b`. -/
def IsInjection (f a b : ℕ) : Prop :=
  IsFunction E f a b ∧
  ∀ x₁ x₂ y, E x₁ a → E x₂ a → GraphValue E f x₁ y → GraphValue E f x₂ y → x₁ = x₂
def HasInjection (a b : ℕ) : Prop := ∃ f, IsInjection (E := E) f a b
lemma def_IsInjection : DS E 3 (fun v => IsInjection (E := E) (v 0) (v 1) (v 2)) := by
  have h1 := def_IsFunction (E := E)
  have h2 : DS E 3 (fun v =>
      ∀ x₁ x₂ y, E x₁ (v 1) → E x₂ (v 1) →
        GraphValue E (v 0) x₁ y → GraphValue E (v 0) x₂ y → x₁ = x₂) := by
    have body : DS E 6 (fun v =>
        (E (v 2) (v 4) ∧ E (v 1) (v 4) ∧
         GraphValue E (v 3) (v 2) (v 0) ∧ GraphValue E (v 3) (v 1) (v 0)) → v 2 = v 1) :=
      ((DS.mem 2 4).and ((DS.mem 1 4).and
        ((DS.comp3 def_GraphValue (DT.var 3) (DT.var 2) (DT.var 0)).and
         (DS.comp3 def_GraphValue (DT.var 3) (DT.var 1) (DT.var 0))))).imp
        (DS.eq 2 1)
    exact body.forall.forall.forall.of_iff fun _ => by simp [and_imp]
  exact (h1.and h2).of_iff fun _ => Iff.rfl
lemma def_HasInjection : DS E 2 (fun v => HasInjection (E := E) (v 0) (v 1)) :=
  (DS.comp3 (def_IsInjection (E := E) hZ) (DT.var 0) (DT.var 1) (DT.var 2)).exists.of_iff
    fun _ => Iff.rfl
lemma injApp {f a b : ℕ} :
    IsInjection (E := E) f a b ↔
    IsFunction E f a b ∧ ∀ x₁ x₂, E x₁ a → E x₂ a → zApp hZ f x₁ = zApp hZ f x₂ → x₁ = x₂ := by
  constructor
  · rintro ⟨hf, hinj⟩
    refine ⟨hf, fun x₁ x₂ hx₁ hx₂ heq => ?_⟩
    exact hinj x₁ x₂ (zApp hZ f x₁) hx₁ hx₂ (graphValue_zApp hZ hf hx₁)
      (heq ▸ graphValue_zApp hZ hf hx₂)
  · rintro ⟨hf, hinj⟩
    refine ⟨hf, fun x₁ x₂ y hx₁ hx₂ h1 h2 => ?_⟩
    exact hinj x₁ x₂ hx₁ hx₂ ((zApp_eq hZ hf hx₁ h1).trans (zApp_eq hZ hf hx₂ h2).symm)
lemma hasBij_iff_inj_surj {a b : ℕ} :
    HasBijection E a b ↔
    ∃ f, IsInjection (E := E) f a b ∧ ∀ y, E y b → ∃ x, E x a ∧ zApp hZ f x = y := by
  constructor
  · rintro ⟨f, hf, hbij⟩
    refine ⟨f, (injApp hZ).mpr ⟨hf, fun x₁ x₂ hx₁ hx₂ heq => ?_⟩, fun y hy => ?_⟩
    · obtain ⟨x₀, _, huniq⟩ := hbij (zApp hZ f x₁) (appM hZ hf hx₁)
      have h1 := huniq x₁ ⟨hx₁, graphValue_zApp hZ hf hx₁⟩
      have h2 := huniq x₂ ⟨hx₂, heq ▸ graphValue_zApp hZ hf hx₂⟩
      exact h1.trans h2.symm
    · obtain ⟨x, ⟨hx, hgv⟩, _⟩ := hbij y hy
      exact ⟨x, hx, zApp_eq hZ hf hx hgv⟩
  · rintro ⟨f, hf, hsurj⟩
    refine ⟨f, hf.1, fun y hy => ?_⟩
    obtain ⟨x, hx, hfx⟩ := hsurj y hy
    refine ⟨x, ⟨hx, hfx ▸ graphValue_zApp hZ hf.1 hx⟩, ?_⟩
    rintro x' ⟨hx', hgv'⟩
    exact ((injApp hZ).mp hf).2 x' x hx' hx ((zApp_eq hZ hf.1 hx' hgv').trans hfx.symm)
lemma zBij_refl (a : ℕ) : HasBijection E a a := by
  obtain ⟨f, hf, happ⟩ := zMkFun hZ (a := a) (b := a) (t := fun x => x) (DT.var 0) (fun _ hx => hx)
  rw [hasBij_iff_inj_surj hZ]
  refine ⟨f, (injApp hZ).mpr ⟨hf, fun x₁ x₂ hx₁ hx₂ h => ?_⟩, fun y hy => ⟨y, hy, happ y hy⟩⟩
  rwa [happ x₁ hx₁, happ x₂ hx₂] at h
lemma zBij_symm {a b : ℕ} (h : HasBijection E a b) : HasBijection E b a := by
  rcases h with ⟨f, hf, hbij⟩
  have hP : DS E 1 (fun v => ∃ x y, E x a ∧ E y b ∧ v 0 = zOP hZ y x ∧ GraphValue E f x y) := by
    have body : DS E 3 (fun v =>
        E (v 1) a ∧ E (v 0) b ∧ v 2 = zOP hZ (v 0) (v 1) ∧ GraphValue E f (v 1) (v 0)) :=
      (DT.mem (DT.var 1) (DT.const a)).and
        ((DT.mem (DT.var 0) (DT.const b)).and
          ((DT.eq (DT.var 2)
            (DT.comp2 (dTOP hZ) (DT.var 0) (DT.var 1))).and
           (DS.comp3 def_GraphValue (DT.const f) (DT.var 1) (DT.var 0))))
    exact body.exists.exists.of_iff fun _ => by simp
  let g := zSep hZ (zProd hZ b a) (fun p => ∃ x y, E x a ∧ E y b ∧ p = zOP hZ y x ∧ GraphValue E f x y) hP
  have hgv_g : ∀ y x, E y b → E x a → (GraphValue E g y x ↔ GraphValue E f x y) := by
    intro y x hy hx
    rw [gvIff hZ, mSep hZ]
    constructor
    · rintro ⟨_, x', y', _, _, heq, hgv⟩
      obtain ⟨rfl, rfl⟩ := opInj hZ heq
      exact hgv
    · intro hgv
      exact ⟨(mProd hZ).mpr ⟨y, x, hy, hx, rfl⟩, x, y, hx, hy, rfl, hgv⟩
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rcases ((mSep hZ).mp hp).2 with ⟨x, y, hx, hy, rfl, _⟩
    exact ⟨y, x, hy, hx, isOPair_zOPair hZ y x⟩
  · intro y hy
    obtain ⟨x, ⟨hx, hgv⟩, huniq⟩ := hbij y hy
    refine ⟨x, ⟨hx, (hgv_g y x hy hx).mpr hgv⟩, ?_⟩
    rintro x' ⟨hx', hgv'⟩
    exact huniq x' ⟨hx', (hgv_g y x' hy hx').mp hgv'⟩
  · intro x hx
    obtain ⟨y, ⟨hy, hgv⟩, huniq⟩ := hf.2 x hx
    refine ⟨y, ⟨hy, (hgv_g y x hy hx).mpr hgv⟩, ?_⟩
    rintro y' ⟨hy', hgv'⟩
    exact huniq y' ⟨hy', (hgv_g y' x hy' hx).mp hgv'⟩
lemma zBij_trans {a b c : ℕ} (h1 : HasBijection E a b) (h2 : HasBijection E b c) :
    HasBijection E a c := by
  rw [hasBij_iff_inj_surj hZ] at h1 h2 ⊢
  rcases h1 with ⟨f, hf, hsf⟩
  rcases h2 with ⟨g, hg, hsg⟩
  obtain ⟨k, hk, happ⟩ := zMkFun hZ (a := a) (b := c) (t := fun x => zApp hZ g (zApp hZ f x))
    (DT.comp2 (dTApp hZ) (DT.const g)
      (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0)))
    (fun x hx => appM hZ hg.1 (appM hZ hf.1 hx))
  refine ⟨k, (injApp hZ).mpr ⟨hk, fun x₁ x₂ hx₁ hx₂ heq => ?_⟩, fun z hz => ?_⟩
  · rw [happ x₁ hx₁, happ x₂ hx₂] at heq
    have hf12 := ((injApp hZ).mp hg).2 _ _ (appM hZ hf.1 hx₁) (appM hZ hf.1 hx₂) heq
    exact ((injApp hZ).mp hf).2 x₁ x₂ hx₁ hx₂ hf12
  · obtain ⟨y, hy, hgy⟩ := hsg z hz
    obtain ⟨x, hx, hfx⟩ := hsf y hy
    exact ⟨x, hx, by rw [happ x hx, hfx, hgy]⟩
lemma zInj_comp {a b c : ℕ} (h1 : HasInjection (E := E) a b) (h2 : HasInjection (E := E) b c) :
    HasInjection (E := E) a c := by
  rcases h1 with ⟨f, hf⟩
  rcases h2 with ⟨g, hg⟩
  obtain ⟨k, hk, happ⟩ := zMkFun hZ (a := a) (b := c) (t := fun x => zApp hZ g (zApp hZ f x))
    (DT.comp2 (dTApp hZ) (DT.const g)
      (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0)))
    (fun x hx => appM hZ hg.1 (appM hZ hf.1 hx))
  refine ⟨k, (injApp hZ).mpr ⟨hk, fun x₁ x₂ hx₁ hx₂ heq => ?_⟩⟩
  rw [happ x₁ hx₁, happ x₂ hx₂] at heq
  have hf12 := ((injApp hZ).mp hg).2 _ _ (appM hZ hf.1 hx₁) (appM hZ hf.1 hx₂) heq
  exact ((injApp hZ).mp hf).2 x₁ x₂ hx₁ hx₂ hf12
lemma zInj_of_bij {a b : ℕ} (h : HasBijection E a b) : HasInjection (E := E) a b := by
  obtain ⟨f, hf, _⟩ := (hasBij_iff_inj_surj hZ).mp h
  exact ⟨f, hf⟩
lemma zInj_of_subset {a b : ℕ} (hsub : IsSubset E a b) : HasInjection (E := E) a b := by
  obtain ⟨f, hf, happ⟩ := zMkFun hZ (a := a) (b := b) (t := fun x => x) (DT.var 0) hsub
  exact ⟨f, (injApp hZ).mpr ⟨hf, fun x₁ x₂ hx₁ hx₂ h => by rwa [happ x₁ hx₁, happ x₂ hx₂] at h⟩⟩
/-- Range of an internal function `f : a →_E b`. -/
noncomputable def zRange (f a b : ℕ) : ℕ :=
  zSep hZ b (fun y => ∃ x, E x a ∧ GraphValue E f x y) (by
    have body : DS E 2 (fun v => E (v 0) a ∧ GraphValue E f (v 0) (v 1)) :=
      (DT.mem (DT.var 0) (DT.const a)).and
        (DS.comp3 def_GraphValue (DT.const f) (DT.var 0) (DT.var 1))
    exact body.exists.of_iff fun _ => by simp)
lemma mem_zRange {f a b y : ℕ} (hf : IsFunction E f a b) :
    E y (zRange hZ f a b) ↔ ∃ x, E x a ∧ zApp hZ f x = y := by
  rw [zRange, mSep hZ]
  constructor
  · rintro ⟨_, x, hx, hgv⟩; exact ⟨x, hx, zApp_eq hZ hf hx hgv⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨appM hZ hf hx, x, hx, graphValue_zApp hZ hf hx⟩
lemma zBij_range_of_inj {f a b : ℕ} (hf : IsInjection (E := E) f a b) :
    HasBijection E a (zRange hZ f a b) := by
  obtain ⟨g, hg, happ⟩ := zMkFun hZ (a := a) (b := zRange hZ f a b) (t := fun x => zApp hZ f x)
    (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0))
    (fun x hx => (mem_zRange hZ hf.1).mpr ⟨x, hx, rfl⟩)
  rw [hasBij_iff_inj_surj hZ]
  refine ⟨g, (injApp hZ).mpr ⟨hg, fun x₁ x₂ hx₁ hx₂ heq => ?_⟩, fun y hy => ?_⟩
  · rw [happ x₁ hx₁, happ x₂ hx₂] at heq
    exact ((injApp hZ).mp hf).2 x₁ x₂ hx₁ hx₂ heq
  · obtain ⟨x, hx, hfx⟩ := (mem_zRange hZ hf.1).mp hy
    exact ⟨x, hx, (happ x hx).trans hfx⟩
lemma zGlobalChoice (A : ℕ) :
    ∃ ch, IsFunction E ch (zDiff hZ (zPow hZ A) (zSing hZ (zEmpty hZ))) A ∧
      ∀ s, IsSubset E s A → (∃ y, E y s) → E (zApp hZ ch s) s := by
  let D := zDiff hZ (zPow hZ A) (zSing hZ (zEmpty hZ))
  have hne : ∀ s, E s D → ∃ y, E y s := by
    intro s hs
    rcases (mem_zDiff hZ).mp hs with ⟨_, hne_e⟩
    by_contra h
    push Not at h
    apply hne_e
    rw [mem_zSing hZ]
    exact zExt hZ fun x => ⟨fun hx => False.elim (h x hx), fun hx => False.elim (not_mem_zEmpty hZ x hx)⟩
  obtain ⟨u, f, hu, hf, hmem⟩ := hZ.2.2.2.2.2.2.2.2.2 D hne
  obtain ⟨ch, hch, happ⟩ := zMkFun hZ (a := D) (b := A) (t := fun s => zApp hZ f s)
    (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0))
    (fun s hs => by
      have hy : E (zApp hZ f s) s := hmem s (zApp hZ f s) hs (graphValue_zApp hZ hf hs)
      exact (mem_zPow hZ).mp ((mem_zDiff hZ).mp hs).1 _ hy)
  refine ⟨ch, hch, fun s hsub ⟨y, hy⟩ => ?_⟩
  have hsD : E s D := (mem_zDiff hZ).mpr ⟨(mem_zPow hZ).mpr hsub, fun hse => by
    rw [mem_zSing hZ] at hse; subst hse; exact not_mem_zEmpty hZ y hy⟩
  rw [happ s hsD]
  exact hmem s (zApp hZ f s) hsD (graphValue_zApp hZ hf hsD)
lemma zChooseFam {a : ℕ} {F : ℕ → ℕ} (hF : DT E 1 (fun v => F (v 0)))
    (hne : ∀ x, E x a → ∃ y, E y (F x)) :
    ∃ g B, IsFunction E g a B ∧ ∀ x, E x a → E (zApp hZ g x) (F x) := by
  obtain ⟨fam, hfam⟩ := zImage hZ (a := a) hF
  have hfam_ne : ∀ s, E s fam → ∃ y, E y s := by
    intro s hs; obtain ⟨x, hx, rfl⟩ := (hfam s).mp hs; exact hne x hx
  obtain ⟨u, c, _, hc, hcmem⟩ := hZ.2.2.2.2.2.2.2.2.2 fam hfam_ne
  obtain ⟨g, hg, happ⟩ := zMkFun hZ (a := a) (b := u) (t := fun x => zApp hZ c (F x))
    (DT.comp2 (dTApp hZ) (DT.const c) hF)
    (fun x hx => appM hZ hc ((hfam (F x)).mpr ⟨x, hx, rfl⟩))
  refine ⟨g, u, hg, fun x hx => ?_⟩
  rw [happ x hx]
  have hFx : E (F x) fam := (hfam (F x)).mpr ⟨x, hx, rfl⟩
  exact hcmem (F x) (zApp hZ c (F x)) hFx (graphValue_zApp hZ hc hFx)
lemma zSucc_inj {a b : ℕ} (h : zSucc hZ a = zSucc hZ b) : a = b := by
  have ha : E a (zSucc hZ b) := h ▸ (mSucc hZ).mpr (Or.inr rfl)
  have hb : E b (zSucc hZ a) := h.symm ▸ (mSucc hZ).mpr (Or.inr rfl)
  rcases (mSucc hZ).mp ha with hab | rfl
  · rcases (mSucc hZ).mp hb with hba | rfl
    · exact False.elim (zAsymm hZ hab hba)
    · rfl
  · rfl
lemma zSucc_ne_empty (a : ℕ) : zSucc hZ a ≠ zEmpty hZ := by
  intro h
  exact not_mem_zEmpty hZ a (h ▸ (mSucc hZ).mpr (Or.inr rfl))
section Omega
variable {ω : ℕ} (hω : IsOmega E ω)
include hω
lemma zEmpty_mem_omega : E (zEmpty hZ) ω := by
  obtain ⟨e, he, heω⟩ := hω.2.1.1
  have : e = zEmpty hZ := zExt hZ fun x => ⟨fun hx => False.elim (he x hx),
    fun hx => False.elim (not_mem_zEmpty hZ x hx)⟩
  rwa [← this]
lemma zSucc_mem_omega {n : ℕ} (hn : E n ω) : E (zSucc hZ n) ω := by
  obtain ⟨s, hs, hsω⟩ := hω.2.1.2 n hn
  have : s = zSucc hZ n := zExt hZ fun x => (hs x).trans (mSucc hZ).symm
  rwa [← this]
lemma omega_ind {P : ℕ → Prop} (hP : DS E 1 (fun v => P (v 0)))
    (h0 : P (zEmpty hZ)) (hs : ∀ n, E n ω → P n → P (zSucc hZ n)) :
    ∀ n, E n ω → P n := by
  let S := zSep hZ ω P hP
  have hS : ∀ x, E x S ↔ E x ω ∧ P x := fun _ => mSep hZ
  have hSind : IsInductive E S := by
    refine ⟨⟨zEmpty hZ, isEmpty_zEmpty hZ, (hS _).mpr ⟨zEmpty_mem_omega hZ hω, h0⟩⟩, ?_⟩
    intro x hx
    rcases (hS x).mp hx with ⟨hxω, hPx⟩
    exact ⟨zSucc hZ x, isSucc_zSucc hZ x,
      (hS _).mpr ⟨zSucc_mem_omega hZ hω hxω, hs x hxω hPx⟩⟩
  have hsub := hω.2.2 S hSind
  intro n hn
  exact ((hS n).mp (hsub n hn)).2
lemma omega_zero_or_succ {n : ℕ} (hn : E n ω) :
    n = zEmpty hZ ∨ ∃ k, E k ω ∧ n = zSucc hZ k := by
  have hP : DS E 1 (fun v => v 0 = zEmpty hZ ∨ ∃ k, E k ω ∧ v 0 = zSucc hZ k) := by
    have h1 : DS E 1 (fun v => v 0 = zEmpty hZ) :=
      DT.eq (DT.var 0) (DT.const (zEmpty hZ))
    have body : DS E 2 (fun v => E (v 0) ω ∧ v 1 = zSucc hZ (v 0)) :=
      (DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.var 1) (DT.comp1 (defT_zSucc hZ) (DT.var 0)))
    exact (h1.or body.exists).of_iff fun _ => by simp
  exact omega_ind hZ hω (P := fun n => n = zEmpty hZ ∨ ∃ k, E k ω ∧ n = zSucc hZ k) hP (Or.inl rfl)
    (fun k hk _ => Or.inr ⟨k, hk, rfl⟩) n hn
/-- Existence of internal addition on `ω` as a curried function `addFn : ω →_E (ω →_E ω)`. -/
lemma exists_zAddFn :
    ∃ addFn, IsFunction E addFn ω (zFunSpace hZ ω ω) ∧
      (∀ m, E m ω → zApp hZ (zApp hZ addFn (zEmpty hZ)) m = m) ∧
      (∀ m n, E m ω → E n ω →
        zApp hZ (zApp hZ addFn (zSucc hZ n)) m = zSucc hZ (zApp hZ (zApp hZ addFn n) m)) := by
  obtain ⟨idω, hidω, hid_app⟩ :=
    zMkFun hZ (a := ω) (b := ω) (t := fun m => m) (DT.var 0) (fun _ hm => hm)
  let nextFn (f : ℕ) : ℕ :=
    zSep hZ (zProd hZ ω ω) (fun p => ∃ m, E m ω ∧ p = zOP hZ m (zSucc hZ (zApp hZ f m))) (by
      have body : DS E 2 (fun v => E (v 0) ω ∧ v 1 = zOP hZ (v 0) (zSucc hZ (zApp hZ f (v 0)))) :=
        (DT.mem (DT.var 0) (DT.const ω)).and
          (DT.eq (DT.var 1)
            (DT.comp2 (dTOP hZ) (DT.var 0)
              (DT.comp1 (defT_zSucc hZ) (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0)))))
      exact body.exists.of_iff fun _ => by simp)
  have hdef_nextFn : DT E 1 (fun v => nextFn (v 0)) := by
    refine DT.of_mem_iff hZ ?_
    have body : DS E 3 (fun v =>
        E (v 0) ω ∧ v 1 = zOP hZ (v 0) (zSucc hZ (zApp hZ (v 2) (v 0)))) :=
      (DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.var 1)
          (DT.comp2 (dTOP hZ) (DT.var 0)
            (DT.comp1 (defT_zSucc hZ) (DT.comp2 (dTApp hZ) (DT.var 2) (DT.var 0)))))
    exact ((DT.mem (DT.var 0) (DT.const (zProd hZ ω ω))).and body.exists).of_iff fun v => by
      simp [nextFn, mSep]
  have nextFn_spec : ∀ f, IsFunction E f ω ω →
      IsFunction E (nextFn f) ω ω ∧ ∀ m, E m ω → zApp hZ (nextFn f) m = zSucc hZ (zApp hZ f m) := by
    intro f hf
    have hnf : IsFunction E (nextFn f) ω ω := by
      refine ⟨fun p hp => ?_, fun m hm => ?_⟩
      · rcases ((mSep hZ).mp hp).2 with ⟨m, hm, rfl⟩
        exact ⟨m, zSucc hZ (zApp hZ f m), hm, zSucc_mem_omega hZ hω (appM hZ hf hm),
          isOPair_zOPair hZ _ _⟩
      · refine ⟨zSucc hZ (zApp hZ f m), ⟨zSucc_mem_omega hZ hω (appM hZ hf hm),
          (gvIff hZ).mpr ((mSep hZ).mpr
            ⟨(mProd hZ).mpr ⟨m, _, hm, zSucc_mem_omega hZ hω (appM hZ hf hm), rfl⟩,
             ⟨m, hm, rfl⟩⟩)⟩, ?_⟩
        rintro y ⟨_, hgv⟩
        rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨m', _, heq⟩
        obtain ⟨rfl, rfl⟩ := opInj hZ heq
        rfl
    refine ⟨hnf, fun m hm => zApp_eq hZ hnf hm ((gvIff hZ).mpr ((mSep hZ).mpr
      ⟨(mProd hZ).mpr ⟨m, _, hm, zSucc_mem_omega hZ hω (appM hZ hf hm), rfl⟩, ⟨m, hm, rfl⟩⟩))⟩
  let pred (n : ℕ) : ℕ :=
    if h : ∃ k, E k ω ∧ n = zSucc hZ k then Classical.choose h else zEmpty hZ
  have hdef_pred : DT E 1 (fun v => pred (v 0)) := by
    have hex : DS E 1 (fun v => ∃ k, E k ω ∧ v 0 = zSucc hZ k) :=
      ((DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.var 1) (DT.comp1 (defT_zSucc hZ) (DT.var 0)))).exists.of_iff
        fun _ => by simp
    have hcond : DS E 2 (fun v =>
        (E (v 0) ω ∧ v 1 = zSucc hZ (v 0)) ∨
        (¬ (∃ k, E k ω ∧ v 1 = zSucc hZ k) ∧ v 0 = zEmpty hZ)) :=
      ((DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.var 1) (DT.comp1 (defT_zSucc hZ) (DT.var 0)))).or
      ((DS.reindex ![1] hex).not.and
        (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))
    refine hcond.of_iff fun v => ?_
    by_cases h : ∃ k, E k ω ∧ v 1 = zSucc hZ k
    · simp only [h, not_true_eq_false, false_and, or_false, pred, dif_pos h, fin_comp_succ_zero, fin_comp_vec1, fin_comp_vec2]
      constructor
      · rintro ⟨_, heq⟩
        exact zSucc_inj hZ (heq.symm.trans (Classical.choose_spec h).2)
      · intro heq; rw [heq]; exact Classical.choose_spec h
    · have h1 : ¬ (E (v 0) ω ∧ v 1 = zSucc hZ (v 0)) := fun hc => h ⟨v 0, hc⟩
      simp only [h, h1, false_or, not_false_eq_true, true_and, pred, dif_neg h, fin_comp_succ_zero, fin_comp_vec1, fin_comp_vec2]
  have pred_succ : ∀ k, E k ω → pred (zSucc hZ k) = k := by
    intro k hk
    have h : ∃ j, E j ω ∧ zSucc hZ k = zSucc hZ j := ⟨k, hk, rfl⟩
    simp only [pred, dif_pos h]
    exact (zSucc_inj hZ (Classical.choose_spec h).2).symm
  classical
  let step (n prev : ℕ) : ℕ :=
    if n = zEmpty hZ then idω else nextFn (zApp hZ prev (pred n))
  have hdef_step : DT E 2 (fun v => step (v 0) (v 1)) :=
    DT.ite (DT.eq (DT.var 0) (DT.const (zEmpty hZ)))
      (DT.const idω)
      (DT.comp1 hdef_nextFn
        (DT.comp2 (dTApp hZ) (DT.var 1) (DT.comp1 hdef_pred (DT.var 0))))
  obtain ⟨F, B, hF, hFrec⟩ := ord_rec hZ hω.1 hdef_step
  have hF0 : zApp hZ F (zEmpty hZ) = idω := by
    rw [hFrec (zEmpty hZ) (zEmpty_mem_omega hZ hω)]; simp [step]
  have hFs : ∀ n, E n ω → zApp hZ F (zSucc hZ n) = nextFn (zApp hZ F n) := by
    intro n hn
    rw [hFrec (zSucc hZ n) (zSucc_mem_omega hZ hω hn)]
    simp only [step, if_neg (zSucc_ne_empty hZ n), pred_succ n hn]
    congr 1
    have hn_s : E n (zSucc hZ n) := (mSucc hZ).mpr (Or.inr rfl)
    have hmem : E (zOP hZ n (zApp hZ F n)) (zRestrict hZ F (zSucc hZ n)) :=
      (mem_zRestrict hZ).mpr ⟨(gvIff hZ).mp (graphValue_zApp hZ hF hn), n, zApp hZ F n, hn_s, rfl⟩
    have hex : ∃! y, E (zOP hZ n y) (zRestrict hZ F (zSucc hZ n)) := by
      refine ⟨zApp hZ F n, hmem, fun y hy => ?_⟩
      exact (zApp_eq hZ hF hn ((gvIff hZ).mpr ((mem_zRestrict hZ).mp hy).1)).symm
    simp only [zApp, dif_pos hex]
    exact hex.unique (Classical.choose_spec hex.exists) hmem
  have hF_in : ∀ n, E n ω → IsFunction E (zApp hZ F n) ω ω := by
    have hP : DS E 1 (fun v => IsFunction E (zApp hZ F (v 0)) ω ω) :=
      DS.comp3 def_IsFunction
        (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))
        (DT.const ω) (DT.const ω)
    exact omega_ind hZ hω hP (by rw [hF0]; exact hidω)
      (fun n hn ih => by rw [hFs n hn]; exact (nextFn_spec _ ih).1)
  obtain ⟨addFn, haddFn, hadd_app⟩ := zMkFun hZ (a := ω) (b := zFunSpace hZ ω ω)
    (t := fun n => zApp hZ F n)
    (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))
    (fun n hn => (mem_zFunSpace hZ).mpr (hF_in n hn))
  refine ⟨addFn, haddFn, fun m hm => ?_, fun m n hm hn => ?_⟩
  · rw [hadd_app _ (zEmpty_mem_omega hZ hω), hF0, hid_app m hm]
  · rw [hadd_app _ (zSucc_mem_omega hZ hω hn), hadd_app _ hn, hFs n hn]
    exact (nextFn_spec _ (hF_in n hn)).2 m hm
/-- Every subset `R ⊆_E ω` is finite or bijects with `ω` (hence `HasBijection E b R` for some `b ≤ ω`). -/
lemma omega_sub_bij {R : ℕ} (hR : IsSubset E R ω) :
    ∃ b, (b = ω ∨ E b ω) ∧ HasBijection E b R := by
  by_cases hbdd : ∃ N, E N ω ∧ IsSubset E R N
  · rcases hbdd with ⟨N, hNω, hRN⟩
    have hP : DS E 1 (fun v => ∀ S, IsSubset E S (v 0) → ∃ k, E k ω ∧ HasBijection E k S) := by
      have h1 : DS E 2 (fun v => IsSubset E (v 0) (v 1)) := def_IsSubset
      have body : DS E 3 (fun v => E (v 0) ω ∧ HasBijection E (v 0) (v 1)) :=
        (DT.mem (DT.var 0) (DT.const ω)).and
          (DS.comp2 def_HasBijection (DT.var 0) (DT.var 1))
      exact (DS.forall (h1.imp body.exists)).of_iff fun _ => by simp
    have hall : ∀ N, E N ω → ∀ S, IsSubset E S N → ∃ k, E k ω ∧ HasBijection E k S := by
      refine omega_ind hZ hω hP ?_ ?_
      · intro S hS
        have hSe : S = zEmpty hZ := zExt hZ fun x =>
          ⟨fun hx => False.elim (not_mem_zEmpty hZ x (hS x hx)),
           fun hx => False.elim (not_mem_zEmpty hZ x hx)⟩
        exact ⟨zEmpty hZ, zEmpty_mem_omega hZ hω, hSe ▸ zBij_refl hZ (zEmpty hZ)⟩
      · intro n hn ih S hSn
        let S' := zInter hZ S n
        obtain ⟨k, hkω, hbij⟩ := ih S' (fun x hx => ((mem_zInter hZ).mp hx).2)
        by_cases hnS : E n S
        · refine ⟨zSucc hZ k, zSucc_mem_omega hZ hω hkω, ?_⟩
          obtain ⟨f, hf, hsf⟩ := (hasBij_iff_inj_surj hZ).mp hbij
          classical
          obtain ⟨g, hg, happ⟩ := zMkFun hZ (a := zSucc hZ k) (b := S)
            (t := fun x => if x = k then n else zApp hZ f x)
            (DT.ite (DT.eq (DT.var 0) (DT.const k))
              (DT.const n) (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0)))
            (fun x hx => by
              rcases (mSucc hZ).mp hx with hxk | rfl
              · have hxk' : x ≠ k := fun h => zIrrefl hZ k (h ▸ hxk)
                simp only [if_neg hxk']
                exact ((mem_zInter hZ).mp (appM hZ hf.1 hxk)).1
              · simp [hnS])
          rw [hasBij_iff_inj_surj hZ]
          refine ⟨g, (injApp hZ).mpr ⟨hg, fun x₁ x₂ hx₁ hx₂ heq => ?_⟩, fun y hy => ?_⟩
          · rw [happ x₁ hx₁, happ x₂ hx₂] at heq
            rcases (mSucc hZ).mp hx₁ with h1 | h1 <;>
            rcases (mSucc hZ).mp hx₂ with h2 | h2
            · have ne1 : x₁ ≠ k := fun h => zIrrefl hZ k (h ▸ h1)
              have ne2 : x₂ ≠ k := fun h => zIrrefl hZ k (h ▸ h2)
              simp only [if_neg ne1, if_neg ne2] at heq
              exact ((injApp hZ).mp hf).2 x₁ x₂ h1 h2 heq
            · have ne1 : x₁ ≠ k := fun h => zIrrefl hZ k (h ▸ h1)
              simp only [if_neg ne1, if_pos h2] at heq
              exact False.elim (zIrrefl hZ n (heq ▸ ((mem_zInter hZ).mp (appM hZ hf.1 h1)).2))
            · have ne2 : x₂ ≠ k := fun h => zIrrefl hZ k (h ▸ h2)
              simp only [if_pos h1, if_neg ne2] at heq
              exact False.elim (zIrrefl hZ n (heq.symm ▸ ((mem_zInter hZ).mp (appM hZ hf.1 h2)).2))
            · exact h1.trans h2.symm
          · rcases (mSucc hZ).mp (hSn y hy) with hyn | rfl
            · obtain ⟨x, hxk, hfx⟩ := hsf y ((mem_zInter hZ).mpr ⟨hy, hyn⟩)
              have ne : x ≠ k := fun h => zIrrefl hZ k (h ▸ hxk)
              exact ⟨x, (mSucc hZ).mpr (Or.inl hxk), by rw [happ x ((mSucc hZ).mpr (Or.inl hxk)), if_neg ne, hfx]⟩
            · exact ⟨k, (mSucc hZ).mpr (Or.inr rfl), by rw [happ k ((mSucc hZ).mpr (Or.inr rfl)), if_pos rfl]⟩
        · have hSeq : S = S' := zExt hZ fun x => ⟨fun hx => (mem_zInter hZ).mpr ⟨hx,
            (mSucc hZ).mp (hSn x hx) |>.resolve_right (fun h => hnS (h ▸ hx))⟩,
            fun hx => ((mem_zInter hZ).mp hx).1⟩
          exact ⟨k, hkω, hSeq ▸ hbij⟩
    obtain ⟨k, hkω, hbij⟩ := hall N hNω R hRN
    exact ⟨k, Or.inr hkω, hbij⟩
  · -- `R` is unbounded in `ω`: enumerate `R` strictly increasingly by `ord_rec` on `ω`
    push Not at hbdd
    have hUnbdd : ∀ m, E m ω → ∃ r, E r R ∧ (m = r ∨ E m r) := by
      intro m hm
      have hnot := hbdd m hm
      have hex : ∃ r, E r R ∧ ¬ E r m := by
        by_contra h; push Not at h; exact hnot h
      obtain ⟨r, hrR, hrm⟩ := hex
      rcases hω.1.2.2 m r hm (hR r hrR) with rfl | hmr | hrm'
      · exact ⟨m, hrR, Or.inl rfl⟩
      · exact ⟨r, hrR, Or.inr hmr⟩
      · exact False.elim (hrm hrm')
    let Above (prev r : ℕ) : Prop :=
      E r R ∧ ∀ p k y, E p prev → p = zOP hZ k y → E y r
    have hdef_Above : DS E 2 (fun v => Above (v 0) (v 1)) := by
      have h1 : DS E 2 (fun v => E (v 1) R) := DT.mem (DT.var 1) (DT.const R)
      have body : DS E 5 (fun v =>
          (E (v 2) (v 3) ∧ v 2 = zOP hZ (v 1) (v 0)) → E (v 0) (v 4)) :=
        ((DS.mem 2 3).and
          (DT.eq (DT.var 2)
            (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))).imp
          (DS.mem 0 4)
      exact (h1.and body.forall.forall.forall).of_iff fun _ => by
        simp [Above, and_imp]
    let IsMinAbove (prev m : ℕ) : Prop :=
      Above prev m ∧ ∀ r, Above prev r → m = r ∨ E m r
    have hdef_IsMinAbove : DS E 2 (fun v => IsMinAbove (v 0) (v 1)) := by
      have h1 := hdef_Above
      have h2 : DS E 2 (fun v => ∀ r, Above (v 0) r → v 1 = r ∨ E (v 1) r) :=
        DS.forall ((DS.comp2 hdef_Above (DT.var 1) (DT.var 0)).imp
          ((DS.eq 2 0).or (DS.mem 2 0)))
      exact (h1.and h2).of_iff fun _ => by simp [IsMinAbove]
    let step (_ prev : ℕ) : ℕ :=
      if h : ∃ m, IsMinAbove prev m then Classical.choose h else zEmpty hZ
    have hdef_step : DT E 2 (fun v => step (v 0) (v 1)) := by
      have hex : DS E 1 (fun v => ∃ m, IsMinAbove (v 0) m) :=
        (DS.comp2 hdef_IsMinAbove (DT.var 1) (DT.var 0)).exists.of_iff fun _ => by
          simp
      have hcond : DS E 3 (fun v =>
          IsMinAbove (v 2) (v 0) ∨ (¬ (∃ m, IsMinAbove (v 2) m) ∧ v 0 = zEmpty hZ)) :=
        (DS.comp2 hdef_IsMinAbove (DT.var 2) (DT.var 0)).or
          ((DS.reindex ![2] hex).not.and
            (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))
      refine hcond.of_iff fun v => ?_
      by_cases h : ∃ m, IsMinAbove (v 2) m
      · have huniq : ∀ m₁ m₂, IsMinAbove (v 2) m₁ → IsMinAbove (v 2) m₂ → m₁ = m₂ := by
          intro m₁ m₂ hm₁ hm₂
          rcases hm₁.2 m₂ hm₂.1 with rfl | h12; · rfl
          rcases hm₂.2 m₁ hm₁.1 with rfl | h21; · rfl
          exact False.elim (zAsymm hZ h12 h21)
        have hv2 : (v ∘ ![2]) 0 = v 2 := rfl
        simp only [step, fin_comp_succ_one, hv2]
        rw [dif_pos h]
        simp only [h, not_true_eq_false, false_and, or_false]
        exact ⟨fun hv => huniq _ _ hv (Classical.choose_spec h), fun heq => by rw [heq]; exact Classical.choose_spec h⟩
      · have hv2 : (v ∘ ![2]) 0 = v 2 := rfl
        have hnot : ¬ IsMinAbove (v 2) (v 0) := fun hm => h ⟨v 0, hm⟩
        simp only [step, fin_comp_succ_one, hv2]
        rw [dif_neg h]
        simp only [h, hnot, false_or, not_false_eq_true, true_and]
    obtain ⟨F, B, hF, hFrec⟩ := ord_rec hZ hω.1 hdef_step
    have hProp : ∀ n, E n ω →
        E (zApp hZ F n) R ∧ (∀ k, E k n → E (zApp hZ F k) (zApp hZ F n)) ∧
        (n = zApp hZ F n ∨ E n (zApp hZ F n)) := by
      have hP : DS E 1 (fun v =>
          E (zApp hZ F (v 0)) R ∧ (∀ k, E k (v 0) → E (zApp hZ F k) (zApp hZ F (v 0))) ∧
          (v 0 = zApp hZ F (v 0) ∨ E (v 0) (zApp hZ F (v 0)))) := by
        have h1 : DS E 1 (fun v => E (zApp hZ F (v 0)) R) :=
          DT.mem (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0)) (DT.const R)
        have h2 : DS E 1 (fun v => ∀ k, E k (v 0) → E (zApp hZ F k) (zApp hZ F (v 0))) :=
          DS.forall ((DS.mem 0 1).imp
            (DT.mem (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))
                         (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 1))))
        have h3 : DS E 1 (fun v => v 0 = zApp hZ F (v 0) ∨ E (v 0) (zApp hZ F (v 0))) :=
          (DT.eq (DT.var 0) (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))).or
          (DT.mem (DT.var 0) (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0)))
        exact (h1.and (h2.and h3)).of_iff fun _ => by simp
      refine ord_ind hZ hω.1 hP fun n hn ih => ?_
      have hexA : ∃ r, E r ω ∧ Above (zRestrict hZ F n) r := by
        rcases omega_zero_or_succ hZ hω hn with rfl | ⟨k, hkω, rfl⟩
        · obtain ⟨r, hrR, _⟩ := hUnbdd (zEmpty hZ) (zEmpty_mem_omega hZ hω)
          refine ⟨r, hR r hrR, hrR, fun p j y hp _ => ?_⟩
          obtain ⟨x, _, hxe, _⟩ := ((mem_zRestrict hZ).mp hp).2
          exact False.elim (not_mem_zEmpty hZ x hxe)
        · have hk_lt : E k (zSucc hZ k) := (mSucc hZ).mpr (Or.inr rfl)
          have hFkR := (ih k hk_lt).1
          obtain ⟨r, hrR, hr_ge⟩ := hUnbdd (zSucc hZ (zApp hZ F k))
            (zSucc_mem_omega hZ hω (hR _ hFkR))
          have hFk_lt_r : E (zApp hZ F k) r := by
            rcases hr_ge with rfl | hlt
            · exact (mSucc hZ).mpr (Or.inr rfl)
            · exact hω.1.2.1 r (hR r hrR) _ _ hlt ((mSucc hZ).mpr (Or.inr rfl))
          refine ⟨r, hR r hrR, hrR, fun p j y hp hpeq => ?_⟩
          rcases (mem_zRestrict hZ).mp hp with ⟨hpF, x, y', hx, hpx⟩
          obtain ⟨h_jx, h_yy'⟩ := opInj hZ (hpeq.symm.trans hpx)
          subst h_jx; subst h_yy'; rw [hpeq] at hpF
          have hy : y = zApp hZ F j := (zApp_eq hZ hF (hω.1.1 _ _ hn hx) ((gvIff hZ).mpr hpF)).symm
          rw [hy]
          rcases (mSucc hZ).mp hx with hxk | rfl
          · exact hω.1.2.1 r (hR r hrR) _ _ hFk_lt_r ((ih k hk_lt).2.1 j hxk)
          · exact hFk_lt_r
      obtain ⟨m, _, hAm, hmin⟩ := ord_min hZ hω.1
        (DS.comp2 hdef_Above (DT.const (zRestrict hZ F n)) (DT.var 0)) hexA
      have hMin : IsMinAbove (zRestrict hZ F n) m :=
        ⟨hAm, fun r hAr => hmin r (hR r hAr.1) hAr⟩
      have hFn : zApp hZ F n = m := by
        rw [hFrec n hn]
        have hex : ∃ m', IsMinAbove (zRestrict hZ F n) m' := ⟨m, hMin⟩
        simp only [step, dif_pos hex]
        have hm' := Classical.choose_spec hex
        rcases hm'.2 m hMin.1 with h | h
        · exact h
        · rcases hMin.2 _ hm'.1 with h' | h'
          · exact h'.symm
          · exact False.elim (zAsymm hZ h h')
      rw [hFn]
      refine ⟨hAm.1, fun k hkn => ?_, ?_⟩
      · have hp : E (zOP hZ k (zApp hZ F k)) (zRestrict hZ F n) :=
          (mem_zRestrict hZ).mpr ⟨(gvIff hZ).mp (graphValue_zApp hZ hF (hω.1.1 _ _ hn hkn)),
            k, zApp hZ F k, hkn, rfl⟩
        exact hAm.2 _ k (zApp hZ F k) hp rfl
      · rcases omega_zero_or_succ hZ hω hn with rfl | ⟨k, hkω, rfl⟩
        · rcases hω.1.2.2 (zEmpty hZ) m (zEmpty_mem_omega hZ hω) (hR m hAm.1) with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact False.elim (not_mem_zEmpty hZ m h)
        · have hk_lt : E k (zSucc hZ k) := (mSucc hZ).mpr (Or.inr rfl)
          have hFkm : E (zApp hZ F k) m := by
            have hp : E (zOP hZ k (zApp hZ F k)) (zRestrict hZ F (zSucc hZ k)) :=
              (mem_zRestrict hZ).mpr ⟨(gvIff hZ).mp (graphValue_zApp hZ hF hkω),
                k, zApp hZ F k, hk_lt, rfl⟩
            exact hAm.2 _ k (zApp hZ F k) hp rfl
          have hkm : E k m := by
            rcases (ih k hk_lt).2.2 with heq | hlt
            · rwa [heq]
            · exact hω.1.2.1 m (hR m hAm.1) _ _ hFkm hlt
          rcases hω.1.2.2 (zSucc hZ k) m hn (hR m hAm.1) with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · rcases (mSucc hZ).mp h with hmk | rfl
            · exact False.elim (zAsymm hZ hkm hmk)
            · exact False.elim (zIrrefl hZ m hkm)
    obtain ⟨g, hg, happ⟩ := zMkFun hZ (a := ω) (b := R) (t := fun n => zApp hZ F n)
      (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))
      (fun n hn => (hProp n hn).1)
    refine ⟨ω, Or.inl rfl, (hasBij_iff_inj_surj hZ).mpr ⟨g, (injApp hZ).mpr ⟨hg, fun n₁ n₂ h1 h2 heq => ?_⟩, fun y hy => ?_⟩⟩
    · rw [happ n₁ h1, happ n₂ h2] at heq
      rcases hω.1.2.2 n₁ n₂ h1 h2 with rfl | h12 | h21
      · rfl
      · exact False.elim (zIrrefl hZ _ (heq ▸ (hProp n₂ h2).2.1 n₁ h12))
      · exact False.elim (zIrrefl hZ _ (heq.symm ▸ (hProp n₁ h1).2.1 n₂ h21))
    · -- Take minimal `n ∈ ω` with `y ≤ F(n)` (exists since `y ≤ F(y)`!)
      have hyω := hR y hy
      have hexN : ∃ n, E n ω ∧ (y = zApp hZ F n ∨ E y (zApp hZ F n)) :=
        ⟨y, hyω, (hProp y hyω).2.2⟩
      obtain ⟨n, hnω, hyn, hmin⟩ := ord_min hZ hω.1
        ((DT.eq (DT.const y) (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))).or
         (DT.mem (DT.const y) (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))))
        hexN
      refine ⟨n, hnω, (happ n hnω).trans ?_⟩
      rcases hyn with rfl | hlt; · rfl
      have hyAbove : Above (zRestrict hZ F n) y := by
        refine ⟨hy, fun p k z hp hpeq => ?_⟩
        rcases (mem_zRestrict hZ).mp hp with ⟨hpF, x, z', hx, hpx⟩
        obtain ⟨h_kx, h_zz'⟩ := opInj hZ (hpeq.symm.trans hpx)
        subst h_kx; subst h_zz'; rw [hpeq] at hpF
        have hz : z = zApp hZ F k := (zApp_eq hZ hF (hω.1.1 _ _ hnω hx) ((gvIff hZ).mpr hpF)).symm
        rw [hz]
        rcases hω.1.2.2 (zApp hZ F k) y (hR _ (hProp k (hω.1.1 _ _ hnω hx)).1) hyω with h | h | h
        · exfalso
          rcases hmin k (hω.1.1 _ _ hnω hx) (Or.inl h.symm) with hnk | hnx
          · exact zIrrefl hZ _ (hnk ▸ hx)
          · exact zAsymm hZ hx hnx
        · exact h
        · exfalso
          rcases hmin k (hω.1.1 _ _ hnω hx) (Or.inr h) with hnk | hnx
          · exact zIrrefl hZ _ (hnk ▸ hx)
          · exact zAsymm hZ hx hnx
      have hFnMin : IsMinAbove (zRestrict hZ F n) (zApp hZ F n) := by
        rw [hFrec n hnω]
        have hex : ∃ m', IsMinAbove (zRestrict hZ F n) m' := by
          obtain ⟨m', _, hAm', hmin'⟩ := ord_min hZ hω.1
            (DS.comp2 hdef_Above (DT.const (zRestrict hZ F n)) (DT.var 0))
            ⟨y, hyω, hyAbove⟩
          exact ⟨m', hAm', fun r hAr => hmin' r (hR r hAr.1) hAr⟩
        simp only [step, dif_pos hex]
        exact Classical.choose_spec hex
      rcases hFnMin.2 y hyAbove with heq | hgt
      · exact heq
      · exact False.elim (zAsymm hZ hlt hgt)
end Omega
section Cardinals
variable {ω ω₁ ω₂ : ℕ} (hω : IsOmega E ω) (hω₁ : IsNextCardinal E ω ω₁)
  (hω₂ : IsNextCardinal E ω₁ ω₂)
include hω hω₁ hω₂
lemma not_inj_omega1_omega : ¬ HasInjection (E := E) ω₁ ω := by
  rintro ⟨f, hf⟩
  have hbij1 := zBij_range_of_inj hZ hf
  have hsub : IsSubset E (zRange hZ f ω₁ ω) ω := fun y hy => ((mSep hZ).mp hy).1
  obtain ⟨b, hb, hbij2⟩ := omega_sub_bij hZ hω hsub
  have hb_lt : E b ω₁ := by
    rcases hb with rfl | hbw
    · exact hω₁.2.1
    · exact hω₁.1.1.1 ω b hω₁.2.1 hbw
  exact hω₁.1.2 b hb_lt (zBij_trans hZ hbij2 (zBij_symm hZ hbij1))
lemma inj_of_lt_card {κ a : ℕ} (hκ : IsCardinal E κ) (ha : E a κ) {μ : ℕ}
    (hnext : IsNextCardinal E μ κ) : HasInjection (E := E) a μ := by
  have ha_ord := ord_mem_isOrd hZ hκ.1 ha
  have hex : ∃ c, E c (zSucc hZ a) ∧ HasBijection E c a :=
    ⟨a, (mSucc hZ).mpr (Or.inr rfl), zBij_refl hZ a⟩
  obtain ⟨c, hc_le, hbij, hmin⟩ := ord_min hZ (ord_succ hZ ha_ord) (P := fun c => HasBijection E c a)
    (DS.comp2 def_HasBijection (DT.var 0) (DT.const a)) hex
  have hc_ord : IsOrdinal E c := ord_mem_isOrd hZ (ord_succ hZ ha_ord) hc_le
  have hc_card : IsCardinal E c := by
    refine ⟨hc_ord, fun b hbc hbc_bij => ?_⟩
    have hb_le : E b (zSucc hZ a) := (ord_succ hZ ha_ord).1 c b hc_le hbc
    rcases hmin b hb_le (zBij_trans hZ hbc_bij hbij) with rfl | hcb
    · exact zIrrefl hZ _ hbc
    · exact zAsymm hZ hbc hcb
  have hc_lt : E c κ := by
    rcases (mSucc hZ).mp hc_le with hca | rfl
    · exact hκ.1.1 a c ha hca
    · exact ha
  have hsub : IsSubset E c μ := by
    rcases ord_trichotomy hZ hc_ord (ord_mem_isOrd hZ hκ.1 hnext.2.1) with rfl | hcm | hmc
    · exact fun x hx => hx
    · exact ord_subset_of_mem hZ (ord_mem_isOrd hZ hκ.1 hnext.2.1) hcm
    · exact False.elim (hnext.2.2 c hmc hc_lt hc_card)
  exact zInj_comp hZ (zInj_of_bij hZ (zBij_symm hZ hbij)) (zInj_of_subset hZ hsub)
lemma cantor_pow (a : ℕ) : ¬ HasInjection (E := E) (zPow hZ a) a := by
  rintro ⟨f, hf⟩
  have hbij := zBij_range_of_inj hZ hf
  obtain ⟨g, hg, hsg⟩ := (hasBij_iff_inj_surj hZ).mp (zBij_symm hZ hbij)
  let R := zRange hZ f (zPow hZ a) a
  let D := zSep hZ a (fun x => E x R ∧ ¬ E x (zApp hZ g x)) (by
    exact ((DT.mem (DT.var 0) (DT.const R)).and
      (DT.mem (DT.var 0)
        (DT.comp2 (dTApp hZ) (DT.const g) (DT.var 0))).not))
  have hD_pow : E D (zPow hZ a) := (mem_zPow hZ).mpr (fun x hx => ((mSep hZ).mp hx).1)
  obtain ⟨x, hxR, hgx⟩ := hsg D hD_pow
  have hxa : E x a := ((mSep hZ).mp hxR).1
  by_cases hxD : E x D
  · exact ((mSep hZ).mp hxD).2.2 (hgx.symm ▸ hxD)
  · exact hxD ((mSep hZ).mpr ⟨hxa, hxR, fun h => hxD (hgx ▸ h)⟩)
/-- CH Dichotomy inside `E`: either `ω₂ ↪_E 𝒫(ω)` (`¬CH`) or `𝒫(ω) ≅_E ω₁` (`CH`). -/
lemma ch_dichotomy :
    HasInjection (E := E) ω₂ (zPow hZ ω) ∨ HasBijection E (zPow hZ ω) ω₁ := by
  let P := zPow hZ ω
  obtain ⟨ch, hch, hch_mem⟩ := zGlobalChoice hZ P
  let Used (prev : ℕ) : ℕ :=
    zSep hZ P (fun y => ∃ p x, E p prev ∧ p = zOP hZ x y) (by
      have body : DS E 3 (fun v => E (v 1) prev ∧ v 1 = zOP hZ (v 0) (v 2)) :=
        (DT.mem (DT.var 1) (DT.const prev)).and
          (DT.eq (DT.var 1)
            (DT.comp2 (dTOP hZ) (DT.var 0) (DT.var 2)))
      exact body.exists.exists.of_iff fun _ => by simp)
  have hdef_Used : DT E 1 (fun v => Used (v 0)) := by
    refine DT.of_mem_iff hZ ?_
    have body : DS E 4 (fun v => E (v 1) (v 3) ∧ v 1 = zOP hZ (v 0) (v 2)) :=
      (DS.mem 1 3).and (DT.eq (DT.var 1)
        (DT.comp2 (dTOP hZ) (DT.var 0) (DT.var 2)))
    exact ((DT.mem (DT.var 0) (DT.const P)).and body.exists.exists).of_iff fun _ => by
      simp [Used, mSep]
  classical
  let step (_ prev : ℕ) : ℕ :=
    let rem := zDiff hZ P (Used prev)
    if ∃ y, E y rem then zApp hZ ch rem else P
  have hdef_step : DT E 2 (fun v => step (v 0) (v 1)) := by
    have hrem : DT E 2 (fun v => zDiff hZ P (Used (v 1))) :=
      DT.comp2 (defT_zDiff hZ) (DT.const P) (DT.comp1 hdef_Used (DT.var 1))
    have hne : DS E 2 (fun v => ∃ y, E y (zDiff hZ P (Used (v 1)))) :=
      (DT.mem (DT.var 0) hrem.lift).exists.of_iff fun _ => by simp
    exact DT.ite hne (DT.comp2 (dTApp hZ) (DT.const ch) hrem) (DT.const P)
  obtain ⟨F, B, hF, hFrec⟩ := ord_rec hZ hω₂.1.1 hdef_step
  by_cases hhit : ∃ t, E t ω₂ ∧ zApp hZ F t = P
  · right
    obtain ⟨t₀, ht₀, hFt₀, hmin⟩ := ord_min hZ hω₂.1.1 (P := fun t => zApp hZ F t = P)
      (DT.eq (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0)) (DT.const P))
      hhit
    have hF_in_P : ∀ s, E s t₀ → E (zApp hZ F s) P ∧ ∀ u, E u s → zApp hZ F u ≠ zApp hZ F s := by
      intro s hs
      have hs₂ := hω₂.1.1.1 t₀ s ht₀ hs
      have hneP : zApp hZ F s ≠ P := by
        intro h
        rcases hmin s hs₂ h with rfl | hts
        · exact zIrrefl hZ _ hs
        · exact zAsymm hZ hs hts
      have hrec := hFrec s hs₂
      by_cases hne : ∃ y, E y (zDiff hZ P (Used (zRestrict hZ F s)))
      · simp only [step, if_pos hne] at hrec
        have hmem := hch_mem (zDiff hZ P (Used (zRestrict hZ F s)))
          (fun y hy => ((mem_zDiff hZ).mp hy).1) hne
        rw [← hrec] at hmem
        rcases (mem_zDiff hZ).mp hmem with ⟨hP, hnotU⟩
        refine ⟨hP, fun u hus heq => hnotU ((mSep hZ).mpr ⟨hP, ?_⟩)⟩
        have hu₂ := hω₂.1.1.1 s u hs₂ hus
        exact ⟨zOP hZ u (zApp hZ F u), u,
          (mem_zRestrict hZ).mpr ⟨(gvIff hZ).mp (graphValue_zApp hZ hF hu₂), u, zApp hZ F u, hus, rfl⟩,
          by rw [heq]⟩
      · simp only [step, if_neg hne] at hrec
        exact False.elim (hneP hrec)
    have hsurj : ∀ y, E y P → ∃ s, E s t₀ ∧ zApp hZ F s = y := by
      intro y hyP
      have hrec := hFrec t₀ ht₀
      rw [hFt₀] at hrec
      by_cases hne : ∃ z, E z (zDiff hZ P (Used (zRestrict hZ F t₀)))
      · simp only [step, if_pos hne] at hrec
        have hmem := hch_mem _ (fun z hz => ((mem_zDiff hZ).mp hz).1) hne
        rw [← hrec] at hmem
        exact False.elim (zIrrefl hZ P ((mem_zDiff hZ).mp hmem).1)
      · push Not at hne
        have hyU : E y (Used (zRestrict hZ F t₀)) := by
          by_contra hnu; exact hne y ((mem_zDiff hZ).mpr ⟨hyP, hnu⟩)
        rcases ((mSep hZ).mp hyU).2 with ⟨p, x, hp, rfl⟩
        rcases (mem_zRestrict hZ).mp hp with ⟨hpF, x', y', hx't, hpx⟩
        obtain ⟨rfl, rfl⟩ := opInj hZ hpx
        exact ⟨x, hx't, zApp_eq hZ hF (hω₂.1.1.1 t₀ x ht₀ hx't) ((gvIff hZ).mpr hpF)⟩
    obtain ⟨g, hg, happ⟩ := zMkFun hZ (a := t₀) (b := P) (t := fun s => zApp hZ F s)
      (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))
      (fun s hs => (hF_in_P s hs).1)
    have hbij_tP : HasBijection E t₀ P := (hasBij_iff_inj_surj hZ).mpr
      ⟨g, (injApp hZ).mpr ⟨hg, fun s₁ s₂ h1 h2 heq => by
        rw [happ s₁ h1, happ s₂ h2] at heq
        rcases hω₂.1.1.2.2 s₁ s₂ (hω₂.1.1.1 t₀ s₁ ht₀ h1) (hω₂.1.1.1 t₀ s₂ ht₀ h2) with rfl | h12 | h21
        · rfl
        · exact False.elim ((hF_in_P s₂ h2).2 s₁ h12 heq)
        · exact False.elim ((hF_in_P s₁ h1).2 s₂ h21 heq.symm)⟩,
       fun y hy => by obtain ⟨s, hs, hFs⟩ := hsurj y hy; exact ⟨s, hs, (happ s hs).trans hFs⟩⟩
    have ht₀_ord := ord_mem_isOrd hZ hω₂.1.1 ht₀
    obtain ⟨c, hc_le, hct, hminc⟩ := ord_min hZ (ord_succ hZ ht₀_ord) (P := fun c => HasBijection E c t₀)
      (DS.comp2 def_HasBijection (DT.var 0) (DT.const t₀))
      ⟨t₀, (mSucc hZ).mpr (Or.inr rfl), zBij_refl hZ t₀⟩
    have hc_ord := ord_mem_isOrd hZ (ord_succ hZ ht₀_ord) hc_le
    have hc_card : IsCardinal E c := ⟨hc_ord, fun b hbc hbc_bij => by
      rcases hminc b ((ord_succ hZ ht₀_ord).1 c b hc_le hbc) (zBij_trans hZ hbc_bij hct) with rfl | hcb
      · exact zIrrefl hZ _ hbc
      · exact zAsymm hZ hbc hcb⟩
    have hbij_cP : HasBijection E c P := zBij_trans hZ hct hbij_tP
    have hc_lt_ω2 : E c ω₂ := by
      rcases (mSucc hZ).mp hc_le with hct' | rfl
      · exact hω₂.1.1.1 t₀ c ht₀ hct'
      · exact ht₀
    have hc_eq_ω1 : c = ω₁ := by
      rcases ord_trichotomy hZ hc_ord hω₁.1.1 with rfl | hc1 | h1c
      · rfl
      · exfalso
        have hω_lt_c : E ω c := by
          rcases ord_trichotomy hZ hω.1 hc_ord with rfl | hωc | hcω
          · exact False.elim (cantor_pow hZ hω hω₁ hω₂ ω (zInj_of_bij hZ (zBij_symm hZ hbij_cP)))
          · exact hωc
          · exact False.elim (cantor_pow hZ hω hω₁ hω₂ ω
              (zInj_comp hZ (zInj_of_bij hZ (zBij_symm hZ hbij_cP))
                (zInj_of_subset hZ (ord_subset_of_mem hZ hω.1 hcω))))
        exact hω₁.2.2 c hω_lt_c hc1 hc_card
      · exact False.elim (hω₂.2.2 c h1c hc_lt_ω2 hc_card)
    exact zBij_symm hZ (hc_eq_ω1 ▸ hbij_cP)
  · left
    push Not at hhit
    have hF_in_P : ∀ s, E s ω₂ → E (zApp hZ F s) P ∧ ∀ u, E u s → zApp hZ F u ≠ zApp hZ F s := by
      intro s hs
      have hrec := hFrec s hs
      by_cases hne : ∃ y, E y (zDiff hZ P (Used (zRestrict hZ F s)))
      · simp only [step, if_pos hne] at hrec
        have hmem := hch_mem _ (fun y hy => ((mem_zDiff hZ).mp hy).1) hne
        rw [← hrec] at hmem
        rcases (mem_zDiff hZ).mp hmem with ⟨hP, hnotU⟩
        refine ⟨hP, fun u hus heq => hnotU ((mSep hZ).mpr ⟨hP, ?_⟩)⟩
        have hu₂ := hω₂.1.1.1 s u hs hus
        exact ⟨zOP hZ u (zApp hZ F u), u,
          (mem_zRestrict hZ).mpr ⟨(gvIff hZ).mp (graphValue_zApp hZ hF hu₂), u, zApp hZ F u, hus, rfl⟩,
          by rw [heq]⟩
      · simp only [step, if_neg hne] at hrec
        exact False.elim (hhit s hs hrec)
    obtain ⟨g, hg, happ⟩ := zMkFun hZ (a := ω₂) (b := P) (t := fun s => zApp hZ F s)
      (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))
      (fun s hs => (hF_in_P s hs).1)
    exact ⟨g, (injApp hZ).mpr ⟨hg, fun s₁ s₂ h1 h2 heq => by
      rw [happ s₁ h1, happ s₂ h2] at heq
      rcases hω₂.1.1.2.2 s₁ s₂ h1 h2 with rfl | h12 | h21
      · rfl
      · exact False.elim ((hF_in_P s₂ h2).2 s₁ h12 heq)
      · exact False.elim ((hF_in_P s₁ h1).2 s₂ h21 heq.symm)⟩⟩
end Cardinals
end ZFC
section Layer4
variable {E : Membership} (hZ : ModelsZFC E)
variable {ω : ℕ} (hω : IsOmega E ω)
include hZ hω
/-- `ω`-addition helper bundled with its defining recursion properties. -/
structure ZArith (E : Membership) (hZ : ModelsZFC E) (ω : ℕ) where
  addFn : ℕ
  addFn_fun : IsFunction E addFn ω (zFunSpace hZ ω ω)
  add_zero : ∀ m, E m ω → zApp hZ (zApp hZ addFn (zEmpty hZ)) m = m
  add_succ : ∀ m n, E m ω → E n ω →
    zApp hZ (zApp hZ addFn (zSucc hZ n)) m = zSucc hZ (zApp hZ (zApp hZ addFn n) m)
noncomputable def zArith : ZArith E hZ ω := by
  have h := exists_zAddFn hZ hω
  exact ⟨Classical.choose h, (Classical.choose_spec h).1,
    (Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2⟩
noncomputable def zAdd (A : ZArith E hZ ω) (m n : ℕ) : ℕ :=
  zApp hZ (zApp hZ A.addFn n) m
omit hω in
lemma defT_zAdd (A : ZArith E hZ ω) : DT E 2 (fun v => zAdd hZ A (v 0) (v 1)) :=
  DT.comp2 (dTApp hZ)
    (DT.comp2 (dTApp hZ) (DT.const A.addFn) (DT.var 1))
    (DT.var 0)
lemma zAdd_mem (A : ZArith E hZ ω) {m n : ℕ} (hm : E m ω) (hn : E n ω) :
    E (zAdd hZ A m n) ω :=
  appM hZ ((mem_zFunSpace hZ).mp (appM hZ A.addFn_fun hn)) hm
lemma zAdd_le_left (A : ZArith E hZ ω) {m n : ℕ} (hm : E m ω) (hn : E n ω) :
    m = zAdd hZ A m n ∨ E m (zAdd hZ A m n) := by
  have hP : DS E 1 (fun v => m = zAdd hZ A m (v 0) ∨ E m (zAdd hZ A m (v 0))) :=
    (DT.eq (DT.const m) (DT.comp2 (defT_zAdd hZ A) (DT.const m) (DT.var 0))).or
    (DT.mem (DT.const m) (DT.comp2 (defT_zAdd hZ A) (DT.const m) (DT.var 0)))
  refine omega_ind hZ hω (P := fun n => m = zAdd hZ A m n ∨ E m (zAdd hZ A m n)) hP
    (Or.inl (A.add_zero m hm).symm) (fun k hk ih => ?_) n hn
  rw [zAdd, A.add_succ m k hm hk]
  rcases ih with heq | hlt
  · exact Or.inr ((mSucc hZ).mpr (Or.inr heq))
  · exact Or.inr ((mSucc hZ).mpr (Or.inl hlt))
lemma zAdd_lt_right (A : ZArith E hZ ω) {m k n : ℕ} (hm : E m ω) (hn : E n ω) (hkn : E k n) :
    E (zAdd hZ A m k) (zAdd hZ A m n) := by
  have hP : DS E 1 (fun v => ∀ k, E k (v 0) → E (zAdd hZ A m k) (zAdd hZ A m (v 0))) :=
    (DS.forall ((DS.mem 0 1).imp
      (DT.mem (DT.comp2 (defT_zAdd hZ A) (DT.const m) (DT.var 0))
                   (DT.comp2 (defT_zAdd hZ A) (DT.const m) (DT.var 1))))).of_iff
      fun _ => by simp
  refine omega_ind hZ hω (P := fun n => ∀ k, E k n → E (zAdd hZ A m k) (zAdd hZ A m n)) hP
    (fun k hk => False.elim (not_mem_zEmpty hZ k hk)) (fun j hj ih k hk => ?_) n hn k hkn
  change E (zAdd hZ A m k) (zApp hZ (zApp hZ A.addFn (zSucc hZ j)) m)
  rw [A.add_succ m j hm hj]
  rcases (mSucc hZ).mp hk with hkj | rfl
  · exact (mSucc hZ).mpr (Or.inl (ih k hkj))
  · exact (mSucc hZ).mpr (Or.inr rfl)
lemma zAdd_lt_left (A : ZArith E hZ ω) {m₁ m₂ n : ℕ} (hm₁ : E m₁ ω) (hm₂ : E m₂ ω) (hn : E n ω)
    (h12 : E m₁ m₂) : E (zAdd hZ A m₁ n) (zAdd hZ A m₂ n) := by
  have hP : DS E 1 (fun v => E (zAdd hZ A m₁ (v 0)) (zAdd hZ A m₂ (v 0))) :=
    DT.mem (DT.comp2 (defT_zAdd hZ A) (DT.const m₁) (DT.var 0))
                (DT.comp2 (defT_zAdd hZ A) (DT.const m₂) (DT.var 0))
  refine omega_ind hZ hω (P := fun n => E (zAdd hZ A m₁ n) (zAdd hZ A m₂ n)) hP
    (by simp only [zAdd, A.add_zero m₁ hm₁, A.add_zero m₂ hm₂]; exact h12) (fun k hk ih => ?_) n hn
  simp only [zAdd, A.add_succ m₁ k hm₁ hk, A.add_succ m₂ k hm₂ hk]
  have ha := zAdd_mem hZ hω A hm₁ hk
  have hb := zAdd_mem hZ hω A hm₂ hk
  rcases hω.1.2.2 (zSucc hZ (zAdd hZ A m₁ k)) (zSucc hZ (zAdd hZ A m₂ k))
    (zSucc_mem_omega hZ hω ha) (zSucc_mem_omega hZ hω hb) with heq | hlt | hgt
  · exact False.elim (zIrrefl hZ _ ((zSucc_inj hZ heq) ▸ ih))
  · exact hlt
  · rcases (mSucc hZ).mp hgt with hgt' | hgt'
    · exact False.elim (zAsymm hZ ih (hω.1.2.1 _ ha _ _ hgt' ((mSucc hZ).mpr (Or.inr rfl))))
    · rw [← hgt'] at ih
      exact False.elim (zAsymm hZ ih ((mSucc hZ).mpr (Or.inr rfl)))
lemma zAdd_inj_left (A : ZArith E hZ ω) {m₁ m₂ n : ℕ} (hm₁ : E m₁ ω) (hm₂ : E m₂ ω) (hn : E n ω)
    (heq : zAdd hZ A m₁ n = zAdd hZ A m₂ n) : m₁ = m₂ := by
  rcases hω.1.2.2 m₁ m₂ hm₁ hm₂ with rfl | h12 | h21
  · rfl
  · exact False.elim (zIrrefl hZ _ (heq ▸ zAdd_lt_left hZ hω A hm₁ hm₂ hn h12))
  · exact False.elim (zIrrefl hZ _ (heq.symm ▸ zAdd_lt_left hZ hω A hm₂ hm₁ hn h21))
lemma zAdd_inj_right (A : ZArith E hZ ω) {m n₁ n₂ : ℕ} (hm : E m ω) (hn₁ : E n₁ ω) (hn₂ : E n₂ ω)
    (heq : zAdd hZ A m n₁ = zAdd hZ A m n₂) : n₁ = n₂ := by
  rcases hω.1.2.2 n₁ n₂ hn₁ hn₂ with rfl | h12 | h21
  · rfl
  · exact False.elim (zIrrefl hZ _ (heq ▸ zAdd_lt_right hZ hω A hm hn₂ h12))
  · exact False.elim (zIrrefl hZ _ (heq.symm ▸ zAdd_lt_right hZ hω A hm hn₁ h21))
lemma zAdd_assoc (A : ZArith E hZ ω) {a b c : ℕ} (ha : E a ω) (hb : E b ω) (hc : E c ω) :
    zAdd hZ A (zAdd hZ A a b) c = zAdd hZ A a (zAdd hZ A b c) := by
  have hP : DS E 1 (fun v => zAdd hZ A (zAdd hZ A a b) (v 0) = zAdd hZ A a (zAdd hZ A b (v 0))) :=
    DT.eq
      (DT.comp2 (defT_zAdd hZ A) (DT.const (zAdd hZ A a b)) (DT.var 0))
      (DT.comp2 (defT_zAdd hZ A) (DT.const a)
        (DT.comp2 (defT_zAdd hZ A) (DT.const b) (DT.var 0)))
  refine omega_ind hZ hω (P := fun c => zAdd hZ A (zAdd hZ A a b) c = zAdd hZ A a (zAdd hZ A b c)) hP
    (by
      change zApp hZ (zApp hZ A.addFn (zEmpty hZ)) (zAdd hZ A a b) =
        zAdd hZ A a (zApp hZ (zApp hZ A.addFn (zEmpty hZ)) b)
      rw [A.add_zero _ (zAdd_mem hZ hω A ha hb), A.add_zero b hb]) (fun k hk ih => ?_) c hc
  change zApp hZ (zApp hZ A.addFn (zSucc hZ k)) (zAdd hZ A a b) =
    zApp hZ (zApp hZ A.addFn (zApp hZ (zApp hZ A.addFn (zSucc hZ k)) b)) a
  rw [A.add_succ _ k (zAdd_mem hZ hω A ha hb) hk, A.add_succ b k hb hk]
  change zSucc hZ (zAdd hZ A (zAdd hZ A a b) k) =
    zApp hZ (zApp hZ A.addFn (zSucc hZ (zAdd hZ A b k))) a
  rw [A.add_succ a _ ha (zAdd_mem hZ hω A hb hk)]
  exact congrArg (zSucc hZ) ih
/-- Triangular numbers `tri(0) = 0`, `tri(succ k) = tri(k) + succ k`, giving Cantor pairing `ω × ω ↪_E ω`. -/
lemma exists_zPairNat (A : ZArith E hZ ω) : HasInjection (E := E) (zProd hZ ω ω) ω := by
  let pred (n : ℕ) : ℕ :=
    if h : ∃ k, E k ω ∧ n = zSucc hZ k then Classical.choose h else zEmpty hZ
  have hdef_pred : DT E 1 (fun v => pred (v 0)) := by
    have hex : DS E 1 (fun v => ∃ k, E k ω ∧ v 0 = zSucc hZ k) :=
      ((DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.var 1) (DT.comp1 (defT_zSucc hZ) (DT.var 0)))).exists.of_iff
        fun _ => by simp
    have hcond : DS E 2 (fun v =>
        (E (v 0) ω ∧ v 1 = zSucc hZ (v 0)) ∨
        (¬ (∃ k, E k ω ∧ v 1 = zSucc hZ k) ∧ v 0 = zEmpty hZ)) :=
      ((DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.var 1) (DT.comp1 (defT_zSucc hZ) (DT.var 0)))).or
      ((DS.reindex ![1] hex).not.and
        (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))
    refine hcond.of_iff fun v => ?_
    by_cases h : ∃ k, E k ω ∧ v 1 = zSucc hZ k
    · simp only [h, not_true_eq_false, false_and, or_false, pred, dif_pos h, fin_comp_succ_zero]
      exact ⟨fun ⟨_, heq⟩ => zSucc_inj hZ (heq.symm.trans (Classical.choose_spec h).2),
             fun heq => by rw [heq]; exact Classical.choose_spec h⟩
    · have h1 : ¬ (E (v 0) ω ∧ v 1 = zSucc hZ (v 0)) := fun hc => h ⟨v 0, hc⟩
      simp only [h, h1, false_or, not_false_eq_true, true_and, pred, dif_neg h, fin_comp_succ_zero]
  have pred_succ : ∀ k, E k ω → pred (zSucc hZ k) = k := fun k hk => by
    have h : ∃ j, E j ω ∧ zSucc hZ k = zSucc hZ j := ⟨k, hk, rfl⟩
    simp only [pred, dif_pos h]
    exact (zSucc_inj hZ (Classical.choose_spec h).2).symm
  classical
  let step (n prev : ℕ) : ℕ :=
    if n = zEmpty hZ then zEmpty hZ else zAdd hZ A (zApp hZ prev (pred n)) n
  have hdef_step : DT E 2 (fun v => step (v 0) (v 1)) :=
    DT.ite (DT.eq (DT.var 0) (DT.const (zEmpty hZ)))
      (DT.const (zEmpty hZ))
      (DT.comp2 (defT_zAdd hZ A)
        (DT.comp2 (dTApp hZ) (DT.var 1) (DT.comp1 hdef_pred (DT.var 0)))
        (DT.var 0))
  obtain ⟨T, _, hT, hTrec⟩ := ord_rec hZ hω.1 hdef_step
  have hT0 : zApp hZ T (zEmpty hZ) = zEmpty hZ := by
    rw [hTrec (zEmpty hZ) (zEmpty_mem_omega hZ hω)]; simp [step]
  have hTs : ∀ k, E k ω → zApp hZ T (zSucc hZ k) = zAdd hZ A (zApp hZ T k) (zSucc hZ k) := by
    intro k hk
    rw [hTrec (zSucc hZ k) (zSucc_mem_omega hZ hω hk)]
    simp only [step, if_neg (zSucc_ne_empty hZ k), pred_succ k hk]
    congr 1
    have hks : E k (zSucc hZ k) := (mSucc hZ).mpr (Or.inr rfl)
    have hmem : E (zOP hZ k (zApp hZ T k)) (zRestrict hZ T (zSucc hZ k)) :=
      (mem_zRestrict hZ).mpr ⟨(gvIff hZ).mp (graphValue_zApp hZ hT hk), k, zApp hZ T k, hks, rfl⟩
    have hex : ∃! y, E (zOP hZ k y) (zRestrict hZ T (zSucc hZ k)) :=
      ⟨zApp hZ T k, hmem, fun y hy => (zApp_eq hZ hT hk ((gvIff hZ).mpr ((mem_zRestrict hZ).mp hy).1)).symm⟩
    simp only [zApp, dif_pos hex]
    exact hex.unique (Classical.choose_spec hex.exists) hmem
  have hT_mem : ∀ k, E k ω → E (zApp hZ T k) ω := by
    have hP : DS E 1 (fun v => E (zApp hZ T (v 0)) ω) :=
      DT.mem (DT.comp2 (dTApp hZ) (DT.const T) (DT.var 0)) (DT.const ω)
    exact omega_ind hZ hω hP (by rw [hT0]; exact zEmpty_mem_omega hZ hω)
      (fun k hk ih => by rw [hTs k hk]; exact zAdd_mem hZ hω A ih (zSucc_mem_omega hZ hω hk))
  have hT_mono : ∀ k₁ k₂, E k₁ ω → E k₂ ω → E k₁ k₂ →
      E (zAdd hZ A (zApp hZ T k₁) k₁) (zApp hZ T k₂) := by
    have hP : DS E 1 (fun v => ∀ k₁, E k₁ (v 0) → E (zAdd hZ A (zApp hZ T k₁) k₁) (zApp hZ T (v 0))) :=
      (DS.forall ((DS.mem 0 1).imp
        (DT.mem (DT.comp2 (defT_zAdd hZ A)
          (DT.comp2 (dTApp hZ) (DT.const T) (DT.var 0)) (DT.var 0))
          (DT.comp2 (dTApp hZ) (DT.const T) (DT.var 1))))).of_iff
        fun _ => by simp
    intro k₁ k₂ hk₁ hk₂ h12
    refine omega_ind hZ hω (P := fun k₂ => ∀ k₁, E k₁ k₂ → E (zAdd hZ A (zApp hZ T k₁) k₁) (zApp hZ T k₂)) hP
      (fun j hj => False.elim (not_mem_zEmpty hZ j hj)) (fun k hk ih j hj => ?_) k₂ hk₂ k₁ h12
    rw [hTs k hk]
    rcases (mSucc hZ).mp hj with hjk | rfl
    · have h1 := ih j hjk
      have h2 := zAdd_le_left hZ hω A (hT_mem _ hk) (zSucc_mem_omega hZ hω hk)
      rcases h2 with heq | hlt
      · rwa [← heq]
      · exact hω.1.2.1 _ (zAdd_mem hZ hω A (hT_mem _ hk) (zSucc_mem_omega hZ hω hk)) _ _ hlt h1
    · exact zAdd_lt_right hZ hω A (hT_mem _ hk) (zSucc_mem_omega hZ hω hk)
        ((mSucc hZ).mpr (Or.inr rfl))
  let fst (p : ℕ) : ℕ :=
    if h : ∃ a b, E a ω ∧ E b ω ∧ p = zOP hZ a b then Classical.choose h else zEmpty hZ
  let snd (p : ℕ) : ℕ :=
    if h : ∃ a b, E a ω ∧ E b ω ∧ p = zOP hZ a b then Classical.choose (Classical.choose_spec h) else zEmpty hZ
  have hdef_fst : DT E 1 (fun v => fst (v 0)) := by
    have hex : DS E 1 (fun v => ∃ a b, E a ω ∧ E b ω ∧ v 0 = zOP hZ a b) :=
      ((DT.mem (DT.var 1) (DT.const ω)).and
        ((DT.mem (DT.var 0) (DT.const ω)).and
         (DT.eq (DT.var 2)
           (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))))).exists.exists.of_iff
        fun _ => by simp
    have hmatch : DS E 2 (fun v => E (v 0) ω ∧ ∃ b, E b ω ∧ v 1 = zOP hZ (v 0) b) :=
      ((DT.mem (DT.var 0) (DT.const ω)).and
        ((DT.mem (DT.var 0) (DT.const ω)).and
         (DT.eq (DT.var 2)
           (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))).exists).of_iff
        fun _ => by simp
    refine (hmatch.or ((DS.reindex ![1] hex).not.and
      (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))).of_iff fun v => ?_
    by_cases h : ∃ a b, E a ω ∧ E b ω ∧ v 1 = zOP hZ a b
    · simp only [h, not_true_eq_false, false_and, or_false, fst, fin_comp_succ_zero, fin_comp_vec1, dif_pos h]
      have hspec := Classical.choose_spec h
      rcases hspec with ⟨b₀, ha₀, hb₀, heq₀⟩
      constructor
      · rintro ⟨_, b, _, heq⟩; exact (opInj hZ (heq.symm.trans heq₀)).1
      · intro heq; rw [heq]; exact ⟨ha₀, b₀, hb₀, heq₀⟩
    · have hnot : ¬ (E (v 0) ω ∧ ∃ b, E b ω ∧ v 1 = zOP hZ (v 0) b) :=
        fun ⟨ha, b, hb, heq⟩ => h ⟨v 0, b, ha, hb, heq⟩
      simp only [h, hnot, false_or, not_false_eq_true, true_and, fst, fin_comp_succ_zero, fin_comp_vec1, dif_neg h]
  have hdef_snd : DT E 1 (fun v => snd (v 0)) := by
    have hex : DS E 1 (fun v => ∃ a b, E a ω ∧ E b ω ∧ v 0 = zOP hZ a b) :=
      ((DT.mem (DT.var 1) (DT.const ω)).and
        ((DT.mem (DT.var 0) (DT.const ω)).and
         (DT.eq (DT.var 2)
           (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))))).exists.exists.of_iff
        fun _ => by simp
    have hmatch : DS E 2 (fun v => E (v 0) ω ∧ ∃ a, E a ω ∧ v 1 = zOP hZ a (v 0)) :=
      ((DT.mem (DT.var 0) (DT.const ω)).and
        ((DT.mem (DT.var 0) (DT.const ω)).and
         (DT.eq (DT.var 2)
           (DT.comp2 (dTOP hZ) (DT.var 0) (DT.var 1)))).exists).of_iff
        fun _ => by simp
    refine (hmatch.or ((DS.reindex ![1] hex).not.and
      (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))).of_iff fun v => ?_
    by_cases h : ∃ a b, E a ω ∧ E b ω ∧ v 1 = zOP hZ a b
    · simp only [h, not_true_eq_false, false_and, or_false, snd, fin_comp_succ_zero, fin_comp_vec1, dif_pos h]
      have hspec := Classical.choose_spec (Classical.choose_spec h)
      rcases hspec with ⟨ha₀, hb₀, heq₀⟩
      constructor
      · rintro ⟨_, a, _, heq⟩; exact (opInj hZ (heq.symm.trans heq₀)).2
      · intro heq; rw [heq]; exact ⟨hb₀, Classical.choose h, ha₀, heq₀⟩
    · have hnot : ¬ (E (v 0) ω ∧ ∃ a, E a ω ∧ v 1 = zOP hZ a (v 0)) :=
        fun ⟨hb, a, ha, heq⟩ => h ⟨a, v 0, ha, hb, heq⟩
      simp only [h, hnot, false_or, not_false_eq_true, true_and, snd, fin_comp_succ_zero, fin_comp_vec1, dif_neg h]
  have fst_op : ∀ a b, E a ω → E b ω → fst (zOP hZ a b) = a := fun a b ha hb => by
    have h : ∃ a' b', E a' ω ∧ E b' ω ∧ zOP hZ a b = zOP hZ a' b' := ⟨a, b, ha, hb, rfl⟩
    simp only [fst, dif_pos h]
    rcases Classical.choose_spec h with ⟨_, _, _, heq⟩
    exact (opInj hZ heq).1.symm
  have snd_op : ∀ a b, E a ω → E b ω → snd (zOP hZ a b) = b := fun a b ha hb => by
    have h : ∃ a' b', E a' ω ∧ E b' ω ∧ zOP hZ a b = zOP hZ a' b' := ⟨a, b, ha, hb, rfl⟩
    simp only [snd, dif_pos h]
    rcases Classical.choose_spec (Classical.choose_spec h) with ⟨_, _, heq⟩
    exact (opInj hZ heq).2.symm
  let pairVal (p : ℕ) : ℕ := zAdd hZ A (zApp hZ T (zAdd hZ A (fst p) (snd p))) (fst p)
  have hdef_pv : DT E 1 (fun v => pairVal (v 0)) :=
    DT.comp2 (defT_zAdd hZ A)
      (DT.comp2 (dTApp hZ) (DT.const T)
        (DT.comp2 (defT_zAdd hZ A) hdef_fst hdef_snd))
      hdef_fst
  obtain ⟨f, hf, happ⟩ := zMkFun hZ (a := zProd hZ ω ω) (b := ω) (t := pairVal) hdef_pv (fun p hp => by
    obtain ⟨a, b, ha, hb, rfl⟩ := (mProd hZ).mp hp
    simp only [pairVal, fst_op a b ha hb, snd_op a b ha hb]
    exact zAdd_mem hZ hω A (hT_mem _ (zAdd_mem hZ hω A ha hb)) ha)
  refine ⟨f, (injApp hZ).mpr ⟨hf, fun p₁ p₂ hp₁ hp₂ heq => ?_⟩⟩
  rw [happ p₁ hp₁, happ p₂ hp₂] at heq
  obtain ⟨a₁, b₁, ha₁, hb₁, rfl⟩ := (mProd hZ).mp hp₁
  obtain ⟨a₂, b₂, ha₂, hb₂, rfl⟩ := (mProd hZ).mp hp₂
  simp only [pairVal, fst_op a₁ b₁ ha₁ hb₁, snd_op a₁ b₁ ha₁ hb₁,
    fst_op a₂ b₂ ha₂ hb₂, snd_op a₂ b₂ ha₂ hb₂] at heq
  let s₁ := zAdd hZ A a₁ b₁
  let s₂ := zAdd hZ A a₂ b₂
  have hs₁ : E s₁ ω := zAdd_mem hZ hω A ha₁ hb₁
  have hs₂ : E s₂ ω := zAdd_mem hZ hω A ha₂ hb₂
  have h_sum_eq : s₁ = s₂ := by
    rcases hω.1.2.2 s₁ s₂ hs₁ hs₂ with h | h12 | h21
    · exact h
    · exfalso
      have hle1 : zAdd hZ A (zApp hZ T s₁) a₁ = zAdd hZ A (zApp hZ T s₁) s₁ ∨
          E (zAdd hZ A (zApp hZ T s₁) a₁) (zAdd hZ A (zApp hZ T s₁) s₁) := by
        rcases zAdd_le_left hZ hω A ha₁ hb₁ with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (zAdd_lt_right hZ hω A (hT_mem s₁ hs₁) hs₁ h)
      have hlt1 : E (zAdd hZ A (zApp hZ T s₁) a₁) (zApp hZ T s₂) := by
        have hm := hT_mono s₁ s₂ hs₁ hs₂ h12
        rcases hle1 with h | h
        · rwa [h]
        · exact hω.1.2.1 _ (hT_mem s₂ hs₂) _ _ hm h
      have hle2 : zApp hZ T s₂ = zAdd hZ A (zApp hZ T s₂) a₂ ∨
          E (zApp hZ T s₂) (zAdd hZ A (zApp hZ T s₂) a₂) :=
        zAdd_le_left hZ hω A (hT_mem s₂ hs₂) ha₂
      rcases hle2 with h | h
      · exact zIrrefl hZ _ (heq ▸ h ▸ hlt1)
      · exact zIrrefl hZ _ (heq ▸ hω.1.2.1 _ (zAdd_mem hZ hω A (hT_mem s₂ hs₂) ha₂) _ _ h hlt1)
    · exfalso
      have hle2 : zAdd hZ A (zApp hZ T s₂) a₂ = zAdd hZ A (zApp hZ T s₂) s₂ ∨
          E (zAdd hZ A (zApp hZ T s₂) a₂) (zAdd hZ A (zApp hZ T s₂) s₂) := by
        rcases zAdd_le_left hZ hω A ha₂ hb₂ with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (zAdd_lt_right hZ hω A (hT_mem s₂ hs₂) hs₂ h)
      have hlt2 : E (zAdd hZ A (zApp hZ T s₂) a₂) (zApp hZ T s₁) := by
        have hm := hT_mono s₂ s₁ hs₂ hs₁ h21
        rcases hle2 with h | h
        · rwa [h]
        · exact hω.1.2.1 _ (hT_mem s₁ hs₁) _ _ hm h
      have hle1 : zApp hZ T s₁ = zAdd hZ A (zApp hZ T s₁) a₁ ∨
          E (zApp hZ T s₁) (zAdd hZ A (zApp hZ T s₁) a₁) :=
        zAdd_le_left hZ hω A (hT_mem s₁ hs₁) ha₁
      rcases hle1 with h | h
      · exact zIrrefl hZ _ (heq.symm ▸ h ▸ hlt2)
      · exact zIrrefl hZ _ (heq.symm ▸ hω.1.2.1 _ (zAdd_mem hZ hω A (hT_mem s₁ hs₁) ha₁) _ _ h hlt2)
  have ha_eq : a₁ = a₂ := by
    rw [show zAdd hZ A a₁ b₁ = s₁ from rfl, show zAdd hZ A a₂ b₂ = s₂ from rfl, h_sum_eq] at heq
    exact zAdd_inj_right hZ hω A (hT_mem s₂ hs₂) ha₁ ha₂ heq
  subst ha_eq
  have hb_eq : b₁ = b₂ := zAdd_inj_right hZ hω A ha₁ hb₁ hb₂ h_sum_eq
  subst hb_eq
  rfl
end Layer4
section Layer4B
variable {E : Membership} (hZ : ModelsZFC E)
variable {ω ω₁ ω₂ : ℕ} (hω : IsOmega E ω) (hω₁ : IsNextCardinal E ω ω₁)
  (hω₂ : IsNextCardinal E ω₁ ω₂)
include hZ hω hω₁ hω₂
/-- Internal countability: `s` injects into `ω`. -/
def IsCountable (ω s : ℕ) : Prop := HasInjection (E := E) s ω
omit hω hω₁ hω₂ in
lemma def_IsCountable : DS E 1 (fun v => IsCountable (E := E) ω (v 0)) :=
  DS.comp2 (def_HasInjection (E := E) hZ) (DT.var 0) (DT.const ω)
lemma countable_empty : IsCountable (E := E) ω (zEmpty hZ) :=
  zInj_of_subset hZ (fun x hx => False.elim (not_mem_zEmpty hZ x hx))
lemma countable_sing (a : ℕ) : IsCountable (E := E) ω (zSing hZ a) := by
  obtain ⟨f, hf, happ⟩ := zMkFun hZ (a := zSing hZ a) (b := ω) (t := fun _ => zEmpty hZ)
    (DT.const (zEmpty hZ)) (fun _ _ => zEmpty_mem_omega hZ hω)
  refine ⟨f, (injApp hZ).mpr ⟨hf, fun x₁ x₂ h1 h2 _ => ?_⟩⟩
  rw [mem_zSing hZ] at h1 h2; exact h1.trans h2.symm
lemma countable_subset {a b : ℕ} (hsub : IsSubset E a b) (hb : IsCountable (E := E) ω b) :
    IsCountable (E := E) ω a :=
  zInj_comp hZ (zInj_of_subset hZ hsub) hb
lemma countable_prod (A : ZArith E hZ ω) {a b : ℕ}
    (ha : IsCountable (E := E) ω a) (hb : IsCountable (E := E) ω b) :
    IsCountable (E := E) ω (zProd hZ a b) := by
  rcases ha with ⟨fa, hfa⟩
  rcases hb with ⟨fb, hfb⟩
  obtain ⟨pfn, hpfn⟩ := exists_zPairNat hZ hω A
  let fst (p : ℕ) : ℕ :=
    if h : ∃ x y, E x a ∧ E y b ∧ p = zOP hZ x y then Classical.choose h else zEmpty hZ
  let snd (p : ℕ) : ℕ :=
    if h : ∃ x y, E x a ∧ E y b ∧ p = zOP hZ x y then Classical.choose (Classical.choose_spec h) else zEmpty hZ
  have hdef_fst : DT E 1 (fun v => fst (v 0)) := by
    have hex : DS E 1 (fun v => ∃ x y, E x a ∧ E y b ∧ v 0 = zOP hZ x y) :=
      ((DT.mem (DT.var 1) (DT.const a)).and
        ((DT.mem (DT.var 0) (DT.const b)).and
         (DT.eq (DT.var 2)
           (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))))).exists.exists.of_iff
        fun _ => by simp
    have hmatch : DS E 2 (fun v => E (v 0) a ∧ ∃ y, E y b ∧ v 1 = zOP hZ (v 0) y) :=
      ((DT.mem (DT.var 0) (DT.const a)).and
        ((DT.mem (DT.var 0) (DT.const b)).and
         (DT.eq (DT.var 2)
           (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))).exists).of_iff
        fun _ => by simp
    refine (hmatch.or ((DS.reindex ![1] hex).not.and
      (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))).of_iff fun v => ?_
    by_cases h : ∃ x y, E x a ∧ E y b ∧ v 1 = zOP hZ x y
    · simp only [h, not_true_eq_false, false_and, or_false, fst, fin_comp_succ_zero, fin_comp_vec1, dif_pos h]
      rcases Classical.choose_spec h with ⟨y₀, hx₀, hy₀, heq₀⟩
      exact ⟨fun ⟨_, y, _, heq⟩ => (opInj hZ (heq.symm.trans heq₀)).1,
             fun heq => by rw [heq]; exact ⟨hx₀, y₀, hy₀, heq₀⟩⟩
    · have hnot : ¬ (E (v 0) a ∧ ∃ y, E y b ∧ v 1 = zOP hZ (v 0) y) :=
        fun ⟨hx, y, hy, heq⟩ => h ⟨v 0, y, hx, hy, heq⟩
      simp only [h, hnot, false_or, not_false_eq_true, true_and, fst, fin_comp_succ_zero, fin_comp_vec1, dif_neg h]
  have hdef_snd : DT E 1 (fun v => snd (v 0)) := by
    have hex : DS E 1 (fun v => ∃ x y, E x a ∧ E y b ∧ v 0 = zOP hZ x y) :=
      ((DT.mem (DT.var 1) (DT.const a)).and
        ((DT.mem (DT.var 0) (DT.const b)).and
         (DT.eq (DT.var 2)
           (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))))).exists.exists.of_iff
        fun _ => by simp
    have hmatch : DS E 2 (fun v => E (v 0) b ∧ ∃ x, E x a ∧ v 1 = zOP hZ x (v 0)) :=
      ((DT.mem (DT.var 0) (DT.const b)).and
        ((DT.mem (DT.var 0) (DT.const a)).and
         (DT.eq (DT.var 2)
           (DT.comp2 (dTOP hZ) (DT.var 0) (DT.var 1)))).exists).of_iff
        fun _ => by simp
    refine (hmatch.or ((DS.reindex ![1] hex).not.and
      (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))).of_iff fun v => ?_
    by_cases h : ∃ x y, E x a ∧ E y b ∧ v 1 = zOP hZ x y
    · simp only [h, not_true_eq_false, false_and, or_false, snd, fin_comp_succ_zero, fin_comp_vec1, dif_pos h]
      rcases Classical.choose_spec (Classical.choose_spec h) with ⟨hx₀, hy₀, heq₀⟩
      exact ⟨fun ⟨_, x, _, heq⟩ => (opInj hZ (heq.symm.trans heq₀)).2,
             fun heq => by rw [heq]; exact ⟨hy₀, Classical.choose h, hx₀, heq₀⟩⟩
    · have hnot : ¬ (E (v 0) b ∧ ∃ x, E x a ∧ v 1 = zOP hZ x (v 0)) :=
        fun ⟨hy, x, hx, heq⟩ => h ⟨x, v 0, hx, hy, heq⟩
      simp only [h, hnot, false_or, not_false_eq_true, true_and, snd, fin_comp_succ_zero, fin_comp_vec1, dif_neg h]
  have fst_op : ∀ x y, E x a → E y b → fst (zOP hZ x y) = x := fun x y hx hy => by
    have h : ∃ x' y', E x' a ∧ E y' b ∧ zOP hZ x y = zOP hZ x' y' := ⟨x, y, hx, hy, rfl⟩
    simp only [fst, dif_pos h]
    rcases Classical.choose_spec h with ⟨_, _, _, heq⟩
    exact (opInj hZ heq).1.symm
  have snd_op : ∀ x y, E x a → E y b → snd (zOP hZ x y) = y := fun x y hx hy => by
    have h : ∃ x' y', E x' a ∧ E y' b ∧ zOP hZ x y = zOP hZ x' y' := ⟨x, y, hx, hy, rfl⟩
    simp only [snd, dif_pos h]
    rcases Classical.choose_spec (Classical.choose_spec h) with ⟨_, _, heq⟩
    exact (opInj hZ heq).2.symm
  obtain ⟨g, hg, happ⟩ := zMkFun hZ (a := zProd hZ a b) (b := zProd hZ ω ω)
    (t := fun p => zOP hZ (zApp hZ fa (fst p)) (zApp hZ fb (snd p)))
    (DT.comp2 (dTOP hZ)
      (DT.comp2 (dTApp hZ) (DT.const fa) hdef_fst)
      (DT.comp2 (dTApp hZ) (DT.const fb) hdef_snd))
    (fun p hp => by
      obtain ⟨x, y, hx, hy, rfl⟩ := (mProd hZ).mp hp
      rw [fst_op x y hx hy, snd_op x y hx hy]
      exact (mProd hZ).mpr ⟨_, _, appM hZ hfa.1 hx, appM hZ hfb.1 hy, rfl⟩)
  refine zInj_comp hZ ⟨g, (injApp hZ).mpr ⟨hg, fun p₁ p₂ h1 h2 heq => ?_⟩⟩ ⟨pfn, hpfn⟩
  rw [happ p₁ h1, happ p₂ h2] at heq
  obtain ⟨x₁, y₁, hx₁, hy₁, rfl⟩ := (mProd hZ).mp h1
  obtain ⟨x₂, y₂, hx₂, hy₂, rfl⟩ := (mProd hZ).mp h2
  rw [fst_op x₁ y₁ hx₁ hy₁, snd_op x₁ y₁ hx₁ hy₁, fst_op x₂ y₂ hx₂ hy₂, snd_op x₂ y₂ hx₂ hy₂] at heq
  obtain ⟨hfx, hfy⟩ := opInj hZ heq
  have hx := ((injApp hZ).mp hfa).2 x₁ x₂ hx₁ hx₂ hfx
  have hy := ((injApp hZ).mp hfb).2 y₁ y₂ hy₁ hy₂ hfy
  rw [hx, hy]
/-- Countable union of countable sets is countable. -/
lemma countable_union (A : ZArith E hZ ω) {fam : ℕ}
    (hfam_cnt : IsCountable (E := E) ω fam)
    (heach : ∀ s, E s fam → IsCountable (E := E) ω s) :
    IsCountable (E := E) ω (zUnion hZ fam) := by
  rcases hfam_cnt with ⟨ef, hef⟩
  let Injs (s : ℕ) : ℕ :=
    zSep hZ (zFunSpace hZ s ω) (fun f => IsInjection (E := E) f s ω)
      (DS.comp3 (def_IsInjection (E := E) hZ) (DT.var 0) (DT.const s) (DT.const ω))
  have hdef_Injs : DT E 1 (fun v => Injs (v 0)) := by
    refine DT.of_mem_iff hZ ?_
    exact ((DS.comp3 def_IsFunction (DT.var 0) (DT.var 1) (DT.const ω)).and
      (DS.comp3 (def_IsInjection (E := E) hZ) (DT.var 0) (DT.var 1) (DT.const ω))).of_iff
      fun v => by
        simp only [Injs, mSep hZ, mem_zFunSpace hZ]
        exact Iff.rfl
  obtain ⟨ch, _, hch, hch_mem⟩ := zChooseFam hZ (a := fam) (F := Injs) hdef_Injs (fun s hs => by
    obtain ⟨f, hf⟩ := heach s hs
    exact ⟨f, (mSep hZ).mpr ⟨(mem_zFunSpace hZ).mpr hf.1, hf⟩⟩)
  let U := zUnion hZ fam
  let HasPair (x p : ℕ) : Prop :=
    ∃ n s, E n ω ∧ E s fam ∧ zApp hZ ef s = n ∧ E x s ∧
      (∀ n' s', E n' n → E s' fam → zApp hZ ef s' = n' → ¬ E x s') ∧
      p = zOP hZ n (zApp hZ (zApp hZ ch s) x)
  have hdef_HasPair : DS E 2 (fun v => HasPair (v 0) (v 1)) := by
    have hmin : DS E 4 (fun v =>
        ∀ n' s', E n' (v 1) → E s' fam → zApp hZ ef s' = n' → ¬ E (v 2) s') := by
      have body : DS E 6 (fun v =>
          (E (v 1) (v 3) ∧ E (v 0) fam ∧ zApp hZ ef (v 0) = v 1) → ¬ E (v 4) (v 0)) :=
        ((DS.mem 1 3).and
          ((DT.mem (DT.var 0) (DT.const fam)).and
           (DT.eq (DT.comp2 (dTApp hZ) (DT.const ef) (DT.var 0)) (DT.var 1)))).imp
          (DS.mem 4 0).not
      exact body.forall.forall.of_iff fun _ => by simp [and_imp]
    have body : DS E 4 (fun v =>
        E (v 1) ω ∧ E (v 0) fam ∧ zApp hZ ef (v 0) = v 1 ∧ E (v 2) (v 0) ∧
        (∀ n' s', E n' (v 1) → E s' fam → zApp hZ ef s' = n' → ¬ E (v 2) s') ∧
        v 3 = zOP hZ (v 1) (zApp hZ (zApp hZ ch (v 0)) (v 2))) :=
      (DT.mem (DT.var 1) (DT.const ω)).and
        ((DT.mem (DT.var 0) (DT.const fam)).and
          ((DT.eq (DT.comp2 (dTApp hZ) (DT.const ef) (DT.var 0)) (DT.var 1)).and
            ((DS.mem 2 0).and
              (hmin.and
                (DT.eq (DT.var 3)
                  (DT.comp2 (dTOP hZ) (DT.var 1)
                    (DT.comp2 (dTApp hZ)
                      (DT.comp2 (dTApp hZ) (DT.const ch) (DT.var 0))
                      (DT.var 2))))))))
    exact body.exists.exists.of_iff fun _ => by simp [HasPair]
  have huniq : ∀ x, E x U → ∃! p, E p (zProd hZ ω ω) ∧ HasPair x p := by
    intro x hxU
    obtain ⟨s₀, hs₀fam, hxs₀⟩ := (mem_zUnion hZ).mp hxU
    have hexN : ∃ n, E n ω ∧ ∃ s, E s fam ∧ zApp hZ ef s = n ∧ E x s :=
      ⟨zApp hZ ef s₀, appM hZ hef.1 hs₀fam, s₀, hs₀fam, rfl, hxs₀⟩
    obtain ⟨n, hnω, ⟨s, hsfam, hefs, hxs⟩, hmin⟩ := ord_min hZ hω.1
      (P := fun n => ∃ s, E s fam ∧ zApp hZ ef s = n ∧ E x s) (by
        have body : DS E 2 (fun v => E (v 0) fam ∧ zApp hZ ef (v 0) = v 1 ∧ E x (v 0)) :=
          (DT.mem (DT.var 0) (DT.const fam)).and
            ((DT.eq (DT.comp2 (dTApp hZ) (DT.const ef) (DT.var 0)) (DT.var 1)).and
             (DT.mem (DT.const x) (DT.var 0)))
        exact body.exists.of_iff fun _ => by simp) hexN
    have hchs : IsInjection (E := E) (zApp hZ ch s) s ω := ((mSep hZ).mp (hch_mem s hsfam)).2
    have hchx_ω : E (zApp hZ (zApp hZ ch s) x) ω := appM hZ hchs.1 hxs
    refine ⟨zOP hZ n (zApp hZ (zApp hZ ch s) x),
      ⟨(mProd hZ).mpr ⟨n, _, hnω, hchx_ω, rfl⟩, n, s, hnω, hsfam, hefs, hxs, ?_, rfl⟩, ?_⟩
    · intro n' s' hn'n hs'fam hefs' hxs'
      have hn'ω := hω.1.1 n n' hnω hn'n
      rcases hmin n' hn'ω ⟨s', hs'fam, hefs', hxs'⟩ with rfl | hnn'
      · exact zIrrefl hZ _ hn'n
      · exact zAsymm hZ hn'n hnn'
    · rintro p ⟨_, n₁, s₁, hn₁ω, hs₁fam, hefs₁, hxs₁, hmin₁, rfl⟩
      have hn_eq : n₁ = n := by
        rcases hω.1.2.2 n₁ n hn₁ω hnω with rfl | h12 | h21
        · rfl
        · exact False.elim (by
            rcases hmin n₁ hn₁ω ⟨s₁, hs₁fam, hefs₁, hxs₁⟩ with rfl | hnn₁
            · exact zIrrefl hZ _ h12
            · exact zAsymm hZ h12 hnn₁)
        · exact False.elim (hmin₁ n s h21 hsfam hefs hxs)
      subst hn_eq
      have hs_eq : s₁ = s := ((injApp hZ).mp hef).2 s₁ s hs₁fam hsfam (hefs₁.trans hefs.symm)
      subst hs_eq; rfl
  let f := zSep hZ (zProd hZ U (zProd hZ ω ω))
    (fun q => ∃ x p, E x U ∧ E p (zProd hZ ω ω) ∧ q = zOP hZ x p ∧ HasPair x p) (by
      have body : DS E 3 (fun v =>
          E (v 1) U ∧ E (v 0) (zProd hZ ω ω) ∧ v 2 = zOP hZ (v 1) (v 0) ∧ HasPair (v 1) (v 0)) :=
        (DT.mem (DT.var 1) (DT.const U)).and
          ((DT.mem (DT.var 0) (DT.const (zProd hZ ω ω))).and
            ((DT.eq (DT.var 2)
              (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))).and
             (DS.comp2 hdef_HasPair (DT.var 1) (DT.var 0))))
      exact body.exists.exists.of_iff fun _ => by simp)
  have hf : IsFunction E f U (zProd hZ ω ω) := by
    refine ⟨fun q hq => ?_, fun x hx => ?_⟩
    · rcases ((mSep hZ).mp hq).2 with ⟨x, p, hx, hp, rfl, _⟩
      exact ⟨x, p, hx, hp, isOPair_zOPair hZ x p⟩
    · obtain ⟨p, ⟨hp, hhp⟩, hu⟩ := huniq x hx
      refine ⟨p, ⟨hp, (gvIff hZ).mpr ((mSep hZ).mpr
        ⟨(mProd hZ).mpr ⟨x, p, hx, hp, rfl⟩, x, p, hx, hp, rfl, hhp⟩)⟩, ?_⟩
      rintro p' ⟨hp', hgv⟩
      rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨x', p'', _, _, heq, hhp'⟩
      obtain ⟨rfl, rfl⟩ := opInj hZ heq
      exact hu p' ⟨hp', hhp'⟩
  have hfinj : IsInjection (E := E) f U (zProd hZ ω ω) := by
    refine ⟨hf, fun x₁ x₂ p hx₁ hx₂ hgv₁ hgv₂ => ?_⟩
    rcases ((mSep hZ).mp ((gvIff hZ).mp hgv₁)).2 with ⟨x₁', p₁', _, _, heq₁, n₁, s₁, _, hs₁, hefs₁, hxs₁, _, hp₁⟩
    obtain ⟨rfl, rfl⟩ := opInj hZ heq₁
    rcases ((mSep hZ).mp ((gvIff hZ).mp hgv₂)).2 with ⟨x₂', p₂', _, _, heq₂, n₂, s₂, _, hs₂, hefs₂, hxs₂, _, hp₂⟩
    obtain ⟨rfl, rfl⟩ := opInj hZ heq₂
    obtain ⟨hn_eq, hv_eq⟩ := opInj hZ (hp₁.symm.trans hp₂)
    subst hn_eq
    have hs_eq : s₁ = s₂ := ((injApp hZ).mp hef).2 s₁ s₂ hs₁ hs₂ (hefs₁.trans hefs₂.symm)
    subst hs_eq
    have hchs : IsInjection (E := E) (zApp hZ ch s₁) s₁ ω := ((mSep hZ).mp (hch_mem s₁ hs₁)).2
    exact ((injApp hZ).mp hchs).2 x₁ x₂ hxs₁ hxs₂ hv_eq
  exact zInj_comp hZ ⟨f, hfinj⟩ (exists_zPairNat hZ hω A)
lemma countable_bunion (A : ZArith E hZ ω) {a b : ℕ}
    (ha : IsCountable (E := E) ω a) (hb : IsCountable (E := E) ω b) :
    IsCountable (E := E) ω (zBUnion hZ a b) := by
  have hpair_cnt : IsCountable (E := E) ω (zPair hZ a b) := by
    let z1 := zSucc hZ (zEmpty hZ)
    obtain ⟨f, hf, happ⟩ := zMkFun hZ (a := zPair hZ a b) (b := ω)
      (t := fun x => if x = a then zEmpty hZ else z1)
      (DT.ite (DT.eq (DT.var 0) (DT.const a))
        (DT.const (zEmpty hZ)) (DT.const z1))
      (fun x _ => by by_cases h : x = a <;> simp [h, z1, zEmpty_mem_omega hZ hω, zSucc_mem_omega hZ hω])
    refine ⟨f, (injApp hZ).mpr ⟨hf, fun x₁ x₂ h1 h2 heq => ?_⟩⟩
    rw [happ x₁ h1, happ x₂ h2] at heq
    rcases (mem_zPair hZ).mp h1 with h1a | h1b <;>
    rcases (mem_zPair hZ).mp h2 with h2a | h2b
    · exact h1a.trans h2a.symm
    · by_cases hab : a = b
      · exact h1a.trans (hab.trans h2b.symm)
      · simp only [h1a, h2b, if_pos rfl, if_neg (Ne.symm hab)] at heq
        exact False.elim (zSucc_ne_empty hZ (zEmpty hZ) heq.symm)
    · by_cases hab : a = b
      · exact h1b.trans (hab.symm.trans h2a.symm)
      · simp only [h1b, h2a, if_neg (Ne.symm hab), if_pos rfl] at heq
        exact False.elim (zSucc_ne_empty hZ (zEmpty hZ) heq)
    · exact h1b.trans h2b.symm
  exact countable_union hZ hω hω₁ hω₂ A hpair_cnt (fun s hs => by
    rcases (mem_zPair hZ).mp hs with rfl | rfl <;> assumption)
/-- Every `y ∈_E ω₁` has `zSucc y` countable. -/
lemma countable_succ_of_lt_omega1 {y : ℕ} (hy : E y ω₁) :
    IsCountable (E := E) ω (zSucc hZ y) := by
  have hsy : E (zSucc hZ y) ω₁ := by
    have hy_ord := ord_mem_isOrd hZ hω₁.1.1 hy
    rcases ord_trichotomy hZ (ord_succ hZ hy_ord) hω₁.1.1 with heq | hlt | hgt
    · -- `ω₁ = succ y` is impossible since `y ∈ ω₁` is infinite or finite; wait: `ω < ω₁`, so `ω ≤ y`!
      exfalso
      have hω_le_y : ω = y ∨ E ω y := by
        rcases ord_trichotomy hZ hω.1 hy_ord with rfl | hωy | hyω
        · exact Or.inl rfl
        · exact Or.inr hωy
        · -- `y ∈ ω`, then `succ y ∈ ω ∈ ω₁`, contradicting `succ y = ω₁`!
          have hsω := zSucc_mem_omega hZ hω hyω
          exact False.elim (zAsymm hZ hω₁.2.1 (heq ▸ hsω))
      have hbij : HasBijection E (zSucc hZ y) y := by
        have hω_sub_y : IsSubset E ω y := by
          rcases hω_le_y with rfl | hlt; · exact fun _ h => h
          · exact ord_subset_of_mem hZ hy_ord hlt
        let shift (x : ℕ) : ℕ :=
          if x = y then zEmpty hZ else if E x ω then zSucc hZ x else x
        have hdef_shift : DT E 1 (fun v => shift (v 0)) :=
          DT.ite (DT.eq (DT.var 0) (DT.const y)) (DT.const (zEmpty hZ))
            (DT.ite (DT.mem (DT.var 0) (DT.const ω))
              (DT.comp1 (defT_zSucc hZ) (DT.var 0)) (DT.var 0))
        obtain ⟨f, hf, happ⟩ := zMkFun hZ (a := zSucc hZ y) (b := y) (t := shift) hdef_shift (fun x hx => by
          rcases (mSucc hZ).mp hx with hxy | rfl
          · have hne : x ≠ y := fun h => zIrrefl hZ y (h ▸ hxy)
            simp only [shift, if_neg hne]
            by_cases hxω : E x ω
            · simp only [if_pos hxω]; exact hω_sub_y _ (zSucc_mem_omega hZ hω hxω)
            · simp only [if_neg hxω]; exact hxy
          · simp only [shift, if_pos rfl]; exact hω_sub_y _ (zEmpty_mem_omega hZ hω))
        rw [hasBij_iff_inj_surj hZ]
        refine ⟨f, (injApp hZ).mpr ⟨hf, fun x₁ x₂ h1 h2 heq' => ?_⟩, fun z hz => ?_⟩
        · rw [happ x₁ h1, happ x₂ h2] at heq'
          rcases (mSucc hZ).mp h1 with hx1 | hx1 <;>
          rcases (mSucc hZ).mp h2 with hx2 | hx2
          · have ne1 : x₁ ≠ y := fun h => zIrrefl hZ y (h ▸ hx1)
            have ne2 : x₂ ≠ y := fun h => zIrrefl hZ y (h ▸ hx2)
            simp only [shift, if_neg ne1, if_neg ne2] at heq'
            by_cases w1 : E x₁ ω <;> by_cases w2 : E x₂ ω
            · simp only [if_pos w1, if_pos w2] at heq'; exact zSucc_inj hZ heq'
            · simp only [if_pos w1, if_neg w2] at heq'
              exact False.elim (w2 (heq' ▸ zSucc_mem_omega hZ hω w1))
            · simp only [if_neg w1, if_pos w2] at heq'
              exact False.elim (w1 (heq'.symm ▸ zSucc_mem_omega hZ hω w2))
            · simp only [if_neg w1, if_neg w2] at heq'; exact heq'
          · have ne1 : x₁ ≠ y := fun h => zIrrefl hZ y (h ▸ hx1)
            simp only [shift, if_neg ne1, if_pos hx2] at heq'
            by_cases w1 : E x₁ ω
            · simp only [if_pos w1] at heq'; exact False.elim (zSucc_ne_empty hZ x₁ heq')
            · simp only [if_neg w1] at heq'; exact False.elim (w1 (heq'.symm ▸ zEmpty_mem_omega hZ hω))
          · have ne2 : x₂ ≠ y := fun h => zIrrefl hZ y (h ▸ hx2)
            simp only [shift, if_pos hx1, if_neg ne2] at heq'
            by_cases w2 : E x₂ ω
            · simp only [if_pos w2] at heq'; exact False.elim (zSucc_ne_empty hZ x₂ heq'.symm)
            · simp only [if_neg w2] at heq'; exact False.elim (w2 (heq' ▸ zEmpty_mem_omega hZ hω))
          · exact hx1.trans hx2.symm
        · by_cases hzω : E z ω
          · rcases omega_zero_or_succ hZ hω hzω with rfl | ⟨k, hkω, rfl⟩
            · exact ⟨y, (mSucc hZ).mpr (Or.inr rfl), by rw [happ y ((mSucc hZ).mpr (Or.inr rfl))]; simp [shift]⟩
            · have hky : E k y := hω_sub_y k hkω
              have hne : k ≠ y := fun h => zIrrefl hZ y (h ▸ hky)
              exact ⟨k, (mSucc hZ).mpr (Or.inl hky), by
                rw [happ k ((mSucc hZ).mpr (Or.inl hky))]; simp [shift, hne, hkω]⟩
          · have hne : z ≠ y := fun h => zIrrefl hZ y (h ▸ hz)
            exact ⟨z, (mSucc hZ).mpr (Or.inl hz), by
              rw [happ z ((mSucc hZ).mpr (Or.inl hz))]; simp [shift, hne, hzω]⟩
      exact hω₁.1.2 y hy (zBij_symm hZ (heq ▸ hbij))
    · exact hlt
    · rcases (mSucc hZ).mp hgt with h | rfl
      · exact False.elim (zAsymm hZ hy h)
      · exact False.elim (zIrrefl hZ _ hy)
  exact inj_of_lt_card hZ hω hω₁ hω₂ hω₁.1 hsy hω₁
/-- Every countable sequence `f : ω →_E ω₁` has a strict upper bound `b ∈_E ω₁`. -/
lemma omega1_upper_bound (A : ZArith E hZ ω) {f : ℕ} (hf : IsFunction E f ω ω₁) :
    ∃ b, E b ω₁ ∧ ∀ n, E n ω → E (zApp hZ f n) b := by
  obtain ⟨fam, hfam⟩ := zImage hZ (a := ω) (t := fun n => zSucc hZ (zApp hZ f n))
    (DT.comp1 (defT_zSucc hZ) (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0)))
  let U := zUnion hZ fam
  have hU_sub : IsSubset E U ω₁ := by
    intro x hx
    obtain ⟨s, hsfam, hxs⟩ := (mem_zUnion hZ).mp hx
    obtain ⟨n, hn, rfl⟩ := (hfam s).mp hsfam
    rcases (mSucc hZ).mp hxs with h | rfl
    · exact hω₁.1.1.1 _ x (appM hZ hf hn) h
    · exact appM hZ hf hn
  have hU_ord : IsOrdinal E U := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxU hyx
      obtain ⟨s, hsfam, hxs⟩ := (mem_zUnion hZ).mp hxU
      obtain ⟨n, hn, rfl⟩ := (hfam s).mp hsfam
      have hord := ord_succ hZ (ord_mem_isOrd hZ hω₁.1.1 (appM hZ hf hn))
      exact (mem_zUnion hZ).mpr ⟨zSucc hZ (zApp hZ f n), hsfam, hord.1 x y hxs hyx⟩
    · intro x hxU; exact hω₁.1.1.2.1 x (hU_sub x hxU)
    · intro x y hxU hyU; exact hω₁.1.1.2.2 x y (hU_sub x hxU) (hU_sub y hyU)
  have hfam_cnt : IsCountable (E := E) ω fam := by
    let IsMinPre (s n : ℕ) : Prop :=
      E n ω ∧ zSucc hZ (zApp hZ f n) = s ∧ ∀ k, E k n → zSucc hZ (zApp hZ f k) ≠ s
    have hdef_mp : DS E 2 (fun v => IsMinPre (v 0) (v 1)) := by
      have h3 : DS E 2 (fun v => ∀ k, E k (v 1) → zSucc hZ (zApp hZ f k) ≠ v 0) :=
        (DS.forall ((DS.mem 0 2).imp
          (DT.eq (DT.comp1 (defT_zSucc hZ) (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0)))
            (DT.var 1)).not)).of_iff fun _ => by simp
      exact ((DT.mem (DT.var 1) (DT.const ω)).and
        ((DT.eq (DT.comp1 (defT_zSucc hZ) (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 1)))
          (DT.var 0)).and h3)).of_iff fun _ => Iff.rfl
    let mp := zSep hZ (zProd hZ fam ω) (fun p => ∃ s n, E s fam ∧ E n ω ∧ p = zOP hZ s n ∧ IsMinPre s n) (by
      have body : DS E 3 (fun v =>
          E (v 1) fam ∧ E (v 0) ω ∧ v 2 = zOP hZ (v 1) (v 0) ∧ IsMinPre (v 1) (v 0)) :=
        (DT.mem (DT.var 1) (DT.const fam)).and
          ((DT.mem (DT.var 0) (DT.const ω)).and
            ((DT.eq (DT.var 2) (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))).and
             (DS.comp2 hdef_mp (DT.var 1) (DT.var 0))))
      exact body.exists.exists.of_iff fun _ => by simp)
    refine ⟨mp, ⟨fun p hp => ?_, fun s hs => ?_⟩, fun s₁ s₂ n _ _ h1 h2 => ?_⟩
    · rcases ((mSep hZ).mp hp).2 with ⟨s, n, hs, hn, rfl, _⟩
      exact ⟨s, n, hs, hn, isOPair_zOPair hZ s n⟩
    · obtain ⟨n₀, hn₀, heq₀⟩ := (hfam s).mp hs
      obtain ⟨n, hnω, heqn, hmin⟩ := ord_min hZ hω.1
        (P := fun n => zSucc hZ (zApp hZ f n) = s)
        (DT.eq (DT.comp1 (defT_zSucc hZ) (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0)))
          (DT.const s)) ⟨n₀, hn₀, heq₀.symm⟩
      have hmp : IsMinPre s n := ⟨hnω, heqn, fun k hkn hkeq => by
        rcases hmin k (hω.1.1 n k hnω hkn) hkeq with rfl | hnk
        · exact zIrrefl hZ _ hkn
        · exact zAsymm hZ hkn hnk⟩
      refine ⟨n, ⟨hnω, (gvIff hZ).mpr ((mSep hZ).mpr
        ⟨(mProd hZ).mpr ⟨s, n, hs, hnω, rfl⟩, s, n, hs, hnω, rfl, hmp⟩)⟩, ?_⟩
      rintro n' ⟨hn'ω, hgv⟩
      rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨s', n'', _, _, heq, hmp'⟩
      obtain ⟨rfl, rfl⟩ := opInj hZ heq
      rcases hω.1.2.2 n' n hn'ω hnω with rfl | h12 | h21
      · rfl
      · exact False.elim (hmp.2.2 n' h12 hmp'.2.1)
      · exact False.elim (hmp'.2.2 n h21 hmp.2.1)
    · rcases ((mSep hZ).mp ((gvIff hZ).mp h1)).2 with ⟨_, _, _, _, heq1, _, hs1, _⟩
      obtain ⟨rfl, rfl⟩ := opInj hZ heq1
      rcases ((mSep hZ).mp ((gvIff hZ).mp h2)).2 with ⟨_, _, _, _, heq2, _, hs2, _⟩
      obtain ⟨rfl, rfl⟩ := opInj hZ heq2
      exact hs1.symm.trans hs2
  have hU_cnt : IsCountable (E := E) ω U :=
    countable_union hZ hω hω₁ hω₂ A hfam_cnt (fun s hs => by
      obtain ⟨n, hn, rfl⟩ := (hfam s).mp hs
      exact countable_succ_of_lt_omega1 hZ hω hω₁ hω₂ (appM hZ hf hn))
  have hU_lt : E U ω₁ := by
    rcases ord_mem_of_subset hZ hU_ord hω₁.1.1 hU_sub with heq | hlt
    · exact False.elim (not_inj_omega1_omega hZ hω hω₁ hω₂ (heq ▸ hU_cnt))
    · exact hlt
  refine ⟨U, hU_lt, fun n hn => (mem_zUnion hZ).mpr ⟨zSucc hZ (zApp hZ f n),
    (hfam _).mpr ⟨n, hn, rfl⟩, (mSucc hZ).mpr (Or.inr rfl)⟩⟩
/-- Every finite powerset `𝒫(n)` (`n ∈ ω`) is countable, hence `⋃_{n ∈ ω} 𝒫(n)` is countable. -/
lemma countable_fin_pow_union (A : ZArith E hZ ω) :
    IsCountable (E := E) ω (zUnion hZ (Classical.choose (zImage hZ (a := ω) (t := fun n => zPow hZ n) (defT_zPow hZ)))) := by
  let fam := Classical.choose (zImage hZ (a := ω) (t := fun n => zPow hZ n) (defT_zPow hZ))
  have hfam : ∀ s, E s fam ↔ ∃ n, E n ω ∧ s = zPow hZ n :=
    Classical.choose_spec (zImage hZ (a := ω) (t := fun n => zPow hZ n) (defT_zPow hZ))
  have hpow_cnt : ∀ n, E n ω → IsCountable (E := E) ω (zPow hZ n) := by
    have hP : DS E 1 (fun v => IsCountable (E := E) ω (zPow hZ (v 0))) :=
      DS.comp1 (def_IsCountable hZ (ω := ω)) (defT_zPow hZ)
    refine omega_ind hZ hω hP ?_ ?_
    · -- `𝒫(∅) = {∅}` is countable
      have hsub : IsSubset E (zPow hZ (zEmpty hZ)) (zSing hZ (zEmpty hZ)) := by
        intro s hs
        rw [mem_zSing hZ]
        exact zExt hZ fun x => ⟨fun hx => False.elim (not_mem_zEmpty hZ x ((mem_zPow hZ).mp hs x hx)),
          fun hx => False.elim (not_mem_zEmpty hZ x hx)⟩
      exact countable_subset hZ hω hω₁ hω₂ hsub (countable_sing hZ hω hω₁ hω₂ (zEmpty hZ))
    · intro n hn ih
      obtain ⟨img, himg⟩ := zImage hZ (a := zPow hZ n) (t := fun s => zBUnion hZ s (zSing hZ n))
        (DT.comp2 (defT_zBUnion hZ) (DT.var 0) (DT.const (zSing hZ n)))
      have himg_cnt : IsCountable (E := E) ω img := by
        obtain ⟨f, hf, happ⟩ := zMkFun hZ (a := img) (b := zPow hZ n)
          (t := fun t => zDiff hZ t (zSing hZ n))
          (DT.comp2 (defT_zDiff hZ) (DT.var 0) (DT.const (zSing hZ n)))
          (fun t ht => by
            obtain ⟨s, hs, rfl⟩ := (himg t).mp ht
            rw [mem_zPow hZ]; intro x hx
            rcases (mem_zDiff hZ).mp hx with ⟨hxu, hxn⟩
            rcases (mem_zBUnion hZ).mp hxu with hxs | hxs
            · exact (mem_zPow hZ).mp hs x hxs
            · exact False.elim (hxn hxs))
        refine zInj_comp hZ ⟨f, (injApp hZ).mpr ⟨hf, fun t₁ t₂ h1 h2 heq => ?_⟩⟩ ih
        rw [happ t₁ h1, happ t₂ h2] at heq
        obtain ⟨s₁, hs₁, rfl⟩ := (himg t₁).mp h1
        obtain ⟨s₂, hs₂, rfl⟩ := (himg t₂).mp h2
        have hs12 : s₁ = s₂ := zExt hZ fun x => by
          have hxn : x ≠ n → (E x (zDiff hZ (zBUnion hZ s₁ (zSing hZ n)) (zSing hZ n)) ↔ E x s₁) := fun hne => by
            simp [mem_zDiff hZ, mem_zBUnion hZ, mem_zSing hZ, hne]
          have hxn2 : x ≠ n → (E x (zDiff hZ (zBUnion hZ s₂ (zSing hZ n)) (zSing hZ n)) ↔ E x s₂) := fun hne => by
            simp [mem_zDiff hZ, mem_zBUnion hZ, mem_zSing hZ, hne]
          by_cases hx : x = n
          · subst hx
            exact ⟨fun h => False.elim (zIrrefl hZ x ((mem_zPow hZ).mp hs₁ x h)),
                   fun h => False.elim (zIrrefl hZ x ((mem_zPow hZ).mp hs₂ x h))⟩
          · rw [← hxn hx, ← hxn2 hx, heq]
        rw [hs12]
      have hsub : IsSubset E (zPow hZ (zSucc hZ n)) (zBUnion hZ (zPow hZ n) img) := by
        intro t ht
        by_cases hnt : E n t
        · refine (mem_zBUnion hZ).mpr (Or.inr ((himg t).mpr ⟨zDiff hZ t (zSing hZ n), ?_, ?_⟩))
          · rw [mem_zPow hZ]; intro x hx
            rcases (mem_zDiff hZ).mp hx with ⟨hxt, hxn⟩
            rcases (mSucc hZ).mp ((mem_zPow hZ).mp ht x hxt) with h | rfl
            · exact h
            · exact False.elim (hxn ((mem_zSing hZ).mpr rfl))
          · exact zExt hZ fun x => by
              simp only [mem_zBUnion hZ, mem_zDiff hZ, mem_zSing hZ]
              constructor
              · intro hxt; by_cases hx : x = n; exact Or.inr hx; exact Or.inl ⟨hxt, hx⟩
              · rintro (⟨hxt, _⟩ | rfl); exact hxt; exact hnt
        · refine (mem_zBUnion hZ).mpr (Or.inl ((mem_zPow hZ).mpr fun x hx => ?_))
          rcases (mSucc hZ).mp ((mem_zPow hZ).mp ht x hx) with h | rfl
          · exact h
          · exact False.elim (hnt hx)
      exact countable_subset hZ hω hω₁ hω₂ hsub (countable_bunion hZ hω hω₁ hω₂ A ih himg_cnt)
  have hfam_cnt : IsCountable (E := E) ω fam := by
    obtain ⟨f, hf, happ⟩ := zMkFun hZ (a := fam) (b := ω) (t := fun s => zUnion hZ s) (defT_zUnion hZ)
      (fun s hs => by
        obtain ⟨n, hn, rfl⟩ := (hfam s).mp hs
        have heq : zUnion hZ (zPow hZ n) = n := zExt hZ fun x => by
          simp only [mem_zUnion hZ, mem_zPow hZ]
          exact ⟨fun ⟨t, ht, hxt⟩ => ht x hxt, fun hxn => ⟨n, fun _ h => h, hxn⟩⟩
        rwa [heq])
    refine ⟨f, (injApp hZ).mpr ⟨hf, fun s₁ s₂ h1 h2 heq => ?_⟩⟩
    rw [happ s₁ h1, happ s₂ h2] at heq
    obtain ⟨n₁, _, rfl⟩ := (hfam s₁).mp h1
    obtain ⟨n₂, _, rfl⟩ := (hfam s₂).mp h2
    have hu : ∀ n, zUnion hZ (zPow hZ n) = n := fun n => zExt hZ fun x => by
      simp only [mem_zUnion hZ, mem_zPow hZ]
      exact ⟨fun ⟨t, ht, hxt⟩ => ht x hxt, fun hxn => ⟨n, fun _ h => h, hxn⟩⟩
    rw [hu n₁, hu n₂] at heq; rw [heq]
  exact countable_union hZ hω hω₁ hω₂ A hfam_cnt (fun s hs => by
    obtain ⟨n, hn, rfl⟩ := (hfam s).mp hs; exact hpow_cnt n hn)
/-- **`¬CH` Case (Sierpiński 1933 inside `E`)**: if `ω₂ ↪_E 𝒫(ω)`, then `¬ PairPartition E ω₂ ω₁`. -/
lemma nonCH_disproof (A : ZArith E hZ ω) (hnonCH : HasInjection (E := E) ω₂ (zPow hZ ω)) :
    ¬ PairPartition E ω₂ ω₁ := by
  intro hPart
  rcases hnonCH with ⟨e, he⟩
  let LexLt (a b : ℕ) : Prop :=
    ∃ n, E n ω ∧ ¬ E n a ∧ E n b ∧ ∀ k, E k n → (E k a ↔ E k b)
  have hdef_LexLt : DS E 2 (fun v => LexLt (v 0) (v 1)) := by
    have hagree : DS E 3 (fun v => ∀ k, E k (v 0) → (E k (v 1) ↔ E k (v 2))) :=
      (DS.forall ((DS.mem 0 1).imp ((DS.mem 0 2).iff (DS.mem 0 3)))).of_iff
        fun _ => by simp
    have body : DS E 3 (fun v =>
        E (v 0) ω ∧ ¬ E (v 0) (v 1) ∧ E (v 0) (v 2) ∧ ∀ k, E k (v 0) → (E k (v 1) ↔ E k (v 2))) :=
      (DT.mem (DT.var 0) (DT.const ω)).and
        ((DS.mem 0 1).not.and ((DS.mem 0 2).and hagree))
    exact body.exists.of_iff fun _ => by simp [LexLt]
  have lex_irrefl : ∀ a, ¬ LexLt a a := fun a ⟨n, _, hna, hna', _⟩ => hna hna'
  have lex_trans : ∀ {a b c}, LexLt a b → LexLt b c → LexLt a c := by
    rintro a b c ⟨n₁, hn₁, hna₁, hnb₁, hag₁⟩ ⟨n₂, hn₂, hnb₂, hnc₂, hag₂⟩
    rcases hω.1.2.2 n₁ n₂ hn₁ hn₂ with rfl | h12 | h21
    · exact False.elim (hnb₂ hnb₁)
    · refine ⟨n₁, hn₁, hna₁, (hag₂ n₁ h12).mp hnb₁, fun k hk =>
        (hag₁ k hk).trans (hag₂ k (hω.1.2.1 n₂ hn₂ n₁ k h12 hk))⟩
    · refine ⟨n₂, hn₂, fun h => hnb₂ ((hag₁ n₂ h21).mp h), hnc₂, fun k hk =>
        (hag₁ k (hω.1.2.1 n₁ hn₁ n₂ k h21 hk)).trans (hag₂ k hk)⟩
  have lex_trich : ∀ a b, E a (zPow hZ ω) → E b (zPow hZ ω) → a ≠ b → LexLt a b ∨ LexLt b a := by
    intro a b ha hb hne
    have hdiff : ∃ n, E n ω ∧ ¬ (E n a ↔ E n b) := by
      by_contra h; push Not at h
      apply hne; refine zExt hZ fun x => ⟨fun hxa => ?_, fun hxb => ?_⟩
      · exact (h x ((mem_zPow hZ).mp ha x hxa)).mp hxa
      · exact (h x ((mem_zPow hZ).mp hb x hxb)).mpr hxb
    obtain ⟨n, hnω, hndiff, hmin⟩ := ord_min hZ hω.1
      ((DT.mem (DT.var 0) (DT.const a)).iff
       (DT.mem (DT.var 0) (DT.const b))).not hdiff
    have hag : ∀ k, E k n → (E k a ↔ E k b) := fun k hkn => by
      by_contra hnd
      rcases hmin k (hω.1.1 n k hnω hkn) hnd with rfl | hnk
      · exact zIrrefl hZ _ hkn
      · exact zAsymm hZ hkn hnk
    by_cases hna : E n a
    · have hnb : ¬ E n b := fun hb' => hndiff ⟨fun _ => hb', fun _ => hna⟩
      exact Or.inr ⟨n, hnω, hnb, hna, fun k hk => (hag k hk).symm⟩
    · have hnb : E n b := by by_contra hb'; exact hndiff ⟨fun ha' => False.elim (hna ha'), fun h => False.elim (hb' h)⟩
      exact Or.inl ⟨n, hnω, hna, hnb, hag⟩
  let red := zSep hZ (zPow hZ ω₂)
    (fun p => ∃ x y, E x y ∧ E y ω₂ ∧ p = zPair hZ x y ∧ LexLt (zApp hZ e x) (zApp hZ e y)) (by
      have body : DS E 3 (fun v =>
          E (v 1) (v 0) ∧ E (v 0) ω₂ ∧ v 2 = zPair hZ (v 1) (v 0) ∧
          LexLt (zApp hZ e (v 1)) (zApp hZ e (v 0))) :=
        (DS.mem 1 0).and
          ((DT.mem (DT.var 0) (DT.const ω₂)).and
            ((DT.eq (DT.var 2) (DT.comp2 (defT_zPair hZ) (DT.var 1) (DT.var 0))).and
             (DS.comp2 hdef_LexLt
               (DT.comp2 (dTApp hZ) (DT.const e) (DT.var 1))
               (DT.comp2 (dTApp hZ) (DT.const e) (DT.var 0)))))
      exact body.exists.exists.of_iff fun _ => by simp)
  have hred : IsRedClass E ω₂ red := by
    intro p hp
    rcases ((mSep hZ).mp hp).2 with ⟨x, y, hxy, hyω₂, rfl, _⟩
    exact ⟨x, y, hω₂.1.1.1 y x hyω₂ hxy, hyω₂, fun h => zIrrefl hZ x (h ▸ hxy), fun _ => mem_zPair hZ⟩
  obtain ⟨H, hHsub, ⟨f, hf, hfsurj, hford⟩, color, hcolor⟩ := hPart red hred
  have isRed_lt : ∀ {x y}, E x y → E y ω₂ → (IsRed E red x y ↔ LexLt (zApp hZ e x) (zApp hZ e y)) := by
    intro x y hxy hyω₂
    constructor
    · rintro ⟨p, hp, hpair⟩
      have hpeq : p = zPair hZ x y := zExt hZ fun z => (hpair z).trans (mem_zPair hZ).symm
      rcases ((mSep hZ).mp hp).2 with ⟨x', y', hx'y', _, hpeq', hlex⟩
      have h1 : E x' (zPair hZ x y) := hpeq ▸ hpeq' ▸ (mem_zPair hZ).mpr (Or.inl rfl)
      have h2 : E y' (zPair hZ x y) := hpeq ▸ hpeq' ▸ (mem_zPair hZ).mpr (Or.inr rfl)
      rcases (mem_zPair hZ).mp h1 with h1x | h1y <;>
      rcases (mem_zPair hZ).mp h2 with h2x | h2y
      · exact False.elim (zIrrefl hZ _ (h1x ▸ h2x ▸ hx'y'))
      · rw [h1x, h2y] at hlex; exact hlex
      · exact False.elim (zAsymm hZ hxy (h1y ▸ h2x ▸ hx'y'))
      · exact False.elim (zIrrefl hZ _ (h1y ▸ h2y ▸ hx'y'))
    · intro hlex
      refine ⟨zPair hZ x y, (mSep hZ).mpr ⟨(mem_zPow hZ).mpr fun z hz => ?_, x, y, hxy, hyω₂, rfl, hlex⟩,
        fun _ => mem_zPair hZ⟩
      rcases (mem_zPair hZ).mp hz with hzx | hzy
      · exact hzx ▸ hω₂.1.1.1 y x hyω₂ hxy
      · exact hzy ▸ hyω₂
  have hg_mono : ∀ i j, E i ω₁ → E j ω₁ → E i j →
      (if color = true then LexLt (zApp hZ e (zApp hZ f i)) (zApp hZ e (zApp hZ f j))
       else LexLt (zApp hZ e (zApp hZ f j)) (zApp hZ e (zApp hZ f i))) := by
    intro i j hi hj hij
    have hfi : E (zApp hZ f i) H := appM hZ hf hi
    have hfj : E (zApp hZ f j) H := appM hZ hf hj
    have hlt : E (zApp hZ f i) (zApp hZ f j) :=
      (hford i j _ _ hi hj (graphValue_zApp hZ hf hi) (graphValue_zApp hZ hf hj)).mp hij
    have hne : zApp hZ f i ≠ zApp hZ f j := fun h => zIrrefl hZ _ (h ▸ hlt)
    have hcol := hcolor _ _ hfi hfj hne
    rw [isRed_lt hlt (hHsub _ hfj)] at hcol
    cases color
    · simp only [Bool.false_eq_true, iff_false, if_false] at hcol ⊢
      have hne_e : zApp hZ e (zApp hZ f i) ≠ zApp hZ e (zApp hZ f j) :=
        fun h => hne (((injApp hZ).mp he).2 _ _ (hHsub _ hfi) (hHsub _ hfj) h)
      exact (lex_trich _ _ (appM hZ he.1 (hHsub _ hfi)) (appM hZ he.1 (hHsub _ hfj)) hne_e).resolve_left hcol
    · simp only [if_true] at hcol ⊢; exact hcol.mpr trivial
  let fam := Classical.choose (zImage hZ (a := ω) (t := fun n => zPow hZ n) (defT_zPow hZ))
  have hfam : ∀ s, E s fam ↔ ∃ n, E n ω ∧ s = zPow hZ n :=
    Classical.choose_spec (zImage hZ (a := ω) (t := fun n => zPow hZ n) (defT_zPow hZ))
  let FinPow := zUnion hZ fam
  have hFinPow_cnt : IsCountable (E := E) ω FinPow := countable_fin_pow_union hZ hω hω₁ hω₂ A
  have hsucc_ω1 : ∀ i, E i ω₁ → E (zSucc hZ i) ω₁ := fun i hi => by
    have hcnt := countable_succ_of_lt_omega1 hZ hω hω₁ hω₂ hi
    rcases ord_trichotomy hZ (ord_succ hZ (ord_mem_isOrd hZ hω₁.1.1 hi)) hω₁.1.1 with heq | hlt | hgt
    · exact False.elim (not_inj_omega1_omega hZ hω hω₁ hω₂ (heq ▸ hcnt))
    · exact hlt
    · rcases (mSucc hZ).mp hgt with h | rfl
      · exact False.elim (zAsymm hZ hi h)
      · exact False.elim (zIrrefl hZ _ hi)
  let lowSet (i : ℕ) : ℕ := if color = true then zApp hZ e (zApp hZ f i) else zApp hZ e (zApp hZ f (zSucc hZ i))
  let highSet (i : ℕ) : ℕ := if color = true then zApp hZ e (zApp hZ f (zSucc hZ i)) else zApp hZ e (zApp hZ f i)
  have hdef_low : DT E 1 (fun v => lowSet (v 0)) := by
    cases color
    · exact DT.comp2 (dTApp hZ) (DT.const e)
        (DT.comp2 (dTApp hZ) (DT.const f) (DT.comp1 (defT_zSucc hZ) (DT.var 0)))
    · exact DT.comp2 (dTApp hZ) (DT.const e)
        (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0))
  have hdef_high : DT E 1 (fun v => highSet (v 0)) := by
    cases color
    · exact DT.comp2 (dTApp hZ) (DT.const e)
        (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0))
    · exact DT.comp2 (dTApp hZ) (DT.const e)
        (DT.comp2 (dTApp hZ) (DT.const f) (DT.comp1 (defT_zSucc hZ) (DT.var 0)))
  have h_lh : ∀ i, E i ω₁ → LexLt (lowSet i) (highSet i) := fun i hi => by
    have h := hg_mono i (zSucc hZ i) hi (hsucc_ω1 i hi) ((mSucc hZ).mpr (Or.inr rfl))
    cases color <;> simpa [lowSet, highSet] using h
  let IsWitness (i n : ℕ) : Prop :=
    E n ω ∧ ¬ E n (lowSet i) ∧ E n (highSet i) ∧ ∀ k, E k n → (E k (lowSet i) ↔ E k (highSet i))
  have hdef_IsWitness : DS E 2 (fun v => IsWitness (v 0) (v 1)) := by
    have hagree : DS E 2 (fun v => ∀ k, E k (v 1) → (E k (lowSet (v 0)) ↔ E k (highSet (v 0)))) :=
      (DS.forall ((DS.mem 0 2).imp
        ((DT.mem (DT.var 0) (DT.comp1 hdef_low (DT.var 1))).iff
         (DT.mem (DT.var 0) (DT.comp1 hdef_high (DT.var 1)))))).of_iff
        fun _ => by simp
    exact ((DT.mem (DT.var 1) (DT.const ω)).and
      ((DT.mem (DT.var 1) (DT.comp1 hdef_low (DT.var 0))).not.and
        ((DT.mem (DT.var 1) (DT.comp1 hdef_high (DT.var 0))).and hagree))).of_iff
      fun _ => Iff.rfl
  have wit_uniq : ∀ {i n₁ n₂}, IsWitness i n₁ → IsWitness i n₂ → n₁ = n₂ := by
    rintro i n₁ n₂ ⟨hn₁, hl₁, hh₁, hag₁⟩ ⟨hn₂, hl₂, hh₂, hag₂⟩
    rcases hω.1.2.2 n₁ n₂ hn₁ hn₂ with rfl | h12 | h21
    · rfl
    · exact False.elim (hl₁ ((hag₂ n₁ h12).mpr hh₁))
    · exact False.elim (hl₂ ((hag₁ n₂ h21).mpr hh₂))
  let mapSet := zSep hZ (zProd hZ ω₁ (zProd hZ ω FinPow))
    (fun q => ∃ i n, E i ω₁ ∧ IsWitness i n ∧ q = zOP hZ i (zOP hZ n (zInter hZ (lowSet i) n))) (by
      have body : DS E 3 (fun v =>
          E (v 1) ω₁ ∧ IsWitness (v 1) (v 0) ∧
          v 2 = zOP hZ (v 1) (zOP hZ (v 0) (zInter hZ (lowSet (v 1)) (v 0)))) :=
        (DT.mem (DT.var 1) (DT.const ω₁)).and
          ((DS.comp2 hdef_IsWitness (DT.var 1) (DT.var 0)).and
            (DT.eq (DT.var 2)
              (DT.comp2 (dTOP hZ) (DT.var 1)
                (DT.comp2 (dTOP hZ) (DT.var 0)
                  (DT.comp2 (defT_zInter hZ) (DT.comp1 hdef_low (DT.var 1)) (DT.var 0))))))
      exact body.exists.exists.of_iff fun _ => by simp)
  have hmap_inj : IsInjection (E := E) mapSet ω₁ (zProd hZ ω FinPow) := by
    have hfun : IsFunction E mapSet ω₁ (zProd hZ ω FinPow) := by
      refine ⟨fun q hq => ?_, fun i hi => ?_⟩
      · rcases ((mSep hZ).mp hq).2 with ⟨i, n, hi, hw, rfl⟩
        have hs : E (zInter hZ (lowSet i) n) FinPow :=
          (mem_zUnion hZ).mpr ⟨zPow hZ n, (hfam _).mpr ⟨n, hw.1, rfl⟩,
            (mem_zPow hZ).mpr fun x hx => ((mem_zInter hZ).mp hx).2⟩
        exact ⟨i, _, hi, (mProd hZ).mpr ⟨n, _, hw.1, hs, rfl⟩, isOPair_zOPair hZ _ _⟩
      · obtain ⟨n, hw⟩ := h_lh i hi
        have hs : E (zInter hZ (lowSet i) n) FinPow :=
          (mem_zUnion hZ).mpr ⟨zPow hZ n, (hfam _).mpr ⟨n, hw.1, rfl⟩,
            (mem_zPow hZ).mpr fun x hx => ((mem_zInter hZ).mp hx).2⟩
        have hp : E (zOP hZ n (zInter hZ (lowSet i) n)) (zProd hZ ω FinPow) :=
          (mProd hZ).mpr ⟨n, _, hw.1, hs, rfl⟩
        refine ⟨_, ⟨hp, (gvIff hZ).mpr ((mSep hZ).mpr
          ⟨(mProd hZ).mpr ⟨i, _, hi, hp, rfl⟩, i, n, hi, hw, rfl⟩)⟩, ?_⟩
        rintro p' ⟨_, hgv⟩
        rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨i', n', _, hw', heq⟩
        obtain ⟨rfl, rfl⟩ := opInj hZ heq
        rw [wit_uniq hw' hw]
    refine ⟨hfun, fun i j p hi hj h1 h2 => ?_⟩
    rcases ((mSep hZ).mp ((gvIff hZ).mp h1)).2 with ⟨_, n₁, _, hw₁, heq₁⟩
    obtain ⟨rfl, rfl⟩ := opInj hZ heq₁
    rcases ((mSep hZ).mp ((gvIff hZ).mp h2)).2 with ⟨_, n₂, _, hw₂, heq₂⟩
    obtain ⟨rfl, hp_eq⟩ := opInj hZ heq₂
    obtain ⟨hn_eq, hint_eq⟩ := opInj hZ hp_eq
    subst hn_eq
    have hcontra : ∀ {a b}, E a ω₁ → E b ω₁ → E a b →
        IsWitness a n₁ → IsWitness b n₁ →
        zInter hZ (lowSet a) n₁ = zInter hZ (lowSet b) n₁ → False := by
      intro a b ha hb hab hwa hwb heq_int
      have hsucc_le : zSucc hZ a = b ∨ E (zSucc hZ a) b := by
        rcases hω₁.1.1.2.2 (zSucc hZ a) b (hsucc_ω1 a ha) hb with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rcases (mSucc hZ).mp h with hba | rfl
          · exact False.elim (zAsymm hZ hab hba)
          · exact False.elim (zIrrefl hZ b hab)
      have hcomp : ∀ u v, E u (zPow hZ ω) → E v (zPow hZ ω) → (u = v ∨ LexLt u v) →
          E n₁ u → ¬ E n₁ v → (∀ k, E k n₁ → (E k u ↔ E k v)) → False := by
        intro u v _ _ huv hnu hnv hag
        rcases huv with rfl | ⟨m, hmω, hmu, hmv, hagm⟩
        · exact hnv hnu
        · rcases hω.1.2.2 m n₁ hmω hwa.1 with rfl | hmn | hnm
          · exact hmu hnu
          · exact hmu ((hag m hmn).mpr hmv)
          · exact hnv ((hagm n₁ hnm).mp hnu)
      have hag_ab : ∀ k, E k n₁ → (E k (lowSet a) ↔ E k (lowSet b)) := fun k hk => by
        have h1 : E k (zInter hZ (lowSet a) n₁) ↔ E k (zInter hZ (lowSet b) n₁) := by rw [heq_int]
        simp only [mem_zInter hZ, hk, and_true] at h1
        exact h1
      cases color
      · -- `color = false`: `lowSet x = g(succ x)`, `highSet x = g(x)`, `g` is strictly decreasing:
        have hge : highSet b = lowSet a ∨ LexLt (highSet b) (lowSet a) := by
          rcases hsucc_le with heq | hlt
          · exact Or.inl (by simp [lowSet, highSet, heq])
          · right; simpa [lowSet, highSet] using hg_mono (zSucc hZ a) b (hsucc_ω1 a ha) hb hlt
        exact hcomp (highSet b) (lowSet a)
          (appM hZ he.1 (hHsub _ (appM hZ hf hb)))
          (appM hZ he.1 (hHsub _ (appM hZ hf (hsucc_ω1 a ha))))
          hge hwb.2.2.1 hwa.2.1
          (fun k hk => (hwb.2.2.2 k hk).symm.trans (hag_ab k hk).symm)
      · -- `color = true`: `lowSet x = g(x)`, `highSet x = g(succ x)`, `g` is strictly increasing:
        have hle : highSet a = lowSet b ∨ LexLt (highSet a) (lowSet b) := by
          rcases hsucc_le with heq | hlt
          · exact Or.inl (by simp [lowSet, highSet, heq])
          · right; simpa [lowSet, highSet] using hg_mono (zSucc hZ a) b (hsucc_ω1 a ha) hb hlt
        exact hcomp (highSet a) (lowSet b)
          (appM hZ he.1 (hHsub _ (appM hZ hf (hsucc_ω1 a ha))))
          (appM hZ he.1 (hHsub _ (appM hZ hf hb)))
          hle hwa.2.2.1 hwb.2.1
          (fun k hk => (hwa.2.2.2 k hk).symm.trans (hag_ab k hk))
    rcases hω₁.1.1.2.2 i j hi hj with rfl | hij | hji
    · rfl
    · exact False.elim (hcontra hi hj hij hw₁ hw₂ hint_eq)
    · exact False.elim (hcontra hj hi hji hw₂ hw₁ hint_eq.symm)
  exact not_inj_omega1_omega hZ hω hω₁ hω₂
    (zInj_comp hZ ⟨mapSet, hmap_inj⟩
      (countable_prod hZ hω hω₁ hω₂ A (zInj_of_subset hZ (fun _ h => h)) hFinPow_cnt))
end Layer4B
section Layer5A
variable {E : Membership} (hZ : ModelsZFC E)
variable {ω ω₁ ω₂ : ℕ} (hω : IsOmega E ω) (hω₁ : IsNextCardinal E ω ω₁)
  (hω₂ : IsNextCardinal E ω₁ ω₂)
include hZ hω hω₁ hω₂
/-- Every subset `R` of an ordinal `α` bijects with some ordinal `b ≤ α`. -/
lemma ord_sub_bij {α R : ℕ} (hα : IsOrdinal E α) (hR : IsSubset E R α) :
    ∃ b, (b = α ∨ E b α) ∧ HasBijection E b R := by
  let Above (prev r : ℕ) : Prop :=
    E r R ∧ ∀ p k y, E p prev → p = zOP hZ k y → E y r
  have hdef_Above : DS E 2 (fun v => Above (v 0) (v 1)) := by
    have h1 : DS E 2 (fun v => E (v 1) R) := DT.mem (DT.var 1) (DT.const R)
    have body : DS E 5 (fun v =>
        (E (v 2) (v 3) ∧ v 2 = zOP hZ (v 1) (v 0)) → E (v 0) (v 4)) :=
      ((DS.mem 2 3).and
        (DT.eq (DT.var 2)
          (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))).imp
        (DS.mem 0 4)
    exact (h1.and body.forall.forall.forall).of_iff fun _ => by simp [Above, and_imp]
  let IsMinAbove (prev m : ℕ) : Prop :=
    Above prev m ∧ ∀ r, Above prev r → m = r ∨ E m r
  have hdef_IsMinAbove : DS E 2 (fun v => IsMinAbove (v 0) (v 1)) := by
    have h2 : DS E 2 (fun v => ∀ r, Above (v 0) r → v 1 = r ∨ E (v 1) r) :=
      DS.forall ((DS.comp2 hdef_Above (DT.var 1) (DT.var 0)).imp
        ((DS.eq 2 0).or (DS.mem 2 0)))
    exact (hdef_Above.and h2).of_iff fun _ => by simp [IsMinAbove]
  let step (_ prev : ℕ) : ℕ :=
    if h : ∃ m, IsMinAbove prev m then Classical.choose h else α
  have hdef_step : DT E 2 (fun v => step (v 0) (v 1)) := by
    have hex : DS E 1 (fun v => ∃ m, IsMinAbove (v 0) m) :=
      (DS.comp2 hdef_IsMinAbove (DT.var 1) (DT.var 0)).exists.of_iff fun _ => by simp
    have hcond : DS E 3 (fun v =>
        IsMinAbove (v 2) (v 0) ∨ (¬ (∃ m, IsMinAbove (v 2) m) ∧ v 0 = α)) :=
      (DS.comp2 hdef_IsMinAbove (DT.var 2) (DT.var 0)).or
        ((DS.reindex ![2] hex).not.and (DT.eq (DT.var 0) (DT.const α)))
    refine hcond.of_iff fun v => ?_
    by_cases h : ∃ m, IsMinAbove (v 2) m
    · have huniq : ∀ m₁ m₂, IsMinAbove (v 2) m₁ → IsMinAbove (v 2) m₂ → m₁ = m₂ := by
        intro m₁ m₂ hm₁ hm₂
        rcases hm₁.2 m₂ hm₂.1 with rfl | h12; · rfl
        rcases hm₂.2 m₁ hm₁.1 with rfl | h21; · rfl
        exact False.elim (zAsymm hZ h12 h21)
      simp only [h, not_true_eq_false, false_and, or_false, step, dif_pos h, fin_comp_succ_one]
      exact ⟨fun hv => huniq _ _ hv (Classical.choose_spec h), fun heq => by rw [heq]; exact Classical.choose_spec h⟩
    · have hnot : ¬ IsMinAbove (v 2) (v 0) := fun hm => h ⟨v 0, hm⟩
      simp only [h, hnot, false_or, not_false_eq_true, true_and, step, dif_neg h, fin_comp_succ_one]
  obtain ⟨F, _, hF, hFrec⟩ := ord_rec hZ hα hdef_step
  have hStep_prop : ∀ t, E t α → zApp hZ F t ≠ α →
      IsMinAbove (zRestrict hZ F t) (zApp hZ F t) := by
    intro t ht hne
    have hrec := hFrec t ht
    by_cases h : ∃ m, IsMinAbove (zRestrict hZ F t) m
    · simp only [step, dif_pos h] at hrec; rw [hrec]; exact Classical.choose_spec h
    · simp only [step, dif_neg h] at hrec; exact False.elim (hne hrec)
  have hStrict : ∀ t, E t α → zApp hZ F t ≠ α →
      ∀ s, E s t → E (zApp hZ F s) (zApp hZ F t) := by
    intro t ht hne s hst
    have hmin := hStep_prop t ht hne
    have hsα := hα.1 t s ht hst
    have hp : E (zOP hZ s (zApp hZ F s)) (zRestrict hZ F t) :=
      (mem_zRestrict hZ).mpr ⟨(gvIff hZ).mp (graphValue_zApp hZ hF hsα),
        s, zApp hZ F s, hst, rfl⟩
    exact hmin.1.2 _ s (zApp hZ F s) hp rfl
  by_cases hhit : ∃ t, E t α ∧ zApp hZ F t = α
  · obtain ⟨b, hbα, hFb, hminb⟩ := ord_min hZ hα (P := fun t => zApp hZ F t = α)
      (DT.eq (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0)) (DT.const α))
      hhit
    have hne_lt : ∀ t, E t b → zApp hZ F t ≠ α := fun t htb h => by
      rcases hminb t (hα.1 b t hbα htb) h with rfl | hbt
      · exact zIrrefl hZ _ htb
      · exact zAsymm hZ htb hbt
    have hFtR : ∀ t, E t b → E (zApp hZ F t) R := fun t htb =>
      (hStep_prop t (hα.1 b t hbα htb) (hne_lt t htb)).1.1
    have hsurj : ∀ y, E y R → ∃ t, E t b ∧ zApp hZ F t = y := by
      intro y hyR
      have hyα := hR y hyR
      by_cases hex : ∃ t, E t b ∧ (y = zApp hZ F t ∨ E y (zApp hZ F t))
      · obtain ⟨t, htb, hyt, hmint⟩ := ord_min hZ (ord_mem_isOrd hZ hα hbα)
          (P := fun t => y = zApp hZ F t ∨ E y (zApp hZ F t))
          ((DT.eq (DT.const y) (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))).or
           (DT.mem (DT.const y) (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))))
          hex
        refine ⟨t, htb, ?_⟩
        rcases hyt with rfl | hlt; · rfl
        have hyAb : Above (zRestrict hZ F t) y := by
          refine ⟨hyR, fun p k z hp hpeq => ?_⟩
          rcases (mem_zRestrict hZ).mp hp with ⟨hpF, x, z', hx, hpx⟩
          obtain ⟨h_kx, h_zz'⟩ := opInj hZ (hpeq.symm.trans hpx)
          subst h_kx; subst h_zz'; rw [hpeq] at hpF
          have hkb := (ord_mem_isOrd hZ hα hbα).1 t k htb hx
          have hz : z = zApp hZ F k := (zApp_eq hZ hF (hα.1 b k hbα hkb) ((gvIff hZ).mpr hpF)).symm
          rw [hz]
          rcases hα.2.2 (zApp hZ F k) y (hR _ (hFtR k hkb)) hyα with h | h | h
          · exfalso; rcases hmint k hkb (Or.inl h.symm) with htk | htk
            · exact zIrrefl hZ _ (htk ▸ hx)
            · exact zAsymm hZ hx htk
          · exact h
          · exfalso; rcases hmint k hkb (Or.inr h) with htk | htk
            · exact zIrrefl hZ _ (htk ▸ hx)
            · exact zAsymm hZ hx htk
        rcases (hStep_prop t (hα.1 b t hbα htb) (hne_lt t htb)).2 y hyAb with heq | hgt
        · exact heq
        · exact False.elim (zAsymm hZ hlt hgt)
      · exfalso
        push Not at hex
        have hyAb : Above (zRestrict hZ F b) y := by
          refine ⟨hyR, fun p k z hp hpeq => ?_⟩
          rcases (mem_zRestrict hZ).mp hp with ⟨hpF, x, z', hx, hpx⟩
          obtain ⟨h_kx, h_zz'⟩ := opInj hZ (hpeq.symm.trans hpx)
          subst h_kx; subst h_zz'; rw [hpeq] at hpF
          have hz : z = zApp hZ F k := (zApp_eq hZ hF (hα.1 b k hbα hx) ((gvIff hZ).mpr hpF)).symm
          rw [hz]
          rcases hα.2.2 (zApp hZ F k) y (hR _ (hFtR k hx)) hyα with h | h | h
          · exact False.elim ((hex k hx).1 h.symm)
          · exact h
          · exact False.elim ((hex k hx).2 h)
        obtain ⟨m, _, hAm, hminm⟩ := ord_min hZ hα (P := fun r => Above (zRestrict hZ F b) r)
          (DS.comp2 hdef_Above (DT.const (zRestrict hZ F b)) (DT.var 0))
          ⟨y, hyα, hyAb⟩
        have hrec := hFrec b hbα
        rw [hFb] at hrec
        have hExM : ∃ m', IsMinAbove (zRestrict hZ F b) m' :=
          ⟨m, hAm, fun r hAr => hminm r (hR r hAr.1) hAr⟩
        simp only [step, dif_pos hExM] at hrec
        exact zIrrefl hZ α (hrec ▸ hR _ (Classical.choose_spec hExM).1.1)
    obtain ⟨g, hg, happ⟩ := zMkFun hZ (a := b) (b := R) (t := fun t => zApp hZ F t)
      (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0)) hFtR
    refine ⟨b, Or.inr hbα, (hasBij_iff_inj_surj hZ).mpr ⟨g, (injApp hZ).mpr ⟨hg, fun t₁ t₂ h1 h2 heq => ?_⟩,
      fun y hy => by obtain ⟨t, ht, hFt⟩ := hsurj y hy; exact ⟨t, ht, (happ t ht).trans hFt⟩⟩⟩
    rw [happ t₁ h1, happ t₂ h2] at heq
    rcases hα.2.2 t₁ t₂ (hα.1 b t₁ hbα h1) (hα.1 b t₂ hbα h2) with rfl | h12 | h21
    · rfl
    · exact False.elim (zIrrefl hZ _ (heq ▸ hStrict t₂ (hα.1 b t₂ hbα h2) (hne_lt t₂ h2) t₁ h12))
    · exact False.elim (zIrrefl hZ _ (heq.symm ▸ hStrict t₁ (hα.1 b t₁ hbα h1) (hne_lt t₁ h1) t₂ h21))
  · push Not at hhit
    have hle : ∀ t, E t α → t = zApp hZ F t ∨ E t (zApp hZ F t) := by
      have hP : DS E 1 (fun v => v 0 = zApp hZ F (v 0) ∨ E (v 0) (zApp hZ F (v 0))) :=
        (DT.eq (DT.var 0) (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))).or
        (DT.mem (DT.var 0) (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0)))
      refine ord_ind hZ hα hP fun t ht ih => ?_
      have hFtα := hR _ (hStep_prop t ht (hhit t ht)).1.1
      rcases hα.2.2 t (zApp hZ F t) ht hFtα with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have hlt := hStrict t ht (hhit t ht) (zApp hZ F t) h
        rcases ih (zApp hZ F t) h with heq | hgt
        · exact zIrrefl hZ _ (heq.symm ▸ hlt)
        · exact zAsymm hZ hlt hgt
    obtain ⟨g, hg, happ⟩ := zMkFun hZ (a := α) (b := R) (t := fun t => zApp hZ F t)
      (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))
      (fun t ht => (hStep_prop t ht (hhit t ht)).1.1)
    refine ⟨α, Or.inl rfl, (hasBij_iff_inj_surj hZ).mpr ⟨g, (injApp hZ).mpr ⟨hg, fun t₁ t₂ h1 h2 heq => ?_⟩, fun y hy => ?_⟩⟩
    · rw [happ t₁ h1, happ t₂ h2] at heq
      rcases hα.2.2 t₁ t₂ h1 h2 with rfl | h12 | h21
      · rfl
      · exact False.elim (zIrrefl hZ _ (heq ▸ hStrict t₂ h2 (hhit t₂ h2) t₁ h12))
      · exact False.elim (zIrrefl hZ _ (heq.symm ▸ hStrict t₁ h1 (hhit t₁ h1) t₂ h21))
    · have hyα := hR y hy
      obtain ⟨t, htα, hyt, hmint⟩ := ord_min hZ hα
        (P := fun t => y = zApp hZ F t ∨ E y (zApp hZ F t))
        ((DT.eq (DT.const y) (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))).or
         (DT.mem (DT.const y) (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))))
        ⟨y, hyα, hle y hyα⟩
      refine ⟨t, htα, (happ t htα).trans ?_⟩
      rcases hyt with rfl | hlt; · rfl
      have hyAb : Above (zRestrict hZ F t) y := by
        refine ⟨hy, fun p k z hp hpeq => ?_⟩
        rcases (mem_zRestrict hZ).mp hp with ⟨hpF, x, z', hx, hpx⟩
        obtain ⟨h_kx, h_zz'⟩ := opInj hZ (hpeq.symm.trans hpx)
        subst h_kx; subst h_zz'; rw [hpeq] at hpF
        have hkα := hα.1 t k htα hx
        have hz : z = zApp hZ F k := (zApp_eq hZ hF hkα ((gvIff hZ).mpr hpF)).symm
        rw [hz]
        rcases hα.2.2 (zApp hZ F k) y (hR _ (hStep_prop k hkα (hhit k hkα)).1.1) hyα with h | h | h
        · exfalso; rcases hmint k hkα (Or.inl h.symm) with htk | htk
          · exact zIrrefl hZ _ (htk ▸ hx)
          · exact zAsymm hZ hx htk
        · exact h
        · exfalso; rcases hmint k hkα (Or.inr h) with htk | htk
          · exact zIrrefl hZ _ (htk ▸ hx)
          · exact zAsymm hZ hx htk
      rcases (hStep_prop t htα (hhit t htα)).2 y hyAb with heq | hgt
      · exact heq
      · exact False.elim (zAsymm hZ hlt hgt)
lemma not_inj_omega2_omega1 : ¬ HasInjection (E := E) ω₂ ω₁ := by
  rintro ⟨f, hf⟩
  have hbij1 := zBij_range_of_inj hZ hf
  have hsub : IsSubset E (zRange hZ f ω₂ ω₁) ω₁ := fun y hy => ((mSep hZ).mp hy).1
  obtain ⟨b, hb, hbij2⟩ := ord_sub_bij hZ hω hω₁ hω₂ hω₁.1.1 hsub
  have hb_lt : E b ω₂ := by
    rcases hb with rfl | hlt
    · exact hω₂.2.1
    · exact hω₂.1.1.1 ω₁ b hω₂.2.1 hlt
  exact hω₂.1.2 b hb_lt (zBij_trans hZ hbij2 (zBij_symm hZ hbij1))
/-- Under `CH`, `𝒫(ω) × 𝒫(ω)` and `ω → 𝒫(ω)` both inject into `𝒫(ω)`, hence `ω₁ × ω₁ ↪ ω₁` and `(ω → ω₁) ↪ ω₁`. -/
lemma ch_seqs_omega1 (A : ZArith E hZ ω) (hCH : HasBijection E (zPow hZ ω) ω₁) :
    HasInjection (E := E) (zFunSpace hZ ω ω₁) ω₁ := by
  obtain ⟨pfn, hpfn⟩ := exists_zPairNat hZ hω A
  obtain ⟨eb, heb, hsb⟩ := (hasBij_iff_inj_surj hZ).mp (zBij_symm hZ hCH)
  let encode (g : ℕ) : ℕ :=
    zSep hZ ω (fun m => ∃ n k, E n ω ∧ E k (zApp hZ eb (zApp hZ g n)) ∧ m = zApp hZ pfn (zOP hZ n k)) (by
      have body : DS E 3 (fun v =>
          E (v 1) ω ∧ E (v 0) (zApp hZ eb (zApp hZ g (v 1))) ∧
          v 2 = zApp hZ pfn (zOP hZ (v 1) (v 0))) :=
        (DT.mem (DT.var 1) (DT.const ω)).and
          ((DT.mem (DT.var 0)
            (DT.comp2 (dTApp hZ) (DT.const eb)
              (DT.comp2 (dTApp hZ) (DT.const g) (DT.var 1)))).and
           (DT.eq (DT.var 2)
            (DT.comp2 (dTApp hZ) (DT.const pfn)
              (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))))
      exact body.exists.exists.of_iff fun _ => by simp)
  have hdef_enc : DT E 1 (fun v => encode (v 0)) := by
    refine DT.of_mem_iff hZ ?_
    have body : DS E 4 (fun v =>
        E (v 1) ω ∧ E (v 0) (zApp hZ eb (zApp hZ (v 3) (v 1))) ∧
        v 2 = zApp hZ pfn (zOP hZ (v 1) (v 0))) :=
      (DT.mem (DT.var 1) (DT.const ω)).and
        ((DT.mem (DT.var 0)
          (DT.comp2 (dTApp hZ) (DT.const eb)
            (DT.comp2 (dTApp hZ) (DT.var 3) (DT.var 1)))).and
         (DT.eq (DT.var 2)
          (DT.comp2 (dTApp hZ) (DT.const pfn)
            (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))))
    exact ((DT.mem (DT.var 0) (DT.const ω)).and body.exists.exists).of_iff fun _ => by
      simp [encode, mSep hZ]
  obtain ⟨F, hF, happ⟩ := zMkFun hZ (a := zFunSpace hZ ω ω₁) (b := zPow hZ ω)
    (t := encode) hdef_enc (fun g _ => (mem_zPow hZ).mpr fun m hm => ((mSep hZ).mp hm).1)
  have hFinj : IsInjection (E := E) F (zFunSpace hZ ω ω₁) (zPow hZ ω) := by
    refine (injApp hZ).mpr ⟨hF, fun g₁ g₂ h1 h2 heq => ?_⟩
    rw [happ g₁ h1, happ g₂ h2] at heq
    have hg₁ := (mem_zFunSpace hZ).mp h1
    have hg₂ := (mem_zFunSpace hZ).mp h2
    have hpt : ∀ n, E n ω → zApp hZ g₁ n = zApp hZ g₂ n := fun n hn => by
      have heb_eq : zApp hZ eb (zApp hZ g₁ n) = zApp hZ eb (zApp hZ g₂ n) := by
        refine zExt hZ fun k => ?_
        constructor
        · intro hk1
          have hkω : E k ω := (mem_zPow hZ).mp (appM hZ heb.1 (appM hZ hg₁ hn)) k hk1
          have hm : E (zApp hZ pfn (zOP hZ n k)) (encode g₁) :=
            (mSep hZ).mpr ⟨appM hZ hpfn.1 ((mProd hZ).mpr ⟨n, k, hn, hkω, rfl⟩), n, k, hn, hk1, rfl⟩
          rw [heq] at hm
          rcases ((mSep hZ).mp hm).2 with ⟨n', k', hn', hk2, hp_eq⟩
          have hk'ω : E k' ω := (mem_zPow hZ).mp (appM hZ heb.1 (appM hZ hg₂ hn')) k' hk2
          have hop := ((injApp hZ).mp hpfn).2 _ _
            ((mProd hZ).mpr ⟨n, k, hn, hkω, rfl⟩) ((mProd hZ).mpr ⟨n', k', hn', hk'ω, rfl⟩) hp_eq
          obtain ⟨rfl, rfl⟩ := opInj hZ hop
          exact hk2
        · intro hk2
          have hkω : E k ω := (mem_zPow hZ).mp (appM hZ heb.1 (appM hZ hg₂ hn)) k hk2
          have hm : E (zApp hZ pfn (zOP hZ n k)) (encode g₂) :=
            (mSep hZ).mpr ⟨appM hZ hpfn.1 ((mProd hZ).mpr ⟨n, k, hn, hkω, rfl⟩), n, k, hn, hk2, rfl⟩
          rw [← heq] at hm
          rcases ((mSep hZ).mp hm).2 with ⟨n', k', hn', hk1, hp_eq⟩
          have hk'ω : E k' ω := (mem_zPow hZ).mp (appM hZ heb.1 (appM hZ hg₁ hn')) k' hk1
          have hop := ((injApp hZ).mp hpfn).2 _ _
            ((mProd hZ).mpr ⟨n, k, hn, hkω, rfl⟩) ((mProd hZ).mpr ⟨n', k', hn', hk'ω, rfl⟩) hp_eq
          obtain ⟨rfl, rfl⟩ := opInj hZ hop
          exact hk1
      exact ((injApp hZ).mp heb).2 _ _ (appM hZ hg₁ hn) (appM hZ hg₂ hn) heb_eq
    refine zExt hZ fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨n, y, hn, _, hop⟩ := hg₁.1 p hp
      rw [zOPair_unique hZ hop] at hp ⊢
      have hy := zApp_eq hZ hg₁ hn ((gvIff hZ).mpr hp)
      rw [← hy, hpt n hn]; exact (gvIff hZ).mp (graphValue_zApp hZ hg₂ hn)
    · obtain ⟨n, y, hn, _, hop⟩ := hg₂.1 p hp
      rw [zOPair_unique hZ hop] at hp ⊢
      have hy := zApp_eq hZ hg₂ hn ((gvIff hZ).mpr hp)
      rw [← hy, ← hpt n hn]; exact (gvIff hZ).mp (graphValue_zApp hZ hg₁ hn)
  exact zInj_comp hZ ⟨F, hFinj⟩ (zInj_of_bij hZ hCH)
lemma ch_prod_omega1 (A : ZArith E hZ ω) (hCH : HasBijection E (zPow hZ ω) ω₁) :
    HasInjection (E := E) (zProd hZ ω₁ ω₁) ω₁ := by
  let z0 := zEmpty hZ
  let toSeq (p : ℕ) : ℕ :=
    zSep hZ (zProd hZ ω ω₁) (fun q => ∃ n a b, E n ω ∧ E a ω₁ ∧ E b ω₁ ∧
      p = zOP hZ a b ∧ q = zOP hZ n (if n = z0 then a else b)) (by
        have body : DS E 4 (fun v =>
            E (v 2) ω ∧ E (v 1) ω₁ ∧ E (v 0) ω₁ ∧
            p = zOP hZ (v 1) (v 0) ∧ v 3 = zOP hZ (v 2) (if v 2 = z0 then v 1 else v 0)) :=
          (DT.mem (DT.var 2) (DT.const ω)).and
            ((DT.mem (DT.var 1) (DT.const ω₁)).and
              ((DT.mem (DT.var 0) (DT.const ω₁)).and
                ((DT.eq (DT.const p) (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))).and
                 (DT.eq (DT.var 3) (DT.comp2 (dTOP hZ) (DT.var 2)
                   (DT.ite (DT.eq (DT.var 2) (DT.const z0)) (DT.var 1) (DT.var 0)))))))
        exact body.exists.exists.exists.of_iff fun _ => by simp)
  have hdef_ts : DT E 1 (fun v => toSeq (v 0)) := by
    refine DT.of_mem_iff hZ ?_
    have body : DS E 5 (fun v =>
        E (v 2) ω ∧ E (v 1) ω₁ ∧ E (v 0) ω₁ ∧
        v 4 = zOP hZ (v 1) (v 0) ∧ v 3 = zOP hZ (v 2) (if v 2 = z0 then v 1 else v 0)) :=
      (DT.mem (DT.var 2) (DT.const ω)).and
        ((DT.mem (DT.var 1) (DT.const ω₁)).and
          ((DT.mem (DT.var 0) (DT.const ω₁)).and
            ((DT.eq (DT.var 4) (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))).and
             (DT.eq (DT.var 3) (DT.comp2 (dTOP hZ) (DT.var 2)
               (DT.ite (DT.eq (DT.var 2) (DT.const z0)) (DT.var 1) (DT.var 0)))))))
    exact ((DT.mem (DT.var 0) (DT.const (zProd hZ ω ω₁))).and body.exists.exists.exists).of_iff
      fun _ => by simp [toSeq, mSep hZ]
  have hts_fun : ∀ a b, E a ω₁ → E b ω₁ →
      IsFunction E (toSeq (zOP hZ a b)) ω ω₁ ∧
      zApp hZ (toSeq (zOP hZ a b)) z0 = a ∧
      zApp hZ (toSeq (zOP hZ a b)) (zSucc hZ z0) = b := by
    intro a b ha hb
    have hf : IsFunction E (toSeq (zOP hZ a b)) ω ω₁ := by
      refine ⟨fun q hq => ?_, fun n hn => ?_⟩
      · rcases ((mSep hZ).mp hq).2 with ⟨n, a', b', hn, ha', hb', heq, rfl⟩
        obtain ⟨rfl, rfl⟩ := opInj hZ heq
        exact ⟨n, if n = z0 then a else b, hn, by by_cases h : n = z0 <;> simp [h, ha, hb], isOPair_zOPair hZ _ _⟩
      · refine ⟨if n = z0 then a else b, ⟨by by_cases h : n = z0 <;> simp [h, ha, hb],
          (gvIff hZ).mpr ((mSep hZ).mpr
            ⟨(mProd hZ).mpr ⟨n, _, hn, by by_cases h : n = z0 <;> simp [h, ha, hb], rfl⟩,
             n, a, b, hn, ha, hb, rfl, rfl⟩)⟩, ?_⟩
        rintro y ⟨_, hgv⟩
        rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨n', a', b', _, _, _, heq1, heq2⟩
        obtain ⟨rfl, rfl⟩ := opInj hZ heq1
        obtain ⟨rfl, rfl⟩ := opInj hZ heq2
        rfl
    have h0 : zApp hZ (toSeq (zOP hZ a b)) z0 = a :=
      zApp_eq hZ hf (zEmpty_mem_omega hZ hω) ((gvIff hZ).mpr ((mSep hZ).mpr
        ⟨(mProd hZ).mpr ⟨z0, a, zEmpty_mem_omega hZ hω, ha, rfl⟩,
         z0, a, b, zEmpty_mem_omega hZ hω, ha, hb, rfl, congrArg (zOP hZ z0) (if_pos rfl).symm⟩))
    have h1 : zApp hZ (toSeq (zOP hZ a b)) (zSucc hZ z0) = b :=
      zApp_eq hZ hf (zSucc_mem_omega hZ hω (zEmpty_mem_omega hZ hω)) ((gvIff hZ).mpr ((mSep hZ).mpr
        ⟨(mProd hZ).mpr ⟨zSucc hZ z0, b, zSucc_mem_omega hZ hω (zEmpty_mem_omega hZ hω), hb, rfl⟩,
         zSucc hZ z0, a, b, zSucc_mem_omega hZ hω (zEmpty_mem_omega hZ hω), ha, hb, rfl,
         congrArg (zOP hZ (zSucc hZ z0)) (if_neg (zSucc_ne_empty hZ z0)).symm⟩))
    exact ⟨hf, h0, h1⟩
  obtain ⟨F, hF, happ⟩ := zMkFun hZ (a := zProd hZ ω₁ ω₁) (b := zFunSpace hZ ω ω₁)
    (t := toSeq) hdef_ts (fun p hp => by
      obtain ⟨a, b, ha, hb, rfl⟩ := (mProd hZ).mp hp
      exact (mem_zFunSpace hZ).mpr (hts_fun a b ha hb).1)
  refine zInj_comp hZ ⟨F, (injApp hZ).mpr ⟨hF, fun p₁ p₂ h1 h2 heq => ?_⟩⟩
    (ch_seqs_omega1 hZ hω hω₁ hω₂ A hCH)
  rw [happ p₁ h1, happ p₂ h2] at heq
  obtain ⟨a₁, b₁, ha₁, hb₁, rfl⟩ := (mProd hZ).mp h1
  obtain ⟨a₂, b₂, ha₂, hb₂, rfl⟩ := (mProd hZ).mp h2
  have ha : a₁ = a₂ := by rw [← (hts_fun a₁ b₁ ha₁ hb₁).2.1, heq, (hts_fun a₂ b₂ ha₂ hb₂).2.1]
  have hb : b₁ = b₂ := by rw [← (hts_fun a₁ b₁ ha₁ hb₁).2.2, heq, (hts_fun a₂ b₂ ha₂ hb₂).2.2]
  rw [ha, hb]
end Layer5A
section Layer5B
variable {E : Membership} (hZ : ModelsZFC E)
variable {ω ω₁ ω₂ : ℕ} (hω : IsOmega E ω) (hω₁ : IsNextCardinal E ω ω₁)
  (hω₂ : IsNextCardinal E ω₁ ω₂)
include hZ hω hω₁ hω₂
/-- `Thin S`: every point of `S ⊆ ω₂` has only countably many earlier points in `S`. -/
def Thin (ω S : ℕ) : Prop :=
  ∀ a, E a S → IsCountable (E := E) ω (zInter hZ S a)
/-- `Small S`: `S ⊆ ω₂` is covered by countably many thin subsets of `ω₂`. -/
def Small (ω ω₂ S : ℕ) : Prop :=
  ∃ U, IsFunction E U ω (zPow hZ ω₂) ∧
    (∀ n, E n ω → Thin (E := E) hZ ω (zApp hZ U n)) ∧
    ∀ a, E a S → ∃ n, E n ω ∧ E a (zApp hZ U n)
lemma def_Thin : DS E 1 (fun v => Thin (E := E) hZ ω (v 0)) :=
  (DS.forall ((DS.mem 0 1).imp
    (DS.comp1 (def_IsCountable hZ (ω := ω))
      (DT.comp2 (defT_zInter hZ) (DT.var 1) (DT.var 0))))).of_iff fun _ => by simp [Thin]
lemma def_Small : DS E 1 (fun v => Small (E := E) hZ ω ω₂ (v 0)) := by
  have h1 : DS E 2 (fun v => IsFunction E (v 0) ω (zPow hZ ω₂)) :=
    DS.comp3 def_IsFunction (DT.var 0) (DT.const ω) (DT.const (zPow hZ ω₂))
  have h2 : DS E 2 (fun v => ∀ n, E n ω → Thin (E := E) hZ ω (zApp hZ (v 0) n)) :=
    (DS.forall ((DT.mem (DT.var 0) (DT.const ω)).imp
      (DS.comp1 (def_Thin hZ hω hω₁ hω₂)
        (DT.comp2 (dTApp hZ) (DT.var 1) (DT.var 0))))).of_iff fun _ => by simp
  have h3 : DS E 2 (fun v => ∀ a, E a (v 1) → ∃ n, E n ω ∧ E a (zApp hZ (v 0) n)) := by
    have ex : DS E 3 (fun v => ∃ n, E n ω ∧ E (v 0) (zApp hZ (v 1) n)) :=
      ((DT.mem (DT.var 0) (DT.const ω)).and
        (DT.mem (DT.var 1)
          (DT.comp2 (dTApp hZ) (DT.var 2) (DT.var 0)))).exists.of_iff fun _ => by simp
    exact (DS.forall ((DS.mem 0 2).imp ex)).of_iff fun _ => by simp
  exact ((h1.and (h2.and h3)).exists).of_iff fun _ => by simp [Small]
lemma thinSmall {S : ℕ} (hsub : IsSubset E S ω₂) (h : Thin (E := E) hZ ω S) :
    Small (E := E) hZ ω ω₂ S := by
  obtain ⟨U, hU, happ⟩ := zMkFun hZ (a := ω) (b := zPow hZ ω₂) (t := fun _ => S)
    (DT.const S) (fun _ _ => (mem_zPow hZ).mpr hsub)
  refine ⟨U, hU, fun n hn => by rw [happ n hn]; exact h, fun a ha =>
    ⟨zEmpty hZ, zEmpty_mem_omega hZ hω, by rw [happ _ (zEmpty_mem_omega hZ hω)]; exact ha⟩⟩
lemma countableSmall {S : ℕ} (hsub : IsSubset E S ω₂) (h : IsCountable (E := E) ω S) :
    Small (E := E) hZ ω ω₂ S :=
  thinSmall hZ hω hω₁ hω₂ hsub fun a _ =>
    countable_subset hZ hω hω₁ hω₂ (fun x hx => ((mem_zInter hZ).mp hx).1) h
lemma small_mono {S T : ℕ} (hsub : IsSubset E S T) (hT : Small (E := E) hZ ω ω₂ T) :
    Small (E := E) hZ ω ω₂ S := by
  rcases hT with ⟨U, hU, hthin, hcov⟩
  exact ⟨U, hU, hthin, fun a ha => hcov a (hsub a ha)⟩
lemma largeNonempty {S : ℕ} (hsub : IsSubset E S ω₂) (hS : ¬ Small (E := E) hZ ω ω₂ S) :
    ∃ a, E a S := by
  by_contra h; push Not at h
  have hSe : S = zEmpty hZ := zExt hZ fun x =>
    ⟨fun hx => False.elim (h x hx), fun hx => False.elim (not_mem_zEmpty hZ x hx)⟩
  exact hS (hSe ▸ countableSmall hZ hω hω₁ hω₂ (fun x hx => False.elim (not_mem_zEmpty hZ x hx))
    (countable_empty hZ hω hω₁ hω₂))
/-- Countable cover of small sets is small. -/
lemma smallCover (A : ZArith E hZ ω) {I fam S : ℕ}
    (hI : IsCountable (E := E) ω I) (hfam : IsFunction E fam I (zPow hZ ω₂))
    (heach : ∀ i, E i I → Small (E := E) hZ ω ω₂ (zApp hZ fam i))
    (hcov : ∀ a, E a S → ∃ i, E i I ∧ E a (zApp hZ fam i)) :
    Small (E := E) hZ ω ω₂ S := by
  let Covers (i : ℕ) : ℕ :=
    zSep hZ (zFunSpace hZ ω (zPow hZ ω₂))
      (fun U => (∀ n, E n ω → Thin (E := E) hZ ω (zApp hZ U n)) ∧
        ∀ a, E a (zApp hZ fam i) → ∃ n, E n ω ∧ E a (zApp hZ U n))
      (by
        have h1 : DS E 1 (fun v => ∀ n, E n ω → Thin (E := E) hZ ω (zApp hZ (v 0) n)) :=
          (DS.forall ((DT.mem (DT.var 0) (DT.const ω)).imp
            (DS.comp1 (def_Thin hZ hω hω₁ hω₂)
              (DT.comp2 (dTApp hZ) (DT.var 1) (DT.var 0))))).of_iff fun _ => by simp
        have h2 : DS E 1 (fun v => ∀ a, E a (zApp hZ fam i) → ∃ n, E n ω ∧ E a (zApp hZ (v 0) n)) := by
          have ex : DS E 2 (fun v => ∃ n, E n ω ∧ E (v 0) (zApp hZ (v 1) n)) :=
            ((DT.mem (DT.var 0) (DT.const ω)).and
              (DT.mem (DT.var 1)
                (DT.comp2 (dTApp hZ) (DT.var 2) (DT.var 0)))).exists.of_iff fun _ => by simp
          exact (DS.forall ((DT.mem (DT.var 0) (DT.const (zApp hZ fam i))).imp ex)).of_iff
            fun _ => by simp
        exact h1.and h2)
  have hdef_Covers : DT E 1 (fun v => Covers (v 0)) := by
    refine DT.of_mem_iff hZ ?_
    have h0 : DS E 2 (fun v => IsFunction E (v 0) ω (zPow hZ ω₂)) :=
      DS.comp3 def_IsFunction (DT.var 0) (DT.const ω) (DT.const (zPow hZ ω₂))
    have h1 : DS E 2 (fun v => ∀ n, E n ω → Thin (E := E) hZ ω (zApp hZ (v 0) n)) :=
      (DS.forall ((DT.mem (DT.var 0) (DT.const ω)).imp
        (DS.comp1 (def_Thin hZ hω hω₁ hω₂)
          (DT.comp2 (dTApp hZ) (DT.var 1) (DT.var 0))))).of_iff fun _ => by simp
    have h2 : DS E 2 (fun v => ∀ a, E a (zApp hZ fam (v 1)) → ∃ n, E n ω ∧ E a (zApp hZ (v 0) n)) := by
      have ex : DS E 3 (fun v => ∃ n, E n ω ∧ E (v 0) (zApp hZ (v 1) n)) :=
        ((DT.mem (DT.var 0) (DT.const ω)).and
          (DT.mem (DT.var 1)
            (DT.comp2 (dTApp hZ) (DT.var 2) (DT.var 0)))).exists.of_iff fun _ => by simp
      exact (DS.forall ((DT.mem (DT.var 0)
        (DT.comp2 (dTApp hZ) (DT.const fam) (DT.var 2))).imp ex)).of_iff fun _ => by simp
    exact (h0.and (h1.and h2)).of_iff fun _ => by
      simp [Covers, mSep hZ, mem_zFunSpace hZ]
  obtain ⟨D, _, hD, hDmem⟩ := zChooseFam hZ (a := I) (F := Covers) hdef_Covers (fun i hi => by
    obtain ⟨U, hU, hth, hc⟩ := heach i hi
    exact ⟨U, (mSep hZ).mpr ⟨(mem_zFunSpace hZ).mpr hU, hth, hc⟩⟩)
  obtain ⟨e, he⟩ := countable_prod hZ hω hω₁ hω₂ A hI (zInj_of_subset hZ (fun _ h => h))
  let getSet (k : ℕ) : ℕ :=
    if h : ∃ i n, E i I ∧ E n ω ∧ zApp hZ e (zOP hZ i n) = k then
      zApp hZ (zApp hZ D (Classical.choose h)) (Classical.choose (Classical.choose_spec h))
    else zEmpty hZ
  have hdef_getSet : DT E 1 (fun v => getSet (v 0)) := by
    have hex : DS E 1 (fun v => ∃ i n, E i I ∧ E n ω ∧ zApp hZ e (zOP hZ i n) = v 0) :=
      ((DT.mem (DT.var 1) (DT.const I)).and
        ((DT.mem (DT.var 0) (DT.const ω)).and
         (DT.eq (DT.comp2 (dTApp hZ) (DT.const e)
           (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))) (DT.var 2)))).exists.exists.of_iff
        fun _ => by simp
    have hmatch : DS E 2 (fun v => ∃ i n, E i I ∧ E n ω ∧ zApp hZ e (zOP hZ i n) = v 1 ∧
        v 0 = zApp hZ (zApp hZ D i) n) :=
      ((DT.mem (DT.var 1) (DT.const I)).and
        ((DT.mem (DT.var 0) (DT.const ω)).and
          ((DT.eq (DT.comp2 (dTApp hZ) (DT.const e)
            (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))) (DT.var 3)).and
           (DT.eq (DT.var 2) (DT.comp2 (dTApp hZ)
            (DT.comp2 (dTApp hZ) (DT.const D) (DT.var 1)) (DT.var 0)))))).exists.exists.of_iff
        fun _ => by simp
    refine (hmatch.or ((DS.reindex ![1] hex).not.and
      (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))).of_iff fun v => ?_
    by_cases h : ∃ i n, E i I ∧ E n ω ∧ zApp hZ e (zOP hZ i n) = v 1
    · simp only [h, not_true_eq_false, false_and, or_false, getSet, fin_comp_succ_zero, fin_comp_vec1, dif_pos h]
      rcases Classical.choose_spec (Classical.choose_spec h) with ⟨hi₀, hn₀, heq₀⟩
      constructor
      · rintro ⟨i, n, hi, hn, heq, hval⟩
        have hop := ((injApp hZ).mp he).2 _ _
          ((mProd hZ).mpr ⟨i, n, hi, hn, rfl⟩) ((mProd hZ).mpr ⟨_, _, hi₀, hn₀, rfl⟩)
          (heq.trans heq₀.symm)
        obtain ⟨rfl, rfl⟩ := opInj hZ hop
        exact hval
      · intro hv; exact ⟨Classical.choose h, Classical.choose (Classical.choose_spec h), hi₀, hn₀, heq₀, hv⟩
    · have hnot : ¬ (∃ i n, E i I ∧ E n ω ∧ zApp hZ e (zOP hZ i n) = v 1 ∧ v 0 = zApp hZ (zApp hZ D i) n) :=
        fun ⟨i, n, hi, hn, heq, _⟩ => h ⟨i, n, hi, hn, heq⟩
      simp only [h, hnot, false_or, not_false_eq_true, true_and, getSet, fin_comp_succ_zero, fin_comp_vec1, dif_neg h]
  have getSet_eq : ∀ i n, E i I → E n ω → getSet (zApp hZ e (zOP hZ i n)) = zApp hZ (zApp hZ D i) n := by
    intro i n hi hn
    have h : ∃ i' n', E i' I ∧ E n' ω ∧ zApp hZ e (zOP hZ i' n') = zApp hZ e (zOP hZ i n) :=
      ⟨i, n, hi, hn, rfl⟩
    simp only [getSet, dif_pos h]
    rcases Classical.choose_spec (Classical.choose_spec h) with ⟨hi₀, hn₀, heq₀⟩
    have hop := ((injApp hZ).mp he).2 _ _
      ((mProd hZ).mpr ⟨_, _, hi₀, hn₀, rfl⟩) ((mProd hZ).mpr ⟨i, n, hi, hn, rfl⟩) heq₀
    obtain ⟨h1, h2⟩ := opInj hZ hop
    exact congrArg₂ (fun x y => zApp hZ (zApp hZ D x) y) h1 h2
  obtain ⟨U, hU, happ⟩ := zMkFun hZ (a := ω) (b := zPow hZ ω₂) (t := getSet) hdef_getSet (fun k _ => by
    by_cases h : ∃ i n, E i I ∧ E n ω ∧ zApp hZ e (zOP hZ i n) = k
    · rcases h with ⟨i, n, hi, hn, rfl⟩
      rw [getSet_eq i n hi hn]
      have hDi := (mem_zFunSpace hZ).mp ((mSep hZ).mp (hDmem i hi)).1
      exact appM hZ hDi hn
    · simp only [getSet, dif_neg h]
      exact (mem_zPow hZ).mpr fun x hx => False.elim (not_mem_zEmpty hZ x hx))
  refine ⟨U, hU, fun k hk => ?_, fun a ha => ?_⟩
  · rw [happ k hk]
    by_cases h : ∃ i n, E i I ∧ E n ω ∧ zApp hZ e (zOP hZ i n) = k
    · rcases h with ⟨i, n, hi, hn, rfl⟩
      rw [getSet_eq i n hi hn]
      exact ((mSep hZ).mp (hDmem i hi)).2.1 n hn
    · simp only [getSet, dif_neg h]
      intro a ha; exact False.elim (not_mem_zEmpty hZ a ha)
  · obtain ⟨i, hi, ha_fam⟩ := hcov a ha
    obtain ⟨n, hn, ha_D⟩ := ((mSep hZ).mp (hDmem i hi)).2.2 a ha_fam
    let k := zApp hZ e (zOP hZ i n)
    have hk : E k ω := appM hZ he.1 ((mProd hZ).mpr ⟨i, n, hi, hn, rfl⟩)
    exact ⟨k, hk, by rw [happ k hk, getSet_eq i n hi hn]; exact ha_D⟩
lemma smallUnion (A : ZArith E hZ ω) {S T : ℕ}
    (hSsub : IsSubset E S ω₂) (hTsub : IsSubset E T ω₂)
    (hS : Small (E := E) hZ ω ω₂ S) (hT : Small (E := E) hZ ω ω₂ T) :
    Small (E := E) hZ ω ω₂ (zBUnion hZ S T) := by
  let z0 := zEmpty hZ
  let z1 := zSucc hZ z0
  let I := zPair hZ z0 z1
  obtain ⟨fam, hfam, happ⟩ := zMkFun hZ (a := I) (b := zPow hZ ω₂)
    (t := fun x => if x = z0 then S else T)
    (DT.ite (DT.eq (DT.var 0) (DT.const z0)) (DT.const S) (DT.const T))
    (fun x _ => by by_cases h : x = z0 <;> simp [h, mem_zPow hZ, hSsub, hTsub])
  have hI_cnt : IsCountable (E := E) ω I :=
    zInj_of_subset hZ fun x hx => by
      rcases (mem_zPair hZ).mp hx with rfl | rfl
      · exact zEmpty_mem_omega hZ hω
      · exact zSucc_mem_omega hZ hω (zEmpty_mem_omega hZ hω)
  refine smallCover hZ hω hω₁ hω₂ A hI_cnt hfam (fun i hi => ?_) (fun a ha => ?_)
  · rw [happ i hi]; by_cases h : i = z0 <;> simp [h, hS, hT]
  · rcases (mem_zBUnion hZ).mp ha with h | h
    · exact ⟨z0, (mem_zPair hZ).mpr (Or.inl rfl), by rw [happ z0 ((mem_zPair hZ).mpr (Or.inl rfl))]; simp [h]⟩
    · exact ⟨z1, (mem_zPair hZ).mpr (Or.inr rfl), by
        rw [happ z1 ((mem_zPair hZ).mpr (Or.inr rfl))]; dsimp only [z1]; rw [if_neg (zSucc_ne_empty hZ z0)]; exact h⟩
/-- Countable pigeonhole for non-small subsets of `ω₂`. -/
lemma pickLarge (A : ZArith E hZ ω) {I S : ℕ}
    (hI : IsCountable (E := E) ω I) (hSsub : IsSubset E S ω₂) (hS : ¬ Small (E := E) hZ ω ω₂ S)
    {P : ℕ → ℕ → Prop} (hP : DS E 2 (fun v => P (v 0) (v 1)))
    (hcov : ∀ a, E a S → ∃ i, E i I ∧ P a i) :
    ∃ i, E i I ∧ ¬ Small (E := E) hZ ω ω₂
      (zSep hZ S (fun a => P a i) (DS.comp2 hP (DT.var 0) (DT.const i))) := by
  by_contra h; push Not at h
  let slice (i : ℕ) : ℕ := zSep hZ S (fun a => P a i) (DS.comp2 hP (DT.var 0) (DT.const i))
  have hdef_slice : DT E 1 (fun v => slice (v 0)) :=
    DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const S)).and
      (DS.comp2 hP (DT.var 0) (DT.var 1))).of_iff fun _ => by simp [slice, mSep hZ])
  obtain ⟨fam, hfam, happ⟩ := zMkFun hZ (a := I) (b := zPow hZ ω₂) (t := slice) hdef_slice
    (fun i _ => (mem_zPow hZ).mpr fun a ha => hSsub a ((mSep hZ).mp ha).1)
  apply hS
  refine smallCover hZ hω hω₁ hω₂ A hI hfam (fun i hi => by rw [happ i hi]; exact h i hi) (fun a ha => ?_)
  obtain ⟨i, hi, hPai⟩ := hcov a ha
  exact ⟨i, hi, by rw [happ i hi]; exact (mSep hZ).mpr ⟨ha, hPai⟩⟩
/-- Target ordinal `δ < ω₂` with internal lexicographic embeddings of `ω₁ × ω₁` and `ω × ω` under `CH`. -/
structure TargetDelta (E : Membership) (hZ : ModelsZFC E) (ω ω₁ ω₂ : ℕ) where
  δ : ℕ
  δ_lt : E δ ω₂
  eH : ℕ
  eT : ℕ
  eH_fun : IsFunction E eH (zProd hZ ω₁ ω₁) δ
  eT_fun : IsFunction E eT (zProd hZ ω ω) δ
  eH_row : ∀ i j₁ j₂, E i ω₁ → E j₁ j₂ → E j₂ ω₁ →
    E (zApp hZ eH (zOP hZ i j₁)) (zApp hZ eH (zOP hZ i j₂))
  eH_sep : ∀ i₁ i₂ j₁ j₂, E i₁ i₂ → E i₂ ω₁ → E j₁ ω₁ → E j₂ ω₁ →
    E (zApp hZ eH (zOP hZ i₁ j₁)) (zApp hZ eH (zOP hZ i₂ j₂))
  eT_row : ∀ i j₁ j₂, E i ω → E j₁ j₂ → E j₂ ω →
    E (zApp hZ eT (zOP hZ i j₁)) (zApp hZ eT (zOP hZ i j₂))
  eT_sep : ∀ i₁ i₂ j₁ j₂, E i₁ i₂ → E i₂ ω → E j₁ ω → E j₂ ω →
    E (zApp hZ eT (zOP hZ i₁ j₁)) (zApp hZ eT (zOP hZ i₂ j₂))
  between : ∀ i j m n, E i ω₁ → E j ω₁ → E m ω → E n ω →
    E (zApp hZ eH (zOP hZ i j)) (zApp hZ eT (zOP hZ m n))
/-- Existence of `TargetDelta` under `CH`. -/
lemma exists_targetDelta (A : ZArith E hZ ω) (hCH : HasBijection E (zPow hZ ω) ω₁) :
    Nonempty (TargetDelta E hZ ω ω₁ ω₂) := by
  let z0 := zEmpty hZ
  let z1 := zSucc hZ z0
  let W0 := zProd hZ (zSing hZ z0) (zProd hZ ω₁ ω₁)
  let W1 := zProd hZ (zSing hZ z1) (zProd hZ ω ω)
  let W := zBUnion hZ W0 W1
  have hW_inj : HasInjection (E := E) W ω₁ := by
    obtain ⟨p1, hp1⟩ := ch_prod_omega1 hZ hω hω₁ hω₂ A hCH
    obtain ⟨p0, hp0⟩ := exists_zPairNat hZ hω A
    have hW_to : HasInjection (E := E) W (zProd hZ ω₁ ω₁) := by
      let enc (q : ℕ) : ℕ :=
        if h : ∃ i j, E i ω₁ ∧ E j ω₁ ∧ q = zOP hZ z0 (zOP hZ i j) then
          zOP hZ z0 (zApp hZ p1 (zOP hZ (Classical.choose h) (Classical.choose (Classical.choose_spec h))))
        else if h' : ∃ m n, E m ω ∧ E n ω ∧ q = zOP hZ z1 (zOP hZ m n) then
          zOP hZ z1 (zApp hZ p0 (zOP hZ (Classical.choose h') (Classical.choose (Classical.choose_spec h'))))
        else zOP hZ z0 z0
      let Rel (q r : ℕ) : Prop :=
        (∃ i j, E i ω₁ ∧ E j ω₁ ∧ q = zOP hZ z0 (zOP hZ i j) ∧ r = zOP hZ z0 (zApp hZ p1 (zOP hZ i j))) ∨
        (∃ m n, E m ω ∧ E n ω ∧ q = zOP hZ z1 (zOP hZ m n) ∧ r = zOP hZ z1 (zApp hZ p0 (zOP hZ m n)))
      have hdef_Rel : DS E 2 (fun v => Rel (v 0) (v 1)) := by
        have r1 : DS E 2 (fun v => ∃ i j, E i ω₁ ∧ E j ω₁ ∧
            v 0 = zOP hZ z0 (zOP hZ i j) ∧ v 1 = zOP hZ z0 (zApp hZ p1 (zOP hZ i j))) :=
          ((DT.mem (DT.var 1) (DT.const ω₁)).and
            ((DT.mem (DT.var 0) (DT.const ω₁)).and
              ((DT.eq (DT.var 2)
                (DT.comp2 (dTOP hZ) (DT.const z0)
                  (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))).and
               (DT.eq (DT.var 3)
                (DT.comp2 (dTOP hZ) (DT.const z0)
                  (DT.comp2 (dTApp hZ) (DT.const p1)
                    (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))))))).exists.exists.of_iff
            fun _ => by simp
        have r2 : DS E 2 (fun v => ∃ m n, E m ω ∧ E n ω ∧
            v 0 = zOP hZ z1 (zOP hZ m n) ∧ v 1 = zOP hZ z1 (zApp hZ p0 (zOP hZ m n))) :=
          ((DT.mem (DT.var 1) (DT.const ω)).and
            ((DT.mem (DT.var 0) (DT.const ω)).and
              ((DT.eq (DT.var 2)
                (DT.comp2 (dTOP hZ) (DT.const z1)
                  (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))).and
               (DT.eq (DT.var 3)
                (DT.comp2 (dTOP hZ) (DT.const z1)
                  (DT.comp2 (dTApp hZ) (DT.const p0)
                    (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))))))).exists.exists.of_iff
            fun _ => by simp
        exact r1.or r2
      have h01 : E z0 ω₁ := hω₁.1.1.1 ω z0 hω₁.2.1 (zEmpty_mem_omega hZ hω)
      have h11 : E z1 ω₁ := hω₁.1.1.1 ω z1 hω₁.2.1 (zSucc_mem_omega hZ hω (zEmpty_mem_omega hZ hω))
      let f := zSep hZ (zProd hZ W (zProd hZ ω₁ ω₁))
        (fun x => ∃ q r, E q W ∧ E r (zProd hZ ω₁ ω₁) ∧ x = zOP hZ q r ∧ Rel q r) (by
          have body : DS E 3 (fun v =>
              E (v 1) W ∧ E (v 0) (zProd hZ ω₁ ω₁) ∧ v 2 = zOP hZ (v 1) (v 0) ∧ Rel (v 1) (v 0)) :=
            (DT.mem (DT.var 1) (DT.const W)).and
              ((DT.mem (DT.var 0) (DT.const (zProd hZ ω₁ ω₁))).and
                ((DT.eq (DT.var 2) (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))).and
                 (DS.comp2 hdef_Rel (DT.var 1) (DT.var 0))))
          exact body.exists.exists.of_iff fun _ => by simp)
      refine ⟨f, ⟨fun x hx => ?_, fun q hq => ?_⟩, fun q₁ q₂ r _ _ h1 h2 => ?_⟩
      · rcases ((mSep hZ).mp hx).2 with ⟨q, r, hq, hr, rfl, _⟩
        exact ⟨q, r, hq, hr, isOPair_zOPair hZ q r⟩
      · rcases (mem_zBUnion hZ).mp hq with hq0 | hq1
        · obtain ⟨t, p, ht, hp, rfl⟩ := (mProd hZ).mp hq0
          rw [mem_zSing hZ] at ht; subst ht
          obtain ⟨i, j, hi, hj, rfl⟩ := (mProd hZ).mp hp
          let r := zOP hZ z0 (zApp hZ p1 (zOP hZ i j))
          have hr : E r (zProd hZ ω₁ ω₁) := (mProd hZ).mpr ⟨z0, _, h01,
            appM hZ hp1.1 ((mProd hZ).mpr ⟨i, j, hi, hj, rfl⟩), rfl⟩
          refine ⟨r, ⟨hr, (gvIff hZ).mpr ((mSep hZ).mpr
            ⟨(mProd hZ).mpr ⟨_, r, hq, hr, rfl⟩, _, r, hq, hr, rfl, Or.inl ⟨i, j, hi, hj, rfl, rfl⟩⟩)⟩, ?_⟩
          rintro r' ⟨_, hgv⟩
          rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨_, _, _, _, heq, hrel⟩
          obtain ⟨hqq, rfl⟩ := opInj hZ heq
          rcases hrel with ⟨i', j', _, _, hq', rfl⟩ | ⟨_, _, _, _, hq', _⟩
          · obtain ⟨_, hij⟩ := opInj hZ (hqq.trans hq')
            obtain ⟨rfl, rfl⟩ := opInj hZ hij; rfl
          · exact False.elim (zSucc_ne_empty hZ z0 (opInj hZ (hqq.trans hq')).1.symm)
        · obtain ⟨t, p, ht, hp, rfl⟩ := (mProd hZ).mp hq1
          rw [mem_zSing hZ] at ht; subst ht
          obtain ⟨m, n, hm, hn, rfl⟩ := (mProd hZ).mp hp
          let r := zOP hZ z1 (zApp hZ p0 (zOP hZ m n))
          have hr : E r (zProd hZ ω₁ ω₁) := (mProd hZ).mpr ⟨z1, _, h11,
            hω₁.1.1.1 ω _ hω₁.2.1 (appM hZ hp0.1 ((mProd hZ).mpr ⟨m, n, hm, hn, rfl⟩)), rfl⟩
          refine ⟨r, ⟨hr, (gvIff hZ).mpr ((mSep hZ).mpr
            ⟨(mProd hZ).mpr ⟨_, r, hq, hr, rfl⟩, _, r, hq, hr, rfl, Or.inr ⟨m, n, hm, hn, rfl, rfl⟩⟩)⟩, ?_⟩
          rintro r' ⟨_, hgv⟩
          rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨_, _, _, _, heq, hrel⟩
          obtain ⟨hqq, rfl⟩ := opInj hZ heq
          rcases hrel with ⟨_, _, _, _, hq', _⟩ | ⟨m', n', _, _, hq', rfl⟩
          · exact False.elim (zSucc_ne_empty hZ z0 (opInj hZ (hqq.trans hq')).1)
          · obtain ⟨_, hmn⟩ := opInj hZ (hqq.trans hq')
            obtain ⟨rfl, rfl⟩ := opInj hZ hmn; rfl
      · rcases ((mSep hZ).mp ((gvIff hZ).mp h1)).2 with ⟨_, _, _, _, heq1, hr1⟩
        obtain ⟨rfl, rfl⟩ := opInj hZ heq1
        rcases ((mSep hZ).mp ((gvIff hZ).mp h2)).2 with ⟨_, _, _, _, heq2, hr2⟩
        obtain ⟨rfl, hrr⟩ := opInj hZ heq2
        rcases hr1 with ⟨i₁, j₁, hi₁, hj₁, rfl, hr1'⟩ | ⟨m₁, n₁, hm₁, hn₁, rfl, hr1'⟩ <;>
        rcases hr2 with ⟨i₂, j₂, hi₂, hj₂, rfl, hr2'⟩ | ⟨m₂, n₂, hm₂, hn₂, rfl, hr2'⟩
        · obtain ⟨_, hv⟩ := opInj hZ (hr1'.symm.trans (hrr.trans hr2'))
          have hop := ((injApp hZ).mp hp1).2 _ _
            ((mProd hZ).mpr ⟨i₁, j₁, hi₁, hj₁, rfl⟩) ((mProd hZ).mpr ⟨i₂, j₂, hi₂, hj₂, rfl⟩) hv
          obtain ⟨rfl, rfl⟩ := opInj hZ hop; rfl
        · exact False.elim (zSucc_ne_empty hZ z0 (opInj hZ (hr1'.symm.trans (hrr.trans hr2'))).1.symm)
        · exact False.elim (zSucc_ne_empty hZ z0 (opInj hZ (hr1'.symm.trans (hrr.trans hr2'))).1)
        · obtain ⟨_, hv⟩ := opInj hZ (hr1'.symm.trans (hrr.trans hr2'))
          have hop := ((injApp hZ).mp hp0).2 _ _
            ((mProd hZ).mpr ⟨m₁, n₁, hm₁, hn₁, rfl⟩) ((mProd hZ).mpr ⟨m₂, n₂, hm₂, hn₂, rfl⟩) hv
          obtain ⟨rfl, rfl⟩ := opInj hZ hop; rfl
    exact zInj_comp hZ hW_to ⟨p1, hp1⟩
  let Wlt (u v : ℕ) : Prop :=
    (∃ i₁ j₁ i₂ j₂, E i₁ ω₁ ∧ E j₁ ω₁ ∧ E i₂ ω₁ ∧ E j₂ ω₁ ∧
      u = zOP hZ z0 (zOP hZ i₁ j₁) ∧ v = zOP hZ z0 (zOP hZ i₂ j₂) ∧
      (E i₁ i₂ ∨ (i₁ = i₂ ∧ E j₁ j₂))) ∨
    (E u W0 ∧ E v W1) ∨
    (∃ m₁ n₁ m₂ n₂, E m₁ ω ∧ E n₁ ω ∧ E m₂ ω ∧ E n₂ ω ∧
      u = zOP hZ z1 (zOP hZ m₁ n₁) ∧ v = zOP hZ z1 (zOP hZ m₂ n₂) ∧
      (E m₁ m₂ ∨ (m₁ = m₂ ∧ E n₁ n₂)))
  have hdef_Wlt : DS E 2 (fun v => Wlt (v 0) (v 1)) := by
    have p1 : DS E 2 (fun v => ∃ i₁ j₁ i₂ j₂, E i₁ ω₁ ∧ E j₁ ω₁ ∧ E i₂ ω₁ ∧ E j₂ ω₁ ∧
        v 0 = zOP hZ z0 (zOP hZ i₁ j₁) ∧ v 1 = zOP hZ z0 (zOP hZ i₂ j₂) ∧
        (E i₁ i₂ ∨ (i₁ = i₂ ∧ E j₁ j₂))) :=
      ((DT.mem (DT.var 3) (DT.const ω₁)).and
        ((DT.mem (DT.var 2) (DT.const ω₁)).and
          ((DT.mem (DT.var 1) (DT.const ω₁)).and
            ((DT.mem (DT.var 0) (DT.const ω₁)).and
              ((DT.eq (DT.var 4) (DT.comp2 (dTOP hZ) (DT.const z0)
                (DT.comp2 (dTOP hZ) (DT.var 3) (DT.var 2)))).and
                ((DT.eq (DT.var 5) (DT.comp2 (dTOP hZ) (DT.const z0)
                  (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))).and
                 ((DS.mem 3 1).or ((DS.eq 3 1).and (DS.mem 2 0))))))))).exists.exists.exists.exists.of_iff
        fun _ => by simp
    have p2 : DS E 2 (fun v => E (v 0) W0 ∧ E (v 1) W1) :=
      (DT.mem (DT.var 0) (DT.const W0)).and (DT.mem (DT.var 1) (DT.const W1))
    have p3 : DS E 2 (fun v => ∃ m₁ n₁ m₂ n₂, E m₁ ω ∧ E n₁ ω ∧ E m₂ ω ∧ E n₂ ω ∧
        v 0 = zOP hZ z1 (zOP hZ m₁ n₁) ∧ v 1 = zOP hZ z1 (zOP hZ m₂ n₂) ∧
        (E m₁ m₂ ∨ (m₁ = m₂ ∧ E n₁ n₂))) :=
      ((DT.mem (DT.var 3) (DT.const ω)).and
        ((DT.mem (DT.var 2) (DT.const ω)).and
          ((DT.mem (DT.var 1) (DT.const ω)).and
            ((DT.mem (DT.var 0) (DT.const ω)).and
              ((DT.eq (DT.var 4) (DT.comp2 (dTOP hZ) (DT.const z1)
                (DT.comp2 (dTOP hZ) (DT.var 3) (DT.var 2)))).and
                ((DT.eq (DT.var 5) (DT.comp2 (dTOP hZ) (DT.const z1)
                  (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))).and
                 ((DS.mem 3 1).or ((DS.eq 3 1).and (DS.mem 2 0))))))))).exists.exists.exists.exists.of_iff
        fun _ => by simp
    exact p1.or (p2.or p3)
  have Wlt_min : ∀ {P : ℕ → Prop}, DS E 1 (fun v => P (v 0)) → (∃ u, E u W ∧ P u) →
      ∃ m, E m W ∧ P m ∧ ∀ u, E u W → P u → m = u ∨ Wlt m u := by
    intro P hP hne
    by_cases h0 : ∃ i, E i ω₁ ∧ ∃ j, E j ω₁ ∧ P (zOP hZ z0 (zOP hZ i j))
    · have hPi : DS E 1 (fun v => ∃ j, E j ω₁ ∧ P (zOP hZ z0 (zOP hZ (v 0) j))) :=
        ((DT.mem (DT.var 0) (DT.const ω₁)).and
          (DS.comp1 hP (DT.comp2 (dTOP hZ) (DT.const z0)
            (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))))).exists.of_iff fun _ => by simp
      obtain ⟨i, hi, hexj, hmini⟩ := ord_min hZ hω₁.1.1 hPi h0
      obtain ⟨j, hj, hPij, hminj⟩ := ord_min hZ hω₁.1.1
        (P := fun j => P (zOP hZ z0 (zOP hZ i j)))
        (DS.comp1 hP (DT.comp2 (dTOP hZ) (DT.const z0)
          (DT.comp2 (dTOP hZ) (DT.const i) (DT.var 0)))) hexj
      have hmW0 : E (zOP hZ z0 (zOP hZ i j)) W0 :=
        (mProd hZ).mpr ⟨z0, zOP hZ i j, (mem_zSing hZ).mpr rfl, (mProd hZ).mpr ⟨i, j, hi, hj, rfl⟩, rfl⟩
      refine ⟨zOP hZ z0 (zOP hZ i j), (mem_zBUnion hZ).mpr (Or.inl hmW0), hPij, fun u hu hPu => ?_⟩
      rcases (mem_zBUnion hZ).mp hu with hu0 | hu1
      · obtain ⟨t, p, ht, hp, rfl⟩ := (mProd hZ).mp hu0
        rw [mem_zSing hZ] at ht; subst ht
        obtain ⟨i', j', hi', hj', rfl⟩ := (mProd hZ).mp hp
        rcases hmini i' hi' ⟨j', hj', hPu⟩ with rfl | hii'
        · rcases hminj j' hj' hPu with rfl | hjj'
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨i, j, i, j', hi, hj, hi, hj', rfl, rfl, Or.inr ⟨rfl, hjj'⟩⟩)
        · exact Or.inr (Or.inl ⟨i, j, i', j', hi, hj, hi', hj', rfl, rfl, Or.inl hii'⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hmW0, hu1⟩))
    · push Not at h0
      have h1 : ∃ m, E m ω ∧ ∃ n, E n ω ∧ P (zOP hZ z1 (zOP hZ m n)) := by
        obtain ⟨u, hu, hPu⟩ := hne
        rcases (mem_zBUnion hZ).mp hu with hu0 | hu1
        · obtain ⟨t, p, ht, hp, rfl⟩ := (mProd hZ).mp hu0
          rw [mem_zSing hZ] at ht; subst ht
          obtain ⟨i, j, hi, hj, rfl⟩ := (mProd hZ).mp hp
          exact False.elim (h0 i hi j hj hPu)
        · obtain ⟨t, p, ht, hp, rfl⟩ := (mProd hZ).mp hu1
          rw [mem_zSing hZ] at ht; subst ht
          obtain ⟨m, n, hm, hn, rfl⟩ := (mProd hZ).mp hp
          exact ⟨m, hm, n, hn, hPu⟩
      have hPm : DS E 1 (fun v => ∃ n, E n ω ∧ P (zOP hZ z1 (zOP hZ (v 0) n))) :=
        ((DT.mem (DT.var 0) (DT.const ω)).and
          (DS.comp1 hP (DT.comp2 (dTOP hZ) (DT.const z1)
            (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))))).exists.of_iff fun _ => by simp
      obtain ⟨m, hm, hexn, hminm⟩ := ord_min hZ hω.1 hPm h1
      obtain ⟨n, hn, hPmn, hminn⟩ := ord_min hZ hω.1
        (P := fun n => P (zOP hZ z1 (zOP hZ m n)))
        (DS.comp1 hP (DT.comp2 (dTOP hZ) (DT.const z1)
          (DT.comp2 (dTOP hZ) (DT.const m) (DT.var 0)))) hexn
      have hmW1 : E (zOP hZ z1 (zOP hZ m n)) W1 :=
        (mProd hZ).mpr ⟨z1, zOP hZ m n, (mem_zSing hZ).mpr rfl, (mProd hZ).mpr ⟨m, n, hm, hn, rfl⟩, rfl⟩
      refine ⟨zOP hZ z1 (zOP hZ m n), (mem_zBUnion hZ).mpr (Or.inr hmW1), hPmn, fun u hu hPu => ?_⟩
      rcases (mem_zBUnion hZ).mp hu with hu0 | hu1
      · obtain ⟨t, p, ht, hp, rfl⟩ := (mProd hZ).mp hu0
        rw [mem_zSing hZ] at ht; subst ht
        obtain ⟨i, j, hi, hj, rfl⟩ := (mProd hZ).mp hp
        exact False.elim (h0 i hi j hj hPu)
      · obtain ⟨t, p, ht, hp, rfl⟩ := (mProd hZ).mp hu1
        rw [mem_zSing hZ] at ht; subst ht
        obtain ⟨m', n', hm', hn', rfl⟩ := (mProd hZ).mp hp
        rcases hminm m' hm' ⟨n', hn', hPu⟩ with rfl | hmm'
        · rcases hminn n' hn' hPu with rfl | hnn'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr ⟨m, n, m, n', hm, hn, hm, hn', rfl, rfl, Or.inr ⟨rfl, hnn'⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨m, n, m', n', hm, hn, hm', hn', rfl, rfl, Or.inl hmm'⟩))
  have Wlt_irrefl : ∀ u, ¬ Wlt u u := by
    intro u h
    rcases h with ⟨i₁, j₁, i₂, j₂, _, _, _, _, hu1, hu2, hcmp⟩ | ⟨h0, h1⟩ | ⟨m₁, n₁, m₂, n₂, _, _, _, _, hu1, hu2, hcmp⟩
    · obtain ⟨_, hij⟩ := opInj hZ (hu1.symm.trans hu2)
      obtain ⟨rfl, rfl⟩ := opInj hZ hij
      rcases hcmp with h | ⟨_, h⟩ <;> exact zIrrefl hZ _ h
    · obtain ⟨t0, _, ht0, _, heq0⟩ := (mProd hZ).mp h0
      obtain ⟨t1, _, ht1, _, heq1⟩ := (mProd hZ).mp h1
      rw [mem_zSing hZ] at ht0 ht1; subst ht0; subst ht1
      exact zSucc_ne_empty hZ z0 (opInj hZ (heq0.symm.trans heq1)).1.symm
    · obtain ⟨_, hmn⟩ := opInj hZ (hu1.symm.trans hu2)
      obtain ⟨rfl, rfl⟩ := opInj hZ hmn
      rcases hcmp with h | ⟨_, h⟩ <;> exact zIrrefl hZ _ h
  have Wlt_asymm : ∀ {u v}, Wlt u v → Wlt v u → False := by
    intro u v h1 h2
    rcases h1 with ⟨i₁, j₁, i₂, j₂, _, _, _, _, hu1, hv1, hc1⟩ | ⟨hu0, hv1⟩ | ⟨m₁, n₁, m₂, n₂, _, _, _, _, hu1, hv1, hc1⟩ <;>
    rcases h2 with ⟨i₃, j₃, i₄, j₄, _, _, _, _, hv2, hu2, hc2⟩ | ⟨hv0, hu1'⟩ | ⟨m₃, n₃, m₄, n₄, _, _, _, _, hv2, hu2, hc2⟩
    · obtain ⟨_, h14⟩ := opInj hZ (hu1.symm.trans hu2); obtain ⟨rfl, rfl⟩ := opInj hZ h14
      obtain ⟨_, h23⟩ := opInj hZ (hv1.symm.trans hv2); obtain ⟨rfl, rfl⟩ := opInj hZ h23
      rcases hc1 with a | ⟨heq1, a⟩ <;> rcases hc2 with b | ⟨heq2, b⟩
      · exact zAsymm hZ a b
      · exact zIrrefl hZ _ (heq2 ▸ a)
      · exact zIrrefl hZ _ (heq1 ▸ b)
      · exact zAsymm hZ a b
    · obtain ⟨t1, _, ht1, _, heq⟩ := (mProd hZ).mp hu1'
      rw [mem_zSing hZ] at ht1; subst ht1
      exact zSucc_ne_empty hZ z0 (opInj hZ (hu1.symm.trans heq)).1.symm
    · exact zSucc_ne_empty hZ z0 (opInj hZ (hu1.symm.trans hu2)).1.symm
    · obtain ⟨t0, _, ht0, _, heq⟩ := (mProd hZ).mp hv1
      rw [mem_zSing hZ] at ht0; subst ht0
      exact zSucc_ne_empty hZ z0 (opInj hZ (heq.symm.trans hv2)).1
    · obtain ⟨t0, _, ht0, _, heq0⟩ := (mProd hZ).mp hu0
      obtain ⟨t1, _, ht1, _, heq1⟩ := (mProd hZ).mp hu1'
      rw [mem_zSing hZ] at ht0 ht1; subst ht0; subst ht1
      exact zSucc_ne_empty hZ z0 (opInj hZ (heq0.symm.trans heq1)).1.symm
    · obtain ⟨t0, _, ht0, _, heq⟩ := (mProd hZ).mp hu0
      rw [mem_zSing hZ] at ht0; subst ht0
      exact zSucc_ne_empty hZ z0 (opInj hZ (heq.symm.trans hu2)).1.symm
    · exact zSucc_ne_empty hZ z0 (opInj hZ (hu1.symm.trans hu2)).1
    · obtain ⟨t0, _, ht0, _, heq⟩ := (mProd hZ).mp hv0
      rw [mem_zSing hZ] at ht0; subst ht0
      exact zSucc_ne_empty hZ z0 (opInj hZ (hv1.symm.trans heq)).1
    · obtain ⟨_, h14⟩ := opInj hZ (hu1.symm.trans hu2); obtain ⟨rfl, rfl⟩ := opInj hZ h14
      obtain ⟨_, h23⟩ := opInj hZ (hv1.symm.trans hv2); obtain ⟨rfl, rfl⟩ := opInj hZ h23
      rcases hc1 with a | ⟨heq1, a⟩ <;> rcases hc2 with b | ⟨heq2, b⟩
      · exact zAsymm hZ a b
      · exact zIrrefl hZ _ (heq2 ▸ a)
      · exact zIrrefl hZ _ (heq1 ▸ b)
      · exact zAsymm hZ a b
  let Used (prev : ℕ) (u : ℕ) : Prop := ∃ p x, E p prev ∧ p = zOP hZ x u
  have hdef_Used : DS E 2 (fun v => Used (v 0) (v 1)) :=
    ((DS.mem 1 2).and
      (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0) (DT.var 3)))).exists.exists.of_iff
      fun _ => by simp [Used]
  let IsMinRem (prev m : ℕ) : Prop :=
    E m W ∧ ¬ Used prev m ∧ ∀ u, E u W → ¬ Used prev u → m = u ∨ Wlt m u
  have hdef_IsMinRem : DS E 2 (fun v => IsMinRem (v 0) (v 1)) := by
    have h3 : DS E 2 (fun v => ∀ u, E u W → ¬ Used (v 0) u → v 1 = u ∨ Wlt (v 1) u) :=
      (DS.forall (((DT.mem (DT.var 0) (DT.const W)).and
        (DS.comp2 hdef_Used (DT.var 1) (DT.var 0)).not).imp
        ((DS.eq 2 0).or (DS.comp2 hdef_Wlt (DT.var 2) (DT.var 0))))).of_iff
        fun _ => by simp [and_imp]
    exact ((DT.mem (DT.var 1) (DT.const W)).and
      ((DS.comp2 hdef_Used (DT.var 0) (DT.var 1)).not.and h3)).of_iff fun _ => Iff.rfl
  let step (_ prev : ℕ) : ℕ :=
    if h : ∃ m, IsMinRem prev m then Classical.choose h else W
  have hdef_step : DT E 2 (fun v => step (v 0) (v 1)) := by
    have hex : DS E 1 (fun v => ∃ m, IsMinRem (v 0) m) :=
      (DS.comp2 hdef_IsMinRem (DT.var 1) (DT.var 0)).exists.of_iff fun _ => by simp
    refine ((DS.comp2 hdef_IsMinRem (DT.var 2) (DT.var 0)).or
      ((DS.reindex ![2] hex).not.and (DT.eq (DT.var 0) (DT.const W)))).of_iff fun v => ?_
    by_cases h : ∃ m, IsMinRem (v 2) m
    · have huniq : ∀ m₁ m₂, IsMinRem (v 2) m₁ → IsMinRem (v 2) m₂ → m₁ = m₂ := by
        intro m₁ m₂ hm₁ hm₂
        rcases hm₁.2.2 m₂ hm₂.1 hm₂.2.1 with rfl | h12; · rfl
        rcases hm₂.2.2 m₁ hm₁.1 hm₁.2.1 with rfl | h21; · rfl
        exact False.elim (Wlt_asymm h12 h21)
      have hv2 : (v ∘ ![2]) 0 = v 2 := rfl
      simp only [step, fin_comp_succ_one, hv2]
      rw [dif_pos h]
      simp only [h, not_true_eq_false, false_and, or_false]
      exact ⟨fun hv => huniq _ _ hv (Classical.choose_spec h), fun heq => by rw [heq]; exact Classical.choose_spec h⟩
    · have hv2 : (v ∘ ![2]) 0 = v 2 := rfl
      have hnot : ¬ IsMinRem (v 2) (v 0) := fun hm => h ⟨v 0, hm⟩
      simp only [step, fin_comp_succ_one, hv2]
      rw [dif_neg h]
      simp only [h, hnot, false_or, not_false_eq_true, true_and]
  obtain ⟨F, _, hF, hFrec⟩ := ord_rec hZ hω₂.1.1 hdef_step
  have hStep : ∀ t, E t ω₂ → zApp hZ F t ≠ W → IsMinRem (zRestrict hZ F t) (zApp hZ F t) := by
    intro t ht hne
    have hrec := hFrec t ht
    by_cases h : ∃ m, IsMinRem (zRestrict hZ F t) m
    · simp only [step, dif_pos h] at hrec; rw [hrec]; exact Classical.choose_spec h
    · simp only [step, dif_neg h] at hrec; exact False.elim (hne hrec)
  have hhit : ∃ t, E t ω₂ ∧ zApp hZ F t = W := by
    by_contra h; push Not at h
    obtain ⟨g, hg, happ⟩ := zMkFun hZ (a := ω₂) (b := W) (t := fun t => zApp hZ F t)
      (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))
      (fun t ht => (hStep t ht (h t ht)).1)
    have hginj : IsInjection (E := E) g ω₂ W := by
      refine (injApp hZ).mpr ⟨hg, fun t₁ t₂ h1 h2 heq => ?_⟩
      rw [happ t₁ h1, happ t₂ h2] at heq
      rcases hω₂.1.1.2.2 t₁ t₂ h1 h2 with rfl | h12 | h21
      · rfl
      · exfalso
        apply (hStep t₂ h2 (h t₂ h2)).2.1
        exact ⟨zOP hZ t₁ (zApp hZ F t₁), t₁,
          (mem_zRestrict hZ).mpr ⟨(gvIff hZ).mp (graphValue_zApp hZ hF h1), t₁, zApp hZ F t₁, h12, rfl⟩,
          by rw [heq]⟩
      · exfalso
        apply (hStep t₁ h1 (h t₁ h1)).2.1
        exact ⟨zOP hZ t₂ (zApp hZ F t₂), t₂,
          (mem_zRestrict hZ).mpr ⟨(gvIff hZ).mp (graphValue_zApp hZ hF h2), t₂, zApp hZ F t₂, h21, rfl⟩,
          by rw [heq]⟩
    exact not_inj_omega2_omega1 hZ hω hω₁ hω₂ (zInj_comp hZ ⟨g, hginj⟩ hW_inj)
  obtain ⟨δ, hδ, hFδ, hminδ⟩ := ord_min hZ hω₂.1.1 (P := fun t => zApp hZ F t = W)
    (DT.eq (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0)) (DT.const W))
    hhit
  have hne_lt : ∀ t, E t δ → zApp hZ F t ≠ W := fun t ht h => by
    rcases hminδ t (hω₂.1.1.1 δ t hδ ht) h with rfl | hδt
    · exact zIrrefl hZ _ ht
    · exact zAsymm hZ ht hδt
  have hF_mono : ∀ s t, E s t → E t δ → Wlt (zApp hZ F s) (zApp hZ F t) := by
    intro s t hst htδ
    have hsδ := hω₂.1.1.1 δ s hδ (hω₂.1.1.2.1 δ hδ t s htδ hst)
    have ht₂ := hω₂.1.1.1 δ t hδ htδ
    have hs_min := hStep s hsδ (hne_lt s (hω₂.1.1.2.1 δ hδ t s htδ hst))
    have ht_min := hStep t ht₂ (hne_lt t htδ)
    have hnotu : ¬ Used (zRestrict hZ F s) (zApp hZ F t) := by
      rintro ⟨p, u, hp, hpeq⟩
      rcases (mem_zRestrict hZ).mp hp with ⟨hpF, u', _, hu's, hpu⟩
      obtain ⟨hu_eq, _⟩ := opInj hZ (hpeq.symm.trans hpu); subst hu_eq
      have hu't : E u t := hω₂.1.1.2.1 t ht₂ s u hst hu's
      exact ht_min.2.1 ⟨p, u, (mem_zRestrict hZ).mpr ⟨hpF, u, zApp hZ F t, hu't, hpeq⟩, hpeq⟩
    rcases hs_min.2.2 (zApp hZ F t) ht_min.1 hnotu with heq | hlt
    · exfalso
      exact ht_min.2.1 ⟨zOP hZ s (zApp hZ F s), s,
        (mem_zRestrict hZ).mpr ⟨(gvIff hZ).mp (graphValue_zApp hZ hF hsδ), s, zApp hZ F s, hst, rfl⟩,
        by rw [heq]⟩
    · exact hlt
  have hF_surj : ∀ u, E u W → ∃ t, E t δ ∧ zApp hZ F t = u := by
    intro u huW
    by_contra hnot
    have hunu : ¬ Used (zRestrict hZ F δ) u := by
      rintro ⟨p, x, hp, hpeq⟩
      rcases (mem_zRestrict hZ).mp hp with ⟨hpF, x', _, hx'δ, hpx⟩
      obtain ⟨hx_eq, _⟩ := opInj hZ (hpeq.symm.trans hpx); subst hx_eq
      rw [hpeq] at hpF
      exact hnot ⟨x, hx'δ, zApp_eq hZ hF (hω₂.1.1.1 δ x hδ hx'δ) ((gvIff hZ).mpr hpF)⟩
    obtain ⟨m, hmW, hmunu, hminm⟩ := Wlt_min (P := fun v => ¬ Used (zRestrict hZ F δ) v)
      (DS.comp2 hdef_Used (DT.const (zRestrict hZ F δ)) (DT.var 0)).not ⟨u, huW, hunu⟩
    have hrec := hFrec δ hδ
    rw [hFδ] at hrec
    have hex : ∃ m', IsMinRem (zRestrict hZ F δ) m' := ⟨m, hmW, hmunu, hminm⟩
    simp only [step, dif_pos hex] at hrec
    exact zIrrefl hZ W (hrec ▸ (Classical.choose_spec hex).1)
  let invH := zSep hZ (zProd hZ (zProd hZ ω₁ ω₁) δ)
    (fun q => ∃ p t, E p (zProd hZ ω₁ ω₁) ∧ E t δ ∧ q = zOP hZ p t ∧ zApp hZ F t = zOP hZ z0 p) (by
      have body : DS E 3 (fun v =>
          E (v 1) (zProd hZ ω₁ ω₁) ∧ E (v 0) δ ∧ v 2 = zOP hZ (v 1) (v 0) ∧
          zApp hZ F (v 0) = zOP hZ z0 (v 1)) :=
        (DT.mem (DT.var 1) (DT.const (zProd hZ ω₁ ω₁))).and
          ((DT.mem (DT.var 0) (DT.const δ)).and
            ((DT.eq (DT.var 2) (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))).and
             (DT.eq (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))
               (DT.comp2 (dTOP hZ) (DT.const z0) (DT.var 1)))))
      exact body.exists.exists.of_iff fun _ => by simp)
  let invT := zSep hZ (zProd hZ (zProd hZ ω ω) δ)
    (fun q => ∃ p t, E p (zProd hZ ω ω) ∧ E t δ ∧ q = zOP hZ p t ∧ zApp hZ F t = zOP hZ z1 p) (by
      have body : DS E 3 (fun v =>
          E (v 1) (zProd hZ ω ω) ∧ E (v 0) δ ∧ v 2 = zOP hZ (v 1) (v 0) ∧
          zApp hZ F (v 0) = zOP hZ z1 (v 1)) :=
        (DT.mem (DT.var 1) (DT.const (zProd hZ ω ω))).and
          ((DT.mem (DT.var 0) (DT.const δ)).and
            ((DT.eq (DT.var 2) (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))).and
             (DT.eq (DT.comp2 (dTApp hZ) (DT.const F) (DT.var 0))
               (DT.comp2 (dTOP hZ) (DT.const z1) (DT.var 1)))))
      exact body.exists.exists.of_iff fun _ => by simp)
  have hF_inj : ∀ {s t}, E s δ → E t δ → zApp hZ F s = zApp hZ F t → s = t := by
    intro s t hs ht heq
    rcases (ord_mem_isOrd hZ hω₂.1.1 hδ).2.2 s t hs ht with rfl | hst | hts
    · rfl
    · exact False.elim (Wlt_irrefl _ (heq ▸ hF_mono s t hst ht))
    · exact False.elim (Wlt_irrefl _ (heq.symm ▸ hF_mono t s hts hs))
  have hinvH : IsFunction E invH (zProd hZ ω₁ ω₁) δ := by
    refine ⟨fun q hq => ?_, fun p hp => ?_⟩
    · rcases ((mSep hZ).mp hq).2 with ⟨p, t, hp, ht, rfl, _⟩; exact ⟨p, t, hp, ht, isOPair_zOPair hZ p t⟩
    · obtain ⟨t, ht, hFt⟩ := hF_surj (zOP hZ z0 p)
        ((mem_zBUnion hZ).mpr (Or.inl ((mProd hZ).mpr ⟨z0, p, (mem_zSing hZ).mpr rfl, hp, rfl⟩)))
      refine ⟨t, ⟨ht, (gvIff hZ).mpr ((mSep hZ).mpr
        ⟨(mProd hZ).mpr ⟨p, t, hp, ht, rfl⟩, p, t, hp, ht, rfl, hFt⟩)⟩, ?_⟩
      rintro t' ⟨ht', hgv⟩
      rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨p', t'', _, _, heq, hFt'⟩
      obtain ⟨rfl, rfl⟩ := opInj hZ heq
      exact hF_inj ht' ht (hFt'.trans hFt.symm)
  have hinvT : IsFunction E invT (zProd hZ ω ω) δ := by
    refine ⟨fun q hq => ?_, fun p hp => ?_⟩
    · rcases ((mSep hZ).mp hq).2 with ⟨p, t, hp, ht, rfl, _⟩; exact ⟨p, t, hp, ht, isOPair_zOPair hZ p t⟩
    · obtain ⟨t, ht, hFt⟩ := hF_surj (zOP hZ z1 p)
        ((mem_zBUnion hZ).mpr (Or.inr ((mProd hZ).mpr ⟨z1, p, (mem_zSing hZ).mpr rfl, hp, rfl⟩)))
      refine ⟨t, ⟨ht, (gvIff hZ).mpr ((mSep hZ).mpr
        ⟨(mProd hZ).mpr ⟨p, t, hp, ht, rfl⟩, p, t, hp, ht, rfl, hFt⟩)⟩, ?_⟩
      rintro t' ⟨ht', hgv⟩
      rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨p', t'', _, _, heq, hFt'⟩
      obtain ⟨rfl, rfl⟩ := opInj hZ heq
      exact hF_inj ht' ht (hFt'.trans hFt.symm)
  have hF_invH : ∀ p, E p (zProd hZ ω₁ ω₁) → zApp hZ F (zApp hZ invH p) = zOP hZ z0 p := by
    intro p hp
    have hgv := graphValue_zApp hZ hinvH hp
    rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨_, _, _, _, heq, hFt⟩
    obtain ⟨rfl, rfl⟩ := opInj hZ heq; exact hFt
  have hF_invT : ∀ p, E p (zProd hZ ω ω) → zApp hZ F (zApp hZ invT p) = zOP hZ z1 p := by
    intro p hp
    have hgv := graphValue_zApp hZ hinvT hp
    rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨_, _, _, _, heq, hFt⟩
    obtain ⟨rfl, rfl⟩ := opInj hZ heq; exact hFt
  have hOrd_back : ∀ {s t}, E s δ → E t δ → Wlt (zApp hZ F s) (zApp hZ F t) → E s t := by
    intro s t hs ht hw
    rcases (ord_mem_isOrd hZ hω₂.1.1 hδ).2.2 s t hs ht with rfl | hst | hts
    · exact False.elim (Wlt_irrefl _ hw)
    · exact hst
    · exact False.elim (Wlt_asymm hw (hF_mono t s hts hs))
  refine ⟨⟨δ, hδ, invH, invT, hinvH, hinvT, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j₁ j₂ hi hj12 hj2
    have hj1 := hω₁.1.1.1 j₂ j₁ hj2 hj12
    have hp1 : E (zOP hZ i j₁) (zProd hZ ω₁ ω₁) := (mProd hZ).mpr ⟨i, j₁, hi, hj1, rfl⟩
    have hp2 : E (zOP hZ i j₂) (zProd hZ ω₁ ω₁) := (mProd hZ).mpr ⟨i, j₂, hi, hj2, rfl⟩
    refine hOrd_back (appM hZ hinvH hp1) (appM hZ hinvH hp2) ?_
    rw [hF_invH _ hp1, hF_invH _ hp2]
    exact Or.inl ⟨i, j₁, i, j₂, hi, hj1, hi, hj2, rfl, rfl, Or.inr ⟨rfl, hj12⟩⟩
  · intro i₁ i₂ j₁ j₂ hi12 hi2 hj1 hj2
    have hi1 := hω₁.1.1.1 i₂ i₁ hi2 hi12
    have hp1 : E (zOP hZ i₁ j₁) (zProd hZ ω₁ ω₁) := (mProd hZ).mpr ⟨i₁, j₁, hi1, hj1, rfl⟩
    have hp2 : E (zOP hZ i₂ j₂) (zProd hZ ω₁ ω₁) := (mProd hZ).mpr ⟨i₂, j₂, hi2, hj2, rfl⟩
    refine hOrd_back (appM hZ hinvH hp1) (appM hZ hinvH hp2) ?_
    rw [hF_invH _ hp1, hF_invH _ hp2]
    exact Or.inl ⟨i₁, j₁, i₂, j₂, hi1, hj1, hi2, hj2, rfl, rfl, Or.inl hi12⟩
  · intro i j₁ j₂ hi hj12 hj2
    have hj1 := hω.1.1 j₂ j₁ hj2 hj12
    have hp1 : E (zOP hZ i j₁) (zProd hZ ω ω) := (mProd hZ).mpr ⟨i, j₁, hi, hj1, rfl⟩
    have hp2 : E (zOP hZ i j₂) (zProd hZ ω ω) := (mProd hZ).mpr ⟨i, j₂, hi, hj2, rfl⟩
    refine hOrd_back (appM hZ hinvT hp1) (appM hZ hinvT hp2) ?_
    rw [hF_invT _ hp1, hF_invT _ hp2]
    exact Or.inr (Or.inr ⟨i, j₁, i, j₂, hi, hj1, hi, hj2, rfl, rfl, Or.inr ⟨rfl, hj12⟩⟩)
  · intro i₁ i₂ j₁ j₂ hi12 hi2 hj1 hj2
    have hi1 := hω.1.1 i₂ i₁ hi2 hi12
    have hp1 : E (zOP hZ i₁ j₁) (zProd hZ ω ω) := (mProd hZ).mpr ⟨i₁, j₁, hi1, hj1, rfl⟩
    have hp2 : E (zOP hZ i₂ j₂) (zProd hZ ω ω) := (mProd hZ).mpr ⟨i₂, j₂, hi2, hj2, rfl⟩
    refine hOrd_back (appM hZ hinvT hp1) (appM hZ hinvT hp2) ?_
    rw [hF_invT _ hp1, hF_invT _ hp2]
    exact Or.inr (Or.inr ⟨i₁, j₁, i₂, j₂, hi1, hj1, hi2, hj2, rfl, rfl, Or.inl hi12⟩)
  · intro i j m n hi hj hm hn
    have hp1 : E (zOP hZ i j) (zProd hZ ω₁ ω₁) := (mProd hZ).mpr ⟨i, j, hi, hj, rfl⟩
    have hp2 : E (zOP hZ m n) (zProd hZ ω ω) := (mProd hZ).mpr ⟨m, n, hm, hn, rfl⟩
    refine hOrd_back (appM hZ hinvH hp1) (appM hZ hinvT hp2) ?_
    rw [hF_invH _ hp1, hF_invT _ hp2]
    exact Or.inr (Or.inl ⟨(mProd hZ).mpr ⟨z0, _, (mem_zSing hZ).mpr rfl, hp1, rfl⟩,
      (mProd hZ).mpr ⟨z1, _, (mem_zSing hZ).mpr rfl, hp2, rfl⟩⟩)
/-- A copy of `ω₁ ×_lex ω₁` in `ω₂` is not `Small`. -/
lemma notSmall_blocks1170 (A : ZArith E hZ ω) {H : ℕ}
    (hH : IsFunction E H (zProd hZ ω₁ ω₁) ω₂)
    (hrow : ∀ i j₁ j₂, E i ω₁ → E j₁ j₂ → E j₂ ω₁ →
      E (zApp hZ H (zOP hZ i j₁)) (zApp hZ H (zOP hZ i j₂)))
    (hsep : ∀ i₁ i₂ j₁ j₂, E i₁ i₂ → E i₂ ω₁ → E j₁ ω₁ → E j₂ ω₁ →
      E (zApp hZ H (zOP hZ i₁ j₁)) (zApp hZ H (zOP hZ i₂ j₂))) :
    ¬ Small (E := E) hZ ω ω₂ (zRange hZ H (zProd hZ ω₁ ω₁) ω₂) := by
  rintro ⟨U, hU, hthin, hcov⟩
  let Trace (i n : ℕ) : ℕ :=
    zSep hZ ω₁ (fun p => E (zApp hZ H (zOP hZ i p)) (zApp hZ U n)) (by
      exact DT.mem
        (DT.comp2 (dTApp hZ) (DT.const H)
          (DT.comp2 (dTOP hZ) (DT.const i) (DT.var 0)))
        (DT.const (zApp hZ U n)))
  have hdef_Trace : DT E 2 (fun v => Trace (v 0) (v 1)) :=
    DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const ω₁)).and
      (DT.mem
        (DT.comp2 (dTApp hZ) (DT.const H)
          (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0)))
        (DT.comp2 (dTApp hZ) (DT.const U) (DT.var 2)))).of_iff fun _ => by
      simp [Trace, mSep hZ])
  have hrows : ∀ i, E i ω₁ → ∃ n, E n ω ∧ ¬ IsCountable (E := E) ω (Trace i n) := by
    intro i hi
    by_contra h; push Not at h
    obtain ⟨fam, hfam⟩ := zImage hZ (a := ω) (t := fun n => Trace i n)
      (DT.comp2 hdef_Trace (DT.const i) (DT.var 0))
    have hfam_cnt : IsCountable (E := E) ω fam := by
      let IsMinPre (s n : ℕ) : Prop := E n ω ∧ Trace i n = s ∧ ∀ k, E k n → Trace i k ≠ s
      have hdef_mp : DS E 2 (fun v => IsMinPre (v 0) (v 1)) := by
        have h3 : DS E 2 (fun v => ∀ k, E k (v 1) → Trace i k ≠ v 0) :=
          (DS.forall ((DS.mem 0 2).imp
            (DT.eq (DT.comp2 hdef_Trace (DT.const i) (DT.var 0)) (DT.var 1)).not)).of_iff
            fun _ => by simp
        exact ((DT.mem (DT.var 1) (DT.const ω)).and
          ((DT.eq (DT.comp2 hdef_Trace (DT.const i) (DT.var 1)) (DT.var 0)).and h3)).of_iff
          fun _ => Iff.rfl
      let mp := zSep hZ (zProd hZ fam ω) (fun q => ∃ s n, E s fam ∧ E n ω ∧ q = zOP hZ s n ∧ IsMinPre s n) (by
        have body : DS E 3 (fun v => E (v 1) fam ∧ E (v 0) ω ∧ v 2 = zOP hZ (v 1) (v 0) ∧ IsMinPre (v 1) (v 0)) :=
          (DT.mem (DT.var 1) (DT.const fam)).and
            ((DT.mem (DT.var 0) (DT.const ω)).and
              ((DT.eq (DT.var 2) (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))).and
               (DS.comp2 hdef_mp (DT.var 1) (DT.var 0))))
        exact body.exists.exists.of_iff fun _ => by simp)
      refine ⟨mp, ⟨fun q hq => ?_, fun s hs => ?_⟩, fun s₁ s₂ n _ _ h1 h2 => ?_⟩
      · rcases ((mSep hZ).mp hq).2 with ⟨s, n, hs, hn, rfl, _⟩; exact ⟨s, n, hs, hn, isOPair_zOPair hZ s n⟩
      · obtain ⟨n₀, hn₀, heq₀⟩ := (hfam s).mp hs
        obtain ⟨n, hn, heqn, hmin⟩ := ord_min hZ hω.1 (P := fun n => Trace i n = s)
          (DT.eq (DT.comp2 hdef_Trace (DT.const i) (DT.var 0)) (DT.const s))
          ⟨n₀, hn₀, heq₀.symm⟩
        have hmp : IsMinPre s n := ⟨hn, heqn, fun k hkn hkeq => by
          rcases hmin k (hω.1.1 n k hn hkn) hkeq with rfl | hnk
          · exact zIrrefl hZ _ hkn
          · exact zAsymm hZ hkn hnk⟩
        refine ⟨n, ⟨hn, (gvIff hZ).mpr ((mSep hZ).mpr
          ⟨(mProd hZ).mpr ⟨s, n, hs, hn, rfl⟩, s, n, hs, hn, rfl, hmp⟩)⟩, ?_⟩
        rintro n' ⟨hn', hgv⟩
        rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨_, _, _, _, heq, hmp'⟩
        obtain ⟨rfl, rfl⟩ := opInj hZ heq
        rcases hω.1.2.2 n' n hn' hn with rfl | h12 | h21
        · rfl
        · exact False.elim (hmp.2.2 n' h12 hmp'.2.1)
        · exact False.elim (hmp'.2.2 n h21 hmp.2.1)
      · rcases ((mSep hZ).mp ((gvIff hZ).mp h1)).2 with ⟨_, _, _, _, heq1, _, hs1, _⟩
        obtain ⟨rfl, rfl⟩ := opInj hZ heq1
        rcases ((mSep hZ).mp ((gvIff hZ).mp h2)).2 with ⟨_, _, _, _, heq2, _, hs2, _⟩
        obtain ⟨rfl, rfl⟩ := opInj hZ heq2
        exact hs1.symm.trans hs2
    have hU_cnt := countable_union hZ hω hω₁ hω₂ A hfam_cnt (fun s hs => by
      obtain ⟨n, hn, rfl⟩ := (hfam s).mp hs; exact h n hn)
    have hsub : IsSubset E ω₁ (zUnion hZ fam) := fun p hp => by
      have hm : E (zApp hZ H (zOP hZ i p)) (zRange hZ H (zProd hZ ω₁ ω₁) ω₂) :=
        (mem_zRange hZ hH).mpr ⟨zOP hZ i p, (mProd hZ).mpr ⟨i, p, hi, hp, rfl⟩, rfl⟩
      obtain ⟨n, hn, hinU⟩ := hcov _ hm
      exact (mem_zUnion hZ).mpr ⟨Trace i n, (hfam _).mpr ⟨n, hn, rfl⟩, (mSep hZ).mpr ⟨hp, hinU⟩⟩
    exact not_inj_omega1_omega hZ hω hω₁ hω₂ (countable_subset hZ hω hω₁ hω₂ hsub hU_cnt)
  have hexcl : ∀ {i j n}, E i j → E j ω₁ → E n ω →
      ¬ IsCountable (E := E) ω (Trace i n) → ¬ IsCountable (E := E) ω (Trace j n) → False := by
    intro i j n hij hj hn hni hnj
    have hi := hω₁.1.1.1 j i hj hij
    have hne : ∃ q, E q (Trace j n) := by
      by_contra he; push Not at he
      apply hnj
      have hte : Trace j n = zEmpty hZ := zExt hZ fun x =>
        ⟨fun hx => False.elim (he x hx), fun hx => False.elim (not_mem_zEmpty hZ x hx)⟩
      exact hte ▸ countable_empty hZ hω hω₁ hω₂
    obtain ⟨q, hq⟩ := hne
    rcases (mSep hZ).mp hq with ⟨hqω₁, hqU⟩
    obtain ⟨g, hg, happ⟩ := zMkFun hZ (a := Trace i n) (b := zInter hZ (zApp hZ U n) (zApp hZ H (zOP hZ j q)))
      (t := fun p => zApp hZ H (zOP hZ i p))
      (DT.comp2 (dTApp hZ) (DT.const H)
        (DT.comp2 (dTOP hZ) (DT.const i) (DT.var 0)))
      (fun p hp => by
        rcases (mSep hZ).mp hp with ⟨hpω₁, hpU⟩
        exact (mem_zInter hZ).mpr ⟨hpU, hsep i j p q hij hj hpω₁ hqω₁⟩)
    have hginj : IsInjection (E := E) g (Trace i n) (zInter hZ (zApp hZ U n) (zApp hZ H (zOP hZ j q))) := by
      refine (injApp hZ).mpr ⟨hg, fun p₁ p₂ h1 h2 heq => ?_⟩
      rw [happ p₁ h1, happ p₂ h2] at heq
      have hp₁ := ((mSep hZ).mp h1).1
      have hp₂ := ((mSep hZ).mp h2).1
      rcases hω₁.1.1.2.2 p₁ p₂ hp₁ hp₂ with rfl | h12 | h21
      · rfl
      · exact False.elim (zIrrefl hZ _ (heq ▸ hrow i p₁ p₂ hi h12 hp₂))
      · exact False.elim (zIrrefl hZ _ (heq.symm ▸ hrow i p₂ p₁ hi h21 hp₁))
    exact hni (zInj_comp hZ ⟨g, hginj⟩ (hthin n hn _ hqU))
  let IsMinRow (i n : ℕ) : Prop :=
    E n ω ∧ ¬ IsCountable (E := E) ω (Trace i n) ∧ ∀ k, E k n → IsCountable (E := E) ω (Trace i k)
  have hdef_mr : DS E 2 (fun v => IsMinRow (v 0) (v 1)) := by
    have h3 : DS E 2 (fun v => ∀ k, E k (v 1) → IsCountable (E := E) ω (Trace (v 0) k)) :=
      (DS.forall ((DS.mem 0 2).imp
        (DS.comp1 (def_IsCountable hZ (ω := ω))
          (DT.comp2 hdef_Trace (DT.var 1) (DT.var 0))))).of_iff fun _ => by simp
    exact ((DT.mem (DT.var 1) (DT.const ω)).and
      ((DS.comp1 (def_IsCountable hZ (ω := ω))
        (DT.comp2 hdef_Trace (DT.var 0) (DT.var 1))).not.and h3)).of_iff fun _ => Iff.rfl
  let rmap := zSep hZ (zProd hZ ω₁ ω) (fun q => ∃ i n, E i ω₁ ∧ E n ω ∧ q = zOP hZ i n ∧ IsMinRow i n) (by
    have body : DS E 3 (fun v => E (v 1) ω₁ ∧ E (v 0) ω ∧ v 2 = zOP hZ (v 1) (v 0) ∧ IsMinRow (v 1) (v 0)) :=
      (DT.mem (DT.var 1) (DT.const ω₁)).and
        ((DT.mem (DT.var 0) (DT.const ω)).and
          ((DT.eq (DT.var 2) (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))).and
           (DS.comp2 hdef_mr (DT.var 1) (DT.var 0))))
    exact body.exists.exists.of_iff fun _ => by simp)
  have hrmap : IsInjection (E := E) rmap ω₁ ω := by
    refine ⟨⟨fun q hq => ?_, fun i hi => ?_⟩, fun i j n hi hj h1 h2 => ?_⟩
    · rcases ((mSep hZ).mp hq).2 with ⟨i, n, hi, hn, rfl, _⟩; exact ⟨i, n, hi, hn, isOPair_zOPair hZ i n⟩
    · obtain ⟨n, hn, hnc, hmin⟩ := ord_min hZ hω.1
        (P := fun n => ¬ IsCountable (E := E) ω (Trace i n))
        (DS.comp1 (def_IsCountable hZ (ω := ω)) (DT.comp2 hdef_Trace (DT.const i) (DT.var 0))).not
        (hrows i hi)
      have hmr : IsMinRow i n := ⟨hn, hnc, fun k hkn => by
        by_contra hkc
        rcases hmin k (hω.1.1 n k hn hkn) hkc with rfl | hnk
        · exact zIrrefl hZ _ hkn
        · exact zAsymm hZ hkn hnk⟩
      refine ⟨n, ⟨hn, (gvIff hZ).mpr ((mSep hZ).mpr
        ⟨(mProd hZ).mpr ⟨i, n, hi, hn, rfl⟩, i, n, hi, hn, rfl, hmr⟩)⟩, ?_⟩
      rintro n' ⟨hn', hgv⟩
      rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨_, _, _, _, heq, hmr'⟩
      obtain ⟨rfl, rfl⟩ := opInj hZ heq
      rcases hω.1.2.2 n' n hn' hn with rfl | h12 | h21
      · rfl
      · exact False.elim (hmr'.2.1 (hmr.2.2 n' h12))
      · exact False.elim (hmr.2.1 (hmr'.2.2 n h21))
    · rcases ((mSep hZ).mp ((gvIff hZ).mp h1)).2 with ⟨_, _, _, hn, heq1, hmr1⟩
      obtain ⟨rfl, rfl⟩ := opInj hZ heq1
      rcases ((mSep hZ).mp ((gvIff hZ).mp h2)).2 with ⟨_, _, _, _, heq2, hmr2⟩
      obtain ⟨rfl, rfl⟩ := opInj hZ heq2
      rcases hω₁.1.1.2.2 i j hi hj with rfl | hij | hji
      · rfl
      · exact False.elim (hexcl hij hj hn hmr1.2.1 hmr2.2.1)
      · exact False.elim (hexcl hji hi hn hmr2.2.1 hmr1.2.1)
  exact not_inj_omega1_omega hZ hω hω₁ hω₂ ⟨rmap, hrmap⟩
end Layer5B
section Layer6
variable {E : Membership} (hZ : ModelsZFC E)
variable {ω ω₁ ω₂ : ℕ} (hω : IsOmega E ω) (hω₁ : IsNextCardinal E ω ω₁)
  (hω₂ : IsNextCardinal E ω₁ ω₂)
include hZ hω hω₁ hω₂
omit hω hω₁ hω₂ in
noncomputable def zFst (p : ℕ) : ℕ :=
  if h : ∃ a b, p = zOP hZ a b then Classical.choose h else zEmpty hZ
omit hω hω₁ hω₂ in
noncomputable def zSnd (p : ℕ) : ℕ :=
  if h : ∃ a b, p = zOP hZ a b then Classical.choose (Classical.choose_spec h) else zEmpty hZ
omit hω hω₁ hω₂ in
lemma zFst_op (a b : ℕ) : zFst hZ (zOP hZ a b) = a := by
  have h : ∃ a' b', zOP hZ a b = zOP hZ a' b' := ⟨a, b, rfl⟩
  simp only [zFst, dif_pos h]
  rcases Classical.choose_spec h with ⟨_, heq⟩
  exact (opInj hZ heq).1.symm
omit hω hω₁ hω₂ in
lemma zSnd_op (a b : ℕ) : zSnd hZ (zOP hZ a b) = b := by
  have h : ∃ a' b', zOP hZ a b = zOP hZ a' b' := ⟨a, b, rfl⟩
  simp only [zSnd, dif_pos h]
  exact (opInj hZ (Classical.choose_spec (Classical.choose_spec h))).2.symm
omit hω hω₁ hω₂ in
lemma defT_zFst : DT E 1 (fun v => zFst hZ (v 0)) := by
  have hex : DS E 1 (fun v => ∃ a b, v 0 = zOP hZ a b) :=
    (DT.eq (DT.var 2) (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))).exists.exists.of_iff
      fun _ => by simp
  have hmatch : DS E 2 (fun v => ∃ b, v 1 = zOP hZ (v 0) b) :=
    (DT.eq (DT.var 2) (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))).exists.of_iff
      fun _ => by simp
  refine (hmatch.or ((DS.reindex ![1] hex).not.and
    (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))).of_iff fun v => ?_
  by_cases h : ∃ a b, v 1 = zOP hZ a b
  · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
    simp only [zFst, fin_comp_succ_zero, hv1]
    rw [dif_pos h]
    simp only [h, not_true_eq_false, false_and, or_false]
    rcases Classical.choose_spec h with ⟨b₀, heq₀⟩
    exact ⟨fun ⟨_, heq⟩ => (opInj hZ (heq.symm.trans heq₀)).1, fun heq => by rw [heq]; exact ⟨b₀, heq₀⟩⟩
  · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
    have hnot : ¬ (∃ b, v 1 = zOP hZ (v 0) b) := fun ⟨b, heq⟩ => h ⟨v 0, b, heq⟩
    simp only [zFst, fin_comp_succ_zero, hv1]
    rw [dif_neg h]
    simp only [h, hnot, false_or, not_false_eq_true, true_and]
omit hω hω₁ hω₂ in
lemma defT_zSnd : DT E 1 (fun v => zSnd hZ (v 0)) := by
  have hex : DS E 1 (fun v => ∃ a b, v 0 = zOP hZ a b) :=
    (DT.eq (DT.var 2) (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))).exists.exists.of_iff
      fun _ => by simp
  have hmatch : DS E 2 (fun v => ∃ a, v 1 = zOP hZ a (v 0)) :=
    (DT.eq (DT.var 2) (DT.comp2 (dTOP hZ) (DT.var 0) (DT.var 1))).exists.of_iff
      fun _ => by simp
  refine (hmatch.or ((DS.reindex ![1] hex).not.and
    (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))).of_iff fun v => ?_
  by_cases h : ∃ a b, v 1 = zOP hZ a b
  · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
    simp only [zSnd, fin_comp_succ_zero, hv1]
    rw [dif_pos h]
    simp only [h, not_true_eq_false, false_and, or_false]
    have heq₀ := Classical.choose_spec (Classical.choose_spec h)
    exact ⟨fun ⟨_, heq⟩ => (opInj hZ (heq.symm.trans heq₀)).2, fun heq => by rw [heq]; exact ⟨_, heq₀⟩⟩
  · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
    have hnot : ¬ (∃ a, v 1 = zOP hZ a (v 0)) := fun ⟨a, heq⟩ => h ⟨a, v 0, heq⟩
    simp only [zSnd, fin_comp_succ_zero, hv1]
    rw [dif_neg h]
    simp only [h, hnot, false_or, not_false_eq_true, true_and]
/-- Countable image of a countable set under any definable term. -/
lemma countable_image {I : ℕ} (hI : IsCountable (E := E) ω I)
    {t : ℕ → ℕ} (ht : DT E 1 (fun v => t (v 0))) :
    ∃ img, (∀ y, E y img ↔ ∃ x, E x I ∧ y = t x) ∧ IsCountable (E := E) ω img := by
  obtain ⟨img, himg⟩ := zImage hZ (a := I) ht
  rcases hI with ⟨e, he⟩
  let IsMinPre (y n : ℕ) : Prop :=
    E n ω ∧ (∃ x, E x I ∧ zApp hZ e x = n ∧ t x = y) ∧
    ∀ k, E k n → ¬ ∃ x, E x I ∧ zApp hZ e x = k ∧ t x = y
  have hdef_mp : DS E 2 (fun v => IsMinPre (v 0) (v 1)) := by
    let Hex (n y : ℕ) : Prop := ∃ x, E x I ∧ zApp hZ e x = n ∧ t x = y
    have hex : DS E 2 (fun v => Hex (v 0) (v 1)) :=
      ((DT.mem (DT.var 0) (DT.const I)).and
        ((DT.eq (DT.comp2 (dTApp hZ) (DT.const e) (DT.var 0)) (DT.var 1)).and
         (DT.eq (DT.comp1 ht (DT.var 0)) (DT.var 2)))).exists.of_iff fun _ => by simp [Hex]
    have h3 : DS E 2 (fun v => ∀ k, E k (v 1) → ¬ Hex k (v 0)) :=
      (DS.forall ((DS.mem 0 2).imp
        (DS.comp2 hex (DT.var 0) (DT.var 1)).not)).of_iff fun _ => by simp
    exact ((DT.mem (DT.var 1) (DT.const ω)).and
      ((DS.comp2 hex (DT.var 1) (DT.var 0)).and h3)).of_iff fun _ => Iff.rfl
  let mp := zSep hZ (zProd hZ img ω) (fun q => ∃ y n, E y img ∧ E n ω ∧ q = zOP hZ y n ∧ IsMinPre y n) (by
    have body : DS E 3 (fun v => E (v 1) img ∧ E (v 0) ω ∧ v 2 = zOP hZ (v 1) (v 0) ∧ IsMinPre (v 1) (v 0)) :=
      (DT.mem (DT.var 1) (DT.const img)).and
        ((DT.mem (DT.var 0) (DT.const ω)).and
          ((DT.eq (DT.var 2) (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))).and
           (DS.comp2 hdef_mp (DT.var 1) (DT.var 0))))
    exact body.exists.exists.of_iff fun _ => by simp)
  refine ⟨img, himg, mp, ⟨fun q hq => ?_, fun y hy => ?_⟩, fun y₁ y₂ n _ _ h1 h2 => ?_⟩
  · rcases ((mSep hZ).mp hq).2 with ⟨y, n, hy, hn, rfl, _⟩; exact ⟨y, n, hy, hn, isOPair_zOPair hZ y n⟩
  · obtain ⟨x₀, hx₀, rfl⟩ := (himg y).mp hy
    have hexN : ∃ n, E n ω ∧ ∃ x, E x I ∧ zApp hZ e x = n ∧ t x = t x₀ :=
      ⟨zApp hZ e x₀, appM hZ he.1 hx₀, x₀, hx₀, rfl, rfl⟩
    obtain ⟨n, hn, hexn, hmin⟩ := ord_min hZ hω.1
      (P := fun n => ∃ x, E x I ∧ zApp hZ e x = n ∧ t x = t x₀)
      (((DT.mem (DT.var 0) (DT.const I)).and
        ((DT.eq (DT.comp2 (dTApp hZ) (DT.const e) (DT.var 0)) (DT.var 1)).and
         (DT.eq (DT.comp1 ht (DT.var 0)) (DT.const (t x₀))))).exists.of_iff fun _ => by simp) hexN
    have hmp : IsMinPre (t x₀) n := ⟨hn, hexn, fun k hkn hexk => by
      rcases hmin k (hω.1.1 n k hn hkn) hexk with rfl | hnk
      · exact zIrrefl hZ _ hkn
      · exact zAsymm hZ hkn hnk⟩
    refine ⟨n, ⟨hn, (gvIff hZ).mpr ((mSep hZ).mpr
      ⟨(mProd hZ).mpr ⟨t x₀, n, hy, hn, rfl⟩, t x₀, n, hy, hn, rfl, hmp⟩)⟩, ?_⟩
    rintro n' ⟨hn', hgv⟩
    rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨_, _, _, _, heq, hmp'⟩
    obtain ⟨rfl, rfl⟩ := opInj hZ heq
    rcases hω.1.2.2 n' n hn' hn with rfl | h12 | h21
    · rfl
    · exact False.elim (hmp.2.2 n' h12 hmp'.2.1)
    · exact False.elim (hmp'.2.2 n h21 hmp.2.1)
  · rcases ((mSep hZ).mp ((gvIff hZ).mp h1)).2 with ⟨_, _, _, _, heq1, _, ⟨x₁, hx₁, he1, ht1⟩, _⟩
    obtain ⟨rfl, rfl⟩ := opInj hZ heq1
    rcases ((mSep hZ).mp ((gvIff hZ).mp h2)).2 with ⟨_, _, _, _, heq2, _, ⟨x₂, hx₂, he2, ht2⟩, _⟩
    obtain ⟨rfl, rfl⟩ := opInj hZ heq2
    have hx : x₁ = x₂ := ((injApp hZ).mp he).2 x₁ x₂ hx₁ hx₂ (he1.trans he2.symm)
    rw [← ht1, hx, ht2]
lemma zSub_exists (A : ZArith E hZ ω) {a b : ℕ} (ha : E a ω) (hb : E b ω) (hab : a = b ∨ E a b) :
    ∃! d, E d ω ∧ zAdd hZ A a d = b := by
  have hex : ∃ d, E d ω ∧ zAdd hZ A a d = b := by
    have hP : DS E 1 (fun v => (a = v 0 ∨ E a (v 0)) → ∃ d, E d ω ∧ zAdd hZ A a d = v 0) :=
      (((DT.eq (DT.const a) (DT.var 0)).or
        (DT.mem (DT.const a) (DT.var 0))).imp
        (((DT.mem (DT.var 0) (DT.const ω)).and
          (DT.eq (DT.comp2 (defT_zAdd hZ A) (DT.const a) (DT.var 0)) (DT.var 1))).exists.of_iff
          fun _ => by simp))
    refine omega_ind hZ hω (P := fun b => (a = b ∨ E a b) → ∃ d, E d ω ∧ zAdd hZ A a d = b) hP
      (fun h => ?_) (fun k hk ih h => ?_) b hb hab
    · rcases h with rfl | hlt
      · exact ⟨zEmpty hZ, zEmpty_mem_omega hZ hω, A.add_zero _ ha⟩
      · exact False.elim (not_mem_zEmpty hZ a hlt)
    · rcases h with rfl | hlt
      · exact ⟨zEmpty hZ, zEmpty_mem_omega hZ hω, A.add_zero _ (zSucc_mem_omega hZ hω hk)⟩
      · rcases (mSucc hZ).mp hlt with hak | rfl
        · obtain ⟨d, hd, hadd⟩ := ih (Or.inr hak)
          exact ⟨zSucc hZ d, zSucc_mem_omega hZ hω hd, by rw [zAdd, A.add_succ a d ha hd, ← zAdd, hadd]⟩
        · obtain ⟨d, hd, hadd⟩ := ih (Or.inl rfl)
          exact ⟨zSucc hZ d, zSucc_mem_omega hZ hω hd, by rw [zAdd, A.add_succ a d ha hd, ← zAdd, hadd]⟩
  obtain ⟨d, hd, hadd⟩ := hex
  exact ⟨d, ⟨hd, hadd⟩, fun d' ⟨hd', hadd'⟩ => zAdd_inj_right hZ hω A ha hd' hd (hadd'.trans hadd.symm)⟩
noncomputable def zSub (A : ZArith E hZ ω) (b a : ℕ) : ℕ :=
  if h : ∃! d, E d ω ∧ zAdd hZ A a d = b then Classical.choose h.exists else zEmpty hZ
lemma zSub_spec (A : ZArith E hZ ω) {a b : ℕ} (ha : E a ω) (hb : E b ω) (hab : a = b ∨ E a b) :
    E (zSub hZ A b a) ω ∧ zAdd hZ A a (zSub hZ A b a) = b := by
  have h := zSub_exists hZ hω hω₁ hω₂ A ha hb hab
  simp only [zSub, dif_pos h]
  exact Classical.choose_spec h.exists
lemma zSub_eq_of_add (A : ZArith E hZ ω) {a d : ℕ} (ha : E a ω) (hd : E d ω) :
    zSub hZ A (zAdd hZ A a d) a = d := by
  have h := zSub_exists hZ hω hω₁ hω₂ A ha (zAdd_mem hZ hω A ha hd) (zAdd_le_left hZ hω A ha hd)
  simp only [zSub, dif_pos h]
  exact h.unique (Classical.choose_spec h.exists) ⟨hd, rfl⟩
omit hω hω₁ hω₂ in
lemma defT_zSub (A : ZArith E hZ ω) : DT E 2 (fun v => zSub hZ A (v 0) (v 1)) := by
  have hex : DS E 2 (fun v => ∃! d, E d ω ∧ zAdd hZ A (v 1) d = v 0) := by
    have h1 : DS E 3 (fun v => E (v 0) ω ∧ zAdd hZ A (v 2) (v 0) = v 1) :=
      (DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.comp2 (defT_zAdd hZ A) (DT.var 2) (DT.var 0)) (DT.var 1))
    have hu : DS E 4 (fun v => (E (v 0) ω ∧ zAdd hZ A (v 3) (v 0) = v 2) → v 0 = v 1) :=
      ((DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.comp2 (defT_zAdd hZ A) (DT.var 3) (DT.var 0)) (DT.var 2))).imp
        (DS.eq 0 1)
    exact (h1.and hu.forall).exists.of_iff fun _ => by simp [ExistsUnique]
  refine (((DS.reindex ![1, 2] hex).and
      ((DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.comp2 (defT_zAdd hZ A) (DT.var 2) (DT.var 0)) (DT.var 1)))).or
    ((DS.reindex ![1, 2] hex).not.and
      (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))).of_iff fun v => ?_
  by_cases h : ∃! d, E d ω ∧ zAdd hZ A (v 2) d = v 1
  · have hr : (v ∘ ![1, 2]) 0 = v 1 ∧ (v ∘ ![1, 2]) 1 = v 2 := ⟨rfl, rfl⟩
    simp only [zSub, fin_comp_succ_zero, fin_comp_succ_one, hr.1, hr.2]
    rw [dif_pos h]
    simp only [h, true_and, not_true_eq_false, false_and, or_false]
    exact ⟨fun hv => h.unique hv (Classical.choose_spec h.exists),
           fun heq => by rw [heq]; exact Classical.choose_spec h.exists⟩
  · have hr : (v ∘ ![1, 2]) 0 = v 1 ∧ (v ∘ ![1, 2]) 1 = v 2 := ⟨rfl, rfl⟩
    simp only [zSub, fin_comp_succ_zero, fin_comp_succ_one, hr.1, hr.2]
    rw [dif_neg h]
    simp only [h, false_and, not_false_eq_true, true_and, false_or]
/-- Internal lists over `ω₁`: pairs `⟨n, f⟩` with `n ∈ ω` and `f : n →_E ω₁`. -/
noncomputable def zLists (ω ω₁ : ℕ) : ℕ :=
  zSep hZ (zProd hZ ω (zPow hZ (zProd hZ ω ω₁)))
    (fun l => ∃ n f, E n ω ∧ IsFunction E f n ω₁ ∧ l = zOP hZ n f) (by
      have body : DS E 3 (fun v => E (v 1) ω ∧ IsFunction E (v 0) (v 1) ω₁ ∧ v 2 = zOP hZ (v 1) (v 0)) :=
        (DT.mem (DT.var 1) (DT.const ω)).and
          ((DS.comp3 def_IsFunction (DT.var 0) (DT.var 1) (DT.const ω₁)).and
           (DT.eq (DT.var 2) (DT.comp2 (dTOP hZ) (DT.var 1) (DT.var 0))))
      exact body.exists.exists.of_iff fun _ => by simp)
lemma mem_zLists {l : ℕ} :
    E l (zLists hZ ω ω₁) ↔ ∃ n f, E n ω ∧ IsFunction E f n ω₁ ∧ l = zOP hZ n f := by
  rw [zLists, mSep hZ]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨n, f, hn, hf, rfl⟩
  refine (mProd hZ).mpr ⟨n, f, hn, (mem_zPow hZ).mpr fun p hp => ?_, rfl⟩
  obtain ⟨k, y, hk, hy, hop⟩ := hf.1 p hp
  exact (mProd hZ).mpr ⟨k, y, hω.1.1 n k hn hk, hy, zOPair_unique hZ hop⟩
noncomputable def zNil : ℕ := zOP hZ (zEmpty hZ) (zEmpty hZ)
lemma zNil_mem : E (zNil hZ) (zLists hZ ω ω₁) :=
  (mem_zLists hZ hω hω₁ hω₂).mpr ⟨zEmpty hZ, zEmpty hZ, zEmpty_mem_omega hZ hω,
    ⟨fun _ h => False.elim (not_mem_zEmpty hZ _ h), fun _ h => False.elim (not_mem_zEmpty hZ _ h)⟩, rfl⟩
noncomputable def zSnoc (l v : ℕ) : ℕ :=
  zOP hZ (zSucc hZ (zFst hZ l)) (zBUnion hZ (zSnd hZ l) (zSing hZ (zOP hZ (zFst hZ l) v)))
omit hω hω₁ hω₂ in
lemma defT_zSnoc : DT E 2 (fun v => zSnoc hZ (v 0) (v 1)) :=
  DT.comp2 (dTOP hZ)
    (DT.comp1 (defT_zSucc hZ) (DT.comp1 (defT_zFst hZ) (DT.var 0)))
    (DT.comp2 (defT_zBUnion hZ) (DT.comp1 (defT_zSnd hZ) (DT.var 0))
      (DT.comp1 (defT_zSing hZ)
        (DT.comp2 (dTOP hZ) (DT.comp1 (defT_zFst hZ) (DT.var 0)) (DT.var 1))))
lemma zSnoc_mem {l v : ℕ} (hl : E l (zLists hZ ω ω₁)) (hv : E v ω₁) :
    E (zSnoc hZ l v) (zLists hZ ω ω₁) := by
  obtain ⟨n, f, hn, hf, rfl⟩ := (mem_zLists hZ hω hω₁ hω₂).mp hl
  rw [mem_zLists hZ hω hω₁ hω₂]
  refine ⟨zSucc hZ n, zBUnion hZ f (zSing hZ (zOP hZ n v)), zSucc_mem_omega hZ hω hn, ⟨?_, ?_⟩, by
    simp [zSnoc, zFst_op hZ, zSnd_op hZ]⟩
  · intro p hp
    rcases (mem_zBUnion hZ).mp hp with h1 | h2
    · obtain ⟨k, y, hk, hy, hop⟩ := hf.1 p h1
      exact ⟨k, y, (mSucc hZ).mpr (Or.inl hk), hy, hop⟩
    · rw [mem_zSing hZ] at h2; subst h2
      exact ⟨n, v, (mSucc hZ).mpr (Or.inr rfl), hv, isOPair_zOPair hZ n v⟩
  · intro k hk
    rcases (mSucc hZ).mp hk with hkn | rfl
    · obtain ⟨y, ⟨hy, hgv⟩, hu⟩ := hf.2 k hkn
      refine ⟨y, ⟨hy, (gvIff hZ).mpr ((mem_zBUnion hZ).mpr (Or.inl ((gvIff hZ).mp hgv)))⟩, ?_⟩
      rintro y' ⟨hy', hgv'⟩
      rcases (mem_zBUnion hZ).mp ((gvIff hZ).mp hgv') with h1 | h2
      · exact hu y' ⟨hy', (gvIff hZ).mpr h1⟩
      · rw [mem_zSing hZ] at h2
        exact False.elim (zIrrefl hZ _ ((opInj hZ h2).1 ▸ hkn))
    · refine ⟨v, ⟨hv, (gvIff hZ).mpr ((mem_zBUnion hZ).mpr (Or.inr ((mem_zSing hZ).mpr rfl)))⟩, ?_⟩
      rintro y' ⟨_, hgv'⟩
      rcases (mem_zBUnion hZ).mp ((gvIff hZ).mp hgv') with h1 | h2
      · obtain ⟨k', _, hk'n, _, hop⟩ := hf.1 _ h1
        obtain ⟨rfl, _⟩ := opInj hZ (zOPair_unique hZ hop)
        exact False.elim (zIrrefl hZ _ hk'n)
      · rw [mem_zSing hZ] at h2; exact (opInj hZ h2).2
/-- Internal membership of a letter `v` in a list `l`. -/
def lMem (v l : ℕ) : Prop :=
  ∃ k, E k (zFst hZ l) ∧ zApp hZ (zSnd hZ l) k = v
omit hω hω₁ hω₂ in
lemma def_lMem : DS E 2 (fun v => lMem hZ (v 0) (v 1)) :=
  ((DT.mem (DT.var 0) (DT.comp1 (defT_zFst hZ) (DT.var 2))).and
   (DT.eq (DT.comp2 (dTApp hZ) (DT.comp1 (defT_zSnd hZ) (DT.var 2)) (DT.var 0))
     (DT.var 1))).exists.of_iff fun _ => by simp [lMem]
lemma lMem_zSnoc {l v w : ℕ} (hl : E l (zLists hZ ω ω₁)) (hv : E v ω₁) :
    lMem hZ w (zSnoc hZ l v) ↔ lMem hZ w l ∨ w = v := by
  obtain ⟨n, f, hn, hf, rfl⟩ := (mem_zLists hZ hω hω₁ hω₂).mp hl
  have hsn := (mem_zLists hZ hω hω₁ hω₂).mp (zSnoc_mem hZ hω hω₁ hω₂ hl hv)
  have hf' : IsFunction E (zBUnion hZ f (zSing hZ (zOP hZ n v))) (zSucc hZ n) ω₁ := by
    obtain ⟨n', f', _, hf', heq⟩ := hsn
    simp only [zSnoc, zFst_op hZ, zSnd_op hZ] at heq
    obtain ⟨rfl, rfl⟩ := opInj hZ heq; exact hf'
  simp only [lMem, zSnoc, zFst_op hZ, zSnd_op hZ]
  constructor
  · rintro ⟨k, hk, hval⟩
    rcases (mSucc hZ).mp hk with hkn | rfl
    · left; refine ⟨k, hkn, ?_⟩
      have h1 : zApp hZ (zBUnion hZ f (zSing hZ (zOP hZ n v))) k = zApp hZ f k :=
        zApp_eq hZ hf' hk ((gvIff hZ).mpr ((mem_zBUnion hZ).mpr (Or.inl ((gvIff hZ).mp (graphValue_zApp hZ hf hkn)))))
      exact h1.symm.trans hval
    · right
      have h1 : zApp hZ (zBUnion hZ f (zSing hZ (zOP hZ k v))) k = v :=
        zApp_eq hZ hf' hk ((gvIff hZ).mpr ((mem_zBUnion hZ).mpr (Or.inr ((mem_zSing hZ).mpr rfl))))
      exact hval.symm.trans h1
  · rintro (⟨k, hkn, rfl⟩ | rfl)
    · refine ⟨k, (mSucc hZ).mpr (Or.inl hkn), ?_⟩
      exact zApp_eq hZ hf' ((mSucc hZ).mpr (Or.inl hkn))
        ((gvIff hZ).mpr ((mem_zBUnion hZ).mpr (Or.inl ((gvIff hZ).mp (graphValue_zApp hZ hf hkn)))))
    · refine ⟨n, (mSucc hZ).mpr (Or.inr rfl), ?_⟩
      exact zApp_eq hZ hf' ((mSucc hZ).mpr (Or.inr rfl))
        ((gvIff hZ).mpr ((mem_zBUnion hZ).mpr (Or.inr ((mem_zSing hZ).mpr rfl))))
/-- Internal concatenation `zAppend A l₁ l₂` of two lists in `zLists`. -/
noncomputable def zAppend (ω₁ : ℕ) (A : ZArith E hZ ω) (l₁ l₂ : ℕ) : ℕ :=
  let n₁ := zFst hZ l₁
  let n₂ := zFst hZ l₂
  let f₁ := zSnd hZ l₁
  let f₂ := zSnd hZ l₂
  let seq := zSep hZ (zProd hZ ω ω₁)
    (fun p => (∃ k, E k n₁ ∧ p = zOP hZ k (zApp hZ f₁ k)) ∨
              (∃ j, E j n₂ ∧ p = zOP hZ (zAdd hZ A n₁ j) (zApp hZ f₂ j))) (by
      have r1 : DS E 1 (fun v => ∃ k, E k n₁ ∧ v 0 = zOP hZ k (zApp hZ f₁ k)) :=
        ((DT.mem (DT.var 0) (DT.const n₁)).and
          (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
            (DT.comp2 (dTApp hZ) (DT.const f₁) (DT.var 0))))).exists.of_iff fun _ => by simp
      have r2 : DS E 1 (fun v => ∃ j, E j n₂ ∧ v 0 = zOP hZ (zAdd hZ A n₁ j) (zApp hZ f₂ j)) :=
        ((DT.mem (DT.var 0) (DT.const n₂)).and
          (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ)
            (DT.comp2 (defT_zAdd hZ A) (DT.const n₁) (DT.var 0))
            (DT.comp2 (dTApp hZ) (DT.const f₂) (DT.var 0))))).exists.of_iff fun _ => by simp
      exact r1.or r2)
  zOP hZ (zAdd hZ A n₁ n₂) seq
omit hω hω₁ hω₂ in
lemma defT_zAppend (ω₁ : ℕ) (A : ZArith E hZ ω) : DT E 2 (fun v => zAppend hZ ω₁ A (v 0) (v 1)) := by
  have hseq : DT E 2 (fun v => zSnd hZ (zAppend hZ ω₁ A (v 0) (v 1))) := by
    refine DT.of_mem_iff hZ ?_
    have r1 : DS E 3 (fun v => ∃ k, E k (zFst hZ (v 1)) ∧ v 0 = zOP hZ k (zApp hZ (zSnd hZ (v 1)) k)) :=
      ((DT.mem (DT.var 0) (DT.comp1 (defT_zFst hZ) (DT.var 2))).and
        (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
          (DT.comp2 (dTApp hZ) (DT.comp1 (defT_zSnd hZ) (DT.var 2)) (DT.var 0))))).exists.of_iff
        fun _ => by simp
    have r2 : DS E 3 (fun v => ∃ j, E j (zFst hZ (v 2)) ∧
        v 0 = zOP hZ (zAdd hZ A (zFst hZ (v 1)) j) (zApp hZ (zSnd hZ (v 2)) j)) :=
      ((DT.mem (DT.var 0) (DT.comp1 (defT_zFst hZ) (DT.var 3))).and
        (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ)
          (DT.comp2 (defT_zAdd hZ A) (DT.comp1 (defT_zFst hZ) (DT.var 2)) (DT.var 0))
          (DT.comp2 (dTApp hZ) (DT.comp1 (defT_zSnd hZ) (DT.var 3)) (DT.var 0))))).exists.of_iff
        fun _ => by simp
    exact ((DT.mem (DT.var 0) (DT.const (zProd hZ ω ω₁))).and (r1.or r2)).of_iff fun v => by
      simp [zAppend, zSnd_op hZ, mSep hZ]
  refine (DT.comp2 (dTOP hZ)
    (DT.comp2 (defT_zAdd hZ A) (DT.comp1 (defT_zFst hZ) (DT.var 0))
      (DT.comp1 (defT_zFst hZ) (DT.var 1))) hseq).of_eq fun v => ?_
  simp [zAppend, zSnd_op hZ]
lemma zAppend_spec (A : ZArith E hZ ω) {l₁ l₂ : ℕ}
    (h1 : E l₁ (zLists hZ ω ω₁)) (h2 : E l₂ (zLists hZ ω ω₁)) :
    E (zAppend hZ ω₁ A l₁ l₂) (zLists hZ ω ω₁) ∧
    zFst hZ (zAppend hZ ω₁ A l₁ l₂) = zAdd hZ A (zFst hZ l₁) (zFst hZ l₂) ∧
    (∀ k, E k (zFst hZ l₁) → zApp hZ (zSnd hZ (zAppend hZ ω₁ A l₁ l₂)) k = zApp hZ (zSnd hZ l₁) k) ∧
    (∀ j, E j (zFst hZ l₂) →
      zApp hZ (zSnd hZ (zAppend hZ ω₁ A l₁ l₂)) (zAdd hZ A (zFst hZ l₁) j) = zApp hZ (zSnd hZ l₂) j) := by
  obtain ⟨n₁, f₁, hn₁, hf₁, rfl⟩ := (mem_zLists hZ hω hω₁ hω₂).mp h1
  obtain ⟨n₂, f₂, hn₂, hf₂, rfl⟩ := (mem_zLists hZ hω hω₁ hω₂).mp h2
  let seq := zSnd hZ (zAppend hZ ω₁ A (zOP hZ n₁ f₁) (zOP hZ n₂ f₂))
  have hseq_mem : ∀ p, E p seq ↔ E p (zProd hZ ω ω₁) ∧
      ((∃ k, E k n₁ ∧ p = zOP hZ k (zApp hZ f₁ k)) ∨
       (∃ j, E j n₂ ∧ p = zOP hZ (zAdd hZ A n₁ j) (zApp hZ f₂ j))) := fun p => by
    simp [seq, zAppend, zFst_op hZ, zSnd_op hZ, mSep hZ]
  have hfun : IsFunction E seq (zAdd hZ A n₁ n₂) ω₁ := by
    refine ⟨fun p hp => ?_, fun m hm => ?_⟩
    · rcases (hseq_mem p).mp hp with ⟨_, ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩⟩
      · have hle := zAdd_le_left hZ hω A hn₁ hn₂
        have hkm : E k (zAdd hZ A n₁ n₂) := by
          rcases hle with heq | hlt; · rwa [← heq]
          · exact hω.1.2.1 _ (zAdd_mem hZ hω A hn₁ hn₂) _ _ hlt hk
        exact ⟨k, zApp hZ f₁ k, hkm, appM hZ hf₁ hk, isOPair_zOPair hZ _ _⟩
      · exact ⟨zAdd hZ A n₁ j, zApp hZ f₂ j, zAdd_lt_right hZ hω A hn₁ hn₂ hj, appM hZ hf₂ hj, isOPair_zOPair hZ _ _⟩
    · have hmω := hω.1.1 _ m (zAdd_mem hZ hω A hn₁ hn₂) hm
      rcases hω.1.2.2 m n₁ hmω hn₁ with rfl | hmn | hnm
      · -- `m = n₁`, so `j = 0 < n₂`
        have hj0 : E (zEmpty hZ) n₂ := by
          rcases omega_zero_or_succ hZ hω hn₂ with rfl | ⟨k, _, rfl⟩
          · rw [zAdd, A.add_zero m hmω] at hm; exact False.elim (zIrrefl hZ m hm)
          · rcases hω.1.2.2 (zEmpty hZ) (zSucc hZ k) (zEmpty_mem_omega hZ hω) hn₂ with h | h | h
            · exact False.elim (zSucc_ne_empty hZ k h.symm)
            · exact h
            · exact False.elim (not_mem_zEmpty hZ _ h)
        have hval : zAdd hZ A m (zEmpty hZ) = m := A.add_zero m hmω
        refine ⟨zApp hZ f₂ (zEmpty hZ), ⟨appM hZ hf₂ hj0, (gvIff hZ).mpr ((hseq_mem _).mpr
          ⟨(mProd hZ).mpr ⟨m, _, hmω, appM hZ hf₂ hj0, rfl⟩, Or.inr ⟨zEmpty hZ, hj0, by rw [hval]⟩⟩)⟩, ?_⟩
        rintro y ⟨_, hgv⟩
        rcases ((hseq_mem _).mp ((gvIff hZ).mp hgv)).2 with ⟨k, hk, heq⟩ | ⟨j, hj, heq⟩
        · obtain ⟨rfl, _⟩ := opInj hZ heq; exact False.elim (zIrrefl hZ _ hk)
        · obtain ⟨hadd, rfl⟩ := opInj hZ heq
          have hj_eq : j = zEmpty hZ := zAdd_inj_right hZ hω A hmω (hω.1.1 n₂ j hn₂ hj) (zEmpty_mem_omega hZ hω)
            (hadd.symm.trans hval.symm)
          rw [hj_eq]
      · refine ⟨zApp hZ f₁ m, ⟨appM hZ hf₁ hmn, (gvIff hZ).mpr ((hseq_mem _).mpr
          ⟨(mProd hZ).mpr ⟨m, _, hmω, appM hZ hf₁ hmn, rfl⟩, Or.inl ⟨m, hmn, rfl⟩⟩)⟩, ?_⟩
        rintro y ⟨_, hgv⟩
        rcases ((hseq_mem _).mp ((gvIff hZ).mp hgv)).2 with ⟨k, _, heq⟩ | ⟨j, hj, heq⟩
        · obtain ⟨rfl, rfl⟩ := opInj hZ heq; rfl
        · obtain ⟨hadd, _⟩ := opInj hZ heq
          rcases zAdd_le_left hZ hω A hn₁ (hω.1.1 n₂ j hn₂ hj) with h | h
          · exact False.elim (zIrrefl hZ _ (hadd ▸ h ▸ hmn))
          · exact False.elim (zAsymm hZ hmn (hadd ▸ h))
      · obtain ⟨j, hjω, hadd⟩ := (zSub_exists hZ hω hω₁ hω₂ A hn₁ hmω (Or.inr hnm)).exists
        have hjn₂ : E j n₂ := by
          rcases hω.1.2.2 j n₂ hjω hn₂ with rfl | h1 | h2
          · exact False.elim (zIrrefl hZ _ (hadd ▸ hm))
          · exact h1
          · exact False.elim (zAsymm hZ hm (hadd ▸ zAdd_lt_right hZ hω A hn₁ hjω h2))
        refine ⟨zApp hZ f₂ j, ⟨appM hZ hf₂ hjn₂, (gvIff hZ).mpr ((hseq_mem _).mpr
          ⟨(mProd hZ).mpr ⟨m, _, hmω, appM hZ hf₂ hjn₂, rfl⟩, Or.inr ⟨j, hjn₂, by rw [hadd]⟩⟩)⟩, ?_⟩
        rintro y ⟨_, hgv⟩
        rcases ((hseq_mem _).mp ((gvIff hZ).mp hgv)).2 with ⟨k, hk, heq⟩ | ⟨j', hj', heq⟩
        · obtain ⟨rfl, _⟩ := opInj hZ heq; exact False.elim (zAsymm hZ hnm hk)
        · obtain ⟨hadd', rfl⟩ := opInj hZ heq
          have hj_eq : j' = j := zAdd_inj_right hZ hω A hn₁ (hω.1.1 n₂ j' hn₂ hj') hjω (hadd'.symm.trans hadd.symm)
          rw [hj_eq]
  refine ⟨(mem_zLists hZ hω hω₁ hω₂).mpr ⟨zAdd hZ A n₁ n₂, seq, zAdd_mem hZ hω A hn₁ hn₂, hfun, by
    simp [seq, zAppend, zFst_op hZ, zSnd_op hZ]⟩, by simp [zAppend, zFst_op hZ], ?_, ?_⟩
  · intro k hk
    simp only [zFst_op hZ, zSnd_op hZ] at hk ⊢
    have hkm : E k (zAdd hZ A n₁ n₂) := by
      rcases zAdd_le_left hZ hω A hn₁ hn₂ with heq | hlt; · rwa [← heq]
      · exact hω.1.2.1 _ (zAdd_mem hZ hω A hn₁ hn₂) _ _ hlt hk
    exact zApp_eq hZ hfun hkm ((gvIff hZ).mpr ((hseq_mem _).mpr
      ⟨(mProd hZ).mpr ⟨k, _, hω.1.1 n₁ k hn₁ hk, appM hZ hf₁ hk, rfl⟩, Or.inl ⟨k, hk, rfl⟩⟩))
  · intro j hj
    simp only [zFst_op hZ, zSnd_op hZ] at hj ⊢
    have hjm := zAdd_lt_right hZ hω A hn₁ hn₂ hj
    exact zApp_eq hZ hfun hjm ((gvIff hZ).mpr ((hseq_mem _).mpr
      ⟨(mProd hZ).mpr ⟨_, _, zAdd_mem hZ hω A hn₁ (hω.1.1 n₂ j hn₂ hj), appM hZ hf₂ hj, rfl⟩,
       Or.inr ⟨j, hj, rfl⟩⟩))
lemma zList_ext {l₁ l₂ : ℕ} (h1 : E l₁ (zLists hZ ω ω₁)) (h2 : E l₂ (zLists hZ ω ω₁))
    (hlen : zFst hZ l₁ = zFst hZ l₂)
    (hpt : ∀ k, E k (zFst hZ l₁) → zApp hZ (zSnd hZ l₁) k = zApp hZ (zSnd hZ l₂) k) :
    l₁ = l₂ := by
  obtain ⟨n₁, f₁, _, hf₁, rfl⟩ := (mem_zLists hZ hω hω₁ hω₂).mp h1
  obtain ⟨n₂, f₂, _, hf₂, rfl⟩ := (mem_zLists hZ hω hω₁ hω₂).mp h2
  simp only [zFst_op hZ, zSnd_op hZ] at hlen hpt
  subst hlen
  congr 1
  refine zExt hZ fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨k, y, hk, _, hop⟩ := hf₁.1 p hp
    rw [zOPair_unique hZ hop] at hp ⊢
    rw [← zApp_eq hZ hf₁ hk ((gvIff hZ).mpr hp), hpt k hk]
    exact (gvIff hZ).mp (graphValue_zApp hZ hf₂ hk)
  · obtain ⟨k, y, hk, _, hop⟩ := hf₂.1 p hp
    rw [zOPair_unique hZ hop] at hp ⊢
    rw [← zApp_eq hZ hf₂ hk ((gvIff hZ).mpr hp), ← hpt k hk]
    exact (gvIff hZ).mp (graphValue_zApp hZ hf₁ hk)
lemma zAppend_assoc (A : ZArith E hZ ω) {l₁ l₂ l₃ : ℕ}
    (h1 : E l₁ (zLists hZ ω ω₁)) (h2 : E l₂ (zLists hZ ω ω₁)) (h3 : E l₃ (zLists hZ ω ω₁)) :
    zAppend hZ ω₁ A (zAppend hZ ω₁ A l₁ l₂) l₃ =
    zAppend hZ ω₁ A l₁ (zAppend hZ ω₁ A l₂ l₃) := by
  have s12 := zAppend_spec hZ hω hω₁ hω₂ A h1 h2
  have s23 := zAppend_spec hZ hω hω₁ hω₂ A h2 h3
  have sL := zAppend_spec hZ hω hω₁ hω₂ A s12.1 h3
  have sR := zAppend_spec hZ hω hω₁ hω₂ A h1 s23.1
  obtain ⟨n₁, _, hn₁, _, hl₁⟩ := (mem_zLists hZ hω hω₁ hω₂).mp h1
  obtain ⟨n₂, _, hn₂, _, hl₂⟩ := (mem_zLists hZ hω hω₁ hω₂).mp h2
  obtain ⟨n₃, _, hn₃, _, hl₃⟩ := (mem_zLists hZ hω hω₁ hω₂).mp h3
  have hfn1 : zFst hZ l₁ = n₁ := by rw [hl₁, zFst_op hZ]
  have hfn2 : zFst hZ l₂ = n₂ := by rw [hl₂, zFst_op hZ]
  have hfn3 : zFst hZ l₃ = n₃ := by rw [hl₃, zFst_op hZ]
  refine zList_ext hZ hω hω₁ hω₂ sL.1 sR.1 ?_ ?_
  · rw [sL.2.1, s12.2.1, sR.2.1, s23.2.1, hfn1, hfn2, hfn3]
    exact zAdd_assoc hZ hω A hn₁ hn₂ hn₃
  · intro k hk
    rw [sL.2.1, s12.2.1, hfn1, hfn2, hfn3] at hk
    have hkω := hω.1.1 _ k (zAdd_mem hZ hω A (zAdd_mem hZ hω A hn₁ hn₂) hn₃) hk
    rcases hω.1.2.2 k n₁ hkω hn₁ with rfl | hkn1 | hn1k
    · -- `k = n₁`: check `n₂ = 0` or `0 ∈ n₂`
      by_cases hn20 : n₂ = zEmpty hZ
      · have hk12 : k = zAdd hZ A k n₂ := by rw [hn20, zAdd, A.add_zero k hkω]
        have h03 : E (zEmpty hZ) n₃ := by
          rcases omega_zero_or_succ hZ hω hn₃ with rfl | ⟨j, _, rfl⟩
          · rw [← hk12, zAdd, A.add_zero k hkω] at hk; exact False.elim (zIrrefl hZ _ hk)
          · rcases hω.1.2.2 (zEmpty hZ) (zSucc hZ j) (zEmpty_mem_omega hZ hω) hn₃ with h | h | h
            · exact False.elim (zSucc_ne_empty hZ j h.symm)
            · exact h
            · exact False.elim (not_mem_zEmpty hZ _ h)
        have h1L := sL.2.2.2 (zEmpty hZ) (hfn3.symm ▸ h03)
        rw [s12.2.1, hfn1, hfn2, ← hk12, zAdd, A.add_zero k hkω] at h1L
        have h1R := sR.2.2.2 (zEmpty hZ) (by rw [s23.2.1, hfn2, hfn3, hn20]; exact (by
          have h0_lt := s23.2.2.2 (zEmpty hZ) (hfn3.symm ▸ h03)
          have hz : zEmpty hZ = zAdd hZ A (zEmpty hZ) (zEmpty hZ) := (A.add_zero _ (zEmpty_mem_omega hZ hω)).symm
          conv_lhs => rw [hz]
          exact zAdd_lt_right hZ hω A (zEmpty_mem_omega hZ hω) hn₃ h03))
        rw [hfn1, zAdd, A.add_zero k hkω] at h1R
        rw [h1L, h1R]
        have h2R := s23.2.2.2 (zEmpty hZ) (hfn3.symm ▸ h03)
        rw [hfn2, hn20, zAdd, A.add_zero _ (zEmpty_mem_omega hZ hω)] at h2R
        exact h2R.symm
      · have h02 : E (zEmpty hZ) n₂ := by
          rcases omega_zero_or_succ hZ hω hn₂ with rfl | ⟨j, _, rfl⟩
          · exact False.elim (hn20 rfl)
          · rcases hω.1.2.2 (zEmpty hZ) (zSucc hZ j) (zEmpty_mem_omega hZ hω) hn₂ with h | h | h
            · exact False.elim (zSucc_ne_empty hZ j h.symm)
            · exact h
            · exact False.elim (not_mem_zEmpty hZ _ h)
        have hk12 : E k (zFst hZ (zAppend hZ ω₁ A l₁ l₂)) := by
          rw [s12.2.1, hfn1, hfn2]
          have hk0 : k = zAdd hZ A k (zEmpty hZ) := (A.add_zero k hkω).symm
          conv_lhs => rw [hk0]
          exact zAdd_lt_right hZ hω A hkω hn₂ h02
        rw [sL.2.2.1 k hk12]
        have h12 := s12.2.2.2 (zEmpty hZ) (hfn2.symm ▸ h02)
        rw [hfn1, zAdd, A.add_zero k hkω] at h12
        have h0_23 : E (zEmpty hZ) (zFst hZ (zAppend hZ ω₁ A l₂ l₃)) := by
          rw [s23.2.1, hfn2, hfn3]
          rcases zAdd_le_left hZ hω A hn₂ hn₃ with heq | hlt; · rwa [← heq]
          · exact hω.1.2.1 _ (zAdd_mem hZ hω A hn₂ hn₃) _ _ hlt h02
        have h1R := sR.2.2.2 (zEmpty hZ) h0_23
        rw [hfn1, zAdd, A.add_zero k hkω] at h1R
        rw [h12, h1R, s23.2.2.1 (zEmpty hZ) (hfn2.symm ▸ h02)]
    · have hk12 : E k (zFst hZ (zAppend hZ ω₁ A l₁ l₂)) := by
        rw [s12.2.1, hfn1, hfn2]
        rcases zAdd_le_left hZ hω A hn₁ hn₂ with heq | hlt; · rwa [← heq]
        · exact hω.1.2.1 _ (zAdd_mem hZ hω A hn₁ hn₂) _ _ hlt hkn1
      rw [sL.2.2.1 k hk12, s12.2.2.1 k (hfn1.symm ▸ hkn1), sR.2.2.1 k (hfn1.symm ▸ hkn1)]
    · obtain ⟨d, hdω, hkd⟩ := (zSub_exists hZ hω hω₁ hω₂ A hn₁ hkω (Or.inr hn1k)).exists
      have hd23 : E d (zAdd hZ A n₂ n₃) := by
        rw [zAdd_assoc hZ hω A hn₁ hn₂ hn₃] at hk
        rcases hω.1.2.2 d (zAdd hZ A n₂ n₃) hdω (zAdd_mem hZ hω A hn₂ hn₃) with rfl | h1 | h2
        · exact False.elim (zIrrefl hZ _ (hkd ▸ hk))
        · exact h1
        · exact False.elim (zAsymm hZ hk (hkd ▸ zAdd_lt_right hZ hω A hn₁ hdω h2))
      have h1R := sR.2.2.2 d (by rw [s23.2.1, hfn2, hfn3]; exact hd23)
      rw [hfn1, hkd] at h1R
      rw [h1R]
      rcases hω.1.2.2 d n₂ hdω hn₂ with rfl | hdn2 | hn2d
      · -- `d = n₂`, `k = n₁ + n₂`, so `0 < n₃`
        have h03 : E (zEmpty hZ) n₃ := by
          rcases omega_zero_or_succ hZ hω hn₃ with rfl | ⟨j, _, rfl⟩
          · change E k (zApp hZ (zApp hZ A.addFn (zEmpty hZ)) (zAdd hZ A n₁ d)) at hk
            rw [A.add_zero _ (hkd ▸ hkω), hkd] at hk; exact False.elim (zIrrefl hZ _ hk)
          · rcases hω.1.2.2 (zEmpty hZ) (zSucc hZ j) (zEmpty_mem_omega hZ hω) hn₃ with h | h | h
            · exact False.elim (zSucc_ne_empty hZ j h.symm)
            · exact h
            · exact False.elim (not_mem_zEmpty hZ _ h)
        have h1L := sL.2.2.2 (zEmpty hZ) (hfn3.symm ▸ h03)
        rw [s12.2.1, hfn1, hfn2, hkd, zAdd, A.add_zero k hkω] at h1L
        have h2R := s23.2.2.2 (zEmpty hZ) (hfn3.symm ▸ h03)
        rw [hfn2, zAdd, A.add_zero d hdω] at h2R
        rw [h1L, h2R]
      · have hk12 : E k (zFst hZ (zAppend hZ ω₁ A l₁ l₂)) := by
          rw [s12.2.1, hfn1, hfn2, ← hkd]; exact zAdd_lt_right hZ hω A hn₁ hn₂ hdn2
        rw [sL.2.2.1 k hk12]
        have h12 := s12.2.2.2 d (hfn2.symm ▸ hdn2)
        rw [hfn1, hkd] at h12
        rw [h12, s23.2.2.1 d (hfn2.symm ▸ hdn2)]
      · obtain ⟨e, heω, hde⟩ := (zSub_exists hZ hω hω₁ hω₂ A hn₂ hdω (Or.inr hn2d)).exists
        have hen3 : E e n₃ := by
          rcases hω.1.2.2 e n₃ heω hn₃ with rfl | h1 | h2
          · exact False.elim (zIrrefl hZ _ (hde ▸ hd23))
          · exact h1
          · exact False.elim (zAsymm hZ hd23 (hde ▸ zAdd_lt_right hZ hω A hn₂ heω h2))
        have h1L := sL.2.2.2 e (hfn3.symm ▸ hen3)
        rw [s12.2.1, hfn1, hfn2, zAdd_assoc hZ hω A hn₁ hn₂ heω, hde, hkd] at h1L
        have h2R := s23.2.2.2 e (hfn3.symm ▸ hen3)
        rw [hfn2, hde] at h2R
        rw [h1L, h2R]
lemma zAppend_nil (A : ZArith E hZ ω) {l : ℕ} (hl : E l (zLists hZ ω ω₁)) :
    zAppend hZ ω₁ A l (zNil hZ) = l := by
  have hs := zAppend_spec hZ hω hω₁ hω₂ A hl (zNil_mem hZ hω hω₁ hω₂)
  obtain ⟨n, _, hn, _, hle⟩ := (mem_zLists hZ hω hω₁ hω₂).mp hl
  have hfn : zFst hZ l = n := by rw [hle, zFst_op hZ]
  refine zList_ext hZ hω hω₁ hω₂ hs.1 hl ?_ ?_
  · rw [hs.2.1, hfn, zNil, zFst_op hZ, zAdd, A.add_zero n hn]
  · intro k hk
    rw [hs.2.1, hfn, zNil, zFst_op hZ, zAdd, A.add_zero n hn] at hk
    exact hs.2.2.1 k (hfn.symm ▸ hk)
/-- Prefix `zTake l k` (for `k ≤ len l`). -/
noncomputable def zTake (l k : ℕ) : ℕ := zOP hZ k (zRestrict hZ (zSnd hZ l) k)
lemma zTake_spec {l k : ℕ} (hl : E l (zLists hZ ω ω₁))
    (hk : k = zFst hZ l ∨ E k (zFst hZ l)) :
    E (zTake hZ l k) (zLists hZ ω ω₁) ∧ zFst hZ (zTake hZ l k) = k ∧
    ∀ j, E j k → zApp hZ (zSnd hZ (zTake hZ l k)) j = zApp hZ (zSnd hZ l) j := by
  obtain ⟨n, f, hn, hf, rfl⟩ := (mem_zLists hZ hω hω₁ hω₂).mp hl
  simp only [zFst_op hZ] at hk
  have hkω : E k ω := by rcases hk with rfl | h; exact hn; exact hω.1.1 n k hn h
  have hksub : IsSubset E k n := by rcases hk with rfl | h; exact fun _ x => x; exact ord_subset_of_mem hZ (ord_mem_isOrd hZ hω.1 hn) h
  have hf' : IsFunction E (zRestrict hZ f k) k ω₁ := by
    refine ⟨fun p hp => ?_, fun j hj => ?_⟩
    · rcases (mem_zRestrict hZ).mp hp with ⟨hpf, j, y, hjk, rfl⟩
      obtain ⟨j', y', _, hy', hop⟩ := hf.1 _ hpf
      obtain ⟨rfl, rfl⟩ := opInj hZ (zOPair_unique hZ hop)
      exact ⟨j, y, hjk, hy', isOPair_zOPair hZ j y⟩
    · have hjn := hksub j hj
      obtain ⟨y, ⟨hy, hgv⟩, hu⟩ := hf.2 j hjn
      refine ⟨y, ⟨hy, (gvIff hZ).mpr ((mem_zRestrict hZ).mpr ⟨(gvIff hZ).mp hgv, j, y, hj, rfl⟩)⟩, ?_⟩
      rintro y' ⟨hy', hgv'⟩; exact hu y' ⟨hy', (gvIff hZ).mpr ((mem_zRestrict hZ).mp ((gvIff hZ).mp hgv')).1⟩
  refine ⟨(mem_zLists hZ hω hω₁ hω₂).mpr ⟨k, zRestrict hZ f k, hkω, hf', by simp [zTake, zSnd_op hZ]⟩,
    by simp [zTake, zFst_op hZ], fun j hj => ?_⟩
  simp only [zTake, zSnd_op hZ]
  exact zApp_eq hZ hf' hj ((gvIff hZ).mpr ((mem_zRestrict hZ).mpr
    ⟨(gvIff hZ).mp (graphValue_zApp hZ hf (hksub j hj)), j, zApp hZ f j, hj, rfl⟩))
/-- `glue` lemma from `Words1170` for internal lists! -/
lemma list_glue (A : ZArith E hZ ω) {x y p q u v w k l : ℕ}
    (hxL : E x (zLists hZ ω ω₁)) (hyL : E y (zLists hZ ω ω₁))
    (hpL : E p (zLists hZ ω ω₁)) (hqL : E q (zLists hZ ω ω₁))
    (huL : E u (zLists hZ ω ω₁)) (hvL : E v (zLists hZ ω ω₁)) (hwL : E w (zLists hZ ω ω₁))
    (hx : x = zAppend hZ ω₁ A p u) (hy : y = zAppend hZ ω₁ A p v)
    (hx' : x = zAppend hZ ω₁ A q w)
    (hp : zFst hZ p = k) (hq : zFst hZ q = l) (hlk : l = k ∨ E l k) :
    y = zAppend hZ ω₁ A (zTake hZ x l)
      (zAppend hZ ω₁ A (zTake hZ w (zSub hZ A k l)) v) := by
  obtain ⟨nk, _, hkω, _, hp_eq⟩ := (mem_zLists hZ hω hω₁ hω₂).mp hpL
  obtain ⟨nl, _, hlω, _, hq_eq⟩ := (mem_zLists hZ hω hω₁ hω₂).mp hqL
  obtain ⟨nw, _, hwω, _, hw_eq⟩ := (mem_zLists hZ hω hω₁ hω₂).mp hwL
  have hnk : nk = k := by rw [hp_eq, zFst_op hZ] at hp; exact hp
  rw [hnk] at hkω hp_eq
  have hnl : nl = l := by rw [hq_eq, zFst_op hZ] at hq; exact hq
  rw [hnl] at hlω hq_eq
  have hpx := zAppend_spec hZ hω hω₁ hω₂ A hpL huL
  have hpy := zAppend_spec hZ hω hω₁ hω₂ A hpL hvL
  have hqx := zAppend_spec hZ hω hω₁ hω₂ A hqL hwL
  have hd_spec := zSub_spec hZ hω hω₁ hω₂ A hlω hkω hlk
  let d := zSub hZ A k l
  have hd_le_w : d = zFst hZ w ∨ E d (zFst hZ w) := by
    have hkx : k = zFst hZ x ∨ E k (zFst hZ x) := by
      rw [hx, hpx.2.1, hp_eq, zFst_op hZ]
      obtain ⟨nu, _, hnu, _, hu_eq⟩ := (mem_zLists hZ hω hω₁ hω₂).mp huL
      rw [hu_eq, zFst_op hZ]; exact zAdd_le_left hZ hω A hkω hnu
    have hxw : zFst hZ x = zAdd hZ A l (zFst hZ w) := by rw [hx', hqx.2.1, hq_eq, zFst_op hZ]
    have hfw : zFst hZ w = nw := by rw [hw_eq, zFst_op hZ]
    rcases hω.1.2.2 d (zFst hZ w) hd_spec.1 (hfw.symm ▸ hwω) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      have hgt := zAdd_lt_right hZ hω A hlω hd_spec.1 h
      rw [hd_spec.2, ← hxw] at hgt
      rcases hkx with rfl | hlt
      · exact zIrrefl hZ _ hgt
      · exact zAsymm hZ hlt hgt
  have htk_w := zTake_spec hZ hω hω₁ hω₂ hwL hd_le_w
  have hl_le_x : l = zFst hZ x ∨ E l (zFst hZ x) := by
    rw [hx', hqx.2.1, hq_eq, zFst_op hZ, hw_eq, zFst_op hZ]; exact zAdd_le_left hZ hω A hlω hwω
  have htk_x := zTake_spec hZ hω hω₁ hω₂ hxL hl_le_x
  have hp_split : p = zAppend hZ ω₁ A (zTake hZ x l) (zTake hZ w d) := by
    have hsp := zAppend_spec hZ hω hω₁ hω₂ A htk_x.1 htk_w.1
    refine zList_ext hZ hω hω₁ hω₂ hpL hsp.1 ?_ ?_
    · rw [hsp.2.1, htk_x.2.1, htk_w.2.1, hp_eq, zFst_op hZ, hd_spec.2]
    · intro j hj
      rw [hp_eq, zFst_op hZ] at hj
      have hjω := hω.1.1 k j hkω hj
      have hpx_j : zApp hZ (zSnd hZ x) j = zApp hZ (zSnd hZ p) j := by
        rw [hx]; exact hpx.2.2.1 j (by rw [hp_eq, zFst_op hZ]; exact hj)
      rcases hω.1.2.2 j l hjω hlω with rfl | hjl | hlj
      · -- `j = l`: `d > 0` since `l < k`
        have h0d : E (zEmpty hZ) d := by
          rcases omega_zero_or_succ hZ hω hd_spec.1 with hd0 | ⟨e, _, hed⟩
          · have : j = k := by rw [← hd_spec.2, hd0, zAdd, A.add_zero j hjω]
            exact False.elim (zIrrefl hZ _ (this ▸ hj))
          · rcases hω.1.2.2 (zEmpty hZ) (zSucc hZ e) (zEmpty_mem_omega hZ hω) (hed ▸ hd_spec.1) with h | h | h
            · exact False.elim (zSucc_ne_empty hZ e h.symm)
            · exact (by dsimp only [d]; exact hed ▸ h)
            · exact False.elim (not_mem_zEmpty hZ _ h)
        have h1 := hsp.2.2.2 (zEmpty hZ) (by rw [htk_w.2.1]; exact h0d)
        rw [htk_x.2.1, zAdd, A.add_zero j hjω] at h1
        rw [h1, htk_w.2.2 (zEmpty hZ) h0d, ← hpx_j, hx']
        have h2 := hqx.2.2.2 (zEmpty hZ) (by
          rcases hd_le_w with heq | hlt; · rwa [← heq]
          · exact hω.1.2.1 _ (by rw [hw_eq, zFst_op hZ]; exact hwω) _ _ hlt h0d)
        rw [hq, zAdd, A.add_zero j hjω] at h2
        exact h2
      · rw [hsp.2.2.1 j (by rw [htk_x.2.1]; exact hjl), htk_x.2.2 j hjl, hpx_j]
      · obtain ⟨e, heω, hje⟩ := (zSub_exists hZ hω hω₁ hω₂ A hlω hjω (Or.inr hlj)).exists
        have hed : E e d := by
          rcases hω.1.2.2 e d heω hd_spec.1 with rfl | h1 | h2
          · exact False.elim (zIrrefl hZ _ (hje ▸ hd_spec.2 ▸ hj))
          · exact h1
          · exact False.elim (zAsymm hZ hj (hje ▸ hd_spec.2 ▸ zAdd_lt_right hZ hω A hlω heω h2))
        have h1 := hsp.2.2.2 e (by rw [htk_w.2.1]; exact hed)
        rw [htk_x.2.1, hje] at h1
        rw [h1, htk_w.2.2 e hed, ← hpx_j, hx']
        have h2 := hqx.2.2.2 e (by
          rcases hd_le_w with heq | hlt; · rwa [← heq]
          · exact hω.1.2.1 _ (by rw [hw_eq, zFst_op hZ]; exact hwω) _ _ hlt hed)
        rw [hq, hje] at h2
        exact h2
  rw [hy, hp_split, zAppend_assoc hZ hω hω₁ hω₂ A htk_x.1 htk_w.1 hvL]
end Layer6
section Layer6B
variable {E : Membership} (hZ : ModelsZFC E)
variable {ω ω₁ ω₂ : ℕ} (hω : IsOmega E ω) (hω₁ : IsNextCardinal E ω ω₁)
  (hω₂ : IsNextCardinal E ω₁ ω₂)
include hZ hω hω₁ hω₂
omit hZ hω hω₁ hω₂ in
lemma DS.comp4 {k : ℕ} {P : ℕ → ℕ → ℕ → ℕ → Prop}
    (hP : DS E 4 (fun v => P (v 0) (v 1) (v 2) (v 3)))
    {t₁ t₂ t₃ t₄ : (Fin k → ℕ) → ℕ}
    (h₁ : DT E k t₁) (h₂ : DT E k t₂) (h₃ : DT E k t₃) (h₄ : DT E k t₄) :
    DS E k (fun xs => P (t₁ xs) (t₂ xs) (t₃ xs) (t₄ xs)) := by
  have hP' : DS E (k + 4) (fun v => P (v 3) (v 2) (v 1) (v 0)) :=
    (DS.reindex ![3, 2, 1, 0] hP).of_iff fun v => by rfl
  have ht₄ : DS E (k + 4) (fun v => v 0 = t₄ (v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)) :=
    (DS.reindex (Fin.cases 0 (fun i => i.succ.succ.succ.succ)) h₄).of_iff fun v => by
      have : (v ∘ Fin.cases 0 (fun i : Fin k => i.succ.succ.succ.succ)) ∘ Fin.succ =
          v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
      simp [this]
  have ht₃ : DS E (k + 4) (fun v => v 1 = t₃ (v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)) :=
    (DS.reindex (Fin.cases 1 (fun i => i.succ.succ.succ.succ)) h₃).of_iff fun v => by
      have : (v ∘ Fin.cases 1 (fun i : Fin k => i.succ.succ.succ.succ)) ∘ Fin.succ =
          v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
      simp [this]
  have ht₂ : DS E (k + 4) (fun v => v 2 = t₂ (v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)) :=
    (DS.reindex (Fin.cases 2 (fun i => i.succ.succ.succ.succ)) h₂).of_iff fun v => by
      have : (v ∘ Fin.cases 2 (fun i : Fin k => i.succ.succ.succ.succ)) ∘ Fin.succ =
          v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
      simp [this]
  have ht₁ : DS E (k + 4) (fun v => v 3 = t₁ (v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)) :=
    (DS.reindex (Fin.cases 3 (fun i => i.succ.succ.succ.succ)) h₁).of_iff fun v => by
      have : (v ∘ Fin.cases 3 (fun i : Fin k => i.succ.succ.succ.succ)) ∘ Fin.succ =
          v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
      simp [this]
  exact ((ht₄.and (ht₃.and (ht₂.and (ht₁.and hP')))).exists.exists.exists.exists).of_iff fun xs => by
    constructor
    · rintro ⟨a, b, c, d, h4', h3', h2', h1', hp⟩
      simp only [Fin.cons_zero, Fin.cons_succ] at h4' h3' h2' h1' hp
      have h4'' : d = t₄ xs := h4'
      have h3'' : c = t₃ xs := h3'
      have h2'' : b = t₂ xs := h2'
      have h1'' : a = t₁ xs := h1'
      rw [← h1'', ← h2'', ← h3'', ← h4'']; exact hp
    · intro hp; exact ⟨t₁ xs, t₂ xs, t₃ xs, t₄ xs, rfl, rfl, rfl, rfl, hp⟩
omit hZ hω hω₁ hω₂ in
lemma DS.comp5 {k : ℕ} {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hP : DS E 5 (fun v => P (v 0) (v 1) (v 2) (v 3) (v 4)))
    {t₁ t₂ t₃ t₄ t₅ : (Fin k → ℕ) → ℕ}
    (h₁ : DT E k t₁) (h₂ : DT E k t₂) (h₃ : DT E k t₃) (h₄ : DT E k t₄) (h₅ : DT E k t₅) :
    DS E k (fun xs => P (t₁ xs) (t₂ xs) (t₃ xs) (t₄ xs) (t₅ xs)) := by
  have hP' : DS E (k + 5) (fun v => P (v 4) (v 3) (v 2) (v 1) (v 0)) :=
    (DS.reindex ![4, 3, 2, 1, 0] hP).of_iff fun _ => by rfl
  have ht₅ : DS E (k + 5) (fun v => v 0 = t₅ (v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)) :=
    (DS.reindex (Fin.cases 0 (fun i => i.succ.succ.succ.succ.succ)) h₅).of_iff fun v => by
      have : (v ∘ Fin.cases 0 (fun i : Fin k => i.succ.succ.succ.succ.succ)) ∘ Fin.succ =
          v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
      simp [this]
  have ht₄ : DS E (k + 5) (fun v => v 1 = t₄ (v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)) :=
    (DS.reindex (Fin.cases 1 (fun i => i.succ.succ.succ.succ.succ)) h₄).of_iff fun v => by
      have : (v ∘ Fin.cases 1 (fun i : Fin k => i.succ.succ.succ.succ.succ)) ∘ Fin.succ =
          v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
      simp [this]
  have ht₃ : DS E (k + 5) (fun v => v 2 = t₃ (v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)) :=
    (DS.reindex (Fin.cases 2 (fun i => i.succ.succ.succ.succ.succ)) h₃).of_iff fun v => by
      have : (v ∘ Fin.cases 2 (fun i : Fin k => i.succ.succ.succ.succ.succ)) ∘ Fin.succ =
          v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
      simp [this]
  have ht₂ : DS E (k + 5) (fun v => v 3 = t₂ (v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)) :=
    (DS.reindex (Fin.cases 3 (fun i => i.succ.succ.succ.succ.succ)) h₂).of_iff fun v => by
      have : (v ∘ Fin.cases 3 (fun i : Fin k => i.succ.succ.succ.succ.succ)) ∘ Fin.succ =
          v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
      simp [this]
  have ht₁ : DS E (k + 5) (fun v => v 4 = t₁ (v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ)) :=
    (DS.reindex (Fin.cases 4 (fun i => i.succ.succ.succ.succ.succ)) h₁).of_iff fun v => by
      have : (v ∘ Fin.cases 4 (fun i : Fin k => i.succ.succ.succ.succ.succ)) ∘ Fin.succ =
          v ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ := by ext i; rfl
      simp [this]
  exact ((ht₅.and (ht₄.and (ht₃.and (ht₂.and (ht₁.and hP'))))).exists.exists.exists.exists.exists).of_iff fun xs => by
    constructor
    · rintro ⟨a, b, c, d, e, h5', h4', h3', h2', h1', hp⟩
      simp only [Fin.cons_zero, Fin.cons_succ] at h5' h4' h3' h2' h1' hp
      have h5'' : e = t₅ xs := h5'
      have h4'' : d = t₄ xs := h4'
      have h3'' : c = t₃ xs := h3'
      have h2'' : b = t₂ xs := h2'
      have h1'' : a = t₁ xs := h1'
      rw [← h1'', ← h2'', ← h3'', ← h4'', ← h5'']; exact hp
    · intro hp; exact ⟨t₁ xs, t₂ xs, t₃ xs, t₄ xs, t₅ xs, rfl, rfl, rfl, rfl, rfl, hp⟩
omit hZ hω hω₁ hω₂ in
lemma DT.comp3 {k : ℕ} {op : ℕ → ℕ → ℕ → ℕ} (hop : DT E 3 (fun v => op (v 0) (v 1) (v 2)))
    {t₁ t₂ t₃ : (Fin k → ℕ) → ℕ} (h₁ : DT E k t₁) (h₂ : DT E k t₂) (h₃ : DT E k t₃) :
    DT E k (fun xs => op (t₁ xs) (t₂ xs) (t₃ xs)) :=
  DS.comp4 (P := fun a b c d => a = op b c d)
    (hop.of_iff fun v => by simp [Fin.succ]) (DT.var 0) h₁.lift h₂.lift h₃.lift
omit hZ hω hω₁ hω₂ in
lemma DT.comp4 {k : ℕ} {op : ℕ → ℕ → ℕ → ℕ → ℕ} (hop : DT E 4 (fun v => op (v 0) (v 1) (v 2) (v 3)))
    {t₁ t₂ t₃ t₄ : (Fin k → ℕ) → ℕ} (h₁ : DT E k t₁) (h₂ : DT E k t₂) (h₃ : DT E k t₃) (h₄ : DT E k t₄) :
    DT E k (fun xs => op (t₁ xs) (t₂ xs) (t₃ xs) (t₄ xs)) :=
  DS.comp5 (P := fun a b c d e => a = op b c d e)
    (hop.of_iff fun v => by simp [Fin.succ]) (DT.var 0) h₁.lift h₂.lift h₃.lift h₄.lift
omit hω hω₁ hω₂ in
lemma zInj_refl (a : ℕ) : HasInjection (E := E) a a := zInj_of_subset hZ fun _ h => h
omit hω hω₁ hω₂ in
lemma zApp_zRestrict {f a b c x : ℕ} (hf : IsFunction E f a b) (hxa : E x a) (hxc : E x c) :
    zApp hZ (zRestrict hZ f c) x = zApp hZ f x := by
  have hgv := (gvIff hZ).mp (graphValue_zApp hZ hf hxa)
  have hu : ∃! y, E (zOP hZ x y) (zRestrict hZ f c) := by
    refine ⟨zApp hZ f x, (mem_zRestrict hZ).mpr ⟨hgv, x, zApp hZ f x, hxc, rfl⟩, fun y hy => ?_⟩
    exact (zApp_eq hZ hf hxa ((gvIff hZ).mpr ((mem_zRestrict hZ).mp hy).1)).symm
  simp only [zApp, dif_pos hu]
  exact hu.unique (Classical.choose_spec hu.exists) ((mem_zRestrict hZ).mpr ⟨hgv, x, zApp hZ f x, hxc, rfl⟩)
lemma zSnoc_spec {l v : ℕ} (hl : E l (zLists hZ ω ω₁)) (hv : E v ω₁) :
    zFst hZ (zSnoc hZ l v) = zSucc hZ (zFst hZ l) ∧
    (∀ k, E k (zFst hZ l) → zApp hZ (zSnd hZ (zSnoc hZ l v)) k = zApp hZ (zSnd hZ l) k) ∧
    zApp hZ (zSnd hZ (zSnoc hZ l v)) (zFst hZ l) = v := by
  obtain ⟨n, f, hn, hf, rfl⟩ := (mem_zLists hZ hω hω₁ hω₂).mp hl
  have hsn := (mem_zLists hZ hω hω₁ hω₂).mp (zSnoc_mem hZ hω hω₁ hω₂ hl hv)
  have hf' : IsFunction E (zBUnion hZ f (zSing hZ (zOP hZ n v))) (zSucc hZ n) ω₁ := by
    obtain ⟨n', f', _, hf', heq⟩ := hsn
    simp only [zSnoc, zFst_op hZ, zSnd_op hZ] at heq
    obtain ⟨rfl, rfl⟩ := opInj hZ heq; exact hf'
  simp only [zSnoc, zFst_op hZ, zSnd_op hZ]
  refine ⟨trivial, fun k hk => ?_, ?_⟩
  · exact zApp_eq hZ hf' ((mSucc hZ).mpr (Or.inl hk))
      ((gvIff hZ).mpr ((mem_zBUnion hZ).mpr (Or.inl ((gvIff hZ).mp (graphValue_zApp hZ hf hk)))))
  · exact zApp_eq hZ hf' ((mSucc hZ).mpr (Or.inr rfl))
      ((gvIff hZ).mpr ((mem_zBUnion hZ).mpr (Or.inr ((mem_zSing hZ).mpr rfl))))
lemma zAppend_zSnoc (A : ZArith E hZ ω) {l₁ l₂ v : ℕ}
    (h1 : E l₁ (zLists hZ ω ω₁)) (h2 : E l₂ (zLists hZ ω ω₁)) (hv : E v ω₁) :
    zAppend hZ ω₁ A l₁ (zSnoc hZ l₂ v) = zSnoc hZ (zAppend hZ ω₁ A l₁ l₂) v := by
  have h2s := zSnoc_mem hZ hω hω₁ hω₂ h2 hv
  have hs2 := zSnoc_spec hZ hω hω₁ hω₂ h2 hv
  have hL := zAppend_spec hZ hω hω₁ hω₂ A h1 h2s
  have h12 := zAppend_spec hZ hω hω₁ hω₂ A h1 h2
  have hR_mem := zSnoc_mem hZ hω hω₁ hω₂ h12.1 hv
  have hR := zSnoc_spec hZ hω hω₁ hω₂ h12.1 hv
  obtain ⟨n₁, _, hn₁, _, hl₁⟩ := (mem_zLists hZ hω hω₁ hω₂).mp h1
  obtain ⟨n₂, _, hn₂, _, hl₂⟩ := (mem_zLists hZ hω hω₁ hω₂).mp h2
  have hfn1 : zFst hZ l₁ = n₁ := by rw [hl₁, zFst_op hZ]
  have hfn2 : zFst hZ l₂ = n₂ := by rw [hl₂, zFst_op hZ]
  refine zList_ext hZ hω hω₁ hω₂ hL.1 hR_mem ?_ ?_
  · rw [hL.2.1, hs2.1, hR.1, h12.2.1, hfn1, hfn2]
    exact A.add_succ n₁ n₂ hn₁ hn₂
  · intro k hk
    rw [hL.2.1, hs2.1, hfn1, hfn2] at hk
    change E k (zApp hZ (zApp hZ A.addFn (zSucc hZ n₂)) n₁) at hk
    rw [A.add_succ n₁ n₂ hn₁ hn₂] at hk
    rcases (mSucc hZ).mp hk with hklt | rfl
    · rw [hR.2.1 k (by rw [h12.2.1, hfn1, hfn2]; exact hklt)]
      have hkω := hω.1.1 _ k (zAdd_mem hZ hω A hn₁ hn₂) hklt
      rcases hω.1.2.2 k n₁ hkω hn₁ with rfl | hkn1 | hn1k
      · have h02 : E (zEmpty hZ) n₂ := by
          rcases omega_zero_or_succ hZ hω hn₂ with rfl | ⟨j, _, rfl⟩
          · change E k (zApp hZ (zApp hZ A.addFn (zEmpty hZ)) k) at hklt
            rw [A.add_zero k hkω] at hklt; exact False.elim (zIrrefl hZ _ hklt)
          · rcases hω.1.2.2 (zEmpty hZ) (zSucc hZ j) (zEmpty_mem_omega hZ hω) hn₂ with h | h | h
            · exact False.elim (zSucc_ne_empty hZ j h.symm)
            · exact h
            · exact False.elim (not_mem_zEmpty hZ _ h)
        have h1L := hL.2.2.2 (zEmpty hZ) (by rw [hs2.1, hfn2]; exact (mSucc hZ).mpr (Or.inl h02))
        rw [hfn1, zAdd, A.add_zero k hkω, hs2.2.1 _ (hfn2.symm ▸ h02)] at h1L
        have h1R := h12.2.2.2 (zEmpty hZ) (hfn2.symm ▸ h02)
        rw [hfn1, zAdd, A.add_zero k hkω] at h1R
        rw [h1L, h1R]
      · rw [hL.2.2.1 k (hfn1.symm ▸ hkn1), h12.2.2.1 k (hfn1.symm ▸ hkn1)]
      · obtain ⟨j, hjω, hkj⟩ := (zSub_exists hZ hω hω₁ hω₂ A hn₁ hkω (Or.inr hn1k)).exists
        have hjn2 : E j n₂ := by
          rcases hω.1.2.2 j n₂ hjω hn₂ with rfl | h1' | h2'
          · exact False.elim (zIrrefl hZ _ (hkj ▸ hklt))
          · exact h1'
          · exact False.elim (zAsymm hZ hklt (hkj ▸ zAdd_lt_right hZ hω A hn₁ hjω h2'))
        have h1L := hL.2.2.2 j (by rw [hs2.1, hfn2]; exact (mSucc hZ).mpr (Or.inl hjn2))
        rw [hfn1, hkj, hs2.2.1 j (hfn2.symm ▸ hjn2)] at h1L
        have h1R := h12.2.2.2 j (hfn2.symm ▸ hjn2)
        rw [hfn1, hkj] at h1R
        rw [h1L, h1R]
    · have h1L := hL.2.2.2 n₂ (by rw [hs2.1, hfn2]; exact (mSucc hZ).mpr (Or.inr rfl))
      rw [hfn1, ← hfn2, hs2.2.2] at h1L
      have hrr := hR.2.2
      rw [h12.2.1, hfn1] at hrr
      have hres := h1L.trans hrr.symm
      rw [hfn2] at hres
      exact hres
/-- A `WordSystem` inside `E`: an internal function `W : ω₂ →_E (ω₂ →_E zLists)` satisfying
`low`, `large`, and `joint` (with internal `Rfun`!). -/
structure WordSystem (ω₁ ω₂ : ℕ) (A : ZArith E hZ ω) where
  W : ℕ
  W_fun : ∀ t, E t ω₂ → IsFunction E (zApp hZ W t) ω₂ (zLists hZ ω ω₁)
  low : ∀ t b, E t ω₂ → E b ω₁ →
    IsCountable (E := E) ω (zSep hZ t (fun a => ∀ v, lMem hZ v (zApp hZ (zApp hZ W t) a) → v = b ∨ E v b) (by
      exact (DS.forall ((DS.comp2 (def_lMem hZ) (DT.var 0)
        (DT.comp2 (dTApp hZ) (DT.const (zApp hZ W t)) (DT.var 1))).imp
        ((DT.eq (DT.var 0) (DT.const b)).or (DT.mem (DT.var 0) (DT.const b))))).of_iff
        fun _ => by simp))
  large : ∀ t S b, E t ω₂ → IsSubset E S t → ¬ Small (E := E) hZ ω ω₂ S → E b ω₁ →
    ∃ v, E v ω₁ ∧ (b = v ∨ E b v) ∧
      ¬ IsCountable (E := E) ω (zSep hZ S (fun a => lMem hZ v (zApp hZ (zApp hZ W t) a))
        (DS.comp2 (def_lMem hZ) (DT.const v)
          (DT.comp2 (dTApp hZ) (DT.const (zApp hZ W t)) (DT.var 0))))
  joint : ∀ T S, IsFunction E T (zProd hZ ω ω) ω₂ →
    (∀ i j, E i ω → E j ω →
      zApp hZ T (zOP hZ (zEmpty hZ) (zEmpty hZ)) = zApp hZ T (zOP hZ i j) ∨
      E (zApp hZ T (zOP hZ (zEmpty hZ) (zEmpty hZ))) (zApp hZ T (zOP hZ i j))) →
    IsSubset E S (zApp hZ T (zOP hZ (zEmpty hZ) (zEmpty hZ))) →
    ¬ Small (E := E) hZ ω ω₂ S →
    ∃ B, IsSubset E B S ∧ ¬ Small (E := E) hZ ω ω₂ B ∧
      ∃ Pfun Rfun, IsFunction E Pfun B (zLists hZ ω ω₁) ∧
        IsFunction E Rfun (zProd hZ ω ω) (zLists hZ ω ω₁) ∧
        ∀ a i j, E a B → E i ω → E j ω →
          zApp hZ (zApp hZ W (zApp hZ T (zOP hZ i j))) a =
          zAppend hZ ω₁ A (zApp hZ Pfun a) (zApp hZ Rfun (zOP hZ i j))
/-- Construction of a `WordSystem` inside `E` (pure ZFC, no CH needed). -/
theorem exists_wordSystem (A : ZArith E hZ ω) : Nonempty (WordSystem hZ ω₁ ω₂ A) := by
  let Injs (t : ℕ) : ℕ :=
    zSep hZ (zFunSpace hZ t ω₁) (fun f => IsInjection (E := E) f t ω₁)
      (DS.comp3 (def_IsInjection (E := E) hZ) (DT.var 0) (DT.const t) (DT.const ω₁))
  have hdef_Injs : DT E 1 (fun v => Injs (v 0)) :=
    DT.of_mem_iff hZ (((DS.comp3 def_IsFunction (DT.var 0) (DT.var 1) (DT.const ω₁)).and
      (DS.comp3 (def_IsInjection (E := E) hZ) (DT.var 0) (DT.var 1) (DT.const ω₁))).of_iff fun _ => by
      simp only [Injs, mSep hZ, mem_zFunSpace hZ]; exact Iff.rfl)
  obtain ⟨keyFam, _, _, hkey_mem⟩ := zChooseFam hZ (a := ω₂) (F := Injs) hdef_Injs (fun t ht => by
    obtain ⟨f, hf⟩ := inj_of_lt_card hZ hω hω₁ hω₂ hω₂.1 ht hω₂
    exact ⟨f, (mSep hZ).mpr ⟨(mem_zFunSpace hZ).mpr hf.1, hf⟩⟩)
  have hkey_inj : ∀ t, E t ω₂ → IsInjection (E := E) (zApp hZ keyFam t) t ω₁ :=
    fun t ht => ((mSep hZ).mp (hkey_mem t ht)).2
  let key (t d : ℕ) : ℕ := zApp hZ (zApp hZ keyFam t) d
  have hdef_key : DT E 2 (fun v => key (v 0) (v 1)) :=
    DT.comp2 (dTApp hZ) (DT.comp2 (dTApp hZ) (DT.const keyFam) (DT.var 0)) (DT.var 1)
  let IsPivot (t a d : ℕ) : Prop :=
    E d t ∧ (a = d ∨ E a d) ∧
    ∀ d', E d' t → (a = d' ∨ E a d') → key t d = key t d' ∨ E (key t d) (key t d')
  have hdef_IsPivot : DS E 3 (fun v => IsPivot (v 0) (v 1) (v 2)) := by
    have h3 : DS E 3 (fun v => ∀ d', E d' (v 0) → (v 1 = d' ∨ E (v 1) d') →
        key (v 0) (v 2) = key (v 0) d' ∨ E (key (v 0) (v 2)) (key (v 0) d')) :=
      (DS.forall (((DS.mem 0 1).and ((DS.eq 2 0).or (DS.mem 2 0))).imp
        ((DT.eq (DT.comp2 hdef_key (DT.var 1) (DT.var 3))
                     (DT.comp2 hdef_key (DT.var 1) (DT.var 0))).or
         (DT.mem (DT.comp2 hdef_key (DT.var 1) (DT.var 3))
                      (DT.comp2 hdef_key (DT.var 1) (DT.var 0)))))).of_iff
        fun _ => by simp [and_imp]
    exact ((DS.mem 2 0).and (((DS.eq 1 2).or (DS.mem 1 2)).and h3)).of_iff fun _ => Iff.rfl
  let pivot (t a : ℕ) : ℕ :=
    if h : ∃! d, IsPivot t a d then Classical.choose h.exists else zEmpty hZ
  have hdef_pivot : DT E 2 (fun v => pivot (v 0) (v 1)) := by
    have hex : DS E 2 (fun v => ∃! d, IsPivot (v 0) (v 1) d) := by
      have hu : DS E 4 (fun v => IsPivot (v 2) (v 3) (v 0) → v 0 = v 1) :=
        (DS.comp3 hdef_IsPivot (DT.var 2) (DT.var 3) (DT.var 0)).imp (DS.eq 0 1)
      exact ((DS.comp3 hdef_IsPivot (DT.var 1) (DT.var 2) (DT.var 0)).and hu.forall).exists.of_iff
        fun _ => by simp [ExistsUnique]
    refine (((DS.reindex ![1, 2] hex).and
        (DS.comp3 hdef_IsPivot (DT.var 1) (DT.var 2) (DT.var 0))).or
      ((DS.reindex ![1, 2] hex).not.and (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))).of_iff fun v => ?_
    by_cases h : ∃! d, IsPivot (v 1) (v 2) d
    · have hr : (v ∘ ![1, 2]) 0 = v 1 ∧ (v ∘ ![1, 2]) 1 = v 2 := ⟨rfl, rfl⟩
      simp only [pivot, fin_comp_succ_zero, fin_comp_succ_one, hr.1, hr.2]
      rw [dif_pos h]
      simp only [h, true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun hv => h.unique hv (Classical.choose_spec h.exists),
             fun heq => by rw [heq]; exact Classical.choose_spec h.exists⟩
    · have hr : (v ∘ ![1, 2]) 0 = v 1 ∧ (v ∘ ![1, 2]) 1 = v 2 := ⟨rfl, rfl⟩
      simp only [pivot, fin_comp_succ_zero, fin_comp_succ_one, hr.1, hr.2]
      rw [dif_neg h]
      simp only [h, false_and, not_false_eq_true, true_and, false_or]
  have hpivot_spec : ∀ {t a}, E t ω₂ → E a t → IsPivot t a (pivot t a) := by
    intro t a ht hat
    have hk := hkey_inj t ht
    have hexv : ∃ v, E v ω₁ ∧ ∃ d, E d t ∧ (a = d ∨ E a d) ∧ key t d = v :=
      ⟨key t a, appM hZ hk.1 hat, a, hat, Or.inl rfl, rfl⟩
    obtain ⟨v, hvω1, ⟨d, hdt, had, hkd⟩, hminv⟩ := ord_min hZ hω₁.1.1
      (P := fun v => ∃ d, E d t ∧ (a = d ∨ E a d) ∧ key t d = v)
      (((DT.mem (DT.var 0) (DT.const t)).and
        (((DT.eq (DT.const a) (DT.var 0)).or (DT.mem (DT.const a) (DT.var 0))).and
         (DT.eq (DT.comp2 hdef_key (DT.const t) (DT.var 0)) (DT.var 1)))).exists.of_iff
        fun _ => by simp) hexv
    have hpd : IsPivot t a d := ⟨hdt, had, fun d' hd't had' => by
      have hkd' := appM hZ hk.1 hd't
      rw [hkd]; exact hminv (key t d') hkd' ⟨d', hd't, had', rfl⟩⟩
    have huniq : ∃! d₀, IsPivot t a d₀ := ⟨d, hpd, fun d' hpd' => by
      rcases hpd.2.2 d' hpd'.1 hpd'.2.1 with h1 | h1
      · exact ((injApp hZ).mp hk).2 _ _ hpd'.1 hpd.1 h1.symm
      · rcases hpd'.2.2 d hpd.1 hpd.2.1 with h2 | h2
        · exact ((injApp hZ).mp hk).2 _ _ hpd'.1 hpd.1 h2
        · exact False.elim (zAsymm hZ h1 h2)⟩
    simp only [pivot, dif_pos huniq]; exact Classical.choose_spec huniq.exists
  have hpivot_mono : ∀ {t a r}, E t ω₂ → E a t → E r t → (a = r ∨ E a r) →
      key t (pivot t a) = key t (pivot t r) ∨ E (key t (pivot t a)) (key t (pivot t r)) := by
    intro t a r ht ha hr har
    have hpr := hpivot_spec ht hr
    refine (hpivot_spec ht ha).2.2 (pivot t r) hpr.1 ?_
    rcases har with rfl | har
    · exact hpr.2.1
    · rcases hpr.2.1 with heq | hrd
      · exact Or.inr (heq ▸ har)
      · exact Or.inr ((ord_mem_isOrd hZ hω₂.1.1 ht).2.1 _ hpr.1 r a hrd har)
  have hpivot_stable : ∀ {t a r}, E t ω₂ → E a t → E r t → (a = r ∨ E a r) →
      (r = pivot t a ∨ E r (pivot t a)) → pivot t r = pivot t a := by
    intro t a r ht ha hr har hrd
    have h1 := (hpivot_spec ht hr).2.2 (pivot t a) (hpivot_spec ht ha).1 hrd
    have h2 := hpivot_mono ht ha hr har
    have heq : key t (pivot t r) = key t (pivot t a) := by
      rcases h1 with h | h; · exact h
      rcases h2 with h' | h'; · exact h'.symm
      exact False.elim (zAsymm hZ h h')
    exact ((injApp hZ).mp (hkey_inj t ht)).2 _ _ (hpivot_spec ht hr).1 (hpivot_spec ht ha).1 heq
  let L := zLists hZ ω ω₁
  let step (t prev : ℕ) : ℕ :=
    zSep hZ (zProd hZ ω₂ L)
      (fun p => ∃ a, E a ω₂ ∧
        ((E a t ∧ p = zOP hZ a (zSnoc hZ (zApp hZ (zApp hZ prev (pivot t a)) a) (key t (pivot t a)))) ∨
         (¬ E a t ∧ p = zOP hZ a (zNil hZ)))) (by
        have r1 : DS E 2 (fun v => E (v 0) t ∧
            v 1 = zOP hZ (v 0) (zSnoc hZ (zApp hZ (zApp hZ prev (pivot t (v 0))) (v 0)) (key t (pivot t (v 0))))) :=
          (DT.mem (DT.var 0) (DT.const t)).and
            (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
              (DT.comp2 (defT_zSnoc hZ)
                (DT.comp2 (dTApp hZ)
                  (DT.comp2 (dTApp hZ) (DT.const prev)
                    (DT.comp2 hdef_pivot (DT.const t) (DT.var 0)))
                  (DT.var 0))
                (DT.comp2 hdef_key (DT.const t)
                  (DT.comp2 hdef_pivot (DT.const t) (DT.var 0))))))
        have r2 : DS E 2 (fun v => ¬ E (v 0) t ∧ v 1 = zOP hZ (v 0) (zNil hZ)) :=
          (DT.mem (DT.var 0) (DT.const t)).not.and
            (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0) (DT.const (zNil hZ))))
        exact ((DT.mem (DT.var 0) (DT.const ω₂)).and (r1.or r2)).exists.of_iff fun _ => by simp)
  have hdef_step : DT E 2 (fun v => step (v 0) (v 1)) := by
    refine DT.of_mem_iff hZ ?_
    have r1 : DS E 4 (fun v => E (v 0) (v 2) ∧
        v 1 = zOP hZ (v 0) (zSnoc hZ (zApp hZ (zApp hZ (v 3) (pivot (v 2) (v 0))) (v 0)) (key (v 2) (pivot (v 2) (v 0))))) :=
      (DS.mem 0 2).and
        (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
          (DT.comp2 (defT_zSnoc hZ)
            (DT.comp2 (dTApp hZ)
              (DT.comp2 (dTApp hZ) (DT.var 3)
                (DT.comp2 hdef_pivot (DT.var 2) (DT.var 0)))
              (DT.var 0))
            (DT.comp2 hdef_key (DT.var 2)
              (DT.comp2 hdef_pivot (DT.var 2) (DT.var 0))))))
    have r2 : DS E 4 (fun v => ¬ E (v 0) (v 2) ∧ v 1 = zOP hZ (v 0) (zNil hZ)) :=
      (DS.mem 0 2).not.and
        (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0) (DT.const (zNil hZ))))
    have hex := ((DT.mem (DT.var 0) (DT.const ω₂)).and (r1.or r2)).exists
    exact ((DT.mem (DT.var 0) (DT.const (zProd hZ ω₂ L))).and hex).of_iff fun v => by
      simp only [step, mSep hZ, Fin.cons_zero, Fin.cons_succ]
      rfl
  obtain ⟨W, _, hW, hWrec⟩ := ord_rec hZ hω₂.1.1 hdef_step
  let word (t a : ℕ) : ℕ := zApp hZ (zApp hZ W t) a
  have hdef_word : DT E 2 (fun v => word (v 0) (v 1)) :=
    DT.comp2 (dTApp hZ) (DT.comp2 (dTApp hZ) (DT.const W) (DT.var 0)) (DT.var 1)
  have hW_fun : ∀ t, E t ω₂ → IsFunction E (zApp hZ W t) ω₂ L ∧
      (∀ a, E a t → word t a = zSnoc hZ (word (pivot t a) a) (key t (pivot t a))) ∧
      (∀ a, E a ω₂ → ¬ E a t → word t a = zNil hZ) := by
    have hP : DS E 1 (fun v => IsFunction E (zApp hZ W (v 0)) ω₂ L) :=
      DS.comp3 def_IsFunction (DT.comp2 (dTApp hZ) (DT.const W) (DT.var 0))
        (DT.const ω₂) (DT.const L)
    have hfun : ∀ t, E t ω₂ → IsFunction E (zApp hZ W t) ω₂ L := by
      refine ord_ind hZ hω₂.1.1 hP fun t ht ih => ?_
      rw [hWrec t ht]
      refine ⟨fun p hp => ?_, fun a ha => ?_⟩
      · obtain ⟨a, y, ha, hy, rfl⟩ := (mProd hZ).mp ((mSep hZ).mp hp).1
        exact ⟨a, y, ha, hy, isOPair_zOPair hZ a y⟩
      · by_cases hat : E a t
        · have hd := (hpivot_spec ht hat).1
          have hprev : zApp hZ (zRestrict hZ W t) (pivot t a) = zApp hZ W (pivot t a) :=
            zApp_zRestrict hZ hW (hω₂.1.1.1 t _ ht hd) hd
          have hval_mem : E (zSnoc hZ (word (pivot t a) a) (key t (pivot t a))) L :=
            zSnoc_mem hZ hω hω₁ hω₂ (appM hZ (ih _ hd) ha) (appM hZ (hkey_inj t ht).1 hd)
          refine ⟨_, ⟨hval_mem, (gvIff hZ).mpr ((mSep hZ).mpr
            ⟨(mProd hZ).mpr ⟨a, _, ha, hval_mem, rfl⟩, a, ha, Or.inl ⟨hat, by rw [hprev]⟩⟩)⟩, ?_⟩
          rintro y ⟨_, hgv⟩
          rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨a', _, ⟨_, heq⟩ | ⟨hnat, heq⟩⟩
          · obtain ⟨rfl, rfl⟩ := opInj hZ heq; rw [hprev]
          · obtain ⟨rfl, _⟩ := opInj hZ heq; exact False.elim (hnat hat)
        · refine ⟨zNil hZ, ⟨zNil_mem hZ hω hω₁ hω₂, (gvIff hZ).mpr ((mSep hZ).mpr
            ⟨(mProd hZ).mpr ⟨a, _, ha, zNil_mem hZ hω hω₁ hω₂, rfl⟩, a, ha, Or.inr ⟨hat, rfl⟩⟩)⟩, ?_⟩
          rintro y ⟨_, hgv⟩
          rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨a', _, ⟨hat', heq⟩ | ⟨_, heq⟩⟩
          · obtain ⟨rfl, _⟩ := opInj hZ heq; exact False.elim (hat hat')
          · obtain ⟨rfl, rfl⟩ := opInj hZ heq; rfl
    intro t ht
    refine ⟨hfun t ht, fun a hat => ?_, fun a ha hnat => ?_⟩
    · have ha2 := hω₂.1.1.1 t a ht hat
      have hd := (hpivot_spec ht hat).1
      have hprev : zApp hZ (zRestrict hZ W t) (pivot t a) = zApp hZ W (pivot t a) :=
        zApp_zRestrict hZ hW (hω₂.1.1.1 t _ ht hd) hd
      have hgv := graphValue_zApp hZ (hfun t ht) ha2
      rw [hWrec t ht] at hgv
      rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨a', _, ⟨_, heq⟩ | ⟨hnat, heq⟩⟩
      · obtain ⟨rfl, hval⟩ := opInj hZ heq; rw [hprev, ← hWrec t ht] at hval; exact hval
      · obtain ⟨rfl, _⟩ := opInj hZ heq; exact False.elim (hnat hat)
    · have hgv := graphValue_zApp hZ (hfun t ht) ha
      rw [hWrec t ht] at hgv
      rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨a', _, ⟨hat', heq⟩ | ⟨_, heq⟩⟩
      · obtain ⟨rfl, _⟩ := opInj hZ heq; exact False.elim (hnat hat')
      · obtain ⟨rfl, hval⟩ := opInj hZ heq; rw [← hWrec t ht] at hval; exact hval
  have hword_mem : ∀ {t a}, E t ω₂ → E a ω₂ → E (word t a) L :=
    fun ht ha => appM hZ (hW_fun _ ht).1 ha
  have hfinal_mem : ∀ {t a}, E t ω₂ → E a t → lMem hZ (key t (pivot t a)) (word t a) := by
    intro t a ht hat
    have hd := (hpivot_spec ht hat).1
    rw [(hW_fun t ht).2.1 a hat]
    exact (lMem_zSnoc hZ hω hω₁ hω₂ (hword_mem (hω₂.1.1.1 t _ ht hd) (hω₂.1.1.1 t a ht hat))
      (appM hZ (hkey_inj t ht).1 hd)).mpr (Or.inr rfl)
  have hprev_mem : ∀ {t a v}, E t ω₂ → E a t → lMem hZ v (word (pivot t a) a) → lMem hZ v (word t a) := by
    intro t a v ht hat hv
    have hd := (hpivot_spec ht hat).1
    rw [(hW_fun t ht).2.1 a hat]
    exact (lMem_zSnoc hZ hω hω₁ hω₂ (hword_mem (hω₂.1.1.1 t _ ht hd) (hω₂.1.1.1 t a ht hat))
      (appM hZ (hkey_inj t ht).1 hd)).mpr (Or.inl hv)
  have hLowKey_cnt : ∀ t b, E t ω₂ → E b ω₁ →
      IsCountable (E := E) ω (zSep hZ t (fun d => key t d = b ∨ E (key t d) b)
        ((DT.eq (DT.comp2 hdef_key (DT.const t) (DT.var 0)) (DT.const b)).or
         (DT.mem (DT.comp2 hdef_key (DT.const t) (DT.var 0)) (DT.const b)))) := by
    intro t b ht hb
    let D := zSep hZ t (fun d => key t d = b ∨ E (key t d) b) ((DT.eq (DT.comp2 hdef_key (DT.const t) (DT.var 0)) (DT.const b)).or (DT.mem (DT.comp2 hdef_key (DT.const t) (DT.var 0)) (DT.const b)))
    obtain ⟨f, hf, happ⟩ := zMkFun hZ (a := D) (b := zSucc hZ b) (t := fun d => key t d)
      (DT.comp2 hdef_key (DT.const t) (DT.var 0))
      (fun d hd => by
        rcases ((mSep hZ).mp hd).2 with h | h
        · exact (mSucc hZ).mpr (Or.inr h)
        · exact (mSucc hZ).mpr (Or.inl h))
    have hfinj : IsInjection (E := E) f D (zSucc hZ b) :=
      (injApp hZ).mpr ⟨hf, fun d₁ d₂ h1 h2 heq => by
        rw [happ d₁ h1, happ d₂ h2] at heq
        exact ((injApp hZ).mp (hkey_inj t ht)).2 _ _ ((mSep hZ).mp h1).1 ((mSep hZ).mp h2).1 heq⟩
    exact zInj_comp hZ ⟨f, hfinj⟩ (countable_succ_of_lt_omega1 hZ hω hω₁ hω₂ hb)
  let LowSet (t b : ℕ) : ℕ :=
    zSep hZ t (fun a => ∀ v, lMem hZ v (word t a) → v = b ∨ E v b) (by
      exact (DS.forall ((DS.comp2 (def_lMem hZ) (DT.var 0)
        (DT.comp2 hdef_word (DT.const t) (DT.var 1))).imp
        ((DT.eq (DT.var 0) (DT.const b)).or (DT.mem (DT.var 0) (DT.const b))))).of_iff
        fun _ => by simp)
  have hdef_LowSet : DT E 2 (fun v => LowSet (v 0) (v 1)) :=
    DT.of_mem_iff hZ (((DS.mem 0 1).and
      (DS.forall ((DS.comp2 (def_lMem hZ) (DT.var 0)
        (DT.comp2 hdef_word (DT.var 2) (DT.var 1))).imp
        ((DS.eq 0 3).or (DS.mem 0 3))))).of_iff fun _ => by
      simp [LowSet, mSep hZ])
  have hlow : ∀ t, E t ω₂ → ∀ b, E b ω₁ → IsCountable (E := E) ω (LowSet t b) := by
    have hP : DS E 1 (fun v => ∀ b, E b ω₁ → IsCountable (E := E) ω (LowSet (v 0) b)) :=
      (DS.forall ((DT.mem (DT.var 0) (DT.const ω₁)).imp
        (DS.comp1 (def_IsCountable hZ (ω := ω)) (DT.comp2 hdef_LowSet (DT.var 1) (DT.var 0))))).of_iff
        fun _ => by simp
    refine ord_ind hZ hω₂.1.1 hP fun t ht ih b hb => ?_
    let D := zSep hZ t (fun d => key t d = b ∨ E (key t d) b) ((DT.eq (DT.comp2 hdef_key (DT.const t) (DT.var 0)) (DT.const b)).or (DT.mem (DT.comp2 hdef_key (DT.const t) (DT.var 0)) (DT.const b)))
    have hD_cnt := hLowKey_cnt t b ht hb
    obtain ⟨fam, hfam, hfam_cnt⟩ := countable_image hZ hω hω₁ hω₂ hD_cnt
      (t := fun d => zBUnion hZ (LowSet d b) (zSing hZ d))
      (DT.comp2 (defT_zBUnion hZ)
        (DT.comp2 hdef_LowSet (DT.var 0) (DT.const b))
        (DT.comp1 (defT_zSing hZ) (DT.var 0)))
    have hU_cnt : IsCountable (E := E) ω (zUnion hZ fam) :=
      countable_union hZ hω hω₁ hω₂ A hfam_cnt fun s hs => by
        obtain ⟨d, hdD, rfl⟩ := (hfam s).mp hs
        have hdt := ((mSep hZ).mp hdD).1
        refine countable_bunion hZ hω hω₁ hω₂ A (ih d hdt b hb) ?_
        obtain ⟨f, hf, _⟩ := zMkFun hZ (a := zSing hZ d) (b := ω) (t := fun _ => zEmpty hZ)
          (DT.const (zEmpty hZ)) (fun _ _ => zEmpty_mem_omega hZ hω)
        exact ⟨f, (injApp hZ).mpr ⟨hf, fun x y hx hy _ => by
          rw [mem_zSing hZ] at hx hy; exact hx.trans hy.symm⟩⟩
    refine zInj_comp hZ (zInj_of_subset hZ (a := LowSet t b) (b := zUnion hZ fam) fun a ha => ?_) hU_cnt
    obtain ⟨hat, ha_low⟩ := (mSep hZ).mp ha
    have hd_spec := hpivot_spec ht hat
    have hdD : E (pivot t a) D := (mSep hZ).mpr ⟨hd_spec.1, ha_low _ (hfinal_mem ht hat)⟩
    refine (mem_zUnion hZ).mpr ⟨zBUnion hZ (LowSet (pivot t a) b) (zSing hZ (pivot t a)),
      (hfam _).mpr ⟨pivot t a, hdD, rfl⟩, (mem_zBUnion hZ).mpr ?_⟩
    rcases hd_spec.2.1 with heq | hlt
    · exact Or.inr ((mem_zSing hZ).mpr heq)
    · exact Or.inl ((mSep hZ).mpr ⟨hlt, fun v hv => ha_low v (hprev_mem ht hat hv)⟩)
  have hsmall_of_high : ∀ t, E t ω₂ → ∀ b S, E b ω₁ → E S (zPow hZ t) →
      (∀ v, E v ω₁ → (b = v ∨ E b v) →
        IsCountable (E := E) ω (zSep hZ S (fun a => lMem hZ v (word t a))
          (DS.comp2 (def_lMem hZ) (DT.const v)
            (DT.comp2 hdef_word (DT.const t) (DT.var 0))))) →
      Small (E := E) hZ ω ω₂ S := by
    let HighFib (t S v : ℕ) : ℕ :=
      zSep hZ S (fun a => lMem hZ v (word t a))
        (DS.comp2 (def_lMem hZ) (DT.const v)
          (DT.comp2 hdef_word (DT.const t) (DT.var 0)))
    have hdef_HF : DT E 3 (fun v => HighFib (v 0) (v 1) (v 2)) :=
      DT.of_mem_iff hZ (((DS.mem 0 2).and
        (DS.comp2 (def_lMem hZ) (DT.var 3) (DT.comp2 hdef_word (DT.var 1) (DT.var 0)))).of_iff
        fun _ => by simp [HighFib, mSep hZ])
    have hP : DS E 1 (fun v => ∀ b S, E b ω₁ → E S (zPow hZ (v 0)) →
        (∀ w, E w ω₁ → (b = w ∨ E b w) → IsCountable (E := E) ω (HighFib (v 0) S w)) →
        Small (E := E) hZ ω ω₂ S) := by
      have hhyp : DS E 3 (fun v => ∀ w, E w ω₁ → (v 1 = w ∨ E (v 1) w) →
          IsCountable (E := E) ω (HighFib (v 2) (v 0) w)) :=
        (DS.forall (((DT.mem (DT.var 0) (DT.const ω₁)).and
          ((DS.eq 2 0).or (DS.mem 2 0))).imp
          (DS.comp1 (def_IsCountable hZ (ω := ω))
            (DT.comp3 hdef_HF (DT.var 3) (DT.var 1) (DT.var 0))))).of_iff
          fun _ => by simp [and_imp]
      have body : DS E 3 (fun v => (E (v 1) ω₁ ∧ E (v 0) (zPow hZ (v 2)) ∧
          (∀ w, E w ω₁ → (v 1 = w ∨ E (v 1) w) → IsCountable (E := E) ω (HighFib (v 2) (v 0) w))) →
          Small (E := E) hZ ω ω₂ (v 0)) :=
        ((DT.mem (DT.var 1) (DT.const ω₁)).and
          ((DT.mem (DT.var 0) (DT.comp1 (defT_zPow hZ) (DT.var 2))).and hhyp)).imp
          (DS.comp1 (def_Small hZ hω hω₁ hω₂) (DT.var 0))
      exact body.forall.forall.of_iff fun _ => by simp [and_imp]
    refine ord_ind hZ hω₂.1.1 hP fun t ht ih b S hb hSpow hh => ?_
    have hSsub_t : IsSubset E S t := (mem_zPow hZ).mp hSpow
    have hSsub_2 : IsSubset E S ω₂ := fun a ha => hω₂.1.1.1 t a ht (hSsub_t a ha)
    let H := zSep hZ S (fun a => b = key t (pivot t a) ∨ E b (key t (pivot t a)))
      ((DT.eq (DT.const b)
          (DT.comp2 hdef_key (DT.const t) (DT.comp2 hdef_pivot (DT.const t) (DT.var 0)))).or
       (DT.mem (DT.const b)
          (DT.comp2 hdef_key (DT.const t) (DT.comp2 hdef_pivot (DT.const t) (DT.var 0)))))
    have hH_thin : Thin (E := E) hZ ω H := by
      intro a ha
      obtain ⟨haS, _⟩ := (mSep hZ).mp ha
      have hat := hSsub_t a haS
      let m := key t (pivot t a)
      have hm_ω1 : E m ω₁ := appM hZ (hkey_inj t ht).1 (hpivot_spec ht hat).1
      let I := zSep hZ (zSucc hZ m) (fun v => b = v ∨ E b v)
        ((DT.eq (DT.const b) (DT.var 0)).or (DT.mem (DT.const b) (DT.var 0)))
      have hI_cnt : IsCountable (E := E) ω I :=
        zInj_comp hZ (zInj_of_subset hZ fun _ hv => ((mSep hZ).mp hv).1)
          (countable_succ_of_lt_omega1 hZ hω hω₁ hω₂ hm_ω1)
      obtain ⟨fam, hfam, hfam_cnt⟩ := countable_image hZ hω hω₁ hω₂ hI_cnt
        (t := fun v => HighFib t S v)
        (DT.comp3 hdef_HF (DT.const t) (DT.const S) (DT.var 0))
      have hU_cnt : IsCountable (E := E) ω (zUnion hZ fam) :=
        countable_union hZ hω hω₁ hω₂ A hfam_cnt fun s hs => by
          obtain ⟨v, hvI, rfl⟩ := (hfam s).mp hs
          obtain ⟨hvm, hbv⟩ := (mSep hZ).mp hvI
          have hv_ω1 : E v ω₁ := by
            rcases (mSucc hZ).mp hvm with h | rfl
            · exact hω₁.1.1.1 m v hm_ω1 h
            · exact hm_ω1
          exact hh v hv_ω1 hbv
      refine zInj_comp hZ (zInj_of_subset hZ fun r hr => ?_) hU_cnt
      obtain ⟨hrH, hra⟩ := (mem_zInter hZ).mp hr
      obtain ⟨hrS, hbr⟩ := (mSep hZ).mp hrH
      have hrt := hSsub_t r hrS
      have hle_m := hpivot_mono ht hrt hat (Or.inr hra)
      have hvI : E (key t (pivot t r)) I := (mSep hZ).mpr ⟨by
        rcases hle_m with h | h
        · exact (mSucc hZ).mpr (Or.inr h)
        · exact (mSucc hZ).mpr (Or.inl h), hbr⟩
      exact (mem_zUnion hZ).mpr ⟨HighFib t S (key t (pivot t r)), (hfam _).mpr ⟨_, hvI, rfl⟩,
        (mSep hZ).mpr ⟨hrS, hfinal_mem ht hrt⟩⟩
    let D := zSep hZ t (fun d => key t d = b ∨ E (key t d) b) ((DT.eq (DT.comp2 hdef_key (DT.const t) (DT.var 0)) (DT.const b)).or (DT.mem (DT.comp2 hdef_key (DT.const t) (DT.var 0)) (DT.const b)))
    have hD_cnt := hLowKey_cnt t b ht hb
    let Piece (d : ℕ) : ℕ :=
      zSep hZ S (fun a => E a d ∧ ∀ v, lMem hZ v (word d a) → lMem hZ v (word t a)) (by
        have h2 : DS E 1 (fun v => ∀ w, lMem hZ w (word d (v 0)) → lMem hZ w (word t (v 0))) :=
          (DS.forall ((DS.comp2 (def_lMem hZ) (DT.var 0)
            (DT.comp2 hdef_word (DT.const d) (DT.var 1))).imp
            (DS.comp2 (def_lMem hZ) (DT.var 0)
              (DT.comp2 hdef_word (DT.const t) (DT.var 1))))).of_iff fun _ => by simp
        exact (DT.mem (DT.var 0) (DT.const d)).and h2)
    have hdef_Piece : DT E 1 (fun v => Piece (v 0)) :=
      DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const S)).and
        ((DS.mem 0 1).and
          (DS.forall ((DS.comp2 (def_lMem hZ) (DT.var 0)
            (DT.comp2 hdef_word (DT.var 2) (DT.var 1))).imp
            (DS.comp2 (def_lMem hZ) (DT.var 0)
              (DT.comp2 hdef_word (DT.const t) (DT.var 1))))))).of_iff fun _ => by
        simp [Piece, mSep hZ])
    obtain ⟨Ufam, hUfam, hUapp⟩ := zMkFun hZ (a := D) (b := zPow hZ ω₂)
      (t := fun d => zBUnion hZ (Piece d) (zSing hZ d))
      (DT.comp2 (defT_zBUnion hZ) hdef_Piece (DT.comp1 (defT_zSing hZ) (DT.var 0)))
      (fun d hd => (mem_zPow hZ).mpr fun x hx => by
        rcases (mem_zBUnion hZ).mp hx with h1 | h2
        · exact hSsub_2 x ((mSep hZ).mp h1).1
        · rw [mem_zSing hZ] at h2; rw [h2]; exact hω₂.1.1.1 t d ht ((mSep hZ).mp hd).1)
    let R := zDiff hZ S H
    have hR_small : Small (E := E) hZ ω ω₂ R := by
      refine smallCover hZ hω hω₁ hω₂ A hD_cnt hUfam (fun d hd => ?_) (fun a ha => ?_)
      · rw [hUapp d hd]
        have hdt := ((mSep hZ).mp hd).1
        have hPiece_sub : IsSubset E (Piece d) ω₂ := fun a ha => hSsub_2 a ((mSep hZ).mp ha).1
        have hPiece_small : Small (E := E) hZ ω ω₂ (Piece d) := by
          refine ih d hdt b (Piece d) hb ((mem_zPow hZ).mpr fun a ha => ((mSep hZ).mp ha).2.1) fun v hv hbv => ?_
          refine zInj_comp hZ (zInj_of_subset hZ fun a ha => ?_) (hh v hv hbv)
          obtain ⟨haP, hlv⟩ := (mSep hZ).mp ha
          obtain ⟨haS, _, himp⟩ := (mSep hZ).mp haP
          exact (mSep hZ).mpr ⟨haS, himp v hlv⟩
        have hSing_small : Small (E := E) hZ ω ω₂ (zSing hZ d) := by
          refine countableSmall hZ hω hω₁ hω₂ (fun x hx => by rw [mem_zSing hZ] at hx; rw [hx]; exact hω₂.1.1.1 t d ht hdt) ?_
          obtain ⟨f, hf, _⟩ := zMkFun hZ (a := zSing hZ d) (b := ω) (t := fun _ => zEmpty hZ)
            (DT.const (zEmpty hZ)) (fun _ _ => zEmpty_mem_omega hZ hω)
          exact ⟨f, (injApp hZ).mpr ⟨hf, fun x y hx hy _ => by
            rw [mem_zSing hZ] at hx hy; exact hx.trans hy.symm⟩⟩
        exact smallUnion hZ hω hω₁ hω₂ A hPiece_sub
          (fun x hx => by rw [mem_zSing hZ] at hx; rw [hx]; exact hω₂.1.1.1 t d ht hdt)
          hPiece_small hSing_small
      · obtain ⟨haS, haH⟩ := (mem_zDiff hZ).mp ha
        have hat := hSsub_t a haS
        have hd_spec := hpivot_spec ht hat
        have hkd_ω1 := appM hZ (hkey_inj t ht).1 hd_spec.1
        have hle_b : key t (pivot t a) = b ∨ E (key t (pivot t a)) b := by
          rcases hω₁.1.1.2.2 (key t (pivot t a)) b hkd_ω1 hb with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact False.elim (haH ((mSep hZ).mpr ⟨haS, Or.inr h⟩))
        have hdD : E (pivot t a) D := (mSep hZ).mpr ⟨hd_spec.1, hle_b⟩
        refine ⟨pivot t a, hdD, ?_⟩
        rw [hUapp _ hdD]
        rcases hd_spec.2.1 with heq | hlt
        · exact (mem_zBUnion hZ).mpr (Or.inr ((mem_zSing hZ).mpr heq))
        · exact (mem_zBUnion hZ).mpr (Or.inl ((mSep hZ).mpr ⟨haS, hlt, fun v hv => hprev_mem ht hat hv⟩))
    have hSeq : S = zBUnion hZ H R := zExt hZ fun a => by
      rw [mem_zBUnion hZ, mem_zDiff hZ]
      constructor
      · intro ha; by_cases h : E a H
        · exact Or.inl h
        · exact Or.inr ⟨ha, h⟩
      · rintro (h | ⟨h, _⟩)
        · exact ((mSep hZ).mp h).1
        · exact h
    rw [hSeq]
    exact smallUnion hZ hω hω₁ hω₂ A (fun a ha => hSsub_2 a ((mSep hZ).mp ha).1)
      (fun a ha => hSsub_2 a ((mem_zDiff hZ).mp ha).1) (thinSmall hZ hω hω₁ hω₂ (fun a ha => hSsub_2 a ((mSep hZ).mp ha).1) hH_thin) hR_small
  let Agree (s t a r : ℕ) : Prop :=
    ∃ u v, E u L ∧ E v L ∧
      ∀ z, E z ω₂ → (a = z ∨ E a z) → (z = r ∨ E z r) →
        ∃ p, E p L ∧ word s z = zAppend hZ ω₁ A p u ∧ word t z = zAppend hZ ω₁ A p v
  have hdef_Agree : DS E 4 (fun v => Agree (v 0) (v 1) (v 2) (v 3)) := by
    have hp : DS E 7 (fun v => ∃ p, E p L ∧
        word (v 3) (v 0) = zAppend hZ ω₁ A p (v 2) ∧
        word (v 4) (v 0) = zAppend hZ ω₁ A p (v 1)) :=
      ((DT.mem (DT.var 0) (DT.const L)).and
        ((DT.eq (DT.comp2 hdef_word (DT.var 4) (DT.var 1))
                     (DT.comp2 (defT_zAppend hZ ω₁ A) (DT.var 0) (DT.var 3))).and
         (DT.eq (DT.comp2 hdef_word (DT.var 5) (DT.var 1))
                     (DT.comp2 (defT_zAppend hZ ω₁ A) (DT.var 0) (DT.var 2))))).exists.of_iff
        fun _ => by simp
    have hall : DS E 6 (fun v => ∀ z, E z ω₂ → (v 4 = z ∨ E (v 4) z) → (z = v 5 ∨ E z (v 5)) →
        ∃ p, E p L ∧ word (v 2) z = zAppend hZ ω₁ A p (v 1) ∧
          word (v 3) z = zAppend hZ ω₁ A p (v 0)) :=
      (DS.forall (((DT.mem (DT.var 0) (DT.const ω₂)).and
        (((DS.eq 5 0).or (DS.mem 5 0)).and ((DS.eq 0 6).or (DS.mem 0 6)))).imp hp)).of_iff
        fun v => ⟨fun h z hz h1 h2 => h z ⟨hz, h1, h2⟩, fun h z ⟨hz, h1, h2⟩ => h z hz h1 h2⟩
    exact (((DT.mem (DT.var 1) (DT.const L)).and
      ((DT.mem (DT.var 0) (DT.const L)).and hall)).exists.exists).of_iff fun _ => by simp [Agree]
  let IsCompSet (s t Eset : ℕ) : Prop :=
    E Eset (zPow hZ ω₂) ∧ IsCountable (E := E) ω Eset ∧
    ∀ a, E a ω₂ → (a = s ∨ E a s) → (a = t ∨ E a t) →
      ∃ r, E r Eset ∧ (a = r ∨ E a r) ∧ (r = s ∨ E r s) ∧ (r = t ∨ E r t) ∧ Agree s t a r
  have hdef_IsCompSet : DS E 3 (fun v => IsCompSet (v 0) (v 1) (v 2)) := by
    have hexr : DS E 4 (fun v => ∃ r, E r (v 3) ∧ (v 0 = r ∨ E (v 0) r) ∧
        (r = v 1 ∨ E r (v 1)) ∧ (r = v 2 ∨ E r (v 2)) ∧ Agree (v 1) (v 2) (v 0) r) :=
      ((DS.mem 0 4).and
        (((DS.eq 1 0).or (DS.mem 1 0)).and
          (((DS.eq 0 2).or (DS.mem 0 2)).and
            (((DS.eq 0 3).or (DS.mem 0 3)).and
              (DS.comp4 hdef_Agree (DT.var 2) (DT.var 3) (DT.var 1) (DT.var 0)))))).exists.of_iff
        fun _ => by simp
    have h3 : DS E 3 (fun v => ∀ a, E a ω₂ → (a = v 0 ∨ E a (v 0)) → (a = v 1 ∨ E a (v 1)) →
        ∃ r, E r (v 2) ∧ (a = r ∨ E a r) ∧ (r = v 0 ∨ E r (v 0)) ∧ (r = v 1 ∨ E r (v 1)) ∧ Agree (v 0) (v 1) a r) :=
      (DS.forall (((DT.mem (DT.var 0) (DT.const ω₂)).and
        (((DS.eq 0 1).or (DS.mem 0 1)).and ((DS.eq 0 2).or (DS.mem 0 2)))).imp hexr)).of_iff
        fun _ => by simp [and_imp]
    exact ((DT.mem (DT.var 2) (DT.const (zPow hZ ω₂))).and
      ((DS.comp1 (def_IsCountable hZ (ω := ω)) (DT.var 2)).and h3)).of_iff fun _ => Iff.rfl
  let Comparable (s t : ℕ) : Prop := ∃ Eset, IsCompSet s t Eset
  have hdef_Comparable : DS E 2 (fun v => Comparable (v 0) (v 1)) :=
    (DS.comp3 hdef_IsCompSet (DT.var 1) (DT.var 2) (DT.var 0)).exists.of_iff fun _ => by simp [Comparable]
  have hcomp_symm : ∀ {s t}, Comparable s t → Comparable t s := by
    rintro s t ⟨Eset, hsub, hcnt, hcov⟩
    refine ⟨Eset, hsub, hcnt, fun a ha hat has => ?_⟩
    obtain ⟨r, hr, har, hrs, hrt, u, v, hu, hv, hag⟩ := hcov a ha has hat
    exact ⟨r, hr, har, hrt, hrs, v, u, hv, hu, fun z hz haz hzr => by
      obtain ⟨p, hp, h1, h2⟩ := hag z hz haz hzr; exact ⟨p, hp, h2, h1⟩⟩
  have hcomp_self : ∀ {s}, E s ω₂ → Comparable s s := by
    intro s hs
    refine ⟨zSing hZ s, (mem_zPow hZ).mpr fun x hx => by rw [mem_zSing hZ] at hx; subst hx; exact hs, ?_, fun a ha has _ => ?_⟩
    · obtain ⟨f, hf, _⟩ := zMkFun hZ (a := zSing hZ s) (b := ω) (t := fun _ => zEmpty hZ)
        (DT.const (zEmpty hZ)) (fun _ _ => zEmpty_mem_omega hZ hω)
      exact ⟨f, (injApp hZ).mpr ⟨hf, fun x y hx hy _ => by rw [mem_zSing hZ] at hx hy; exact hx.trans hy.symm⟩⟩
    · refine ⟨s, (mem_zSing hZ).mpr rfl, has, Or.inl rfl, Or.inl rfl,
        zNil hZ, zNil hZ, zNil_mem hZ hω hω₁ hω₂, zNil_mem hZ hω hω₁ hω₂,
        fun z hz _ _ => ⟨word s z, hword_mem hs hz, (zAppend_nil hZ hω hω₁ hω₂ A (hword_mem hs hz)).symm,
          (zAppend_nil hZ hω hω₁ hω₂ A (hword_mem hs hz)).symm⟩⟩
  have hcompare : ∀ t, E t ω₂ → ∀ s, E s ω₂ → (s = t ∨ E s t) → Comparable s t := by
    have hP : DS E 1 (fun v => ∀ s, E s ω₂ → (s = v 0 ∨ E s (v 0)) → Comparable s (v 0)) :=
      (DS.forall (((DT.mem (DT.var 0) (DT.const ω₂)).and
        ((DS.eq 0 1).or (DS.mem 0 1))).imp
        (DS.comp2 hdef_Comparable (DT.var 0) (DT.var 1)))).of_iff fun _ => by simp [and_imp]
    refine ord_ind hZ hω₂.1.1 hP fun t ht ih s hs hst => ?_
    rcases hst with rfl | hst
    · exact hcomp_self hs
    let b := key t s
    have hb : E b ω₁ := appM hZ (hkey_inj t ht).1 hst
    let D := zSep hZ t (fun d => key t d = b ∨ E (key t d) b) ((DT.eq (DT.comp2 hdef_key (DT.const t) (DT.var 0)) (DT.const b)).or (DT.mem (DT.comp2 hdef_key (DT.const t) (DT.var 0)) (DT.const b)))
    have hD_cnt := hLowKey_cnt t b ht hb
    let Wits (d : ℕ) : ℕ := zSep hZ (zPow hZ ω₂) (fun Eset => IsCompSet s d Eset)
      (DS.comp3 hdef_IsCompSet (DT.const s) (DT.const d) (DT.var 0))
    have hdef_Wits : DT E 1 (fun v => Wits (v 0)) :=
      DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const (zPow hZ ω₂))).and
        (DS.comp3 hdef_IsCompSet (DT.const s) (DT.var 1) (DT.var 0))).of_iff fun _ => by
        simp [Wits, mSep hZ])
    obtain ⟨ch, _, _, hch_mem⟩ := zChooseFam hZ (a := D) (F := Wits) hdef_Wits fun d hd => by
      have hdt := ((mSep hZ).mp hd).1
      have hd2 := hω₂.1.1.1 t d ht hdt
      have hcd : Comparable s d := by
        rcases hω₂.1.1.2.2 s d hs hd2 with rfl | hsd | hds
        · exact hcomp_self hs
        · exact ih d hdt s hs (Or.inr hsd)
        · exact hcomp_symm (ih s hst d hd2 (Or.inr hds))
      obtain ⟨Eset, hEset⟩ := hcd
      exact ⟨Eset, (mSep hZ).mpr ⟨hEset.1, hEset⟩⟩
    obtain ⟨fam, hfam, hfam_cnt⟩ := countable_image hZ hω hω₁ hω₂ hD_cnt
      (t := fun d => zApp hZ ch d) (DT.comp2 (dTApp hZ) (DT.const ch) (DT.var 0))
    let Eset := zUnion hZ fam
    have hE_sub : E Eset (zPow hZ ω₂) := (mem_zPow hZ).mpr fun r hr => by
      obtain ⟨E', hE'fam, hrE'⟩ := (mem_zUnion hZ).mp hr
      obtain ⟨d, hdD, rfl⟩ := (hfam E').mp hE'fam
      exact (mem_zPow hZ).mp ((mSep hZ).mp (hch_mem d hdD)).1 r hrE'
    have hE_cnt : IsCountable (E := E) ω Eset :=
      countable_union hZ hω hω₁ hω₂ A hfam_cnt fun E' hE' => by
        obtain ⟨d, hdD, rfl⟩ := (hfam E').mp hE'
        exact ((mSep hZ).mp (hch_mem d hdD)).2.2.1
    refine ⟨Eset, hE_sub, hE_cnt, fun a ha has _ => ?_⟩
    have hat : E a t := by
      rcases has with rfl | has'; · exact hst
      · exact hω₂.1.1.2.1 t ht s a hst has'
    let d := pivot t a
    have hd_spec := hpivot_spec ht hat
    have hdD : E d D := (mSep hZ).mpr ⟨hd_spec.1, hd_spec.2.2 s hst has⟩
    have hch_d := ((mSep hZ).mp (hch_mem d hdD)).2
    obtain ⟨r, hrEd, har, hrs, hrd, u, v, hu, hv, hag⟩ := hch_d.2.2 a ha has hd_spec.2.1
    have hrt : r = t ∨ E r t := Or.inr (by
      rcases hrs with rfl | hrs'; · exact hst
      · exact hω₂.1.1.2.1 t ht s r hst hrs')
    refine ⟨r, (mem_zUnion hZ).mpr ⟨zApp hZ ch d, (hfam _).mpr ⟨d, hdD, rfl⟩, hrEd⟩, har, hrs, hrt,
      u, zSnoc hZ v (key t d), hu, zSnoc_mem hZ hω hω₁ hω₂ hv (appM hZ (hkey_inj t ht).1 hd_spec.1),
      fun z hz haz hzr => ?_⟩
    obtain ⟨p, hp, hps, hpd⟩ := hag z hz haz hzr
    have hzs : z = s ∨ E z s := by
      rcases hzr with rfl | hzr'; · exact hrs
      rcases hrs with rfl | hrs'; · exact Or.inr hzr'
      exact Or.inr (hω₂.1.1.2.1 s hs r z hrs' hzr')
    have hzt : E z t := by
      rcases hzs with rfl | hzs'; · exact hst
      · exact hω₂.1.1.2.1 t ht s z hst hzs'
    have hzd : z = d ∨ E z d := by
      rcases hzr with rfl | hzr'; · exact hrd
      rcases hrd with rfl | hrd'; · exact Or.inr hzr'
      exact Or.inr (hω₂.1.1.2.1 d (hω₂.1.1.1 t d ht hd_spec.1) r z hrd' hzr')
    have hpz : pivot t z = d := hpivot_stable ht hat hzt haz hzd
    refine ⟨p, hp, hps, ?_⟩
    rw [(hW_fun t ht).2.1 z hzt, hpz, hpd,
      zAppend_zSnoc hZ hω hω₁ hω₂ A hp hv (appM hZ (hkey_inj t ht).1 hd_spec.1)]
  refine ⟨⟨W, fun t ht => (hW_fun t ht).1, fun t b ht hb => hlow t ht b hb, ?_, ?_⟩⟩
  · -- `large`
    intro t S b ht hSsub hS hb
    by_contra h; push Not at h
    exact hS (hsmall_of_high t ht b S hb ((mem_zPow hZ).mpr hSsub) h)
  · -- `joint`
    intro T S hT hT0 hSsub hS
    let z0 := zEmpty hZ
    have hz0 : E z0 ω := zEmpty_mem_omega hZ hω
    let t0 := zApp hZ T (zOP hZ z0 z0)
    have ht0 : E t0 ω₂ := appM hZ hT ((mProd hZ).mpr ⟨z0, z0, hz0, hz0, rfl⟩)
    have hSsub_2 : IsSubset E S ω₂ := fun a ha => hω₂.1.1.1 t0 a ht0 (hSsub a ha)
    let WitsT (q : ℕ) : ℕ := zSep hZ (zPow hZ ω₂) (fun Eset => IsCompSet t0 (zApp hZ T q) Eset)
      (DS.comp3 hdef_IsCompSet (DT.const t0)
        (DT.comp2 (dTApp hZ) (DT.const T) (DT.const q)) (DT.var 0))
    have hdef_WitsT : DT E 1 (fun v => WitsT (v 0)) :=
      DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const (zPow hZ ω₂))).and
        (DS.comp3 hdef_IsCompSet (DT.const t0)
          (DT.comp2 (dTApp hZ) (DT.const T) (DT.var 1)) (DT.var 0))).of_iff fun _ => by
        simp [WitsT, mSep hZ])
    obtain ⟨chE, _, _, hchE_mem⟩ := zChooseFam hZ (a := zProd hZ ω ω) (F := WitsT) hdef_WitsT fun q hq => by
      obtain ⟨i, j, hi, hj, rfl⟩ := (mProd hZ).mp hq
      obtain ⟨Eset, hEset⟩ := hcompare (zApp hZ T (zOP hZ i j)) (appM hZ hT hq) t0 ht0 (hT0 i j hi hj)
      exact ⟨Eset, (mSep hZ).mpr ⟨hEset.1, hEset⟩⟩
    have hgrid_cnt : IsCountable (E := E) ω (zProd hZ ω ω) := exists_zPairNat hZ hω A
    obtain ⟨famE, hfamE, hfamE_cnt⟩ := countable_image hZ hω hω₁ hω₂ hgrid_cnt
      (t := fun q => zApp hZ chE q) (DT.comp2 (dTApp hZ) (DT.const chE) (DT.var 0))
    let U := zUnion hZ famE
    have hU_cnt : IsCountable (E := E) ω U :=
      countable_union hZ hω hω₁ hω₂ A hfamE_cnt fun E' hE' => by
        obtain ⟨q, hq, rfl⟩ := (hfamE E').mp hE'
        exact ((mSep hZ).mp (hchE_mem q hq)).2.2.1
    have hU_sub : IsSubset E U ω₂ := fun r hr => by
      obtain ⟨E', hE', hr'⟩ := (mem_zUnion hZ).mp hr
      obtain ⟨q, hq, rfl⟩ := (hfamE E').mp hE'
      exact (mem_zPow hZ).mp ((mSep hZ).mp (hchE_mem q hq)).1 r hr'
    let Good (a r : ℕ) : Prop :=
      (a = r ∨ E a r) ∧ ∀ q, E q (zProd hZ ω ω) → Agree t0 (zApp hZ T q) a r
    have hdef_Good : DS E 2 (fun v => Good (v 0) (v 1)) :=
      (((DS.eq 0 1).or (DS.mem 0 1)).and
        ((DS.forall ((DT.mem (DT.var 0) (DT.const (zProd hZ ω ω))).imp
          (DS.comp4 hdef_Agree (DT.const t0)
            (DT.comp2 (dTApp hZ) (DT.const T) (DT.var 0))
            (DT.var 1) (DT.var 2)))).of_iff fun _ => by simp)).of_iff fun _ => Iff.rfl
    have hcov_U : ∀ a, E a S → ∃ r, E r U ∧ Good a r := by
      intro a ha
      have hat0 := hSsub a ha
      have ha2 := hSsub_2 a ha
      have h00 := ((mSep hZ).mp (hchE_mem (zOP hZ z0 z0) ((mProd hZ).mpr ⟨z0, z0, hz0, hz0, rfl⟩))).2
      obtain ⟨r0, hr0, har0, _⟩ := h00.2.2 a ha2 (Or.inr hat0) (Or.inr hat0)
      have hexU : ∃ r, E r ω₂ ∧ E r U ∧ (a = r ∨ E a r) :=
        ⟨r0, hU_sub r0 ((mem_zUnion hZ).mpr ⟨_, (hfamE _).mpr ⟨_, (mProd hZ).mpr ⟨z0, z0, hz0, hz0, rfl⟩, rfl⟩, hr0⟩),
         (mem_zUnion hZ).mpr ⟨_, (hfamE _).mpr ⟨_, (mProd hZ).mpr ⟨z0, z0, hz0, hz0, rfl⟩, rfl⟩, hr0⟩, har0⟩
      obtain ⟨r, _, ⟨hrU, har⟩, hminr⟩ := ord_min hZ hω₂.1.1 (P := fun r => E r U ∧ (a = r ∨ E a r))
        ((DT.mem (DT.var 0) (DT.const U)).and
          ((DT.eq (DT.const a) (DT.var 0)).or (DT.mem (DT.const a) (DT.var 0)))) hexU
      refine ⟨r, hrU, har, fun q hq => ?_⟩
      obtain ⟨i, j, hi, hj, rfl⟩ := (mProd hZ).mp hq
      have hchq := ((mSep hZ).mp (hchE_mem _ hq)).2
      have haT : a = zApp hZ T (zOP hZ i j) ∨ E a (zApp hZ T (zOP hZ i j)) := Or.inr (by
        rcases hT0 i j hi hj with h | h; · rwa [← h]
        · exact hω₂.1.1.2.1 _ (appM hZ hT hq) _ _ h hat0)
      obtain ⟨q', hq'E, haq', _, _, u, v, hu, hv, hag⟩ := hchq.2.2 a ha2 (Or.inr hat0) haT
      have hq'U : E q' U := (mem_zUnion hZ).mpr ⟨_, (hfamE _).mpr ⟨_, hq, rfl⟩, hq'E⟩
      have hrq' : r = q' ∨ E r q' := hminr q' (hU_sub q' hq'U) ⟨hq'U, haq'⟩
      refine ⟨u, v, hu, hv, fun z hz haz hzr => hag z hz haz ?_⟩
      rcases hzr with rfl | hzr'; · exact hrq'
      rcases hrq' with rfl | hrq''; · exact Or.inr hzr'
      exact Or.inr (hω₂.1.1.2.1 q' (hU_sub q' hq'U) r z hrq'' hzr')
    obtain ⟨r, _, hB0_ns⟩ := pickLarge hZ hω hω₁ hω₂ A hU_cnt hSsub_2 hS hdef_Good hcov_U
    let B0 := zSep hZ S (fun a => Good a r) (DS.comp2 hdef_Good (DT.var 0) (DT.const r))
    have hB0_sub_S : IsSubset E B0 S := fun a ha => ((mSep hZ).mp ha).1
    have hB0_sub_2 : IsSubset E B0 ω₂ := fun a ha => hSsub_2 a (hB0_sub_S a ha)
    have hB0_ne : ∃ a, E a ω₂ ∧ E a B0 := by
      by_contra h; push Not at h
      have hBe : B0 = zEmpty hZ := zExt hZ fun a =>
        ⟨fun ha => False.elim (h a (hB0_sub_2 a ha) ha), fun ha => False.elim (not_mem_zEmpty hZ a ha)⟩
      have hsm : Small (E := E) hZ ω ω₂ (zEmpty hZ) := countableSmall hZ hω hω₁ hω₂ (fun _ h => False.elim (not_mem_zEmpty hZ _ h)) ⟨zEmpty hZ, ⟨fun _ h => False.elim (not_mem_zEmpty hZ _ h),
        fun _ h => False.elim (not_mem_zEmpty hZ _ h)⟩, fun _ _ _ h => False.elim (not_mem_zEmpty hZ _ h)⟩
      exact hB0_ns (by change Small (E := E) hZ ω ω₂ B0; rw [hBe]; exact hsm)
    obtain ⟨a₀, _, ha₀, hmina₀⟩ := ord_min hZ hω₂.1.1 (P := fun a => E a B0)
      (DT.mem (DT.var 0) (DT.const B0)) hB0_ne
    let UVWits (q : ℕ) : ℕ :=
      zSep hZ (zProd hZ L L) (fun uv =>
        ∀ z, E z ω₂ → (a₀ = z ∨ E a₀ z) → (z = r ∨ E z r) →
          ∃ p, E p L ∧ word t0 z = zAppend hZ ω₁ A p (zFst hZ uv) ∧
            word (zApp hZ T q) z = zAppend hZ ω₁ A p (zSnd hZ uv)) (by
        have hp : DS E 2 (fun v => ∃ p, E p L ∧
            word t0 (v 0) = zAppend hZ ω₁ A p (zFst hZ (v 1)) ∧
            word (zApp hZ T q) (v 0) = zAppend hZ ω₁ A p (zSnd hZ (v 1))) :=
          ((DT.mem (DT.var 0) (DT.const L)).and
            ((DT.eq (DT.comp2 hdef_word (DT.const t0) (DT.var 1))
                         (DT.comp2 (defT_zAppend hZ ω₁ A) (DT.var 0)
                           (DT.comp1 (defT_zFst hZ) (DT.var 2)))).and
             (DT.eq (DT.comp2 hdef_word (DT.const (zApp hZ T q)) (DT.var 1))
                         (DT.comp2 (defT_zAppend hZ ω₁ A) (DT.var 0)
                           (DT.comp1 (defT_zSnd hZ) (DT.var 2)))))).exists.of_iff fun _ => by simp
        exact (DS.forall (((DT.mem (DT.var 0) (DT.const ω₂)).and
          (((DT.eq (DT.const a₀) (DT.var 0)).or (DT.mem (DT.const a₀) (DT.var 0))).and
           ((DT.eq (DT.var 0) (DT.const r)).or (DT.mem (DT.var 0) (DT.const r))))).imp hp)).of_iff
          fun _ => by simp [and_imp])
    have hdef_UVWits : DT E 1 (fun v => UVWits (v 0)) := by
      refine DT.of_mem_iff hZ ?_
      have hp : DS E 3 (fun v => ∃ p, E p L ∧
          word t0 (v 0) = zAppend hZ ω₁ A p (zFst hZ (v 1)) ∧
          word (zApp hZ T (v 2)) (v 0) = zAppend hZ ω₁ A p (zSnd hZ (v 1))) :=
        ((DT.mem (DT.var 0) (DT.const L)).and
          ((DT.eq (DT.comp2 hdef_word (DT.const t0) (DT.var 1))
                       (DT.comp2 (defT_zAppend hZ ω₁ A) (DT.var 0)
                         (DT.comp1 (defT_zFst hZ) (DT.var 2)))).and
           (DT.eq (DT.comp2 hdef_word (DT.comp2 (dTApp hZ) (DT.const T) (DT.var 3)) (DT.var 1))
                       (DT.comp2 (defT_zAppend hZ ω₁ A) (DT.var 0)
                         (DT.comp1 (defT_zSnd hZ) (DT.var 2)))))).exists.of_iff fun _ => by simp
      have hall : DS E 2 (fun v => ∀ z, E z ω₂ → (a₀ = z ∨ E a₀ z) → (z = r ∨ E z r) →
          ∃ p, E p L ∧ word t0 z = zAppend hZ ω₁ A p (zFst hZ (v 0)) ∧
            word (zApp hZ T (v 1)) z = zAppend hZ ω₁ A p (zSnd hZ (v 0))) :=
        (DS.forall (((DT.mem (DT.var 0) (DT.const ω₂)).and
          (((DT.eq (DT.const a₀) (DT.var 0)).or (DT.mem (DT.const a₀) (DT.var 0))).and
           ((DT.eq (DT.var 0) (DT.const r)).or (DT.mem (DT.var 0) (DT.const r))))).imp hp)).of_iff
          fun _ => by simp [and_imp]
      exact ((DT.mem (DT.var 0) (DT.const (zProd hZ L L))).and hall).of_iff fun _ => by
        simp [UVWits, mSep hZ]
    obtain ⟨uvF, _, _, huvF_mem⟩ := zChooseFam hZ (a := zProd hZ ω ω) (F := UVWits) hdef_UVWits fun q hq => by
      obtain ⟨u, v, hu, hv, hag⟩ := ((mSep hZ).mp ha₀).2.2 q hq
      exact ⟨zOP hZ u v, (mSep hZ).mpr ⟨(mProd hZ).mpr ⟨u, v, hu, hv, rfl⟩,
        fun z hz haz hzr => by simpa only [zFst_op hZ, zSnd_op hZ] using hag z hz haz hzr⟩⟩
    let uAt (q : ℕ) : ℕ := zFst hZ (zApp hZ uvF q)
    let vAt (q : ℕ) : ℕ := zSnd hZ (zApp hZ uvF q)
    have huv_L : ∀ q, E q (zProd hZ ω ω) → E (uAt q) L ∧ E (vAt q) L := fun q hq => by
      obtain ⟨u, v, hu, hv, heq⟩ := (mProd hZ).mp ((mSep hZ).mp (huvF_mem q hq)).1
      exact ⟨by simp [uAt, heq, zFst_op hZ, hu], by simp [vAt, heq, zSnd_op hZ, hv]⟩
    obtain ⟨n, hnω, hB_ns⟩ := pickLarge hZ hω hω₁ hω₂ A (zInj_refl hZ ω) hB0_sub_2 hB0_ns
      (P := fun a n => zFst hZ (word t0 a) = n)
      (DT.eq (DT.comp1 (defT_zFst hZ) (DT.comp2 hdef_word (DT.const t0) (DT.var 0)))
        (DT.var 1))
      (fun a ha => by
        obtain ⟨m, _, hm, _, heq⟩ := (mem_zLists hZ hω hω₁ hω₂).mp (hword_mem ht0 (hB0_sub_2 a ha))
        exact ⟨m, hm, by rw [heq, zFst_op hZ]⟩)
    let B := zSep hZ B0 (fun a => zFst hZ (word t0 a) = n)
      (DT.eq (DT.comp1 (defT_zFst hZ) (DT.comp2 hdef_word (DT.const t0) (DT.var 0)))
        (DT.const n))
    have hB_sub_B0 : IsSubset E B B0 := fun a ha => ((mSep hZ).mp ha).1
    have hB_sub_S : IsSubset E B S := fun a ha => hB0_sub_S a (hB_sub_B0 a ha)
    have hB_sub_2 : IsSubset E B ω₂ := fun a ha => hSsub_2 a (hB_sub_S a ha)
    have hB_ne : ∃ a, E a B := by
      by_contra h; push Not at h
      have hBe : B = zEmpty hZ := zExt hZ fun a =>
        ⟨fun ha => False.elim (h a ha), fun ha => False.elim (not_mem_zEmpty hZ a ha)⟩
      have hsm : Small (E := E) hZ ω ω₂ (zEmpty hZ) := countableSmall hZ hω hω₁ hω₂ (fun _ h => False.elim (not_mem_zEmpty hZ _ h)) ⟨zEmpty hZ, ⟨fun _ h => False.elim (not_mem_zEmpty hZ _ h),
        fun _ h => False.elim (not_mem_zEmpty hZ _ h)⟩, fun _ _ _ h => False.elim (not_mem_zEmpty hZ _ h)⟩
      exact hB_ns (by change Small (E := E) hZ ω ω₂ B; rw [hBe]; exact hsm)
    obtain ⟨a_wit, ha_wit⟩ := hB_ne
    let kOf (q : ℕ) : ℕ := zSub hZ A n (zFst hZ (uAt q))
    have hdef_kOf : DT E 1 (fun v => kOf (v 0)) :=
      DT.comp2 (defT_zSub hZ A) (DT.const n)
        (DT.comp1 (defT_zFst hZ) (DT.comp1 (defT_zFst hZ)
          (DT.comp2 (dTApp hZ) (DT.const uvF) (DT.var 0))))
    have hp_spec : ∀ a q, E a B → E q (zProd hZ ω ω) →
        ∃ p, E p L ∧ word t0 a = zAppend hZ ω₁ A p (uAt q) ∧
          word (zApp hZ T q) a = zAppend hZ ω₁ A p (vAt q) ∧ zFst hZ p = kOf q := by
      intro a q ha hq
      have haB0 := hB_sub_B0 a ha
      have ha_ge : a₀ = a ∨ E a₀ a := hmina₀ a (hB0_sub_2 a haB0) haB0
      have ha_le : a = r ∨ E a r := ((mSep hZ).mp haB0).2.1
      obtain ⟨p, hpL, h1, h2⟩ := ((mSep hZ).mp (huvF_mem q hq)).2 a (hB_sub_2 a ha) ha_ge ha_le
      have hlen : zFst hZ (word t0 a) = n := ((mSep hZ).mp ha).2
      have hsp := zAppend_spec hZ hω hω₁ hω₂ A hpL (huv_L q hq).1
      obtain ⟨np, _, hnp, _, hp_eq⟩ := (mem_zLists hZ hω hω₁ hω₂).mp hpL
      obtain ⟨nu, _, hnu, _, hu_eq⟩ := (mem_zLists hZ hω hω₁ hω₂).mp (huv_L q hq).1
      have hadd : zAdd hZ A (zFst hZ p) (zFst hZ (uAt q)) = n := by rw [← hsp.2.1, ← h1, hlen]
      have hcomm : ∀ x y, E x ω → E y ω → zAdd hZ A x y = zAdd hZ A y x := by
        have h0l : ∀ y, E y ω → zAdd hZ A z0 y = y := by
          refine omega_ind hZ hω (P := fun y => zAdd hZ A z0 y = y)
            (DT.eq (DT.comp2 (defT_zAdd hZ A) (DT.const z0) (DT.var 0)) (DT.var 0))
            (A.add_zero z0 hz0) (fun k hk ih => by
              change zApp hZ (zApp hZ A.addFn (zSucc hZ k)) z0 = zSucc hZ k
              rw [A.add_succ z0 k hz0 hk]; exact congrArg (zSucc hZ) ih)
        have hsucc_l : ∀ x y, E x ω → E y ω → zAdd hZ A (zSucc hZ x) y = zSucc hZ (zAdd hZ A x y) := fun x y hx hy =>
          omega_ind hZ hω (P := fun y => zAdd hZ A (zSucc hZ x) y = zSucc hZ (zAdd hZ A x y))
            (DT.eq (DT.comp2 (defT_zAdd hZ A) (DT.const (zSucc hZ x)) (DT.var 0))
              (DT.comp1 (defT_zSucc hZ) (DT.comp2 (defT_zAdd hZ A) (DT.const x) (DT.var 0))))
            (by unfold zAdd; rw [A.add_zero _ (zSucc_mem_omega hZ hω hx), A.add_zero x hx])
            (fun k hk ih => by
              change zApp hZ (zApp hZ A.addFn (zSucc hZ k)) (zSucc hZ x) =
                zSucc hZ (zApp hZ (zApp hZ A.addFn (zSucc hZ k)) x)
              rw [A.add_succ _ k (zSucc_mem_omega hZ hω hx) hk, A.add_succ x k hx hk]
              exact congrArg (zSucc hZ) ih) y hy
        intro x y hx hy
        exact omega_ind hZ hω (P := fun y => zAdd hZ A x y = zAdd hZ A y x)
          (DT.eq (DT.comp2 (defT_zAdd hZ A) (DT.const x) (DT.var 0))
            (DT.comp2 (defT_zAdd hZ A) (DT.var 0) (DT.const x)))
          (by unfold zAdd; rw [A.add_zero x hx]; exact (h0l x hx).symm)
          (fun k hk ih => by
            change zApp hZ (zApp hZ A.addFn (zSucc hZ k)) x = zAdd hZ A (zSucc hZ k) x
            rw [A.add_succ x k hx hk, hsucc_l k x hk hx]; exact congrArg (zSucc hZ) ih) y hy
      have hfp : zFst hZ p = np := by rw [hp_eq, zFst_op hZ]
      have hfu : zFst hZ (uAt q) = nu := by rw [hu_eq, zFst_op hZ]
      have hadd' : zAdd hZ A (zFst hZ (uAt q)) (zFst hZ p) = n := by
        rw [hfu, hfp, hcomm nu np hnu hnp, ← hfp, ← hfu, hadd]
      refine ⟨p, hpL, h1, h2, ?_⟩
      dsimp only [kOf]; rw [← hadd', zSub_eq_of_add hZ hω hω₁ hω₂ A (hfu.symm ▸ hnu) (hfp.symm ▸ hnp)]
    have hkOf_ω : ∀ q, E q (zProd hZ ω ω) → E (kOf q) ω := fun q hq => by
      obtain ⟨p, hpL, _, _, hpk⟩ := hp_spec a_wit q ha_wit hq
      obtain ⟨np, _, hnp, _, hp_eq⟩ := (mem_zLists hZ hω hω₁ hω₂).mp hpL
      rw [← hpk, hp_eq, zFst_op hZ]; exact hnp
    have hex_l : ∃ l, E l ω ∧ ∃ q, E q (zProd hZ ω ω) ∧ kOf q = l :=
      ⟨kOf (zOP hZ z0 z0), hkOf_ω _ ((mProd hZ).mpr ⟨z0, z0, hz0, hz0, rfl⟩),
       zOP hZ z0 z0, (mProd hZ).mpr ⟨z0, z0, hz0, hz0, rfl⟩, rfl⟩
    obtain ⟨l, hlω, ⟨q₀, hq₀, hq₀_eq⟩, hmin_l⟩ := ord_min hZ hω.1
      (P := fun l => ∃ q, E q (zProd hZ ω ω) ∧ kOf q = l)
      (((DT.mem (DT.var 0) (DT.const (zProd hZ ω ω))).and
        (DT.eq (DT.comp1 hdef_kOf (DT.var 0)) (DT.var 1))).exists.of_iff fun _ => by simp) hex_l
    have hdef_zTake : DT E 2 (fun v => zTake hZ (v 0) (v 1)) :=
      DT.comp2 (dTOP hZ) (DT.var 1)
        (DT.comp2 (defT_zRestrict hZ) (DT.comp1 (defT_zSnd hZ) (DT.var 0)) (DT.var 1))
    obtain ⟨Pfun, hPfun, hPapp⟩ := zMkFun hZ (a := B) (b := L) (t := fun a => zTake hZ (word t0 a) l)
      (DT.comp2 hdef_zTake (DT.comp2 hdef_word (DT.const t0) (DT.var 0)) (DT.const l))
      (fun a ha => by
        obtain ⟨q, hqL, hx', _, hql⟩ := hp_spec a q₀ ha hq₀
        have hlen := ((mSep hZ).mp ha).2
        have hsp := zAppend_spec hZ hω hω₁ hω₂ A hqL (huv_L q₀ hq₀).1
        obtain ⟨nu, _, hnu, _, hu_eq⟩ := (mem_zLists hZ hω hω₁ hω₂).mp (huv_L q₀ hq₀).1
        have hle : l = zFst hZ (word t0 a) ∨ E l (zFst hZ (word t0 a)) := by
          rw [hx', hsp.2.1, hql, hq₀_eq, hu_eq, zFst_op hZ]; exact zAdd_le_left hZ hω A hlω hnu
        exact (zTake_spec hZ hω hω₁ hω₂ (hword_mem ht0 (hB_sub_2 a ha)) hle).1)
    obtain ⟨Rfun, hRfun, hRapp⟩ := zMkFun hZ (a := zProd hZ ω ω) (b := L)
      (t := fun q => zAppend hZ ω₁ A (zTake hZ (uAt q₀) (zSub hZ A (kOf q) l)) (vAt q))
      (DT.comp2 (defT_zAppend hZ ω₁ A)
        (DT.comp2 hdef_zTake (DT.const (uAt q₀))
          (DT.comp2 (defT_zSub hZ A) hdef_kOf (DT.const l)))
        (DT.comp1 (defT_zSnd hZ) (DT.comp2 (dTApp hZ) (DT.const uvF) (DT.var 0))))
      (fun q hq => by
        obtain ⟨p, hpL, hx, hy, hpk⟩ := hp_spec a_wit q ha_wit hq
        obtain ⟨q', hq'L, hx', _, hql⟩ := hp_spec a_wit q₀ ha_wit hq₀
        have hlk : l = kOf q ∨ E l (kOf q) := hmin_l (kOf q) (hkOf_ω q hq) ⟨q, hq, rfl⟩
        have hd_spec := zSub_spec hZ hω hω₁ hω₂ A hlω (hkOf_ω q hq) hlk
        have hsp_q := zAppend_spec hZ hω hω₁ hω₂ A hq'L (huv_L q₀ hq₀).1
        have hsp_p := zAppend_spec hZ hω hω₁ hω₂ A hpL (huv_L q hq).1
        obtain ⟨nu, _, hnu, _, hu_eq⟩ := (mem_zLists hZ hω hω₁ hω₂).mp (huv_L q hq).1
        obtain ⟨nu0, _, hnu0, _, hu0_eq⟩ := (mem_zLists hZ hω hω₁ hω₂).mp (huv_L q₀ hq₀).1
        have hd_le_u0 : zSub hZ A (kOf q) l = zFst hZ (uAt q₀) ∨
            E (zSub hZ A (kOf q) l) (zFst hZ (uAt q₀)) := by
          have hkx : kOf q = zFst hZ (word t0 a_wit) ∨ E (kOf q) (zFst hZ (word t0 a_wit)) := by
            rw [hx, hsp_p.2.1, hpk, hu_eq, zFst_op hZ]; exact zAdd_le_left hZ hω A (hkOf_ω q hq) hnu
          have hxu : zFst hZ (word t0 a_wit) = zAdd hZ A l (zFst hZ (uAt q₀)) := by
            rw [hx', hsp_q.2.1, hql, hq₀_eq]
          rcases hω.1.2.2 _ (zFst hZ (uAt q₀)) hd_spec.1 (hu0_eq ▸ by rw [zFst_op hZ]; exact hnu0) with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exfalso
            have hgt := zAdd_lt_right hZ hω A hlω hd_spec.1 h
            rw [hd_spec.2, ← hxu] at hgt
            rcases hkx with heq | hlt
            · exact zIrrefl hZ _ (heq ▸ hgt)
            · exact zAsymm hZ hlt hgt
        exact (zAppend_spec hZ hω hω₁ hω₂ A
          (zTake_spec hZ hω hω₁ hω₂ (huv_L q₀ hq₀).1 hd_le_u0).1 (huv_L q hq).2).1)
    refine ⟨B, hB_sub_S, hB_ns, Pfun, Rfun, hPfun, hRfun, fun a i j ha hi hj => ?_⟩
    have hq : E (zOP hZ i j) (zProd hZ ω ω) := (mProd hZ).mpr ⟨i, j, hi, hj, rfl⟩
    rw [hPapp a ha, hRapp _ hq]
    obtain ⟨p, hpL, hx, hy, hpk⟩ := hp_spec a (zOP hZ i j) ha hq
    obtain ⟨q', hq'L, hx', _, hql⟩ := hp_spec a q₀ ha hq₀
    exact list_glue hZ hω hω₁ hω₂ A
      (hword_mem ht0 (hB_sub_2 a ha)) (hword_mem (appM hZ hT hq) (hB_sub_2 a ha))
      hpL hq'L (huv_L _ hq).1 (huv_L _ hq).2 (huv_L q₀ hq₀).1
      hx hy hx' hpk (hql.trans hq₀_eq) (hmin_l (kOf (zOP hZ i j)) (hkOf_ω _ hq) ⟨_, hq, rfl⟩)
end Layer6B
section Layer7A
variable {E : Membership} (hZ : ModelsZFC E)
variable {ω ω₁ ω₂ : ℕ} (hω : IsOmega E ω) (hω₁ : IsNextCardinal E ω ω₁)
  (hω₂ : IsNextCardinal E ω₁ ω₂)
include hZ hω
omit hZ hω in
def IsFinite (ω s : ℕ) : Prop :=
  ∃ n, E n ω ∧ HasBijection E n s
omit hω in
lemma def_IsFinite : DS E 1 (fun v => IsFinite (E := E) ω (v 0)) :=
  ((DT.mem (DT.var 0) (DT.const ω)).and
    (DS.comp2 (def_HasBijection (E := E)) (DT.var 0) (DT.var 1))).exists.of_iff fun _ => by simp [IsFinite]
omit hω in
noncomputable def finsetOf (ω A : ℕ) : ℕ :=
  zSep hZ (zPow hZ A) (fun s => IsFinite (E := E) ω s) (def_IsFinite (E := E) hZ (ω := ω))
omit hω in
lemma mem_finsetOf {A s : ℕ} :
    E s (finsetOf hZ ω A) ↔ IsSubset E s A ∧ IsFinite (E := E) ω s := by
  rw [finsetOf, mSep hZ, mem_zPow hZ]
omit hω in
lemma mk_zBij {a b f : ℕ} (hf : IsFunction E f a b)
    (hinj : ∀ x₁ x₂ y, E x₁ a → E x₂ a → GraphValue E f x₁ y → GraphValue E f x₂ y → x₁ = x₂)
    (hsurj : ∀ y, E y b → ∃ x, E x a ∧ GraphValue E f x y) : HasBijection E a b :=
  ⟨f, hf, fun y hy => by
    obtain ⟨x, hx, hgv⟩ := hsurj y hy
    exact ⟨x, ⟨hx, hgv⟩, fun x' ⟨hx', hgv'⟩ => hinj x' x y hx' hx hgv' hgv⟩⟩
omit hω in
lemma zBij_inj {a b f : ℕ} (hf : IsFunction E f a b)
    (huniq : ∀ y, E y b → ∃! x, E x a ∧ GraphValue E f x y) :
    IsInjection (E := E) f a b :=
  ⟨hf, fun x₁ x₂ y hx₁ hx₂ h1 h2 => by
    have hy : E y b := (zApp_eq hZ hf hx₁ h1) ▸ appM hZ hf hx₁
    exact (huniq y hy).unique ⟨hx₁, h1⟩ ⟨hx₂, h2⟩⟩
omit hω in
lemma zFin_erase {k s f : ℕ} (hf : IsFunction E f (zSucc hZ k) s)
    (huniq : ∀ y, E y s → ∃! i, E i (zSucc hZ k) ∧ GraphValue E f i y) :
    HasBijection E k (zDiff hZ s (zSing hZ (zApp hZ f k))) := by
  let x := zApp hZ f k
  let s' := zDiff hZ s (zSing hZ x)
  have hfinj := zBij_inj hZ hf huniq
  obtain ⟨g, hg, happ⟩ := zMkFun hZ (a := k) (b := s') (t := fun i => zApp hZ f i)
    (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0))
    (fun i hi => (mem_zDiff hZ).mpr ⟨appM hZ hf ((mSucc hZ).mpr (Or.inl hi)), fun hix => by
      rw [mem_zSing hZ] at hix
      have heq := ((injApp hZ).mp hfinj).2 i k ((mSucc hZ).mpr (Or.inl hi))
        ((mSucc hZ).mpr (Or.inr rfl)) hix
      exact zIrrefl hZ _ (heq ▸ hi)⟩)
  refine mk_zBij hZ hg ((injApp hZ).mpr ⟨hg, fun i₁ i₂ h1 h2 heq => by
    rw [happ i₁ h1, happ i₂ h2] at heq
    exact ((injApp hZ).mp hfinj).2 i₁ i₂ ((mSucc hZ).mpr (Or.inl h1))
      ((mSucc hZ).mpr (Or.inl h2)) heq⟩).2 fun y hy => ?_
  obtain ⟨hys, hyx⟩ := (mem_zDiff hZ).mp hy
  obtain ⟨i, hik, hgv⟩ := (huniq y hys).exists
  rcases (mSucc hZ).mp hik with hi | rfl
  · refine ⟨i, hi, ?_⟩; rw [← zApp_eq hZ hf hik hgv, ← happ i hi]; exact graphValue_zApp hZ hg hi
  · rw [← zApp_eq hZ hf hik hgv] at hyx; exact False.elim (hyx ((mem_zSing hZ).mpr rfl))
omit hω in
def InFinSucc (ω p y : ℕ) : Prop := E p (finsetOf hZ ω (zSucc hZ y))
omit hω in
lemma def_InFinSucc : DS E 2 (fun v => InFinSucc hZ ω (v 0) (v 1)) :=
  ((DS.comp2 def_IsSubset (DT.var 0) (DT.comp1 (defT_zSucc hZ) (DT.var 1))).and
    (DS.comp1 (def_IsFinite (E := E) hZ (ω := ω)) (DT.var 0))).of_iff fun _ => by simp [InFinSucc, mem_finsetOf hZ]
lemma zFin_empty : HasBijection E (zEmpty hZ) (zEmpty hZ) :=
  zBij_refl hZ (zEmpty hZ)
lemma zFin_insert {n s x : ℕ} (hn : E n ω) (hs : HasBijection E n s) (hx : ¬ E x s) :
    HasBijection E (zSucc hZ n) (zBUnion hZ s (zSing hZ x)) := by
  obtain ⟨f, hf, huniq⟩ := hs
  have hfinj := (zBij_inj hZ hf huniq).2
  have hfsurj : ∀ y, E y s → ∃ k, E k n ∧ GraphValue E f k y := fun y hy => (huniq y hy).exists
  let g := zBUnion hZ f (zSing hZ (zOP hZ n x))
  have hfun : IsFunction E g (zSucc hZ n) (zBUnion hZ s (zSing hZ x)) := by
    refine ⟨fun p hp => ?_, fun k hk => ?_⟩
    · rcases (mem_zBUnion hZ).mp hp with h1 | h2
      · obtain ⟨k, y, hk, hy, hop⟩ := hf.1 p h1
        exact ⟨k, y, (mSucc hZ).mpr (Or.inl hk), (mem_zBUnion hZ).mpr (Or.inl hy), hop⟩
      · rw [mem_zSing hZ] at h2; subst h2
        exact ⟨n, x, (mSucc hZ).mpr (Or.inr rfl), (mem_zBUnion hZ).mpr (Or.inr ((mem_zSing hZ).mpr rfl)), isOPair_zOPair hZ n x⟩
    · rcases (mSucc hZ).mp hk with hkn | rfl
      · obtain ⟨y, ⟨hy, hgv⟩, hu⟩ := hf.2 k hkn
        refine ⟨y, ⟨(mem_zBUnion hZ).mpr (Or.inl hy),
          (gvIff hZ).mpr ((mem_zBUnion hZ).mpr (Or.inl ((gvIff hZ).mp hgv)))⟩, ?_⟩
        rintro y' ⟨_, hgv'⟩
        rcases (mem_zBUnion hZ).mp ((gvIff hZ).mp hgv') with h1 | h2
        · exact hu y' ⟨(hf.1 _ h1).choose_spec.choose_spec.2.1 |> fun _ => by
            obtain ⟨_, y'', _, hy'', hop⟩ := hf.1 _ h1
            obtain ⟨_, rfl⟩ := opInj hZ (zOPair_unique hZ hop); exact hy'', (gvIff hZ).mpr h1⟩
        · rw [mem_zSing hZ] at h2; exact False.elim (zIrrefl hZ _ ((opInj hZ h2).1 ▸ hkn))
      · refine ⟨x, ⟨(mem_zBUnion hZ).mpr (Or.inr ((mem_zSing hZ).mpr rfl)),
          (gvIff hZ).mpr ((mem_zBUnion hZ).mpr (Or.inr ((mem_zSing hZ).mpr rfl)))⟩, ?_⟩
        rintro y' ⟨_, hgv'⟩
        rcases (mem_zBUnion hZ).mp ((gvIff hZ).mp hgv') with h1 | h2
        · obtain ⟨k', _, hk'n, _, hop⟩ := hf.1 _ h1
          obtain ⟨rfl, _⟩ := opInj hZ (zOPair_unique hZ hop)
          exact False.elim (zIrrefl hZ _ hk'n)
        · rw [mem_zSing hZ] at h2; exact (opInj hZ h2).2
  refine mk_zBij hZ hfun (fun k₁ k₂ y hk₁ hk₂ h1 h2 => ?_) (fun y hy => ?_)
  · rcases (mem_zBUnion hZ).mp ((gvIff hZ).mp h1) with h1' | h1' <;>
    rcases (mem_zBUnion hZ).mp ((gvIff hZ).mp h2) with h2' | h2'
    · obtain ⟨k₁', _, hk₁'n, _, hop1⟩ := hf.1 _ h1'; obtain ⟨he1, _⟩ := opInj hZ (zOPair_unique hZ hop1); subst he1
      obtain ⟨k₂', _, hk₂'n, _, hop2⟩ := hf.1 _ h2'; obtain ⟨he2, _⟩ := opInj hZ (zOPair_unique hZ hop2); subst he2
      exact hfinj _ _ y hk₁'n hk₂'n ((gvIff hZ).mpr h1') ((gvIff hZ).mpr h2')
    · rw [mem_zSing hZ] at h2'; obtain ⟨_, rfl⟩ := opInj hZ h2'
      obtain ⟨_, y', _, hy', hop1⟩ := hf.1 _ h1'; obtain ⟨_, rfl⟩ := opInj hZ (zOPair_unique hZ hop1)
      exact False.elim (hx hy')
    · rw [mem_zSing hZ] at h1'; obtain ⟨_, rfl⟩ := opInj hZ h1'
      obtain ⟨_, y', _, hy', hop2⟩ := hf.1 _ h2'; obtain ⟨_, rfl⟩ := opInj hZ (zOPair_unique hZ hop2)
      exact False.elim (hx hy')
    · rw [mem_zSing hZ] at h1' h2'
      exact (opInj hZ h1').1.trans (opInj hZ h2').1.symm
  · rcases (mem_zBUnion hZ).mp hy with hys | hyx
    · obtain ⟨k, hkn, hgv⟩ := hfsurj y hys
      exact ⟨k, (mSucc hZ).mpr (Or.inl hkn),
        (gvIff hZ).mpr ((mem_zBUnion hZ).mpr (Or.inl ((gvIff hZ).mp hgv)))⟩
    · rw [mem_zSing hZ] at hyx; subst hyx
      exact ⟨n, (mSucc hZ).mpr (Or.inr rfl),
        (gvIff hZ).mpr ((mem_zBUnion hZ).mpr (Or.inr ((mem_zSing hZ).mpr rfl)))⟩
/-- Finite pigeonhole principle inside `E`: no injection `n ↪ m` for `m < n < ω`. -/
lemma zFin_pigeonhole : ∀ n, E n ω → ∀ m, E m ω → E m n → ¬ HasInjection (E := E) n m := by
  have hP : DS E 1 (fun v => ∀ m, E m ω → E m (v 0) → ¬ HasInjection (E := E) (v 0) m) := by
    have hhi : DS E 2 (fun v => HasInjection (E := E) (v 0) (v 1)) :=
      (DS.comp3 (def_IsInjection (E := E) hZ) (DT.var 0) (DT.var 1) (DT.var 2)).exists.of_iff
        fun _ => by simp [HasInjection]
    exact (DS.forall (((DT.mem (DT.var 0) (DT.const ω)).and (DS.mem 0 1)).imp
      (DS.comp2 hhi (DT.var 1) (DT.var 0)).not)).of_iff fun _ => by simp [and_imp]
  refine omega_ind hZ hω (P := fun n => ∀ m, E m ω → E m n → ¬ HasInjection (E := E) n m) hP
    (fun m _ hm0 => False.elim (not_mem_zEmpty hZ m hm0)) (fun k hk ih m hm hmk ⟨f, hf⟩ => ?_)
  rcases omega_zero_or_succ hZ hω hm with rfl | ⟨j, hjω, rfl⟩
  · exact not_mem_zEmpty hZ _ (appM hZ hf.1 ((mSucc hZ).mpr (Or.inr rfl)))
  have hjk : E j k := by
    rcases (mSucc hZ).mp hmk with h | h
    · exact hω.1.2.1 k hk (zSucc hZ j) j h ((mSucc hZ).mpr (Or.inr rfl))
    · rw [← h]; exact (mSucc hZ).mpr (Or.inr rfl)
  let y₀ := zApp hZ f k
  have hy₀ : E y₀ (zSucc hZ j) := appM hZ hf.1 ((mSucc hZ).mpr (Or.inr rfl))
  obtain ⟨g, hg, hgapp⟩ := zMkFun hZ (a := k) (b := j)
    (t := fun i => if zApp hZ f i = j then y₀ else zApp hZ f i)
    (DT.ite (DT.eq (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0)) (DT.const j))
      (DT.const y₀) (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0)))
    (fun i hi => by
      have hik : E i (zSucc hZ k) := (mSucc hZ).mpr (Or.inl hi)
      by_cases hfj : zApp hZ f i = j
      · rw [if_pos hfj]
        rcases (mSucc hZ).mp hy₀ with h | h
        · exact h
        · have heq := ((injApp hZ).mp hf).2 i k hik ((mSucc hZ).mpr (Or.inr rfl)) (hfj.trans h.symm)
          exact False.elim (zIrrefl hZ _ (heq ▸ hi))
      · rw [if_neg hfj]
        rcases (mSucc hZ).mp (appM hZ hf.1 hik) with h | h
        · exact h
        · exact False.elim (hfj h))
  refine ih j hjω hjk ⟨g, (injApp hZ).mpr ⟨hg, fun i₁ i₂ h1 h2 heq => ?_⟩⟩
  rw [hgapp i₁ h1, hgapp i₂ h2] at heq
  have h1' : E i₁ (zSucc hZ k) := (mSucc hZ).mpr (Or.inl h1)
  have h2' : E i₂ (zSucc hZ k) := (mSucc hZ).mpr (Or.inl h2)
  by_cases c1 : zApp hZ f i₁ = j <;> by_cases c2 : zApp hZ f i₂ = j
  · exact ((injApp hZ).mp hf).2 i₁ i₂ h1' h2' (c1.trans c2.symm)
  · rw [if_pos c1, if_neg c2] at heq
    have hk2 := ((injApp hZ).mp hf).2 k i₂ ((mSucc hZ).mpr (Or.inr rfl)) h2' heq
    exact False.elim (zIrrefl hZ _ (hk2 ▸ h2))
  · rw [if_neg c1, if_pos c2] at heq
    have h1k := ((injApp hZ).mp hf).2 i₁ k h1' ((mSucc hZ).mpr (Or.inr rfl)) heq
    exact False.elim (zIrrefl hZ _ (h1k ▸ h1))
  · rw [if_neg c1, if_neg c2] at heq
    exact ((injApp hZ).mp hf).2 i₁ i₂ h1' h2' heq
lemma zFin_card_unique {n₁ n₂ s : ℕ} (h1 : E n₁ ω) (h2 : E n₂ ω)
    (b1 : HasBijection E n₁ s) (b2 : HasBijection E n₂ s) : n₁ = n₂ := by
  rcases hω.1.2.2 n₁ n₂ h1 h2 with rfl | h12 | h21
  · rfl
  · exact False.elim (zFin_pigeonhole hZ hω n₂ h2 n₁ h1 h12 (zInj_of_bij hZ (zBij_trans hZ b2 (zBij_symm hZ b1))))
  · exact False.elim (zFin_pigeonhole hZ hω n₁ h1 n₂ h2 h21 (zInj_of_bij hZ (zBij_trans hZ b1 (zBij_symm hZ b2))))
lemma zFin_subset {n s t : ℕ} (hn : E n ω) (hs : HasBijection E n s) (ht : IsSubset E t s) :
    ∃ m, E m ω ∧ (m = n ∨ E m n) ∧ HasBijection E m t := by
  have hP : DS E 1 (fun v => ∀ s t, HasBijection E (v 0) s → IsSubset E t s →
      ∃ m, E m ω ∧ (m = v 0 ∨ E m (v 0)) ∧ HasBijection E m t) := by
    have hm : DS E 3 (fun v => ∃ m, E m ω ∧ (m = v 2 ∨ E m (v 2)) ∧ HasBijection E m (v 0)) :=
      ((DT.mem (DT.var 0) (DT.const ω)).and
        (((DS.eq 0 3).or (DS.mem 0 3)).and
         (DS.comp2 (def_HasBijection (E := E)) (DT.var 0) (DT.var 1)))).exists.of_iff fun _ => by simp
    exact (((DS.comp2 (def_HasBijection (E := E)) (DT.var 2) (DT.var 1)).and
      (DS.comp2 def_IsSubset (DT.var 0) (DT.var 1))).imp hm).forall.forall.of_iff
      fun _ => by simp [and_imp]
  refine omega_ind hZ hω (P := fun n => ∀ s t, HasBijection E n s → IsSubset E t s →
      ∃ m, E m ω ∧ (m = n ∨ E m n) ∧ HasBijection E m t) hP
    (fun s t ⟨f, _, huniq⟩ hts => ?_) (fun k hk ih s t ⟨f, hf, huniq⟩ hts => ?_) n hn s t hs ht
  · refine ⟨zEmpty hZ, zEmpty_mem_omega hZ hω, Or.inl rfl, ?_⟩
    have hte : t = zEmpty hZ := zExt hZ fun x => ⟨fun hx => by
      obtain ⟨k, hk0, _⟩ := (huniq x (hts x hx)).exists; exact False.elim (not_mem_zEmpty hZ k hk0),
      fun hx => False.elim (not_mem_zEmpty hZ x hx)⟩
    rw [hte]; exact zFin_empty hZ hω
  · let x := zApp hZ f k
    have hx : E x s := appM hZ hf ((mSucc hZ).mpr (Or.inr rfl))
    let s' := zDiff hZ s (zSing hZ x)
    have hbij' : HasBijection E k s' := zFin_erase hZ hf huniq
    let t' := zInter hZ t s'
    obtain ⟨m', hm'ω, hm'k, hbm'⟩ := ih s' t' hbij' (fun z hz => ((mem_zInter hZ).mp hz).2)
    by_cases hxt : E x t
    · have hteq : t = zBUnion hZ t' (zSing hZ x) := zExt hZ fun z => by
        rw [mem_zBUnion hZ, mem_zInter hZ, mem_zDiff hZ, mem_zSing hZ]
        constructor
        · intro hzt; by_cases hzx : z = x; exact Or.inr hzx; exact Or.inl ⟨hzt, hts z hzt, hzx⟩
        · rintro (⟨hzt, _⟩ | rfl); exact hzt; exact hxt
      have hnt' : ¬ E x t' := fun h => ((mem_zDiff hZ).mp ((mem_zInter hZ).mp h).2).2 ((mem_zSing hZ).mpr rfl)
      have hle : zSucc hZ m' = zSucc hZ k ∨ E (zSucc hZ m') (zSucc hZ k) := by
        rcases hm'k with rfl | hlt; · exact Or.inl rfl
        · rcases hω.1.2.2 (zSucc hZ m') (zSucc hZ k) (zSucc_mem_omega hZ hω hm'ω) (zSucc_mem_omega hZ hω hk) with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · rcases (mSucc hZ).mp h with h' | h'
            · exact False.elim (zAsymm hZ hlt (hω.1.2.1 _ hm'ω _ _ h' ((mSucc hZ).mpr (Or.inr rfl))))
            · have hkm : E k m' := by rw [← h']; exact (mSucc hZ).mpr (Or.inr rfl)
              exact False.elim (zAsymm hZ hkm hlt)
      exact ⟨zSucc hZ m', zSucc_mem_omega hZ hω hm'ω, hle, hteq ▸ zFin_insert hZ hω hm'ω hbm' hnt'⟩
    · have hteq : t = t' := zExt hZ fun z => by
        rw [mem_zInter hZ, mem_zDiff hZ, mem_zSing hZ]
        exact ⟨fun hzt => ⟨hzt, hts z hzt, fun hzx => hxt (hzx ▸ hzt)⟩, fun h => h.1⟩
      have hlt : E m' (zSucc hZ k) := by
        rcases hm'k with rfl | h; exact (mSucc hZ).mpr (Or.inr rfl); exact (mSucc hZ).mpr (Or.inl h)
      exact ⟨m', hm'ω, Or.inr hlt, hteq ▸ hbm'⟩
lemma zFin_eq_of_subset_card {n s t : ℕ} (hn : E n ω)
    (hs : HasBijection E n s) (ht : HasBijection E n t) (hsub : IsSubset E s t) : s = t := by
  refine zExt hZ fun x => ⟨hsub x, fun hxt => ?_⟩
  by_contra hxs
  have hbi := zFin_insert hZ hω hn hs hxs
  have hsub' : IsSubset E (zBUnion hZ s (zSing hZ x)) t := fun z hz => by
    rcases (mem_zBUnion hZ).mp hz with h | h; exact hsub z h; rw [mem_zSing hZ] at h; exact h ▸ hxt
  exact zFin_pigeonhole hZ hω (zSucc hZ n) (zSucc_mem_omega hZ hω hn) n hn ((mSucc hZ).mpr (Or.inr rfl))
    (zInj_comp hZ (zInj_comp hZ (zInj_of_bij hZ hbi) (zInj_of_subset hZ hsub')) (zInj_of_bij hZ (zBij_symm hZ ht)))
lemma zFin_bunion {s t : ℕ} (hs : IsFinite (E := E) ω s) (ht : IsFinite (E := E) ω t) :
    IsFinite (E := E) ω (zBUnion hZ s t) := by
  obtain ⟨nt, hnt, hbt⟩ := ht
  have hP : DS E 1 (fun v => ∀ t, HasBijection E (v 0) t → IsFinite (E := E) ω (zBUnion hZ s t)) :=
    (DS.forall ((DS.comp2 (def_HasBijection (E := E)) (DT.var 1) (DT.var 0)).imp
      (DS.comp1 (def_IsFinite (E := E) hZ (ω := ω))
        (DT.comp2 (defT_zBUnion hZ) (DT.const s) (DT.var 0))))).of_iff fun _ => by simp
  refine omega_ind hZ hω (P := fun n => ∀ t, HasBijection E n t → IsFinite (E := E) ω (zBUnion hZ s t)) hP
    (fun t ⟨_, _, huniq⟩ => ?_) (fun k hk ih t ⟨f, hf, huniq⟩ => ?_) nt hnt t hbt
  · have hte : zBUnion hZ s t = s := zExt hZ fun z => by
      rw [mem_zBUnion hZ]; exact ⟨fun h => h.elim id fun hzt => by
        obtain ⟨k, hk0, _⟩ := (huniq z hzt).exists; exact False.elim (not_mem_zEmpty hZ k hk0), Or.inl⟩
    rw [hte]; exact hs
  · let x := zApp hZ f k
    let t' := zDiff hZ t (zSing hZ x)
    have hbij' : HasBijection E k t' := zFin_erase hZ hf huniq
    obtain ⟨m, hm, hbm⟩ := ih t' hbij'
    have hu : zBUnion hZ s t = zBUnion hZ (zBUnion hZ s t') (zSing hZ x) := zExt hZ fun z => by
      simp only [mem_zBUnion hZ, mem_zSing hZ]
      constructor
      · rintro (hzs | hzt)
        · exact Or.inl (Or.inl hzs)
        · by_cases hzx : z = x
          · exact Or.inr hzx
          · exact Or.inl (Or.inr ((mem_zDiff hZ).mpr ⟨hzt, fun h => hzx ((mem_zSing hZ).mp h)⟩))
      · rintro ((hzs | hzt) | rfl)
        · exact Or.inl hzs
        · exact Or.inr ((mem_zDiff hZ).mp hzt).1
        · exact Or.inr (appM hZ hf ((mSucc hZ).mpr (Or.inr rfl)))
    rw [hu]
    by_cases hxin : E x (zBUnion hZ s t')
    · have heq : zBUnion hZ (zBUnion hZ s t') (zSing hZ x) = zBUnion hZ s t' := zExt hZ fun z => by
        rw [mem_zBUnion hZ, mem_zSing hZ]; exact ⟨fun h => h.elim id fun heq => heq ▸ hxin, Or.inl⟩
      rw [heq]; exact ⟨m, hm, hbm⟩
    · exact ⟨zSucc hZ m, zSucc_mem_omega hZ hω hm, zFin_insert hZ hω hm hbm hxin⟩
lemma zFin_image {s : ℕ} (hs : IsFinite (E := E) ω s) {t : ℕ → ℕ} (ht : DT E 1 (fun v => t (v 0))) :
    ∃ img, (∀ y, E y img ↔ ∃ x, E x s ∧ y = t x) ∧ IsFinite (E := E) ω img := by
  obtain ⟨img, himg⟩ := zImage hZ (a := s) ht
  obtain ⟨n, hn, ⟨f, hf, huniq⟩⟩ := hs
  refine ⟨img, himg, ?_⟩
  let hdef_ex (k g : ℕ) : DS E 1 (fun v => ∃ i, E i k ∧ v 0 = t (zApp hZ g i)) :=
    ((DT.mem (DT.var 0) (DT.const k)).and
      (DT.eq (DT.var 1) (DT.comp1 ht (DT.comp2 (dTApp hZ) (DT.const g) (DT.var 0))))).exists.of_iff
      fun _ => by simp
  have hP : DS E 1 (fun v => ∀ g, IsFunction E g (v 0) s →
      IsFinite (E := E) ω (zSep hZ img (fun y => ∃ i, E i (v 0) ∧ y = t (zApp hZ g i)) (hdef_ex (v 0) g))) := by
    let Im (k g : ℕ) : ℕ := zSep hZ img (fun y => ∃ i, E i k ∧ y = t (zApp hZ g i)) (by
      exact ((DT.mem (DT.var 0) (DT.const k)).and
        (DT.eq (DT.var 1) (DT.comp1 ht (DT.comp2 (dTApp hZ) (DT.const g) (DT.var 0))))).exists.of_iff
        fun _ => by simp)
    have hdef_Im : DT E 2 (fun v => Im (v 0) (v 1)) :=
      DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const img)).and
        (((DS.mem 0 2).and (DT.eq (DT.var 1)
          (DT.comp1 ht (DT.comp2 (dTApp hZ) (DT.var 3) (DT.var 0))))).exists)).of_iff
        fun _ => by simp [Im, mSep hZ])
    exact (DS.forall ((DS.comp3 def_IsFunction (DT.var 0) (DT.var 1) (DT.const s)).imp
      (DS.comp1 (def_IsFinite (E := E) hZ (ω := ω))
        (DT.comp2 hdef_Im (DT.var 1) (DT.var 0))))).of_iff fun v => ⟨fun h g hg => h g hg, fun h g hg => h g hg⟩
  have hall : ∀ k, E k ω → ∀ g, IsFunction E g k s →
      IsFinite (E := E) ω (zSep hZ img (fun y => ∃ i, E i k ∧ y = t (zApp hZ g i)) (hdef_ex k g)) := by
    refine omega_ind hZ hω (P := fun k => ∀ g, IsFunction E g k s →
      IsFinite (E := E) ω (zSep hZ img (fun y => ∃ i, E i k ∧ y = t (zApp hZ g i)) (hdef_ex k g))) hP
      (fun g _ => ?_) (fun k hk ih g hg => ?_)
    · have he : zSep hZ img (fun y => ∃ i, E i (zEmpty hZ) ∧ y = t (zApp hZ g i)) (hdef_ex (zEmpty hZ) g) = zEmpty hZ :=
        zExt hZ fun y => ⟨fun hy => by obtain ⟨i, hi, _⟩ := ((mSep hZ).mp hy).2; exact False.elim (not_mem_zEmpty hZ i hi),
          fun hy => False.elim (not_mem_zEmpty hZ y hy)⟩
      rw [he]; exact ⟨zEmpty hZ, zEmpty_mem_omega hZ hω, zFin_empty hZ hω⟩
    · have hgk : IsFunction E (zRestrict hZ g k) k s := by
        refine ⟨fun p hp => ?_, fun i hi => ?_⟩
        · rcases (mem_zRestrict hZ).mp hp with ⟨hpg, i, y, hik, rfl⟩
          obtain ⟨i', y', _, hy', hop⟩ := hg.1 _ hpg; obtain ⟨rfl, rfl⟩ := opInj hZ (zOPair_unique hZ hop)
          exact ⟨i, y, hik, hy', isOPair_zOPair hZ i y⟩
        · obtain ⟨y, ⟨hy, hgv⟩, hu⟩ := hg.2 i ((mSucc hZ).mpr (Or.inl hi))
          refine ⟨y, ⟨hy, (gvIff hZ).mpr ((mem_zRestrict hZ).mpr ⟨(gvIff hZ).mp hgv, i, y, hi, rfl⟩)⟩, ?_⟩
          rintro y' ⟨hy', hgv'⟩; exact hu y' ⟨hy', (gvIff hZ).mpr ((mem_zRestrict hZ).mp ((gvIff hZ).mp hgv')).1⟩
      obtain ⟨m, hm, hbm⟩ := ih (zRestrict hZ g k) hgk
      let prev := zSep hZ img (fun y => ∃ i, E i k ∧ y = t (zApp hZ (zRestrict hZ g k) i)) (hdef_ex k (zRestrict hZ g k))
      let yk := t (zApp hZ g k)
      have heq : zSep hZ img (fun y => ∃ i, E i (zSucc hZ k) ∧ y = t (zApp hZ g i)) (hdef_ex (zSucc hZ k) g) =
          zBUnion hZ prev (zSing hZ yk) := zExt hZ fun y => by
        rw [mSep hZ, mem_zBUnion hZ, mSep hZ, mem_zSing hZ]
        constructor
        · rintro ⟨hyi, i, hik, rfl⟩
          rcases (mSucc hZ).mp hik with hi | rfl
          · exact Or.inl ⟨hyi, i, hi, by rw [zApp_zRestrict hZ hg ((mSucc hZ).mpr (Or.inl hi)) hi]⟩
          · exact Or.inr rfl
        · rintro (⟨hyi, i, hi, rfl⟩ | rfl)
          · exact ⟨hyi, i, (mSucc hZ).mpr (Or.inl hi), by rw [zApp_zRestrict hZ hg ((mSucc hZ).mpr (Or.inl hi)) hi]⟩
          · exact ⟨(himg yk).mpr ⟨zApp hZ g k, appM hZ hg ((mSucc hZ).mpr (Or.inr rfl)), rfl⟩,
              k, (mSucc hZ).mpr (Or.inr rfl), rfl⟩
      rw [heq]
      by_cases h : E yk prev
      · have : zBUnion hZ prev (zSing hZ yk) = prev := zExt hZ fun z => by
          rw [mem_zBUnion hZ, mem_zSing hZ]; exact ⟨fun hz => hz.elim id fun heq => heq ▸ h, Or.inl⟩
        rw [this]; exact ⟨m, hm, hbm⟩
      · exact ⟨zSucc hZ m, zSucc_mem_omega hZ hω hm, zFin_insert hZ hω hm hbm h⟩
  have himg_eq : img = zSep hZ img (fun y => ∃ i, E i n ∧ y = t (zApp hZ f i)) (hdef_ex n f) := zExt hZ fun y => by
    rw [mSep hZ]; constructor
    · intro hy; obtain ⟨x, hxs, rfl⟩ := (himg y).mp hy
      obtain ⟨i, hin, hgv⟩ := (huniq x hxs).exists
      exact ⟨hy, i, hin, by rw [zApp_eq hZ hf hin hgv]⟩
    · exact fun h => h.1
  rw [himg_eq]; exact hall n hn f hf
lemma zFin_pow {s : ℕ} (hs : IsFinite (E := E) ω s) : IsFinite (E := E) ω (zPow hZ s) := by
  obtain ⟨n, hn, hbn⟩ := hs
  have hP : DS E 1 (fun v => ∀ s, HasBijection E (v 0) s → IsFinite (E := E) ω (zPow hZ s)) :=
    (DS.forall ((DS.comp2 (def_HasBijection (E := E)) (DT.var 1) (DT.var 0)).imp
      (DS.comp1 (def_IsFinite (E := E) hZ (ω := ω)) (DT.comp1 (defT_zPow hZ) (DT.var 0))))).of_iff
      fun _ => by simp
  refine omega_ind hZ hω (P := fun n => ∀ s, HasBijection E n s → IsFinite (E := E) ω (zPow hZ s)) hP
    (fun s ⟨_, _, huniq⟩ => ?_) (fun k hk ih s ⟨f, hf, huniq⟩ => ?_) n hn s hbn
  · have hpe : zPow hZ s = zBUnion hZ (zEmpty hZ) (zSing hZ (zEmpty hZ)) := zExt hZ fun u => by
      rw [mem_zPow hZ, mem_zBUnion hZ, mem_zSing hZ]
      exact ⟨fun hu => Or.inr (zExt hZ fun z => ⟨fun hz => by
        obtain ⟨k, hk0, _⟩ := (huniq z (hu z hz)).exists; exact False.elim (not_mem_zEmpty hZ k hk0),
        fun hz => False.elim (not_mem_zEmpty hZ z hz)⟩),
        fun h => by rcases h with h | rfl; exact False.elim (not_mem_zEmpty hZ u h); exact fun z hz => False.elim (not_mem_zEmpty hZ z hz)⟩
    rw [hpe]
    exact ⟨zSucc hZ (zEmpty hZ), zSucc_mem_omega hZ hω (zEmpty_mem_omega hZ hω),
      zFin_insert hZ hω (zEmpty_mem_omega hZ hω) (zFin_empty hZ hω) (not_mem_zEmpty hZ _)⟩
  · let x := zApp hZ f k
    let s' := zDiff hZ s (zSing hZ x)
    have hbij' : HasBijection E k s' := zFin_erase hZ hf huniq
    have hp' := ih s' hbij'
    obtain ⟨img, himg, himg_fin⟩ := zFin_image hZ hω hp'
      (t := fun u => zBUnion hZ u (zSing hZ x))
      (DT.comp2 (defT_zBUnion hZ) (DT.var 0) (DT.const (zSing hZ x)))
    have hpe : zPow hZ s = zBUnion hZ (zPow hZ s') img := zExt hZ fun u => by
      rw [mem_zPow hZ, mem_zBUnion hZ, mem_zPow hZ, himg]
      constructor
      · intro hus
        by_cases hxu : E x u
        · refine Or.inr ⟨zDiff hZ u (zSing hZ x), (mem_zPow hZ).mpr fun z hz => ?_, zExt hZ fun z => ?_⟩
          · obtain ⟨hzu, hzx⟩ := (mem_zDiff hZ).mp hz; exact (mem_zDiff hZ).mpr ⟨hus z hzu, hzx⟩
          · rw [mem_zBUnion hZ, mem_zDiff hZ, mem_zSing hZ]
            exact ⟨fun hzu => by by_cases hzx : z = x; exact Or.inr hzx; exact Or.inl ⟨hzu, hzx⟩,
              fun h => by rcases h with ⟨hzu, _⟩ | rfl; exact hzu; exact hxu⟩
        · exact Or.inl fun z hz => (mem_zDiff hZ).mpr ⟨hus z hz, fun hzx => by rw [mem_zSing hZ] at hzx; exact hxu (hzx ▸ hz)⟩
      · rintro (hu | ⟨v, hv, rfl⟩) z hz
        · exact ((mem_zDiff hZ).mp (hu z hz)).1
        · rcases (mem_zBUnion hZ).mp hz with h | h
          · exact ((mem_zDiff hZ).mp ((mem_zPow hZ).mp hv z h)).1
          · rw [mem_zSing hZ] at h; exact h ▸ appM hZ hf ((mSucc hZ).mpr (Or.inr rfl))
    rw [hpe]; exact zFin_bunion hZ hω hp' himg_fin
/-- Addition left-successor law on `ω`, parity `IsOdd` / `IsOddFin`, and `zParity`. -/
lemma zAdd_succ_left (A : ZArith E hZ ω) {a b : ℕ} (ha : E a ω) (hb : E b ω) :
    zAdd hZ A (zSucc hZ a) b = zSucc hZ (zAdd hZ A a b) := by
  refine omega_ind hZ hω (P := fun b => zAdd hZ A (zSucc hZ a) b = zSucc hZ (zAdd hZ A a b))
    (DT.eq (DT.comp2 (defT_zAdd hZ A) (DT.const (zSucc hZ a)) (DT.var 0))
      (DT.comp1 (defT_zSucc hZ) (DT.comp2 (defT_zAdd hZ A) (DT.const a) (DT.var 0))))
    (by
      change zApp hZ (zApp hZ A.addFn (zEmpty hZ)) (zSucc hZ a) = zSucc hZ (zApp hZ (zApp hZ A.addFn (zEmpty hZ)) a)
      rw [A.add_zero _ (zSucc_mem_omega hZ hω ha), A.add_zero a ha])
    (fun k hk ih => by
      change zApp hZ (zApp hZ A.addFn (zSucc hZ k)) (zSucc hZ a) = zSucc hZ (zApp hZ (zApp hZ A.addFn (zSucc hZ k)) a)
      rw [A.add_succ _ k (zSucc_mem_omega hZ hω ha) hk, A.add_succ a k ha hk]
      exact congrArg (zSucc hZ) ih) b hb
omit hω in
def IsOdd (A : ZArith E hZ ω) (n : ℕ) : Prop :=
  ∃ k, E k ω ∧ n = zSucc hZ (zAdd hZ A k k)
omit hω in
lemma def_IsOdd (A : ZArith E hZ ω) : DS E 1 (fun v => IsOdd hZ A (v 0)) :=
  ((DT.mem (DT.var 0) (DT.const ω)).and
    (DT.eq (DT.var 1) (DT.comp1 (defT_zSucc hZ)
      (DT.comp2 (defT_zAdd hZ A) (DT.var 0) (DT.var 0))))).exists.of_iff fun _ => by simp [IsOdd]
lemma isOdd_succ (A : ZArith E hZ ω) {n : ℕ} (hn : E n ω) :
    IsOdd hZ A (zSucc hZ n) ↔ ¬ IsOdd hZ A n := by
  let IsEven (m : ℕ) : Prop := ∃ k, E k ω ∧ m = zAdd hZ A k k
  have hdef_ev : DS E 1 (fun v => IsEven (v 0)) :=
    ((DT.mem (DT.var 0) (DT.const ω)).and
      (DT.eq (DT.var 1) (DT.comp2 (defT_zAdd hZ A) (DT.var 0) (DT.var 0)))).exists.of_iff
      fun _ => by simp [IsEven]
  have hpar : ∀ m, E m ω → (IsEven m ∨ IsOdd hZ A m) ∧ ¬ (IsEven m ∧ IsOdd hZ A m) := by
    refine omega_ind hZ hω (P := fun m => (IsEven m ∨ IsOdd hZ A m) ∧ ¬ (IsEven m ∧ IsOdd hZ A m))
      ((hdef_ev.or (def_IsOdd hZ A)).and (hdef_ev.and (def_IsOdd hZ A)).not)
      ⟨Or.inl ⟨zEmpty hZ, zEmpty_mem_omega hZ hω, (A.add_zero _ (zEmpty_mem_omega hZ hω)).symm⟩,
       fun ⟨_, ⟨k, _, h⟩⟩ => zSucc_ne_empty hZ _ h.symm⟩
      (fun k hk ⟨hor, hne⟩ => ?_)
    have h2 : ∀ j, E j ω → zAdd hZ A (zSucc hZ j) (zSucc hZ j) = zSucc hZ (zSucc hZ (zAdd hZ A j j)) := fun j hj => by
      change zApp hZ (zApp hZ A.addFn (zSucc hZ j)) (zSucc hZ j) = _
      rw [A.add_succ _ j (zSucc_mem_omega hZ hω hj) hj]
      exact congrArg (zSucc hZ) (zAdd_succ_left hZ hω A hj hj)
    rcases hor with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · refine ⟨Or.inr ⟨j, hj, rfl⟩, fun ⟨⟨i, hi, heq⟩, _⟩ => ?_⟩
      rcases omega_zero_or_succ hZ hω hi with rfl | ⟨i', hi', rfl⟩
      · change zSucc hZ (zAdd hZ A j j) = zApp hZ (zApp hZ A.addFn (zEmpty hZ)) (zEmpty hZ) at heq
        rw [A.add_zero _ (zEmpty_mem_omega hZ hω)] at heq; exact zSucc_ne_empty hZ _ heq
      · rw [h2 i' hi'] at heq
        exact hne ⟨⟨j, hj, rfl⟩, ⟨i', hi', zSucc_inj hZ heq⟩⟩
    · refine ⟨Or.inl ⟨zSucc hZ j, zSucc_mem_omega hZ hω hj, (h2 j hj).symm⟩, fun ⟨_, ⟨i, hi, heq⟩⟩ => ?_⟩
      exact hne ⟨⟨i, hi, zSucc_inj hZ heq⟩, ⟨j, hj, rfl⟩⟩
  have h1 := hpar n hn
  have h2 := hpar (zSucc hZ n) (zSucc_mem_omega hZ hω hn)
  constructor
  · intro hsn hn_odd
    rcases hn_odd with ⟨j, hj, rfl⟩
    have hev : IsEven (zSucc hZ (zSucc hZ (zAdd hZ A j j))) := ⟨zSucc hZ j, zSucc_mem_omega hZ hω hj, by
      change _ = zApp hZ (zApp hZ A.addFn (zSucc hZ j)) (zSucc hZ j)
      rw [A.add_succ _ j (zSucc_mem_omega hZ hω hj) hj]
      exact (congrArg (zSucc hZ) (zAdd_succ_left hZ hω A hj hj)).symm⟩
    exact h2.2 ⟨hev, hsn⟩
  · intro hnot
    rcases h1.1 with ⟨j, hj, rfl⟩ | hodd
    · exact ⟨j, hj, rfl⟩
    · exact False.elim (hnot hodd)
omit hω in
def IsOddFin (A : ZArith E hZ ω) (s : ℕ) : Prop :=
  ∃ n, E n ω ∧ HasBijection E n s ∧ IsOdd hZ A n
omit hω in
lemma def_IsOddFin (A : ZArith E hZ ω) : DS E 1 (fun v => IsOddFin hZ A (v 0)) :=
  ((DT.mem (DT.var 0) (DT.const ω)).and
    ((DS.comp2 (def_HasBijection (E := E)) (DT.var 0) (DT.var 1)).and
     (DS.comp1 (def_IsOdd hZ A) (DT.var 0)))).exists.of_iff fun _ => by simp [IsOddFin]
lemma zOddFin_insert (A : ZArith E hZ ω) {X w : ℕ} (hX : IsFinite (E := E) ω X) (hw : ¬ E w X) :
    IsOddFin hZ A (zBUnion hZ X (zSing hZ w)) ↔ ¬ IsOddFin hZ A X := by
  obtain ⟨n, hn, hbn⟩ := hX
  have hbs := zFin_insert hZ hω hn hbn hw
  constructor
  · rintro ⟨m, hm, hbm, hmodd⟩ ⟨k, hk, hbk, hkodd⟩
    have hmn : m = zSucc hZ n := zFin_card_unique hZ hω hm (zSucc_mem_omega hZ hω hn) hbm hbs
    have hkn : k = n := zFin_card_unique hZ hω hk hn hbk hbn
    subst hmn; subst hkn
    exact (isOdd_succ hZ hω A hn).mp hmodd hkodd
  · intro hnot
    refine ⟨zSucc hZ n, zSucc_mem_omega hZ hω hn, hbs, (isOdd_succ hZ hω A hn).mpr fun hnodd => hnot ⟨n, hn, hbn, hnodd⟩⟩
omit hω in
def zParity (A : ZArith E hZ ω) (G B : ℕ) : Prop :=
  IsOddFin hZ A (zInter hZ B G)
omit hω in
lemma def_zParity (A : ZArith E hZ ω) : DS E 2 (fun v => zParity hZ A (v 0) (v 1)) :=
  DS.comp1 (def_IsOddFin hZ A) (DT.comp2 (defT_zInter hZ) (DT.var 1) (DT.var 0))
lemma zParity_congr (A : ZArith E hZ ω) {G₁ G₂ B : ℕ} (h : ∀ w, E w B → (E w G₁ ↔ E w G₂)) :
    zParity hZ A G₁ B ↔ zParity hZ A G₂ B := by
  have heq : zInter hZ B G₁ = zInter hZ B G₂ := zExt hZ fun w => by
    rw [mem_zInter hZ, mem_zInter hZ]; exact ⟨fun ⟨hb, h1⟩ => ⟨hb, (h w hb).mp h1⟩, fun ⟨hb, h2⟩ => ⟨hb, (h w hb).mpr h2⟩⟩
  rw [zParity, zParity, heq]
lemma zParity_flip (A : ZArith E hZ ω) {G B w : ℕ} (hB : IsFinite (E := E) ω B) (hwB : E w B) (hwG : ¬ E w G) :
    zParity hZ A (zBUnion hZ G (zSing hZ w)) B ↔ ¬ zParity hZ A G B := by
  obtain ⟨n, hn, hbn⟩ := hB
  obtain ⟨m, hm, _, hbm⟩ := zFin_subset hZ hω hn hbn (fun z hz => ((mem_zInter hZ).mp hz).1)
  have heq : zInter hZ B (zBUnion hZ G (zSing hZ w)) = zBUnion hZ (zInter hZ B G) (zSing hZ w) := zExt hZ fun z => by
    simp only [mem_zInter hZ, mem_zBUnion hZ, mem_zSing hZ]
    exact ⟨fun ⟨hzB, h⟩ => h.elim (fun hG => Or.inl ⟨hzB, hG⟩) Or.inr,
      fun h => h.elim (fun ⟨hzB, hG⟩ => ⟨hzB, Or.inl hG⟩) (fun heq => ⟨heq ▸ hwB, Or.inr heq⟩)⟩
  rw [zParity, heq]
  exact zOddFin_insert hZ hω A ⟨m, hm, hbm⟩ (fun h => hwG ((mem_zInter hZ).mp h).2)
/-- Maximum of a nonempty finite subset of any ordinal `α` (used for `ω` and `ω₁`). -/
lemma zFin_max {α s : ℕ} (hα : IsOrdinal E α) (hs : IsFinite (E := E) ω s) (hsub : IsSubset E s α) (hne : ∃ x, E x s) :
    ∃ m, E m s ∧ ∀ v, E v s → v = m ∨ E v m := by
  obtain ⟨n, hn, hbn⟩ := hs
  have hP : DS E 1 (fun v => ∀ s, HasBijection E (v 0) s → IsSubset E s α → (∃ x, E x s) →
      ∃ m, E m s ∧ ∀ u, E u s → u = m ∨ E u m) := by
    have hmax : DS E 2 (fun v => ∃ m, E m (v 0) ∧ ∀ u, E u (v 0) → u = m ∨ E u m) :=
      ((DS.mem 0 1).and
        (DS.forall ((DS.mem 0 2).imp ((DS.eq 0 1).or (DS.mem 0 1))))).exists.of_iff
        fun _ => by simp
    have hne_d : DS E 2 (fun v => ∃ x, E x (v 0)) := (DS.mem 0 1).exists.of_iff fun _ => by simp
    exact (DS.forall (((DS.comp2 (def_HasBijection (E := E)) (DT.var 1) (DT.var 0)).and
      ((DS.comp2 def_IsSubset (DT.var 0) (DT.const α)).and hne_d)).imp hmax)).of_iff
      fun _ => by simp [and_imp]
  refine omega_ind hZ hω (P := fun n => ∀ s, HasBijection E n s → IsSubset E s α → (∃ x, E x s) →
      ∃ m, E m s ∧ ∀ u, E u s → u = m ∨ E u m) hP
    (fun s ⟨_, _, huniq⟩ _ ⟨x, hx⟩ => by obtain ⟨k, hk0, _⟩ := (huniq x hx).exists; exact False.elim (not_mem_zEmpty hZ k hk0))
    (fun k hk ih s ⟨f, hf, huniq⟩ hsub ⟨x₀, hx₀⟩ => ?_) n hn s hbn hsub hne
  let x := zApp hZ f k
  have hxs : E x s := appM hZ hf ((mSucc hZ).mpr (Or.inr rfl))
  let s' := zDiff hZ s (zSing hZ x)
  by_cases hne' : ∃ y, E y s'
  · have hbij' : HasBijection E k s' := zFin_erase hZ hf huniq
    obtain ⟨m', hm's', hm'max⟩ := ih s' hbij' (fun z hz => hsub z ((mem_zDiff hZ).mp hz).1) hne'
    have hm's : E m' s := ((mem_zDiff hZ).mp hm's').1
    rcases hα.2.2 m' x (hsub m' hm's) (hsub x hxs) with heq | hlt | hgt
    · refine ⟨x, hxs, fun u hu => ?_⟩
      by_cases hux : u = x; exact Or.inl hux
      exact heq ▸ hm'max u ((mem_zDiff hZ).mpr ⟨hu, fun h => hux ((mem_zSing hZ).mp h)⟩)
    · refine ⟨x, hxs, fun u hu => ?_⟩
      by_cases hux : u = x; exact Or.inl hux
      rcases hm'max u ((mem_zDiff hZ).mpr ⟨hu, fun h => hux ((mem_zSing hZ).mp h)⟩) with rfl | hum'
      · exact Or.inr hlt
      · exact Or.inr (hα.2.1 x (hsub x hxs) m' u hlt hum')
    · refine ⟨m', hm's, fun u hu => ?_⟩
      by_cases hux : u = x; exact Or.inr (hux ▸ hgt)
      exact hm'max u ((mem_zDiff hZ).mpr ⟨hu, fun h => hux ((mem_zSing hZ).mp h)⟩)
  · refine ⟨x, hxs, fun u hu => ?_⟩
    by_contra h
    exact hne' ⟨u, (mem_zDiff hZ).mpr ⟨hu, fun hux => h (Or.inl ((mem_zSing hZ).mp hux))⟩⟩
omit hω in
noncomputable def zMax (s : ℕ) : ℕ :=
  if h : ∃! m, E m s ∧ ∀ v, E v s → v = m ∨ E v m then Classical.choose h.exists else zEmpty hZ
omit hω in
lemma defT_zMax : DT E 1 (fun v => zMax hZ (v 0)) := by
  let IsM (s m : ℕ) : Prop := E m s ∧ ∀ v, E v s → v = m ∨ E v m
  have hdef_IsM : DS E 2 (fun v => IsM (v 0) (v 1)) :=
    ((DS.mem 1 0).and
      ((DS.forall ((DS.mem 0 1).imp ((DS.eq 0 2).or (DS.mem 0 2)))).of_iff fun _ => by simp)).of_iff
      fun _ => Iff.rfl
  have hex : DS E 1 (fun v => ∃! m, IsM (v 0) m) := by
    have hu : DS E 3 (fun v => IsM (v 2) (v 0) → v 0 = v 1) :=
      (DS.comp2 hdef_IsM (DT.var 2) (DT.var 0)).imp (DS.eq 0 1)
    exact ((DS.comp2 hdef_IsM (DT.var 1) (DT.var 0)).and hu.forall).exists.of_iff fun _ => by simp [ExistsUnique]
  refine (((DS.reindex ![1] hex).and (DS.comp2 hdef_IsM (DT.var 1) (DT.var 0))).or
    ((DS.reindex ![1] hex).not.and (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))).of_iff fun v => ?_
  by_cases h : ∃! m, IsM (v 1) m
  · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
    simp only [zMax, fin_comp_succ_zero, hv1]
    rw [dif_pos h]
    simp only [h, true_and, not_true_eq_false, false_and, or_false]
    exact ⟨fun hv => h.unique hv (Classical.choose_spec h.exists),
           fun heq => by rw [heq]; exact Classical.choose_spec h.exists⟩
  · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
    simp only [zMax, fin_comp_succ_zero, hv1]
    rw [dif_neg h]
    simp only [h, false_and, not_false_eq_true, true_and, false_or]
lemma zMax_spec {α s : ℕ} (hα : IsOrdinal E α) (hs : IsFinite (E := E) ω s) (hsub : IsSubset E s α) (hne : ∃ x, E x s) :
    E (zMax hZ s) s ∧ ∀ v, E v s → v = zMax hZ s ∨ E v (zMax hZ s) := by
  obtain ⟨m, hms, hmmax⟩ := zFin_max hZ hω hα hs hsub hne
  have hu : ∃! m', E m' s ∧ ∀ v, E v s → v = m' ∨ E v m' := ⟨m, ⟨hms, hmmax⟩, fun m' ⟨hm's, hm'max⟩ => by
    rcases hmmax m' hm's with rfl | h1; · rfl
    rcases hm'max m hms with rfl | h2; · rfl
    exact False.elim (zAsymm hZ h1 h2)⟩
  simp only [zMax, dif_pos hu]
  exact Classical.choose_spec hu.exists
omit hω in
/-- Finite set of letters of a list `l ∈ zLists ω ω₁`. -/
noncomputable def zToFinset (ω₁ l : ℕ) : ℕ :=
  zSep hZ ω₁ (fun v => lMem hZ v l) (DS.comp2 (def_lMem hZ) (DT.var 0) (DT.const l))
omit hω in
lemma defT_zToFinset : DT E 1 (fun v => zToFinset hZ ω₁ (v 0)) :=
  DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const ω₁)).and
    (DS.comp2 (def_lMem hZ) (DT.var 0) (DT.var 1))).of_iff fun _ => by
    simp [zToFinset, mSep hZ])
omit hω in
lemma mem_zToFinset {l v : ℕ} (hl : E l (zLists hZ ω ω₁)) :
    E v (zToFinset hZ ω₁ l) ↔ lMem hZ v l := by
  rw [zToFinset, mSep hZ]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨n, f, _, hf, rfl⟩ := ((mSep hZ).mp hl).2
  rcases h with ⟨k, hk, rfl⟩
  simp only [zFst_op hZ, zSnd_op hZ] at hk ⊢
  exact appM hZ hf hk
lemma zToFinset_mem {l : ℕ} (hl : E l (zLists hZ ω ω₁)) :
    E (zToFinset hZ ω₁ l) (finsetOf hZ ω ω₁) := by
  obtain ⟨n, f, hn, hf, rfl⟩ := ((mSep hZ).mp hl).2
  refine (mem_finsetOf hZ).mpr ⟨fun v hv => ((mSep hZ).mp hv).1, ?_⟩
  obtain ⟨img, himg, hfin⟩ := zFin_image hZ hω ⟨n, hn, zBij_refl hZ n⟩
    (t := fun k => zApp hZ f k) (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0))
  have heq : zToFinset hZ ω₁ (zOP hZ n f) = img := zExt hZ fun v => by
    rw [zToFinset, mSep hZ, himg, lMem, zFst_op hZ, zSnd_op hZ]
    exact ⟨fun ⟨_, k, hk, heq⟩ => ⟨k, hk, heq.symm⟩, fun ⟨k, hk, heq⟩ => ⟨heq ▸ appM hZ hf hk, k, hk, heq.symm⟩⟩
  rw [heq]; exact hfin
lemma zToFinset_append (A : ZArith E hZ ω) {l₁ l₂ : ℕ}
    (h1 : E l₁ (zLists hZ ω ω₁)) (h2 : E l₂ (zLists hZ ω ω₁))
    (hω₁_card : IsNextCardinal E ω ω₁) (hω₂_card : IsNextCardinal E ω₁ ω₂) :
    zToFinset hZ ω₁ (zAppend hZ ω₁ A l₁ l₂) = zBUnion hZ (zToFinset hZ ω₁ l₁) (zToFinset hZ ω₁ l₂) := by
  have hsp := zAppend_spec hZ hω hω₁_card hω₂_card A h1 h2
  obtain ⟨n₁, f₁, hn₁, hf₁, hl₁⟩ := ((mSep hZ).mp h1).2
  obtain ⟨n₂, f₂, hn₂, hf₂, hl₂⟩ := ((mSep hZ).mp h2).2
  have hfn1 : zFst hZ l₁ = n₁ := by rw [hl₁, zFst_op hZ]
  have hfn2 : zFst hZ l₂ = n₂ := by rw [hl₂, zFst_op hZ]
  refine zExt hZ fun v => ?_
  rw [mem_zToFinset hZ hsp.1, mem_zBUnion hZ, mem_zToFinset hZ h1, mem_zToFinset hZ h2]
  simp only [lMem, hsp.2.1]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [hfn1, hfn2] at hk
    have hkω := hω.1.1 _ k (zAdd_mem hZ hω A hn₁ hn₂) hk
    rcases hω.1.2.2 k n₁ hkω hn₁ with rfl | hkn1 | hn1k
    · have h02 : E (zEmpty hZ) n₂ := by
        rcases omega_zero_or_succ hZ hω hn₂ with rfl | ⟨j, _, rfl⟩
        · rw [zAdd, A.add_zero k hkω] at hk; exact False.elim (zIrrefl hZ _ hk)
        · rcases hω.1.2.2 (zEmpty hZ) (zSucc hZ j) (zEmpty_mem_omega hZ hω) hn₂ with h | h | h
          · exact False.elim (zSucc_ne_empty hZ j h.symm)
          · exact h
          · exact False.elim (not_mem_zEmpty hZ _ h)
      right; refine ⟨zEmpty hZ, hfn2.symm ▸ h02, ?_⟩
      have h1' := hsp.2.2.2 (zEmpty hZ) (hfn2.symm ▸ h02)
      rw [hfn1, zAdd, A.add_zero k hkω] at h1'; exact h1'.symm
    · left; exact ⟨k, hfn1.symm ▸ hkn1, (hsp.2.2.1 k (hfn1.symm ▸ hkn1)).symm⟩
    · obtain ⟨j, hjω, hkj⟩ := (zSub_exists hZ hω hω₁_card hω₂_card A hn₁ hkω (Or.inr hn1k)).exists
      have hjn2 : E j n₂ := by
        rcases hω.1.2.2 j n₂ hjω hn₂ with rfl | h | h
        · exact False.elim (zIrrefl hZ _ (hkj ▸ hk))
        · exact h
        · exact False.elim (zAsymm hZ hk (hkj ▸ zAdd_lt_right hZ hω A hn₁ hjω h))
      right; refine ⟨j, hfn2.symm ▸ hjn2, ?_⟩
      have h1' := hsp.2.2.2 j (hfn2.symm ▸ hjn2)
      rw [hfn1, hkj] at h1'; exact h1'.symm
  · rintro (⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩)
    · have hk' : E k (zAdd hZ A (zFst hZ l₁) (zFst hZ l₂)) := by
        rw [hfn1, hfn2]
        rcases zAdd_le_left hZ hω A hn₁ hn₂ with heq | hlt
        · rw [← heq]; exact hfn1 ▸ hk
        · exact hω.1.2.1 _ (zAdd_mem hZ hω A hn₁ hn₂) _ _ hlt (hfn1 ▸ hk)
      exact ⟨k, hk', hsp.2.2.1 k hk⟩
    · exact ⟨zAdd hZ A (zFst hZ l₁) j, by rw [hfn1, hfn2]; exact zAdd_lt_right hZ hω A hn₁ hn₂ (hfn2 ▸ hj),
        hsp.2.2.2 j hj⟩
end Layer7A
section Layer7B
variable {E : Membership} (hZ : ModelsZFC E)
variable {ω ω₁ ω₂ : ℕ} (hω : IsOmega E ω) (hω₁ : IsNextCardinal E ω ω₁)
  (hω₂ : IsNextCardinal E ω₁ ω₂)
include hZ hω hω₁ hω₂
omit hω hω₁ hω₂ in
noncomputable def marksOf (ω₁ fn p : ℕ) : ℕ :=
  zSep hZ (zProd hZ ω₁ ω₁) (fun w => ∃ v, E v p ∧ w = zOP hZ v (zApp hZ fn v)) (by
    exact ((DT.mem (DT.var 0) (DT.const p)).and
      (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
        (DT.comp2 (dTApp hZ) (DT.const fn) (DT.var 0))))).exists.of_iff fun _ => by simp)
omit hω hω₁ hω₂ in
lemma defT_marksOf : DT E 2 (fun v => marksOf hZ ω₁ (v 0) (v 1)) :=
  DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const (zProd hZ ω₁ ω₁))).and
    (((DS.mem 0 3).and
      (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
        (DT.comp2 (dTApp hZ) (DT.var 2) (DT.var 0))))).exists)).of_iff
    fun _ => by simp [marksOf, mSep hZ])
omit hω hω₁ hω₂ in
lemma mem_marksOf {fn p w : ℕ} (hfn : IsFunction E fn ω₁ ω₁) (hp : IsSubset E p ω₁) :
    E w (marksOf hZ ω₁ fn p) ↔ ∃ v, E v p ∧ w = zOP hZ v (zApp hZ fn v) := by
  rw [marksOf, mSep hZ]
  refine ⟨fun h => h.2, fun ⟨v, hv, heq⟩ => ⟨heq ▸ (mProd hZ).mpr ⟨v, zApp hZ fn v, hp v hv, appM hZ hfn (hp v hv), rfl⟩,
    v, hv, heq⟩⟩
omit hω₁ hω₂ in
lemma marksOf_mem_finTag {fn p : ℕ} (hfn : IsFunction E fn ω₁ ω₁) (hp : E p (finsetOf hZ ω ω₁)) :
    E (marksOf hZ ω₁ fn p) (finsetOf hZ ω (zProd hZ ω₁ ω₁)) := by
  obtain ⟨hpsub, hpfin⟩ := (mem_finsetOf hZ).mp hp
  refine (mem_finsetOf hZ).mpr ⟨fun w hw => ((mSep hZ).mp hw).1, ?_⟩
  obtain ⟨img, himg, hfin⟩ := zFin_image hZ hω hpfin
    (t := fun v => zOP hZ v (zApp hZ fn v))
    (DT.comp2 (dTOP hZ) (DT.var 0) (DT.comp2 (dTApp hZ) (DT.const fn) (DT.var 0)))
  have heq : marksOf hZ ω₁ fn p = img := zExt hZ fun w => by
    rw [mem_marksOf hZ hfn hpsub, himg]
  rw [heq]; exact hfin
omit hω hω₁ hω₂ in
noncomputable def testUnion (ω ω₁ B Hfun seq p : ℕ) : ℕ :=
  zSep hZ (zProd hZ ω (finsetOf hZ ω (zProd hZ ω₁ ω₁)))
    (fun q => ∃ i, E i ω ∧ q = zOP hZ i (zBUnion hZ (zApp hZ B i) (marksOf hZ ω₁ (zApp hZ Hfun (zApp hZ seq i)) p))) (by
      exact ((DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
          (DT.comp2 (defT_zBUnion hZ)
            (DT.comp2 (dTApp hZ) (DT.const B) (DT.var 0))
            (DT.comp2 (defT_marksOf hZ (ω₁ := ω₁))
              (DT.comp2 (dTApp hZ) (DT.const Hfun)
                (DT.comp2 (dTApp hZ) (DT.const seq) (DT.var 0)))
              (DT.const p)))))).exists.of_iff fun _ => by simp)
omit hω hω₁ hω₂ in
lemma defT_testUnion : DT E 4 (fun v => testUnion hZ ω ω₁ (v 0) (v 1) (v 2) (v 3)) :=
  DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const (zProd hZ ω (finsetOf hZ ω (zProd hZ ω₁ ω₁))))).and
    (((DT.mem (DT.var 0) (DT.const ω)).and
      (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
        (DT.comp2 (defT_zBUnion hZ)
          (DT.comp2 (dTApp hZ) (DT.var 2) (DT.var 0))
          (DT.comp2 (defT_marksOf hZ (ω₁ := ω₁))
            (DT.comp2 (dTApp hZ) (DT.var 3)
              (DT.comp2 (dTApp hZ) (DT.var 4) (DT.var 0)))
            (DT.var 5)))))).exists)).of_iff fun _ => by
    simp [testUnion, mSep hZ])
omit hω₁ hω₂ in
lemma testUnion_spec {B Hfun seq p : ℕ}
    (hB : IsFunction E B ω (finsetOf hZ ω (zProd hZ ω₁ ω₁)))
    (hH : ∀ i, E i ω → IsFunction E (zApp hZ Hfun (zApp hZ seq i)) ω₁ ω₁)
    (hp : E p (finsetOf hZ ω ω₁)) :
    IsFunction E (testUnion hZ ω ω₁ B Hfun seq p) ω (finsetOf hZ ω (zProd hZ ω₁ ω₁)) ∧
    ∀ i, E i ω → zApp hZ (testUnion hZ ω ω₁ B Hfun seq p) i =
      zBUnion hZ (zApp hZ B i) (marksOf hZ ω₁ (zApp hZ Hfun (zApp hZ seq i)) p) := by
  have hval_mem : ∀ i, E i ω →
      E (zBUnion hZ (zApp hZ B i) (marksOf hZ ω₁ (zApp hZ Hfun (zApp hZ seq i)) p))
        (finsetOf hZ ω (zProd hZ ω₁ ω₁)) := fun i hi => by
    have h1 := (mem_finsetOf hZ).mp (appM hZ hB hi)
    have h2 := (mem_finsetOf hZ).mp (marksOf_mem_finTag hZ hω (hH i hi) hp)
    exact (mem_finsetOf hZ).mpr ⟨fun w hw => (mem_zBUnion hZ).mp hw |>.elim (h1.1 w) (h2.1 w),
      zFin_bunion hZ hω h1.2 h2.2⟩
  have hfun : IsFunction E (testUnion hZ ω ω₁ B Hfun seq p) ω (finsetOf hZ ω (zProd hZ ω₁ ω₁)) := by
    refine ⟨fun q hq => ?_, fun i hi => ?_⟩
    · obtain ⟨i, y, hi, hy, rfl⟩ := (mProd hZ).mp ((mSep hZ).mp hq).1
      exact ⟨i, y, hi, hy, isOPair_zOPair hZ i y⟩
    · refine ⟨_, ⟨hval_mem i hi, (gvIff hZ).mpr ((mSep hZ).mpr
        ⟨(mProd hZ).mpr ⟨i, _, hi, hval_mem i hi, rfl⟩, i, hi, rfl⟩)⟩, ?_⟩
      rintro y ⟨_, hgv⟩
      rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨i', _, heq⟩
      obtain ⟨rfl, rfl⟩ := opInj hZ heq; rfl
  refine ⟨hfun, fun i hi => ?_⟩
  exact zApp_eq hZ hfun hi ((gvIff hZ).mpr ((mSep hZ).mpr
    ⟨(mProd hZ).mpr ⟨i, _, hi, hval_mem i hi, rfl⟩, i, hi, rfl⟩))
/-- `SchemeData` inside `E` (under `CH`). -/
structure SchemeData (ω₁ ω₂ : ℕ) (A : ZArith E hZ ω) where
  H : ℕ
  G : ℕ
  code : ℕ
  H_fun : ∀ t, E t ω₂ → IsFunction E (zApp hZ H t) ω₁ ω₁
  G_fun : IsFunction E G ω₁ (zPow hZ (zProd hZ ω₁ ω₁))
  code_inj : IsInjection (E := E) code (zFunSpace hZ ω (finsetOf hZ ω (zProd hZ ω₁ ω₁))) ω₁
  grow : ∀ s t, E s t → E t ω₂ → ∃ b, E b ω₁ ∧ ∀ y, E y ω₁ → (b = y ∨ E b y) →
    E (zApp hZ (zApp hZ H s) y) (zApp hZ (zApp hZ H t) y)
  guard : ∀ t seq B, E t ω₂ → IsFunction E seq ω t →
    IsFunction E B ω (finsetOf hZ ω (zProd hZ ω₁ ω₁)) →
    ∃ b, E b ω₁ ∧ ∀ y, E y ω₁ → (b = y ∨ E b y) →
      ∀ p, E p (finsetOf hZ ω (zSucc hZ y)) →
        E (zApp hZ code (testUnion hZ ω ω₁ B H seq p)) (zApp hZ (zApp hZ H t) y)
  split : ∀ m B, E m ω₁ → IsInjection (E := E) B ω (finsetOf hZ ω (zProd hZ ω₁ ω₁)) →
    (zApp hZ code B = m ∨ E (zApp hZ code B) m) →
    ∃ i j, E i ω ∧ E j ω ∧ ¬ (zParity hZ A (zApp hZ G m) (zApp hZ B i) ↔ zParity hZ A (zApp hZ G m) (zApp hZ B j))
/-- Under `CH`, `finsetOf ω₁ ↪_E ω₁` via rank enumeration. -/
lemma ch_finset_omega1 (A : ZArith E hZ ω) (hCH : HasBijection E (zPow hZ ω) ω₁) :
    HasInjection (E := E) (finsetOf hZ ω ω₁) ω₁ := by
  let Preds (S y : ℕ) : ℕ := zSep hZ S (fun z => E z y) (DT.mem (DT.var 0) (DT.const y))
  have hdef_Preds : DT E 2 (fun v => Preds (v 0) (v 1)) :=
    DT.of_mem_iff hZ (((DS.mem 0 1).and (DS.mem 0 2)).of_iff fun _ => by simp [Preds, mSep hZ])
  let HasRank (S k y : ℕ) : Prop := E y S ∧ HasBijection E k (Preds S y)
  have hdef_HasRank : DS E 3 (fun v => HasRank (v 0) (v 1) (v 2)) :=
    ((DS.mem 2 0).and
      (DS.comp2 (def_HasBijection (E := E)) (DT.var 1)
        (DT.comp2 hdef_Preds (DT.var 0) (DT.var 2)))).of_iff fun _ => Iff.rfl
  have hrank : ∀ n, E n ω → ∀ S, IsSubset E S ω₁ → HasBijection E n S →
      ∀ k, E k n → ∃! y, HasRank S k y := by
    have hP : DS E 1 (fun v => ∀ S, IsSubset E S ω₁ → HasBijection E (v 0) S →
        ∀ k, E k (v 0) → ∃! y, HasRank S k y) := by
      have hu : DS E 3 (fun v => ∃! y, HasRank (v 1) (v 0) y) := by
        have hq : DS E 5 (fun v => HasRank (v 3) (v 2) (v 0) → v 0 = v 1) :=
          (DS.comp3 hdef_HasRank (DT.var 3) (DT.var 2) (DT.var 0)).imp (DS.eq 0 1)
        exact ((DS.comp3 hdef_HasRank (DT.var 2) (DT.var 1) (DT.var 0)).and hq.forall).exists.of_iff
          fun _ => by simp [ExistsUnique]
      have hk : DS E 2 (fun v => ∀ k, E k (v 1) → ∃! y, HasRank (v 0) k y) :=
        (DS.forall ((DS.mem 0 2).imp hu)).of_iff fun _ => by simp
      exact (DS.forall (((DS.comp2 def_IsSubset (DT.var 0) (DT.const ω₁)).and
        (DS.comp2 (def_HasBijection (E := E)) (DT.var 1) (DT.var 0))).imp hk)).of_iff
        fun _ => by simp [and_imp]
    refine omega_ind hZ hω (P := fun n => ∀ S, IsSubset E S ω₁ → HasBijection E n S →
        ∀ k, E k n → ∃! y, HasRank S k y) hP
      (fun _ _ _ k hk => False.elim (not_mem_zEmpty hZ k hk)) (fun m hm ih S hSsub hSbij k hk => ?_)
    have hSne : ∃ x, E x S := by
      obtain ⟨f, hf, _⟩ := hSbij; exact ⟨zApp hZ f m, appM hZ hf ((mSucc hZ).mpr (Or.inr rfl))⟩
    obtain ⟨hm_in, hm_max⟩ := zMax_spec hZ hω hω₁.1.1 ⟨zSucc hZ m, zSucc_mem_omega hZ hω hm, hSbij⟩ hSsub hSne
    let ym := zMax hZ S
    let S' := zDiff hZ S (zSing hZ ym)
    have hS'sub : IsSubset E S' ω₁ := fun z hz => hSsub z ((mem_zDiff hZ).mp hz).1
    have hS'eq : Preds S ym = S' := zExt hZ fun z => by
      dsimp only [Preds]; rw [mSep hZ, mem_zDiff hZ, mem_zSing hZ]
      refine ⟨fun ⟨hzS, hzy⟩ => ⟨hzS, fun h => zIrrefl hZ _ (h ▸ hzy)⟩, fun ⟨hzS, hzy⟩ => ⟨hzS, ?_⟩⟩
      exact (hm_max z hzS).resolve_left hzy
    have hS'bij : HasBijection E m S' := by
      obtain ⟨k', hk', _, hbk'⟩ := zFin_subset hZ hω (zSucc_mem_omega hZ hω hm) hSbij (fun z hz => ((mem_zDiff hZ).mp hz).1)
      have hSu : S = zBUnion hZ S' (zSing hZ ym) := zExt hZ fun z => by
        rw [mem_zBUnion hZ, mem_zDiff hZ, mem_zSing hZ]
        exact ⟨fun hz => by by_cases h : z = ym; exact Or.inr h; exact Or.inl ⟨hz, h⟩,
          fun h => h.elim (fun h' => h'.1) (fun heq => heq ▸ hm_in)⟩
      have hbm' : HasBijection E (zSucc hZ k') S := hSu.symm ▸ zFin_insert hZ hω (x := ym) hk' hbk' (fun h => ((mem_zDiff hZ).mp h).2 ((mem_zSing hZ).mpr rfl))
      have heq := zSucc_inj hZ (zFin_card_unique hZ hω (zSucc_mem_omega hZ hω hk') (zSucc_mem_omega hZ hω hm) hbm' hSbij)
      exact heq ▸ hbk'
    have hPred_S' : ∀ y, E y S' → Preds S y = Preds S' y := fun y hy => zExt hZ fun z => by
      dsimp only [Preds]; rw [mSep hZ, mSep hZ, mem_zDiff hZ, mem_zSing hZ]
      refine ⟨fun ⟨hzS, hzy⟩ => ⟨⟨hzS, fun hzym => ?_⟩, hzy⟩, fun ⟨⟨hzS, _⟩, hzy⟩ => ⟨hzS, hzy⟩⟩
      rcases hm_max y ((mem_zDiff hZ).mp hy).1 with h | h
      · exact ((mem_zDiff hZ).mp hy).2 ((mem_zSing hZ).mpr h)
      · rw [hzym] at hzy; exact zAsymm hZ h hzy
    rcases (mSucc hZ).mp hk with hkm | rfl
    · obtain ⟨y, ⟨hyS', hby⟩, hyu⟩ := ih S' hS'sub hS'bij k hkm
      have hyS : E y S := ((mem_zDiff hZ).mp hyS').1
      refine ⟨y, ⟨hyS, by rw [hPred_S' y hyS']; exact hby⟩, fun y' ⟨hy'S, hby'⟩ => ?_⟩
      by_cases h' : y' = ym
      · subst h'; rw [hS'eq] at hby'
        have heq := zFin_card_unique hZ hω (hω.1.1 m k hm hkm) hm hby' hS'bij
        exact False.elim (zIrrefl hZ _ (heq ▸ hkm))
      · have hy'S' : E y' S' := (mem_zDiff hZ).mpr ⟨hy'S, fun h => h' ((mem_zSing hZ).mp h)⟩
        rw [hPred_S' y' hy'S'] at hby'
        exact hyu y' ⟨hy'S', hby'⟩
    · refine ⟨ym, ⟨hm_in, by rw [hS'eq]; exact hS'bij⟩, fun y' ⟨hy'S, hby'⟩ => ?_⟩
      by_contra hne
      have hy'S' : E y' S' := (mem_zDiff hZ).mpr ⟨hy'S, fun h => hne ((mem_zSing hZ).mp h)⟩
      rw [hPred_S' y' hy'S'] at hby'
      have heq := zFin_eq_of_subset_card hZ hω hm hby' hS'bij (fun z hz => ((mSep hZ).mp hz).1)
      have hy'in : E y' (Preds S' y') := heq.symm ▸ hy'S'
      exact zIrrefl hZ _ ((mSep hZ).mp hy'in).2
  let zCard (S : ℕ) : ℕ := if h : ∃! n, E n ω ∧ HasBijection E n S then Classical.choose h.exists else zEmpty hZ
  have hdef_zCard : DT E 1 (fun v => zCard (v 0)) := by
    let IsC (S n : ℕ) : Prop := E n ω ∧ HasBijection E n S
    have hIsC : DS E 2 (fun v => IsC (v 0) (v 1)) :=
      ((DT.mem (DT.var 1) (DT.const ω)).and
        (DS.comp2 (def_HasBijection (E := E)) (DT.var 1) (DT.var 0))).of_iff fun _ => Iff.rfl
    have hex : DS E 1 (fun v => ∃! n, IsC (v 0) n) := by
      have hu : DS E 3 (fun v => IsC (v 2) (v 0) → v 0 = v 1) :=
        (DS.comp2 hIsC (DT.var 2) (DT.var 0)).imp (DS.eq 0 1)
      exact ((DS.comp2 hIsC (DT.var 1) (DT.var 0)).and hu.forall).exists.of_iff fun _ => by simp [ExistsUnique]
    refine (((DS.reindex ![1] hex).and (DS.comp2 hIsC (DT.var 1) (DT.var 0))).or
      ((DS.reindex ![1] hex).not.and (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))).of_iff fun v => ?_
    by_cases h : ∃! n, IsC (v 1) n
    · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
      simp only [zCard, fin_comp_succ_zero, hv1]; rw [dif_pos h]
      simp only [h, true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun hv => h.unique hv (Classical.choose_spec h.exists), fun heq => by rw [heq]; exact Classical.choose_spec h.exists⟩
    · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
      simp only [zCard, fin_comp_succ_zero, hv1]; rw [dif_neg h]
      simp only [h, false_and, not_false_eq_true, true_and, false_or]
  let kth (S k : ℕ) : ℕ := if h : ∃! y, HasRank S k y then Classical.choose h.exists else zEmpty hZ
  have hdef_kth : DT E 2 (fun v => kth (v 0) (v 1)) := by
    have hex : DS E 2 (fun v => ∃! y, HasRank (v 0) (v 1) y) := by
      have hu : DS E 4 (fun v => HasRank (v 2) (v 3) (v 0) → v 0 = v 1) :=
        (DS.comp3 hdef_HasRank (DT.var 2) (DT.var 3) (DT.var 0)).imp (DS.eq 0 1)
      exact ((DS.comp3 hdef_HasRank (DT.var 1) (DT.var 2) (DT.var 0)).and hu.forall).exists.of_iff
        fun _ => by simp [ExistsUnique]
    refine (((DS.reindex ![1, 2] hex).and (DS.comp3 hdef_HasRank (DT.var 1) (DT.var 2) (DT.var 0))).or
      ((DS.reindex ![1, 2] hex).not.and (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))).of_iff fun v => ?_
    by_cases h : ∃! y, HasRank (v 1) (v 2) y
    · have hr : (v ∘ ![1, 2]) 0 = v 1 ∧ (v ∘ ![1, 2]) 1 = v 2 := ⟨rfl, rfl⟩
      simp only [kth, fin_comp_succ_zero, fin_comp_succ_one, hr.1, hr.2]; rw [dif_pos h]
      simp only [h, true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun hv => h.unique hv (Classical.choose_spec h.exists), fun heq => by rw [heq]; exact Classical.choose_spec h.exists⟩
    · have hr : (v ∘ ![1, 2]) 0 = v 1 ∧ (v ∘ ![1, 2]) 1 = v 2 := ⟨rfl, rfl⟩
      simp only [kth, fin_comp_succ_zero, fin_comp_succ_one, hr.1, hr.2]; rw [dif_neg h]
      simp only [h, false_and, not_false_eq_true, true_and, false_or]
  let seqOf (S : ℕ) : ℕ :=
    zSep hZ (zProd hZ ω ω₁) (fun p => ∃ k, E k ω ∧ p = zOP hZ k (kth S k)) (by
      exact ((DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
          (DT.comp2 hdef_kth (DT.const S) (DT.var 0))))).exists.of_iff fun _ => by simp)
  have hdef_seqOf : DT E 1 (fun v => seqOf (v 0)) :=
    DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const (zProd hZ ω ω₁))).and
      (((DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
          (DT.comp2 hdef_kth (DT.var 2) (DT.var 0))))).exists)).of_iff fun _ => by
      simp [seqOf, mSep hZ])
  have h0_ω1 : E (zEmpty hZ) ω₁ := hω₁.1.1.1 ω _ hω₁.2.1 (zEmpty_mem_omega hZ hω)
  have hseqOf_spec : ∀ S, E S (finsetOf hZ ω ω₁) →
      E (zCard S) ω ∧ HasBijection E (zCard S) S ∧ IsFunction E (seqOf S) ω ω₁ ∧
      (∀ y, E y S ↔ ∃ k, E k (zCard S) ∧ zApp hZ (seqOf S) k = y) := by
    intro S hS
    obtain ⟨hSsub, n, hn, hbn⟩ := (mem_finsetOf hZ).mp hS
    have huC : ∃! m, E m ω ∧ HasBijection E m S := ⟨n, ⟨hn, hbn⟩, fun m ⟨hm, hbm⟩ => zFin_card_unique hZ hω hm hn hbm hbn⟩
    have hc : E (zCard S) ω ∧ HasBijection E (zCard S) S := by simp only [zCard, dif_pos huC]; exact Classical.choose_spec huC.exists
    have hkth_mem : ∀ k, E k ω → E (kth S k) ω₁ := fun k _ => by
      by_cases h : ∃! y, HasRank S k y
      · simp only [kth, dif_pos h]; exact hSsub _ (Classical.choose_spec h.exists).1
      · simp only [kth, dif_neg h]; exact h0_ω1
    have hf : IsFunction E (seqOf S) ω ω₁ := by
      refine ⟨fun p hp => ?_, fun k hk => ?_⟩
      · obtain ⟨k, y, hk, hy, rfl⟩ := (mProd hZ).mp ((mSep hZ).mp hp).1; exact ⟨k, y, hk, hy, isOPair_zOPair hZ k y⟩
      · refine ⟨kth S k, ⟨hkth_mem k hk, (gvIff hZ).mpr ((mSep hZ).mpr
          ⟨(mProd hZ).mpr ⟨k, kth S k, hk, hkth_mem k hk, rfl⟩, k, hk, rfl⟩)⟩, ?_⟩
        rintro y ⟨_, hgv⟩
        rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨k', _, heq⟩
        obtain ⟨rfl, rfl⟩ := opInj hZ heq; rfl
    have happ : ∀ k, E k ω → zApp hZ (seqOf S) k = kth S k := fun k hk =>
      zApp_eq hZ hf hk ((gvIff hZ).mpr ((mSep hZ).mpr
        ⟨(mProd hZ).mpr ⟨k, kth S k, hk, hkth_mem k hk, rfl⟩, k, hk, rfl⟩))
    refine ⟨hc.1, hc.2, hf, fun y => ⟨fun hyS => ?_, ?_⟩⟩
    · obtain ⟨m, hm, hmle, hbm⟩ := zFin_subset hZ hω hc.1 hc.2 (t := Preds S y) (fun z hz => ((mSep hZ).mp hz).1)
      have hmlt : E m (zCard S) := by
        rcases hmle with rfl | hlt
        · have heq := zFin_eq_of_subset_card hZ hω hc.1 hbm hc.2 (fun z hz => ((mSep hZ).mp hz).1)
          have hmem : E y (Preds S y) := by rw [heq]; exact hyS
          exact False.elim (zIrrefl hZ _ ((mSep hZ).mp hmem).2)
        · exact hlt
      have hu := hrank (zCard S) hc.1 S hSsub hc.2 m hmlt
      refine ⟨m, hmlt, ?_⟩
      rw [happ m (hω.1.1 _ m hc.1 hmlt)]; simp only [kth, dif_pos hu]
      exact hu.unique (Classical.choose_spec hu.exists) ⟨hyS, by simpa only [Preds] using hbm⟩
    · rintro ⟨k, hk, rfl⟩
      have hu := hrank (zCard S) hc.1 S hSsub hc.2 k hk
      rw [happ k (hω.1.1 _ k hc.1 hk)]; simp only [kth, dif_pos hu]
      exact (Classical.choose_spec hu.exists).1
  obtain ⟨enc, henc, happ⟩ := zMkFun hZ (a := finsetOf hZ ω ω₁) (b := zProd hZ ω (zFunSpace hZ ω ω₁))
    (t := fun S => zOP hZ (zCard S) (seqOf S))
    (DT.comp2 (dTOP hZ) hdef_zCard hdef_seqOf)
    (fun S hS => (mProd hZ).mpr ⟨zCard S, seqOf S, (hseqOf_spec S hS).1, (mem_zFunSpace hZ).mpr (hseqOf_spec S hS).2.2.1, rfl⟩)
  have h1 : HasInjection (E := E) (finsetOf hZ ω ω₁) (zProd hZ ω (zFunSpace hZ ω ω₁)) :=
    ⟨enc, (injApp hZ).mpr ⟨henc, fun S₁ S₂ h1 h2 heq => by
      rw [happ S₁ h1, happ S₂ h2] at heq
      obtain ⟨hc, hs⟩ := opInj hZ heq
      exact zExt hZ fun y => by rw [(hseqOf_spec S₁ h1).2.2.2, (hseqOf_spec S₂ h2).2.2.2, hc, hs]⟩⟩
  obtain ⟨eSeq, heSeq⟩ := ch_seqs_omega1 hZ hω hω₁ hω₂ A hCH
  obtain ⟨eProd, heProd⟩ := ch_prod_omega1 hZ hω hω₁ hω₂ A hCH
  obtain ⟨g, hg, hgapp⟩ := zMkFun hZ (a := zProd hZ ω (zFunSpace hZ ω ω₁)) (b := zProd hZ ω₁ ω₁)
    (t := fun q => zOP hZ (zFst hZ q) (zApp hZ eSeq (zSnd hZ q)))
    (DT.comp2 (dTOP hZ) (DT.comp1 (defT_zFst hZ) (DT.var 0))
      (DT.comp2 (dTApp hZ) (DT.const eSeq) (DT.comp1 (defT_zSnd hZ) (DT.var 0))))
    (fun q hq => by
      obtain ⟨n, f, hn, hf, rfl⟩ := (mProd hZ).mp hq
      simp only [zFst_op hZ, zSnd_op hZ]
      exact (mProd hZ).mpr ⟨n, zApp hZ eSeq f, hω₁.1.1.1 ω n hω₁.2.1 hn, appM hZ heSeq.1 hf, rfl⟩)
  have hg_inj : IsInjection (E := E) g (zProd hZ ω (zFunSpace hZ ω ω₁)) (zProd hZ ω₁ ω₁) :=
    (injApp hZ).mpr ⟨hg, fun q₁ q₂ h1 h2 heq => by
      rw [hgapp q₁ h1, hgapp q₂ h2] at heq
      obtain ⟨n₁, f₁, _, hf₁, rfl⟩ := (mProd hZ).mp h1
      obtain ⟨n₂, f₂, _, hf₂, rfl⟩ := (mProd hZ).mp h2
      simp only [zFst_op hZ, zSnd_op hZ] at heq
      obtain ⟨rfl, hf⟩ := opInj hZ heq
      rw [((injApp hZ).mp heSeq).2 f₁ f₂ hf₁ hf₂ hf]⟩
  exact zInj_comp hZ (zInj_comp hZ h1 ⟨g, hg_inj⟩) ⟨eProd, heProd⟩
/-- Under `CH`, `Test = (ω →_E finsetOf (ω₁ × ω₁)) ↪_E ω₁`. -/
lemma ch_test_omega1 (A : ZArith E hZ ω) (hCH : HasBijection E (zPow hZ ω) ω₁) :
    HasInjection (E := E) (zFunSpace hZ ω (finsetOf hZ ω (zProd hZ ω₁ ω₁))) ω₁ := by
  let Tag := zProd hZ ω₁ ω₁
  let FinTag := finsetOf hZ ω Tag
  obtain ⟨eTag, heTag⟩ := ch_prod_omega1 hZ hω hω₁ hω₂ A hCH
  obtain ⟨eFin, heFin⟩ := ch_finset_omega1 hZ hω hω₁ hω₂ A hCH
  obtain ⟨eSeq, heSeq⟩ := ch_seqs_omega1 hZ hω hω₁ hω₂ A hCH
  let imgTag (B : ℕ) : ℕ :=
    zSep hZ ω₁ (fun y => ∃ w, E w B ∧ zApp hZ eTag w = y) (by
      exact ((DT.mem (DT.var 0) (DT.const B)).and
        (DT.eq (DT.comp2 (dTApp hZ) (DT.const eTag) (DT.var 0)) (DT.var 1))).exists.of_iff
        fun _ => by simp)
  have hdef_imgTag : DT E 1 (fun v => imgTag (v 0)) :=
    DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const ω₁)).and
      (((DS.mem 0 2).and
        (DT.eq (DT.comp2 (dTApp hZ) (DT.const eTag) (DT.var 0)) (DT.var 1))).exists)).of_iff
      fun _ => by simp [imgTag, mSep hZ])
  have himgTag_mem : ∀ B, E B FinTag → E (imgTag B) (finsetOf hZ ω ω₁) := fun B hB => by
    obtain ⟨hBsub, hBfin⟩ := (mem_finsetOf hZ).mp hB
    refine (mem_finsetOf hZ).mpr ⟨fun y hy => ((mSep hZ).mp hy).1, ?_⟩
    obtain ⟨img, himg, hfin⟩ := zFin_image hZ hω hBfin (t := fun w => zApp hZ eTag w)
      (DT.comp2 (dTApp hZ) (DT.const eTag) (DT.var 0))
    have heq : imgTag B = img := zExt hZ fun y => by
      dsimp only [imgTag]; rw [mSep hZ, himg]
      exact ⟨fun ⟨_, w, hw, he⟩ => ⟨w, hw, he.symm⟩, fun ⟨w, hw, heq⟩ => ⟨heq ▸ appM hZ heTag.1 (hBsub w hw), w, hw, heq.symm⟩⟩
    rw [heq]; exact hfin
  obtain ⟨fFT, hfFT, hfFTapp⟩ := zMkFun hZ (a := FinTag) (b := ω₁) (t := fun B => zApp hZ eFin (imgTag B))
    (DT.comp2 (dTApp hZ) (DT.const eFin) hdef_imgTag)
    (fun B hB => appM hZ heFin.1 (himgTag_mem B hB))
  have hfFT_inj : IsInjection (E := E) fFT FinTag ω₁ :=
    (injApp hZ).mpr ⟨hfFT, fun B₁ B₂ h1 h2 heq => by
      rw [hfFTapp B₁ h1, hfFTapp B₂ h2] at heq
      have himg_eq := ((injApp hZ).mp heFin).2 _ _ (himgTag_mem B₁ h1) (himgTag_mem B₂ h2) heq
      have hs1 := ((mem_finsetOf hZ).mp h1).1
      have hs2 := ((mem_finsetOf hZ).mp h2).1
      refine zExt hZ fun w => ⟨fun hw1 => ?_, fun hw2 => ?_⟩
      · have hy : E (zApp hZ eTag w) (imgTag B₁) := (mSep hZ).mpr ⟨appM hZ heTag.1 (hs1 w hw1), w, hw1, rfl⟩
        rw [himg_eq] at hy
        obtain ⟨_, w', hw', hew⟩ := (mSep hZ).mp hy
        have := ((injApp hZ).mp heTag).2 w' w (hs2 w' hw') (hs1 w hw1) hew
        exact this ▸ hw'
      · have hy : E (zApp hZ eTag w) (imgTag B₂) := (mSep hZ).mpr ⟨appM hZ heTag.1 (hs2 w hw2), w, hw2, rfl⟩
        rw [← himg_eq] at hy
        obtain ⟨_, w', hw', hew⟩ := (mSep hZ).mp hy
        have := ((injApp hZ).mp heTag).2 w' w (hs1 w' hw') (hs2 w hw2) hew
        exact this ▸ hw'⟩
  let compFT (B : ℕ) : ℕ :=
    zSep hZ (zProd hZ ω ω₁) (fun p => ∃ i, E i ω ∧ p = zOP hZ i (zApp hZ fFT (zApp hZ B i))) (by
      exact ((DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
          (DT.comp2 (dTApp hZ) (DT.const fFT) (DT.comp2 (dTApp hZ) (DT.const B) (DT.var 0)))))).exists.of_iff
        fun _ => by simp)
  have hdef_compFT : DT E 1 (fun v => compFT (v 0)) :=
    DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const (zProd hZ ω ω₁))).and
      (((DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
          (DT.comp2 (dTApp hZ) (DT.const fFT)
            (DT.comp2 (dTApp hZ) (DT.var 2) (DT.var 0)))))).exists)).of_iff
      fun _ => by simp [compFT, mSep hZ])
  have hcomp_spec : ∀ B, IsFunction E B ω FinTag →
      IsFunction E (compFT B) ω ω₁ ∧ ∀ i, E i ω → zApp hZ (compFT B) i = zApp hZ fFT (zApp hZ B i) := fun B hB => by
    have hf : IsFunction E (compFT B) ω ω₁ := by
      refine ⟨fun p hp => ?_, fun i hi => ?_⟩
      · obtain ⟨i, y, hi, hy, rfl⟩ := (mProd hZ).mp ((mSep hZ).mp hp).1; exact ⟨i, y, hi, hy, isOPair_zOPair hZ i y⟩
      · have hy := appM hZ hfFT (appM hZ hB hi)
        refine ⟨_, ⟨hy, (gvIff hZ).mpr ((mSep hZ).mpr
          ⟨(mProd hZ).mpr ⟨i, _, hi, hy, rfl⟩, i, hi, rfl⟩)⟩, ?_⟩
        rintro y ⟨_, hgv⟩
        rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨i', _, heq⟩
        obtain ⟨rfl, rfl⟩ := opInj hZ heq; rfl
    exact ⟨hf, fun i hi => zApp_eq hZ hf hi ((gvIff hZ).mpr ((mSep hZ).mpr
      ⟨(mProd hZ).mpr ⟨i, _, hi, appM hZ hfFT (appM hZ hB hi), rfl⟩, i, hi, rfl⟩))⟩
  obtain ⟨F, hF, hFapp⟩ := zMkFun hZ (a := zFunSpace hZ ω FinTag) (b := zFunSpace hZ ω ω₁)
    (t := compFT) hdef_compFT (fun B hB => (mem_zFunSpace hZ).mpr (hcomp_spec B ((mem_zFunSpace hZ).mp hB)).1)
  have hF_inj : IsInjection (E := E) F (zFunSpace hZ ω FinTag) (zFunSpace hZ ω ω₁) :=
    (injApp hZ).mpr ⟨hF, fun B₁ B₂ h1 h2 heq => by
      rw [hFapp B₁ h1, hFapp B₂ h2] at heq
      have hB1 := (mem_zFunSpace hZ).mp h1
      have hB2 := (mem_zFunSpace hZ).mp h2
      refine zExt hZ fun p => ⟨fun hp => ?_, fun hp => ?_⟩
      · obtain ⟨i, y, hi, _, hop⟩ := hB1.1 p hp
        rw [zOPair_unique hZ hop] at hp ⊢
        have hy1 : y = zApp hZ B₁ i := (zApp_eq hZ hB1 hi ((gvIff hZ).mpr hp)).symm
        have hfeq : zApp hZ fFT (zApp hZ B₁ i) = zApp hZ fFT (zApp hZ B₂ i) := by
          rw [← (hcomp_spec B₁ hB1).2 i hi, heq, (hcomp_spec B₂ hB2).2 i hi]
        have hBeq := ((injApp hZ).mp hfFT_inj).2 _ _ (appM hZ hB1 hi) (appM hZ hB2 hi) hfeq
        rw [hy1, hBeq]; exact (gvIff hZ).mp (graphValue_zApp hZ hB2 hi)
      · obtain ⟨i, y, hi, _, hop⟩ := hB2.1 p hp
        rw [zOPair_unique hZ hop] at hp ⊢
        have hy2 : y = zApp hZ B₂ i := (zApp_eq hZ hB2 hi ((gvIff hZ).mpr hp)).symm
        have hfeq : zApp hZ fFT (zApp hZ B₁ i) = zApp hZ fFT (zApp hZ B₂ i) := by
          rw [← (hcomp_spec B₁ hB1).2 i hi, heq, (hcomp_spec B₂ hB2).2 i hi]
        have hBeq := ((injApp hZ).mp hfFT_inj).2 _ _ (appM hZ hB1 hi) (appM hZ hB2 hi) hfeq
        rw [hy2, ← hBeq]; exact (gvIff hZ).mp (graphValue_zApp hZ hB1 hi)⟩
  exact zInj_comp hZ ⟨F, hF_inj⟩ ⟨eSeq, heSeq⟩
/-- `finsetOf (zSucc y)` is countable for every `y ∈ ω₁`. -/
lemma countable_patterns (A : ZArith E hZ ω) {y : ℕ} (hy : E y ω₁) :
    IsCountable (E := E) ω (finsetOf hZ ω (zSucc hZ y)) := by
  obtain ⟨e, he⟩ := countable_succ_of_lt_omega1 hZ hω hω₁ hω₂ hy
  let fam := Classical.choose (zImage hZ (a := ω) (t := fun n => zPow hZ n) (defT_zPow hZ))
  have hfam : ∀ s, E s fam ↔ ∃ n, E n ω ∧ s = zPow hZ n :=
    Classical.choose_spec (zImage hZ (a := ω) (t := fun n => zPow hZ n) (defT_zPow hZ))
  let FinPow := zUnion hZ fam
  let imgE (p : ℕ) : ℕ :=
    zSep hZ ω (fun n => ∃ v, E v p ∧ zApp hZ e v = n) (by
      exact ((DT.mem (DT.var 0) (DT.const p)).and
        (DT.eq (DT.comp2 (dTApp hZ) (DT.const e) (DT.var 0)) (DT.var 1))).exists.of_iff
        fun _ => by simp)
  have hdef_imgE : DT E 1 (fun v => imgE (v 0)) :=
    DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const ω)).and
      (((DS.mem 0 2).and
        (DT.eq (DT.comp2 (dTApp hZ) (DT.const e) (DT.var 0)) (DT.var 1))).exists)).of_iff
      fun _ => by simp [imgE, mSep hZ])
  have himgE_mem : ∀ p, E p (finsetOf hZ ω (zSucc hZ y)) → E (imgE p) FinPow := fun p hp => by
    obtain ⟨hpsub, hpfin⟩ := (mem_finsetOf hZ).mp hp
    obtain ⟨img, himg, hfin⟩ := zFin_image hZ hω hpfin (t := fun v => zApp hZ e v)
      (DT.comp2 (dTApp hZ) (DT.const e) (DT.var 0))
    have heq : imgE p = img := zExt hZ fun n => by
      dsimp only [imgE]; rw [mSep hZ, himg]
      exact ⟨fun ⟨_, v, hv, h⟩ => ⟨v, hv, h.symm⟩, fun ⟨v, hv, h⟩ => ⟨h ▸ appM hZ he.1 (hpsub v hv), v, hv, h.symm⟩⟩
    by_cases hne : ∃ n, E n (imgE p)
    · obtain ⟨m, hm_in, hm_max⟩ := zFin_max hZ hω hω.1 (by change IsFinite (E := E) ω (imgE p); rw [heq]; exact hfin) (fun n hn => ((mSep hZ).mp hn).1) hne
      have hmω : E m ω := ((mSep hZ).mp hm_in).1
      refine (mem_zUnion hZ).mpr ⟨zPow hZ (zSucc hZ m), (hfam _).mpr ⟨zSucc hZ m, zSucc_mem_omega hZ hω hmω, rfl⟩,
        (mem_zPow hZ).mpr fun n hn => ?_⟩
      rcases hm_max n hn with rfl | hlt
      · exact (mSucc hZ).mpr (Or.inr rfl)
      · exact (mSucc hZ).mpr (Or.inl hlt)
    · refine (mem_zUnion hZ).mpr ⟨zPow hZ (zEmpty hZ), (hfam _).mpr ⟨zEmpty hZ, zEmpty_mem_omega hZ hω, rfl⟩,
        (mem_zPow hZ).mpr fun n hn => False.elim (hne ⟨n, hn⟩)⟩
  obtain ⟨F, hF, hFapp⟩ := zMkFun hZ (a := finsetOf hZ ω (zSucc hZ y)) (b := FinPow) (t := imgE) hdef_imgE himgE_mem
  have hF_inj : IsInjection (E := E) F (finsetOf hZ ω (zSucc hZ y)) FinPow :=
    (injApp hZ).mpr ⟨hF, fun p₁ p₂ h1 h2 heq => by
      rw [hFapp p₁ h1, hFapp p₂ h2] at heq
      have hs1 := ((mem_finsetOf hZ).mp h1).1
      have hs2 := ((mem_finsetOf hZ).mp h2).1
      refine zExt hZ fun v => ⟨fun hv1 => ?_, fun hv2 => ?_⟩
      · have hn : E (zApp hZ e v) (imgE p₁) := (mSep hZ).mpr ⟨appM hZ he.1 (hs1 v hv1), v, hv1, rfl⟩
        rw [heq] at hn
        obtain ⟨_, v', hv', hev⟩ := (mSep hZ).mp hn
        exact ((injApp hZ).mp he).2 v' v (hs2 v' hv') (hs1 v hv1) hev ▸ hv'
      · have hn : E (zApp hZ e v) (imgE p₂) := (mSep hZ).mpr ⟨appM hZ he.1 (hs2 v hv2), v, hv2, rfl⟩
        rw [← heq] at hn
        obtain ⟨_, v', hv', hev⟩ := (mSep hZ).mp hn
        exact ((injApp hZ).mp he).2 v' v (hs1 v' hv') (hs2 v hv2) hev ▸ hv'⟩
  exact zInj_comp hZ ⟨F, hF_inj⟩ (countable_fin_pow_union hZ hω hω₁ hω₂ A)
/-- Construction of `SchemeData` inside `E` under `CH`! -/
theorem exists_schemeData (A : ZArith E hZ ω) (hCH : HasBijection E (zPow hZ ω) ω₁) :
    Nonempty (SchemeData hZ ω₁ ω₂ A) := by
  let Tag := zProd hZ ω₁ ω₁
  let FinTag := finsetOf hZ ω Tag
  let Test := zFunSpace hZ ω FinTag
  let z0 := zEmpty hZ
  let z1 := zSucc hZ z0
  have hz0 : E z0 ω := zEmpty_mem_omega hZ hω
  have hz1 : E z1 ω := zSucc_mem_omega hZ hω hz0
  obtain ⟨code, hcode⟩ := ch_test_omega1 hZ hω hω₁ hω₂ A hCH
  obtain ⟨eSeq, heSeq⟩ := ch_seqs_omega1 hZ hω hω₁ hω₂ A hCH
  obtain ⟨eProd, heProd⟩ := ch_prod_omega1 hZ hω hω₁ hω₂ A hCH
  let Z := zFunSpace hZ ω₁ ω₁
  obtain ⟨chZ, _, hchZ⟩ := zGlobalChoice hZ Z
  let GoodH (t prev : ℕ) : ℕ :=
    zSep hZ Z (fun f =>
      (∀ s, E s t → ∃ b, E b ω₁ ∧ ∀ y, E y ω₁ → (b = y ∨ E b y) → E (zApp hZ (zApp hZ prev s) y) (zApp hZ f y)) ∧
      (∀ seq B, E seq (zFunSpace hZ ω t) → E B Test →
        ∃ b, E b ω₁ ∧ ∀ y, E y ω₁ → (b = y ∨ E b y) →
          ∀ p, E p (finsetOf hZ ω (zSucc hZ y)) →
            E (zApp hZ code (testUnion hZ ω ω₁ B prev seq p)) (zApp hZ f y))) (by
      have h1 : DS E 1 (fun v => ∀ s, E s t → ∃ b, E b ω₁ ∧
          ∀ y, E y ω₁ → (b = y ∨ E b y) → E (zApp hZ (zApp hZ prev s) y) (zApp hZ (v 0) y)) := by
        have hy : DS E 3 (fun v => ∀ y, E y ω₁ → (v 0 = y ∨ E (v 0) y) →
            E (zApp hZ (zApp hZ prev (v 1)) y) (zApp hZ (v 2) y)) :=
          (DS.forall (((DT.mem (DT.var 0) (DT.const ω₁)).and
            ((DS.eq 1 0).or (DS.mem 1 0))).imp
            (DT.mem
              (DT.comp2 (dTApp hZ) (DT.comp2 (dTApp hZ) (DT.const prev) (DT.var 2)) (DT.var 0))
              (DT.comp2 (dTApp hZ) (DT.var 3) (DT.var 0))))).of_iff fun _ => by simp [and_imp]
        have hb : DS E 2 (fun v => ∃ b, E b ω₁ ∧
            ∀ y, E y ω₁ → (b = y ∨ E b y) → E (zApp hZ (zApp hZ prev (v 0)) y) (zApp hZ (v 1) y)) :=
          ((DT.mem (DT.var 0) (DT.const ω₁)).and hy).exists.of_iff fun _ => by simp
        exact (DS.forall ((DT.mem (DT.var 0) (DT.const t)).imp hb)).of_iff fun _ => by simp
      have h2 : DS E 1 (fun v => ∀ seq B, E seq (zFunSpace hZ ω t) → E B Test →
          ∃ b, E b ω₁ ∧ ∀ y, E y ω₁ → (b = y ∨ E b y) →
            ∀ p, E p (finsetOf hZ ω (zSucc hZ y)) →
              E (zApp hZ code (testUnion hZ ω ω₁ B prev seq p)) (zApp hZ (v 0) y)) := by
        have hp : DS E 5 (fun v => ∀ p, E p (finsetOf hZ ω (zSucc hZ (v 0))) →
            E (zApp hZ code (testUnion hZ ω ω₁ (v 2) prev (v 3) p)) (zApp hZ (v 4) (v 0))) := by
          exact (DS.forall ((DS.comp2 (def_InFinSucc hZ (ω := ω)) (DT.var 0) (DT.var 1)).imp
            (DT.mem
              (DT.comp2 (dTApp hZ) (DT.const code)
                (DT.comp4 (defT_testUnion hZ (ω := ω) (ω₁ := ω₁))
                  (DT.var 3) (DT.const prev) (DT.var 4) (DT.var 0)))
              (DT.comp2 (dTApp hZ) (DT.var 5) (DT.var 1))))).of_iff fun v => ⟨fun h p hp => h p hp, fun h p hp => h p hp⟩
        have hy : DS E 4 (fun v => ∀ y, E y ω₁ → (v 0 = y ∨ E (v 0) y) →
            ∀ p, E p (finsetOf hZ ω (zSucc hZ y)) →
              E (zApp hZ code (testUnion hZ ω ω₁ (v 1) prev (v 2) p)) (zApp hZ (v 3) y)) :=
          (DS.forall (((DT.mem (DT.var 0) (DT.const ω₁)).and
            ((DS.eq 1 0).or (DS.mem 1 0))).imp hp)).of_iff fun _ => by simp [and_imp]
        have hb : DS E 3 (fun v => ∃ b, E b ω₁ ∧ ∀ y, E y ω₁ → (b = y ∨ E b y) →
            ∀ p, E p (finsetOf hZ ω (zSucc hZ y)) →
              E (zApp hZ code (testUnion hZ ω ω₁ (v 0) prev (v 1) p)) (zApp hZ (v 2) y)) :=
          ((DT.mem (DT.var 0) (DT.const ω₁)).and hy).exists.of_iff fun _ => by simp
        exact (((DT.mem (DT.var 1) (DT.const (zFunSpace hZ ω t))).and
          (DT.mem (DT.var 0) (DT.const Test))).imp hb).forall.forall.of_iff fun _ => by simp [and_imp]
      exact h1.and h2)
  have hdef_GoodH : DT E 2 (fun v => GoodH (v 0) (v 1)) := by
    refine DT.of_mem_iff hZ ?_
    have h1 : DS E 3 (fun v => ∀ s, E s (v 1) → ∃ b, E b ω₁ ∧
        ∀ y, E y ω₁ → (b = y ∨ E b y) → E (zApp hZ (zApp hZ (v 2) s) y) (zApp hZ (v 0) y)) := by
      have hy : DS E 5 (fun v => ∀ y, E y ω₁ → (v 0 = y ∨ E (v 0) y) →
          E (zApp hZ (zApp hZ (v 4) (v 1)) y) (zApp hZ (v 2) y)) :=
        (DS.forall (((DT.mem (DT.var 0) (DT.const ω₁)).and
          ((DS.eq 1 0).or (DS.mem 1 0))).imp
          (DT.mem
            (DT.comp2 (dTApp hZ) (DT.comp2 (dTApp hZ) (DT.var 5) (DT.var 2)) (DT.var 0))
            (DT.comp2 (dTApp hZ) (DT.var 3) (DT.var 0))))).of_iff fun _ => by simp [and_imp]
      have hb : DS E 4 (fun v => ∃ b, E b ω₁ ∧
          ∀ y, E y ω₁ → (b = y ∨ E b y) → E (zApp hZ (zApp hZ (v 3) (v 0)) y) (zApp hZ (v 1) y)) :=
        ((DT.mem (DT.var 0) (DT.const ω₁)).and hy).exists.of_iff fun _ => by simp
      exact (DS.forall ((DS.mem 0 2).imp hb)).of_iff fun _ => by simp
    have h2 : DS E 3 (fun v => ∀ seq B, IsFunction E seq ω (v 1) → E B Test →
        ∃ b, E b ω₁ ∧ ∀ y, E y ω₁ → (b = y ∨ E b y) →
          ∀ p, E p (finsetOf hZ ω (zSucc hZ y)) →
            E (zApp hZ code (testUnion hZ ω ω₁ B (v 2) seq p)) (zApp hZ (v 0) y)) := by
      have hp : DS E 7 (fun v => ∀ p, E p (finsetOf hZ ω (zSucc hZ (v 0))) →
          E (zApp hZ code (testUnion hZ ω ω₁ (v 2) (v 6) (v 3) p)) (zApp hZ (v 4) (v 0))) :=
        (DS.forall ((DS.comp2 (def_InFinSucc hZ (ω := ω)) (DT.var 0) (DT.var 1)).imp
          (DT.mem
            (DT.comp2 (dTApp hZ) (DT.const code)
              (DT.comp4 (defT_testUnion hZ (ω := ω) (ω₁ := ω₁))
                (DT.var 3) (DT.var 7) (DT.var 4) (DT.var 0)))
            (DT.comp2 (dTApp hZ) (DT.var 5) (DT.var 1))))).of_iff fun v => ⟨fun h p hp => h p hp, fun h p hp => h p hp⟩
      have hy : DS E 6 (fun v => ∀ y, E y ω₁ → (v 0 = y ∨ E (v 0) y) →
          ∀ p, E p (finsetOf hZ ω (zSucc hZ y)) →
            E (zApp hZ code (testUnion hZ ω ω₁ (v 1) (v 5) (v 2) p)) (zApp hZ (v 3) y)) :=
        (DS.forall (((DT.mem (DT.var 0) (DT.const ω₁)).and
          ((DS.eq 1 0).or (DS.mem 1 0))).imp hp)).of_iff fun v => ⟨fun h y hy hle => h y ⟨hy, hle⟩, fun h y ⟨hy, hle⟩ => h y hy hle⟩
      have hb : DS E 5 (fun v => ∃ b, E b ω₁ ∧ ∀ y, E y ω₁ → (b = y ∨ E b y) →
          ∀ p, E p (finsetOf hZ ω (zSucc hZ y)) →
            E (zApp hZ code (testUnion hZ ω ω₁ (v 0) (v 4) (v 1) p)) (zApp hZ (v 2) y)) :=
        ((DT.mem (DT.var 0) (DT.const ω₁)).and hy).exists.of_iff fun _ => by simp
      exact (((DS.comp3 def_IsFunction (DT.var 1) (DT.const ω) (DT.var 3)).and
        (DT.mem (DT.var 0) (DT.const Test))).imp hb).forall.forall.of_iff fun _ => by simp [and_imp]
    exact ((DT.mem (DT.var 0) (DT.const Z)).and (h1.and h2)).of_iff fun _ => by
      simp [GoodH, mSep hZ, mem_zFunSpace hZ]
  have hGoodH_ne : ∀ t prev, E t ω₂ → (∀ s, E s t → IsFunction E (zApp hZ prev s) ω₁ ω₁) →
      ∃ f, E f (GoodH t prev) := by
    intro t prev ht hprev
    let Req := zBUnion hZ (zProd hZ (zSing hZ z0) t) (zProd hZ (zSing hZ z1) (zProd hZ (zFunSpace hZ ω t) Test))
    obtain ⟨et, het⟩ := inj_of_lt_card hZ hω hω₁ hω₂ hω₂.1 ht hω₂
    let liftSeq (seq : ℕ) : ℕ :=
      zSep hZ (zProd hZ ω ω₁) (fun p => ∃ i, E i ω ∧ p = zOP hZ i (zApp hZ et (zApp hZ seq i))) (by
        exact ((DT.mem (DT.var 0) (DT.const ω)).and
          (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
            (DT.comp2 (dTApp hZ) (DT.const et)
              (DT.comp2 (dTApp hZ) (DT.const seq) (DT.var 0)))))).exists.of_iff fun _ => by simp)
    have hdef_liftSeq : DT E 1 (fun v => liftSeq (v 0)) :=
      DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const (zProd hZ ω ω₁))).and
        (((DT.mem (DT.var 0) (DT.const ω)).and
          (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
            (DT.comp2 (dTApp hZ) (DT.const et)
              (DT.comp2 (dTApp hZ) (DT.var 2) (DT.var 0)))))).exists)).of_iff
        fun _ => by simp [liftSeq, mSep hZ])
    have hlift_spec : ∀ seq, IsFunction E seq ω t →
        IsFunction E (liftSeq seq) ω ω₁ ∧ ∀ i, E i ω → zApp hZ (liftSeq seq) i = zApp hZ et (zApp hZ seq i) := fun seq hs => by
      have hf : IsFunction E (liftSeq seq) ω ω₁ := by
        refine ⟨fun p hp => ?_, fun i hi => ?_⟩
        · obtain ⟨i, y, hi, hy, rfl⟩ := (mProd hZ).mp ((mSep hZ).mp hp).1; exact ⟨i, y, hi, hy, isOPair_zOPair hZ i y⟩
        · have hy := appM hZ het.1 (appM hZ hs hi)
          refine ⟨_, ⟨hy, (gvIff hZ).mpr ((mSep hZ).mpr ⟨(mProd hZ).mpr ⟨i, _, hi, hy, rfl⟩, i, hi, rfl⟩)⟩, ?_⟩
          rintro y ⟨_, hgv⟩
          rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨i', _, heq⟩
          obtain ⟨rfl, rfl⟩ := opInj hZ heq; rfl
      exact ⟨hf, fun i hi => zApp_eq hZ hf hi ((gvIff hZ).mpr ((mSep hZ).mpr
        ⟨(mProd hZ).mpr ⟨i, _, hi, appM hZ het.1 (appM hZ hs hi), rfl⟩, i, hi, rfl⟩))⟩
    have h0_ω1 : E z0 ω₁ := hω₁.1.1.1 ω z0 hω₁.2.1 hz0
    have h1_ω1 : E z1 ω₁ := hω₁.1.1.1 ω z1 hω₁.2.1 hz1
    let encR (q : ℕ) : ℕ :=
      if zFst hZ q = z0 then
        zApp hZ eProd (zOP hZ z0 (zApp hZ et (zSnd hZ q)))
      else
        zApp hZ eProd (zOP hZ z1 (zApp hZ eProd
          (zOP hZ (zApp hZ eSeq (liftSeq (zFst hZ (zSnd hZ q)))) (zApp hZ code (zSnd hZ (zSnd hZ q))))))
    have hdef_encR : DT E 1 (fun v => encR (v 0)) :=
      DT.ite (DT.eq (DT.comp1 (defT_zFst hZ) (DT.var 0)) (DT.const z0))
        (DT.comp2 (dTApp hZ) (DT.const eProd)
          (DT.comp2 (dTOP hZ) (DT.const z0)
            (DT.comp2 (dTApp hZ) (DT.const et) (DT.comp1 (defT_zSnd hZ) (DT.var 0)))))
        (DT.comp2 (dTApp hZ) (DT.const eProd)
          (DT.comp2 (dTOP hZ) (DT.const z1)
            (DT.comp2 (dTApp hZ) (DT.const eProd)
              (DT.comp2 (dTOP hZ)
                (DT.comp2 (dTApp hZ) (DT.const eSeq)
                  (DT.comp1 hdef_liftSeq (DT.comp1 (defT_zFst hZ) (DT.comp1 (defT_zSnd hZ) (DT.var 0)))))
                (DT.comp2 (dTApp hZ) (DT.const code)
                  (DT.comp1 (defT_zSnd hZ) (DT.comp1 (defT_zSnd hZ) (DT.var 0))))))))
    obtain ⟨eReq, heReq_f, heReq_app⟩ := zMkFun hZ (a := Req) (b := ω₁) (t := encR) hdef_encR fun q hq => by
      rcases (mem_zBUnion hZ).mp hq with hq0 | hq1
      · obtain ⟨t0, s, ht0, hs, rfl⟩ := (mProd hZ).mp hq0
        rw [mem_zSing hZ] at ht0; subst ht0
        simp only [encR, zFst_op hZ, zSnd_op hZ, if_pos rfl]
        exact appM hZ heProd.1 ((mProd hZ).mpr ⟨z0, _, h0_ω1, appM hZ het.1 hs, rfl⟩)
      · obtain ⟨t1, sb, ht1, hsb, rfl⟩ := (mProd hZ).mp hq1
        rw [mem_zSing hZ] at ht1; subst ht1
        obtain ⟨seq, B, hseq, hB, rfl⟩ := (mProd hZ).mp hsb
        simp only [encR, zFst_op hZ, zSnd_op hZ, z1, z0, if_neg (zSucc_ne_empty hZ (zEmpty hZ))]
        have hls := (mem_zFunSpace hZ).mpr (hlift_spec seq ((mem_zFunSpace hZ).mp hseq)).1
        exact appM hZ heProd.1 ((mProd hZ).mpr ⟨z1, _, h1_ω1,
          appM hZ heProd.1 ((mProd hZ).mpr ⟨_, _, appM hZ heSeq.1 hls, appM hZ hcode.1 hB, rfl⟩), rfl⟩)
    have heReq_inj : IsInjection (E := E) eReq Req ω₁ :=
      (injApp hZ).mpr ⟨heReq_f, fun q₁ q₂ h1 h2 heq => by
        rw [heReq_app q₁ h1, heReq_app q₂ h2] at heq
        rcases (mem_zBUnion hZ).mp h1 with h1' | h1' <;> rcases (mem_zBUnion hZ).mp h2 with h2' | h2'
        · obtain ⟨t1, s₁, ht1, hs₁, rfl⟩ := (mProd hZ).mp h1'; rw [mem_zSing hZ] at ht1; subst ht1
          obtain ⟨t2, s₂, ht2, hs₂, rfl⟩ := (mProd hZ).mp h2'; rw [mem_zSing hZ] at ht2; subst ht2
          simp only [encR, zFst_op hZ, zSnd_op hZ, if_pos rfl] at heq
          have hp := ((injApp hZ).mp heProd).2 _ _
            ((mProd hZ).mpr ⟨z0, _, h0_ω1, appM hZ het.1 hs₁, rfl⟩)
            ((mProd hZ).mpr ⟨z0, _, h0_ω1, appM hZ het.1 hs₂, rfl⟩) heq
          rw [((injApp hZ).mp het).2 s₁ s₂ hs₁ hs₂ (opInj hZ hp).2]
        · obtain ⟨t1, s₁, ht1, hs₁, rfl⟩ := (mProd hZ).mp h1'; rw [mem_zSing hZ] at ht1; subst ht1
          obtain ⟨t2, sb₂, ht2, hsb₂, rfl⟩ := (mProd hZ).mp h2'; rw [mem_zSing hZ] at ht2; subst ht2
          obtain ⟨seq₂, B₂, hseq₂, hB₂, rfl⟩ := (mProd hZ).mp hsb₂
          simp only [encR, zFst_op hZ, zSnd_op hZ, z1, z0, if_pos rfl, if_neg (zSucc_ne_empty hZ (zEmpty hZ))] at heq
          have hls₂ := (mem_zFunSpace hZ).mpr (hlift_spec seq₂ ((mem_zFunSpace hZ).mp hseq₂)).1
          have hp := ((injApp hZ).mp heProd).2 _ _
            ((mProd hZ).mpr ⟨z0, _, h0_ω1, appM hZ het.1 hs₁, rfl⟩)
            ((mProd hZ).mpr ⟨z1, _, h1_ω1, appM hZ heProd.1
              ((mProd hZ).mpr ⟨_, _, appM hZ heSeq.1 hls₂, appM hZ hcode.1 hB₂, rfl⟩), rfl⟩) heq
          exact False.elim (zSucc_ne_empty hZ z0 (opInj hZ hp).1.symm)
        · obtain ⟨t1, sb₁, ht1, hsb₁, rfl⟩ := (mProd hZ).mp h1'; rw [mem_zSing hZ] at ht1; subst ht1
          obtain ⟨t2, s₂, ht2, hs₂, rfl⟩ := (mProd hZ).mp h2'; rw [mem_zSing hZ] at ht2; subst ht2
          obtain ⟨seq₁, B₁, hseq₁, hB₁, rfl⟩ := (mProd hZ).mp hsb₁
          simp only [encR, zFst_op hZ, zSnd_op hZ, z1, z0, if_pos rfl, if_neg (zSucc_ne_empty hZ (zEmpty hZ))] at heq
          have hls₁ := (mem_zFunSpace hZ).mpr (hlift_spec seq₁ ((mem_zFunSpace hZ).mp hseq₁)).1
          have hp := ((injApp hZ).mp heProd).2 _ _
            ((mProd hZ).mpr ⟨z1, _, h1_ω1, appM hZ heProd.1
              ((mProd hZ).mpr ⟨_, _, appM hZ heSeq.1 hls₁, appM hZ hcode.1 hB₁, rfl⟩), rfl⟩)
            ((mProd hZ).mpr ⟨z0, _, h0_ω1, appM hZ het.1 hs₂, rfl⟩) heq
          exact False.elim (zSucc_ne_empty hZ z0 (opInj hZ hp).1)
        · obtain ⟨t1, sb₁, ht1, hsb₁, rfl⟩ := (mProd hZ).mp h1'; rw [mem_zSing hZ] at ht1; subst ht1
          obtain ⟨t2, sb₂, ht2, hsb₂, rfl⟩ := (mProd hZ).mp h2'; rw [mem_zSing hZ] at ht2; subst ht2
          obtain ⟨seq₁, B₁, hseq₁, hB₁, rfl⟩ := (mProd hZ).mp hsb₁
          obtain ⟨seq₂, B₂, hseq₂, hB₂, rfl⟩ := (mProd hZ).mp hsb₂
          simp only [encR, zFst_op hZ, zSnd_op hZ, z1, z0, if_neg (zSucc_ne_empty hZ (zEmpty hZ))] at heq
          have hls₁ := (mem_zFunSpace hZ).mpr (hlift_spec seq₁ ((mem_zFunSpace hZ).mp hseq₁)).1
          have hls₂ := (mem_zFunSpace hZ).mpr (hlift_spec seq₂ ((mem_zFunSpace hZ).mp hseq₂)).1
          have hp1 := ((injApp hZ).mp heProd).2 _ _
            ((mProd hZ).mpr ⟨z1, _, h1_ω1, appM hZ heProd.1
              ((mProd hZ).mpr ⟨_, _, appM hZ heSeq.1 hls₁, appM hZ hcode.1 hB₁, rfl⟩), rfl⟩)
            ((mProd hZ).mpr ⟨z1, _, h1_ω1, appM hZ heProd.1
              ((mProd hZ).mpr ⟨_, _, appM hZ heSeq.1 hls₂, appM hZ hcode.1 hB₂, rfl⟩), rfl⟩) heq
          have hp2 := ((injApp hZ).mp heProd).2 _ _
            ((mProd hZ).mpr ⟨_, _, appM hZ heSeq.1 hls₁, appM hZ hcode.1 hB₁, rfl⟩)
            ((mProd hZ).mpr ⟨_, _, appM hZ heSeq.1 hls₂, appM hZ hcode.1 hB₂, rfl⟩) (opInj hZ hp1).2
          obtain ⟨hseq_e, hB_e⟩ := opInj hZ hp2
          have hB_eq := ((injApp hZ).mp hcode).2 B₁ B₂ hB₁ hB₂ hB_e
          have hls_eq := ((injApp hZ).mp heSeq).2 _ _ hls₁ hls₂ hseq_e
          have hsf1 := (mem_zFunSpace hZ).mp hseq₁
          have hsf2 := (mem_zFunSpace hZ).mp hseq₂
          have hseq_eq : seq₁ = seq₂ := zExt hZ fun p => ⟨fun hp => by
            obtain ⟨i, x, hi, _, hop⟩ := hsf1.1 p hp; rw [zOPair_unique hZ hop] at hp ⊢
            have hx1 : x = zApp hZ seq₁ i := (zApp_eq hZ hsf1 hi ((gvIff hZ).mpr hp)).symm
            have hteq : zApp hZ et (zApp hZ seq₁ i) = zApp hZ et (zApp hZ seq₂ i) := by
              rw [← (hlift_spec seq₁ hsf1).2 i hi, hls_eq, (hlift_spec seq₂ hsf2).2 i hi]
            rw [hx1, ((injApp hZ).mp het).2 _ _ (appM hZ hsf1 hi) (appM hZ hsf2 hi) hteq]
            exact (gvIff hZ).mp (graphValue_zApp hZ hsf2 hi),
            fun hp => by
            obtain ⟨i, x, hi, _, hop⟩ := hsf2.1 p hp; rw [zOPair_unique hZ hop] at hp ⊢
            have hx2 : x = zApp hZ seq₂ i := (zApp_eq hZ hsf2 hi ((gvIff hZ).mpr hp)).symm
            have hteq : zApp hZ et (zApp hZ seq₁ i) = zApp hZ et (zApp hZ seq₂ i) := by
              rw [← (hlift_spec seq₁ hsf1).2 i hi, hls_eq, (hlift_spec seq₂ hsf2).2 i hi]
            rw [hx2, ← ((injApp hZ).mp het).2 _ _ (appM hZ hsf1 hi) (appM hZ hsf2 hi) hteq]
            exact (gvIff hZ).mp (graphValue_zApp hZ hsf1 hi)⟩
          rw [hseq_eq, hB_eq]⟩
    let val (q y p : ℕ) : ℕ :=
      if zFst hZ q = z0 then zApp hZ (zApp hZ prev (zSnd hZ q)) y
      else zApp hZ code (testUnion hZ ω ω₁ (zSnd hZ (zSnd hZ q)) prev (zFst hZ (zSnd hZ q)) p)
    have hdef_val : DT E 3 (fun v => val (v 0) (v 1) (v 2)) :=
      DT.ite (DT.eq (DT.comp1 (defT_zFst hZ) (DT.var 0)) (DT.const z0))
        (DT.comp2 (dTApp hZ) (DT.comp2 (dTApp hZ) (DT.const prev)
          (DT.comp1 (defT_zSnd hZ) (DT.var 0))) (DT.var 1))
        (DT.comp2 (dTApp hZ) (DT.const code)
          (DT.comp4 (defT_testUnion hZ (ω := ω) (ω₁ := ω₁))
            (DT.comp1 (defT_zSnd hZ) (DT.comp1 (defT_zSnd hZ) (DT.var 0)))
            (DT.const prev)
            (DT.comp1 (defT_zFst hZ) (DT.comp1 (defT_zSnd hZ) (DT.var 0)))
            (DT.var 2)))
    let Bounds (y : ℕ) : ℕ :=
      zSep hZ ω₁ (fun b => ∀ q p, E q Req → (zApp hZ eReq q = y ∨ E (zApp hZ eReq q) y) →
        E p (finsetOf hZ ω (zSucc hZ y)) → E (val q y p) b) (by
        exact (((DT.mem (DT.var 1) (DT.const Req)).and
          (((DT.eq (DT.comp2 (dTApp hZ) (DT.const eReq) (DT.var 1)) (DT.const y)).or
            (DT.mem (DT.comp2 (dTApp hZ) (DT.const eReq) (DT.var 1)) (DT.const y))).and
            (DT.mem (DT.var 0) (DT.const (finsetOf hZ ω (zSucc hZ y)))))).imp
          (DT.mem (DT.comp3 hdef_val (DT.var 1) (DT.const y) (DT.var 0)) (DT.var 2))).forall.forall.of_iff
          (fun _ => by simp [and_imp]))
    have hdef_Bounds : DT E 1 (fun v => Bounds (v 0)) := by
      refine DT.of_mem_iff hZ ?_
      have hall : DS E 2 (fun v => ∀ q p, E q Req → (zApp hZ eReq q = v 1 ∨ E (zApp hZ eReq q) (v 1)) →
          E p (finsetOf hZ ω (zSucc hZ (v 1))) → E (val q (v 1) p) (v 0)) :=
        (((DT.mem (DT.var 1) (DT.const Req)).and
          ((((DT.eq (DT.comp2 (dTApp hZ) (DT.const eReq) (DT.var 1)) (DT.var 3)).or
             (DT.mem (DT.comp2 (dTApp hZ) (DT.const eReq) (DT.var 1)) (DT.var 3))).and
            (DS.comp2 (def_InFinSucc hZ (ω := ω)) (DT.var 0) (DT.var 3))))).imp
          (DT.mem (DT.comp3 hdef_val (DT.var 1) (DT.var 3) (DT.var 0)) (DT.var 2))).forall.forall.of_iff
          fun _ => by simp [InFinSucc, and_imp]
      exact ((DT.mem (DT.var 0) (DT.const ω₁)).and hall).of_iff fun _ => by simp [Bounds, mSep hZ]
    have hBounds_ne : ∀ y, E y ω₁ → ∃ b, E b (Bounds y) := fun y hy => by
      let I := zSep hZ Req (fun q => zApp hZ eReq q = y ∨ E (zApp hZ eReq q) y)
        ((DT.eq (DT.comp2 (dTApp hZ) (DT.const eReq) (DT.var 0)) (DT.const y)).or
         (DT.mem (DT.comp2 (dTApp hZ) (DT.const eReq) (DT.var 0)) (DT.const y)))
      have hI_cnt : IsCountable (E := E) ω I := by
        obtain ⟨g, hg, happ⟩ := zMkFun hZ (a := I) (b := zSucc hZ y) (t := fun q => zApp hZ eReq q)
          (DT.comp2 (dTApp hZ) (DT.const eReq) (DT.var 0))
          (fun q hq => by
            rcases ((mSep hZ).mp hq).2 with h | h
            · exact (mSucc hZ).mpr (Or.inr h)
            · exact (mSucc hZ).mpr (Or.inl h))
        exact zInj_comp hZ ⟨g, (injApp hZ).mpr ⟨hg, fun q₁ q₂ h1 h2 heq => by
          rw [happ q₁ h1, happ q₂ h2] at heq
          exact ((injApp hZ).mp heReq_inj).2 q₁ q₂ ((mSep hZ).mp h1).1 ((mSep hZ).mp h2).1 heq⟩⟩
          (countable_succ_of_lt_omega1 hZ hω hω₁ hω₂ hy)
      let Pset := finsetOf hZ ω (zSucc hZ y)
      have hDom_cnt : IsCountable (E := E) ω (zProd hZ I Pset) :=
        countable_prod hZ hω hω₁ hω₂ A hI_cnt (countable_patterns hZ hω hω₁ hω₂ A hy)
      have hval_mem : ∀ qp, E qp (zProd hZ I Pset) → E (val (zFst hZ qp) y (zSnd hZ qp)) ω₁ := fun qp hqp => by
        obtain ⟨q, p, hqI, hpP, rfl⟩ := (mProd hZ).mp hqp
        simp only [zFst_op hZ, zSnd_op hZ]
        have hp_ω1 : E p (finsetOf hZ ω ω₁) := by
          obtain ⟨hps, hpf⟩ := (mem_finsetOf hZ).mp hpP
          exact (mem_finsetOf hZ).mpr ⟨fun v hv => by
            rcases (mSucc hZ).mp (hps v hv) with h | rfl
            · exact hω₁.1.1.1 y v hy h
            · exact hy, hpf⟩
        rcases (mem_zBUnion hZ).mp ((mSep hZ).mp hqI).1 with hq0 | hq1
        · obtain ⟨t0, s, ht0, hs, rfl⟩ := (mProd hZ).mp hq0; rw [mem_zSing hZ] at ht0; subst ht0
          simp only [val, zFst_op hZ, zSnd_op hZ, if_pos rfl]
          exact appM hZ (hprev s hs) hy
        · obtain ⟨t1, sb, ht1, hsb, rfl⟩ := (mProd hZ).mp hq1; rw [mem_zSing hZ] at ht1; subst ht1
          obtain ⟨seq, B, hseq, hB, rfl⟩ := (mProd hZ).mp hsb
          simp only [val, zFst_op hZ, zSnd_op hZ, z1, z0, if_neg (zSucc_ne_empty hZ (zEmpty hZ))]
          have htu := (testUnion_spec hZ hω ((mem_zFunSpace hZ).mp hB)
            (fun i hi => hprev _ (appM hZ ((mem_zFunSpace hZ).mp hseq) hi)) hp_ω1).1
          exact appM hZ hcode.1 ((mem_zFunSpace hZ).mpr htu)
      obtain ⟨eD, heD⟩ := hDom_cnt
      let fn (n : ℕ) : ℕ :=
        if h : ∃ qp, E qp (zProd hZ I Pset) ∧ zApp hZ eD qp = n then
          val (zFst hZ (Classical.choose h)) y (zSnd hZ (Classical.choose h))
        else z0
      have hdef_fn : DT E 1 (fun v => fn (v 0)) := by
        let Hex (n : ℕ) : Prop := ∃ qp, E qp (zProd hZ I Pset) ∧ zApp hZ eD qp = n
        have hex : DS E 1 (fun v => Hex (v 0)) :=
          ((DT.mem (DT.var 0) (DT.const (zProd hZ I Pset))).and
            (DT.eq (DT.comp2 (dTApp hZ) (DT.const eD) (DT.var 0)) (DT.var 1))).exists.of_iff
            fun _ => by simp [Hex]
        have hm : DS E 2 (fun v => ∃ qp, E qp (zProd hZ I Pset) ∧ zApp hZ eD qp = v 1 ∧
            v 0 = val (zFst hZ qp) y (zSnd hZ qp)) :=
          ((DT.mem (DT.var 0) (DT.const (zProd hZ I Pset))).and
            ((DT.eq (DT.comp2 (dTApp hZ) (DT.const eD) (DT.var 0)) (DT.var 2)).and
             (DT.eq (DT.var 1) (DT.comp3 hdef_val
               (DT.comp1 (defT_zFst hZ) (DT.var 0)) (DT.const y)
               (DT.comp1 (defT_zSnd hZ) (DT.var 0)))))).exists.of_iff fun _ => by simp
        refine (hm.or ((DS.reindex ![1] hex).not.and (DT.eq (DT.var 0) (DT.const z0)))).of_iff fun v => ?_
        by_cases h : Hex (v 1)
        · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
          simp only [fn, fin_comp_succ_zero, hv1]; rw [dif_pos h]
          simp only [h, not_true_eq_false, false_and, or_false]
          rcases Classical.choose_spec h with ⟨hqp₀, he₀⟩
          refine ⟨fun ⟨qp, hqp, he, hv0⟩ => ?_, fun hv0 => ⟨_, hqp₀, he₀, hv0⟩⟩
          have heq := ((injApp hZ).mp heD).2 qp _ hqp hqp₀ (he.trans he₀.symm)
          rw [hv0, heq]
        · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
          have hnot : ¬ ∃ qp, E qp (zProd hZ I Pset) ∧ zApp hZ eD qp = v 1 ∧ v 0 = val (zFst hZ qp) y (zSnd hZ qp) :=
            fun ⟨qp, hqp, he, _⟩ => h ⟨qp, hqp, he⟩
          simp only [fn, fin_comp_succ_zero, hv1]; rw [dif_neg h]
          simp only [h, hnot, false_or, not_false_eq_true, true_and]
      obtain ⟨g, hg, hgapp⟩ := zMkFun hZ (a := ω) (b := ω₁) (t := fn) hdef_fn fun n _ => by
        by_cases h : ∃ qp, E qp (zProd hZ I Pset) ∧ zApp hZ eD qp = n
        · simp only [fn, dif_pos h]; exact hval_mem _ (Classical.choose_spec h).1
        · simp only [fn, dif_neg h]; exact h0_ω1
      obtain ⟨b, hbω1, hb_gt⟩ := omega1_upper_bound hZ hω hω₁ hω₂ A hg
      refine ⟨b, (mSep hZ).mpr ⟨hbω1, fun q p hqR hqle hpP => ?_⟩⟩
      have hqp : E (zOP hZ q p) (zProd hZ I Pset) := (mProd hZ).mpr ⟨q, p, (mSep hZ).mpr ⟨hqR, hqle⟩, hpP, rfl⟩
      let n := zApp hZ eD (zOP hZ q p)
      have hn : E n ω := appM hZ heD.1 hqp
      have hgt := hb_gt n hn
      rw [hgapp n hn] at hgt
      have hex : ∃ qp, E qp (zProd hZ I Pset) ∧ zApp hZ eD qp = n := ⟨zOP hZ q p, hqp, rfl⟩
      simp only [fn, dif_pos hex] at hgt
      rcases Classical.choose_spec hex with ⟨hqp₀, he₀⟩
      have heq := ((injApp hZ).mp heD).2 _ _ hqp₀ hqp he₀
      rw [heq, zFst_op hZ, zSnd_op hZ] at hgt
      exact hgt
    obtain ⟨f, _, hf, hf_mem⟩ := zChooseFam hZ (a := ω₁) (F := Bounds) hdef_Bounds hBounds_ne
    obtain ⟨f', hf', hf'app⟩ := zMkFun hZ (a := ω₁) (b := ω₁) (t := fun y => zApp hZ f y)
      (DT.comp2 (dTApp hZ) (DT.const f) (DT.var 0))
      (fun y hy => ((mSep hZ).mp (hf_mem y hy)).1)
    refine ⟨f', (mSep hZ).mpr ⟨(mem_zFunSpace hZ).mpr hf', fun s hs => ?_, fun seq B hseq hB => ?_⟩⟩
    · have hq : E (zOP hZ z0 s) Req := (mem_zBUnion hZ).mpr (Or.inl ((mProd hZ).mpr ⟨z0, s, (mem_zSing hZ).mpr rfl, hs, rfl⟩))
      refine ⟨zApp hZ eReq (zOP hZ z0 s), appM hZ heReq_f hq, fun y hy hby => ?_⟩
      rw [hf'app y hy]
      have hpe : E (zEmpty hZ) (finsetOf hZ ω (zSucc hZ y)) :=
        (mem_finsetOf hZ).mpr ⟨fun _ h => False.elim (not_mem_zEmpty hZ _ h), z0, hz0, zFin_empty hZ hω⟩
      have hbd := ((mSep hZ).mp (hf_mem y hy)).2 (zOP hZ z0 s) (zEmpty hZ) hq hby hpe
      simpa only [val, zFst_op hZ, zSnd_op hZ, ↓reduceIte] using hbd
    · have hq : E (zOP hZ z1 (zOP hZ seq B)) Req := (mem_zBUnion hZ).mpr (Or.inr
        ((mProd hZ).mpr ⟨z1, _, (mem_zSing hZ).mpr rfl, (mProd hZ).mpr ⟨seq, B, hseq, hB, rfl⟩, rfl⟩))
      refine ⟨zApp hZ eReq (zOP hZ z1 (zOP hZ seq B)), appM hZ heReq_f hq, fun y hy hby p hp => ?_⟩
      rw [hf'app y hy]
      have hbd := ((mSep hZ).mp (hf_mem y hy)).2 (zOP hZ z1 (zOP hZ seq B)) p hq hby hp
      dsimp only [val, z1, z0] at hbd; rw [zFst_op hZ, zSnd_op hZ, if_neg (zSucc_ne_empty hZ (zEmpty hZ)), zFst_op hZ, zSnd_op hZ] at hbd; exact hbd
  obtain ⟨H, _, hH, hHrec⟩ := ord_rec hZ hω₂.1.1 (step := fun t prev => zApp hZ chZ (GoodH t prev))
    (DT.comp2 (dTApp hZ) (DT.const chZ) hdef_GoodH)
  have hH_good : ∀ t, E t ω₂ → E (zApp hZ H t) (GoodH t (zRestrict hZ H t)) := by
    have hP : DS E 1 (fun v => E (zApp hZ H (v 0)) (GoodH (v 0) (zRestrict hZ H (v 0)))) :=
      DT.mem (DT.comp2 (dTApp hZ) (DT.const H) (DT.var 0))
        (DT.comp2 hdef_GoodH (DT.var 0) (DT.comp2 (defT_zRestrict hZ) (DT.const H) (DT.var 0)))
    refine ord_ind hZ hω₂.1.1 hP fun t ht ih => ?_
    rw [hHrec t ht]
    refine hchZ (GoodH t (zRestrict hZ H t)) (fun f hf => ((mSep hZ).mp hf).1) (hGoodH_ne t _ ht fun s hs => ?_)
    rw [zApp_zRestrict hZ hH (hω₂.1.1.1 t s ht hs) hs]
    exact (mem_zFunSpace hZ).mp ((mSep hZ).mp (ih s hs)).1
  let GoodG (m : ℕ) : ℕ :=
    zSep hZ (zPow hZ Tag) (fun g => ∀ B, E B Test → IsInjection (E := E) B ω FinTag →
      (zApp hZ code B = m ∨ E (zApp hZ code B) m) →
      ∃ i j, E i ω ∧ E j ω ∧ ¬ (zParity hZ A g (zApp hZ B i) ↔ zParity hZ A g (zApp hZ B j))) (by
      have hexij : DS E 2 (fun v => ∃ i j, E i ω ∧ E j ω ∧
          ¬ (zParity hZ A (v 1) (zApp hZ (v 0) i) ↔ zParity hZ A (v 1) (zApp hZ (v 0) j))) :=
        ((DT.mem (DT.var 1) (DT.const ω)).and
          ((DT.mem (DT.var 0) (DT.const ω)).and
            ((DS.comp2 (def_zParity hZ A) (DT.var 3)
                (DT.comp2 (dTApp hZ) (DT.var 2) (DT.var 1))).iff
             (DS.comp2 (def_zParity hZ A) (DT.var 3)
                (DT.comp2 (dTApp hZ) (DT.var 2) (DT.var 0)))).not)).exists.exists.of_iff
          fun _ => by simp
      exact (DS.forall (((DT.mem (DT.var 0) (DT.const Test)).and
        ((DS.comp3 (def_IsInjection (E := E) hZ) (DT.var 0) (DT.const ω) (DT.const FinTag)).and
          ((DT.eq (DT.comp2 (dTApp hZ) (DT.const code) (DT.var 0)) (DT.const m)).or
           (DT.mem (DT.comp2 (dTApp hZ) (DT.const code) (DT.var 0)) (DT.const m))))).imp
        hexij)).of_iff fun _ => by simp [and_imp])
  have hdef_GoodG : DT E 1 (fun v => GoodG (v 0)) := by
    refine DT.of_mem_iff hZ ?_
    have hexij : DS E 3 (fun v => ∃ i j, E i ω ∧ E j ω ∧
        ¬ (zParity hZ A (v 1) (zApp hZ (v 0) i) ↔ zParity hZ A (v 1) (zApp hZ (v 0) j))) :=
      ((DT.mem (DT.var 1) (DT.const ω)).and
        ((DT.mem (DT.var 0) (DT.const ω)).and
          ((DS.comp2 (def_zParity hZ A) (DT.var 3)
              (DT.comp2 (dTApp hZ) (DT.var 2) (DT.var 1))).iff
           (DS.comp2 (def_zParity hZ A) (DT.var 3)
              (DT.comp2 (dTApp hZ) (DT.var 2) (DT.var 0)))).not)).exists.exists.of_iff
        fun _ => by simp
    have hall : DS E 2 (fun v => ∀ B, E B Test → IsInjection (E := E) B ω FinTag →
        (zApp hZ code B = v 1 ∨ E (zApp hZ code B) (v 1)) →
        ∃ i j, E i ω ∧ E j ω ∧ ¬ (zParity hZ A (v 0) (zApp hZ B i) ↔ zParity hZ A (v 0) (zApp hZ B j))) :=
      (DS.forall (((DT.mem (DT.var 0) (DT.const Test)).and
        ((DS.comp3 (def_IsInjection (E := E) hZ) (DT.var 0) (DT.const ω) (DT.const FinTag)).and
          ((DT.eq (DT.comp2 (dTApp hZ) (DT.const code) (DT.var 0)) (DT.var 2)).or
           (DT.mem (DT.comp2 (dTApp hZ) (DT.const code) (DT.var 0)) (DT.var 2))))).imp
        hexij)).of_iff fun _ => by simp [and_imp]
    exact ((DT.mem (DT.var 0) (DT.const (zPow hZ Tag))).and hall).of_iff fun _ => by
      simp [GoodG, mSep hZ]
  have hGoodG_ne : ∀ m, E m ω₁ → ∃ g, E g (GoodG m) := fun m hm => by
    let U := zSep hZ Test (fun B => IsInjection (E := E) B ω FinTag ∧ (zApp hZ code B = m ∨ E (zApp hZ code B) m))
      ((DS.comp3 (def_IsInjection (E := E) hZ) (DT.var 0) (DT.const ω) (DT.const FinTag)).and
        ((DT.eq (DT.comp2 (dTApp hZ) (DT.const code) (DT.var 0)) (DT.const m)).or
         (DT.mem (DT.comp2 (dTApp hZ) (DT.const code) (DT.var 0)) (DT.const m))))
    by_cases hUne : ∃ B₀, E B₀ U
    · obtain ⟨B₀, hB₀⟩ := hUne
      have hU_cnt : IsCountable (E := E) ω U := by
        obtain ⟨g, hg, happ⟩ := zMkFun hZ (a := U) (b := zSucc hZ m) (t := fun B => zApp hZ code B)
          (DT.comp2 (dTApp hZ) (DT.const code) (DT.var 0))
          (fun B hB => by
            rcases ((mSep hZ).mp hB).2.2 with h | h
            · exact (mSucc hZ).mpr (Or.inr h)
            · exact (mSucc hZ).mpr (Or.inl h))
        exact zInj_comp hZ ⟨g, (injApp hZ).mpr ⟨hg, fun B₁ B₂ h1 h2 heq => by
          rw [happ B₁ h1, happ B₂ h2] at heq
          exact ((injApp hZ).mp hcode).2 B₁ B₂ ((mSep hZ).mp h1).1 ((mSep hZ).mp h2).1 heq⟩⟩
          (countable_succ_of_lt_omega1 hZ hω hω₁ hω₂ hm)
      obtain ⟨eU, heU⟩ := hU_cnt
      let enumFn (n : ℕ) : ℕ :=
        if h : ∃ B, E B U ∧ zApp hZ eU B = n then Classical.choose h else B₀
      have hdef_enum : DT E 1 (fun v => enumFn (v 0)) := by
        let Hex (n : ℕ) : Prop := ∃ B, E B U ∧ zApp hZ eU B = n
        have hex : DS E 1 (fun v => Hex (v 0)) :=
          ((DT.mem (DT.var 0) (DT.const U)).and
            (DT.eq (DT.comp2 (dTApp hZ) (DT.const eU) (DT.var 0)) (DT.var 1))).exists.of_iff
            fun _ => by simp [Hex]
        have hm' : DS E 2 (fun v => E (v 0) U ∧ zApp hZ eU (v 0) = v 1) :=
          (DT.mem (DT.var 0) (DT.const U)).and
            (DT.eq (DT.comp2 (dTApp hZ) (DT.const eU) (DT.var 0)) (DT.var 1))
        refine (hm'.or ((DS.reindex ![1] hex).not.and (DT.eq (DT.var 0) (DT.const B₀)))).of_iff fun v => ?_
        by_cases h : Hex (v 1)
        · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
          simp only [enumFn, fin_comp_succ_zero, hv1]; rw [dif_pos h]
          simp only [h, not_true_eq_false, false_and, or_false]
          rcases Classical.choose_spec h with ⟨hB, he⟩
          exact ⟨fun ⟨hB', he'⟩ => ((injApp hZ).mp heU).2 _ _ hB' hB (he'.trans he.symm),
            fun hv0 => by rw [hv0]; exact ⟨hB, he⟩⟩
        · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
          have hnot : ¬ (E (v 0) U ∧ zApp hZ eU (v 0) = v 1) := fun h' => h ⟨v 0, h'⟩
          simp only [enumFn, fin_comp_succ_zero, hv1]; rw [dif_neg h]
          simp only [h, hnot, false_or, not_false_eq_true, true_and]
      have henum_mem : ∀ n, E n ω → E (enumFn n) U := fun n _ => by
        by_cases h : ∃ B, E B U ∧ zApp hZ eU B = n
        · simp only [enumFn, dif_pos h]; exact (Classical.choose_spec h).1
        · simp only [enumFn, dif_neg h]; exact hB₀
      have henum_surj : ∀ B, E B U → ∃ n, E n ω ∧ enumFn n = B := fun B hB => by
        let n := zApp hZ eU B
        have hn : E n ω := appM hZ heU.1 hB
        have hex : ∃ B', E B' U ∧ zApp hZ eU B' = n := ⟨B, hB, rfl⟩
        refine ⟨n, hn, ?_⟩
        simp only [enumFn, dif_pos hex]
        exact ((injApp hZ).mp heU).2 _ B (Classical.choose_spec hex).1 hB (Classical.choose_spec hex).2
      let Patches := zSep hZ (zProd hZ FinTag FinTag) (fun p => IsSubset E (zSnd hZ p) (zFst hZ p))
        (DS.comp2 def_IsSubset (DT.comp1 (defT_zSnd hZ) (DT.var 0)) (DT.comp1 (defT_zFst hZ) (DT.var 0)))
      let Extends (p q : ℕ) : Prop :=
        IsSubset E (zFst hZ p) (zFst hZ q) ∧ ∀ w, E w (zFst hZ p) → (E w (zSnd hZ q) ↔ E w (zSnd hZ p))
      have hdef_Ext : DS E 2 (fun v => Extends (v 0) (v 1)) :=
        ((DS.comp2 def_IsSubset (DT.comp1 (defT_zFst hZ) (DT.var 0))
            (DT.comp1 (defT_zFst hZ) (DT.var 1))).and
          ((DS.forall ((DT.mem (DT.var 0) (DT.comp1 (defT_zFst hZ) (DT.var 1))).imp
            ((DT.mem (DT.var 0) (DT.comp1 (defT_zSnd hZ) (DT.var 2))).iff
             (DT.mem (DT.var 0) (DT.comp1 (defT_zSnd hZ) (DT.var 1)))))).of_iff fun _ => by simp)).of_iff
          fun _ => Iff.rfl
      let Forces (q B : ℕ) : Prop :=
        ∃ i j, E i ω ∧ E j ω ∧ IsSubset E (zApp hZ B i) (zFst hZ q) ∧ IsSubset E (zApp hZ B j) (zFst hZ q) ∧
          ¬ (zParity hZ A (zSnd hZ q) (zApp hZ B i) ↔ zParity hZ A (zSnd hZ q) (zApp hZ B j))
      have hdef_Forces : DS E 2 (fun v => Forces (v 0) (v 1)) :=
        ((DT.mem (DT.var 1) (DT.const ω)).and
          ((DT.mem (DT.var 0) (DT.const ω)).and
            ((DS.comp2 def_IsSubset (DT.comp2 (dTApp hZ) (DT.var 3) (DT.var 1))
                (DT.comp1 (defT_zFst hZ) (DT.var 2))).and
              ((DS.comp2 def_IsSubset (DT.comp2 (dTApp hZ) (DT.var 3) (DT.var 0))
                  (DT.comp1 (defT_zFst hZ) (DT.var 2))).and
                ((DS.comp2 (def_zParity hZ A) (DT.comp1 (defT_zSnd hZ) (DT.var 2))
                    (DT.comp2 (dTApp hZ) (DT.var 3) (DT.var 1))).iff
                 (DS.comp2 (def_zParity hZ A) (DT.comp1 (defT_zSnd hZ) (DT.var 2))
                    (DT.comp2 (dTApp hZ) (DT.var 3) (DT.var 0)))).not)))).exists.exists.of_iff
          fun _ => by simp [Forces]
      have hforce_split : ∀ p B, E p Patches → E B U → ∃ q, E q Patches ∧ Extends p q ∧ Forces q B := fun p B hp hB => by
        obtain ⟨hB_test, hB_inj, _⟩ := (mSep hZ).mp hB
        have hBf := (mem_zFunSpace hZ).mp hB_test
        obtain ⟨D0, O0, hD0, hO0, rfl⟩ := (mProd hZ).mp ((mSep hZ).mp hp).1
        have hO0D0 : IsSubset E O0 D0 := by simpa only [zFst_op hZ, zSnd_op hZ] using ((mSep hZ).mp hp).2
        let D := zBUnion hZ D0 (zApp hZ B z0)
        have hB0_FT := (mem_finsetOf hZ).mp (appM hZ hBf hz0)
        have hD0_FT := (mem_finsetOf hZ).mp hD0
        have hD_fin : IsFinite (E := E) ω D := zFin_bunion hZ hω hD0_FT.2 hB0_FT.2
        have hD_sub : IsSubset E D Tag := fun w hw => (mem_zBUnion hZ).mp hw |>.elim (hD0_FT.1 w) (hB0_FT.1 w)
        have hex_i : ∃ i, E i ω ∧ ¬ IsSubset E (zApp hZ B i) D := by
          by_contra h; push Not at h
          obtain ⟨k, hk, hbk⟩ := zFin_pow hZ hω hD_fin
          obtain ⟨g, hg, hgapp⟩ := zMkFun hZ (a := zSucc hZ k) (b := zPow hZ D) (t := fun i => zApp hZ B i)
            (DT.comp2 (dTApp hZ) (DT.const B) (DT.var 0))
            (fun i hi => (mem_zPow hZ).mpr (h i (hω.1.1 _ i (zSucc_mem_omega hZ hω hk) hi)))
          have hginj : IsInjection (E := E) g (zSucc hZ k) (zPow hZ D) :=
            (injApp hZ).mpr ⟨hg, fun i₁ i₂ h1 h2 heq => by
              rw [hgapp i₁ h1, hgapp i₂ h2] at heq
              exact ((injApp hZ).mp hB_inj).2 i₁ i₂
                (hω.1.1 _ i₁ (zSucc_mem_omega hZ hω hk) h1) (hω.1.1 _ i₂ (zSucc_mem_omega hZ hω hk) h2) heq⟩
          exact zFin_pigeonhole hZ hω (zSucc hZ k) (zSucc_mem_omega hZ hω hk) k hk ((mSucc hZ).mpr (Or.inr rfl))
            (zInj_comp hZ ⟨g, hginj⟩ (zInj_of_bij hZ (zBij_symm hZ hbk)))
        obtain ⟨i, hi, hnsub⟩ := hex_i
        have hex_w : ∃ w, E w (zApp hZ B i) ∧ ¬ E w D := by
          by_contra h; push Not at h; exact hnsub h
        obtain ⟨w, hwBi, hwD⟩ := hex_w
        have hBi_FT := (mem_finsetOf hZ).mp (appM hZ hBf hi)
        let D' := zBUnion hZ D (zApp hZ B i)
        have hD'_FT : E D' FinTag := (mem_finsetOf hZ).mpr
          ⟨fun z hz => (mem_zBUnion hZ).mp hz |>.elim (hD_sub z) (hBi_FT.1 z), zFin_bunion hZ hω hD_fin hBi_FT.2⟩
        have hwO0 : ¬ E w O0 := fun h => hwD ((mem_zBUnion hZ).mpr (Or.inl (hO0D0 w h)))
        let O' := if (zParity hZ A O0 (zApp hZ B z0) ↔ zParity hZ A O0 (zApp hZ B i))
                  then zBUnion hZ O0 (zSing hZ w) else O0
        have hO'_sub : IsSubset E O' D' := fun z hz => by
          dsimp only [O'] at hz
          by_cases hc : zParity hZ A O0 (zApp hZ B z0) ↔ zParity hZ A O0 (zApp hZ B i)
          · rw [if_pos hc] at hz
            rcases (mem_zBUnion hZ).mp hz with h | h
            · exact (mem_zBUnion hZ).mpr (Or.inl ((mem_zBUnion hZ).mpr (Or.inl (hO0D0 z h))))
            · rw [mem_zSing hZ] at h; exact (mem_zBUnion hZ).mpr (Or.inr (h ▸ hwBi))
          · rw [if_neg hc] at hz; exact (mem_zBUnion hZ).mpr (Or.inl ((mem_zBUnion hZ).mpr (Or.inl (hO0D0 z hz))))
        have hO'_FT : E O' FinTag := by
          obtain ⟨n, hn, hbn⟩ := ((mem_finsetOf hZ).mp hD'_FT).2
          obtain ⟨m', hm', _, hbm'⟩ := zFin_subset hZ hω hn hbn hO'_sub
          exact (mem_finsetOf hZ).mpr ⟨fun z hz => ((mem_finsetOf hZ).mp hD'_FT).1 z (hO'_sub z hz), m', hm', hbm'⟩
        have hO'_on_D : ∀ z, E z D → (E z O' ↔ E z O0) := fun z hz => by
          dsimp only [O']
          by_cases hc : zParity hZ A O0 (zApp hZ B z0) ↔ zParity hZ A O0 (zApp hZ B i)
          · rw [if_pos hc, mem_zBUnion hZ, mem_zSing hZ]
            exact ⟨fun h => h.elim id fun heq => False.elim (hwD (heq ▸ hz)), Or.inl⟩
          · rw [if_neg hc]
        refine ⟨zOP hZ D' O', (mSep hZ).mpr ⟨(mProd hZ).mpr ⟨D', O', hD'_FT, hO'_FT, rfl⟩, by
            simpa only [zFst_op hZ, zSnd_op hZ] using hO'_sub⟩, ?_, ?_⟩
        · simp only [Extends, zFst_op hZ, zSnd_op hZ]
          exact ⟨fun z hz => (mem_zBUnion hZ).mpr (Or.inl ((mem_zBUnion hZ).mpr (Or.inl hz))),
            fun z hz => hO'_on_D z ((mem_zBUnion hZ).mpr (Or.inl hz))⟩
        · refine ⟨z0, i, hz0, hi, by simp only [zFst_op hZ]; exact fun z hz => (mem_zBUnion hZ).mpr (Or.inl ((mem_zBUnion hZ).mpr (Or.inr hz))),
            by simp only [zFst_op hZ]; exact fun z hz => (mem_zBUnion hZ).mpr (Or.inr hz), ?_⟩
          simp only [zSnd_op hZ]
          have hp0 : zParity hZ A O' (zApp hZ B z0) ↔ zParity hZ A O0 (zApp hZ B z0) :=
            zParity_congr hZ hω A fun z hz => hO'_on_D z ((mem_zBUnion hZ).mpr (Or.inr hz))
          rw [hp0]
          dsimp only [O']
          by_cases hc : zParity hZ A O0 (zApp hZ B z0) ↔ zParity hZ A O0 (zApp hZ B i)
          · rw [if_pos hc, zParity_flip hZ hω A hBi_FT.2 hwBi hwO0]
            tauto
          · rw [if_neg hc]; exact hc
      obtain ⟨chP, _, hchP⟩ := zGlobalChoice hZ Patches
      let pred (n : ℕ) : ℕ := if h : ∃ k, E k ω ∧ n = zSucc hZ k then Classical.choose h else z0
      have hdef_pred : DT E 1 (fun v => pred (v 0)) := by
        let Hex (n : ℕ) : Prop := ∃ k, E k ω ∧ n = zSucc hZ k
        have hex : DS E 1 (fun v => Hex (v 0)) :=
          ((DT.mem (DT.var 0) (DT.const ω)).and
            (DT.eq (DT.var 1) (DT.comp1 (defT_zSucc hZ) (DT.var 0)))).exists.of_iff fun _ => by simp [Hex]
        have hm' : DS E 2 (fun v => E (v 0) ω ∧ v 1 = zSucc hZ (v 0)) :=
          (DT.mem (DT.var 0) (DT.const ω)).and
            (DT.eq (DT.var 1) (DT.comp1 (defT_zSucc hZ) (DT.var 0)))
        refine (hm'.or ((DS.reindex ![1] hex).not.and (DT.eq (DT.var 0) (DT.const z0)))).of_iff fun v => ?_
        by_cases h : Hex (v 1)
        · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
          simp only [pred, fin_comp_succ_zero, hv1]; rw [dif_pos h]
          simp only [h, not_true_eq_false, false_and, or_false]
          rcases Classical.choose_spec h with ⟨hk, heq⟩
          exact ⟨fun ⟨_, heq'⟩ => zSucc_inj hZ (heq'.symm.trans heq), fun hv0 => by rw [hv0]; exact ⟨hk, heq⟩⟩
        · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
          have hnot : ¬ (E (v 0) ω ∧ v 1 = zSucc hZ (v 0)) := fun h' => h ⟨v 0, h'⟩
          simp only [pred, fin_comp_succ_zero, hv1]; rw [dif_neg h]
          simp only [h, hnot, false_or, not_false_eq_true, true_and]
      let NextP (p B : ℕ) : ℕ :=
        zSep hZ Patches (fun q => Extends p q ∧ Forces q B)
          ((DS.comp2 hdef_Ext (DT.const p) (DT.var 0)).and
           (DS.comp2 hdef_Forces (DT.var 0) (DT.const B)))
      have hdef_NextP : DT E 2 (fun v => NextP (v 0) (v 1)) :=
        DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const Patches)).and
          ((DS.comp2 hdef_Ext (DT.var 1) (DT.var 0)).and
           (DS.comp2 hdef_Forces (DT.var 0) (DT.var 2)))).of_iff fun _ => by simp [NextP, mSep hZ])
      let p0 := zOP hZ z0 z0
      let stepP (n prev : ℕ) : ℕ :=
        if n = z0 then p0 else zApp hZ chP (NextP (zApp hZ prev (pred n)) (enumFn (pred n)))
      have hdef_stepP : DT E 2 (fun v => stepP (v 0) (v 1)) :=
        DT.ite (DT.eq (DT.var 0) (DT.const z0)) (DT.const p0)
          (DT.comp2 (dTApp hZ) (DT.const chP)
            (DT.comp2 hdef_NextP
              (DT.comp2 (dTApp hZ) (DT.var 1) (DT.comp1 hdef_pred (DT.var 0)))
              (DT.comp1 hdef_enum (DT.comp1 hdef_pred (DT.var 0)))))
      obtain ⟨chain, _, hchain, hchain_rec⟩ := ord_rec hZ hω.1 hdef_stepP
      have hp0_mem : E p0 Patches := (mSep hZ).mpr
        ⟨(mProd hZ).mpr ⟨z0, z0, (mem_finsetOf hZ).mpr ⟨fun _ h => False.elim (not_mem_zEmpty hZ _ h), z0, hz0, zFin_empty hZ hω⟩,
          (mem_finsetOf hZ).mpr ⟨fun _ h => False.elim (not_mem_zEmpty hZ _ h), z0, hz0, zFin_empty hZ hω⟩, rfl⟩,
         by dsimp only [p0]; rw [zFst_op hZ, zSnd_op hZ]; exact fun _ h => h⟩
      have hchain_mem : ∀ n, E n ω → E (zApp hZ chain n) Patches := by
        refine omega_ind hZ hω (P := fun n => E (zApp hZ chain n) Patches)
          (DT.mem (DT.comp2 (dTApp hZ) (DT.const chain) (DT.var 0)) (DT.const Patches))
          (by rw [hchain_rec z0 hz0]; dsimp only [stepP]; rw [if_pos rfl]; exact hp0_mem) (fun k hk ih => ?_)
        rw [hchain_rec (zSucc hZ k) (zSucc_mem_omega hZ hω hk)]
        dsimp only [stepP, z0]; rw [if_neg (zSucc_ne_empty hZ k)]
        have hpk : pred (zSucc hZ k) = k := by
          have hex : ∃ j, E j ω ∧ zSucc hZ k = zSucc hZ j := ⟨k, hk, rfl⟩
          simp only [pred, dif_pos hex]; exact zSucc_inj hZ (Classical.choose_spec hex).2.symm
        rw [hpk, zApp_zRestrict hZ hchain hk ((mSucc hZ).mpr (Or.inr rfl))]
        obtain ⟨q, hqP, hqE, hqF⟩ := hforce_split _ _ ih (henum_mem k hk)
        have hmem := hchP (NextP (zApp hZ chain k) (enumFn k))
          (fun z hz => ((mSep hZ).mp hz).1) ⟨q, (mSep hZ).mpr ⟨hqP, hqE, hqF⟩⟩
        exact ((mSep hZ).mp hmem).1
      have hchain_step : ∀ k, E k ω →
          Extends (zApp hZ chain k) (zApp hZ chain (zSucc hZ k)) ∧
          Forces (zApp hZ chain (zSucc hZ k)) (enumFn k) := fun k hk => by
        have hpk : pred (zSucc hZ k) = k := by
          have hex : ∃ j, E j ω ∧ zSucc hZ k = zSucc hZ j := ⟨k, hk, rfl⟩
          simp only [pred, dif_pos hex]; exact zSucc_inj hZ (Classical.choose_spec hex).2.symm
        have hrec := hchain_rec (zSucc hZ k) (zSucc_mem_omega hZ hω hk)
        dsimp only [stepP, z0] at hrec; rw [if_neg (zSucc_ne_empty hZ k), hpk,
          zApp_zRestrict hZ hchain hk ((mSucc hZ).mpr (Or.inr rfl))] at hrec
        rw [hrec]
        obtain ⟨q, hqP, hqE, hqF⟩ := hforce_split _ _ (hchain_mem k hk) (henum_mem k hk)
        have hmem := hchP (NextP (zApp hZ chain k) (enumFn k))
          (fun z hz => ((mSep hZ).mp hz).1) ⟨q, (mSep hZ).mpr ⟨hqP, hqE, hqF⟩⟩
        exact ((mSep hZ).mp hmem).2
      have hchain_le : ∀ n, E n ω → ∀ k, E k ω → (k = n ∨ E k n) → Extends (zApp hZ chain k) (zApp hZ chain n) := by
        have hP : DS E 1 (fun v => ∀ k, E k ω → (k = v 0 ∨ E k (v 0)) →
            Extends (zApp hZ chain k) (zApp hZ chain (v 0))) :=
          (DS.forall (((DT.mem (DT.var 0) (DT.const ω)).and
            ((DS.eq 0 1).or (DS.mem 0 1))).imp
            (DS.comp2 hdef_Ext
              (DT.comp2 (dTApp hZ) (DT.const chain) (DT.var 0))
              (DT.comp2 (dTApp hZ) (DT.const chain) (DT.var 1))))).of_iff fun _ => by simp [and_imp]
        refine omega_ind hZ hω (P := fun n => ∀ k, E k ω → (k = n ∨ E k n) → Extends (zApp hZ chain k) (zApp hZ chain n)) hP
          (fun k _ hk => by rcases hk with rfl | h; exact ⟨fun _ x => x, fun _ _ => Iff.rfl⟩; exact False.elim (not_mem_zEmpty hZ k h))
          (fun j hj ih k hk hkj => ?_)
        rcases hkj with rfl | hlt
        · exact ⟨fun _ x => x, fun _ _ => Iff.rfl⟩
        · have hle : k = j ∨ E k j := by rcases (mSucc hZ).mp hlt with h | rfl; exact Or.inr h; exact Or.inl rfl
          have h1 := ih k hk hle
          have h2 := (hchain_step j hj).1
          exact ⟨fun w hw => h2.1 w (h1.1 w hw), fun w hw => (h2.2 w (h1.1 w hw)).trans (h1.2 w hw)⟩
      let g := zSep hZ Tag (fun w => ∃ n, E n ω ∧ E w (zSnd hZ (zApp hZ chain n))) (by
        exact ((DT.mem (DT.var 0) (DT.const ω)).and
          (DT.mem (DT.var 1) (DT.comp1 (defT_zSnd hZ)
            (DT.comp2 (dTApp hZ) (DT.const chain) (DT.var 0))))).exists.of_iff fun _ => by simp)
      have hg_agrees : ∀ n, E n ω → ∀ w, E w (zFst hZ (zApp hZ chain n)) →
          (E w g ↔ E w (zSnd hZ (zApp hZ chain n))) := fun n hn w hwD => by
        rw [mSep hZ]
        have hwTag : E w Tag := by
          obtain ⟨D, O, hD, _, heq⟩ := (mProd hZ).mp ((mSep hZ).mp (hchain_mem n hn)).1
          rw [heq, zFst_op hZ] at hwD; exact ((mem_finsetOf hZ).mp hD).1 w hwD
        refine ⟨fun ⟨_, k, hk, hwOk⟩ => ?_, fun hwOn => ⟨hwTag, n, hn, hwOn⟩⟩
        rcases hω.1.2.2 k n hk hn with rfl | hkn | hnk
        · exact hwOk
        · have hOkD : E w (zFst hZ (zApp hZ chain k)) := ((mSep hZ).mp (hchain_mem k hk)).2 w hwOk
          exact ((hchain_le n hn k hk (Or.inr hkn)).2 w hOkD).mpr hwOk
        · exact ((hchain_le k hk n hn (Or.inr hnk)).2 w hwD).mp hwOk
      refine ⟨g, (mSep hZ).mpr ⟨(mem_zPow hZ).mpr fun w hw => ((mSep hZ).mp hw).1, fun B hB hBinj hcodeB => ?_⟩⟩
      obtain ⟨k, hk, hkeq⟩ := henum_surj B ((mSep hZ).mpr ⟨hB, hBinj, hcodeB⟩)
      obtain ⟨i, j, hi, hj, hsub_i, hsub_j, hdiff⟩ := hkeq ▸ (hchain_step k hk).2
      refine ⟨i, j, hi, hj, ?_⟩
      have hi_eq := zParity_congr hZ hω A (G₁ := g) (G₂ := zSnd hZ (zApp hZ chain (zSucc hZ k))) (B := zApp hZ B i)
        (fun w hw => hg_agrees (zSucc hZ k) (zSucc_mem_omega hZ hω hk) w (hsub_i w hw))
      have hj_eq := zParity_congr hZ hω A (G₁ := g) (G₂ := zSnd hZ (zApp hZ chain (zSucc hZ k))) (B := zApp hZ B j)
        (fun w hw => hg_agrees (zSucc hZ k) (zSucc_mem_omega hZ hω hk) w (hsub_j w hw))
      rw [hi_eq, hj_eq]; exact hdiff
    · refine ⟨z0, (mSep hZ).mpr ⟨(mem_zPow hZ).mpr fun _ h => False.elim (not_mem_zEmpty hZ _ h),
        fun B hB hBinj hcodeB => False.elim (hUne ⟨B, (mSep hZ).mpr ⟨hB, hBinj, hcodeB⟩⟩)⟩⟩
  obtain ⟨G0, _, _, hG0_mem⟩ := zChooseFam hZ (a := ω₁) (F := GoodG) hdef_GoodG hGoodG_ne
  obtain ⟨G, hG, hGapp⟩ := zMkFun hZ (a := ω₁) (b := zPow hZ Tag) (t := fun m => zApp hZ G0 m)
    (DT.comp2 (dTApp hZ) (DT.const G0) (DT.var 0))
    (fun m hm => ((mSep hZ).mp (hG0_mem m hm)).1)
  refine ⟨⟨H, G, code, fun t ht => (mem_zFunSpace hZ).mp ((mSep hZ).mp (hH_good t ht)).1, hG, hcode,
    fun s t hst ht => ?_, fun t seq B ht hseq hB => ?_, fun m B hm hBinj hcm => ?_⟩⟩
  · obtain ⟨b, hb, hgt⟩ := ((mSep hZ).mp (hH_good t ht)).2.1 s hst
    refine ⟨b, hb, fun y hy hby => ?_⟩
    have h := hgt y hy hby
    rwa [zApp_zRestrict hZ hH (hω₂.1.1.1 t s ht hst) hst] at h
  · obtain ⟨b, hb, hgt⟩ := ((mSep hZ).mp (hH_good t ht)).2.2 seq B ((mem_zFunSpace hZ).mpr hseq) ((mem_zFunSpace hZ).mpr hB)
    refine ⟨b, hb, fun y hy hby p hp => ?_⟩
    have h := hgt y hy hby p hp
    have heq_tu : testUnion hZ ω ω₁ B (zRestrict hZ H t) seq p = testUnion hZ ω ω₁ B H seq p := zExt hZ fun q => by
      simp only [testUnion, mSep hZ]
      refine and_congr_right fun _ => exists_congr fun i => and_congr_right fun hi => ?_
      have hsi : E (zApp hZ seq i) t := appM hZ hseq hi
      rw [zApp_zRestrict hZ hH (hω₂.1.1.1 t _ ht hsi) hsi]
    rwa [heq_tu] at h
  · rw [hGapp m hm]
    exact ((mSep hZ).mp (hG0_mem m hm)).2 B ((mem_zFunSpace hZ).mpr hBinj.1) hBinj hcm
end Layer7B
section Layer8
variable {E : Membership} (hZ : ModelsZFC E)
variable {ω ω₁ ω₂ : ℕ} (hω : IsOmega E ω) (hω₁ : IsNextCardinal E ω ω₁)
  (hω₂ : IsNextCardinal E ω₁ ω₂)
include hZ hω hω₁ hω₂
/-- Helper: any definable `f : I → ω₁` on a countable set `I` has a strict upper bound in `ω₁`. -/
lemma upper_bound_countable (A : ZArith E hZ ω) {I : ℕ} (hI : IsCountable (E := E) ω I)
    {t : ℕ → ℕ} (ht : DT E 1 (fun v => t (v 0))) (hmem : ∀ x, E x I → E (t x) ω₁) :
    ∃ b, E b ω₁ ∧ ∀ x, E x I → E (t x) b := by
  obtain ⟨e, he⟩ := hI
  have h0_ω1 : E (zEmpty hZ) ω₁ := hω₁.1.1.1 ω _ hω₁.2.1 (zEmpty_mem_omega hZ hω)
  let fn (n : ℕ) : ℕ :=
    if h : ∃ x, E x I ∧ zApp hZ e x = n then t (Classical.choose h) else zEmpty hZ
  have hdef_fn : DT E 1 (fun v => fn (v 0)) := by
    let Hex (n : ℕ) : Prop := ∃ x, E x I ∧ zApp hZ e x = n
    have hex : DS E 1 (fun v => Hex (v 0)) :=
      ((DT.mem (DT.var 0) (DT.const I)).and
        (DT.eq (DT.comp2 (dTApp hZ) (DT.const e) (DT.var 0)) (DT.var 1))).exists.of_iff
        fun _ => by simp [Hex]
    have hm : DS E 2 (fun v => ∃ x, E x I ∧ zApp hZ e x = v 1 ∧ v 0 = t x) :=
      ((DT.mem (DT.var 0) (DT.const I)).and
        ((DT.eq (DT.comp2 (dTApp hZ) (DT.const e) (DT.var 0)) (DT.var 2)).and
         (DT.eq (DT.var 1) (DT.comp1 ht (DT.var 0))))).exists.of_iff fun _ => by simp
    refine (hm.or ((DS.reindex ![1] hex).not.and (DT.eq (DT.var 0) (DT.const (zEmpty hZ))))).of_iff fun v => ?_
    by_cases h : Hex (v 1)
    · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
      simp only [fn, fin_comp_succ_zero, hv1]; rw [dif_pos h]
      simp only [h, not_true_eq_false, false_and, or_false]
      rcases Classical.choose_spec h with ⟨hx₀, he₀⟩
      refine ⟨fun ⟨x, hx, he', hv0⟩ => ?_, fun hv0 => ⟨_, hx₀, he₀, hv0⟩⟩
      rw [hv0, ((injApp hZ).mp he).2 x _ hx hx₀ (he'.trans he₀.symm)]
    · have hv1 : (v ∘ ![1]) 0 = v 1 := rfl
      have hnot : ¬ ∃ x, E x I ∧ zApp hZ e x = v 1 ∧ v 0 = t x := fun ⟨x, hx, he', _⟩ => h ⟨x, hx, he'⟩
      simp only [fn, fin_comp_succ_zero, hv1]; rw [dif_neg h]
      simp only [h, hnot, false_or, not_false_eq_true, true_and]
  obtain ⟨g, hg, hgapp⟩ := zMkFun hZ (a := ω) (b := ω₁) (t := fn) hdef_fn fun n _ => by
    by_cases h : ∃ x, E x I ∧ zApp hZ e x = n
    · simp only [fn, dif_pos h]; exact hmem _ (Classical.choose_spec h).1
    · simp only [fn, dif_neg h]; exact h0_ω1
  obtain ⟨b, hb, hbgt⟩ := omega1_upper_bound hZ hω hω₁ hω₂ A hg
  refine ⟨b, hb, fun x hx => ?_⟩
  let n := zApp hZ e x
  have hn : E n ω := appM hZ he.1 hx
  have hlt := hbgt n hn
  rw [hgapp n hn] at hlt
  have hex : ∃ x', E x' I ∧ zApp hZ e x' = n := ⟨x, hx, rfl⟩
  simp only [fn, dif_pos hex] at hlt
  rcases Classical.choose_spec hex with ⟨hx', he'⟩
  rwa [((injApp hZ).mp he).2 _ x hx' hx he'] at hlt
/-- Under `CH`, `PairPartition E ω₂ δ` fails for the target ordinal `δ < ω₂` (`ω₁·ω₁ + ω·ω`). -/
theorem ch_disproof (A : ZArith E hZ ω) (hCH : HasBijection E (zPow hZ ω) ω₁)
    (hPart : ∀ α, E α ω₂ → PairPartition E ω₂ α) : False := by
  obtain ⟨TD⟩ := exists_targetDelta hZ hω hω₁ hω₂ A hCH
  obtain ⟨W⟩ := exists_wordSystem hZ hω hω₁ hω₂ A
  obtain ⟨D⟩ := exists_schemeData hZ hω hω₁ hω₂ A hCH
  let z0 := zEmpty hZ
  have hz0 : E z0 ω := zEmpty_mem_omega hZ hω
  let Tag := zProd hZ ω₁ ω₁
  let FinTag := finsetOf hZ ω Tag
  let active (m t s : ℕ) : ℕ :=
    zSep hZ s (fun v => zApp hZ (zApp hZ D.H t) v = m ∨ E (zApp hZ (zApp hZ D.H t) v) m)
      ((DT.eq (DT.comp2 (dTApp hZ) (DT.comp2 (dTApp hZ) (DT.const D.H) (DT.const t)) (DT.var 0))
          (DT.const m)).or
       (DT.mem (DT.comp2 (dTApp hZ) (DT.comp2 (dTApp hZ) (DT.const D.H) (DT.const t)) (DT.var 0))
          (DT.const m)))
  have hdef_active : DT E 3 (fun v => active (v 0) (v 1) (v 2)) :=
    DT.of_mem_iff hZ (((DS.mem 0 3).and
      ((DT.eq (DT.comp2 (dTApp hZ) (DT.comp2 (dTApp hZ) (DT.const D.H) (DT.var 2)) (DT.var 0))
          (DT.var 1)).or
       (DT.mem (DT.comp2 (dTApp hZ) (DT.comp2 (dTApp hZ) (DT.const D.H) (DT.var 2)) (DT.var 0))
          (DT.var 1)))).of_iff fun _ => by simp [active, mSep hZ])
  let paint (s t : ℕ) : Prop :=
    (∃ v, E v s) ∧ zParity hZ A (zApp hZ D.G (zMax hZ s))
      (marksOf hZ ω₁ (zApp hZ D.H t) (active (zMax hZ s) t s))
  have hdef_paint : DS E 2 (fun v => paint (v 0) (v 1)) :=
    (((DS.mem 0 1).exists.of_iff fun _ => by simp).and
      (DS.comp2 (def_zParity hZ A)
        (DT.comp2 (dTApp hZ) (DT.const D.G) (DT.comp1 (defT_zMax hZ) (DT.var 0)))
        (DT.comp2 (defT_marksOf hZ (ω₁ := ω₁))
          (DT.comp2 (dTApp hZ) (DT.const D.H) (DT.var 1))
          (DT.comp3 hdef_active (DT.comp1 (defT_zMax hZ) (DT.var 0)) (DT.var 1) (DT.var 0))))).of_iff
      fun _ => Iff.rfl
  let colour (a t : ℕ) : Prop := paint (zToFinset hZ ω₁ (zApp hZ (zApp hZ W.W t) a)) t
  have hdef_colour : DS E 2 (fun v => colour (v 0) (v 1)) :=
    DS.comp2 hdef_paint
      (DT.comp1 (defT_zToFinset hZ (ω₁ := ω₁))
        (DT.comp2 (dTApp hZ) (DT.comp2 (dTApp hZ) (DT.const W.W) (DT.var 1)) (DT.var 0)))
      (DT.var 1)
  let red := zSep hZ (zPow hZ ω₂)
    (fun p => ∃ a t, E a t ∧ E t ω₂ ∧ p = zPair hZ a t ∧ colour a t) (by
      have body : DS E 3 (fun v => E (v 1) (v 0) ∧ E (v 0) ω₂ ∧ v 2 = zPair hZ (v 1) (v 0) ∧ colour (v 1) (v 0)) :=
        (DS.mem 1 0).and
          ((DT.mem (DT.var 0) (DT.const ω₂)).and
            ((DT.eq (DT.var 2) (DT.comp2 (defT_zPair hZ) (DT.var 1) (DT.var 0))).and
             (DS.comp2 hdef_colour (DT.var 1) (DT.var 0))))
      exact body.exists.exists.of_iff fun _ => by simp)
  have hred : IsRedClass E ω₂ red := by
    intro p hp
    rcases ((mSep hZ).mp hp).2 with ⟨a, t, hat, ht, rfl, _⟩
    exact ⟨a, t, hω₂.1.1.1 t a ht hat, ht, fun h => zIrrefl hZ _ (h ▸ hat), fun _ => mem_zPair hZ⟩
  have isRed_lt : ∀ {a t}, E a t → E t ω₂ → (IsRed E red a t ↔ colour a t) := by
    intro a t hat ht
    constructor
    · rintro ⟨p, hp, hpair⟩
      have hpeq : p = zPair hZ a t := zExt hZ fun z => (hpair z).trans (mem_zPair hZ).symm
      rcases ((mSep hZ).mp hp).2 with ⟨a', t', ha't', _, hpeq', hcol⟩
      have h1 : E a' (zPair hZ a t) := hpeq ▸ hpeq' ▸ (mem_zPair hZ).mpr (Or.inl rfl)
      have h2 : E t' (zPair hZ a t) := hpeq ▸ hpeq' ▸ (mem_zPair hZ).mpr (Or.inr rfl)
      rcases (mem_zPair hZ).mp h1 with h1a | h1t <;> rcases (mem_zPair hZ).mp h2 with h2a | h2t
      · exact False.elim (zIrrefl hZ _ (h1a ▸ h2a ▸ ha't'))
      · rw [h1a, h2t] at hcol; exact hcol
      · exact False.elim (zAsymm hZ hat (h1t ▸ h2a ▸ ha't'))
      · exact False.elim (zIrrefl hZ _ (h1t ▸ h2t ▸ ha't'))
    · intro hcol
      refine ⟨zPair hZ a t, (mSep hZ).mpr ⟨(mem_zPow hZ).mpr fun z hz => ?_, a, t, hat, ht, rfl, hcol⟩,
        fun _ => mem_zPair hZ⟩
      rcases (mem_zPair hZ).mp hz with hza | hzt
      · exact hza ▸ hω₂.1.1.1 t a ht hat
      · exact hzt ▸ ht
  obtain ⟨M, hMsub, ⟨f, hf, hfsurj, hford⟩, color, hcolor⟩ := hPart TD.δ TD.δ_lt red hred
  have hf_lt : ∀ {x y}, E x TD.δ → E y TD.δ → E x y → E (zApp hZ f x) (zApp hZ f y) := fun {x y} hx hy hxy =>
    (hford x y _ _ hx hy (graphValue_zApp hZ hf hx) (graphValue_zApp hZ hf hy)).mp hxy
  obtain ⟨Hemb, hHemb, hHemb_app⟩ := zMkFun hZ (a := zProd hZ ω₁ ω₁) (b := ω₂)
    (t := fun p => zApp hZ f (zApp hZ TD.eH p))
    (DT.comp2 (dTApp hZ) (DT.const f) (DT.comp2 (dTApp hZ) (DT.const TD.eH) (DT.var 0)))
    (fun p hp => hMsub _ (appM hZ hf (appM hZ TD.eH_fun hp)))
  obtain ⟨Temb, hTemb, hTemb_app⟩ := zMkFun hZ (a := zProd hZ ω ω) (b := ω₂)
    (t := fun q => zApp hZ f (zApp hZ TD.eT q))
    (DT.comp2 (dTApp hZ) (DT.const f) (DT.comp2 (dTApp hZ) (DT.const TD.eT) (DT.var 0)))
    (fun q hq => hMsub _ (appM hZ hf (appM hZ TD.eT_fun hq)))
  let S := zRange hZ Hemb (zProd hZ ω₁ ω₁) ω₂
  have hS_ns : ¬ Small (E := E) hZ ω ω₂ S := by
    refine notSmall_blocks1170 hZ hω hω₁ hω₂ A hHemb (fun i j₁ j₂ hi hj12 hj2 => ?_) (fun i₁ i₂ j₁ j₂ hi12 hi2 hj1 hj2 => ?_)
    · have hp1 : E (zOP hZ i j₁) (zProd hZ ω₁ ω₁) := (mProd hZ).mpr ⟨i, j₁, hi, hω₁.1.1.1 j₂ j₁ hj2 hj12, rfl⟩
      have hp2 : E (zOP hZ i j₂) (zProd hZ ω₁ ω₁) := (mProd hZ).mpr ⟨i, j₂, hi, hj2, rfl⟩
      rw [hHemb_app _ hp1, hHemb_app _ hp2]
      exact hf_lt (appM hZ TD.eH_fun hp1) (appM hZ TD.eH_fun hp2) (TD.eH_row i j₁ j₂ hi hj12 hj2)
    · have hp1 : E (zOP hZ i₁ j₁) (zProd hZ ω₁ ω₁) := (mProd hZ).mpr ⟨i₁, j₁, hω₁.1.1.1 i₂ i₁ hi2 hi12, hj1, rfl⟩
      have hp2 : E (zOP hZ i₂ j₂) (zProd hZ ω₁ ω₁) := (mProd hZ).mpr ⟨i₂, j₂, hi2, hj2, rfl⟩
      rw [hHemb_app _ hp1, hHemb_app _ hp2]
      exact hf_lt (appM hZ TD.eH_fun hp1) (appM hZ TD.eH_fun hp2) (TD.eH_sep i₁ i₂ j₁ j₂ hi12 hi2 hj1 hj2)
  have hT_row : ∀ i j₁ j₂, E i ω → E j₁ j₂ → E j₂ ω →
      E (zApp hZ Temb (zOP hZ i j₁)) (zApp hZ Temb (zOP hZ i j₂)) := fun i j₁ j₂ hi hj12 hj2 => by
    have hq1 : E (zOP hZ i j₁) (zProd hZ ω ω) := (mProd hZ).mpr ⟨i, j₁, hi, hω.1.1 j₂ j₁ hj2 hj12, rfl⟩
    have hq2 : E (zOP hZ i j₂) (zProd hZ ω ω) := (mProd hZ).mpr ⟨i, j₂, hi, hj2, rfl⟩
    rw [hTemb_app _ hq1, hTemb_app _ hq2]
    exact hf_lt (appM hZ TD.eT_fun hq1) (appM hZ TD.eT_fun hq2) (TD.eT_row i j₁ j₂ hi hj12 hj2)
  have hT_sep : ∀ i₁ i₂ j₁ j₂, E i₁ i₂ → E i₂ ω → E j₁ ω → E j₂ ω →
      E (zApp hZ Temb (zOP hZ i₁ j₁)) (zApp hZ Temb (zOP hZ i₂ j₂)) := fun i₁ i₂ j₁ j₂ hi12 hi2 hj1 hj2 => by
    have hq1 : E (zOP hZ i₁ j₁) (zProd hZ ω ω) := (mProd hZ).mpr ⟨i₁, j₁, hω.1.1 i₂ i₁ hi2 hi12, hj1, rfl⟩
    have hq2 : E (zOP hZ i₂ j₂) (zProd hZ ω ω) := (mProd hZ).mpr ⟨i₂, j₂, hi2, hj2, rfl⟩
    rw [hTemb_app _ hq1, hTemb_app _ hq2]
    exact hf_lt (appM hZ TD.eT_fun hq1) (appM hZ TD.eT_fun hq2) (TD.eT_sep i₁ i₂ j₁ j₂ hi12 hi2 hj1 hj2)
  have hT_ge0 : ∀ i j, E i ω → E j ω →
      zApp hZ Temb (zOP hZ z0 z0) = zApp hZ Temb (zOP hZ i j) ∨
      E (zApp hZ Temb (zOP hZ z0 z0)) (zApp hZ Temb (zOP hZ i j)) := fun i j hi hj => by
    rcases hω.1.2.2 z0 i hz0 hi with rfl | h0i | hi0
    · rcases hω.1.2.2 z0 j hz0 hj with rfl | h0j | hj0
      · exact Or.inl rfl
      · exact Or.inr (hT_row z0 z0 j hz0 h0j hj)
      · exact False.elim (not_mem_zEmpty hZ j hj0)
    · exact Or.inr (hT_sep z0 i z0 j h0i hi hz0 hj)
    · exact False.elim (not_mem_zEmpty hZ i hi0)
  have hS_sub_M : IsSubset E S M := fun a ha => by
    obtain ⟨p, hp, hgv⟩ := ((mem_zRange hZ hHemb).mp ha)
    rw [← hgv, hHemb_app p hp]
    exact appM hZ hf (appM hZ TD.eH_fun hp)
  have hS_lt_T0 : IsSubset E S (zApp hZ Temb (zOP hZ z0 z0)) := fun a ha => by
    obtain ⟨p, hp, hgv⟩ := ((mem_zRange hZ hHemb).mp ha)
    obtain ⟨i, j, hi, hj, rfl⟩ := (mProd hZ).mp hp
    rw [← hgv, hHemb_app _ hp, hTemb_app _ ((mProd hZ).mpr ⟨z0, z0, hz0, hz0, rfl⟩)]
    exact hf_lt (appM hZ TD.eH_fun hp) (appM hZ TD.eT_fun ((mProd hZ).mpr ⟨z0, z0, hz0, hz0, rfl⟩))
      (TD.between i j z0 z0 hi hj hz0 hz0)
  obtain ⟨B, hBS, hB_ns, Pfun, Rfun, hPfun, hRfun, hjoint⟩ := W.joint Temb S hTemb hT_ge0 hS_lt_T0 hS_ns
  let t0 := zApp hZ Temb (zOP hZ z0 z0)
  have ht0 : E t0 ω₂ := appM hZ hTemb ((mProd hZ).mpr ⟨z0, z0, hz0, hz0, rfl⟩)
  have hB_lt_t0 : IsSubset E B t0 := fun a ha => hS_lt_T0 a (hBS a ha)
  have hB_sub_M : IsSubset E B M := fun a ha => hS_sub_M a (hBS a ha)
  let Rfin (q : ℕ) : ℕ := zToFinset hZ ω₁ (zApp hZ Rfun q)
  have hdef_Rfin : DT E 1 (fun v => Rfin (v 0)) :=
    DT.comp1 (defT_zToFinset hZ (ω₁ := ω₁)) (DT.comp2 (dTApp hZ) (DT.const Rfun) (DT.var 0))
  let Trow (n : ℕ) : ℕ :=
    zSep hZ (zProd hZ ω ω₂) (fun p => ∃ i, E i ω ∧ p = zOP hZ i (zApp hZ Temb (zOP hZ n i))) (by
      exact ((DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
          (DT.comp2 (dTApp hZ) (DT.const Temb) (DT.comp2 (dTOP hZ) (DT.const n) (DT.var 0)))))).exists.of_iff
        fun _ => by simp)
  have hdef_Trow : DT E 1 (fun v => Trow (v 0)) :=
    DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const (zProd hZ ω ω₂))).and
      (((DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
          (DT.comp2 (dTApp hZ) (DT.const Temb) (DT.comp2 (dTOP hZ) (DT.var 2) (DT.var 0)))))).exists)).of_iff
      fun _ => by simp [Trow, mSep hZ])
  have hTrow_spec : ∀ n, E n ω →
      IsFunction E (Trow n) ω (zApp hZ Temb (zOP hZ (zSucc hZ n) z0)) ∧
      ∀ i, E i ω → zApp hZ (Trow n) i = zApp hZ Temb (zOP hZ n i) := fun n hn => by
    have hsn := zSucc_mem_omega hZ hω hn
    have hf' : IsFunction E (Trow n) ω (zApp hZ Temb (zOP hZ (zSucc hZ n) z0)) := by
      refine ⟨fun p hp => ?_, fun i hi => ?_⟩
      · rcases ((mSep hZ).mp hp).2 with ⟨i, hi, rfl⟩
        exact ⟨i, _, hi, hT_sep n (zSucc hZ n) i z0 ((mSucc hZ).mpr (Or.inr rfl)) hsn hi hz0, isOPair_zOPair hZ _ _⟩
      · have hy := hT_sep n (zSucc hZ n) i z0 ((mSucc hZ).mpr (Or.inr rfl)) hsn hi hz0
        have hy2 := appM hZ hTemb ((mProd hZ).mpr ⟨n, i, hn, hi, rfl⟩)
        refine ⟨_, ⟨hy, (gvIff hZ).mpr ((mSep hZ).mpr ⟨(mProd hZ).mpr ⟨i, _, hi, hy2, rfl⟩, i, hi, rfl⟩)⟩, ?_⟩
        rintro y ⟨_, hgv⟩
        rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨i', _, heq⟩
        obtain ⟨rfl, rfl⟩ := opInj hZ heq; rfl
    exact ⟨hf', fun i hi => zApp_eq hZ hf' hi ((gvIff hZ).mpr ((mSep hZ).mpr
      ⟨(mProd hZ).mpr ⟨i, _, hi, appM hZ hTemb ((mProd hZ).mpr ⟨n, i, hn, hi, rfl⟩), rfl⟩, i, hi, rfl⟩))⟩
  let fixedTest (n : ℕ) : ℕ :=
    zSep hZ (zProd hZ ω FinTag)
      (fun p => ∃ i, E i ω ∧ p = zOP hZ i (marksOf hZ ω₁ (zApp hZ D.H (zApp hZ Temb (zOP hZ n i))) (Rfin (zOP hZ n i)))) (by
        exact ((DT.mem (DT.var 0) (DT.const ω)).and
          (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
            (DT.comp2 (defT_marksOf hZ (ω₁ := ω₁))
              (DT.comp2 (dTApp hZ) (DT.const D.H)
                (DT.comp2 (dTApp hZ) (DT.const Temb) (DT.comp2 (dTOP hZ) (DT.const n) (DT.var 0))))
              (DT.comp1 hdef_Rfin (DT.comp2 (dTOP hZ) (DT.const n) (DT.var 0))))))).exists.of_iff
          fun _ => by simp)
  have hdef_fixedTest : DT E 1 (fun v => fixedTest (v 0)) :=
    DT.of_mem_iff hZ (((DT.mem (DT.var 0) (DT.const (zProd hZ ω FinTag))).and
      (((DT.mem (DT.var 0) (DT.const ω)).and
        (DT.eq (DT.var 1) (DT.comp2 (dTOP hZ) (DT.var 0)
          (DT.comp2 (defT_marksOf hZ (ω₁ := ω₁))
            (DT.comp2 (dTApp hZ) (DT.const D.H)
              (DT.comp2 (dTApp hZ) (DT.const Temb) (DT.comp2 (dTOP hZ) (DT.var 2) (DT.var 0))))
            (DT.comp1 hdef_Rfin (DT.comp2 (dTOP hZ) (DT.var 2) (DT.var 0))))))).exists)).of_iff
      fun _ => by simp [fixedTest, mSep hZ])
  have hfixedTest_spec : ∀ n, E n ω →
      IsFunction E (fixedTest n) ω FinTag ∧
      ∀ i, E i ω → zApp hZ (fixedTest n) i = marksOf hZ ω₁ (zApp hZ D.H (zApp hZ Temb (zOP hZ n i))) (Rfin (zOP hZ n i)) :=
    fun n hn => by
    have hval : ∀ i, E i ω → E (marksOf hZ ω₁ (zApp hZ D.H (zApp hZ Temb (zOP hZ n i))) (Rfin (zOP hZ n i))) FinTag :=
      fun i hi => marksOf_mem_finTag hZ hω
        (D.H_fun _ (appM hZ hTemb ((mProd hZ).mpr ⟨n, i, hn, hi, rfl⟩)))
        (zToFinset_mem hZ hω (appM hZ hRfun ((mProd hZ).mpr ⟨n, i, hn, hi, rfl⟩)))
    have hf' : IsFunction E (fixedTest n) ω FinTag := by
      refine ⟨fun p hp => ?_, fun i hi => ?_⟩
      · obtain ⟨i, y, hi, hy, rfl⟩ := (mProd hZ).mp ((mSep hZ).mp hp).1; exact ⟨i, y, hi, hy, isOPair_zOPair hZ i y⟩
      · refine ⟨_, ⟨hval i hi, (gvIff hZ).mpr ((mSep hZ).mpr ⟨(mProd hZ).mpr ⟨i, _, hi, hval i hi, rfl⟩, i, hi, rfl⟩)⟩, ?_⟩
        rintro y ⟨_, hgv⟩
        rcases ((mSep hZ).mp ((gvIff hZ).mp hgv)).2 with ⟨i', _, heq⟩
        obtain ⟨rfl, rfl⟩ := opInj hZ heq; rfl
    exact ⟨hf', fun i hi => zApp_eq hZ hf' hi ((gvIff hZ).mpr ((mSep hZ).mpr
      ⟨(mProd hZ).mpr ⟨i, _, hi, hval i hi, rfl⟩, i, hi, rfl⟩))⟩
  have hgrid_cnt : IsCountable (E := E) ω (zProd hZ ω ω) := exists_zPairNat hZ hω A
  let Rall := zSep hZ ω₁ (fun v => ∃ q, E q (zProd hZ ω ω) ∧ E v (Rfin q)) (by
    exact ((DT.mem (DT.var 0) (DT.const (zProd hZ ω ω))).and
      (DT.mem (DT.var 1) (DT.comp1 hdef_Rfin (DT.var 0)))).exists.of_iff fun _ => by simp)
  obtain ⟨famR, hfamR, hfamR_cnt⟩ := countable_image hZ hω hω₁ hω₂ hgrid_cnt (t := Rfin) hdef_Rfin
  have hRall_cnt : IsCountable (E := E) ω Rall := by
    refine zInj_comp hZ (zInj_of_subset hZ (b := zUnion hZ famR) fun v hv => ?_)
      (countable_union hZ hω hω₁ hω₂ A hfamR_cnt fun s hs => ?_)
    · obtain ⟨_, q, hq, hvq⟩ := (mSep hZ).mp hv
      exact (mem_zUnion hZ).mpr ⟨Rfin q, (hfamR _).mpr ⟨q, hq, rfl⟩, hvq⟩
    · obtain ⟨q, hq, rfl⟩ := (hfamR s).mp hs
      obtain ⟨_, n, hn, hbn⟩ := (mem_finsetOf hZ).mp (zToFinset_mem hZ hω (appM hZ hRfun hq))
      exact zInj_comp hZ (zInj_of_bij hZ (zBij_symm hZ hbn)) (zInj_of_subset hZ fun k hk => hω.1.1 n k hn hk)
  obtain ⟨b₁, hb₁, hb₁_gt⟩ := upper_bound_countable hZ hω hω₁ hω₂ A hRall_cnt (DT.var 0)
    (fun v hv => ((mSep hZ).mp hv).1)
  let G2 := zProd hZ (zProd hZ ω ω) (zProd hZ ω ω)
  let GrowWits (pq : ℕ) : ℕ :=
    zSep hZ ω₁ (fun b => E (zApp hZ Temb (zFst hZ pq)) (zApp hZ Temb (zSnd hZ pq)) →
      ∀ v, E v ω₁ → (b = v ∨ E b v) → E (zApp hZ (zApp hZ D.H (zApp hZ Temb (zFst hZ pq))) v)
        (zApp hZ (zApp hZ D.H (zApp hZ Temb (zSnd hZ pq))) v)) (by
      have hv : DS E 1 (fun v => ∀ w, E w ω₁ → (v 0 = w ∨ E (v 0) w) →
          E (zApp hZ (zApp hZ D.H (zApp hZ Temb (zFst hZ pq))) w)
            (zApp hZ (zApp hZ D.H (zApp hZ Temb (zSnd hZ pq))) w)) :=
        (DS.forall (((DT.mem (DT.var 0) (DT.const ω₁)).and
          ((DS.eq 1 0).or (DS.mem 1 0))).imp
          (DT.mem
            (DT.comp2 (dTApp hZ) (DT.const (zApp hZ D.H (zApp hZ Temb (zFst hZ pq)))) (DT.var 0))
            (DT.comp2 (dTApp hZ) (DT.const (zApp hZ D.H (zApp hZ Temb (zSnd hZ pq)))) (DT.var 0))))).of_iff
          fun _ => by simp [and_imp]
      exact (DT.mem (DT.const (zApp hZ Temb (zFst hZ pq))) (DT.const (zApp hZ Temb (zSnd hZ pq)))).imp hv)
  have hdef_GW : DT E 1 (fun v => GrowWits (v 0)) := by
    refine DT.of_mem_iff hZ ?_
    have hv : DS E 2 (fun v => ∀ w, E w ω₁ → (v 0 = w ∨ E (v 0) w) →
        E (zApp hZ (zApp hZ D.H (zApp hZ Temb (zFst hZ (v 1)))) w)
          (zApp hZ (zApp hZ D.H (zApp hZ Temb (zSnd hZ (v 1)))) w)) :=
      (DS.forall (((DT.mem (DT.var 0) (DT.const ω₁)).and
        ((DS.eq 1 0).or (DS.mem 1 0))).imp
        (DT.mem
          (DT.comp2 (dTApp hZ) (DT.comp2 (dTApp hZ) (DT.const D.H)
            (DT.comp2 (dTApp hZ) (DT.const Temb) (DT.comp1 (defT_zFst hZ) (DT.var 2)))) (DT.var 0))
          (DT.comp2 (dTApp hZ) (DT.comp2 (dTApp hZ) (DT.const D.H)
            (DT.comp2 (dTApp hZ) (DT.const Temb) (DT.comp1 (defT_zSnd hZ) (DT.var 2)))) (DT.var 0))))).of_iff
        fun _ => by simp [and_imp]
    exact ((DT.mem (DT.var 0) (DT.const ω₁)).and
      ((DT.mem (DT.comp2 (dTApp hZ) (DT.const Temb) (DT.comp1 (defT_zFst hZ) (DT.var 1)))
        (DT.comp2 (dTApp hZ) (DT.const Temb) (DT.comp1 (defT_zSnd hZ) (DT.var 1)))).imp hv)).of_iff
      fun _ => by simp [GrowWits, mSep hZ]
  obtain ⟨chG, _, _, hchG_mem⟩ := zChooseFam hZ (a := G2) (F := GrowWits) hdef_GW fun pq hpq => by
    obtain ⟨q₁, q₂, hq₁, hq₂, rfl⟩ := (mProd hZ).mp hpq
    by_cases hlt : E (zApp hZ Temb q₁) (zApp hZ Temb q₂)
    · obtain ⟨b, hb, hgt⟩ := D.grow _ _ hlt (appM hZ hTemb hq₂)
      exact ⟨b, (mSep hZ).mpr ⟨hb, fun _ => by simpa only [zFst_op hZ, zSnd_op hZ] using hgt⟩⟩
    · exact ⟨b₁, (mSep hZ).mpr ⟨hb₁, fun h => by simp only [zFst_op hZ, zSnd_op hZ] at h; exact False.elim (hlt h)⟩⟩
  obtain ⟨b₂, hb₂, hb₂_gt⟩ := upper_bound_countable hZ hω hω₁ hω₂ A
    (countable_prod hZ hω hω₁ hω₂ A hgrid_cnt hgrid_cnt)
    (DT.comp2 (dTApp hZ) (DT.const chG) (DT.var 0))
    (fun pq hpq => ((mSep hZ).mp (hchG_mem pq hpq)).1)
  let GuardWits (n : ℕ) : ℕ :=
    zSep hZ ω₁ (fun b => ∀ y, E y ω₁ → (b = y ∨ E b y) → ∀ p, E p (finsetOf hZ ω (zSucc hZ y)) →
      E (zApp hZ D.code (testUnion hZ ω ω₁ (fixedTest n) D.H (Trow n) p))
        (zApp hZ (zApp hZ D.H (zApp hZ Temb (zOP hZ (zSucc hZ n) z0))) y)) (by
      have hp : DS E 2 (fun v => ∀ p, E p (finsetOf hZ ω (zSucc hZ (v 0))) →
          E (zApp hZ D.code (testUnion hZ ω ω₁ (fixedTest n) D.H (Trow n) p))
            (zApp hZ (zApp hZ D.H (zApp hZ Temb (zOP hZ (zSucc hZ n) z0))) (v 0))) :=
        (DS.forall ((DS.comp2 (def_InFinSucc hZ (ω := ω)) (DT.var 0) (DT.var 1)).imp
          (DT.mem
            (DT.comp2 (dTApp hZ) (DT.const D.code)
              (DT.comp4 (defT_testUnion hZ (ω := ω) (ω₁ := ω₁))
                (DT.const (fixedTest n)) (DT.const D.H) (DT.const (Trow n)) (DT.var 0)))
            (DT.comp2 (dTApp hZ) (DT.const (zApp hZ D.H (zApp hZ Temb (zOP hZ (zSucc hZ n) z0))))
              (DT.var 1))))).of_iff fun _ => by simp [InFinSucc]
      exact (DS.forall (((DT.mem (DT.var 0) (DT.const ω₁)).and
        ((DS.eq 1 0).or (DS.mem 1 0))).imp hp)).of_iff fun _ => by simp [and_imp])
  have hdef_GuW : DT E 1 (fun v => GuardWits (v 0)) := by
    refine DT.of_mem_iff hZ ?_
    have hp : DS E 3 (fun v => ∀ p, E p (finsetOf hZ ω (zSucc hZ (v 0))) →
        E (zApp hZ D.code (testUnion hZ ω ω₁ (fixedTest (v 2)) D.H (Trow (v 2)) p))
          (zApp hZ (zApp hZ D.H (zApp hZ Temb (zOP hZ (zSucc hZ (v 2)) z0))) (v 0))) :=
      (DS.forall ((DS.comp2 (def_InFinSucc hZ (ω := ω)) (DT.var 0) (DT.var 1)).imp
        (DT.mem
          (DT.comp2 (dTApp hZ) (DT.const D.code)
            (DT.comp4 (defT_testUnion hZ (ω := ω) (ω₁ := ω₁))
              (DT.comp1 hdef_fixedTest (DT.var 3)) (DT.const D.H)
              (DT.comp1 hdef_Trow (DT.var 3)) (DT.var 0)))
          (DT.comp2 (dTApp hZ)
            (DT.comp2 (dTApp hZ) (DT.const D.H)
              (DT.comp2 (dTApp hZ) (DT.const Temb)
                (DT.comp2 (dTOP hZ) (DT.comp1 (defT_zSucc hZ) (DT.var 3)) (DT.const z0))))
            (DT.var 1))))).of_iff fun _ => by simp [InFinSucc]
    have hall : DS E 2 (fun v => ∀ y, E y ω₁ → (v 0 = y ∨ E (v 0) y) → ∀ p, E p (finsetOf hZ ω (zSucc hZ y)) →
        E (zApp hZ D.code (testUnion hZ ω ω₁ (fixedTest (v 1)) D.H (Trow (v 1)) p))
          (zApp hZ (zApp hZ D.H (zApp hZ Temb (zOP hZ (zSucc hZ (v 1)) z0))) y)) :=
      (DS.forall (((DT.mem (DT.var 0) (DT.const ω₁)).and
        ((DS.eq 1 0).or (DS.mem 1 0))).imp hp)).of_iff fun _ => by simp [and_imp]
    exact ((DT.mem (DT.var 0) (DT.const ω₁)).and hall).of_iff fun _ => by simp [GuardWits, mSep hZ]
  obtain ⟨chGu, _, _, hchGu_mem⟩ := zChooseFam hZ (a := ω) (F := GuardWits) hdef_GuW fun n hn => by
    obtain ⟨b, hb, hgt⟩ := D.guard (zApp hZ Temb (zOP hZ (zSucc hZ n) z0)) (Trow n) (fixedTest n)
      (appM hZ hTemb ((mProd hZ).mpr ⟨zSucc hZ n, z0, zSucc_mem_omega hZ hω hn, hz0, rfl⟩))
      (hTrow_spec n hn).1 (hfixedTest_spec n hn).1
    exact ⟨b, (mSep hZ).mpr ⟨hb, hgt⟩⟩
  obtain ⟨b₃, hb₃, hb₃_gt⟩ := upper_bound_countable hZ hω hω₁ hω₂ A (zInj_refl hZ ω)
    (DT.comp2 (dTApp hZ) (DT.const chGu) (DT.var 0))
    (fun n hn => ((mSep hZ).mp (hchGu_mem n hn)).1)
  let b12 := if E b₁ b₂ then b₂ else b₁
  let b := if E b12 b₃ then b₃ else b12
  have hb12 : E b12 ω₁ := by by_cases h : E b₁ b₂ <;> simp [b12, h, hb₁, hb₂]
  have hb : E b ω₁ := by by_cases h : E b12 b₃ <;> simp [b, h, hb12, hb₃]
  have ord_le_trans : ∀ {x y z}, E x ω₁ → E y ω₁ → E z ω₁ → (x = y ∨ E x y) → (y = z ∨ E y z) → (x = z ∨ E x z) := by
    intro x y z _ _ hz hxy hyz
    rcases hxy with rfl | h1; · exact hyz
    rcases hyz with rfl | h2; · exact Or.inr h1
    exact Or.inr (hω₁.1.1.2.1 z hz y x h2 h1)
  have hb_ge1 : b₁ = b ∨ E b₁ b := by
    have h1 : b₁ = b12 ∨ E b₁ b12 := by
      by_cases h : E b₁ b₂
      · simp [b12, h]
      · simp [b12, h]
    have h2 : b12 = b ∨ E b12 b := by
      by_cases h : E b12 b₃
      · simp [b, h]
      · simp [b, h]
    exact ord_le_trans hb₁ hb12 hb h1 h2
  have hb_ge2 : b₂ = b ∨ E b₂ b := by
    have h1 : b₂ = b12 ∨ E b₂ b12 := by
      by_cases h : E b₁ b₂; · simp [b12, h]
      · simp only [b12, if_neg h]
        rcases hω₁.1.1.2.2 b₁ b₂ hb₁ hb₂ with rfl | h12 | h21
        · exact Or.inl rfl
        · exact False.elim (h h12)
        · exact Or.inr h21
    have h2 : b12 = b ∨ E b12 b := by by_cases h : E b12 b₃ <;> simp [b, h]
    exact ord_le_trans hb₂ hb12 hb h1 h2
  have hb_ge3 : b₃ = b ∨ E b₃ b := by
    by_cases h : E b12 b₃; · simp [b, h]
    · simp only [b, if_neg h]
      rcases hω₁.1.1.2.2 b12 b₃ hb12 hb₃ with rfl | h1 | h2
      · exact Or.inl rfl
      · exact False.elim (h h1)
      · exact Or.inr h2
  obtain ⟨ξ, hξ, hbξ, hbig⟩ := W.large t0 B b ht0 hB_lt_t0 hB_ns hb
  have hready_suffix : ∀ q v, E q (zProd hZ ω ω) → E v (Rfin q) → E v ξ := fun q v hq hv => by
    have hv_ω1 : E v ω₁ := ((mem_finsetOf hZ).mp (zToFinset_mem hZ hω (appM hZ hRfun hq))).1 v hv
    have hv_b1 : E v b₁ := hb₁_gt v ((mSep hZ).mpr ⟨hv_ω1, q, hq, hv⟩)
    rcases ord_le_trans hb₁ hb hξ hb_ge1 hbξ with rfl | hlt; · exact hv_b1
    · exact hω₁.1.1.2.1 ξ hξ b₁ v hlt hv_b1
  have hready_growth : ∀ v q₁ q₂, E v ω₁ → (ξ = v ∨ E ξ v) → E q₁ (zProd hZ ω ω) → E q₂ (zProd hZ ω ω) →
      E (zApp hZ Temb q₁) (zApp hZ Temb q₂) →
      E (zApp hZ (zApp hZ D.H (zApp hZ Temb q₁)) v) (zApp hZ (zApp hZ D.H (zApp hZ Temb q₂)) v) :=
    fun v q₁ q₂ hv hξv hq₁ hq₂ hlt => by
      have hpq : E (zOP hZ q₁ q₂) G2 := (mProd hZ).mpr ⟨q₁, q₂, hq₁, hq₂, rfl⟩
      have hch := (mSep hZ).mp (hchG_mem _ hpq)
      have hle_b2 : E (zApp hZ chG (zOP hZ q₁ q₂)) b₂ := hb₂_gt _ hpq
      have hle_v : zApp hZ chG (zOP hZ q₁ q₂) = v ∨ E (zApp hZ chG (zOP hZ q₁ q₂)) v :=
        ord_le_trans hch.1 hb₂ hv (Or.inr hle_b2) (ord_le_trans hb₂ hξ hv (ord_le_trans hb₂ hb hξ hb_ge2 hbξ) hξv)
      have hres := hch.2 (by simpa only [zFst_op hZ, zSnd_op hZ] using hlt) v hv hle_v
      simpa only [zFst_op hZ, zSnd_op hZ] using hres
  have hready_guard : ∀ y n p, E y ω₁ → (ξ = y ∨ E ξ y) → E n ω → E p (finsetOf hZ ω (zSucc hZ y)) →
      E (zApp hZ D.code (testUnion hZ ω ω₁ (fixedTest n) D.H (Trow n) p))
        (zApp hZ (zApp hZ D.H (zApp hZ Temb (zOP hZ (zSucc hZ n) z0))) y) := fun y n p hy hξy hn hp => by
    have hch := (mSep hZ).mp (hchGu_mem n hn)
    have hle_y : zApp hZ chGu n = y ∨ E (zApp hZ chGu n) y :=
      ord_le_trans hch.1 hb₃ hy (Or.inr (hb₃_gt n hn)) (ord_le_trans hb₃ hξ hy (ord_le_trans hb₃ hb hξ hb_ge3 hbξ) hξy)
    exact hch.2 y hy hle_y p hp
  obtain ⟨r, hr, hr_gt⟩ := upper_bound_countable hZ hω hω₁ hω₂ A
    (countable_prod hZ hω hω₁ hω₂ A hgrid_cnt (countable_succ_of_lt_omega1 hZ hω hω₁ hω₂ hξ))
    (t := fun qv => zApp hZ (zApp hZ D.H (zApp hZ Temb (zFst hZ qv))) (zSnd hZ qv))
    (DT.comp2 (dTApp hZ)
      (DT.comp2 (dTApp hZ) (DT.const D.H)
        (DT.comp2 (dTApp hZ) (DT.const Temb) (DT.comp1 (defT_zFst hZ) (DT.var 0))))
      (DT.comp1 (defT_zSnd hZ) (DT.var 0)))
    (fun qv hqv => by
      obtain ⟨q, v, hq, hv, hqveq⟩ := (mProd hZ).mp hqv; subst hqveq
      rw [zFst_op hZ, zSnd_op hZ]
      have hv1 : E v ω₁ := by rcases (mSucc hZ).mp hv with h | rfl; exact hω₁.1.1.1 ξ v hξ h; exact hξ
      exact appM hZ (D.H_fun _ (appM hZ hTemb hq)) hv1)
  have hex_row : ∃ a, E a B ∧ lMem hZ ξ (zApp hZ (zApp hZ W.W t0) a) ∧
      ¬ (∀ v, lMem hZ v (zApp hZ (zApp hZ W.W t0) a) → v = r ∨ E v r) := by
    by_contra h; push Not at h
    apply hbig
    refine zInj_comp hZ (zInj_of_subset hZ fun a ha => ?_) (W.low t0 r ht0 hr)
    obtain ⟨haB, hξa⟩ := (mSep hZ).mp ha
    exact (mSep hZ).mpr ⟨hB_lt_t0 a haB, h a haB hξa⟩
  obtain ⟨a, haB, hξ_mem, hhigh⟩ := hex_row
  have hP_fin : E (zToFinset hZ ω₁ (zApp hZ Pfun a)) (finsetOf hZ ω ω₁) :=
    zToFinset_mem hZ hω (appM hZ hPfun haB)
  let P := zToFinset hZ ω₁ (zApp hZ Pfun a)
  have hP_sub : IsSubset E P ω₁ := ((mem_finsetOf hZ).mp hP_fin).1
  have hword_eq : ∀ i j, E i ω → E j ω →
      zToFinset hZ ω₁ (zApp hZ (zApp hZ W.W (zApp hZ Temb (zOP hZ i j))) a) =
      zBUnion hZ P (Rfin (zOP hZ i j)) := fun i j hi hj => by
    rw [hjoint a i j haB hi hj]
    exact zToFinset_append hZ hω A (appM hZ hPfun haB)
      (appM hZ hRfun ((mProd hZ).mpr ⟨i, j, hi, hj, rfl⟩)) hω₁ hω₂
  have hξ_P : E ξ P := by
    have h0 := hword_eq z0 z0 hz0 hz0
    have hmem0 : E ξ (zToFinset hZ ω₁ (zApp hZ (zApp hZ W.W t0) a)) :=
      (mem_zToFinset hZ (appM hZ (W.W_fun t0 ht0) (hω₂.1.1.1 t0 a ht0 (hB_lt_t0 a haB)))).mpr hξ_mem
    rw [h0, mem_zBUnion hZ] at hmem0
    exact hmem0.resolve_right fun h => zIrrefl hZ ξ (hready_suffix _ ξ ((mProd hZ).mpr ⟨z0, z0, hz0, hz0, rfl⟩) h)
  obtain ⟨hm_P, hm_max⟩ := zMax_spec hZ hω hω₁.1.1 ((mem_finsetOf hZ).mp hP_fin).2 hP_sub ⟨ξ, hξ_P⟩
  let m := zMax hZ P
  have hm_ω1 : E m ω₁ := hP_sub m hm_P
  have hr_lt_m : E r m := by
    by_contra hnot
    have hm_le_r : m = r ∨ E m r := by
      rcases hω₁.1.1.2.2 m r hm_ω1 hr with h | h | h; exact Or.inl h; exact Or.inr h; exact False.elim (hnot h)
    apply hhigh; intro v hv
    have hmem0 : E v (zToFinset hZ ω₁ (zApp hZ (zApp hZ W.W t0) a)) :=
      (mem_zToFinset hZ (appM hZ (W.W_fun t0 ht0) (hω₂.1.1.1 t0 a ht0 (hB_lt_t0 a haB)))).mpr hv
    rw [hword_eq z0 z0 hz0 hz0, mem_zBUnion hZ] at hmem0
    rcases hmem0 with hvP | hvR
    · exact ord_le_trans (hP_sub v hvP) hm_ω1 hr (hm_max v hvP) hm_le_r
    · have hv_lt_ξ := hready_suffix _ v ((mProd hZ).mpr ⟨z0, z0, hz0, hz0, rfl⟩) hvR
      have hv_le_m := ord_le_trans (hω₁.1.1.1 ξ v hξ hv_lt_ξ) hξ hm_ω1 (Or.inr hv_lt_ξ) (hm_max ξ hξ_P)
      exact ord_le_trans (hω₁.1.1.1 ξ v hξ hv_lt_ξ) hm_ω1 hr hv_le_m hm_le_r
  have hsmall : ∀ q v, E q (zProd hZ ω ω) → (v = ξ ∨ E v ξ) →
      E (zApp hZ (zApp hZ D.H (zApp hZ Temb q)) v) m := fun q v hq hvξ => by
    have hv_s : E v (zSucc hZ ξ) := by rcases hvξ with rfl | h; exact (mSucc hZ).mpr (Or.inr rfl); exact (mSucc hZ).mpr (Or.inl h)
    have hlt_r := hr_gt (zOP hZ q v) ((mProd hZ).mpr ⟨q, v, hq, hv_s, rfl⟩)
    simp only [zFst_op hZ, zSnd_op hZ] at hlt_r
    exact hω₁.1.1.2.1 m hm_ω1 r _ hr_lt_m hlt_r
  have hF_dec : ∀ n₁ n₂ i j, E n₁ n₂ → E n₂ ω → E i ω → E j ω →
      IsSubset E (active m (zApp hZ Temb (zOP hZ n₂ j)) P) (active m (zApp hZ Temb (zOP hZ n₁ i)) P) :=
    fun n₁ n₂ i j h12 hn₂ hi hj v hv => by
      obtain ⟨hvP, hvle⟩ := (mSep hZ).mp hv
      have hv1 := hP_sub v hvP
      refine (mSep hZ).mpr ⟨hvP, ?_⟩
      rcases hω₁.1.1.2.2 v ξ hv1 hξ with rfl | hvξ | hξv
      · exact Or.inr (hsmall _ v ((mProd hZ).mpr ⟨n₁, i, hω.1.1 n₂ n₁ hn₂ h12, hi, rfl⟩) (Or.inl rfl))
      · exact Or.inr (hsmall _ v ((mProd hZ).mpr ⟨n₁, i, hω.1.1 n₂ n₁ hn₂ h12, hi, rfl⟩) (Or.inr hvξ))
      · have hlt := hready_growth v (zOP hZ n₁ i) (zOP hZ n₂ j) hv1 (Or.inr hξv)
          ((mProd hZ).mpr ⟨n₁, i, hω.1.1 n₂ n₁ hn₂ h12, hi, rfl⟩) ((mProd hZ).mpr ⟨n₂, j, hn₂, hj, rfl⟩)
          (hT_sep n₁ n₂ i j h12 hn₂ hi hj)
        rcases hvle with heq | hlt2
        · exact Or.inr (heq ▸ hlt)
        · exact Or.inr (hω₁.1.1.2.1 m hm_ω1 _ _ hlt2 hlt)
  have hF_fin : ∀ n i, E n ω → E i ω →
      ∃ c, E c ω ∧ HasBijection E c (active m (zApp hZ Temb (zOP hZ n i)) P) := fun n i _ _ => by
    obtain ⟨cP, hcP, hbP⟩ := ((mem_finsetOf hZ).mp hP_fin).2
    obtain ⟨c, hc, _, hbc⟩ := zFin_subset hZ hω hcP hbP (fun v hv => ((mSep hZ).mp hv).1)
    exact ⟨c, hc, hbc⟩
  have hex_c : ∃ c, E c ω ∧ ∃ k, E k ω ∧ HasBijection E c (active m (zApp hZ Temb (zOP hZ k z0)) P) := by
    obtain ⟨c, hc, hbc⟩ := hF_fin z0 z0 hz0 hz0; exact ⟨c, hc, z0, hz0, hbc⟩
  obtain ⟨c_min, hc_min, ⟨k, hk, hbk⟩, hmin_c⟩ := ord_min hZ hω.1
    (P := fun c => ∃ k, E k ω ∧ HasBijection E c (active m (zApp hZ Temb (zOP hZ k z0)) P))
    (((DT.mem (DT.var 0) (DT.const ω)).and
      (DS.comp2 (def_HasBijection (E := E)) (DT.var 1)
        (DT.comp3 hdef_active (DT.const m)
          (DT.comp2 (dTApp hZ) (DT.const Temb) (DT.comp2 (dTOP hZ) (DT.var 0) (DT.const z0)))
          (DT.const P)))).exists.of_iff fun _ => by simp) hex_c
  let n := zSucc hZ k
  have hn : E n ω := zSucc_mem_omega hZ hω hk
  have hsn : E (zSucc hZ n) ω := zSucc_mem_omega hZ hω hn
  have hstable : ∀ i, E i ω →
      active m (zApp hZ Temb (zOP hZ n i)) P = active m (zApp hZ Temb (zOP hZ (zSucc hZ n) z0)) P := fun i hi => by
    obtain ⟨c1, hc1, hb1⟩ := hF_fin n i hn hi
    obtain ⟨c2, hc2, hb2⟩ := hF_fin (zSucc hZ n) z0 hsn hz0
    have hsub1 : IsSubset E (active m (zApp hZ Temb (zOP hZ (zSucc hZ n) z0)) P)
        (active m (zApp hZ Temb (zOP hZ n i)) P) := hF_dec n (zSucc hZ n) i z0 ((mSucc hZ).mpr (Or.inr rfl)) hsn hi hz0
    have hsub2 : IsSubset E (active m (zApp hZ Temb (zOP hZ n i)) P)
        (active m (zApp hZ Temb (zOP hZ k z0)) P) := hF_dec k n z0 i ((mSucc hZ).mpr (Or.inr rfl)) hn hz0 hi
    obtain ⟨c1', hc1', hc1'_le, hb1'⟩ := zFin_subset hZ hω hc_min hbk hsub2
    have h1eq : c1 = c1' := zFin_card_unique hZ hω hc1 hc1' hb1 hb1'
    obtain ⟨c2', hc2', hc2'_le, hb2'⟩ := zFin_subset hZ hω hc1 hb1 hsub1
    have h2eq : c2 = c2' := zFin_card_unique hZ hω hc2 hc2' hb2 hb2'
    have hc_le_c2 : c_min = c2 ∨ E c_min c2 := hmin_c c2 hc2 ⟨zSucc hZ n, hsn, hb2⟩
    have hc2_eq_c1 : c2 = c1 := by
      rw [← h1eq] at hc1'_le
      rw [← h2eq] at hc2'_le
      rcases hc2'_le with heq21 | h21; · exact heq21
      rcases hc1'_le with heq1m | h1m
      · rw [heq1m] at h21
        rcases hc_le_c2 with heqmc | hmc; · rw [heqmc] at h21; exact False.elim (zIrrefl hZ _ h21)
        exact False.elim (zAsymm hZ h21 hmc)
      · have h2m : E c2 c_min := hω.1.2.1 c_min hc_min c1 c2 h1m h21
        rcases hc_le_c2 with heqmc | hmc; · rw [heqmc] at h2m; exact False.elim (zIrrefl hZ _ h2m)
        exact False.elim (zAsymm hZ h2m hmc)
    exact (zFin_eq_of_subset_card hZ hω hc1 (hc2_eq_c1 ▸ hb2) hb1 hsub1).symm
  let Act := active m (zApp hZ Temb (zOP hZ (zSucc hZ n) z0)) P
  have hAct_sub_P : IsSubset E Act P := fun v hv => ((mSep hZ).mp hv).1
  have hAct_fin : E Act (finsetOf hZ ω ω₁) := by
    obtain ⟨c, hc, hbc⟩ := hF_fin (zSucc hZ n) z0 hsn hz0
    exact (mem_finsetOf hZ).mpr ⟨fun v hv => hP_sub v (hAct_sub_P v hv), c, hc, hbc⟩
  have hξ_Act : E ξ Act := (mSep hZ).mpr ⟨hξ_P, Or.inr (hsmall _ ξ ((mProd hZ).mpr ⟨zSucc hZ n, z0, hsn, hz0, rfl⟩) (Or.inl rfl))⟩
  obtain ⟨hy_Act, hy_max⟩ := zMax_spec hZ hω hω₁.1.1 ((mem_finsetOf hZ).mp hAct_fin).2 (fun v hv => hP_sub v (hAct_sub_P v hv)) ⟨ξ, hξ_Act⟩
  let y := zMax hZ Act
  have hy_ω1 : E y ω₁ := hP_sub y (hAct_sub_P y hy_Act)
  have hξ_le_y : ξ = y ∨ E ξ y := hy_max ξ hξ_Act
  have hy_lit : zApp hZ (zApp hZ D.H (zApp hZ Temb (zOP hZ (zSucc hZ n) z0))) y = m ∨
      E (zApp hZ (zApp hZ D.H (zApp hZ Temb (zOP hZ (zSucc hZ n) z0))) y) m := ((mSep hZ).mp hy_Act).2
  have hAct_pat : E Act (finsetOf hZ ω (zSucc hZ y)) := (mem_finsetOf hZ).mpr ⟨fun v hv => by
    rcases hy_max v hv with rfl | hlt; exact (mSucc hZ).mpr (Or.inr rfl); exact (mSucc hZ).mpr (Or.inl hlt),
    ((mem_finsetOf hZ).mp hAct_fin).2⟩
  let test := testUnion hZ ω ω₁ (fixedTest n) D.H (Trow n) Act
  have htest_spec := testUnion_spec hZ hω (hfixedTest_spec n hn).1
    (fun i hi => by rw [(hTrow_spec n hn).2 i hi]; exact D.H_fun _ (appM hZ hTemb ((mProd hZ).mpr ⟨n, i, hn, hi, rfl⟩)))
    hAct_fin
  have htest_code_le : zApp hZ D.code test = m ∨ E (zApp hZ D.code test) m := by
    have hlt := hready_guard y n Act hy_ω1 hξ_le_y hn hAct_pat
    rcases hy_lit with heq | hlt2
    · exact Or.inr (heq ▸ hlt)
    · exact Or.inr (hω₁.1.1.2.1 m hm_ω1 _ _ hlt2 hlt)
  have htest_inj : IsInjection (E := E) test ω FinTag := by
    refine (injApp hZ).mpr ⟨htest_spec.1, fun i j hi hj heq => ?_⟩
    have hsep : ∀ i₁ i₂, E i₁ ω → E i₂ ω → E i₁ i₂ → zApp hZ test i₁ ≠ zApp hZ test i₂ := fun i₁ i₂ h1 h2 h12 he => by
      have hw : E (zOP hZ ξ (zApp hZ (zApp hZ D.H (zApp hZ Temb (zOP hZ n i₁))) ξ)) (zApp hZ test i₁) := by
        rw [htest_spec.2 i₁ h1, (hTrow_spec n hn).2 i₁ h1]
        refine (mem_zBUnion hZ).mpr (Or.inr ((mem_marksOf hZ
          (D.H_fun _ (appM hZ hTemb ((mProd hZ).mpr ⟨n, i₁, hn, h1, rfl⟩)))
          (fun v hv => hP_sub v (hAct_sub_P v hv))).mpr ⟨ξ, hξ_Act, rfl⟩))
      rw [he, htest_spec.2 i₂ h2, (hfixedTest_spec n hn).2 i₂ h2, (hTrow_spec n hn).2 i₂ h2] at hw
      have hH2 := D.H_fun _ (appM hZ hTemb ((mProd hZ).mpr ⟨n, i₂, hn, h2, rfl⟩))
      rcases (mem_zBUnion hZ).mp hw with hR | hA
      · obtain ⟨v, _, hop⟩ := (mem_marksOf hZ hH2 ((mem_finsetOf hZ).mp (zToFinset_mem hZ hω
          (appM hZ hRfun ((mProd hZ).mpr ⟨n, i₂, hn, h2, rfl⟩)))).1).mp hR
        obtain ⟨rfl, hfeq⟩ := opInj hZ hop
        exact zIrrefl hZ _ (hfeq ▸ hready_growth ξ (zOP hZ n i₁) (zOP hZ n i₂) hξ (Or.inl rfl)
          ((mProd hZ).mpr ⟨n, i₁, hn, h1, rfl⟩) ((mProd hZ).mpr ⟨n, i₂, hn, h2, rfl⟩) (hT_row n i₁ i₂ hn h12 h2))
      · obtain ⟨v, _, hop⟩ := (mem_marksOf hZ hH2 (fun v hv => hP_sub v (hAct_sub_P v hv))).mp hA
        obtain ⟨rfl, hfeq⟩ := opInj hZ hop
        exact zIrrefl hZ _ (hfeq ▸ hready_growth ξ (zOP hZ n i₁) (zOP hZ n i₂) hξ (Or.inl rfl)
          ((mProd hZ).mpr ⟨n, i₁, hn, h1, rfl⟩) ((mProd hZ).mpr ⟨n, i₂, hn, h2, rfl⟩) (hT_row n i₁ i₂ hn h12 h2))
    rcases hω.1.2.2 i j hi hj with rfl | hij | hji
    · rfl
    · exact False.elim (hsep i j hi hj hij heq)
    · exact False.elim (hsep j i hj hi hji heq.symm)
  obtain ⟨i, j, hi, hj, hdiff⟩ := D.split m test hm_ω1 htest_inj htest_code_le
  have hcol_eq : ∀ k, E k ω → (colour a (zApp hZ Temb (zOP hZ n k)) ↔ zParity hZ A (zApp hZ D.G m) (zApp hZ test k)) :=
    fun k hk => by
      have hq : E (zOP hZ n k) (zProd hZ ω ω) := (mProd hZ).mpr ⟨n, k, hn, hk, rfl⟩
      have hTnk := appM hZ hTemb hq
      let S_nk := zBUnion hZ P (Rfin (zOP hZ n k))
      have hS_fin : IsFinite (E := E) ω S_nk :=
        zFin_bunion hZ hω ((mem_finsetOf hZ).mp hP_fin).2 ((mem_finsetOf hZ).mp (zToFinset_mem hZ hω (appM hZ hRfun hq))).2
      have hS_sub : IsSubset E S_nk ω₁ := fun v hv => (mem_zBUnion hZ).mp hv |>.elim (hP_sub v)
        (((mem_finsetOf hZ).mp (zToFinset_mem hZ hω (appM hZ hRfun hq))).1 v)
      have hm_S : E m S_nk := (mem_zBUnion hZ).mpr (Or.inl hm_P)
      have hmax_eq : zMax hZ S_nk = m := by
        obtain ⟨hm'_in, hm'_max⟩ := zMax_spec hZ hω hω₁.1.1 hS_fin hS_sub ⟨m, hm_S⟩
        have hm_all : ∀ v, E v S_nk → v = m ∨ E v m := fun v hv => by
          rcases (mem_zBUnion hZ).mp hv with hvP | hvR
          · exact hm_max v hvP
          · have hvξ := hready_suffix _ v hq hvR
            exact ord_le_trans (hω₁.1.1.1 ξ v hξ hvξ) hξ hm_ω1 (Or.inr hvξ) (hm_max ξ hξ_P)
        rcases hm'_max m hm_S with h | h; · exact h.symm
        rcases hm_all (zMax hZ S_nk) hm'_in with h' | h'; · exact h'
        exact False.elim (zAsymm hZ h h')
      have hact_eq : active m (zApp hZ Temb (zOP hZ n k)) S_nk = zBUnion hZ Act (Rfin (zOP hZ n k)) := by
        dsimp only [Act, S_nk]; rw [← hstable k hk]
        refine zExt hZ fun v => ?_
        simp only [active, mSep hZ, mem_zBUnion hZ]
        constructor
        · rintro ⟨hvP | hvR, hle⟩
          · exact Or.inl ⟨hvP, hle⟩
          · exact Or.inr hvR
        · rintro (⟨hvP, hle⟩ | hvR)
          · exact ⟨Or.inl hvP, hle⟩
          · exact ⟨Or.inr hvR, Or.inr (hsmall _ v hq (Or.inr (hready_suffix _ v hq hvR)))⟩
      have hmarks_eq : marksOf hZ ω₁ (zApp hZ D.H (zApp hZ Temb (zOP hZ n k))) (zBUnion hZ Act (Rfin (zOP hZ n k))) =
          zApp hZ test k := by
        rw [htest_spec.2 k hk, (hfixedTest_spec n hn).2 k hk, (hTrow_spec n hn).2 k hk]
        have hHnk := D.H_fun _ hTnk
        have hRsub := ((mem_finsetOf hZ).mp (zToFinset_mem hZ hω (appM hZ hRfun hq))).1
        have hAsub : IsSubset E Act ω₁ := fun v hv => hP_sub v (hAct_sub_P v hv)
        refine zExt hZ fun w => ?_
        rw [mem_marksOf hZ hHnk (fun v hv => (mem_zBUnion hZ).mp hv |>.elim (hAsub v) (hRsub v)),
            mem_zBUnion hZ, mem_marksOf hZ hHnk hRsub, mem_marksOf hZ hHnk hAsub]
        constructor
        · rintro ⟨v, hv, rfl⟩
          rcases (mem_zBUnion hZ).mp hv with h | h
          · exact Or.inr ⟨v, h, rfl⟩
          · exact Or.inl ⟨v, h, rfl⟩
        · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
          · exact ⟨v, (mem_zBUnion hZ).mpr (Or.inr hv), rfl⟩
          · exact ⟨v, (mem_zBUnion hZ).mpr (Or.inl hv), rfl⟩
      simp only [colour, paint, hword_eq n k hn hk]
      change ((∃ v, E v S_nk) ∧ zParity hZ A (zApp hZ D.G (zMax hZ S_nk))
        (marksOf hZ ω₁ (zApp hZ D.H (zApp hZ Temb (zOP hZ n k))) (active (zMax hZ S_nk) (zApp hZ Temb (zOP hZ n k)) S_nk))) ↔ _
      rw [hmax_eq, hact_eq, hmarks_eq]
      exact ⟨fun h => h.2, fun h => ⟨⟨m, hm_S⟩, h⟩⟩
  have hlt_i : E a (zApp hZ Temb (zOP hZ n i)) := by
    rcases hT_ge0 n i hn hi with h | h; · exact h ▸ hB_lt_t0 a haB
    · exact hω₂.1.1.2.1 _ (appM hZ hTemb ((mProd hZ).mpr ⟨n, i, hn, hi, rfl⟩)) t0 a h (hB_lt_t0 a haB)
  have hlt_j : E a (zApp hZ Temb (zOP hZ n j)) := by
    rcases hT_ge0 n j hn hj with h | h; · exact h ▸ hB_lt_t0 a haB
    · exact hω₂.1.1.2.1 _ (appM hZ hTemb ((mProd hZ).mpr ⟨n, j, hn, hj, rfl⟩)) t0 a h (hB_lt_t0 a haB)
  have hTi_M : E (zApp hZ Temb (zOP hZ n i)) M := by
    rw [hTemb_app _ ((mProd hZ).mpr ⟨n, i, hn, hi, rfl⟩)]
    exact appM hZ hf (appM hZ TD.eT_fun ((mProd hZ).mpr ⟨n, i, hn, hi, rfl⟩))
  have hTj_M : E (zApp hZ Temb (zOP hZ n j)) M := by
    rw [hTemb_app _ ((mProd hZ).mpr ⟨n, j, hn, hj, rfl⟩)]
    exact appM hZ hf (appM hZ TD.eT_fun ((mProd hZ).mpr ⟨n, j, hn, hj, rfl⟩))
  have hcol_i := hcolor a _ (hB_sub_M a haB) hTi_M (fun h => zIrrefl hZ _ (h ▸ hlt_i))
  have hcol_j := hcolor a _ (hB_sub_M a haB) hTj_M (fun h => zIrrefl hZ _ (h ▸ hlt_j))
  rw [isRed_lt hlt_i (hMsub _ hTi_M), hcol_eq i hi] at hcol_i
  rw [isRed_lt hlt_j (hMsub _ hTj_M), hcol_eq j hj] at hcol_j
  exact hdiff (hcol_i.trans hcol_j.symm)
end Layer8
end OMA_Disproof_1170
/-- Disproof of `OMA.S_erdos_1170.main`: in ZFC (inside any first-order model of ZFC),
`ω₂ ↛ (ω₁·ω₁ + ω·ω)²₂` (Sierpiński under `¬CH`; under `CH`, a finite-word / test-scheme colouring). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_1170.main) := by
  rintro ⟨E, hZ, ω, ω₁, ω₂, hω, hω₁, hω₂, hPart⟩
  let A := OMA_Disproof_1170.zArith hZ hω
  rcases OMA_Disproof_1170.ch_dichotomy hZ hω hω₁ hω₂ with hnotCH | hCH
  · exact OMA_Disproof_1170.nonCH_disproof hZ hω hω₁ hω₂ A hnotCH (hPart ω₁ hω₂.2.1)
  · exact OMA_Disproof_1170.ch_disproof hZ hω hω₁ hω₂ A hCH hPart
