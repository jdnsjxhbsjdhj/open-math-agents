import OMAStatements.S_mo_447938

/-!
# Solution to MathOverflow 447938

Both questions of MathOverflow 447938 have affirmative answers: when `kappa` is the least
strongly inaccessible cardinal, the structure `V = (V_kappa; in)` is Wilkie-capturable, and
the empty first-order `{in}`-theory (which is finite and therefore computably enumerable)
Wilkie-captures `V`.

The proof builds a finite eight-sentence subtheory `baseTheory` of `Th(V)` (extensionality,
empty set, pairing, union, powerset, unique finite-ordinal limit `omega`, environment
extension for coded finite assignments, and absence of internal strongly inaccessible
ordinals) together with a single unrestricted scheme sentence `forall X, wilkieScheme(X)`
combining induction on `omega` and full second-order well-foundedness, separation, and
replacement guarded by an internal bounded-depth Tarski satisfaction predicate on slices of
`X`:

1. Under full second-order semantics `|=_2`, any model of `baseTheory` and
   `forall X, wilkieScheme(X)` must have a standard `omega` (otherwise equipping standard
   depths with true bounded satisfaction and nonstandard depths with the empty slice refutes
   the guarded induction clause), which unlocks full second-order well-foundedness,
   separation, and replacement. By Zermelo-style transfinite matching along `V_kappa` and
   absence of internal strongly inaccessible ordinals, the model is `{in}`-isomorphic to
   `(V_kappa; in)` and therefore satisfies `Th_2(V)`.
2. Under definable-with-parameters semantics `|=_d`, for every model of `baseTheory` and
   every parametrically definable subset `X`, a diagonal Tarski liar formula refutes the
   internal satisfaction predicate at a fixed standard syntactic depth, making both guarded
   clauses of `wilkieScheme(X)` hold automatically. Thus `baseTheory |=_d forall X,
   wilkieScheme(X)`.
3. Consequently, for every first-order `{in}`-theory `B` satisfying conditions (1) and (2),
   instantiating condition (2) at `(baseTheory, {wilkieScheme})` produces a finite subset `S`
   of `Th(V)` such that `S u baseTheory |= B`, which is a finite subset of `Th(V)` witnessing
   condition (3) for `A = empty`.
-/

namespace OMA

open OMA.S_mo_447938

universe u v

/-! ## Section 1: Formula combinators and second-order isomorphism invariance -/

private def fNot {n : ℕ} (φ : SetFormula n) : SetFormula n :=
  .imp φ .falsum

private def fAnd {n : ℕ} (φ ψ : SetFormula n) : SetFormula n :=
  fNot (.imp φ (fNot ψ))

private def fOr {n : ℕ} (φ ψ : SetFormula n) : SetFormula n :=
  .imp (fNot φ) ψ

private def fIff {n : ℕ} (φ ψ : SetFormula n) : SetFormula n :=
  fAnd (.imp φ ψ) (.imp ψ φ)

private def fEx {n : ℕ} (φ : SetFormula (n + 1)) : SetFormula n :=
  fNot (.all (fNot φ))

private def liftRen {m n : ℕ} (ξ : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.cases 0 (fun i => (ξ i).succ)

private def fRename : ∀ {m n : ℕ}, (Fin m → Fin n) → SetFormula m → SetFormula n
  | _, _, ξ, .eq i j => .eq (ξ i) (ξ j)
  | _, _, ξ, .mem i j => .mem (ξ i) (ξ j)
  | _, _, _, .falsum => .falsum
  | _, _, ξ, .imp φ ψ => .imp (fRename ξ φ) (fRename ξ ψ)
  | _, _, ξ, .all φ => .all (fRename (liftRen ξ) φ)

private def fConjList {n : ℕ} : List (SetFormula n) → SetFormula n
  | [] => fNot .falsum
  | φ :: fs => fAnd φ (fConjList fs)

private lemma fNot_eval {V : Type v} (r : V → V → Prop) {n : ℕ} (φ : SetFormula n)
    (ρ : Fin n → V) : (fNot φ).Eval r ρ ↔ ¬ φ.Eval r ρ :=
  Iff.rfl

private lemma fAnd_eval {V : Type v} (r : V → V → Prop) {n : ℕ} (φ ψ : SetFormula n)
    (ρ : Fin n → V) : (fAnd φ ψ).Eval r ρ ↔ φ.Eval r ρ ∧ ψ.Eval r ρ := by
  change ¬ (φ.Eval r ρ → ¬ ψ.Eval r ρ) ↔ φ.Eval r ρ ∧ ψ.Eval r ρ
  exact Classical.not_imp.trans (and_congr Iff.rfl Classical.not_not)

private lemma fOr_eval {V : Type v} (r : V → V → Prop) {n : ℕ} (φ ψ : SetFormula n)
    (ρ : Fin n → V) : (fOr φ ψ).Eval r ρ ↔ φ.Eval r ρ ∨ ψ.Eval r ρ := by
  change (¬ φ.Eval r ρ → ψ.Eval r ρ) ↔ φ.Eval r ρ ∨ ψ.Eval r ρ
  constructor
  · intro h
    by_cases hφ : φ.Eval r ρ
    · exact Or.inl hφ
    · exact Or.inr (h hφ)
  · rintro (hφ | hψ) hn
    · exact False.elim (hn hφ)
    · exact hψ

private lemma fIff_eval {V : Type v} (r : V → V → Prop) {n : ℕ} (φ ψ : SetFormula n)
    (ρ : Fin n → V) : (fIff φ ψ).Eval r ρ ↔ (φ.Eval r ρ ↔ ψ.Eval r ρ) := by
  rw [fIff, fAnd_eval]
  exact iff_def.symm

private lemma fEx_eval {V : Type v} (r : V → V → Prop) {n : ℕ} (φ : SetFormula (n + 1))
    (ρ : Fin n → V) : (fEx φ).Eval r ρ ↔ ∃ x : V, φ.Eval r (Fin.cons x ρ) := by
  change ¬ (∀ x : V, ¬ φ.Eval r (Fin.cons x ρ)) ↔ ∃ x : V, φ.Eval r (Fin.cons x ρ)
  exact not_forall_not

private lemma cons_comp_liftRen {V : Type v} {m n : ℕ} (ξ : Fin m → Fin n) (x : V)
    (ρ : Fin n → V) : Fin.cons x ρ ∘ liftRen ξ = Fin.cons x (ρ ∘ ξ) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private lemma fRename_eval {V : Type v} (r : V → V → Prop) :
    ∀ {m n : ℕ} (ξ : Fin m → Fin n) (φ : SetFormula m) (ρ : Fin n → V),
      (fRename ξ φ).Eval r ρ ↔ φ.Eval r (ρ ∘ ξ)
  | _, _, _, .eq _ _, _ => Iff.rfl
  | _, _, _, .mem _ _, _ => Iff.rfl
  | _, _, _, .falsum, _ => Iff.rfl
  | _, _, ξ, .imp φ ψ, ρ => by
    exact imp_congr (fRename_eval r ξ φ ρ) (fRename_eval r ξ ψ ρ)
  | _, _, ξ, .all φ, ρ => by
    refine forall_congr' fun x => ?_
    exact (fRename_eval r (liftRen ξ) φ (Fin.cons x ρ)).trans
      (by rw [cons_comp_liftRen])

private lemma fConjList_eval {V : Type v} (r : V → V → Prop) {n : ℕ} :
    ∀ (fs : List (SetFormula n)) (ρ : Fin n → V),
      (fConjList fs).Eval r ρ ↔ ∀ φ ∈ fs, φ.Eval r ρ
  | [], _ => by
    change ¬ False ↔ ∀ φ ∈ ([] : List (SetFormula n)), φ.Eval r _
    simp
  | φ :: fs, ρ => by
    rw [fConjList, fAnd_eval, fConjList_eval r fs ρ, List.forall_mem_cons]

private def sNot {n : ℕ} (φ : SchemeFormula n) : SchemeFormula n :=
  .imp φ .falsum

private def sAnd {n : ℕ} (φ ψ : SchemeFormula n) : SchemeFormula n :=
  sNot (.imp φ (sNot ψ))

private def sIff {n : ℕ} (φ ψ : SchemeFormula n) : SchemeFormula n :=
  sAnd (.imp φ ψ) (.imp ψ φ)

private def sEx {n : ℕ} (φ : SchemeFormula (n + 1)) : SchemeFormula n :=
  sNot (.all (sNot φ))

private def sLift : ∀ {n : ℕ}, SetFormula n → SchemeFormula n
  | _, .eq i j => .eq i j
  | _, .mem i j => .mem i j
  | _, .falsum => .falsum
  | _, .imp φ ψ => .imp (sLift φ) (sLift ψ)
  | _, .all φ => .all (sLift φ)

private def sRename : ∀ {m n : ℕ}, (Fin m → Fin n) → SchemeFormula m → SchemeFormula n
  | _, _, ξ, .eq i j => .eq (ξ i) (ξ j)
  | _, _, ξ, .mem i j => .mem (ξ i) (ξ j)
  | _, _, ξ, .inSet i => .inSet (ξ i)
  | _, _, _, .falsum => .falsum
  | _, _, ξ, .imp φ ψ => .imp (sRename ξ φ) (sRename ξ ψ)
  | _, _, ξ, .all φ => .all (sRename (liftRen ξ) φ)

private lemma sNot_eval {V : Type v} (r : V → V → Prop) (X : Set V) {n : ℕ}
    (φ : SchemeFormula n) (ρ : Fin n → V) : (sNot φ).Eval r X ρ ↔ ¬ φ.Eval r X ρ :=
  Iff.rfl

private lemma sAnd_eval {V : Type v} (r : V → V → Prop) (X : Set V) {n : ℕ}
    (φ ψ : SchemeFormula n) (ρ : Fin n → V) :
    (sAnd φ ψ).Eval r X ρ ↔ φ.Eval r X ρ ∧ ψ.Eval r X ρ := by
  change ¬ (φ.Eval r X ρ → ¬ ψ.Eval r X ρ) ↔ φ.Eval r X ρ ∧ ψ.Eval r X ρ
  exact Classical.not_imp.trans (and_congr Iff.rfl Classical.not_not)

private lemma sIff_eval {V : Type v} (r : V → V → Prop) (X : Set V) {n : ℕ}
    (φ ψ : SchemeFormula n) (ρ : Fin n → V) :
    (sIff φ ψ).Eval r X ρ ↔ (φ.Eval r X ρ ↔ ψ.Eval r X ρ) := by
  rw [sIff, sAnd_eval]
  exact iff_def.symm

private lemma sEx_eval {V : Type v} (r : V → V → Prop) (X : Set V) {n : ℕ}
    (φ : SchemeFormula (n + 1)) (ρ : Fin n → V) :
    (sEx φ).Eval r X ρ ↔ ∃ x : V, φ.Eval r X (Fin.cons x ρ) := by
  change ¬ (∀ x : V, ¬ φ.Eval r X (Fin.cons x ρ)) ↔ ∃ x : V, φ.Eval r X (Fin.cons x ρ)
  exact not_forall_not

private lemma sLift_eval {V : Type v} (r : V → V → Prop) (X : Set V) :
    ∀ {n : ℕ} (φ : SetFormula n) (ρ : Fin n → V),
      (sLift φ).Eval r X ρ ↔ φ.Eval r ρ
  | _, .eq _ _, _ => Iff.rfl
  | _, .mem _ _, _ => Iff.rfl
  | _, .falsum, _ => Iff.rfl
  | _, .imp φ ψ, ρ => imp_congr (sLift_eval r X φ ρ) (sLift_eval r X ψ ρ)
  | _, .all φ, ρ => forall_congr' fun x => sLift_eval r X φ (Fin.cons x ρ)

private lemma sRename_eval {V : Type v} (r : V → V → Prop) (X : Set V) :
    ∀ {m n : ℕ} (ξ : Fin m → Fin n) (φ : SchemeFormula m) (ρ : Fin n → V),
      (sRename ξ φ).Eval r X ρ ↔ φ.Eval r X (ρ ∘ ξ)
  | _, _, _, .eq _ _, _ => Iff.rfl
  | _, _, _, .mem _ _, _ => Iff.rfl
  | _, _, _, .inSet _, _ => Iff.rfl
  | _, _, _, .falsum, _ => Iff.rfl
  | _, _, ξ, .imp φ ψ, ρ =>
    imp_congr (sRename_eval r X ξ φ ρ) (sRename_eval r X ξ ψ ρ)
  | _, _, ξ, .all φ, ρ =>
    forall_congr' fun x =>
      (sRename_eval r X (liftRen ξ) φ (Fin.cons x ρ)).trans
        (by rw [cons_comp_liftRen])

private def fAt1 {n : ℕ} (φ : SetFormula 1) (i : Fin n) : SetFormula n :=
  fRename ![i] φ

private def fAt2 {n : ℕ} (φ : SetFormula 2) (i j : Fin n) : SetFormula n :=
  fRename ![i, j] φ

private def fAt3 {n : ℕ} (φ : SetFormula 3) (i j k : Fin n) : SetFormula n :=
  fRename ![i, j, k] φ

private def fAt4 {n : ℕ} (φ : SetFormula 4) (i j k l : Fin n) : SetFormula n :=
  fRename ![i, j, k, l] φ

private def fAt5 {n : ℕ} (φ : SetFormula 5) (a b c d e : Fin n) : SetFormula n :=
  fRename ![a, b, c, d, e] φ

private def sAt1 {n : ℕ} (φ : SetFormula 1) (i : Fin n) : SchemeFormula n :=
  sLift (fAt1 φ i)

private def sAt2 {n : ℕ} (φ : SetFormula 2) (i j : Fin n) : SchemeFormula n :=
  sLift (fAt2 φ i j)

private def sAt3 {n : ℕ} (φ : SetFormula 3) (i j k : Fin n) : SchemeFormula n :=
  sLift (fAt3 φ i j k)

private def sAt4 {n : ℕ} (φ : SetFormula 4) (i j k l : Fin n) : SchemeFormula n :=
  sLift (fAt4 φ i j k l)

private def sAt5 {n : ℕ} (φ : SetFormula 5) (a b c d e : Fin n) : SchemeFormula n :=
  sLift (fAt5 φ a b c d e)

/-- Map a full second-order environment along a bijection `e : V ≃ W`. -/
private def soEnvMap {V W : Type v} (e : V ≃ W) :
    ∀ {ctx : List ℕ}, SOEnv V ctx → SOEnv W ctx
  | [], _ => PUnit.unit
  | _ :: _, (R, σ) => ((fun t => R (fun a => e.symm (t a))), soEnvMap e σ)

private lemma soEnvMap_lookup {V W : Type v} (e : V ≃ W) :
    ∀ {ctx : List ℕ} (σ : SOEnv V ctx) (j : Fin ctx.length) (t : Fin (ctx.get j) → V),
      (soEnvMap e σ).lookup j (fun a => e (t a)) ↔ σ.lookup j t
  | _ :: _, (R, _), ⟨0, _⟩, t => by
    simp only [soEnvMap, SOEnv.lookup, Equiv.symm_apply_apply]
  | _ :: _, (_, σ), ⟨j + 1, h⟩, t =>
    soEnvMap_lookup e σ ⟨j, Nat.lt_of_succ_lt_succ h⟩ t

private lemma soEval_map {V W : Type v} {r : V → V → Prop} {s : W → W → Prop}
    (e : V ≃ W) (he : ∀ x y : V, r x y ↔ s (e x) (e y)) :
    ∀ {n : ℕ} {ctx : List ℕ} (φ : SOFormula n ctx) (ρ : Fin n → V) (σ : SOEnv V ctx),
      φ.Eval r ρ σ ↔ φ.Eval s (e ∘ ρ) (soEnvMap e σ)
  | _, _, .eq i j, ρ, _ => (e.apply_eq_iff_eq (x := ρ i) (y := ρ j)).symm
  | _, _, .mem i j, ρ, _ => he (ρ i) (ρ j)
  | _, _, .rel j args, ρ, σ => (soEnvMap_lookup e σ j (fun a => ρ (args a))).symm
  | _, _, .falsum, _, _ => Iff.rfl
  | _, _, .imp φ ψ, ρ, σ =>
    imp_congr (soEval_map e he φ ρ σ) (soEval_map e he ψ ρ σ)
  | _, _, .allFO φ, ρ, σ => by
    constructor
    · intro h y
      have h1 := (soEval_map e he φ (Fin.cons (e.symm y) ρ) σ).1 (h (e.symm y))
      have hfn : e ∘ Fin.cons (e.symm y) ρ = Fin.cons y (e ∘ ρ) := by
        funext i
        exact Fin.cases (e.apply_symm_apply y) (fun _ => rfl) i
      rwa [hfn] at h1
    · intro h x
      have h1 := h (e x)
      have hfn : e ∘ Fin.cons x ρ = Fin.cons (e x) (e ∘ ρ) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [← hfn] at h1
      exact (soEval_map e he φ (Fin.cons x ρ) σ).2 h1
  | _, _, .allSO k φ, ρ, σ => by
    constructor
    · intro h S
      have h1 := (soEval_map e he φ ρ ((fun t => S (fun a => e (t a))), σ)).1
        (h fun t => S (fun a => e (t a)))
      have hS : (fun t : Fin k → W => S (fun a => e (e.symm (t a)))) = S := by
        funext t
        simp only [Equiv.apply_symm_apply]
      simpa only [soEnvMap, hS] using h1
    · intro h R
      exact (soEval_map e he φ ρ (R, σ)).2 (h fun t => R (fun a => e.symm (t a)))

private lemma models2_of_relIso {V W : Type v} {r : V → V → Prop} {s : W → W → Prop}
    (e : V ≃ W) (he : ∀ x y : V, r x y ↔ s (e x) (e y)) :
    ∀ φ ∈ SecondOrderTh r, Models2 s φ := by
  intro φ hφ
  have h1 := (soEval_map e he φ Fin.elim0 PUnit.unit).1 hφ
  have hfn : e ∘ (Fin.elim0 : Fin 0 → V) = Fin.elim0 := funext fun i => i.elim0
  rwa [hfn] at h1

/-! ## Section 2: First-order set-theoretic predicates and the finite base theory -/

private def IsEmptyP {W : Type v} (s : W → W → Prop) (e : W) : Prop :=
  ∀ z : W, ¬ s z e

private def IsSuccP {W : Type v} (s : W → W → Prop) (y x : W) : Prop :=
  ∀ z : W, s z y ↔ s z x ∨ z = x

private def IsSingleP {W : Type v} (s : W → W → Prop) (z a : W) : Prop :=
  ∀ t : W, s t z ↔ t = a

private def IsUPairP {W : Type v} (s : W → W → Prop) (z a b : W) : Prop :=
  ∀ t : W, s t z ↔ t = a ∨ t = b

private def IsKPairP {W : Type v} (s : W → W → Prop) (p a b : W) : Prop :=
  ∀ z : W, s z p ↔ IsSingleP s z a ∨ IsUPairP s z a b

private def MemKPairP {W : Type v} (s : W → W → Prop) (a b g : W) : Prop :=
  ∃ p : W, s p g ∧ IsKPairP s p a b

private def IsTup4P {W : Type v} (s : W → W → Prop) (t d n f σ : W) : Prop :=
  ∃ p₁ p₂ : W, IsKPairP s p₁ f σ ∧ IsKPairP s p₂ n p₁ ∧ IsKPairP s t d p₂

private def IsTransP {W : Type v} (s : W → W → Prop) (w : W) : Prop :=
  ∀ x : W, s x w → ∀ y : W, s y x → s y w

private def IsStrictLinOrdP {W : Type v} (s : W → W → Prop) (w : W) : Prop :=
  (∀ x : W, s x w → ¬ s x x) ∧
  (∀ x y z : W, s x w → s y w → s z w → s x y → s y z → s x z) ∧
  (∀ x y : W, s x w → s y w → s x y ∨ x = y ∨ s y x)

private def IsOrdP {W : Type v} (s : W → W → Prop) (δ : W) : Prop :=
  IsTransP s δ ∧ IsStrictLinOrdP s δ

private def IsLimitOrdP {W : Type v} (s : W → W → Prop) (w : W) : Prop :=
  IsOrdP s w ∧ (∃ e : W, s e w ∧ IsEmptyP s e) ∧
  (∀ x : W, s x w → ∃ y : W, s y w ∧ IsSuccP s y x)

private def IsOmegaCoreP {W : Type v} (s : W → W → Prop) (w : W) : Prop :=
  IsLimitOrdP s w ∧
  (∀ x : W, s x w → IsEmptyP s x ∨ ∃ y : W, s y w ∧ IsSuccP s x y)

private def IsEnvP {W : Type v} (s : W → W → Prop) (σ n : W) : Prop :=
  (∀ p : W, s p σ → ∃ i v : W, s i n ∧ IsKPairP s p i v) ∧
  (∀ i : W, s i n → ∃ v : W, MemKPairP s i v σ ∧ ∀ v' : W, MemKPairP s i v' σ → v' = v)

private def ConsEnvP {W : Type v} (s : W → W → Prop) (σ' a σ n : W) : Prop :=
  ∃ sn : W, IsSuccP s sn n ∧ IsEnvP s σ' sn ∧
    (∃ e : W, IsEmptyP s e ∧ MemKPairP s e a σ') ∧
    (∀ i v si : W, s i n → MemKPairP s i v σ → IsSuccP s si i → MemKPairP s si v σ')

private def IsPowP {W : Type v} (s : W → W → Prop) (p a : W) : Prop :=
  ∀ z : W, s z p ↔ ∀ y : W, s y z → s y a

private def IsFuncP {W : Type v} (s : W → W → Prop) (g a b : W) : Prop :=
  ∀ x : W, s x a →
    ∃ y : W, s y b ∧ MemKPairP s x y g ∧ ∀ y' : W, MemKPairP s x y' g → y' = y

private def IsSurjP {W : Type v} (s : W → W → Prop) (g a b : W) : Prop :=
  (∀ x y₁ y₂ : W, s x a → MemKPairP s x y₁ g → MemKPairP s x y₂ g → y₁ = y₂) ∧
  (∀ y : W, s y b → ∃ x : W, s x a ∧ MemKPairP s x y g)

private def IsInaccP {W : Type v} (s : W → W → Prop) (δ : W) : Prop :=
  IsOrdP s δ ∧
  (∃ w : W, s w δ ∧ IsLimitOrdP s w) ∧
  (∀ a g : W, s a δ → IsFuncP s g a δ →
    ∃ b : W, s b δ ∧ ∀ x y : W, s x a → MemKPairP s x y g → s y b) ∧
  (∀ a p : W, s a δ → IsPowP s p a → ¬ ∃ g : W, IsSurjP s g p δ)

private def fIsEmpty : SetFormula 1 :=
  .all (fNot (.mem 0 1))

private def fIsSucc : SetFormula 2 :=
  .all (fIff (.mem 0 1) (fOr (.mem 0 2) (.eq 0 2)))

private def fIsSingle : SetFormula 2 :=
  .all (fIff (.mem 0 1) (.eq 0 2))

private def fIsUPair : SetFormula 3 :=
  .all (fIff (.mem 0 1) (fOr (.eq 0 2) (.eq 0 3)))

private def fIsKPair : SetFormula 3 :=
  .all (fIff (.mem 0 1) (fOr (fAt2 fIsSingle 0 2) (fAt3 fIsUPair 0 2 3)))

private def fMemKPair : SetFormula 3 :=
  fEx (fAnd (.mem 0 3) (fAt3 fIsKPair 0 1 2))

private def fIsTup4 : SetFormula 5 :=
  fEx (fEx (fAnd (fAt3 fIsKPair 1 5 6)
    (fAnd (fAt3 fIsKPair 0 4 1) (fAt3 fIsKPair 2 3 0))))

private def fIsTrans : SetFormula 1 :=
  .all (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 2))))

private def fIsStrictLinOrd : SetFormula 1 :=
  fAnd (.all (.imp (.mem 0 1) (fNot (.mem 0 0))))
    (fAnd
      (.all (.all (.all (.imp (.mem 2 3) (.imp (.mem 1 3) (.imp (.mem 0 3)
        (.imp (.mem 2 1) (.imp (.mem 1 0) (.mem 2 0)))))))))
      (.all (.all (.imp (.mem 1 2) (.imp (.mem 0 2)
        (fOr (.mem 1 0) (fOr (.eq 1 0) (.mem 0 1))))))))

private def fIsOrd : SetFormula 1 :=
  fAnd fIsTrans fIsStrictLinOrd

private def fIsLimitOrd : SetFormula 1 :=
  fAnd fIsOrd
    (fAnd (fEx (fAnd (.mem 0 1) (fAt1 fIsEmpty 0)))
      (.all (.imp (.mem 0 1) (fEx (fAnd (.mem 0 2) (fAt2 fIsSucc 0 1))))))

private def fIsOmegaCore : SetFormula 1 :=
  fAnd fIsLimitOrd
    (.all (.imp (.mem 0 1)
      (fOr (fAt1 fIsEmpty 0) (fEx (fAnd (.mem 0 2) (fAt2 fIsSucc 1 0))))))

private def fIsEnv : SetFormula 2 :=
  fAnd
    (.all (.imp (.mem 0 1) (fEx (fEx (fAnd (.mem 1 4) (fAt3 fIsKPair 2 1 0))))))
    (.all (.imp (.mem 0 2)
      (fEx (fAnd (fAt3 fMemKPair 1 0 2)
        (.all (.imp (fAt3 fMemKPair 2 0 3) (.eq 0 1)))))))

private def fConsEnv : SetFormula 4 :=
  fEx (fAnd (fAt2 fIsSucc 0 4)
    (fAnd (fAt2 fIsEnv 1 0)
      (fAnd (fEx (fAnd (fAt1 fIsEmpty 0) (fAt3 fMemKPair 0 3 2)))
        (.all (.all (.all (.imp (.mem 2 7) (.imp (fAt3 fMemKPair 2 1 6)
          (.imp (fAt2 fIsSucc 0 2) (fAt3 fMemKPair 0 1 4))))))))))

private def fIsPow : SetFormula 2 :=
  .all (fIff (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 3))))

private def fIsFunc : SetFormula 3 :=
  .all (.imp (.mem 0 2)
    (fEx (fAnd (.mem 0 4) (fAnd (fAt3 fMemKPair 1 0 2)
      (.all (.imp (fAt3 fMemKPair 2 0 3) (.eq 0 1)))))))

private def fIsSurj : SetFormula 3 :=
  fAnd
    (.all (.all (.all (.imp (.mem 2 4) (.imp (fAt3 fMemKPair 2 1 3)
      (.imp (fAt3 fMemKPair 2 0 3) (.eq 1 0)))))))
    (.all (.imp (.mem 0 3) (fEx (fAnd (.mem 0 3) (fAt3 fMemKPair 0 1 2)))))

private def fIsInacc : SetFormula 1 :=
  fAnd fIsOrd
    (fAnd (fEx (fAnd (.mem 0 1) (fAt1 fIsLimitOrd 0)))
      (fAnd
        (.all (.all (.imp (.mem 1 2) (.imp (fAt3 fIsFunc 0 1 2)
          (fEx (fAnd (.mem 0 3)
            (.all (.all (.imp (.mem 1 4) (.imp (fAt3 fMemKPair 1 0 3) (.mem 0 2)))))))))))
        (.all (.all (.imp (.mem 1 2) (.imp (fAt2 fIsPow 0 1)
          (fNot (fEx (fAt3 fIsSurj 0 1 3)))))))))

private lemma fIsEmpty_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 1 → W) :
    fIsEmpty.Eval s ρ ↔ IsEmptyP s (ρ 0) := Iff.rfl

private lemma fIsSucc_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 2 → W) :
    fIsSucc.Eval s ρ ↔ IsSuccP s (ρ 0) (ρ 1) :=
  forall_congr' fun _ => (fIff_eval s _ _ _).trans (iff_congr Iff.rfl (fOr_eval s _ _ _))

private lemma fIsSingle_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 2 → W) :
    fIsSingle.Eval s ρ ↔ IsSingleP s (ρ 0) (ρ 1) :=
  forall_congr' fun _ => fIff_eval s _ _ _

private lemma fIsUPair_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 3 → W) :
    fIsUPair.Eval s ρ ↔ IsUPairP s (ρ 0) (ρ 1) (ρ 2) :=
  forall_congr' fun _ => (fIff_eval s _ _ _).trans (iff_congr Iff.rfl (fOr_eval s _ _ _))

private lemma fIsKPair_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 3 → W) :
    fIsKPair.Eval s ρ ↔ IsKPairP s (ρ 0) (ρ 1) (ρ 2) := by
  refine forall_congr' fun z => (fIff_eval s _ _ _).trans (iff_congr Iff.rfl ?_)
  exact (fOr_eval s _ _ _).trans (or_congr
    ((fRename_eval s _ _ _).trans (fIsSingle_eval s _))
    ((fRename_eval s _ _ _).trans (fIsUPair_eval s _)))

private lemma fMemKPair_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 3 → W) :
    fMemKPair.Eval s ρ ↔ MemKPairP s (ρ 0) (ρ 1) (ρ 2) := by
  refine (fEx_eval s _ _).trans (exists_congr fun p => ?_)
  exact (fAnd_eval s _ _ _).trans (and_congr Iff.rfl
    ((fRename_eval s _ _ _).trans (fIsKPair_eval s _)))

private lemma fIsTup4_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 5 → W) :
    fIsTup4.Eval s ρ ↔ IsTup4P s (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) := by
  refine (fEx_eval s _ _).trans (exists_congr fun p₁ => ?_)
  refine (fEx_eval s _ _).trans (exists_congr fun p₂ => ?_)
  exact (fAnd_eval s _ _ _).trans (and_congr
    ((fRename_eval s _ _ _).trans (fIsKPair_eval s _))
    ((fAnd_eval s _ _ _).trans (and_congr
      ((fRename_eval s _ _ _).trans (fIsKPair_eval s _))
      ((fRename_eval s _ _ _).trans (fIsKPair_eval s _)))))

private lemma fIsOrd_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 1 → W) :
    fIsOrd.Eval s ρ ↔ IsOrdP s (ρ 0) := by
  refine (fAnd_eval s _ _ _).trans (and_congr Iff.rfl ?_)
  refine (fAnd_eval s _ _ _).trans (and_congr Iff.rfl ?_)
  refine (fAnd_eval s _ _ _).trans (and_congr Iff.rfl ?_)
  refine forall_congr' fun x => forall_congr' fun y => imp_congr Iff.rfl (imp_congr Iff.rfl ?_)
  exact (fOr_eval s _ _ _).trans (or_congr Iff.rfl (fOr_eval s _ _ _))

private lemma fIsLimitOrd_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 1 → W) :
    fIsLimitOrd.Eval s ρ ↔ IsLimitOrdP s (ρ 0) := by
  refine (fAnd_eval s _ _ _).trans (and_congr (fIsOrd_eval s ρ) ?_)
  refine (fAnd_eval s _ _ _).trans (and_congr ?_ ?_)
  · refine (fEx_eval s _ _).trans (exists_congr fun e => ?_)
    exact (fAnd_eval s _ _ _).trans (and_congr Iff.rfl (fRename_eval s _ _ _))
  · refine forall_congr' fun x => imp_congr Iff.rfl ?_
    refine (fEx_eval s _ _).trans (exists_congr fun y => ?_)
    exact (fAnd_eval s _ _ _).trans (and_congr Iff.rfl
      ((fRename_eval s _ _ _).trans (fIsSucc_eval s _)))

private lemma fIsOmegaCore_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 1 → W) :
    fIsOmegaCore.Eval s ρ ↔ IsOmegaCoreP s (ρ 0) := by
  refine (fAnd_eval s _ _ _).trans (and_congr (fIsLimitOrd_eval s ρ) ?_)
  refine forall_congr' fun x => imp_congr Iff.rfl ?_
  refine (fOr_eval s _ _ _).trans (or_congr (fRename_eval s _ _ _) ?_)
  refine (fEx_eval s _ _).trans (exists_congr fun y => ?_)
  exact (fAnd_eval s _ _ _).trans (and_congr Iff.rfl
    ((fRename_eval s _ _ _).trans (fIsSucc_eval s _)))

private lemma fIsEnv_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 2 → W) :
    fIsEnv.Eval s ρ ↔ IsEnvP s (ρ 0) (ρ 1) := by
  refine (fAnd_eval s _ _ _).trans (and_congr ?_ ?_)
  · refine forall_congr' fun p => imp_congr Iff.rfl ?_
    refine (fEx_eval s _ _).trans (exists_congr fun i => ?_)
    refine (fEx_eval s _ _).trans (exists_congr fun val => ?_)
    exact (fAnd_eval s _ _ _).trans (and_congr Iff.rfl
      ((fRename_eval s _ _ _).trans (fIsKPair_eval s _)))
  · refine forall_congr' fun i => imp_congr Iff.rfl ?_
    refine (fEx_eval s _ _).trans (exists_congr fun val => ?_)
    refine (fAnd_eval s _ _ _).trans (and_congr
      ((fRename_eval s _ _ _).trans (fMemKPair_eval s _)) ?_)
    exact forall_congr' fun val' =>
      imp_congr ((fRename_eval s _ _ _).trans (fMemKPair_eval s _)) Iff.rfl

private lemma fConsEnv_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 4 → W) :
    fConsEnv.Eval s ρ ↔ ConsEnvP s (ρ 0) (ρ 1) (ρ 2) (ρ 3) := by
  refine (fEx_eval s _ _).trans (exists_congr fun sn => ?_)
  refine (fAnd_eval s _ _ _).trans (and_congr
    ((fRename_eval s _ _ _).trans (fIsSucc_eval s _)) ?_)
  refine (fAnd_eval s _ _ _).trans (and_congr
    ((fRename_eval s _ _ _).trans (fIsEnv_eval s _)) ?_)
  refine (fAnd_eval s _ _ _).trans (and_congr ?_ ?_)
  · refine (fEx_eval s _ _).trans (exists_congr fun e => ?_)
    exact (fAnd_eval s _ _ _).trans (and_congr (fRename_eval s _ _ _)
      ((fRename_eval s _ _ _).trans (fMemKPair_eval s _)))
  · refine forall_congr' fun i => forall_congr' fun val => forall_congr' fun si => ?_
    exact imp_congr Iff.rfl (imp_congr ((fRename_eval s _ _ _).trans (fMemKPair_eval s _))
      (imp_congr ((fRename_eval s _ _ _).trans (fIsSucc_eval s _))
        ((fRename_eval s _ _ _).trans (fMemKPair_eval s _))))

private lemma fIsPow_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 2 → W) :
    fIsPow.Eval s ρ ↔ IsPowP s (ρ 0) (ρ 1) :=
  forall_congr' fun _ => fIff_eval s _ _ _

private lemma fIsFunc_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 3 → W) :
    fIsFunc.Eval s ρ ↔ IsFuncP s (ρ 0) (ρ 1) (ρ 2) := by
  refine forall_congr' fun x => imp_congr Iff.rfl ?_
  refine (fEx_eval s _ _).trans (exists_congr fun y => ?_)
  refine (fAnd_eval s _ _ _).trans (and_congr Iff.rfl ?_)
  refine (fAnd_eval s _ _ _).trans (and_congr
    ((fRename_eval s _ _ _).trans (fMemKPair_eval s _)) ?_)
  exact forall_congr' fun y' =>
    imp_congr ((fRename_eval s _ _ _).trans (fMemKPair_eval s _)) Iff.rfl

private lemma fIsSurj_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 3 → W) :
    fIsSurj.Eval s ρ ↔ IsSurjP s (ρ 0) (ρ 1) (ρ 2) := by
  refine (fAnd_eval s _ _ _).trans (and_congr ?_ ?_)
  · refine forall_congr' fun x => forall_congr' fun y₁ => forall_congr' fun y₂ => ?_
    exact imp_congr Iff.rfl (imp_congr ((fRename_eval s _ _ _).trans (fMemKPair_eval s _))
      (imp_congr ((fRename_eval s _ _ _).trans (fMemKPair_eval s _)) Iff.rfl))
  · refine forall_congr' fun y => imp_congr Iff.rfl ?_
    refine (fEx_eval s _ _).trans (exists_congr fun x => ?_)
    exact (fAnd_eval s _ _ _).trans (and_congr Iff.rfl
      ((fRename_eval s _ _ _).trans (fMemKPair_eval s _)))

private lemma fIsInacc_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 1 → W) :
    fIsInacc.Eval s ρ ↔ IsInaccP s (ρ 0) := by
  refine (fAnd_eval s _ _ _).trans (and_congr (fIsOrd_eval s ρ) ?_)
  refine (fAnd_eval s _ _ _).trans (and_congr ?_ ?_)
  · refine (fEx_eval s _ _).trans (exists_congr fun w => ?_)
    exact (fAnd_eval s _ _ _).trans (and_congr Iff.rfl
      ((fRename_eval s _ _ _).trans (fIsLimitOrd_eval s _)))
  · refine (fAnd_eval s _ _ _).trans (and_congr ?_ ?_)
    · refine forall_congr' fun a => forall_congr' fun g =>
        imp_congr Iff.rfl (imp_congr ((fRename_eval s _ _ _).trans (fIsFunc_eval s _)) ?_)
      refine (fEx_eval s _ _).trans (exists_congr fun b => ?_)
      refine (fAnd_eval s _ _ _).trans (and_congr Iff.rfl ?_)
      refine forall_congr' fun x => forall_congr' fun y => ?_
      exact imp_congr Iff.rfl
        (imp_congr ((fRename_eval s _ _ _).trans (fMemKPair_eval s _)) Iff.rfl)
    · refine forall_congr' fun a => forall_congr' fun p =>
        imp_congr Iff.rfl (imp_congr ((fRename_eval s _ _ _).trans (fIsPow_eval s _)) ?_)
      exact not_congr ((fEx_eval s _ _).trans (exists_congr fun g =>
        (fRename_eval s _ _ _).trans (fIsSurj_eval s _)))

/-- The eight first-order `{in}`-sentences forming the finite base theory. -/
private def axExt : SetSentence :=
  .all (.all (.imp (.all (fIff (.mem 0 2) (.mem 0 1))) (.eq 1 0)))

private def axEmpty : SetSentence :=
  fEx fIsEmpty

private def axPair : SetSentence :=
  .all (.all (fEx (fAt3 fIsUPair 0 2 1)))

private def axUnion : SetSentence :=
  .all (fEx (.all (fIff (.mem 0 1) (fEx (fAnd (.mem 0 3) (.mem 1 0))))))

private def axPow : SetSentence :=
  .all (fEx (fAt2 fIsPow 0 1))

private def axOmega : SetSentence :=
  fEx (fAnd fIsOmegaCore (.all (.imp (fAt1 fIsOmegaCore 0) (.eq 0 1))))

private def axConsEnv : SetSentence :=
  .all (.imp fIsOmegaCore
    (.all (.imp (.mem 0 1) (.all (.imp (fAt2 fIsEnv 0 1)
      (.all (fEx (fAt4 fConsEnv 0 1 2 3))))))))

private def axNoInacc : SetSentence :=
  fNot (fEx fIsInacc)

private def baseList : List SetSentence :=
  [axExt, axEmpty, axPair, axUnion, axPow, axOmega, axConsEnv, axNoInacc]

private noncomputable def baseTheory : Finset SetSentence :=
  have _ : DecidableEq SetSentence := Classical.decEq _
  baseList.toFinset

/-- Semantic unpack of `baseTheory` on an `{in}`-structure `(W, s)`. -/
private structure BaseModel {W : Type v} (s : W → W → Prop) : Prop where
  ext : ∀ a b : W, (∀ z : W, s z a ↔ s z b) → a = b
  empty : ∃ e : W, IsEmptyP s e
  pair : ∀ a b : W, ∃ p : W, IsUPairP s p a b
  sUnion : ∀ a : W, ∃ u : W, ∀ z : W, s z u ↔ ∃ y : W, s y a ∧ s z y
  pow : ∀ a : W, ∃ p : W, IsPowP s p a
  omega : ∃ w : W, IsOmegaCoreP s w ∧ ∀ u : W, IsOmegaCoreP s u → u = w
  consEnv : ∀ w n σ a : W, IsOmegaCoreP s w → s n w → IsEnvP s σ n →
    ∃ σ' : W, ConsEnvP s σ' a σ n
  noInacc : ¬ ∃ δ : W, IsInaccP s δ

private lemma baseModel_iff {W : Type v} (s : W → W → Prop) :
    ModelsTheory s (baseTheory : SetTheory) ↔ BaseModel s := by
  have hmem : ∀ φ : SetSentence, φ ∈ (baseTheory : SetTheory) ↔ φ ∈ baseList := by
    intro φ
    change φ ∈ (@List.toFinset _ (Classical.decEq _) baseList) ↔ φ ∈ baseList
    exact @List.mem_toFinset _ (Classical.decEq _) _ _
  have hExt : Models s axExt ↔ ∀ a b : W, (∀ z : W, s z a ↔ s z b) → a = b :=
    forall_congr' fun _ => forall_congr' fun _ =>
      imp_congr (forall_congr' fun _ => fIff_eval s _ _ _) Iff.rfl
  have hEmp : Models s axEmpty ↔ ∃ e : W, IsEmptyP s e := fEx_eval s _ _
  have hPair : Models s axPair ↔ ∀ a b : W, ∃ p : W, IsUPairP s p a b :=
    forall_congr' fun _ => forall_congr' fun _ => (fEx_eval s _ _).trans
      (exists_congr fun _ => (fRename_eval s _ _ _).trans (fIsUPair_eval s _))
  have hUni : Models s axUnion ↔ ∀ a : W, ∃ u : W, ∀ z : W, s z u ↔ ∃ y : W, s y a ∧ s z y :=
    forall_congr' fun _ => (fEx_eval s _ _).trans (exists_congr fun _ =>
      forall_congr' fun _ => (fIff_eval s _ _ _).trans (iff_congr Iff.rfl
        ((fEx_eval s _ _).trans (exists_congr fun _ => fAnd_eval s _ _ _))))
  have hPow : Models s axPow ↔ ∀ a : W, ∃ p : W, IsPowP s p a :=
    forall_congr' fun _ => (fEx_eval s _ _).trans
      (exists_congr fun _ => (fRename_eval s _ _ _).trans (fIsPow_eval s _))
  have hOm : Models s axOmega ↔
      ∃ w : W, IsOmegaCoreP s w ∧ ∀ u : W, IsOmegaCoreP s u → u = w :=
    (fEx_eval s _ _).trans (exists_congr fun _ => (fAnd_eval s _ _ _).trans
      (and_congr (fIsOmegaCore_eval s _) (forall_congr' fun _ =>
        imp_congr ((fRename_eval s _ _ _).trans (fIsOmegaCore_eval s _)) Iff.rfl)))
  have hCons : Models s axConsEnv ↔
      ∀ w n σ a : W, IsOmegaCoreP s w → s n w → IsEnvP s σ n →
        ∃ σ' : W, ConsEnvP s σ' a σ n := by
    constructor
    · intro h w n σ a hw hn hσ
      have h1 := h w ((fIsOmegaCore_eval s _).2 hw) n hn σ
        (((fRename_eval s _ _ _).trans (fIsEnv_eval s _)).2 hσ) a
      rcases (fEx_eval s _ _).1 h1 with ⟨σ', hσ'⟩
      exact ⟨σ', ((fRename_eval s _ _ _).trans (fConsEnv_eval s _)).1 hσ'⟩
    · intro h w hw n hn σ hσ a
      refine (fEx_eval s _ _).2 ?_
      rcases h w n σ a ((fIsOmegaCore_eval s _).1 hw) hn
        (((fRename_eval s _ _ _).trans (fIsEnv_eval s _)).1 hσ) with ⟨σ', hσ'⟩
      exact ⟨σ', ((fRename_eval s _ _ _).trans (fConsEnv_eval s _)).2 hσ'⟩
  have hNo : Models s axNoInacc ↔ ¬ ∃ δ : W, IsInaccP s δ :=
    not_congr ((fEx_eval s _ _).trans (exists_congr fun _ => fIsInacc_eval s _))
  constructor
  · intro h
    refine ⟨hExt.1 (h _ ((hmem _).2 (by simp [baseList]))),
      hEmp.1 (h _ ((hmem _).2 (by simp [baseList]))),
      hPair.1 (h _ ((hmem _).2 (by simp [baseList]))),
      hUni.1 (h _ ((hmem _).2 (by simp [baseList]))),
      hPow.1 (h _ ((hmem _).2 (by simp [baseList]))),
      hOm.1 (h _ ((hmem _).2 (by simp [baseList]))),
      hCons.1 (h _ ((hmem _).2 (by simp [baseList]))),
      hNo.1 (h _ ((hmem _).2 (by simp [baseList])))⟩
  · intro h φ hφ
    have hL : φ ∈ baseList := (hmem φ).1 hφ
    simp only [baseList, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hExt.2 h.ext
    · exact hEmp.2 h.empty
    · exact hPair.2 h.pair
    · exact hUni.2 h.sUnion
    · exact hPow.2 h.pow
    · exact hOm.2 h.omega
    · exact hCons.2 h.consEnv
    · exact hNo.2 h.noInacc

/-! ## Section 3: Kuratowski pairs, numerals, and coded environments in `BaseModel` -/

section BaseConsequences

variable {W : Type v} {s : W → W → Prop}

private noncomputable def emptyEl (h : BaseModel s) : W :=
  Classical.choose h.empty

private lemma emptyEl_spec (h : BaseModel s) : IsEmptyP s (emptyEl h) :=
  Classical.choose_spec h.empty

private lemma isEmpty_iff (h : BaseModel s) (x : W) : IsEmptyP s x ↔ x = emptyEl h := by
  constructor
  · intro hx
    exact h.ext x (emptyEl h) fun z => ⟨fun hz => False.elim (hx z hz),
      fun hz => False.elim (emptyEl_spec h z hz)⟩
  · rintro rfl
    exact emptyEl_spec h

private noncomputable def upairEl (h : BaseModel s) (a b : W) : W :=
  Classical.choose (h.pair a b)

private lemma upairEl_spec (h : BaseModel s) (a b : W) : IsUPairP s (upairEl h a b) a b :=
  Classical.choose_spec (h.pair a b)

private lemma isSingle_iff (h : BaseModel s) (z a : W) :
    IsSingleP s z a ↔ z = upairEl h a a := by
  constructor
  · intro hz
    exact h.ext z (upairEl h a a) fun t => by
      rw [hz t, upairEl_spec h a a t, or_self]
  · rintro rfl t
    rw [upairEl_spec h a a t, or_self]

private lemma isUPair_iff (h : BaseModel s) (z a b : W) :
    IsUPairP s z a b ↔ z = upairEl h a b := by
  constructor
  · intro hz
    exact h.ext z (upairEl h a b) fun t => (hz t).trans (upairEl_spec h a b t).symm
  · rintro rfl
    exact upairEl_spec h a b

private noncomputable def kpair (h : BaseModel s) (a b : W) : W :=
  upairEl h (upairEl h a a) (upairEl h a b)

private lemma isKPair_iff (h : BaseModel s) (p a b : W) :
    IsKPairP s p a b ↔ p = kpair h a b := by
  constructor
  · intro hp
    refine h.ext p (kpair h a b) fun z => ?_
    rw [hp z, isSingle_iff h, isUPair_iff h, kpair, upairEl_spec h]
  · rintro rfl z
    rw [isSingle_iff h, isUPair_iff h, kpair, upairEl_spec h]

private lemma memKPair_iff (h : BaseModel s) (a b g : W) :
    MemKPairP s a b g ↔ s (kpair h a b) g := by
  constructor
  · rintro ⟨p, hp, hkp⟩
    rwa [(isKPair_iff h p a b).1 hkp] at hp
  · intro hg
    exact ⟨kpair h a b, hg, (isKPair_iff h _ a b).2 rfl⟩

private lemma upairEl_eq_single (h : BaseModel s) {a b c : W}
    (heq : upairEl h a b = upairEl h c c) : a = c ∧ b = c := by
  have ha : s a (upairEl h c c) := heq ▸ (upairEl_spec h a b a).2 (Or.inl rfl)
  have hb : s b (upairEl h c c) := heq ▸ (upairEl_spec h a b b).2 (Or.inr rfl)
  rw [upairEl_spec h c c a, or_self] at ha
  rw [upairEl_spec h c c b, or_self] at hb
  exact ⟨ha, hb⟩

private lemma kpair_inj (h : BaseModel s) {a b c d : W} :
    kpair h a b = kpair h c d ↔ a = c ∧ b = d := by
  refine ⟨fun heq => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have h1 : s (upairEl h a a) (kpair h c d) :=
    heq ▸ (upairEl_spec h _ _ (upairEl h a a)).2 (Or.inl rfl)
  rw [kpair, upairEl_spec h] at h1
  have hac : a = c := by
    rcases h1 with h1 | h1
    · exact (upairEl_eq_single h h1).1
    · exact (upairEl_eq_single h h1.symm).1.symm
  subst c
  have h2 : s (upairEl h a b) (kpair h a d) :=
    heq ▸ (upairEl_spec h _ _ (upairEl h a b)).2 (Or.inr rfl)
  rw [kpair, upairEl_spec h] at h2
  rcases h2 with h2 | h2
  · have hba : b = a := (upairEl_eq_single h h2).2
    subst b
    have h3 : s (upairEl h a d) (kpair h a a) :=
      heq.symm ▸ (upairEl_spec h _ _ (upairEl h a d)).2 (Or.inr rfl)
    rw [kpair, upairEl_spec h, or_self] at h3
    exact ⟨rfl, (upairEl_eq_single h h3).2.symm⟩
  · have hb : s b (upairEl h a d) := h2 ▸ (upairEl_spec h a b b).2 (Or.inr rfl)
    rw [upairEl_spec h a d b] at hb
    rcases hb with rfl | rfl
    · have hd : s d (upairEl h b b) := h2.symm ▸ (upairEl_spec h b d d).2 (Or.inr rfl)
      rw [upairEl_spec h b b d, or_self] at hd
      exact ⟨rfl, hd.symm⟩
    · exact ⟨rfl, rfl⟩

private noncomputable def tup4 (h : BaseModel s) (d n f σ : W) : W :=
  kpair h d (kpair h n (kpair h f σ))

private lemma isTup4_iff (h : BaseModel s) (t d n f σ : W) :
    IsTup4P s t d n f σ ↔ t = tup4 h d n f σ := by
  simp only [IsTup4P, isKPair_iff h, tup4]
  constructor
  · rintro ⟨_, _, rfl, rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨_, _, rfl, rfl, rfl⟩

private lemma tup4_inj (h : BaseModel s) {d₁ n₁ f₁ σ₁ d₂ n₂ f₂ σ₂ : W} :
    tup4 h d₁ n₁ f₁ σ₁ = tup4 h d₂ n₂ f₂ σ₂ ↔
      d₁ = d₂ ∧ n₁ = n₂ ∧ f₁ = f₂ ∧ σ₁ = σ₂ := by
  simp only [tup4, kpair_inj h]

private lemma exists_succ (h : BaseModel s) (x : W) : ∃ y : W, IsSuccP s y x := by
  rcases h.sUnion (upairEl h x (upairEl h x x)) with ⟨u, hu⟩
  refine ⟨u, fun z => (hu z).trans ?_⟩
  constructor
  · rintro ⟨y, hy, hzy⟩
    rw [upairEl_spec h] at hy
    rcases hy with rfl | rfl
    · exact Or.inl hzy
    · rw [upairEl_spec h x x z, or_self] at hzy
      exact Or.inr hzy
  · rintro (hz | rfl)
    · exact ⟨x, (upairEl_spec h _ _ x).2 (Or.inl rfl), hz⟩
    · exact ⟨upairEl h z z, (upairEl_spec h _ _ _).2 (Or.inr rfl),
        (upairEl_spec h z z z).2 (Or.inl rfl)⟩

private noncomputable def succEl (h : BaseModel s) (x : W) : W :=
  Classical.choose (exists_succ h x)

private lemma succEl_spec (h : BaseModel s) (x : W) : IsSuccP s (succEl h x) x :=
  Classical.choose_spec (exists_succ h x)

private lemma isSucc_iff (h : BaseModel s) (y x : W) :
    IsSuccP s y x ↔ y = succEl h x := by
  constructor
  · intro hy
    exact h.ext y (succEl h x) fun z => (hy z).trans (succEl_spec h x z).symm
  · rintro rfl
    exact succEl_spec h x

private lemma succEl_ne_empty (h : BaseModel s) (x : W) : succEl h x ≠ emptyEl h := by
  intro heq
  have hx : s x (succEl h x) := (succEl_spec h x x).2 (Or.inr rfl)
  rw [heq] at hx
  exact emptyEl_spec h x hx

private noncomputable def omegaEl (h : BaseModel s) : W :=
  Classical.choose h.omega

private lemma omegaEl_core (h : BaseModel s) : IsOmegaCoreP s (omegaEl h) :=
  (Classical.choose_spec h.omega).1

private lemma isOmegaCore_iff (h : BaseModel s) (w : W) :
    IsOmegaCoreP s w ↔ w = omegaEl h := by
  refine ⟨(Classical.choose_spec h.omega).2 w, ?_⟩
  rintro rfl
  exact omegaEl_core h

private lemma emptyEl_mem_omega (h : BaseModel s) : s (emptyEl h) (omegaEl h) := by
  rcases (omegaEl_core h).1.2.1 with ⟨e, he, hemp⟩
  rwa [(isEmpty_iff h e).1 hemp] at he

private lemma succEl_mem_omega (h : BaseModel s) {x : W} (hx : s x (omegaEl h)) :
    s (succEl h x) (omegaEl h) := by
  rcases (omegaEl_core h).1.2.2 x hx with ⟨y, hy, hsy⟩
  rwa [(isSucc_iff h y x).1 hsy] at hy

private lemma omega_irrefl (h : BaseModel s) {x : W} (hx : s x (omegaEl h)) : ¬ s x x :=
  (omegaEl_core h).1.1.2.1 x hx

private lemma omega_trans (h : BaseModel s) {x y z : W}
    (hx : s x (omegaEl h)) (hy : s y (omegaEl h)) (hz : s z (omegaEl h))
    (hxy : s x y) (hyz : s y z) : s x z :=
  (omegaEl_core h).1.1.2.2.1 x y z hx hy hz hxy hyz

private lemma omega_trich (h : BaseModel s) {x y : W}
    (hx : s x (omegaEl h)) (hy : s y (omegaEl h)) : s x y ∨ x = y ∨ s y x :=
  (omegaEl_core h).1.1.2.2.2 x y hx hy

private lemma emptyEl_mem_succ_omega (h : BaseModel s) {x : W} (hx : s x (omegaEl h)) :
    s (emptyEl h) (succEl h x) := by
  rw [succEl_spec h]
  rcases omega_trich h (emptyEl_mem_omega h) hx with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · exact False.elim (emptyEl_spec h x hgt)

private lemma succEl_lt_succEl (h : BaseModel s) {x y : W}
    (hx : s x (omegaEl h)) (hy : s y (omegaEl h)) :
    s (succEl h x) (succEl h y) ↔ s x y := by
  have hsx := succEl_mem_omega h hx
  constructor
  · intro hlt
    rw [succEl_spec h] at hlt
    have hxsx : s x (succEl h x) := (succEl_spec h x x).2 (Or.inr rfl)
    rcases hlt with hlt | heq
    · exact omega_trans h hx hsx hy hxsx hlt
    · rwa [heq] at hxsx
  · intro hlt
    rw [succEl_spec h]
    rcases omega_trich h hsx hy with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · rw [succEl_spec h] at h1
      rcases h1 with h1 | rfl
      · exact False.elim (omega_irrefl h hx (omega_trans h hx hy hx hlt h1))
      · exact False.elim (omega_irrefl h hx hlt)

private lemma succEl_inj_omega (h : BaseModel s) {x y : W}
    (hx : s x (omegaEl h)) (hy : s y (omegaEl h))
    (heq : succEl h x = succEl h y) : x = y := by
  rcases omega_trich h hx hy with hlt | h0 | hgt
  · have h1 := (succEl_lt_succEl h hx hy).2 hlt
    rw [heq] at h1
    exact False.elim (omega_irrefl h (succEl_mem_omega h hy) h1)
  · exact h0
  · have h1 := (succEl_lt_succEl h hy hx).2 hgt
    rw [heq] at h1
    exact False.elim (omega_irrefl h (succEl_mem_omega h hy) h1)

private noncomputable def numEl (h : BaseModel s) : ℕ → W
  | 0 => emptyEl h
  | m + 1 => succEl h (numEl h m)

private lemma numEl_mem_omega (h : BaseModel s) : ∀ m : ℕ, s (numEl h m) (omegaEl h)
  | 0 => emptyEl_mem_omega h
  | m + 1 => succEl_mem_omega h (numEl_mem_omega h m)

private lemma mem_numEl_iff (h : BaseModel s) :
    ∀ (m : ℕ) (x : W), s x (numEl h m) ↔ ∃ j < m, x = numEl h j
  | 0, x => ⟨fun hx => False.elim (emptyEl_spec h x hx),
      fun ⟨_, hj, _⟩ => False.elim (Nat.not_lt_zero _ hj)⟩
  | m + 1, x => by
    rw [numEl, succEl_spec h, mem_numEl_iff h m x]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr rfl

private lemma numEl_inj (h : BaseModel s) {a b : ℕ} (heq : numEl h a = numEl h b) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have h1 : s (numEl h a) (numEl h b) := (mem_numEl_iff h b _).2 ⟨a, hlt, rfl⟩
    rw [heq] at h1
    exact False.elim (omega_irrefl h (numEl_mem_omega h b) h1)
  · rfl
  · have h1 : s (numEl h b) (numEl h a) := (mem_numEl_iff h a _).2 ⟨b, hgt, rfl⟩
    rw [heq] at h1
    exact False.elim (omega_irrefl h (numEl_mem_omega h b) h1)

private lemma numEl_mem_numEl_iff (h : BaseModel s) (a b : ℕ) :
    s (numEl h a) (numEl h b) ↔ a < b := by
  rw [mem_numEl_iff h]
  exact ⟨fun ⟨j, hj, heq⟩ => (numEl_inj h heq).symm ▸ hj, fun ha => ⟨a, ha, rfl⟩⟩

private lemma mem_succ_numEl_iff (h : BaseModel s) (m : ℕ) (x : W) :
    s x (succEl h (numEl h m)) ↔ ∃ j ≤ m, x = numEl h j := by
  change s x (numEl h (m + 1)) ↔ ∃ j ≤ m, x = numEl h j
  rw [mem_numEl_iff h]
  exact exists_congr fun j => and_congr Nat.lt_succ_iff Iff.rfl

private def fIsNum : ℕ → SetFormula 1
  | 0 => fIsEmpty
  | m + 1 => fEx (fAnd (fAt1 (fIsNum m) 0) (fAt2 fIsSucc 1 0))

private lemma fIsNum_eval (h : BaseModel s) :
    ∀ (m : ℕ) (ρ : Fin 1 → W), (fIsNum m).Eval s ρ ↔ ρ 0 = numEl h m
  | 0, ρ => isEmpty_iff h (ρ 0)
  | m + 1, ρ => by
    refine (fEx_eval s _ _).trans ?_
    constructor
    · rintro ⟨y, hy⟩
      rcases (fAnd_eval s _ _ _).1 hy with ⟨h1, h2⟩
      have hy0 : y = numEl h m := ((fRename_eval s _ _ _).trans (fIsNum_eval h m _)).1 h1
      have hs0 : ρ 0 = succEl h y :=
        (isSucc_iff h (ρ 0) y).1 (((fRename_eval s _ _ _).trans (fIsSucc_eval s _)).1 h2)
      rw [hs0, hy0, numEl]
    · intro hρ
      refine ⟨numEl h m, (fAnd_eval s _ _ _).2 ⟨?_, ?_⟩⟩
      · exact ((fRename_eval s _ _ _).trans (fIsNum_eval h m _)).2 rfl
      · exact ((fRename_eval s _ _ _).trans (fIsSucc_eval s _)).2
          ((isSucc_iff h (ρ 0) (numEl h m)).2 hρ)

private lemma consEnv_iff (h : BaseModel s) (σ' a σ n : W) :
    ConsEnvP s σ' a σ n ↔
      IsEnvP s σ' (succEl h n) ∧ s (kpair h (emptyEl h) a) σ' ∧
      ∀ i val : W, s i n → s (kpair h i val) σ → s (kpair h (succEl h i) val) σ' := by
  simp only [ConsEnvP, isSucc_iff h, isEmpty_iff h, memKPair_iff h, exists_eq_left]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun _ => forall_congr' fun _ =>
      ⟨fun H hi hv => H _ hi hv rfl, fun H _ hi hv hsi => hsi ▸ H hi hv⟩))

private def EnvRep (h : BaseModel s) {l : ℕ} (ρ : Fin l → W) (σ : W) : Prop :=
  IsEnvP s σ (numEl h l) ∧ ∀ i : Fin l, s (kpair h (numEl h i.1) (ρ i)) σ

private lemma isEnv_val_eq (h : BaseModel s) {σ n i v₁ v₂ : W}
    (hσ : IsEnvP s σ n) (hi : s i n)
    (h1 : s (kpair h i v₁) σ) (h2 : s (kpair h i v₂) σ) : v₁ = v₂ := by
  rcases hσ.2 i hi with ⟨v₀, _, hu⟩
  exact (hu v₁ ((memKPair_iff h _ _ _).2 h1)).trans (hu v₂ ((memKPair_iff h _ _ _).2 h2)).symm

private lemma envRep_cons (h : BaseModel s) {l : ℕ} {ρ : Fin l → W} {σ σ' : W} (a : W)
    (hρ : EnvRep h ρ σ) (hc : ConsEnvP s σ' a σ (numEl h l)) :
    EnvRep h (Fin.cons a ρ) σ' := by
  rcases (consEnv_iff h σ' a σ (numEl h l)).1 hc with ⟨hE, h0, hS⟩
  refine ⟨hE, fun i => Fin.cases h0 (fun j => ?_) i⟩
  exact hS (numEl h j.1) (ρ j) ((numEl_mem_numEl_iff h j.1 l).2 j.2) (hρ.2 j)

private lemma exists_envRep (h : BaseModel s) :
    ∀ {l : ℕ} (ρ : Fin l → W), ∃ σ : W, EnvRep h ρ σ
  | 0, _ => by
    refine ⟨emptyEl h, ⟨⟨fun p hp => False.elim (emptyEl_spec h p hp),
      fun i hi => False.elim (emptyEl_spec h i hi)⟩, fun i => i.elim0⟩⟩
  | l + 1, ρ => by
    rcases exists_envRep h (Fin.tail ρ) with ⟨σ, hσ⟩
    rcases h.consEnv (omegaEl h) (numEl h l) σ (ρ 0) (omegaEl_core h)
      (numEl_mem_omega h l) hσ.1 with ⟨σ', hc⟩
    have h1 := envRep_cons h (ρ 0) hσ hc
    rw [Fin.cons_self_tail] at h1
    exact ⟨σ', h1⟩

private lemma envRep_unique (h : BaseModel s) {l : ℕ} {ρ : Fin l → W} {σ₁ σ₂ : W}
    (h1 : EnvRep h ρ σ₁) (h2 : EnvRep h ρ σ₂) : σ₁ = σ₂ := by
  refine h.ext σ₁ σ₂ fun p => ?_
  have hmem : ∀ {τ : W}, EnvRep h ρ τ →
      (s p τ ↔ ∃ i : Fin l, p = kpair h (numEl h i.1) (ρ i)) := by
    intro τ hτ
    constructor
    · intro hp
      rcases hτ.1.1 p hp with ⟨idx, val, hidx, hkp⟩
      rcases (mem_numEl_iff h l idx).1 hidx with ⟨j, hj, rfl⟩
      have hp' : p = kpair h (numEl h j) val := (isKPair_iff h _ _ _).1 hkp
      rw [hp'] at hp
      have hveq : val = ρ ⟨j, hj⟩ := isEnv_val_eq h hτ.1 hidx hp (hτ.2 ⟨j, hj⟩)
      exact ⟨⟨j, hj⟩, hp'.trans (by rw [hveq])⟩
    · rintro ⟨i, rfl⟩
      exact hτ.2 i
  rw [hmem h1, hmem h2]

/-! ## Section 4: Bounded-depth Tarski truth predicate, scheme, and diagonalization -/

private def TarskiLeP {W : Type v} (s : W → W → Prop) (Y : Set W) (k : W) : Prop :=
  ∀ w sk : W, IsOmegaCoreP s w → IsSuccP s sk k →
    ∀ d n σ : W, s d sk → s n w → IsEnvP s σ n →
      (∀ i j f t : W, s i n → s j n →
        (∃ c₀ p : W, (fIsNum 0).Eval s ![c₀] ∧ IsKPairP s p i j ∧ IsKPairP s f c₀ p) →
        IsTup4P s t d n f σ →
        (t ∈ Y ↔ ∃ val : W, MemKPairP s i val σ ∧ MemKPairP s j val σ)) ∧
      (∀ i j f t : W, s i n → s j n →
        (∃ c₁ p : W, (fIsNum 1).Eval s ![c₁] ∧ IsKPairP s p i j ∧ IsKPairP s f c₁ p) →
        IsTup4P s t d n f σ →
        (t ∈ Y ↔ ∃ v₁ v₂ : W, MemKPairP s i v₁ σ ∧ MemKPairP s j v₂ σ ∧ s v₁ v₂)) ∧
      (∀ f t : W,
        (∃ c₂ c₀ : W, (fIsNum 2).Eval s ![c₂] ∧ (fIsNum 0).Eval s ![c₀] ∧ IsKPairP s f c₂ c₀) →
        IsTup4P s t d n f σ → t ∉ Y) ∧
      (∀ d' g₁ g₂ f t t₁ t₂ : W, s d' sk → IsSuccP s d d' →
        (∃ c₃ p : W, (fIsNum 3).Eval s ![c₃] ∧ IsKPairP s p g₁ g₂ ∧ IsKPairP s f c₃ p) →
        IsTup4P s t d n f σ → IsTup4P s t₁ d' n g₁ σ → IsTup4P s t₂ d' n g₂ σ →
        (t ∈ Y ↔ (t₁ ∈ Y → t₂ ∈ Y))) ∧
      (∀ d' sn g f t : W, s d' sk → IsSuccP s d d' → IsSuccP s sn n →
        (∃ c₄ : W, (fIsNum 4).Eval s ![c₄] ∧ IsKPairP s f c₄ g) →
        IsTup4P s t d n f σ →
        (t ∈ Y ↔ ∀ a σ' t' : W, ConsEnvP s σ' a σ n → IsTup4P s t' d' sn g σ' → t' ∈ Y))

private lemma tarskiLe_clean (h : BaseModel s) (Y : Set W) (k : W) :
    TarskiLeP s Y k ↔
      ∀ d n σ : W, s d (succEl h k) → s n (omegaEl h) → IsEnvP s σ n →
        (∀ i j : W, s i n → s j n →
          (tup4 h d n (kpair h (numEl h 0) (kpair h i j)) σ ∈ Y ↔
            ∃ val : W, s (kpair h i val) σ ∧ s (kpair h j val) σ)) ∧
        (∀ i j : W, s i n → s j n →
          (tup4 h d n (kpair h (numEl h 1) (kpair h i j)) σ ∈ Y ↔
            ∃ v₁ v₂ : W, s (kpair h i v₁) σ ∧ s (kpair h j v₂) σ ∧ s v₁ v₂)) ∧
        (tup4 h d n (kpair h (numEl h 2) (numEl h 0)) σ ∉ Y) ∧
        (∀ d' g₁ g₂ : W, s d' (succEl h k) → d = succEl h d' →
          (tup4 h d n (kpair h (numEl h 3) (kpair h g₁ g₂)) σ ∈ Y ↔
            (tup4 h d' n g₁ σ ∈ Y → tup4 h d' n g₂ σ ∈ Y))) ∧
        (∀ d' g : W, s d' (succEl h k) → d = succEl h d' →
          (tup4 h d n (kpair h (numEl h 4) g) σ ∈ Y ↔
            ∀ a σ' : W, ConsEnvP s σ' a σ n → tup4 h d' (succEl h n) g σ' ∈ Y)) := by
  simp only [TarskiLeP, isOmegaCore_iff h, isSucc_iff h, fIsNum_eval h, isKPair_iff h,
    isTup4_iff h, memKPair_iff h, Matrix.cons_val_zero, exists_eq_left]
  constructor
  · intro H d n σ hd hn hσ
    rcases H _ _ rfl rfl d n σ hd hn hσ with ⟨H0, H1, H2, H3, H4⟩
    exact ⟨fun i j hi hj => H0 i j _ _ hi hj ⟨_, _, rfl, rfl, rfl⟩ rfl,
      fun i j hi hj => H1 i j _ _ hi hj ⟨_, _, rfl, rfl, rfl⟩ rfl,
      H2 _ _ ⟨_, _, rfl, rfl, rfl⟩ rfl,
      fun d' g₁ g₂ hd' hdd' => H3 d' g₁ g₂ _ _ _ _ hd' hdd' ⟨_, _, rfl, rfl, rfl⟩ rfl rfl rfl,
      fun d' g hd' hdd' => (H4 d' _ g _ _ hd' hdd' rfl rfl rfl).trans
        (forall_congr' fun a => forall_congr' fun σ' =>
          ⟨fun H' hc => H' _ hc rfl, fun H' _ hc ht => ht ▸ H' hc⟩)⟩
  · rintro H _ _ rfl rfl d n σ hd hn hσ
    rcases H d n σ hd hn hσ with ⟨H0, H1, H2, H3, H4⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro i j _ _ hi hj ⟨_, _, rfl, rfl, rfl⟩ rfl; exact H0 i j hi hj
    · rintro i j _ _ hi hj ⟨_, _, rfl, rfl, rfl⟩ rfl; exact H1 i j hi hj
    · rintro _ _ ⟨_, _, rfl, rfl, rfl⟩ rfl; exact H2
    · rintro d' g₁ g₂ _ _ _ _ hd' hdd' ⟨_, _, rfl, rfl, rfl⟩ rfl rfl rfl
      exact H3 d' g₁ g₂ hd' hdd'
    · rintro d' _ g _ _ hd' hdd' rfl rfl rfl
      refine (H4 d' g hd' hdd').trans (forall_congr' fun a => forall_congr' fun σ' => ?_)
      exact ⟨fun H' _ hc ht => ht ▸ H' hc, fun H' hc => H' _ hc rfl⟩

/-- Coded tag builders `fTagPair m : SetFormula 3` asserting `v_0 = <num m, <v_1, v_2>>`. -/
private def fTagPair (m : ℕ) : SetFormula 3 :=
  fEx (fEx (fAnd (fAt1 (fIsNum m) 1)
    (fAnd (fAt3 fIsKPair 0 3 4) (fAt3 fIsKPair 2 1 0))))

private lemma fIsNum_congr {W : Type v} (s : W → W → Prop) (m : ℕ)
    {ρ₁ ρ₂ : Fin 1 → W} (h : ρ₁ 0 = ρ₂ 0) :
    (fIsNum m).Eval s ρ₁ ↔ (fIsNum m).Eval s ρ₂ := by
  have heq : ρ₁ = ρ₂ := funext fun i => (Fin.eq_zero i).symm ▸ h
  rw [heq]

private lemma fTagPair_eval {W : Type v} (s : W → W → Prop) (m : ℕ) (ρ : Fin 3 → W) :
    (fTagPair m).Eval s ρ ↔
      ∃ cm p : W, (fIsNum m).Eval s ![cm] ∧ IsKPairP s p (ρ 1) (ρ 2) ∧ IsKPairP s (ρ 0) cm p := by
  refine (fEx_eval s _ _).trans (exists_congr fun cm => ?_)
  refine (fEx_eval s _ _).trans (exists_congr fun p => ?_)
  refine (fAnd_eval s _ _ _).trans (and_congr
    ((fRename_eval s _ _ _).trans (fIsNum_congr s m rfl)) ?_)
  exact (fAnd_eval s _ _ _).trans (and_congr
    ((fRename_eval s _ _ _).trans (fIsKPair_eval s _))
    ((fRename_eval s _ _ _).trans (fIsKPair_eval s _)))

private def fTagFalsum : SetFormula 1 :=
  fEx (fEx (fAnd (fAt1 (fIsNum 2) 1)
    (fAnd (fAt1 (fIsNum 0) 0) (fAt3 fIsKPair 2 1 0))))

private lemma fTagFalsum_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 1 → W) :
    fTagFalsum.Eval s ρ ↔
      ∃ c₂ c₀ : W, (fIsNum 2).Eval s ![c₂] ∧ (fIsNum 0).Eval s ![c₀] ∧ IsKPairP s (ρ 0) c₂ c₀ := by
  refine (fEx_eval s _ _).trans (exists_congr fun c₂ => ?_)
  refine (fEx_eval s _ _).trans (exists_congr fun c₀ => ?_)
  refine (fAnd_eval s _ _ _).trans (and_congr
    ((fRename_eval s _ _ _).trans (fIsNum_congr s 2 rfl)) ?_)
  exact (fAnd_eval s _ _ _).trans (and_congr
    ((fRename_eval s _ _ _).trans (fIsNum_congr s 0 rfl))
    ((fRename_eval s _ _ _).trans (fIsKPair_eval s _)))

private def fTagAll : SetFormula 2 :=
  fEx (fAnd (fAt1 (fIsNum 4) 0) (fAt3 fIsKPair 1 0 2))

private lemma fTagAll_eval {W : Type v} (s : W → W → Prop) (ρ : Fin 2 → W) :
    fTagAll.Eval s ρ ↔
      ∃ c₄ : W, (fIsNum 4).Eval s ![c₄] ∧ IsKPairP s (ρ 0) c₄ (ρ 1) := by
  refine (fEx_eval s _ _).trans (exists_congr fun c₄ => ?_)
  exact (fAnd_eval s _ _ _).trans (and_congr
    ((fRename_eval s _ _ _).trans (fIsNum_congr s 4 rfl))
    ((fRename_eval s _ _ _).trans (fIsKPair_eval s _)))

/-- Slice accessors on `X : Set W` using disjoint numeral tags `0, 1, 2`. -/
private def InSlice0 {W : Type v} (s : W → W → Prop) (X : Set W) (k : W) : Prop :=
  ∃ c₀ z : W, (fIsNum 0).Eval s ![c₀] ∧ IsKPairP s z c₀ k ∧ z ∈ X

private def InSlice1 {W : Type v} (s : W → W → Prop) (X : Set W) (u : W) : Prop :=
  ∃ c₁ z : W, (fIsNum 1).Eval s ![c₁] ∧ IsKPairP s z c₁ u ∧ z ∈ X

private def InSlice2 {W : Type v} (s : W → W → Prop) (X : Set W) (k u : W) : Prop :=
  ∃ c₂ p z : W, (fIsNum 2).Eval s ![c₂] ∧ IsKPairP s p k u ∧ IsKPairP s z c₂ p ∧ z ∈ X

private def Slice2Set {W : Type v} (s : W → W → Prop) (X : Set W) (k : W) : Set W :=
  {u | InSlice2 s X k u}

private def sInSlice (tag : ℕ) : SchemeFormula 1 :=
  sEx (sEx (sAnd (sAt1 (fIsNum tag) 1) (sAnd (sAt3 fIsKPair 0 1 2) (.inSet 0))))

private def sInSlice2 : SchemeFormula 2 :=
  sEx (sEx (sEx (sAnd (sAt1 (fIsNum 2) 2)
    (sAnd (sAt3 fIsKPair 1 3 4) (sAnd (sAt3 fIsKPair 0 2 1) (.inSet 0))))))

private def sInS0 {n : ℕ} (i : Fin n) : SchemeFormula n :=
  sRename ![i] (sInSlice 0)

private def sInS1 {n : ℕ} (i : Fin n) : SchemeFormula n :=
  sRename ![i] (sInSlice 1)

private def sInS2 {n : ℕ} (ik iu : Fin n) : SchemeFormula n :=
  sRename ![ik, iu] sInSlice2

private lemma sInSlice0_eval {W : Type v} (s : W → W → Prop) (X : Set W) (ρ : Fin 1 → W) :
    (sInSlice 0).Eval s X ρ ↔ InSlice0 s X (ρ 0) := by
  refine (sEx_eval s X _ _).trans (exists_congr fun c₀ => ?_)
  refine (sEx_eval s X _ _).trans (exists_congr fun z => ?_)
  refine (sAnd_eval s X _ _ _).trans (and_congr
    ((sLift_eval s X _ _).trans ((fRename_eval s _ _ _).trans (fIsNum_congr s 0 rfl))) ?_)
  exact (sAnd_eval s X _ _ _).trans (and_congr
    ((sLift_eval s X _ _).trans ((fRename_eval s _ _ _).trans (fIsKPair_eval s _))) Iff.rfl)

private lemma sInSlice1_eval {W : Type v} (s : W → W → Prop) (X : Set W) (ρ : Fin 1 → W) :
    (sInSlice 1).Eval s X ρ ↔ InSlice1 s X (ρ 0) := by
  refine (sEx_eval s X _ _).trans (exists_congr fun c₁ => ?_)
  refine (sEx_eval s X _ _).trans (exists_congr fun z => ?_)
  refine (sAnd_eval s X _ _ _).trans (and_congr
    ((sLift_eval s X _ _).trans ((fRename_eval s _ _ _).trans (fIsNum_congr s 1 rfl))) ?_)
  exact (sAnd_eval s X _ _ _).trans (and_congr
    ((sLift_eval s X _ _).trans ((fRename_eval s _ _ _).trans (fIsKPair_eval s _))) Iff.rfl)

private lemma sInSlice2_eval {W : Type v} (s : W → W → Prop) (X : Set W) (ρ : Fin 2 → W) :
    sInSlice2.Eval s X ρ ↔ ρ 1 ∈ Slice2Set s X (ρ 0) := by
  refine (sEx_eval s X _ _).trans (exists_congr fun c₂ => ?_)
  refine (sEx_eval s X _ _).trans (exists_congr fun p => ?_)
  refine (sEx_eval s X _ _).trans (exists_congr fun z => ?_)
  refine (sAnd_eval s X _ _ _).trans (and_congr
    ((sLift_eval s X _ _).trans ((fRename_eval s _ _ _).trans (fIsNum_congr s 2 rfl))) ?_)
  refine (sAnd_eval s X _ _ _).trans (and_congr
    ((sLift_eval s X _ _).trans ((fRename_eval s _ _ _).trans (fIsKPair_eval s _))) ?_)
  exact (sAnd_eval s X _ _ _).trans (and_congr
    ((sLift_eval s X _ _).trans ((fRename_eval s _ _ _).trans (fIsKPair_eval s _))) Iff.rfl)

/-- Clauses 1--5 of `TarskiLeP` in context `[σ=0, n=1, d=2, sk=3, w=4, k=5]`. -/
private def sTarskiC0 : SchemeFormula 6 :=
  .all (.all (.all (.all (.imp (.mem 3 5) (.imp (.mem 2 5)
    (.imp (sAt3 (fTagPair 0) 1 3 2) (.imp (sAt5 fIsTup4 0 6 5 1 4)
      (sIff (sInS2 9 0)
        (sEx (sAnd (sAt3 fMemKPair 4 0 5) (sAt3 fMemKPair 3 0 5)))))))))))

private def sTarskiC1 : SchemeFormula 6 :=
  .all (.all (.all (.all (.imp (.mem 3 5) (.imp (.mem 2 5)
    (.imp (sAt3 (fTagPair 1) 1 3 2) (.imp (sAt5 fIsTup4 0 6 5 1 4)
      (sIff (sInS2 9 0)
        (sEx (sEx (sAnd (sAt3 fMemKPair 5 1 6)
          (sAnd (sAt3 fMemKPair 4 0 6) (.mem 1 0)))))))))))))

private def sTarskiC2 : SchemeFormula 6 :=
  .all (.all (.imp (sAt1 fTagFalsum 1) (.imp (sAt5 fIsTup4 0 4 3 1 2)
    (sNot (sInS2 7 0)))))

private def sTarskiC3 : SchemeFormula 6 :=
  .all (.all (.all (.all (.all (.all (.all
    (.imp (.mem 6 10) (.imp (sAt2 fIsSucc 9 6)
      (.imp (sAt3 (fTagPair 3) 3 5 4)
        (.imp (sAt5 fIsTup4 2 9 8 3 7)
          (.imp (sAt5 fIsTup4 1 6 8 5 7)
            (.imp (sAt5 fIsTup4 0 6 8 4 7)
              (sIff (sInS2 12 2) (.imp (sInS2 12 1) (sInS2 12 0)))))))))))))))

private def sTarskiC4 : SchemeFormula 6 :=
  .all (.all (.all (.all (.all
    (.imp (.mem 4 8) (.imp (sAt2 fIsSucc 7 4) (.imp (sAt2 fIsSucc 3 6)
      (.imp (sAt2 fTagAll 1 2) (.imp (sAt5 fIsTup4 0 7 6 1 5)
        (sIff (sInS2 10 0)
          (.all (.all (.all (.imp (sAt4 fConsEnv 1 2 8 9)
            (.imp (sAt5 fIsTup4 0 7 6 5 1) (sInS2 13 0))))))))))))))))

private def sTarskiLe : SchemeFormula 1 :=
  .all (.all (.imp (sAt1 fIsOmegaCore 1) (.imp (sAt2 fIsSucc 0 2)
    (.all (.all (.all (.imp (.mem 2 3) (.imp (.mem 1 4) (.imp (sAt2 fIsEnv 0 1)
      (sAnd sTarskiC0 (sAnd sTarskiC1 (sAnd sTarskiC2 (sAnd sTarskiC3 sTarskiC4)))))))))))))

private lemma sTarskiLe_eval {W : Type v} (s : W → W → Prop) (X : Set W) (ρ : Fin 1 → W) :
    sTarskiLe.Eval s X ρ ↔ TarskiLeP s (Slice2Set s X (ρ 0)) (ρ 0) := by
  have liftIff : ∀ {m n : ℕ} (φ : SetFormula m) (ξ : Fin m → Fin n) (τ : Fin n → W),
      (sLift (fRename ξ φ)).Eval s X τ ↔ φ.Eval s (τ ∘ ξ) :=
    fun φ ξ τ => (sLift_eval s X _ τ).trans (fRename_eval s ξ φ τ)
  refine forall_congr' fun w => forall_congr' fun sk =>
    imp_congr ((liftIff _ _ _).trans (fIsOmegaCore_eval s _))
      (imp_congr ((liftIff _ _ _).trans (fIsSucc_eval s _)) ?_)
  refine forall_congr' fun d => forall_congr' fun n => forall_congr' fun σ =>
    imp_congr Iff.rfl (imp_congr Iff.rfl
      (imp_congr ((liftIff _ _ _).trans (fIsEnv_eval s _)) ?_))
  refine (sAnd_eval s X _ _ _).trans (and_congr ?_ ((sAnd_eval s X _ _ _).trans
    (and_congr ?_ ((sAnd_eval s X _ _ _).trans (and_congr ?_
      ((sAnd_eval s X _ _ _).trans (and_congr ?_ ?_)))))))
  · refine forall_congr' fun i => forall_congr' fun j =>
      forall_congr' fun f => forall_congr' fun t =>
      imp_congr Iff.rfl (imp_congr Iff.rfl
        (imp_congr ((liftIff _ _ _).trans (fTagPair_eval s 0 _))
          (imp_congr ((liftIff _ _ _).trans (fIsTup4_eval s _)) ?_)))
    refine (sIff_eval s X _ _ _).trans (iff_congr
      ((sRename_eval s X _ _ _).trans (sInSlice2_eval s X _)) ?_)
    refine (sEx_eval s X _ _).trans (exists_congr fun val => ?_)
    exact (sAnd_eval s X _ _ _).trans (and_congr
      ((liftIff _ _ _).trans (fMemKPair_eval s _))
      ((liftIff _ _ _).trans (fMemKPair_eval s _)))
  · refine forall_congr' fun i => forall_congr' fun j =>
      forall_congr' fun f => forall_congr' fun t =>
      imp_congr Iff.rfl (imp_congr Iff.rfl
        (imp_congr ((liftIff _ _ _).trans (fTagPair_eval s 1 _))
          (imp_congr ((liftIff _ _ _).trans (fIsTup4_eval s _)) ?_)))
    refine (sIff_eval s X _ _ _).trans (iff_congr
      ((sRename_eval s X _ _ _).trans (sInSlice2_eval s X _)) ?_)
    refine (sEx_eval s X _ _).trans (exists_congr fun v₁ => ?_)
    refine (sEx_eval s X _ _).trans (exists_congr fun v₂ => ?_)
    exact (sAnd_eval s X _ _ _).trans (and_congr
      ((liftIff _ _ _).trans (fMemKPair_eval s _))
      ((sAnd_eval s X _ _ _).trans (and_congr
        ((liftIff _ _ _).trans (fMemKPair_eval s _)) Iff.rfl)))
  · refine forall_congr' fun f => forall_congr' fun t =>
      imp_congr ((liftIff _ _ _).trans (fTagFalsum_eval s _))
        (imp_congr ((liftIff _ _ _).trans (fIsTup4_eval s _)) ?_)
    exact not_congr ((sRename_eval s X _ _ _).trans (sInSlice2_eval s X _))
  · refine forall_congr' fun d' => forall_congr' fun g₁ => forall_congr' fun g₂ =>
      forall_congr' fun f => forall_congr' fun t =>
      forall_congr' fun t₁ => forall_congr' fun t₂ =>
      imp_congr Iff.rfl (imp_congr ((liftIff _ _ _).trans (fIsSucc_eval s _))
        (imp_congr ((liftIff _ _ _).trans (fTagPair_eval s 3 _))
          (imp_congr ((liftIff _ _ _).trans (fIsTup4_eval s _))
            (imp_congr ((liftIff _ _ _).trans (fIsTup4_eval s _))
              (imp_congr ((liftIff _ _ _).trans (fIsTup4_eval s _)) ?_)))))
    exact (sIff_eval s X _ _ _).trans (iff_congr
      ((sRename_eval s X _ _ _).trans (sInSlice2_eval s X _))
      (imp_congr ((sRename_eval s X _ _ _).trans (sInSlice2_eval s X _))
        ((sRename_eval s X _ _ _).trans (sInSlice2_eval s X _))))
  · refine forall_congr' fun d' => forall_congr' fun sn => forall_congr' fun g =>
      forall_congr' fun f => forall_congr' fun t =>
      imp_congr Iff.rfl (imp_congr ((liftIff _ _ _).trans (fIsSucc_eval s _))
        (imp_congr ((liftIff _ _ _).trans (fIsSucc_eval s _))
          (imp_congr ((liftIff _ _ _).trans (fTagAll_eval s _))
            (imp_congr ((liftIff _ _ _).trans (fIsTup4_eval s _)) ?_))))
    refine (sIff_eval s X _ _ _).trans (iff_congr
      ((sRename_eval s X _ _ _).trans (sInSlice2_eval s X _)) ?_)
    refine forall_congr' fun a => forall_congr' fun σ' => forall_congr' fun t' =>
      imp_congr ((liftIff _ _ _).trans (fConsEnv_eval s _))
        (imp_congr ((liftIff _ _ _).trans (fIsTup4_eval s _))
          ((sRename_eval s X _ _ _).trans (sInSlice2_eval s X _)))

/-- Second-order well-foundedness, separation, and replacement predicates on a set `Z`. -/
private def WFP {W : Type v} (s : W → W → Prop) (Z : Set W) : Prop :=
  (∃ x : W, x ∈ Z) → ∃ x : W, x ∈ Z ∧ ∀ y : W, y ∈ Z → ¬ s y x

private def FullSepP {W : Type v} (s : W → W → Prop) (Z : Set W) : Prop :=
  ∀ a : W, ∃ b : W, ∀ y : W, s y b ↔ s y a ∧ y ∈ Z

private def FullReplP {W : Type v} (s : W → W → Prop) (Z : Set W) : Prop :=
  ∀ a : W,
    (∀ x y₁ y₂ p₁ p₂ : W, s x a →
      IsKPairP s p₁ x y₁ → p₁ ∈ Z → IsKPairP s p₂ x y₂ → p₂ ∈ Z → y₁ = y₂) →
    ∃ b : W, ∀ y : W, s y b ↔ ∃ x p : W, s x a ∧ IsKPairP s p x y ∧ p ∈ Z

private def sWF1 : SchemeFormula 0 :=
  .imp (sEx (sInS1 0))
    (sEx (sAnd (sInS1 0) (.all (.imp (sInS1 0) (sNot (.mem 0 1))))))

private def sFullSep1 : SchemeFormula 0 :=
  .all (sEx (.all (sIff (.mem 0 1) (sAnd (.mem 0 2) (sInS1 0)))))

private def sFullRepl1 : SchemeFormula 0 :=
  .all (.imp
    (.all (.all (.all (.all (.all
      (.imp (.mem 4 5) (.imp (sAt3 fIsKPair 1 4 3) (.imp (sInS1 1)
        (.imp (sAt3 fIsKPair 0 4 2) (.imp (sInS1 0) (.eq 3 2)))))))))))
    (sEx (.all (sIff (.mem 0 1)
      (sEx (sEx (sAnd (.mem 1 4) (sAnd (sAt3 fIsKPair 0 1 2) (sInS1 0)))))))))

/-- Guarded induction clause `alpha(X)` and guarded second-order ZFC clause `beta(X)`. -/
private def sAlpha : SchemeFormula 0 :=
  .all (.imp (sAt1 fIsOmegaCore 0)
    (.imp (.all (.imp (.mem 0 1) (sIff (sInS0 0) (sRename ![0] sTarskiLe))))
      (.imp
        (sAnd (.all (.imp (sAt1 fIsEmpty 0) (sInS0 0)))
          (.all (.all (.imp (.mem 1 2) (.imp (sAt2 fIsSucc 0 1)
            (.imp (sInS0 1) (sInS0 0)))))))
        (.all (.imp (.mem 0 1) (sInS0 0))))))

private def sBeta : SchemeFormula 0 :=
  .all (.imp (sAt1 fIsOmegaCore 0)
    (.imp (.all (.imp (.mem 0 1) (sRename ![0] sTarskiLe)))
      (sRename Fin.elim0 (sAnd sWF1 (sAnd sFullSep1 sFullRepl1)))))

private def wilkieScheme : SchemeFormula 0 :=
  sAnd sAlpha sBeta

private lemma wilkieScheme_eval {W : Type v} (s : W → W → Prop) (X : Set W)
    (ρ : Fin 0 → W) :
    wilkieScheme.Eval s X ρ ↔
      (∀ w : W, IsOmegaCoreP s w →
        (∀ k : W, s k w → (InSlice0 s X k ↔ TarskiLeP s (Slice2Set s X k) k)) →
        ((∀ e : W, IsEmptyP s e → InSlice0 s X e) ∧
          (∀ k sk : W, s k w → IsSuccP s sk k → InSlice0 s X k → InSlice0 s X sk)) →
        (∀ k : W, s k w → InSlice0 s X k)) ∧
      (∀ w : W, IsOmegaCoreP s w →
        (∀ k : W, s k w → TarskiLeP s (Slice2Set s X k) k) →
        WFP s {u | InSlice1 s X u} ∧ FullSepP s {u | InSlice1 s X u} ∧
          FullReplP s {u | InSlice1 s X u}) := by
  have in0 : ∀ {n : ℕ} (i : Fin n) (τ : Fin n → W),
      (sInS0 i).Eval s X τ ↔ InSlice0 s X (τ i) :=
    fun i τ => (sRename_eval s X _ _ τ).trans (sInSlice0_eval s X _)
  have in1 : ∀ {n : ℕ} (i : Fin n) (τ : Fin n → W),
      (sInS1 i).Eval s X τ ↔ InSlice1 s X (τ i) :=
    fun i τ => (sRename_eval s X _ _ τ).trans (sInSlice1_eval s X _)
  have liftIff : ∀ {m n : ℕ} (φ : SetFormula m) (ξ : Fin m → Fin n) (τ : Fin n → W),
      (sLift (fRename ξ φ)).Eval s X τ ↔ φ.Eval s (τ ∘ ξ) :=
    fun φ ξ τ => (sLift_eval s X _ τ).trans (fRename_eval s ξ φ τ)
  refine (sAnd_eval s X _ _ ρ).trans (and_congr ?_ ?_)
  · refine forall_congr' fun w =>
      imp_congr ((liftIff _ _ _).trans (fIsOmegaCore_eval s _)) (imp_congr ?_ (imp_congr ?_ ?_))
    · refine forall_congr' fun k => imp_congr Iff.rfl ?_
      exact (sIff_eval s X _ _ _).trans (iff_congr (in0 _ _)
        ((sRename_eval s X _ _ _).trans (sTarskiLe_eval s X _)))
    · refine (sAnd_eval s X _ _ _).trans (and_congr ?_ ?_)
      · exact forall_congr' fun e => imp_congr (liftIff _ _ _) (in0 _ _)
      · exact forall_congr' fun k => forall_congr' fun sk =>
          imp_congr Iff.rfl (imp_congr ((liftIff _ _ _).trans (fIsSucc_eval s _))
            (imp_congr (in0 _ _) (in0 _ _)))
    · exact forall_congr' fun k => imp_congr Iff.rfl (in0 _ _)
  · refine forall_congr' fun w =>
      imp_congr ((liftIff _ _ _).trans (fIsOmegaCore_eval s _)) (imp_congr ?_ ?_)
    · exact forall_congr' fun k => imp_congr Iff.rfl
        ((sRename_eval s X _ _ _).trans (sTarskiLe_eval s X _))
    · refine (sRename_eval s X Fin.elim0 _ _).trans
        ((sAnd_eval s X _ _ _).trans (and_congr ?_
          ((sAnd_eval s X _ _ _).trans (and_congr ?_ ?_))))
      · refine imp_congr ((sEx_eval s X _ _).trans (exists_congr fun _ => in1 _ _)) ?_
        refine (sEx_eval s X _ _).trans (exists_congr fun x => ?_)
        exact (sAnd_eval s X _ _ _).trans (and_congr (in1 _ _)
          (forall_congr' fun y => imp_congr (in1 _ _) Iff.rfl))
      · refine forall_congr' fun a => (sEx_eval s X _ _).trans (exists_congr fun b => ?_)
        exact forall_congr' fun y => (sIff_eval s X _ _ _).trans
          (iff_congr Iff.rfl ((sAnd_eval s X _ _ _).trans (and_congr Iff.rfl (in1 _ _))))
      · refine forall_congr' fun a => imp_congr ?_ ?_
        · refine forall_congr' fun x => forall_congr' fun y₁ => forall_congr' fun y₂ =>
            forall_congr' fun p₁ => forall_congr' fun p₂ => ?_
          exact imp_congr Iff.rfl (imp_congr ((liftIff _ _ _).trans (fIsKPair_eval s _))
            (imp_congr (in1 _ _) (imp_congr ((liftIff _ _ _).trans (fIsKPair_eval s _))
              (imp_congr (in1 _ _) Iff.rfl))))
        · refine (sEx_eval s X _ _).trans (exists_congr fun b => forall_congr' fun y => ?_)
          refine (sIff_eval s X _ _ _).trans (iff_congr Iff.rfl ?_)
          refine (sEx_eval s X _ _).trans (exists_congr fun x =>
            (sEx_eval s X _ _).trans (exists_congr fun p => ?_))
          exact (sAnd_eval s X _ _ _).trans (and_congr Iff.rfl
            ((sAnd_eval s X _ _ _).trans (and_congr
              ((liftIff _ _ _).trans (fIsKPair_eval s _)) (in1 _ _))))

private lemma inSlice0_iff {W : Type v} {s : W → W → Prop} (h : BaseModel s)
    (X : Set W) (k : W) : InSlice0 s X k ↔ kpair h (numEl h 0) k ∈ X := by
  simp only [InSlice0, fIsNum_eval h, isKPair_iff h, Matrix.cons_val_zero]
  exact ⟨fun ⟨_, _, rfl, rfl, hz⟩ => hz, fun hz => ⟨_, _, rfl, rfl, hz⟩⟩

private lemma inSlice1_iff {W : Type v} {s : W → W → Prop} (h : BaseModel s)
    (X : Set W) (u : W) : InSlice1 s X u ↔ kpair h (numEl h 1) u ∈ X := by
  simp only [InSlice1, fIsNum_eval h, isKPair_iff h, Matrix.cons_val_zero]
  exact ⟨fun ⟨_, _, rfl, rfl, hz⟩ => hz, fun hz => ⟨_, _, rfl, rfl, hz⟩⟩

private lemma mem_slice2_iff {W : Type v} {s : W → W → Prop} (h : BaseModel s)
    (X : Set W) (k u : W) : u ∈ Slice2Set s X k ↔ kpair h (numEl h 2) (kpair h k u) ∈ X := by
  change InSlice2 s X k u ↔ _
  simp only [InSlice2, fIsNum_eval h, isKPair_iff h, Matrix.cons_val_zero]
  exact ⟨fun ⟨_, _, _, rfl, rfl, rfl, hz⟩ => hz, fun hz => ⟨_, _, _, rfl, rfl, rfl, hz⟩⟩

/-- Property 1: the empty set never satisfies `TarskiLeP` at any `k in omega`. -/
private lemma not_tarskiLe_empty {W : Type v} {s : W → W → Prop} (h : BaseModel s)
    {k : W} (hk : s k (omegaEl h)) : ¬ TarskiLeP s ∅ k := by
  intro hT
  rcases exists_envRep h ![emptyEl h] with ⟨σ, hσ⟩
  have hd : s (emptyEl h) (succEl h k) := emptyEl_mem_succ_omega h hk
  have hn : s (numEl h 1) (omegaEl h) := numEl_mem_omega h 1
  have h01 : s (numEl h 0) (numEl h 1) := (numEl_mem_numEl_iff h 0 1).2 Nat.zero_lt_one
  have hc0 := ((tarskiLe_clean h ∅ k).1 hT (emptyEl h) (numEl h 1) σ hd hn hσ.1).1
    (numEl h 0) (numEl h 0) h01 h01
  exact hc0.2 ⟨emptyEl h, hσ.2 0, hσ.2 0⟩

/-- Property 2: at every standard numeral `numEl h m`, true bounded-depth satisfaction exists. -/
private def trueSatAt {W : Type v} {s : W → W → Prop} (h : BaseModel s) : ℕ → Set W
  | 0 => {t | ∃ n σ : W, s n (omegaEl h) ∧ IsEnvP s σ n ∧
      ((∃ i j : W, s i n ∧ s j n ∧
          t = tup4 h (numEl h 0) n (kpair h (numEl h 0) (kpair h i j)) σ ∧
          ∃ val : W, s (kpair h i val) σ ∧ s (kpair h j val) σ) ∨
       (∃ i j : W, s i n ∧ s j n ∧
          t = tup4 h (numEl h 0) n (kpair h (numEl h 1) (kpair h i j)) σ ∧
          ∃ v₁ v₂ : W, s (kpair h i v₁) σ ∧ s (kpair h j v₂) σ ∧ s v₁ v₂))}
  | d + 1 => {t | ∃ n σ : W, s n (omegaEl h) ∧ IsEnvP s σ n ∧
      ((∃ i j : W, s i n ∧ s j n ∧
          t = tup4 h (numEl h (d + 1)) n (kpair h (numEl h 0) (kpair h i j)) σ ∧
          ∃ val : W, s (kpair h i val) σ ∧ s (kpair h j val) σ) ∨
       (∃ i j : W, s i n ∧ s j n ∧
          t = tup4 h (numEl h (d + 1)) n (kpair h (numEl h 1) (kpair h i j)) σ ∧
          ∃ v₁ v₂ : W, s (kpair h i v₁) σ ∧ s (kpair h j v₂) σ ∧ s v₁ v₂) ∨
       (∃ g₁ g₂ : W,
          t = tup4 h (numEl h (d + 1)) n (kpair h (numEl h 3) (kpair h g₁ g₂)) σ ∧
          (tup4 h (numEl h d) n g₁ σ ∈ trueSatAt h d →
            tup4 h (numEl h d) n g₂ σ ∈ trueSatAt h d)) ∨
       (∃ g : W,
          t = tup4 h (numEl h (d + 1)) n (kpair h (numEl h 4) g) σ ∧
          ∀ a σ' : W, ConsEnvP s σ' a σ n →
            tup4 h (numEl h d) (succEl h n) g σ' ∈ trueSatAt h d))}

private lemma trueSatAt_depth {W : Type v} {s : W → W → Prop} (h : BaseModel s) :
    ∀ {d : ℕ} {t : W}, t ∈ trueSatAt h d → ∃ n f σ : W, t = tup4 h (numEl h d) n f σ
  | 0, _, ⟨n, σ, _, _, Or.inl ⟨_, _, _, _, ht, _⟩⟩ => ⟨n, _, σ, ht⟩
  | 0, _, ⟨n, σ, _, _, Or.inr ⟨_, _, _, _, ht, _⟩⟩ => ⟨n, _, σ, ht⟩
  | _ + 1, _, ⟨n, σ, _, _, Or.inl ⟨_, _, _, _, ht, _⟩⟩ => ⟨n, _, σ, ht⟩
  | _ + 1, _, ⟨n, σ, _, _, Or.inr (Or.inl ⟨_, _, _, _, ht, _⟩)⟩ => ⟨n, _, σ, ht⟩
  | _ + 1, _, ⟨n, σ, _, _, Or.inr (Or.inr (Or.inl ⟨_, _, ht, _⟩))⟩ => ⟨n, _, σ, ht⟩
  | _ + 1, _, ⟨n, σ, _, _, Or.inr (Or.inr (Or.inr ⟨_, ht, _⟩))⟩ => ⟨n, _, σ, ht⟩

private def trueSatLe {W : Type v} {s : W → W → Prop} (h : BaseModel s) (m : ℕ) : Set W :=
  {t | ∃ d ≤ m, t ∈ trueSatAt h d}

private lemma tup4_mem_trueSatLe {W : Type v} {s : W → W → Prop} (h : BaseModel s)
    {d m : ℕ} (hd : d ≤ m) (n f σ : W) :
    tup4 h (numEl h d) n f σ ∈ trueSatLe h m ↔ tup4 h (numEl h d) n f σ ∈ trueSatAt h d := by
  refine ⟨?_, fun H => ⟨d, hd, H⟩⟩
  rintro ⟨d', _, H⟩
  rcases trueSatAt_depth h H with ⟨_, _, _, heq⟩
  have hdd : d = d' := numEl_inj h ((tup4_inj h).1 heq).1
  rwa [← hdd] at H

private lemma tarskiLe_trueSatLe {W : Type v} {s : W → W → Prop} (h : BaseModel s) (m : ℕ) :
    TarskiLeP s (trueSatLe h m) (numEl h m) := by
  rw [tarskiLe_clean h]
  intro dw n σ hdw hn hσ
  rcases (mem_succ_numEl_iff h m dw).1 hdw with ⟨d, hdm, rfl⟩
  have tag_ne : ∀ {a b : ℕ} {x y : W}, a ≠ b →
      kpair h (numEl h a) x ≠ kpair h (numEl h b) y :=
    fun hab heq => hab (numEl_inj h ((kpair_inj h).1 heq).1)
  cases d with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j hi hj
      rw [tup4_mem_trueSatLe h hdm]
      refine ⟨?_, fun hv => ⟨n, σ, hn, hσ, Or.inl ⟨i, j, hi, hj, rfl, hv⟩⟩⟩
      rintro ⟨_, _, _, _, H⟩; rcases H with ⟨i', j', _, _, ht, hv⟩ | ⟨_, _, _, _, ht, _⟩
      · rcases (tup4_inj h).1 ht with ⟨_, rfl, hf, rfl⟩
        rcases (kpair_inj h).1 ((kpair_inj h).1 hf).2 with ⟨rfl, rfl⟩
        exact hv
      · exact False.elim (tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1)
    · intro i j hi hj
      rw [tup4_mem_trueSatLe h hdm]
      refine ⟨?_, fun hv => ⟨n, σ, hn, hσ, Or.inr ⟨i, j, hi, hj, rfl, hv⟩⟩⟩
      rintro ⟨_, _, _, _, H⟩; rcases H with ⟨_, _, _, _, ht, _⟩ | ⟨i', j', _, _, ht, hv⟩
      · exact False.elim (tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1)
      · rcases (tup4_inj h).1 ht with ⟨_, rfl, hf, rfl⟩
        rcases (kpair_inj h).1 ((kpair_inj h).1 hf).2 with ⟨rfl, rfl⟩
        exact hv
    · rw [tup4_mem_trueSatLe h hdm]
      rintro ⟨_, _, _, _, H⟩; rcases H with ⟨_, _, _, _, ht, _⟩ | ⟨_, _, _, _, ht, _⟩
      · exact tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1
      · exact tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1
    · intro d' _ _ _ hdd
      exact False.elim (succEl_ne_empty h d' hdd.symm)
    · intro d' _ _ hdd
      exact False.elim (succEl_ne_empty h d' hdd.symm)
  | succ d =>
    have hd_le : d ≤ m := Nat.le_of_succ_le hdm
    have d'_eq : ∀ {d' : W}, s d' (succEl h (numEl h m)) →
        numEl h (d + 1) = succEl h d' → d' = numEl h d := by
      intro d' hd' hdd
      have hd'w : s d' (omegaEl h) :=
        (omegaEl_core h).1.1.1 _ (succEl_mem_omega h (numEl_mem_omega h m)) d' hd'
      exact (succEl_inj_omega h (numEl_mem_omega h d) hd'w hdd).symm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j hi hj
      rw [tup4_mem_trueSatLe h hdm]
      refine ⟨?_, fun hv => ⟨n, σ, hn, hσ, Or.inl ⟨i, j, hi, hj, rfl, hv⟩⟩⟩
      rintro ⟨_, _, _, _, H⟩
      rcases H with ⟨_, _, _, _, ht, hv⟩ | ⟨_, _, _, _, ht, _⟩ | ⟨_, _, ht, _⟩ | ⟨_, ht, _⟩
      · rcases (tup4_inj h).1 ht with ⟨_, rfl, hf, rfl⟩
        rcases (kpair_inj h).1 ((kpair_inj h).1 hf).2 with ⟨rfl, rfl⟩
        exact hv
      · exact False.elim (tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1)
      · exact False.elim (tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1)
      · exact False.elim (tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1)
    · intro i j hi hj
      rw [tup4_mem_trueSatLe h hdm]
      refine ⟨?_, fun hv => ⟨n, σ, hn, hσ, Or.inr (Or.inl ⟨i, j, hi, hj, rfl, hv⟩)⟩⟩
      rintro ⟨_, _, _, _, H⟩
      rcases H with ⟨_, _, _, _, ht, _⟩ | ⟨_, _, _, _, ht, hv⟩ | ⟨_, _, ht, _⟩ | ⟨_, ht, _⟩
      · exact False.elim (tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1)
      · rcases (tup4_inj h).1 ht with ⟨_, rfl, hf, rfl⟩
        rcases (kpair_inj h).1 ((kpair_inj h).1 hf).2 with ⟨rfl, rfl⟩
        exact hv
      · exact False.elim (tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1)
      · exact False.elim (tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1)
    · rw [tup4_mem_trueSatLe h hdm]
      rintro ⟨_, _, _, _, H⟩
      rcases H with ⟨_, _, _, _, ht, _⟩ | ⟨_, _, _, _, ht, _⟩ | ⟨_, _, ht, _⟩ | ⟨_, ht, _⟩
      · exact tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1
      · exact tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1
      · exact tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1
      · exact tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1
    · intro d' g₁ g₂ hd' hdd
      rcases d'_eq hd' hdd with rfl
      rw [tup4_mem_trueSatLe h hdm, tup4_mem_trueSatLe h hd_le, tup4_mem_trueSatLe h hd_le]
      refine ⟨?_, fun hv => ⟨n, σ, hn, hσ, Or.inr (Or.inr (Or.inl ⟨g₁, g₂, rfl, hv⟩))⟩⟩
      rintro ⟨_, _, _, _, H⟩
      rcases H with ⟨_, _, _, _, ht, _⟩ | ⟨_, _, _, _, ht, _⟩ | ⟨_, _, ht, hv⟩ | ⟨_, ht, _⟩
      · exact False.elim (tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1)
      · exact False.elim (tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1)
      · rcases (tup4_inj h).1 ht with ⟨_, rfl, hf, rfl⟩
        rcases (kpair_inj h).1 ((kpair_inj h).1 hf).2 with ⟨rfl, rfl⟩
        exact hv
      · exact False.elim (tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1)
    · intro d' g hd' hdd
      rcases d'_eq hd' hdd with rfl
      rw [tup4_mem_trueSatLe h hdm]
      simp only [tup4_mem_trueSatLe h hd_le]
      refine ⟨?_, fun hv => ⟨n, σ, hn, hσ, Or.inr (Or.inr (Or.inr ⟨g, rfl, hv⟩))⟩⟩
      rintro ⟨_, _, _, _, H⟩
      rcases H with ⟨_, _, _, _, ht, _⟩ | ⟨_, _, _, _, ht, _⟩ | ⟨_, _, ht, _⟩ | ⟨_, ht, hv⟩
      · exact False.elim (tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1)
      · exact False.elim (tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1)
      · exact False.elim (tag_ne (by omega) ((tup4_inj h).1 ht).2.2.1)
      · rcases (tup4_inj h).1 ht with ⟨_, rfl, hf, rfl⟩
        rcases (kpair_inj h).1 hf with ⟨_, rfl⟩
        exact hv

/-- Property 3: Tarski reflection and diagonalization against definable-with-parameters `X`. -/
private def fmlDepth : ∀ {l : ℕ}, SetFormula l → ℕ
  | _, .eq _ _ => 0
  | _, .mem _ _ => 0
  | _, .falsum => 0
  | _, .imp g₁ g₂ => max (fmlDepth g₁) (fmlDepth g₂) + 1
  | _, .all g => fmlDepth g + 1

private noncomputable def encodeFml {W : Type v} {s : W → W → Prop} (h : BaseModel s) :
    ∀ {l : ℕ}, SetFormula l → W
  | _, .eq i j => kpair h (numEl h 0) (kpair h (numEl h i.1) (numEl h j.1))
  | _, .mem i j => kpair h (numEl h 1) (kpair h (numEl h i.1) (numEl h j.1))
  | _, .falsum => kpair h (numEl h 2) (numEl h 0)
  | _, .imp g₁ g₂ => kpair h (numEl h 3) (kpair h (encodeFml h g₁) (encodeFml h g₂))
  | _, .all g => kpair h (numEl h 4) (encodeFml h g)

private lemma tarskiLe_reflects {W : Type v} {s : W → W → Prop} (h : BaseModel s)
    {Y : Set W} {k : ℕ} (hT : TarskiLeP s Y (numEl h k)) :
    ∀ {l : ℕ} (φ : SetFormula l) {d : ℕ}, fmlDepth φ ≤ d → d ≤ k →
      ∀ (ρ : Fin l → W) {σ : W}, EnvRep h ρ σ →
        (tup4 h (numEl h d) (numEl h l) (encodeFml h φ) σ ∈ Y ↔ φ.Eval s ρ)
  | l, .eq i j, d, _, hdk, ρ, σ, hσ => by
    have hd := (mem_succ_numEl_iff h k (numEl h d)).2 ⟨d, hdk, rfl⟩
    have hi := (numEl_mem_numEl_iff h i.1 l).2 i.2
    have hj := (numEl_mem_numEl_iff h j.1 l).2 j.2
    have hc := ((tarskiLe_clean h Y _).1 hT _ _ σ hd (numEl_mem_omega h l) hσ.1).1 _ _ hi hj
    refine hc.trans ⟨?_, fun heq => ⟨ρ i, hσ.2 i, heq ▸ hσ.2 j⟩⟩
    rintro ⟨val, hvi, hvj⟩
    exact (isEnv_val_eq h hσ.1 hi (hσ.2 i) hvi).trans
      (isEnv_val_eq h hσ.1 hj hvj (hσ.2 j))
  | l, .mem i j, d, _, hdk, ρ, σ, hσ => by
    have hd := (mem_succ_numEl_iff h k (numEl h d)).2 ⟨d, hdk, rfl⟩
    have hi := (numEl_mem_numEl_iff h i.1 l).2 i.2
    have hj := (numEl_mem_numEl_iff h j.1 l).2 j.2
    have hc := ((tarskiLe_clean h Y _).1 hT _ _ σ hd (numEl_mem_omega h l) hσ.1).2.1 _ _ hi hj
    refine hc.trans ⟨?_, fun hm => ⟨ρ i, ρ j, hσ.2 i, hσ.2 j, hm⟩⟩
    rintro ⟨v₁, v₂, h1, h2, hm⟩
    rwa [← isEnv_val_eq h hσ.1 hi (hσ.2 i) h1, ← isEnv_val_eq h hσ.1 hj (hσ.2 j) h2] at hm
  | l, .falsum, d, _, hdk, _, σ, hσ => by
    have hd := (mem_succ_numEl_iff h k (numEl h d)).2 ⟨d, hdk, rfl⟩
    have hc := ((tarskiLe_clean h Y _).1 hT _ _ σ hd (numEl_mem_omega h l) hσ.1).2.2.1
    exact ⟨fun H => hc H, False.elim⟩
  | l, .imp g₁ g₂, d + 1, hfd, hdk, ρ, σ, hσ => by
    have hd := (mem_succ_numEl_iff h k (numEl h (d + 1))).2 ⟨d + 1, hdk, rfl⟩
    have hd' := (mem_succ_numEl_iff h k (numEl h d)).2 ⟨d, Nat.le_of_succ_le hdk, rfl⟩
    have hc := ((tarskiLe_clean h Y _).1 hT _ _ σ hd (numEl_mem_omega h l) hσ.1).2.2.2.1
      (numEl h d) (encodeFml h g₁) (encodeFml h g₂) hd' rfl
    have h1 : fmlDepth g₁ ≤ d := le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hfd)
    have h2 : fmlDepth g₂ ≤ d := le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hfd)
    exact hc.trans (imp_congr
      (tarskiLe_reflects h hT g₁ h1 (Nat.le_of_succ_le hdk) ρ hσ)
      (tarskiLe_reflects h hT g₂ h2 (Nat.le_of_succ_le hdk) ρ hσ))
  | l, .all g, d + 1, hfd, hdk, ρ, σ, hσ => by
    have hd := (mem_succ_numEl_iff h k (numEl h (d + 1))).2 ⟨d + 1, hdk, rfl⟩
    have hd' := (mem_succ_numEl_iff h k (numEl h d)).2 ⟨d, Nat.le_of_succ_le hdk, rfl⟩
    have hc := ((tarskiLe_clean h Y _).1 hT _ _ σ hd (numEl_mem_omega h l) hσ.1).2.2.2.2
      (numEl h d) (encodeFml h g) hd' rfl
    have hg : fmlDepth g ≤ d := Nat.le_of_succ_le_succ hfd
    refine hc.trans ⟨fun H a => ?_, fun H a σ' hc' => ?_⟩
    · rcases h.consEnv (omegaEl h) (numEl h l) σ a (omegaEl_core h)
        (numEl_mem_omega h l) hσ.1 with ⟨σ', hc'⟩
      exact (tarskiLe_reflects h hT g hg (Nat.le_of_succ_le hdk)
        (Fin.cons a ρ) (envRep_cons h a hσ hc')).1 (H a σ' hc')
    · exact (tarskiLe_reflects h hT g hg (Nat.le_of_succ_le hdk)
        (Fin.cons a ρ) (envRep_cons h a hσ hc')).2 (H a)

/-- Formula in context `[u=0, σ=1, fc=2, d=3, p_0=4, ..., p_{r-1}=r+3]` asserting
`EnvRep [fc, d, p_0, ..., p_{r-1}] σ`. -/
private def fEnvEntry (r : ℕ) (i : Fin (r + 2)) : SetFormula (r + 4) :=
  fEx (fAnd (fAt1 (fIsNum i.1) 0) (fAt3 fMemKPair 0 ⟨i.1 + 3, by omega⟩ 2))

private def fEnvOfVars (r : ℕ) : SetFormula (r + 4) :=
  fAnd (fEx (fAnd (fAt1 (fIsNum (r + 2)) 0) (fAt2 fIsEnv 2 0)))
    (fConjList ((List.finRange (r + 2)).map (fEnvEntry r)))

/-- Formula in context `[u=0, σ=1, fc=2, d=3, ...]` asserting
`u = <num 2, <d, tup4 d (num (r+2)) fc σ>>`. -/
private def fSlice2Target (r : ℕ) : SetFormula (r + 4) :=
  fEx (fEx (fEx (fEx
    (fAnd (fAt1 (fIsNum (r + 2)) 3)
      (fAnd (fAt5 fIsTup4 2 7 3 6 5)
        (fAnd (fAt3 fIsKPair 1 7 2)
          (fAnd (fAt1 (fIsNum 2) 0) (fAt3 fIsKPair 4 0 1))))))))

/-- The diagonal Tarski liar formula associated with `theta : SetFormula (r + 1)`. -/
private def fLiar {r : ℕ} (θ : SetFormula (r + 1)) : SetFormula (r + 2) :=
  let ξ : Fin (r + 1) → Fin (r + 4) := Fin.cases 0 (fun j => ⟨j.1 + 4, by omega⟩)
  .all (.all (.imp (fAnd (fEnvOfVars r) (fSlice2Target r)) (fNot (fRename ξ θ))))

private lemma not_tarskiLe_of_paramDef {W : Type v} {s : W → W → Prop} (h : BaseModel s)
    {X : Set W} (hX : IsParamDefinable s X) :
    ∃ D : ℕ, ¬ TarskiLeP s (Slice2Set s X (numEl h D)) (numEl h D) := by
  rcases hX with ⟨r, θ, p, hp⟩
  let δ : SetFormula (r + 2) := fLiar θ
  let D : ℕ := fmlDepth δ
  refine ⟨D, fun hT => ?_⟩
  let fc : W := encodeFml h δ
  let ρ : Fin (r + 2) → W := Fin.cons (n := r + 1) fc (Fin.cons (n := r) (numEl h D) p)
  rcases exists_envRep h ρ with ⟨σ₀, hσ₀⟩
  let t₀ : W := tup4 h (numEl h D) (numEl h (r + 2)) fc σ₀
  let u₀ : W := kpair h (numEl h 2) (kpair h (numEl h D) t₀)
  have hrefl : t₀ ∈ Slice2Set s X (numEl h D) ↔ δ.Eval s ρ :=
    tarskiLe_reflects h (k := D) hT δ (d := D) (le_refl D) (le_refl D) ρ hσ₀
  have hmem : t₀ ∈ Slice2Set s X (numEl h D) ↔ θ.Eval s (Fin.cons u₀ p) :=
    (mem_slice2_iff h X (numEl h D) t₀).trans (hp u₀)
  have hEnvIff : ∀ σ u : W,
      (fEnvOfVars r).Eval s
        (Fin.cons (n := r + 3) u (Fin.cons (n := r + 2) σ ρ)) ↔ EnvRep h ρ σ := by
    intro σ u
    let τ : Fin (r + 4) → W := Fin.cons (n := r + 3) u (Fin.cons (n := r + 2) σ ρ)
    rw [fEnvOfVars, fAnd_eval, fEx_eval, fConjList_eval]
    have hL : (∃ x : W, (fAnd (fAt1 (fIsNum (r + 2)) 0) (fAt2 fIsEnv 2 0)).Eval s
        (Fin.cons x τ)) ↔ IsEnvP s σ (numEl h (r + 2)) := by
      constructor
      · rintro ⟨x, hx⟩
        rcases (fAnd_eval s _ _ _).1 hx with ⟨h1, h2⟩
        have hx0 : x = numEl h (r + 2) :=
          ((fRename_eval s _ _ _).trans (fIsNum_eval h (r + 2) _)).1 h1
        have hE : IsEnvP s σ x := ((fRename_eval s _ _ _).trans (fIsEnv_eval s _)).1 h2
        rwa [hx0] at hE
      · intro hE
        refine ⟨numEl h (r + 2), (fAnd_eval s _ _ _).2 ⟨?_, ?_⟩⟩
        · exact ((fRename_eval s _ _ _).trans (fIsNum_eval h (r + 2) _)).2 rfl
        · exact ((fRename_eval s _ _ _).trans (fIsEnv_eval s _)).2 hE
    have hR : (∀ φ ∈ List.map (fEnvEntry r) (List.finRange (r + 2)), φ.Eval s τ) ↔
        ∀ i : Fin (r + 2), s (kpair h (numEl h i.1) (ρ i)) σ := by
      simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      refine forall_congr' fun i => (fEx_eval s _ _).trans ?_
      constructor
      · rintro ⟨x, hx⟩
        rcases (fAnd_eval s _ _ _).1 hx with ⟨h1, h2⟩
        have hx0 : x = numEl h i.1 :=
          ((fRename_eval s _ _ _).trans (fIsNum_eval h i.1 _)).1 h1
        have hM : MemKPairP s x (ρ i) σ :=
          ((fRename_eval s _ _ _).trans (fMemKPair_eval s _)).1 h2
        rw [memKPair_iff h, hx0] at hM
        exact hM
      · intro hM
        refine ⟨numEl h i.1, (fAnd_eval s _ _ _).2 ⟨?_, ?_⟩⟩
        · exact ((fRename_eval s _ _ _).trans (fIsNum_eval h i.1 _)).2 rfl
        · have hM' : MemKPairP s (numEl h i.1) (ρ i) σ := (memKPair_iff h _ _ _).2 hM
          exact ((fRename_eval s _ _ _).trans (fMemKPair_eval s _)).2 hM'
    exact and_congr hL hR
  have hTgtIff : ∀ σ u : W,
      (fSlice2Target r).Eval s (Fin.cons (n := r + 3) u (Fin.cons (n := r + 2) σ ρ)) ↔
        u = kpair h (numEl h 2) (kpair h (numEl h D)
          (tup4 h (numEl h D) (numEl h (r + 2)) fc σ)) := by
    intro σ u
    simp only [fSlice2Target, fEx_eval, fAnd_eval, fAt1, fAt3, fAt5, fRename_eval,
      fIsNum_eval h, fIsTup4_eval, isTup4_iff h, fIsKPair_eval, isKPair_iff h]
    constructor
    · rintro ⟨x₁, x₂, x₃, x₄, h1, h2, h3, h4, h5⟩
      have h1' : x₁ = numEl h (r + 2) := h1
      have h2' : x₂ = tup4 h (numEl h D) x₁ fc σ := h2
      have h3' : x₃ = kpair h (numEl h D) x₂ := h3
      have h4' : x₄ = numEl h 2 := h4
      have h5' : u = kpair h x₄ x₃ := h5
      rw [h5', h4', h3', h2', h1']
    · intro hu
      exact ⟨numEl h (r + 2), tup4 h (numEl h D) (numEl h (r + 2)) fc σ,
        kpair h (numEl h D) (tup4 h (numEl h D) (numEl h (r + 2)) fc σ),
        numEl h 2, rfl, rfl, rfl, rfl, hu⟩
  let ξ : Fin (r + 1) → Fin (r + 4) := Fin.cases 0 (fun j => ⟨j.1 + 4, by omega⟩)
  have hξ : ∀ σ u : W,
      (Fin.cons (n := r + 3) u (Fin.cons (n := r + 2) σ ρ)) ∘ ξ = Fin.cons u p := by
    intro σ u
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    change p j = p j
    rfl
  have hliar : δ.Eval s ρ ↔ ¬ θ.Eval s (Fin.cons u₀ p) := by
    constructor
    · intro hδ
      have h1 := hδ σ₀ u₀ ((fAnd_eval s _ _ _).2
        ⟨(hEnvIff σ₀ u₀).2 hσ₀, (hTgtIff σ₀ u₀).2 rfl⟩)
      exact fun hθ => h1 ((fRename_eval s ξ θ _).2 (by rwa [hξ]))
    · intro hnθ σ u hcond
      rcases (fAnd_eval s _ _ _).1 hcond with ⟨hE, hU⟩
      have hσσ : σ = σ₀ := envRep_unique h ((hEnvIff σ u).1 hE) hσ₀
      subst hσσ
      have huu : u = u₀ := (hTgtIff σ u).1 hU
      subst huu
      intro hθ
      have hθ' := (fRename_eval s ξ θ _).1 hθ
      rw [hξ] at hθ'
      exact hnθ hθ'
  have hcontra : θ.Eval s (Fin.cons u₀ p) ↔ ¬ θ.Eval s (Fin.cons u₀ p) :=
    hmem.symm.trans (hrefl.trans hliar)
  by_cases hq : θ.Eval s (Fin.cons u₀ p)
  · exact hcontra.1 hq hq
  · exact hq (hcontra.2 hq)

/-- Every model of `baseTheory` satisfies `forall X, wilkieScheme(X)` under `|=_d`. -/
private lemma modelsDef_wilkieScheme {W : Type v} {s : W → W → Prop}
    (hT0 : ModelsTheory s (baseTheory : SetTheory)) :
    ModelsDefForallSet s wilkieScheme := by
  have h : BaseModel s := (baseModel_iff s).1 hT0
  intro X hX ρ
  rcases not_tarskiLe_of_paramDef h hX with ⟨D, hD⟩
  refine (wilkieScheme_eval s X ρ).2 ⟨?_, ?_⟩
  · intro w hw hcorr ⟨hbase, hstep⟩
    rcases (isOmegaCore_iff h w).1 hw with rfl
    have hind : ∀ m : ℕ, InSlice0 s X (numEl h m) := by
      intro m
      induction m with
      | zero => exact hbase (emptyEl h) (emptyEl_spec h)
      | succ m ih =>
        exact hstep (numEl h m) (succEl h (numEl h m))
          (numEl_mem_omega h m) (succEl_spec h _) ih
    exact False.elim (hD ((hcorr (numEl h D) (numEl_mem_omega h D)).1 (hind D)))
  · intro w hw hall
    rcases (isOmegaCore_iff h w).1 hw with rfl
    exact False.elim (hD (hall (numEl h D) (numEl_mem_omega h D)))

/-- Packing arbitrary slices `(S₀, S₁, S₂)` into a single subset `X : Set W`. -/
private def packSlices {W : Type v} {s : W → W → Prop} (h : BaseModel s)
    (S₀ S₁ : Set W) (S₂ : W → Set W) : Set W :=
  {z | (∃ k ∈ S₀, z = kpair h (numEl h 0) k) ∨
       (∃ u ∈ S₁, z = kpair h (numEl h 1) u) ∨
       (∃ k : W, ∃ u ∈ S₂ k, z = kpair h (numEl h 2) (kpair h k u))}

private lemma packSlices_s0 {W : Type v} {s : W → W → Prop} (h : BaseModel s)
    (S₀ S₁ : Set W) (S₂ : W → Set W) (k : W) :
    InSlice0 s (packSlices h S₀ S₁ S₂) k ↔ k ∈ S₀ := by
  rw [inSlice0_iff h]
  refine ⟨?_, fun hk => Or.inl ⟨k, hk, rfl⟩⟩
  rintro (⟨k', hk', heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, _, heq⟩)
  · rwa [((kpair_inj h).1 heq).2]
  · exact False.elim ((by omega : 0 ≠ 1) (numEl_inj h ((kpair_inj h).1 heq).1))
  · exact False.elim ((by omega : 0 ≠ 2) (numEl_inj h ((kpair_inj h).1 heq).1))

private lemma packSlices_s1 {W : Type v} {s : W → W → Prop} (h : BaseModel s)
    (S₀ S₁ : Set W) (S₂ : W → Set W) :
    {u | InSlice1 s (packSlices h S₀ S₁ S₂) u} = S₁ := by
  ext u
  change InSlice1 s _ u ↔ u ∈ S₁
  rw [inSlice1_iff h]
  refine ⟨?_, fun hu => Or.inr (Or.inl ⟨u, hu, rfl⟩)⟩
  rintro (⟨_, _, heq⟩ | ⟨u', hu', heq⟩ | ⟨_, _, _, heq⟩)
  · exact False.elim ((by omega : 1 ≠ 0) (numEl_inj h ((kpair_inj h).1 heq).1))
  · rwa [((kpair_inj h).1 heq).2]
  · exact False.elim ((by omega : 1 ≠ 2) (numEl_inj h ((kpair_inj h).1 heq).1))

private lemma packSlices_s2 {W : Type v} {s : W → W → Prop} (h : BaseModel s)
    (S₀ S₁ : Set W) (S₂ : W → Set W) (k : W) :
    Slice2Set s (packSlices h S₀ S₁ S₂) k = S₂ k := by
  ext u
  rw [mem_slice2_iff h]
  refine ⟨?_, fun hu => Or.inr (Or.inr ⟨k, u, hu, rfl⟩)⟩
  rintro (⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨k', u', hu', heq⟩)
  · exact False.elim ((by omega : 2 ≠ 0) (numEl_inj h ((kpair_inj h).1 heq).1))
  · exact False.elim ((by omega : 2 ≠ 1) (numEl_inj h ((kpair_inj h).1 heq).1))
  · rcases (kpair_inj h).1 ((kpair_inj h).1 heq).2 with ⟨rfl, rfl⟩
    exact hu'

/-- Under full second-order semantics `|=_2`, `baseTheory + forall X, wilkieScheme(X)` unlocks
full second-order well-foundedness, separation, and replacement. -/
private lemma zfc2_of_models2_wilkieScheme {W : Type v} {s : W → W → Prop}
    (h : BaseModel s) (hW : Models2ForallSet s wilkieScheme) :
    ∀ Z : Set W, WFP s Z ∧ FullSepP s Z ∧ FullReplP s Z := by
  let S₀ : Set W := {k | ∃ m : ℕ, k = numEl h m}
  let S₂ : W → Set W := fun k => {t | ∃ m : ℕ, k = numEl h m ∧ t ∈ trueSatLe h m}
  have hS₂_num : ∀ m : ℕ, S₂ (numEl h m) = trueSatLe h m := by
    intro m
    ext t
    refine ⟨?_, fun ht => ⟨m, rfl, ht⟩⟩
    rintro ⟨m', heq, ht⟩
    cases numEl_inj h heq
    exact ht
  have hS₂_non : ∀ {k : W}, k ∉ S₀ → S₂ k = ∅ := by
    intro k hk
    ext t
    exact ⟨fun ⟨m, hm, _⟩ => hk ⟨m, hm⟩, False.elim⟩
  have hStd : ∀ k : W, s k (omegaEl h) → k ∈ S₀ := by
    let X₀ := packSlices h S₀ ∅ S₂
    have hα := ((wilkieScheme_eval s X₀ Fin.elim0).1 (hW X₀ Fin.elim0)).1
      (omegaEl h) (omegaEl_core h)
    refine fun k hk => (packSlices_s0 h S₀ ∅ S₂ k).1 (hα ?_ ⟨?_, ?_⟩ k hk)
    · intro k' hk'
      rw [packSlices_s0 h, packSlices_s2 h]
      by_cases hst : k' ∈ S₀
      · rcases hst with ⟨m, rfl⟩
        rw [hS₂_num m]
        exact ⟨fun _ => tarskiLe_trueSatLe h m, fun _ => ⟨m, rfl⟩⟩
      · rw [hS₂_non hst]
        exact ⟨fun H => False.elim (hst H), fun H => False.elim (not_tarskiLe_empty h hk' H)⟩
    · intro e he
      rw [packSlices_s0 h, (isEmpty_iff h e).1 he]
      exact ⟨0, rfl⟩
    · intro k' sk _ hsk hk'
      rw [packSlices_s0 h] at hk' ⊢
      rcases hk' with ⟨m, rfl⟩
      rw [(isSucc_iff h sk _).1 hsk]
      exact ⟨m + 1, rfl⟩
  intro Z
  let X₁ := packSlices h ∅ Z S₂
  have hβ := ((wilkieScheme_eval s X₁ Fin.elim0).1 (hW X₁ Fin.elim0)).2
    (omegaEl h) (omegaEl_core h)
  rw [packSlices_s1 h] at hβ
  refine hβ fun k hk => ?_
  rw [packSlices_s2 h]
  rcases hStd k hk with ⟨m, rfl⟩
  rw [hS₂_num m]
  exact tarskiLe_trueSatLe h m

end BaseConsequences

/-! ## Section 5: Von Neumann stage `V_kappa` and second-order categoricity -/

private lemma ord_lt_add_one (α : Ordinal.{u}) : α < α + 1 := by
  rw [← Order.succ_eq_add_one]
  exact Order.lt_succ α

private lemma nat_not_isSuccLimit (n : ℕ) : ¬ Order.IsSuccLimit (n : Ordinal.{u}) := by
  cases n with
  | zero =>
    rw [Nat.cast_zero]
    exact Order.not_isSuccLimit_bot
  | succ m =>
    intro h
    rw [Nat.cast_succ, ← Order.succ_eq_add_one] at h
    exact Order.not_isSuccLimit_succ _ h

private lemma exists_surj_of_card_le {α β : Type u} [Nonempty β]
    (h : Cardinal.mk β ≤ Cardinal.mk α) : ∃ f : α → β, Function.Surjective f := by
  rcases (Cardinal.le_def β α).1 h with ⟨emb⟩
  exact ⟨Function.invFun emb, Function.invFun_surjective emb.injective⟩

private noncomputable def zfOrd : Ordinal.{u} → ZFSet.{u} :=
  WellFounded.fix (IsWellFounded.wf (r := (· < ·))) fun α ih =>
    ZFSet.range fun i : α.ToType =>
      ih ((Ordinal.typein (· < · : α.ToType → α.ToType → Prop)) i) (Ordinal.typein_lt_self i)

private lemma mem_zfOrd (α : Ordinal.{u}) (x : ZFSet.{u}) :
    x ∈ zfOrd α ↔ ∃ β < α, x = zfOrd β := by
  rw [zfOrd, WellFounded.fix_eq, ZFSet.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, Ordinal.typein_lt_self i, rfl⟩
  · rintro ⟨β, hβ, rfl⟩
    have hβ' : β < Ordinal.type (· < · : α.ToType → α.ToType → Prop) := by
      rwa [Ordinal.type_toType]
    rcases Ordinal.typein_surj (· < · : α.ToType → α.ToType → Prop) hβ' with ⟨i, rfl⟩
    exact ⟨i, rfl⟩

private lemma rank_zfOrd : ∀ α : Ordinal.{u}, (zfOrd α).rank = α :=
  WellFounded.fix (IsWellFounded.wf (r := (· < ·))) fun α ih => by
    refine le_antisymm ?_ ?_
    · rw [← not_lt, ZFSet.lt_rank_iff]
      rintro ⟨y, hy, hle⟩
      rcases (mem_zfOrd α y).1 hy with ⟨β, hβ, rfl⟩
      rw [ih β hβ] at hle
      exact not_lt_of_ge hle hβ
    · refine le_of_not_gt fun hlt => ?_
      have h1 := ZFSet.lt_rank_iff.2 ⟨zfOrd (zfOrd α).rank,
        (mem_zfOrd α _).2 ⟨_, hlt, rfl⟩, le_of_eq (ih _ hlt).symm⟩
      exact lt_irrefl _ h1

private lemma zfOrd_inj {α β : Ordinal.{u}} (h : zfOrd α = zfOrd β) : α = β := by
  have hr := congrArg ZFSet.rank h
  rwa [rank_zfOrd, rank_zfOrd] at hr

private lemma zfOrd_mem_iff {α β : Ordinal.{u}} : zfOrd α ∈ zfOrd β ↔ α < β := by
  rw [mem_zfOrd]
  exact ⟨fun ⟨γ, hγ, heq⟩ => (zfOrd_inj heq).symm ▸ hγ, fun h => ⟨α, h, rfl⟩⟩

private lemma zfOrd_zero : zfOrd (0 : Ordinal.{u}) = ∅ := by
  ext z
  simp only [mem_zfOrd, not_lt_zero, false_and, exists_false, ZFSet.notMem_empty]

private lemma zfOrd_add_one (α : Ordinal.{u}) :
    ∀ z : ZFSet.{u}, z ∈ zfOrd (α + 1) ↔ z ∈ zfOrd α ∨ z = zfOrd α := by
  intro z
  rw [mem_zfOrd, mem_zfOrd, ← Order.succ_eq_add_one]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rcases lt_or_eq_of_le (Order.lt_succ_iff.1 hβ) with h | rfl
    · exact Or.inl ⟨β, h, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨β, hβ, rfl⟩ | rfl)
    · exact ⟨β, lt_trans hβ (ord_lt_add_one α), rfl⟩
    · exact ⟨α, ord_lt_add_one α, rfl⟩

private lemma isOrd_zfOrd (α : Ordinal.{u}) : IsOrdP (· ∈ ·) (zfOrd α) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    rcases (mem_zfOrd α x).1 hx with ⟨β, hβ, rfl⟩
    rcases (mem_zfOrd β y).1 hy with ⟨γ, hγ, rfl⟩
    exact (mem_zfOrd α _).2 ⟨γ, lt_trans hγ hβ, rfl⟩
  · intro x _ hxx
    exact lt_irrefl x.rank (ZFSet.rank_lt_of_mem hxx)
  · intro x y z hx hy hz hxy hyz
    rcases (mem_zfOrd α x).1 hx with ⟨a, _, rfl⟩
    rcases (mem_zfOrd α y).1 hy with ⟨b, _, rfl⟩
    rcases (mem_zfOrd α z).1 hz with ⟨c, _, rfl⟩
    exact zfOrd_mem_iff.2 (lt_trans (zfOrd_mem_iff.1 hxy) (zfOrd_mem_iff.1 hyz))
  · intro x y hx hy
    rcases (mem_zfOrd α x).1 hx with ⟨a, _, rfl⟩
    rcases (mem_zfOrd α y).1 hy with ⟨b, _, rfl⟩
    rcases lt_trichotomy a b with h | rfl | h
    · exact Or.inl (zfOrd_mem_iff.2 h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (zfOrd_mem_iff.2 h))

private lemma eq_zfOrd_of_isOrd :
    ∀ x : ZFSet.{u}, IsOrdP (· ∈ ·) x → x = zfOrd x.rank :=
  WellFounded.fix (IsWellFounded.wf (r := (· ∈ ·))) fun x ih hx => by
  have hy_ord : ∀ y ∈ x, IsOrdP (· ∈ ·) y := by
    intro y hy
    refine ⟨fun a ha b hb => ?_, fun a ha => hx.2.1 a (hx.1 y hy a ha),
      fun a b c ha hb hc => hx.2.2.1 a b c (hx.1 y hy a ha) (hx.1 y hy b hb) (hx.1 y hy c hc),
      fun a b ha hb => hx.2.2.2 a b (hx.1 y hy a ha) (hx.1 y hy b hb)⟩
    have hay : a ∈ x := hx.1 y hy a ha
    have hbx : b ∈ x := hx.1 a hay b hb
    exact hx.2.2.1 b a y hbx hay hy hb ha
  ext z
  rw [mem_zfOrd]
  constructor
  · intro hz
    exact ⟨z.rank, ZFSet.rank_lt_of_mem hz, ih z hz (hy_ord z hz)⟩
  · rintro ⟨β, hβ, rfl⟩
    rcases ZFSet.lt_rank_iff.1 hβ with ⟨y, hy, hle⟩
    have hy' : y = zfOrd y.rank := ih y hy (hy_ord y hy)
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have hzy : zfOrd β ∈ y := hy' ▸ zfOrd_mem_iff.2 hlt
      exact hx.1 y hy _ hzy
    · rwa [← hy']

private noncomputable def zfOrdEquiv (α : Ordinal.{u}) :
    α.ToType ≃ {x : ZFSet.{u} // x ∈ zfOrd α} := by
  let f : α.ToType → {x : ZFSet.{u} // x ∈ zfOrd α} := fun i =>
    ⟨zfOrd (Ordinal.typein (· < · : α.ToType → α.ToType → Prop) i),
      zfOrd_mem_iff.2 (Ordinal.typein_lt_self i)⟩
  refine Equiv.ofBijective f ⟨fun i j hij => ?_, fun ⟨x, hx⟩ => ?_⟩
  · have h1 := zfOrd_inj (congrArg Subtype.val hij)
    exact (Ordinal.typein (· < · : α.ToType → α.ToType → Prop)).injective h1
  · rcases (mem_zfOrd α x).1 hx with ⟨β, hβ, rfl⟩
    have hβ' : β < Ordinal.type (· < · : α.ToType → α.ToType → Prop) := by
      rwa [Ordinal.type_toType]
    rcases Ordinal.typein_surj (· < · : α.ToType → α.ToType → Prop) hβ' with ⟨i, rfl⟩
    exact ⟨i, rfl⟩

private noncomputable def zfOrdPowEquiv (α : Ordinal.{u}) :
    Set α.ToType ≃ {x : ZFSet.{u} // x ∈ (zfOrd α).powerset} where
  toFun S := ⟨(zfOrd α).sep (fun y => ∃ i ∈ S,
      y = zfOrd (Ordinal.typein (· < · : α.ToType → α.ToType → Prop) i)),
    ZFSet.mem_powerset.2 fun _ hy => (ZFSet.mem_sep.1 hy).1⟩
  invFun x := {i | zfOrd (Ordinal.typein (· < · : α.ToType → α.ToType → Prop) i) ∈ x.1}
  left_inv S := by
    ext i
    have hmem : (zfOrd (Ordinal.typein (· < · : α.ToType → α.ToType → Prop) i) ∈
        (zfOrd α).sep fun y => ∃ j ∈ S,
          y = zfOrd (Ordinal.typein (· < · : α.ToType → α.ToType → Prop) j)) ↔
        ∃ j ∈ S, zfOrd (Ordinal.typein (· < · : α.ToType → α.ToType → Prop) i) =
          zfOrd (Ordinal.typein (· < · : α.ToType → α.ToType → Prop) j) := by
      rw [ZFSet.mem_sep]
      exact and_iff_right (zfOrd_mem_iff.2 (Ordinal.typein_lt_self i))
    refine hmem.trans ?_
    refine ⟨?_, fun hi => ⟨i, hi, rfl⟩⟩
    rintro ⟨j, hj, heq⟩
    have hij := (Ordinal.typein (· < · : α.ToType → α.ToType → Prop)).injective (zfOrd_inj heq)
    rwa [hij]
  right_inv x := by
    apply Subtype.ext
    ext y
    rw [ZFSet.mem_sep]
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨_, i, hi, rfl⟩
      exact hi
    · have hya : y ∈ zfOrd α := ZFSet.mem_powerset.1 x.2 hy
      rcases (zfOrdEquiv α).surjective ⟨y, hya⟩ with ⟨i, hi⟩
      have hiy : zfOrd (Ordinal.typein (· < · : α.ToType → α.ToType → Prop) i) = y :=
        congrArg Subtype.val hi
      exact ⟨hya, i, by change zfOrd _ ∈ x.1; rwa [hiy], hiy.symm⟩

private noncomputable def zfV : Ordinal.{u} → ZFSet.{u} :=
  WellFounded.fix (IsWellFounded.wf (r := (· < ·))) fun α ih =>
    (ZFSet.range fun i : α.ToType =>
      (ih ((Ordinal.typein (· < · : α.ToType → α.ToType → Prop)) i)
        (Ordinal.typein_lt_self i)).powerset).sUnion

private lemma mem_zfV : ∀ (α : Ordinal.{u}) (x : ZFSet.{u}), x ∈ zfV α ↔ x.rank < α :=
  WellFounded.fix (IsWellFounded.wf (r := (· < ·))) fun α ih x => by
    rw [zfV, WellFounded.fix_eq, ZFSet.mem_sUnion]
    simp only [ZFSet.mem_range, exists_exists_eq_and, ZFSet.mem_powerset]
    constructor
    · rintro ⟨i, hsub⟩
      let β := Ordinal.typein (· < · : α.ToType → α.ToType → Prop) i
      have hβ : β < α := Ordinal.typein_lt_self i
      have hle : x.rank ≤ β := by
        rw [← not_lt, ZFSet.lt_rank_iff]
        rintro ⟨y, hy, hly⟩
        exact not_lt_of_ge hly ((ih β hβ y).1 (hsub hy))
      exact lt_of_le_of_lt hle hβ
    · intro hx
      have hx' : x.rank < Ordinal.type (· < · : α.ToType → α.ToType → Prop) := by
        rwa [Ordinal.type_toType]
      rcases Ordinal.typein_surj (· < · : α.ToType → α.ToType → Prop) hx' with ⟨i, hi⟩
      refine ⟨i, fun y hy => (ih _ (Ordinal.typein_lt_self i) y).2 ?_⟩
      rw [hi]
      exact ZFSet.rank_lt_of_mem hy

private lemma rank_zfV (α : Ordinal.{u}) : (zfV α).rank = α := by
  refine le_antisymm ?_ ?_
  · rw [← not_lt, ZFSet.lt_rank_iff]
    rintro ⟨y, hy, hle⟩
    exact not_lt_of_ge hle ((mem_zfV α y).1 hy)
  · refine le_of_not_gt fun hlt => ?_
    have h1 := ZFSet.lt_rank_iff.2 ⟨zfOrd (zfV α).rank,
      (mem_zfV α _).2 (by rwa [rank_zfOrd]), le_of_eq (rank_zfOrd _).symm⟩
    exact lt_irrefl _ h1

private lemma rank_le_of_forall_mem {x : ZFSet.{u}} {α : Ordinal.{u}}
    (h : ∀ y ∈ x, y.rank < α) : x.rank ≤ α := by
  rw [← not_lt, ZFSet.lt_rank_iff]
  rintro ⟨y, hy, hle⟩
  exact not_lt_of_ge hle (h y hy)

private lemma rank_pair_lt {a b : ZFSet.{u}} {γ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) (ha : a.rank < γ) (hb : b.rank < γ) :
    ({a, b} : ZFSet.{u}).rank < γ := by
  have hm : max a.rank b.rank < γ := max_lt ha hb
  have hle : ({a, b} : ZFSet.{u}).rank ≤ max a.rank b.rank + 1 := by
    refine rank_le_of_forall_mem fun y hy => ?_
    rw [ZFSet.mem_pair] at hy
    rcases hy with rfl | rfl
    · exact lt_of_le_of_lt (le_max_left _ _) (ord_lt_add_one _)
    · exact lt_of_le_of_lt (le_max_right _ _) (ord_lt_add_one _)
  exact lt_of_le_of_lt hle (hlim.add_one_lt hm)

private lemma rank_singleton_lt {a : ZFSet.{u}} {γ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) (ha : a.rank < γ) : ({a} : ZFSet.{u}).rank < γ := by
  rw [← ZFSet.pair_eq_singleton]
  exact rank_pair_lt hlim ha ha

private lemma rank_zfKPair_lt_add_two {a b : ZFSet.{u}} {β : Ordinal.{u}}
    (ha : a.rank < β) (hb : b.rank < β) : (({{a}, {a, b}} : ZFSet.{u})).rank < β + 1 + 1 := by
  have hp : ∀ x y : ZFSet.{u}, x.rank < β → y.rank < β →
      ({x, y} : ZFSet.{u}).rank < β + 1 := fun x y hx hy =>
    lt_of_le_of_lt (rank_le_of_forall_mem fun t ht =>
      (ZFSet.mem_pair.1 ht).elim (fun h => h ▸ hx) (fun h => h ▸ hy)) (ord_lt_add_one β)
  have hs : ({a} : ZFSet.{u}).rank < β + 1 := by
    rw [← ZFSet.pair_eq_singleton]
    exact hp a a ha ha
  exact lt_of_le_of_lt (rank_le_of_forall_mem fun t ht =>
    (ZFSet.mem_pair.1 ht).elim (fun h => h ▸ hs) (fun h => h ▸ hp a b ha hb))
    (ord_lt_add_one (β + 1))

private noncomputable def zfKPair (a b : ZFSet.{u}) : ZFSet.{u} :=
  {{a}, {a, b}}

private lemma rank_zfKPair_lt {a b : ZFSet.{u}} {γ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) (ha : a.rank < γ) (hb : b.rank < γ) :
    (zfKPair a b).rank < γ :=
  rank_pair_lt hlim (rank_singleton_lt hlim ha) (rank_pair_lt hlim ha hb)

private lemma isKPair_vk_iff {γ : Ordinal.{u}} (hlim : Order.IsSuccLimit γ)
    (p a b : VonNeumannStage γ) :
    IsKPairP (VonNeumannMem γ) p a b ↔ p.1 = zfKPair a.1 b.1 := by
  have hS : ∀ z : VonNeumannStage γ, IsSingleP (VonNeumannMem γ) z a ↔ z.1 = {a.1} := by
    intro z
    constructor
    · intro hz
      ext t
      constructor
      · intro ht
        have h1 := (hz ⟨t, lt_trans (ZFSet.rank_lt_of_mem ht) z.2⟩).1 ht
        exact ZFSet.mem_singleton.2 (congrArg Subtype.val h1)
      · intro ht
        rw [ZFSet.mem_singleton.1 ht]
        exact (hz a).2 rfl
    · intro hz t
      change t.1 ∈ z.1 ↔ t = a
      rw [hz, ZFSet.mem_singleton]
      exact Subtype.ext_iff.symm
  have hP : ∀ z : VonNeumannStage γ, IsUPairP (VonNeumannMem γ) z a b ↔ z.1 = {a.1, b.1} := by
    intro z
    constructor
    · intro hz
      ext t
      constructor
      · intro ht
        rcases (hz ⟨t, lt_trans (ZFSet.rank_lt_of_mem ht) z.2⟩).1 ht with h1 | h1
        · exact ZFSet.mem_pair.2 (Or.inl (congrArg Subtype.val h1))
        · exact ZFSet.mem_pair.2 (Or.inr (congrArg Subtype.val h1))
      · intro ht
        rcases ZFSet.mem_pair.1 ht with rfl | rfl
        · exact (hz a).2 (Or.inl rfl)
        · exact (hz b).2 (Or.inr rfl)
    · intro hz t
      change t.1 ∈ z.1 ↔ t = a ∨ t = b
      rw [hz, ZFSet.mem_pair]
      exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm
  constructor
  · intro hp
    ext z
    rw [zfKPair, ZFSet.mem_pair]
    constructor
    · intro hz
      let z' : VonNeumannStage γ := ⟨z, lt_trans (ZFSet.rank_lt_of_mem hz) p.2⟩
      exact ((hp z').1 hz).imp (hS z').1 (hP z').1
    · rintro (rfl | rfl)
      · exact (hp ⟨{a.1}, rank_singleton_lt hlim a.2⟩).2 (Or.inl ((hS _).2 rfl))
      · exact (hp ⟨{a.1, b.1}, rank_pair_lt hlim a.2 b.2⟩).2 (Or.inr ((hP _).2 rfl))
  · intro hp z
    change z.1 ∈ p.1 ↔ _
    rw [hp, zfKPair, ZFSet.mem_pair, hS z, hP z]

private lemma memKPair_vk_iff {γ : Ordinal.{u}} (hlim : Order.IsSuccLimit γ)
    (a b g : VonNeumannStage γ) :
    MemKPairP (VonNeumannMem γ) a b g ↔ zfKPair a.1 b.1 ∈ g.1 := by
  constructor
  · rintro ⟨p, hp, hkp⟩
    change p.1 ∈ g.1 at hp
    rwa [(isKPair_vk_iff hlim p a b).1 hkp] at hp
  · intro hg
    exact ⟨⟨zfKPair a.1 b.1, rank_zfKPair_lt hlim a.2 b.2⟩, hg,
      (isKPair_vk_iff hlim _ a b).2 rfl⟩

private lemma zfKPair_inj {a b c d : ZFSet.{u}} :
    zfKPair a b = zfKPair c d ↔ a = c ∧ b = d := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have h1 : ({a} : ZFSet.{u}) ∈ zfKPair c d := h ▸ ZFSet.mem_pair.2 (Or.inl rfl)
  rw [zfKPair, ZFSet.mem_pair] at h1
  have hac : a = c := by
    rcases h1 with h1 | h1
    · exact ZFSet.mem_singleton.1 (h1 ▸ ZFSet.mem_singleton.2 rfl)
    · have hc : c ∈ ({a} : ZFSet.{u}) := h1.symm ▸ ZFSet.mem_pair.2 (Or.inl rfl)
      exact (ZFSet.mem_singleton.1 hc).symm
  subst hac
  have h2 : ({a, b} : ZFSet.{u}) ∈ zfKPair a d := h ▸ ZFSet.mem_pair.2 (Or.inr rfl)
  rw [zfKPair, ZFSet.mem_pair] at h2
  rcases h2 with h2 | h2
  · have hb : b = a := ZFSet.mem_singleton.1 (h2 ▸ ZFSet.mem_pair.2 (Or.inr rfl))
    subst hb
    have h3 : ({b, d} : ZFSet.{u}) ∈ zfKPair b b := h.symm ▸ ZFSet.mem_pair.2 (Or.inr rfl)
    rw [zfKPair, ZFSet.mem_pair, ZFSet.pair_eq_singleton, or_self] at h3
    exact ⟨rfl, (ZFSet.mem_singleton.1 (h3 ▸ ZFSet.mem_pair.2 (Or.inr rfl))).symm⟩
  · have hb : b ∈ ({a, d} : ZFSet.{u}) := h2 ▸ ZFSet.mem_pair.2 (Or.inr rfl)
    rcases ZFSet.mem_pair.1 hb with rfl | rfl
    · have hd : d ∈ ({b, b} : ZFSet.{u}) := h2.symm ▸ ZFSet.mem_pair.2 (Or.inr rfl)
      rw [ZFSet.pair_eq_singleton, ZFSet.mem_singleton] at hd
      exact ⟨rfl, hd.symm⟩
    · exact ⟨rfl, rfl⟩

private lemma isEmpty_vk_iff {γ : Ordinal.{u}} (e : VonNeumannStage γ) :
    IsEmptyP (VonNeumannMem γ) e ↔ e.1 = ∅ := by
  refine ⟨fun h => ?_, fun h z hz => by
    change z.1 ∈ e.1 at hz
    rw [h] at hz
    exact ZFSet.notMem_empty z.1 hz⟩
  ext z
  refine ⟨fun hz => False.elim (h ⟨z, lt_trans (ZFSet.rank_lt_of_mem hz) e.2⟩ hz),
    fun hz => False.elim (ZFSet.notMem_empty z hz)⟩

private lemma isSucc_vk_iff {γ : Ordinal.{u}} (y x : VonNeumannStage γ) :
    IsSuccP (VonNeumannMem γ) y x ↔ ∀ z : ZFSet.{u}, z ∈ y.1 ↔ z ∈ x.1 ∨ z = x.1 := by
  constructor
  · intro h z
    constructor
    · intro hz
      rcases (h ⟨z, lt_trans (ZFSet.rank_lt_of_mem hz) y.2⟩).1 hz with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (congrArg Subtype.val h1)
    · rintro (hz | rfl)
      · exact (h ⟨z, lt_trans (ZFSet.rank_lt_of_mem hz) x.2⟩).2 (Or.inl hz)
      · exact (h x).2 (Or.inr rfl)
  · intro h z
    change z.1 ∈ y.1 ↔ z.1 ∈ x.1 ∨ z = x
    rw [h z.1]
    exact or_congr Iff.rfl Subtype.ext_iff.symm

private lemma isOrd_vk_iff {γ : Ordinal.{u}} (δ : VonNeumannStage γ) :
    IsOrdP (VonNeumannMem γ) δ ↔ IsOrdP (· ∈ ·) δ.1 := by
  constructor
  · rintro ⟨ht, hirr, htr, htri⟩
    refine ⟨fun x hx y hy => ?_, fun x hx => ?_, fun x y z hx hy hz => ?_, fun x y hx hy => ?_⟩
    · have hx' : x.rank < γ := lt_trans (ZFSet.rank_lt_of_mem hx) δ.2
      have hy' : y.rank < γ := lt_trans (ZFSet.rank_lt_of_mem hy) hx'
      exact ht ⟨x, hx'⟩ hx ⟨y, hy'⟩ hy
    · exact hirr ⟨x, lt_trans (ZFSet.rank_lt_of_mem hx) δ.2⟩ hx
    · exact htr ⟨x, lt_trans (ZFSet.rank_lt_of_mem hx) δ.2⟩
        ⟨y, lt_trans (ZFSet.rank_lt_of_mem hy) δ.2⟩
        ⟨z, lt_trans (ZFSet.rank_lt_of_mem hz) δ.2⟩ hx hy hz
    · rcases htri ⟨x, lt_trans (ZFSet.rank_lt_of_mem hx) δ.2⟩
        ⟨y, lt_trans (ZFSet.rank_lt_of_mem hy) δ.2⟩ hx hy with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr h)
  · rintro ⟨ht, hirr, htr, htri⟩
    refine ⟨fun x hx y hy => ht x.1 hx y.1 hy, fun x hx => hirr x.1 hx,
      fun x y z hx hy hz => htr x.1 y.1 z.1 hx hy hz, fun x y hx hy => ?_⟩
    rcases htri x.1 y.1 hx hy with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr h)

private lemma isLimitOrd_vk_iff {γ : Ordinal.{u}} (w : VonNeumannStage γ) :
    IsLimitOrdP (VonNeumannMem γ) w ↔
      ∃ α < γ, w.1 = zfOrd α ∧ 0 < α ∧ Order.IsSuccLimit α := by
  constructor
  · rintro ⟨ho, ⟨e, he, hemp⟩, hsc⟩
    have hw : w.1 = zfOrd w.1.rank := eq_zfOrd_of_isOrd w.1 ((isOrd_vk_iff w).1 ho)
    refine ⟨w.1.rank, w.2, hw, ?_, ?_⟩
    · have he0 : zfOrd 0 ∈ zfOrd w.1.rank := by
        rw [zfOrd_zero, ← (isEmpty_vk_iff e).1 hemp, ← hw]
        exact he
      exact zfOrd_mem_iff.1 he0
    · rw [Order.isSuccLimit_iff]
      refine ⟨?_, ?_⟩
      · intro hbot
        have h0 : w.1.rank = 0 := hbot.eq_bot
        have he0 : zfOrd 0 ∈ zfOrd w.1.rank := by
          rw [zfOrd_zero, ← (isEmpty_vk_iff e).1 hemp, ← hw]
          exact he
        exact not_lt_zero (h0 ▸ zfOrd_mem_iff.1 he0)
      · intro β hcov
        have hβ : β < w.1.rank := hcov.lt
        have heq : w.1.rank = β + 1 := by
          rw [← Order.succ_eq_add_one]
          exact (hcov.succ_eq).symm
        have hβw : zfOrd β ∈ w.1 := hw ▸ zfOrd_mem_iff.2 hβ
        rcases hsc ⟨zfOrd β, by rw [rank_zfOrd]; exact lt_trans hβ w.2⟩ hβw with ⟨y, hy, hsy⟩
        have hy_eq : y.1 = zfOrd (β + 1) := by
          ext z
          rw [(isSucc_vk_iff y _).1 hsy, zfOrd_add_one]
        have hmem : zfOrd (β + 1) ∈ zfOrd (β + 1) := by
          have hy' : y.1 ∈ w.1 := hy
          rwa [hy_eq, hw, heq] at hy'
        exact lt_irrefl _ (zfOrd_mem_iff.1 hmem)
  · rintro ⟨α, hα, hw, hpos, hlim⟩
    refine ⟨(isOrd_vk_iff w).2 (hw ▸ isOrd_zfOrd α), ?_, ?_⟩
    · refine ⟨⟨∅, by rw [ZFSet.rank_empty]; exact lt_trans hpos hα⟩, ?_,
        (isEmpty_vk_iff _).2 rfl⟩
      change (∅ : ZFSet.{u}) ∈ w.1
      rw [hw, ← zfOrd_zero]
      exact zfOrd_mem_iff.2 hpos
    · intro x hx
      change x.1 ∈ w.1 at hx
      rw [hw] at hx
      rcases (mem_zfOrd α x.1).1 hx with ⟨β, hβ, hxeq⟩
      have hβ1 : β + 1 < α := hlim.add_one_lt hβ
      refine ⟨⟨zfOrd (β + 1), by rw [rank_zfOrd]; exact lt_trans hβ1 hα⟩, ?_, ?_⟩
      · change zfOrd (β + 1) ∈ w.1
        rw [hw]
        exact zfOrd_mem_iff.2 hβ1
      · refine (isSucc_vk_iff _ _).2 fun z => ?_
        rw [hxeq, zfOrd_add_one]

private lemma isOmegaCore_vk_iff {γ : Ordinal.{u}} (hω : Ordinal.omega0 < γ)
    (w : VonNeumannStage γ) :
    IsOmegaCoreP (VonNeumannMem γ) w ↔ w.1 = zfOrd Ordinal.omega0 := by
  constructor
  · rintro ⟨hlim, hpred⟩
    rcases (isLimitOrd_vk_iff w).1 hlim with ⟨α, _, hw, hpos, halim⟩
    have hge : Ordinal.omega0 ≤ α := by
      rw [Ordinal.omega0_le]
      intro n
      induction n with
      | zero => exact le_of_lt hpos
      | succ n ih =>
        rcases lt_or_eq_of_le ih with hlt | heq
        · exact le_of_lt (by simpa [Nat.cast_succ] using halim.add_one_lt hlt)
        · exact False.elim (nat_not_isSuccLimit n (heq ▸ halim))
    rcases lt_or_eq_of_le hge with hgt | rfl
    · have hmem : zfOrd Ordinal.omega0 ∈ w.1 := hw ▸ zfOrd_mem_iff.2 hgt
      rcases hpred ⟨zfOrd Ordinal.omega0, by rwa [rank_zfOrd]⟩ hmem with hemp | ⟨y, hy, hsy⟩
      · have h0 : zfOrd (Ordinal.omega0 : Ordinal.{u}) = zfOrd 0 :=
          ((isEmpty_vk_iff _).1 hemp).trans zfOrd_zero.symm
        exact False.elim (Ordinal.omega0_ne_zero (zfOrd_inj h0))
      · change y.1 ∈ w.1 at hy
        rw [hw] at hy
        rcases (mem_zfOrd α y.1).1 hy with ⟨β, _, hyβ⟩
        have heq : zfOrd Ordinal.omega0 = zfOrd (β + 1) := by
          ext z
          rw [(isSucc_vk_iff _ _).1 hsy, hyβ, zfOrd_add_one]
        have hno : ¬ Order.IsSuccLimit (β + 1) := by
          rw [← Order.succ_eq_add_one]
          exact Order.not_isSuccLimit_succ β
        exact False.elim (hno (zfOrd_inj heq ▸ Ordinal.isSuccLimit_omega0))
    · exact hw
  · intro hw
    refine ⟨(isLimitOrd_vk_iff w).2
      ⟨Ordinal.omega0, hω, hw, Ordinal.omega0_pos, Ordinal.isSuccLimit_omega0⟩, ?_⟩
    intro x hx
    change x.1 ∈ w.1 at hx
    rw [hw] at hx
    rcases (mem_zfOrd Ordinal.omega0 x.1).1 hx with ⟨β, hβ, hxeq⟩
    rcases Ordinal.lt_omega0.1 hβ with ⟨n, rfl⟩
    cases n with
    | zero => exact Or.inl ((isEmpty_vk_iff x).2 (hxeq.trans zfOrd_zero))
    | succ n =>
      have hn : (n : Ordinal.{u}) < Ordinal.omega0 := Ordinal.natCast_lt_omega0 n
      refine Or.inr ⟨⟨zfOrd n, by rw [rank_zfOrd]; exact lt_trans hn hω⟩, ?_, ?_⟩
      · change zfOrd (n : Ordinal.{u}) ∈ w.1
        rw [hw]
        exact zfOrd_mem_iff.2 hn
      · refine (isSucc_vk_iff _ _).2 fun z => ?_
        rw [hxeq, Nat.cast_succ, zfOrd_add_one]

/-- When `kappa` is the least strongly inaccessible cardinal, `(V_kappa; in) |= baseTheory`. -/
private lemma vk_baseModel {κ : Cardinal.{u}} (hκ : IsLeastStronglyInaccessible κ) :
    BaseModel (VonNeumannMem κ.ord) := by
  rcases hκ with ⟨⟨hAleph, _, _⟩, hMin⟩
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord (le_of_lt hAleph)
  have hω : Ordinal.omega0 < κ.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_omega0]
    exact hAleph
  have hpos : (0 : Ordinal.{u}) < κ.ord := lt_trans Ordinal.omega0_pos hω
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    ext z
    exact ⟨fun hz => (hab ⟨z, lt_trans (ZFSet.rank_lt_of_mem hz) a.2⟩).1 hz,
      fun hz => (hab ⟨z, lt_trans (ZFSet.rank_lt_of_mem hz) b.2⟩).2 hz⟩
  · exact ⟨⟨∅, by rwa [ZFSet.rank_empty]⟩, (isEmpty_vk_iff _).2 rfl⟩
  · intro a b
    refine ⟨⟨{a.1, b.1}, rank_pair_lt hlim a.2 b.2⟩, fun t => ?_⟩
    change t.1 ∈ ({a.1, b.1} : ZFSet.{u}) ↔ t = a ∨ t = b
    rw [ZFSet.mem_pair]
    exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm
  · intro a
    refine ⟨⟨a.1.sUnion, lt_of_le_of_lt (ZFSet.rank_sUnion_le a.1) a.2⟩, fun z => ?_⟩
    change z.1 ∈ a.1.sUnion ↔ _
    rw [ZFSet.mem_sUnion]
    exact ⟨fun ⟨y, hy, hzy⟩ => ⟨⟨y, lt_trans (ZFSet.rank_lt_of_mem hy) a.2⟩, hy, hzy⟩,
      fun ⟨y, hy, hzy⟩ => ⟨y.1, hy, hzy⟩⟩
  · intro a
    have hrp : a.1.powerset.rank < κ.ord := by
      rw [ZFSet.rank_powerset, Order.succ_eq_add_one]
      exact hlim.add_one_lt a.2
    refine ⟨⟨a.1.powerset, hrp⟩, fun z => ?_⟩
    change z.1 ∈ a.1.powerset ↔ _
    rw [ZFSet.mem_powerset]
    exact ⟨fun h y hy => h hy, fun h y hy => h ⟨y, lt_trans (ZFSet.rank_lt_of_mem hy) z.2⟩ hy⟩
  · refine ⟨⟨zfOrd Ordinal.omega0, by rwa [rank_zfOrd]⟩,
      (isOmegaCore_vk_iff hω _).2 rfl, fun u hu => Subtype.ext ((isOmegaCore_vk_iff hω u).1 hu)⟩
  · intro w n σ a hw hn hσ
    have hw' : w.1 = zfOrd Ordinal.omega0 := (isOmegaCore_vk_iff hω w).1 hw
    change n.1 ∈ w.1 at hn
    rw [hw'] at hn
    rcases (mem_zfOrd Ordinal.omega0 n.1).1 hn with ⟨β, hβ, hneq⟩
    rcases Ordinal.lt_omega0.1 hβ with ⟨m, rfl⟩
    let fn : Fin (m + 1) → ZFSet.{u} := Fin.cases (zfKPair ∅ a.1) fun j =>
      have hj : zfOrd (j.1 : Ordinal.{u}) ∈ n.1 :=
        hneq ▸ zfOrd_mem_iff.2 (Nat.cast_lt.2 j.2)
      let jv : VonNeumannStage κ.ord :=
        ⟨zfOrd j.1, lt_trans (ZFSet.rank_lt_of_mem hj) n.2⟩
      zfKPair (zfOrd ((j.1 : ℕ) + 1 : Ordinal.{u})) (Classical.choose (hσ.2 jv hj)).1
    let bound : Ordinal.{u} := max (max σ.1.rank (a.1.rank + 1)) Ordinal.omega0
    have hbnd : bound < κ.ord := max_lt (max_lt σ.2 (hlim.add_one_lt a.2)) hω
    let σ'z : ZFSet.{u} := ZFSet.range (fun i : ULift.{u} (Fin (m + 1)) => fn i.down)
    have hkp_bnd : ∀ u v : ZFSet.{u}, u.rank < bound → v.rank < bound →
        (zfKPair u v).rank < bound + 1 + 1 :=
      fun _ _ hu hv => rank_zfKPair_lt_add_two hu hv
    have hσ'_rk : σ'z.rank < κ.ord := by
      refine lt_of_le_of_lt (rank_le_of_forall_mem fun z hz => ?_)
        (hlim.add_one_lt (hlim.add_one_lt hbnd))
      rcases ZFSet.mem_range.1 hz with ⟨⟨i⟩, rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · refine hkp_bnd ∅ a.1 ?_
          (lt_of_lt_of_le (ord_lt_add_one a.1.rank)
            (le_trans (le_max_right _ _) (le_max_left _ _)))
        rw [ZFSet.rank_empty]
        exact lt_of_lt_of_le Ordinal.omega0_pos (le_max_right _ _)
      · have hj : zfOrd (j.1 : Ordinal.{u}) ∈ n.1 :=
          hneq ▸ zfOrd_mem_iff.2 (Nat.cast_lt.2 j.2)
        let jv : VonNeumannStage κ.ord :=
          ⟨zfOrd j.1, lt_trans (ZFSet.rank_lt_of_mem hj) n.2⟩
        let val := Classical.choose (hσ.2 jv hj)
        have hmv : zfKPair jv.1 val.1 ∈ σ.1 :=
          (memKPair_vk_iff hlim jv val σ).1 (Classical.choose_spec (hσ.2 jv hj)).1
        have hvr : val.1.rank < σ.1.rank := by
          have h1 : ({jv.1, val.1} : ZFSet.{u}) ∈ zfKPair jv.1 val.1 :=
            ZFSet.mem_pair.2 (Or.inr rfl)
          have h2 : val.1 ∈ ({jv.1, val.1} : ZFSet.{u}) := ZFSet.mem_pair.2 (Or.inr rfl)
          exact lt_trans (ZFSet.rank_lt_of_mem h2)
            (lt_trans (ZFSet.rank_lt_of_mem h1) (ZFSet.rank_lt_of_mem hmv))
        have hidx_rk : (zfOrd ((j.1 : ℕ) + 1 : Ordinal.{u})).rank < bound := by
          rw [rank_zfOrd, ← Nat.cast_succ]
          exact lt_of_lt_of_le (Ordinal.natCast_lt_omega0 (j.1 + 1)) (le_max_right _ _)
        have hval_rk : val.1.rank < bound :=
          lt_of_lt_of_le hvr (le_trans (le_max_left _ _) (le_max_left _ _))
        exact hkp_bnd _ _ hidx_rk hval_rk
    exact ⟨⟨σ'z, hσ'_rk⟩, by
      have sn_rk : (zfOrd ((m : Ordinal.{u}) + 1)).rank < κ.ord := by
        rw [rank_zfOrd, ← Nat.cast_succ]
        exact lt_trans (Ordinal.natCast_lt_omega0 (m + 1)) hω
      let sn : VonNeumannStage κ.ord := ⟨zfOrd ((m : Ordinal.{u}) + 1), sn_rk⟩
      let σ' : VonNeumannStage κ.ord := ⟨σ'z, hσ'_rk⟩
      have hmem_fn : ∀ i : Fin (m + 1), fn i ∈ σ'z :=
        fun i => ZFSet.mem_range.2 ⟨⟨i⟩, rfl⟩
      have hpair_fn : ∀ i : Fin (m + 1), ∃ v : VonNeumannStage κ.ord,
          fn i = zfKPair (zfOrd (i.1 : Ordinal.{u})) v.1 := by
        intro i
        refine Fin.cases ⟨a, by simp [fn, zfOrd_zero]⟩ (fun j => ?_) i
        have hj : zfOrd (j.1 : Ordinal.{u}) ∈ n.1 :=
          hneq ▸ zfOrd_mem_iff.2 (Nat.cast_lt.2 j.2)
        let jv : VonNeumannStage κ.ord :=
          ⟨zfOrd j.1, lt_trans (ZFSet.rank_lt_of_mem hj) n.2⟩
        exact ⟨Classical.choose (hσ.2 jv hj), by simp [fn, Nat.cast_succ]⟩
      refine ⟨sn, (isSucc_vk_iff sn n).2 fun z => by rw [hneq, zfOrd_add_one],
        ⟨?_, ?_⟩, ?_, ?_⟩
      · intro p hp
        rcases ZFSet.mem_range.1 hp with ⟨⟨i⟩, hpi⟩
        rcases hpair_fn i with ⟨v, hfv⟩
        have hi_mem : zfOrd (i.1 : Ordinal.{u}) ∈ sn.1 := by
          change zfOrd (i.1 : Ordinal.{u}) ∈ zfOrd ((m : Ordinal.{u}) + 1)
          rw [← Nat.cast_succ]
          exact zfOrd_mem_iff.2 (Nat.cast_lt.2 i.2)
        refine ⟨⟨zfOrd i.1, lt_trans (ZFSet.rank_lt_of_mem hi_mem) sn.2⟩, v, hi_mem,
          (isKPair_vk_iff hlim _ _ _).2 (hpi.symm.trans hfv)⟩
      · intro idx hidx
        change idx.1 ∈ zfOrd ((m : Ordinal.{u}) + 1) at hidx
        rw [← Nat.cast_succ] at hidx
        rcases (mem_zfOrd _ idx.1).1 hidx with ⟨γ, hγ, hidxeq⟩
        rcases Ordinal.lt_omega0.1 (lt_trans hγ (Ordinal.natCast_lt_omega0 (m + 1))) with ⟨q, rfl⟩
        have hqm : q < m + 1 := Nat.cast_lt.1 hγ
        rcases hpair_fn ⟨q, hqm⟩ with ⟨v, hfv⟩
        refine ⟨v, (memKPair_vk_iff hlim idx v σ').2 (by rw [hidxeq, ← hfv]; exact hmem_fn _), ?_⟩
        intro v' hv'
        have hm' := (memKPair_vk_iff hlim idx v' σ').1 hv'
        rcases ZFSet.mem_range.1 hm' with ⟨⟨i'⟩, hi'⟩
        rcases hpair_fn i' with ⟨vi, hfvi⟩
        rw [hfvi, hidxeq] at hi'
        rcases zfKPair_inj.1 hi' with ⟨hqi, hvv⟩
        have hfeq : i' = ⟨q, hqm⟩ := Fin.ext (Nat.cast_injective (zfOrd_inj hqi))
        subst hfeq
        rw [hfv] at hfvi
        exact Subtype.ext (hvv.symm.trans (zfKPair_inj.1 hfvi).2.symm)
      · refine ⟨⟨∅, by rwa [ZFSet.rank_empty]⟩, (isEmpty_vk_iff _).2 rfl,
          (memKPair_vk_iff hlim _ a σ').2 (hmem_fn 0)⟩
      · intro idx v si hidx hmv hsi
        change idx.1 ∈ n.1 at hidx
        rw [hneq] at hidx
        rcases (mem_zfOrd _ idx.1).1 hidx with ⟨γ, hγ, hidxeq⟩
        rcases Ordinal.lt_omega0.1 (lt_trans hγ (Ordinal.natCast_lt_omega0 m)) with ⟨q, rfl⟩
        have hqm : q < m := Nat.cast_lt.1 hγ
        have hsi_eq : si.1 = zfOrd ((q : Ordinal.{u}) + 1) := by
          ext z
          rw [(isSucc_vk_iff si idx).1 hsi, hidxeq, zfOrd_add_one]
        have hj : zfOrd (q : Ordinal.{u}) ∈ n.1 := hneq ▸ zfOrd_mem_iff.2 (Nat.cast_lt.2 hqm)
        let jv : VonNeumannStage κ.ord := ⟨zfOrd q, lt_trans (ZFSet.rank_lt_of_mem hj) n.2⟩
        have hjv : idx = jv := Subtype.ext hidxeq
        subst hjv
        have hveq : v = Classical.choose (hσ.2 jv hj) :=
          (Classical.choose_spec (hσ.2 jv hj)).2 v hmv
        refine (memKPair_vk_iff hlim si v σ').2 ?_
        rw [hsi_eq, hveq]
        exact hmem_fn (Fin.succ ⟨q, hqm⟩)⟩
  · rintro ⟨δ, ho, ⟨w, hwd, hwlim⟩, hreg, hsl⟩
    have hδ : δ.1 = zfOrd δ.1.rank := eq_zfOrd_of_isOrd δ.1 ((isOrd_vk_iff δ).1 ho)
    let γ : Ordinal.{u} := δ.1.rank
    have hγ : γ < κ.ord := δ.2
    let μ : Cardinal.{u} := γ.card
    have hμlt : μ < κ := Cardinal.lt_ord.1 hγ
    have mkGraph : ∀ {α : Ordinal.{u}}, α < γ →
        ∀ f : α.ToType → {η : Ordinal.{u} // η < γ},
          ∃ g : VonNeumannStage κ.ord,
            ∀ (x y : VonNeumannStage κ.ord),
              MemKPairP (VonNeumannMem κ.ord) x y g ↔
                ∃ i : α.ToType,
                  x.1 = zfOrd (Ordinal.typein (· < · : α.ToType → α.ToType → Prop) i) ∧
                  y.1 = zfOrd (f i).1 := by
      intro α hα f
      let gz : ZFSet.{u} := ZFSet.range fun i : α.ToType =>
        zfKPair (zfOrd (Ordinal.typein (· < · : α.ToType → α.ToType → Prop) i)) (zfOrd (f i).1)
      have hgz : gz.rank < κ.ord := by
        have h3 : γ + 1 + 1 < κ.ord :=
          hlim.add_one_lt (hlim.add_one_lt hγ)
        refine lt_of_le_of_lt (rank_le_of_forall_mem fun z hz => ?_) h3
        rcases ZFSet.mem_range.1 hz with ⟨i, rfl⟩
        have h1 : (zfOrd (Ordinal.typein (· < · : α.ToType → α.ToType → Prop) i)).rank < γ := by
          rw [rank_zfOrd]
          exact lt_trans (Ordinal.typein_lt_self i) hα
        have h2 : (zfOrd (f i).1).rank < γ := by rw [rank_zfOrd]; exact (f i).2
        exact rank_zfKPair_lt_add_two h1 h2
      refine ⟨⟨gz, hgz⟩, fun x y => (memKPair_vk_iff hlim x y _).trans ?_⟩
      rw [ZFSet.mem_range]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, (zfKPair_inj.1 hi).1.symm, (zfKPair_inj.1 hi).2.symm⟩,
        fun ⟨i, hx, hy⟩ => ⟨i, by rw [hx, hy]⟩⟩
    have hFuncBound : ∀ {α : Ordinal.{u}}, α < γ →
        ∀ f : α.ToType → {η : Ordinal.{u} // η < γ},
          ∃ β < γ, ∀ i : α.ToType, (f i).1 < β := by
      intro α hα f
      rcases mkGraph hα f with ⟨g, hg⟩
      let av : VonNeumannStage κ.ord := ⟨zfOrd α, by rw [rank_zfOrd]; exact lt_trans hα hγ⟩
      have hav : VonNeumannMem κ.ord av δ := by
        change zfOrd α ∈ δ.1; rw [hδ]; exact zfOrd_mem_iff.2 hα
      have hgf : IsFuncP (VonNeumannMem κ.ord) g av δ := by
        intro x hx
        rcases (zfOrdEquiv α).surjective ⟨x.1, hx⟩ with ⟨i, hi⟩
        have hxi : x.1 = zfOrd (Ordinal.typein (· < · : α.ToType → α.ToType → Prop) i) :=
          (congrArg Subtype.val hi).symm
        let yv : VonNeumannStage κ.ord :=
          ⟨zfOrd (f i).1, by rw [rank_zfOrd]; exact lt_trans (f i).2 hγ⟩
        have hyv : VonNeumannMem κ.ord yv δ := by
          change zfOrd (f i).1 ∈ δ.1; rw [hδ]; exact zfOrd_mem_iff.2 (f i).2
        refine ⟨yv, hyv, (hg x yv).2 ⟨i, hxi, rfl⟩, ?_⟩
        intro y' hy'
        rcases (hg x y').1 hy' with ⟨j, hxj, hyj⟩
        have hij := (Ordinal.typein (· < · : α.ToType → α.ToType → Prop)).injective
          (zfOrd_inj (hxi.symm.trans hxj))
        subst hij
        exact Subtype.ext hyj
      rcases hreg av g hav hgf with ⟨bv, hbv, hbd⟩
      change bv.1 ∈ δ.1 at hbv
      rw [hδ] at hbv
      rcases (mem_zfOrd γ bv.1).1 hbv with ⟨β, hβ, hbveq⟩
      refine ⟨β, hβ, fun i => ?_⟩
      let oi := Ordinal.typein (· < · : α.ToType → α.ToType → Prop) i
      have hoi : oi < α := Ordinal.typein_lt_self i
      let xv : VonNeumannStage κ.ord :=
        ⟨zfOrd oi, by rw [rank_zfOrd]; exact lt_trans (lt_trans hoi hα) hγ⟩
      let yv : VonNeumannStage κ.ord :=
        ⟨zfOrd (f i).1, by rw [rank_zfOrd]; exact lt_trans (f i).2 hγ⟩
      have hres : yv.1 ∈ bv.1 :=
        hbd xv yv (zfOrd_mem_iff.2 hoi) ((hg xv yv).2 ⟨i, rfl, rfl⟩)
      rw [hbveq] at hres
      exact zfOrd_mem_iff.1 hres
    have hγ_ord : γ = μ.ord := by
      refine le_antisymm ?_ (Cardinal.ord_card_le γ)
      by_contra hlt
      have hlt' : μ.ord < γ := lt_of_not_ge hlt
      have hcard : Cardinal.mk μ.ord.ToType = Cardinal.mk γ.ToType := by
        rw [Cardinal.mk_toType, Cardinal.mk_toType, Cardinal.card_ord]
      let e : μ.ord.ToType ≃ γ.ToType := Classical.choice (Cardinal.eq.1 hcard)
      let f : μ.ord.ToType → {η : Ordinal.{u} // η < γ} := fun i =>
        ⟨Ordinal.typein (· < · : γ.ToType → γ.ToType → Prop) (e i), Ordinal.typein_lt_self _⟩
      rcases hFuncBound hlt' f with ⟨β, hβ, hbd⟩
      have hβ' : β < Ordinal.type (· < · : γ.ToType → γ.ToType → Prop) := by
        rwa [Ordinal.type_toType]
      rcases Ordinal.typein_surj (· < · : γ.ToType → γ.ToType → Prop) hβ' with ⟨j, rfl⟩
      have hself : (f (e.symm j)).1 < (f (e.symm j)).1 := by
        simpa only [f, Equiv.apply_symm_apply] using hbd (e.symm j)
      exact lt_irrefl _ hself
    have hωγ : Ordinal.omega0 < γ := by
      rcases (isLimitOrd_vk_iff w).1 hwlim with ⟨α, _, hwa, hapos, halim⟩
      have hαlt : α < γ := zfOrd_mem_iff.1 (by rw [← hwa, ← hδ]; exact hwd)
      have hωα : Ordinal.omega0 ≤ α := by
        rw [Ordinal.omega0_le]
        intro n
        induction n with
        | zero => exact le_of_lt hapos
        | succ n ih =>
          rcases lt_or_eq_of_le ih with h1 | h1
          · exact le_of_lt (by simpa [Nat.cast_succ] using halim.add_one_lt h1)
          · exact False.elim (nat_not_isSuccLimit n (h1 ▸ halim))
      exact lt_of_le_of_lt hωα hαlt
    have hμ_aleph : Cardinal.aleph0 < μ := by
      rw [← Ordinal.card_omega0, ← Cardinal.lt_ord, ← hγ_ord]
      exact hωγ
    have hμ_reg : μ.IsRegular := by
      rw [Cardinal.isRegular_iff]
      refine ⟨le_of_lt hμ_aleph, le_of_not_gt fun hcof => ?_⟩
      let c : Cardinal.{u} := μ.ord.cof
      have hc_lt : c.ord < γ := by
        rw [hγ_ord, Cardinal.lt_ord, Cardinal.card_ord]
        exact hcof
      rcases Order.exists_cof_eq γ.ToType with ⟨S, hScof, hScard⟩
      have hSeq : Cardinal.mk c.ord.ToType = Cardinal.mk S := by
        rw [Cardinal.mk_toType, Cardinal.card_ord, hScard]
        change μ.ord.cof = Order.cof γ.ToType
        rw [← hγ_ord]
        exact (Ordinal.cof_toType γ).symm
      let e : c.ord.ToType ≃ S := Classical.choice (Cardinal.eq.1 hSeq)
      let f : c.ord.ToType → {η : Ordinal.{u} // η < γ} := fun i =>
        ⟨Ordinal.typein (· < · : γ.ToType → γ.ToType → Prop) (e i).1, Ordinal.typein_lt_self _⟩
      rcases hFuncBound hc_lt f with ⟨β, hβ, hbd⟩
      have hβ' : β < Ordinal.type (· < · : γ.ToType → γ.ToType → Prop) := by
        rwa [Ordinal.type_toType]
      rcases Ordinal.typein_surj (· < · : γ.ToType → γ.ToType → Prop) hβ' with ⟨j, rfl⟩
      rcases hScof j with ⟨j', hj'S, hjj'⟩
      have hle : (Ordinal.typein (· < · : γ.ToType → γ.ToType → Prop) j : Ordinal.{u}) ≤
          (f (e.symm ⟨j', hj'S⟩)).1 := by
        have hfeq : (f (e.symm ⟨j', hj'S⟩)).1 =
            Ordinal.typein (· < · : γ.ToType → γ.ToType → Prop) j' := by
          change Ordinal.typein (· < · : γ.ToType → γ.ToType → Prop) (e (e.symm ⟨j', hj'S⟩)).1 = _
          rw [Equiv.apply_symm_apply]
        rw [hfeq]
        rcases eq_or_lt_of_le hjj' with rfl | hlt
        · exact le_refl _
        · exact le_of_lt
            ((Ordinal.typein (· < · : γ.ToType → γ.ToType → Prop)).map_rel_iff.2 hlt)
      exact not_lt_of_ge hle (hbd (e.symm ⟨j', hj'S⟩))
    have hμ_sl : μ.IsStrongLimit := by
      refine ⟨ne_of_gt (lt_trans Cardinal.aleph0_pos hμ_aleph), fun c hc => ?_⟩
      by_contra hge
      have hle : μ ≤ 2 ^ c := le_of_not_gt hge
      let α : Ordinal.{u} := c.ord
      have hα : α < γ := by
        rw [hγ_ord, Cardinal.lt_ord, Cardinal.card_ord]
        exact hc
      let pz : ZFSet.{u} := (zfOrd α).powerset
      have hpz : pz.rank < κ.ord := by
        rw [ZFSet.rank_powerset, rank_zfOrd, Order.succ_eq_add_one]
        exact hlim.add_one_lt (lt_trans hα hγ)
      let av : VonNeumannStage κ.ord := ⟨zfOrd α, by rw [rank_zfOrd]; exact lt_trans hα hγ⟩
      let pv : VonNeumannStage κ.ord := ⟨pz, hpz⟩
      have hpPow : IsPowP (VonNeumannMem κ.ord) pv av := by
        intro z
        change z.1 ∈ (zfOrd α).powerset ↔ _
        rw [ZFSet.mem_powerset]
        exact ⟨fun h y hy => h hy,
          fun h y hy => h ⟨y, lt_trans (ZFSet.rank_lt_of_mem hy) z.2⟩ hy⟩
      have hcard_le : Cardinal.mk γ.ToType ≤ Cardinal.mk (Set α.ToType) := by
        rw [Cardinal.mk_toType, Cardinal.mk_set, Cardinal.mk_toType, Cardinal.card_ord]
        exact hle
      have _ : Nonempty γ.ToType := by
        rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_toType]
        exact ne_of_gt (lt_trans Cardinal.aleph0_pos hμ_aleph)
      rcases exists_surj_of_card_le hcard_le with ⟨H₀, hH₀⟩
      let gz : ZFSet.{u} := ZFSet.range fun S : Set α.ToType =>
        zfKPair ((zfOrdPowEquiv α) S).1
          (zfOrd (Ordinal.typein (· < · : γ.ToType → γ.ToType → Prop) (H₀ S)))
      have hgz : gz.rank < κ.ord := by
        have htop : max pz.rank γ + 1 + 1 < κ.ord :=
          hlim.add_one_lt (hlim.add_one_lt (max_lt hpz hγ))
        refine lt_of_le_of_lt (rank_le_of_forall_mem fun z hz => ?_) htop
        rcases ZFSet.mem_range.1 hz with ⟨S, rfl⟩
        let x := (zfOrdPowEquiv α) S
        have h1 : x.1.rank < max pz.rank γ :=
          lt_of_lt_of_le (ZFSet.rank_lt_of_mem x.2) (le_max_left _ _)
        have h2 : (zfOrd (Ordinal.typein (· < · : γ.ToType → γ.ToType → Prop) (H₀ S))).rank <
            max pz.rank γ := by
          rw [rank_zfOrd]
          exact lt_of_lt_of_le (Ordinal.typein_lt_self _) (le_max_right _ _)
        exact rank_zfKPair_lt_add_two h1 h2
      have hav : VonNeumannMem κ.ord av δ := by
        change zfOrd α ∈ δ.1; rw [hδ]; exact zfOrd_mem_iff.2 hα
      refine hsl av pv hav hpPow ⟨⟨gz, hgz⟩, ?_, ?_⟩
      · intro x y₁ y₂ _ h1 h2
        rcases ZFSet.mem_range.1 ((memKPair_vk_iff hlim x y₁ _).1 h1) with ⟨a₁, ha₁⟩
        rcases ZFSet.mem_range.1 ((memKPair_vk_iff hlim x y₂ _).1 h2) with ⟨a₂, ha₂⟩
        rcases zfKPair_inj.1 ha₁ with ⟨hx1, hy1⟩
        rcases zfKPair_inj.1 ha₂ with ⟨hx2, hy2⟩
        have haeq : a₁ = a₂ := (zfOrdPowEquiv α).injective (Subtype.ext (hx1.trans hx2.symm))
        subst haeq
        exact Subtype.ext (hy1.symm.trans hy2)
      · intro y hy
        rcases (zfOrdEquiv γ).surjective ⟨y.1, hδ ▸ hy⟩ with ⟨j, hj⟩
        rcases hH₀ j with ⟨S, rfl⟩
        let x := (zfOrdPowEquiv α) S
        refine ⟨⟨x.1, lt_trans (ZFSet.rank_lt_of_mem x.2) hpz⟩, x.2,
          (memKPair_vk_iff hlim _ y _).2 (ZFSet.mem_range.2 ⟨S, ?_⟩)⟩
        rw [show zfOrd (Ordinal.typein (· < · : γ.ToType → γ.ToType → Prop) (H₀ S)) = y.1
          from congrArg Subtype.val hj]
    exact not_lt_of_ge (hMin μ ⟨hμ_aleph, hμ_reg.2, hμ_sl.isStrongPrelimit⟩) hμlt

/-- Transfinite matching relation between `ZFSet.{u}` and a full second-order model `(W, s)`. -/
private def zfMatch {W : Type (u + 1)} (s : W → W → Prop) : ZFSet.{u} → W → Prop :=
  WellFounded.fix (IsWellFounded.wf (r := (· ∈ ·))) fun x ih w =>
    ∀ y : W, s y w ↔ ∃ (u : ZFSet.{u}) (hu : u ∈ x), ih u hu y

private lemma zfMatch_iff {W : Type (u + 1)} (s : W → W → Prop) (x : ZFSet.{u}) (w : W) :
    zfMatch s x w ↔ ∀ y : W, s y w ↔ ∃ u ∈ x, zfMatch s u y := by
  rw [zfMatch, WellFounded.fix_eq]
  exact forall_congr' fun _ => iff_congr Iff.rfl
    ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h⟩⟩

private lemma zfMatch_unique_right {W : Type (u + 1)} {s : W → W → Prop} (h : BaseModel s)
    {x : ZFSet.{u}} {w₁ w₂ : W} (h1 : zfMatch s x w₁) (h2 : zfMatch s x w₂) : w₁ = w₂ :=
  h.ext w₁ w₂ fun y => ((zfMatch_iff s x w₁).1 h1 y).trans ((zfMatch_iff s x w₂).1 h2 y).symm

private lemma zfMatch_unique_left {W : Type (u + 1)} (s : W → W → Prop) {α : Ordinal.{u}}
    (hex : ∀ u : ZFSet.{u}, u.rank < α → ∃ w : W, zfMatch s u w) :
    ∀ {x₁ x₂ : ZFSet.{u}} {w : W},
      x₁.rank ≤ α → x₂.rank ≤ α → zfMatch s x₁ w → zfMatch s x₂ w → x₁ = x₂ := by
  intro x₁
  exact @WellFounded.fix (ZFSet.{u})
    (fun a => ∀ {x₂ : ZFSet.{u}} {w : W},
      a.rank ≤ α → x₂.rank ≤ α → zfMatch s a w → zfMatch s x₂ w → a = x₂)
    (· ∈ ·) (IsWellFounded.wf (r := (· ∈ ·)))
    (fun x₁ ih x₂ w hr1 hr2 h1 h2 => by
  ext u
  constructor
  · intro hu
    have hur : u.rank < α := lt_of_lt_of_le (ZFSet.rank_lt_of_mem hu) hr1
    rcases hex u hur with ⟨y, hy⟩
    have hsy : s y w := ((zfMatch_iff s x₁ w).1 h1 y).2 ⟨u, hu, hy⟩
    rcases ((zfMatch_iff s x₂ w).1 h2 y).1 hsy with ⟨u', hu', hy'⟩
    have heq := ih u hu (le_of_lt hur)
      (le_of_lt (lt_of_lt_of_le (ZFSet.rank_lt_of_mem hu') hr2)) hy hy'
    rwa [heq]
  · intro hu
    have hur : u.rank < α := lt_of_lt_of_le (ZFSet.rank_lt_of_mem hu) hr2
    rcases hex u hur with ⟨y, hy⟩
    have hsy : s y w := ((zfMatch_iff s x₂ w).1 h2 y).2 ⟨u, hu, hy⟩
    rcases ((zfMatch_iff s x₁ w).1 h1 y).1 hsy with ⟨u', hu', hy'⟩
    have heq := ih u' hu'
      (le_of_lt (lt_of_lt_of_le (ZFSet.rank_lt_of_mem hu') hr1)) (le_of_lt hur) hy' hy
    rwa [← heq]) x₁

private lemma zfMatch_mem_iff {W : Type (u + 1)} (s : W → W → Prop) {α : Ordinal.{u}}
    (hex : ∀ u : ZFSet.{u}, u.rank < α → ∃ w : W, zfMatch s u w)
    {x₁ x₂ : ZFSet.{u}} {w₁ w₂ : W} (hr1 : x₁.rank ≤ α) (hr2 : x₂.rank ≤ α)
    (h1 : zfMatch s x₁ w₁) (h2 : zfMatch s x₂ w₂) :
    s w₁ w₂ ↔ x₁ ∈ x₂ := by
  refine ((zfMatch_iff s x₂ w₂).1 h2 w₁).trans ⟨?_, fun hx => ⟨x₁, hx, h1⟩⟩
  rintro ⟨u, hu, huw⟩
  have heq := zfMatch_unique_left s hex hr1
    (le_of_lt (lt_of_lt_of_le (ZFSet.rank_lt_of_mem hu) hr2)) h1 huw
  rwa [heq]

private lemma fullRepl_apply {W : Type (u + 1)} {s : W → W → Prop} (h : BaseModel s)
    (hZFC : ∀ Z : Set W, WFP s Z ∧ FullSepP s Z ∧ FullReplP s Z)
    (a : W) (R : W → W → Prop)
    (hR : ∀ x y₁ y₂ : W, s x a → R x y₁ → R x y₂ → y₁ = y₂) :
    ∃ b : W, ∀ y : W, s y b ↔ ∃ x : W, s x a ∧ R x y := by
  let Z : Set W := {p | ∃ x y : W, R x y ∧ p = kpair h x y}
  have hmem : ∀ x y : W, kpair h x y ∈ Z ↔ R x y := by
    intro x y
    refine ⟨?_, fun hxy => ⟨x, y, hxy, rfl⟩⟩
    rintro ⟨x', y', hxy', heq⟩
    rcases (kpair_inj h).1 heq with ⟨rfl, rfl⟩
    exact hxy'
  have hrepl := (hZFC Z).2.2 a fun x y₁ y₂ p₁ p₂ hx hp1 h1 hp2 h2 => by
    rw [(isKPair_iff h _ _ _).1 hp1, hmem] at h1
    rw [(isKPair_iff h _ _ _).1 hp2, hmem] at h2
    exact hR x y₁ y₂ hx h1 h2
  rcases hrepl with ⟨b, hb⟩
  refine ⟨b, fun y => (hb y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨x, p, hx, hkp, hpz⟩
    rw [(isKPair_iff h p x y).1 hkp, hmem] at hpz
    exact ⟨x, hx, hpz⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, kpair h x y, hx, (isKPair_iff h _ x y).2 rfl, (hmem x y).2 hxy⟩

private lemma zfMatch_nat_ord {W : Type (u + 1)} {s : W → W → Prop} (h : BaseModel s) :
    ∀ n : ℕ, zfMatch s (zfOrd (n : Ordinal.{u})) (numEl h n)
  | 0 => by
    rw [zfMatch_iff, Nat.cast_zero, zfOrd_zero]
    intro y
    exact ⟨fun hy => False.elim (emptyEl_spec h y hy),
      fun ⟨_, hu, _⟩ => False.elim (ZFSet.notMem_empty _ hu)⟩
  | n + 1 => by
    rw [zfMatch_iff, Nat.cast_succ]
    intro y
    rw [numEl, succEl_spec h]
    constructor
    · rintro (hy | rfl)
      · rcases ((zfMatch_iff s _ _).1 (zfMatch_nat_ord h n) y).1 hy with ⟨u, hu, huy⟩
        exact ⟨u, (zfOrd_add_one _ u).2 (Or.inl hu), huy⟩
      · exact ⟨zfOrd n, (zfOrd_add_one _ _).2 (Or.inr rfl), zfMatch_nat_ord h n⟩
    · rintro ⟨u, hu, huy⟩
      rcases (zfOrd_add_one (n : Ordinal.{u}) u).1 hu with hu | rfl
      · exact Or.inl (((zfMatch_iff s _ _).1 (zfMatch_nat_ord h n) y).2 ⟨u, hu, huy⟩)
      · exact Or.inr (zfMatch_unique_right h huy (zfMatch_nat_ord h n))

private lemma zfMatch_stage_exists {κ : Cardinal.{u}} (hκ : IsLeastStronglyInaccessible κ)
    {W : Type (u + 1)} {s : W → W → Prop} (h : BaseModel s)
    (hZFC : ∀ Z : Set W, WFP s Z ∧ FullSepP s Z ∧ FullReplP s Z) :
    ∀ α : Ordinal.{u}, α < κ.ord →
      (∀ x : ZFSet.{u}, x.rank < α → ∃ w : W, zfMatch s x w) ∧
      ∃ a : W, zfMatch s (zfV α) a := by
  intro α
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · intro _
    refine ⟨fun _ hx => False.elim (not_lt_zero hx), emptyEl h, ?_⟩
    rw [zfMatch_iff]
    intro y
    exact ⟨fun hy => False.elim (emptyEl_spec h y hy),
      fun ⟨_, hu, _⟩ => False.elim (not_lt_zero ((mem_zfV 0 _).1 hu))⟩
  · intro β ih hβ1
    rcases ih (lt_trans (ord_lt_add_one β) hβ1) with ⟨hex, a, ha⟩
    have hex1 : ∀ x : ZFSet.{u}, x.rank < β + 1 → ∃ w : W, zfMatch s x w := by
      intro x hx
      have hxle : x.rank ≤ β := Order.lt_succ_iff.1 (by rwa [Order.succ_eq_add_one])
      rcases (hZFC {y | ∃ u ∈ x, zfMatch s u y}).2.1 a with ⟨w, hw⟩
      refine ⟨w, (zfMatch_iff s x w).2 fun y => (hw y).trans ?_⟩
      refine ⟨fun H => H.2, fun ⟨u, hu, huy⟩ => ⟨?_, u, hu, huy⟩⟩
      exact ((zfMatch_iff s (zfV β) a).1 ha y).2
        ⟨u, (mem_zfV β u).2 (lt_of_lt_of_le (ZFSet.rank_lt_of_mem hu) hxle), huy⟩
    rcases h.pow a with ⟨p, hp⟩
    refine ⟨hex1, p, (zfMatch_iff s (zfV (β + 1)) p).2 fun z => (hp z).trans ?_⟩
    constructor
    · intro hsub
      let u : ZFSet.{u} := (zfV β).sep (fun t => ∃ y : W, s y z ∧ zfMatch s t y)
      have hur : u.rank < β + 1 := by
        rw [← Order.succ_eq_add_one, Order.lt_succ_iff]
        exact rank_le_of_forall_mem fun t ht => (mem_zfV β t).1 (ZFSet.mem_sep.1 ht).1
      refine ⟨u, (mem_zfV _ u).2 hur, (zfMatch_iff s u z).2 fun y => ?_⟩
      constructor
      · intro hyz
        rcases ((zfMatch_iff s (zfV β) a).1 ha y).1 (hsub y hyz) with ⟨t, ht, hty⟩
        exact ⟨t, ZFSet.mem_sep.2 ⟨ht, y, hyz, hty⟩, hty⟩
      · rintro ⟨t, ht, hty⟩
        rcases (ZFSet.mem_sep.1 ht).2 with ⟨y', hy'z, hty'⟩
        rwa [zfMatch_unique_right h hty hty']
    · rintro ⟨u, hu, huz⟩ y hyz
      have hule : u.rank ≤ β :=
        Order.lt_succ_iff.1 (by rw [Order.succ_eq_add_one]; exact (mem_zfV _ u).1 hu)
      rcases ((zfMatch_iff s u z).1 huz y).1 hyz with ⟨t, ht, hty⟩
      exact ((zfMatch_iff s (zfV β) a).1 ha y).2
        ⟨t, (mem_zfV β t).2 (lt_of_lt_of_le (ZFSet.rank_lt_of_mem ht) hule), hty⟩
  · intro α hlim ih hα
    have hex : ∀ x : ZFSet.{u}, x.rank < α → ∃ w : W, zfMatch s x w :=
      fun x hx => (ih (x.rank + 1) (hlim.add_one_lt hx) (lt_trans (hlim.add_one_lt hx) hα)).1
        x (ord_lt_add_one x.rank)
    have buildFromSet : ∀ (d : ZFSet.{u}), d.rank < α →
        ∀ (F : {x : ZFSet.{u} // x ∈ d} → {β : Ordinal.{u} // β < α}),
          (∀ β < α, ∃ x : {x : ZFSet.{u} // x ∈ d}, β ≤ (F x).1) →
          ∃ a : W, zfMatch s (zfV α) a := by
      intro d hdr F hcof
      rcases hex d hdr with ⟨dw, hdw⟩
      let R : W → W → Prop := fun x y =>
        ∃ (u : ZFSet.{u}) (hu : u ∈ d), zfMatch s u x ∧ zfMatch s (zfV (F ⟨u, hu⟩).1) y
      rcases fullRepl_apply h hZFC dw R (by
        rintro x y₁ y₂ _ ⟨u₁, hu₁, hx1, hy1⟩ ⟨u₂, hu₂, hx2, hy2⟩
        have hueq : u₁ = u₂ := zfMatch_unique_left s hex
          (le_of_lt (lt_trans (ZFSet.rank_lt_of_mem hu₁) hdr))
          (le_of_lt (lt_trans (ZFSet.rank_lt_of_mem hu₂) hdr)) hx1 hx2
        subst hueq
        exact zfMatch_unique_right h hy1 hy2) with ⟨b, hb⟩
      rcases h.sUnion b with ⟨a, ha⟩
      refine ⟨a, (zfMatch_iff s (zfV α) a).2 fun z => (ha z).trans ?_⟩
      constructor
      · rintro ⟨y, hyb, hzy⟩
        rcases (hb y).1 hyb with ⟨_, _, u, hu, _, hmy⟩
        rcases ((zfMatch_iff s _ y).1 hmy z).1 hzy with ⟨t, ht, htz⟩
        exact ⟨t, (mem_zfV α t).2 (lt_trans ((mem_zfV _ t).1 ht) (F ⟨u, hu⟩).2), htz⟩
      · rintro ⟨t, ht, htz⟩
        have ht1 : t.rank + 1 < α := hlim.add_one_lt ((mem_zfV α t).1 ht)
        rcases hcof (t.rank + 1) ht1 with ⟨⟨u, hu⟩, hle⟩
        let β := (F ⟨u, hu⟩).1
        have hβ : β < α := (F ⟨u, hu⟩).2
        rcases hex u (lt_trans (ZFSet.rank_lt_of_mem hu) hdr) with ⟨xw, hxw⟩
        rcases (ih β hβ (lt_trans hβ hα)).2 with ⟨y, hmy⟩
        have hxd : s xw dw := ((zfMatch_iff s d dw).1 hdw xw).2 ⟨u, hu, hxw⟩
        refine ⟨y, (hb y).2 ⟨xw, hxd, u, hu, hxw, hmy⟩,
          ((zfMatch_iff s (zfV β) y).1 hmy z).2 ?_⟩
        exact ⟨t, (mem_zfV β t).2 (lt_of_lt_of_le (ord_lt_add_one t.rank) hle), htz⟩
    refine ⟨hex, ?_⟩
    rcases lt_trichotomy α Ordinal.omega0 with hltω | rfl | hgtω
    · rcases Ordinal.lt_omega0.1 hltω with ⟨n, rfl⟩
      exact False.elim (nat_not_isSuccLimit n hlim)
    · -- Case `α = ω`: separate standard numerals from `omegaEl h` and apply replacement.
      let R : W → W → Prop := fun x y =>
        ∃ n : ℕ, x = numEl h n ∧ zfMatch s (zfV (n : Ordinal.{u})) y
      rcases fullRepl_apply h hZFC (omegaEl h) R (by
        rintro x y₁ y₂ _ ⟨n₁, hx1, hy1⟩ ⟨n₂, hx2, hy2⟩
        cases numEl_inj h (hx1.symm.trans hx2)
        exact zfMatch_unique_right h hy1 hy2) with ⟨b, hb⟩
      rcases h.sUnion b with ⟨a, ha⟩
      refine ⟨a, (zfMatch_iff s (zfV Ordinal.omega0) a).2 fun z => (ha z).trans ?_⟩
      constructor
      · rintro ⟨y, hyb, hzy⟩
        rcases (hb y).1 hyb with ⟨_, _, n, _, hmy⟩
        rcases ((zfMatch_iff s _ y).1 hmy z).1 hzy with ⟨t, ht, htz⟩
        exact ⟨t, (mem_zfV _ t).2
          (lt_trans ((mem_zfV _ t).1 ht) (Ordinal.natCast_lt_omega0 n)), htz⟩
      · rintro ⟨t, ht, htz⟩
        rcases Ordinal.lt_omega0.1 ((mem_zfV _ t).1 ht) with ⟨n, hn⟩
        have hn1 : ((n + 1 : ℕ) : Ordinal.{u}) < Ordinal.omega0 :=
          Ordinal.natCast_lt_omega0 (n + 1)
        rcases (ih _ hn1 (lt_trans hn1 hα)).2 with ⟨y, hmy⟩
        refine ⟨y, (hb y).2 ⟨numEl h (n + 1), numEl_mem_omega h (n + 1), n + 1, rfl, hmy⟩,
          ((zfMatch_iff s _ y).1 hmy z).2 ?_⟩
        refine ⟨t, (mem_zfV _ t).2 ?_, htz⟩
        rw [hn, Nat.cast_succ]
        exact ord_lt_add_one _
    · -- Case `α > ω`: use minimality of the strongly inaccessible cardinal `κ`.
      let μ : Cardinal.{u} := α.card
      have hμlt : μ < κ := Cardinal.lt_ord.1 hα
      rcases lt_or_eq_of_le (Cardinal.ord_card_le α) with hord | hord
      · have hcard : Cardinal.mk μ.ord.ToType = Cardinal.mk α.ToType := by
          rw [Cardinal.mk_toType, Cardinal.card_ord, Cardinal.mk_toType]
        let e : {x : ZFSet.{u} // x ∈ zfOrd μ.ord} ≃ α.ToType :=
          (zfOrdEquiv μ.ord).symm.trans (Classical.choice (Cardinal.eq.1 hcard))
        refine buildFromSet (zfOrd μ.ord) (by rwa [rank_zfOrd])
          (fun x => ⟨Ordinal.typein (· < · : α.ToType → α.ToType → Prop) (e x),
            Ordinal.typein_lt_self _⟩) fun β hβ => ?_
        have hβ' : β < Ordinal.type (· < · : α.ToType → α.ToType → Prop) := by
          rwa [Ordinal.type_toType]
        rcases Ordinal.typein_surj (· < · : α.ToType → α.ToType → Prop) hβ' with ⟨j, rfl⟩
        exact ⟨e.symm j, by simp⟩
      · have hμ_aleph : Cardinal.aleph0 < μ := by
          rw [← Ordinal.card_omega0, ← Cardinal.lt_ord, hord]
          exact hgtω
        by_cases hreg : μ.IsRegular
        · have hnsl : ¬ μ.IsStrongLimit := fun hsl =>
            not_lt_of_ge (hκ.2 μ ⟨hμ_aleph, hreg.2, hsl.isStrongPrelimit⟩) hμlt
          have hne0 : μ ≠ 0 := ne_of_gt (lt_trans Cardinal.aleph0_pos hμ_aleph)
          have hex_c : ∃ c < μ, μ ≤ 2 ^ c := by
            by_contra hall
            refine hnsl ⟨hne0, fun c hc => ?_⟩
            by_contra hge
            exact hall ⟨c, hc, le_of_not_gt hge⟩
          rcases hex_c with ⟨c, hc, hle⟩
          have hc_lt : c.ord < α := by
            rw [← hord, Cardinal.lt_ord, Cardinal.card_ord]
            exact hc
          let d : ZFSet.{u} := (zfOrd c.ord).powerset
          have hdr : d.rank < α := by
            rw [ZFSet.rank_powerset, rank_zfOrd, Order.succ_eq_add_one]
            exact hlim.add_one_lt hc_lt
          have hcle : Cardinal.mk α.ToType ≤ Cardinal.mk (Set c.ord.ToType) := by
            rw [Cardinal.mk_toType, Cardinal.mk_set, Cardinal.mk_toType, Cardinal.card_ord]
            exact hle
          have _ : Nonempty α.ToType := by
            rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_toType]
            exact hne0
          rcases exists_surj_of_card_le hcle with ⟨H₀, hH₀⟩
          let H : {x : ZFSet.{u} // x ∈ d} → α.ToType := fun x => H₀ ((zfOrdPowEquiv c.ord).symm x)
          have hH : Function.Surjective H := hH₀.comp (zfOrdPowEquiv c.ord).symm.surjective
          refine buildFromSet d hdr
            (fun x => ⟨Ordinal.typein (· < · : α.ToType → α.ToType → Prop) (H x),
              Ordinal.typein_lt_self _⟩) fun β hβ => ?_
          have hβ' : β < Ordinal.type (· < · : α.ToType → α.ToType → Prop) := by
            rwa [Ordinal.type_toType]
          rcases Ordinal.typein_surj (· < · : α.ToType → α.ToType → Prop) hβ' with ⟨j, rfl⟩
          rcases hH j with ⟨x, rfl⟩
          exact ⟨x, le_refl _⟩
        · have hcof_lt : α.cof < μ := by
            rw [← hord]
            rw [Cardinal.isRegular_iff] at hreg
            exact lt_of_not_ge fun hge => hreg ⟨le_of_lt hμ_aleph, hge⟩
          let c : Cardinal.{u} := α.cof
          have hc_lt : c.ord < α := by
            rw [← hord, Cardinal.lt_ord, Cardinal.card_ord]
            exact hcof_lt
          rcases Order.exists_cof_eq α.ToType with ⟨S, hScof, hScard⟩
          have hSeq : Cardinal.mk c.ord.ToType = Cardinal.mk S := by
            rw [Cardinal.mk_toType, Cardinal.card_ord, hScard]
            exact (Ordinal.cof_toType α).symm
          let e : {x : ZFSet.{u} // x ∈ zfOrd c.ord} ≃ S :=
            (zfOrdEquiv c.ord).symm.trans (Classical.choice (Cardinal.eq.1 hSeq))
          refine buildFromSet (zfOrd c.ord) (by rwa [rank_zfOrd])
            (fun x => ⟨Ordinal.typein (· < · : α.ToType → α.ToType → Prop) (e x).1,
              Ordinal.typein_lt_self _⟩) fun β hβ => ?_
          have hβ' : β < Ordinal.type (· < · : α.ToType → α.ToType → Prop) := by
            rwa [Ordinal.type_toType]
          rcases Ordinal.typein_surj (· < · : α.ToType → α.ToType → Prop) hβ' with ⟨j, rfl⟩
          rcases hScof j with ⟨j', hj'S, hjj'⟩
          refine ⟨e.symm ⟨j', hj'S⟩, ?_⟩
          simp only [Equiv.apply_symm_apply]
          rcases eq_or_lt_of_le hjj' with rfl | hlt
          · exact le_refl _
          · exact le_of_lt
              ((Ordinal.typein (· < · : α.ToType → α.ToType → Prop)).map_rel_iff.2 hlt)

/-- Second-order categoricity: any model of `baseTheory` and `forall X, wilkieScheme(X)` is
`{in}`-isomorphic to `(V_kappa; in)`. -/
private lemma vk_relIso_of_models2 {κ : Cardinal.{u}} (hκ : IsLeastStronglyInaccessible κ)
    {W : Type (u + 1)} {s : W → W → Prop} (h : BaseModel s)
    (hW : Models2ForallSet s wilkieScheme) :
    ∃ e : VonNeumannStage κ.ord ≃ W,
      ∀ x y : VonNeumannStage κ.ord, VonNeumannMem κ.ord x y ↔ s (e x) (e y) := by
  have hZFC := zfc2_of_models2_wilkieScheme h hW
  rcases hκ.1 with ⟨hAleph, hReg, hSL⟩
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord (le_of_lt hAleph)
  have hex : ∀ x : ZFSet.{u}, x.rank < κ.ord → ∃ w : W, zfMatch s x w :=
    fun x hx => (zfMatch_stage_exists hκ h hZFC (x.rank + 1) (hlim.add_one_lt hx)).1
      x (ord_lt_add_one x.rank)
  let f : VonNeumannStage κ.ord → W := fun x => Classical.choose (hex x.1 x.2)
  have hf : ∀ x : VonNeumannStage κ.ord, zfMatch s x.1 (f x) :=
    fun x => Classical.choose_spec (hex x.1 x.2)
  have hmem : ∀ x y : VonNeumannStage κ.ord, s (f x) (f y) ↔ x.1 ∈ y.1 :=
    fun x y => zfMatch_mem_iff s hex (le_of_lt x.2) (le_of_lt y.2) (hf x) (hf y)
  have hinj : Function.Injective f := fun x y hxy =>
    Subtype.ext (zfMatch_unique_left s hex (le_of_lt x.2) (le_of_lt y.2)
      (hf x) (hxy ▸ hf y))
  have hdown : ∀ (x : VonNeumannStage κ.ord) (y : W), s y (f x) →
      ∃ u : VonNeumannStage κ.ord, u.1 ∈ x.1 ∧ y = f u := by
    intro x y hy
    rcases ((zfMatch_iff s x.1 (f x)).1 (hf x) y).1 hy with ⟨u, hu, huy⟩
    let uv : VonNeumannStage κ.ord := ⟨u, lt_trans (ZFSet.rank_lt_of_mem hu) x.2⟩
    exact ⟨uv, hu, zfMatch_unique_right h huy (hf uv)⟩
  have hsurj : Function.Surjective f := by
    intro w_any
    by_contra hnot
    rcases (hZFC {w | ¬ ∃ x : VonNeumannStage κ.ord, f x = w}).1
      ⟨w_any, hnot⟩ with ⟨w₀, hw₀, hmin⟩
    have hw₀_sub : ∀ y : W, s y w₀ → ∃ x : VonNeumannStage κ.ord, f x = y := by
      intro y hy
      by_contra hny
      exact hmin y hny hy
    have hunb : ∀ α < κ.ord, ∃ x : VonNeumannStage κ.ord, s (f x) w₀ ∧ α ≤ x.1.rank := by
      intro α hα
      by_contra hbd
      let z : ZFSet.{u} := (zfV α).sep (fun u => ∃ hu : u.rank < κ.ord, s (f ⟨u, hu⟩) w₀)
      have hzr : z.rank < κ.ord :=
        lt_of_le_of_lt (rank_le_of_forall_mem fun u hu =>
          (mem_zfV α u).1 (ZFSet.mem_sep.1 hu).1) hα
      let zv : VonNeumannStage κ.ord := ⟨z, hzr⟩
      refine hw₀ ⟨zv, h.ext (f zv) w₀ fun y => ?_⟩
      constructor
      · intro hy
        rcases hdown zv y hy with ⟨u, hu, rfl⟩
        change u.1 ∈ z at hu
        rcases (ZFSet.mem_sep.1 hu).2 with ⟨_, hfu⟩
        exact hfu
      · intro hy
        rcases hw₀_sub y hy with ⟨x, rfl⟩
        have hlt : x.1.rank < α := by
          by_contra hge
          exact hbd ⟨x, hy, le_of_not_gt hge⟩
        exact (hmem x zv).2 (show x.1 ∈ z from ZFSet.mem_sep.2 ⟨(mem_zfV α x.1).2 hlt, x.2, hy⟩)
    let fOrd : ∀ β < κ.ord, W := fun β hβ => f ⟨zfOrd β, by rwa [rank_zfOrd]⟩
    let R : W → W → Prop := fun xw yw =>
      ∃ x : VonNeumannStage κ.ord, f x = xw ∧ yw = fOrd (x.1.rank + 1) (hlim.add_one_lt x.2)
    rcases fullRepl_apply h hZFC w₀ R (by
      rintro _ _ _ _ ⟨x₁, hx1, rfl⟩ ⟨x₂, hx2, rfl⟩
      cases hinj (hx1.trans hx2.symm)
      rfl) with ⟨b, hb⟩
    rcases h.sUnion b with ⟨δ, hδ⟩
    have hmem_δ : ∀ z : W, s z δ ↔ ∃ (β : Ordinal.{u}) (hβ : β < κ.ord), z = fOrd β hβ := by
      intro z
      rw [hδ]
      constructor
      · rintro ⟨yw, hyb, hzy⟩
        rcases (hb yw).1 hyb with ⟨_, _, x, _, rfl⟩
        rcases hdown _ z hzy with ⟨u, hu, rfl⟩
        rcases (mem_zfOrd _ u.1).1 hu with ⟨β, hβ, hueq⟩
        exact ⟨β, lt_trans hβ (hlim.add_one_lt x.2), congrArg f (Subtype.ext hueq)⟩
      · rintro ⟨β, hβ, rfl⟩
        rcases hunb β hβ with ⟨x, hxw, hle⟩
        have hβ1 : β < x.1.rank + 1 := lt_of_le_of_lt hle (ord_lt_add_one _)
        let yw := fOrd (x.1.rank + 1) (hlim.add_one_lt x.2)
        refine ⟨yw, (hb yw).2 ⟨f x, hxw, x, rfl, rfl⟩,
          (hmem _ _).2 (zfOrd_mem_iff.2 hβ1)⟩
    have hOrd_lt : ∀ {α β : Ordinal.{u}} (hα : α < κ.ord) (hβ : β < κ.ord),
        s (fOrd α hα) (fOrd β hβ) ↔ α < β :=
      fun _ _ => (hmem _ _).trans zfOrd_mem_iff
    have hOrd_inj : ∀ {α β : Ordinal.{u}} (hα : α < κ.ord) (hβ : β < κ.ord),
        fOrd α hα = fOrd β hβ → α = β :=
      fun _ _ heq => zfOrd_inj (congrArg Subtype.val (hinj heq))
    refine h.noInacc ⟨δ, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx y hy
        rcases (hmem_δ x).1 hx with ⟨β, hβ, rfl⟩
        rcases hdown _ y hy with ⟨u, hu, rfl⟩
        rcases (mem_zfOrd β u.1).1 hu with ⟨γ, hγ, hueq⟩
        exact (hmem_δ _).2 ⟨γ, lt_trans hγ hβ, congrArg f (Subtype.ext hueq)⟩
      · intro x hx hxx
        rcases (hmem_δ x).1 hx with ⟨β, hβ, rfl⟩
        exact lt_irrefl β ((hOrd_lt hβ hβ).1 hxx)
      · intro x y z hx hy hz hxy hyz
        rcases (hmem_δ x).1 hx with ⟨a, ha, rfl⟩
        rcases (hmem_δ y).1 hy with ⟨b, hb, rfl⟩
        rcases (hmem_δ z).1 hz with ⟨c, hc, rfl⟩
        exact (hOrd_lt ha hc).2 (lt_trans ((hOrd_lt ha hb).1 hxy) ((hOrd_lt hb hc).1 hyz))
      · intro x y hx hy
        rcases (hmem_δ x).1 hx with ⟨a, ha, rfl⟩
        rcases (hmem_δ y).1 hy with ⟨b, hb, rfl⟩
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact Or.inl ((hOrd_lt ha hb).2 hlt)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ((hOrd_lt hb ha).2 hgt))
    · have hω : Ordinal.omega0 < κ.ord := by
        rw [Cardinal.lt_ord, Ordinal.card_omega0]
        exact hAleph
      refine ⟨fOrd Ordinal.omega0 hω, (hmem_δ _).2 ⟨Ordinal.omega0, hω, rfl⟩, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx y hy
          rcases hdown _ x hx with ⟨u, hu, rfl⟩
          rcases hdown _ y hy with ⟨t, ht, rfl⟩
          exact (hmem _ _).2 ((isOrd_zfOrd Ordinal.omega0).1 u.1 hu t.1 ht)
        · intro x hx hxx
          rcases hdown _ x hx with ⟨u, _, rfl⟩
          exact lt_irrefl u.1.rank (ZFSet.rank_lt_of_mem ((hmem u u).1 hxx))
        · intro x y z hx hy hz hxy hyz
          rcases hdown _ x hx with ⟨a, ha, rfl⟩
          rcases hdown _ y hy with ⟨b, hb, rfl⟩
          rcases hdown _ z hz with ⟨c, hc, rfl⟩
          exact (hmem a c).2 ((isOrd_zfOrd Ordinal.omega0).2.2.1 a.1 b.1 c.1 ha hb hc
            ((hmem a b).1 hxy) ((hmem b c).1 hyz))
        · intro x y hx hy
          rcases hdown _ x hx with ⟨a, ha, rfl⟩
          rcases hdown _ y hy with ⟨b, hb, rfl⟩
          rcases (isOrd_zfOrd Ordinal.omega0).2.2.2 a.1 b.1 ha hb with h1 | h1 | h1
          · exact Or.inl ((hmem a b).2 h1)
          · exact Or.inr (Or.inl (congrArg f (Subtype.ext h1)))
          · exact Or.inr (Or.inr ((hmem b a).2 h1))
      · have h0 : (0 : Ordinal.{u}) < κ.ord := lt_trans Ordinal.omega0_pos hω
        refine ⟨fOrd 0 h0, (hOrd_lt h0 hω).2 Ordinal.omega0_pos, fun z hz => ?_⟩
        rcases hdown _ z hz with ⟨u, hu, _⟩
        change u.1 ∈ zfOrd 0 at hu
        rw [zfOrd_zero] at hu
        exact ZFSet.notMem_empty u.1 hu
      · intro x hx
        rcases hdown _ x hx with ⟨u, hu, rfl⟩
        rcases (mem_zfOrd Ordinal.omega0 u.1).1 hu with ⟨β, hβ, hueq⟩
        have hβ1 : β + 1 < Ordinal.omega0 := Ordinal.isSuccLimit_omega0.add_one_lt hβ
        have hβk : β < κ.ord := lt_trans hβ hω
        have hβ1k : β + 1 < κ.ord := lt_trans hβ1 hω
        have hfeq : f u = fOrd β hβk := congrArg f (Subtype.ext hueq)
        rw [hfeq]
        refine ⟨fOrd (β + 1) hβ1k, (hOrd_lt hβ1k hω).2 hβ1, fun z => ?_⟩
        constructor
        · intro hz
          rcases hdown _ z hz with ⟨t, ht, rfl⟩
          rcases (zfOrd_add_one β t.1).1 ht with ht | hteq
          · exact Or.inl ((hmem _ _).2 ht)
          · exact Or.inr (congrArg f (Subtype.ext hteq))
        · rintro (hz | rfl)
          · rcases hdown _ z hz with ⟨t, ht, rfl⟩
            exact (hmem _ _).2 ((zfOrd_add_one β t.1).2 (Or.inl ht))
          · exact (hmem _ _).2 ((zfOrd_add_one β _).2 (Or.inr rfl))
    · intro aw g haw hgf
      rcases (hmem_δ aw).1 haw with ⟨α, hα, rfl⟩
      have hstep : ∀ i : α.ToType, ∃ (η : Ordinal.{u}) (hη : η < κ.ord),
          s (kpair h (fOrd (Ordinal.typein (· < · : α.ToType → α.ToType → Prop) i)
            (lt_trans (Ordinal.typein_lt_self i) hα)) (fOrd η hη)) g := by
        intro i
        let ξ := Ordinal.typein (· < · : α.ToType → α.ToType → Prop) i
        have hξ : ξ < α := Ordinal.typein_lt_self i
        rcases hgf (fOrd ξ (lt_trans hξ hα)) ((hOrd_lt (lt_trans hξ hα) hα).2 hξ) with
          ⟨yw, hyδ, hmg, _⟩
        rcases (hmem_δ yw).1 hyδ with ⟨η, hη, rfl⟩
        exact ⟨η, hη, (memKPair_iff h _ _ g).1 hmg⟩
      let ηFn : α.ToType → Ordinal.{u} := fun i => Classical.choose (hstep i)
      have hη_lt : ∀ i : α.ToType, ηFn i < κ.ord :=
        fun i => (Classical.choose_spec (hstep i)).1
      have hcard_lt : Cardinal.mk α.ToType < κ.ord.cof := by
        rw [Cardinal.mk_toType]
        exact lt_of_lt_of_le (Cardinal.lt_ord.1 hα) hReg
      have hsup : ⨆ i : α.ToType, ηFn i < κ.ord :=
        Ordinal.iSup_lt_of_lt_cof hcard_lt hη_lt
      let β : Ordinal.{u} := (⨆ i : α.ToType, ηFn i) + 1
      have hβ : β < κ.ord := hlim.add_one_lt hsup
      refine ⟨fOrd β hβ, (hmem_δ _).2 ⟨β, hβ, rfl⟩, fun xw yw hxa hmg => ?_⟩
      rcases hdown _ xw hxa with ⟨u, hu, rfl⟩
      rcases (zfOrdEquiv α).surjective ⟨u.1, hu⟩ with ⟨i, hi⟩
      let ξ := Ordinal.typein (· < · : α.ToType → α.ToType → Prop) i
      have hξk : ξ < κ.ord := lt_trans (Ordinal.typein_lt_self i) hα
      have hux : f u = fOrd ξ hξk := congrArg f (Subtype.ext (congrArg Subtype.val hi).symm)
      rw [hux] at hmg hxa
      rcases hgf (fOrd ξ hξk) hxa with ⟨y₀, _, _, hunq⟩
      have h1 := hunq yw hmg
      have h2 := hunq (fOrd (ηFn i) (hη_lt i))
        ((memKPair_iff h _ _ g).2 (Classical.choose_spec (hstep i)).2)
      rw [h1.trans h2.symm]
      have hle : ηFn i ≤ ⨆ j : α.ToType, ηFn j := Ordinal.le_iSup ηFn i
      exact (hOrd_lt (hη_lt i) hβ).2 (lt_of_le_of_lt hle (ord_lt_add_one _))
    · rintro aw pw haw hpPow ⟨g, hgU, hgS⟩
      rcases (hmem_δ aw).1 haw with ⟨α, hα, rfl⟩
      let pz : ZFSet.{u} := (zfOrd α).powerset
      have hpz : pz.rank < κ.ord := by
        rw [ZFSet.rank_powerset, rank_zfOrd, Order.succ_eq_add_one]
        exact hlim.add_one_lt hα
      let pv : VonNeumannStage κ.ord := ⟨pz, hpz⟩
      have hpeq : pw = f pv := by
        refine h.ext pw (f pv) fun z => (hpPow z).trans ?_
        constructor
        · intro hsub
          let u : ZFSet.{u} := (zfOrd α).sep (fun t =>
            ∃ ht : t.rank < κ.ord, s (f ⟨t, ht⟩) z)
          have hur : u.rank < κ.ord :=
            lt_of_le_of_lt (rank_le_of_forall_mem fun t ht =>
              by simpa [rank_zfOrd] using ZFSet.rank_lt_of_mem (ZFSet.mem_sep.1 ht).1) hα
          let uv : VonNeumannStage κ.ord := ⟨u, hur⟩
          have hzeq : z = f uv := by
            refine h.ext z (f uv) fun y => ?_
            constructor
            · intro hyz
              rcases hdown _ y (hsub y hyz) with ⟨t, ht, rfl⟩
              exact (hmem t uv).2 (show t.1 ∈ u from ZFSet.mem_sep.2 ⟨ht, t.2, hyz⟩)
            · intro hyu
              rcases hdown uv y hyu with ⟨t, ht, rfl⟩
              change t.1 ∈ u at ht
              rcases (ZFSet.mem_sep.1 ht).2 with ⟨_, htz⟩
              exact htz
          rw [hzeq]
          exact (hmem uv pv).2 (ZFSet.mem_powerset.2 fun _ ht =>
            (ZFSet.mem_sep.1 (show _ ∈ u from ht)).1)
        · intro hzp y hyz
          rcases hdown pv z hzp with ⟨u, hu, rfl⟩
          rcases hdown u y hyz with ⟨t, ht, rfl⟩
          exact (hmem t _).2 (ZFSet.mem_powerset.1 hu ht)
      subst hpeq
      let pickSub : κ.ord.ToType → {x : ZFSet.{u} // x ∈ pz} := fun j =>
        let η := Ordinal.typein (· < · : κ.ord.ToType → κ.ord.ToType → Prop) j
        have hη : η < κ.ord := Ordinal.typein_lt_self j
        have hex_x : ∃ x : {x : ZFSet.{u} // x ∈ pz},
            MemKPairP s (f ⟨x.1, lt_trans (ZFSet.rank_lt_of_mem x.2) hpz⟩) (fOrd η hη) g := by
          rcases hgS (fOrd η hη) ((hmem_δ _).2 ⟨η, hη, rfl⟩) with ⟨xw, hxp, hmg⟩
          rcases hdown pv xw hxp with ⟨u, hu, rfl⟩
          exact ⟨⟨u.1, hu⟩, hmg⟩
        Classical.choose hex_x
      have hpick_inj : Function.Injective pickSub := by
        intro j₁ j₂ heq
        let η₁ := Ordinal.typein (· < · : κ.ord.ToType → κ.ord.ToType → Prop) j₁
        let η₂ := Ordinal.typein (· < · : κ.ord.ToType → κ.ord.ToType → Prop) j₂
        have hη₁ : η₁ < κ.ord := Ordinal.typein_lt_self j₁
        have hη₂ : η₂ < κ.ord := Ordinal.typein_lt_self j₂
        let x := pickSub j₁
        have hx1 : MemKPairP s (f ⟨x.1, lt_trans (ZFSet.rank_lt_of_mem x.2) hpz⟩)
            (fOrd η₁ hη₁) g := by
          have hex_x : ∃ x' : {x : ZFSet.{u} // x ∈ pz},
              MemKPairP s (f ⟨x'.1, lt_trans (ZFSet.rank_lt_of_mem x'.2) hpz⟩)
                (fOrd η₁ hη₁) g := by
            rcases hgS (fOrd η₁ hη₁) ((hmem_δ _).2 ⟨η₁, hη₁, rfl⟩) with ⟨xw, hxp, hmg⟩
            rcases hdown pv xw hxp with ⟨u, hu, rfl⟩
            exact ⟨⟨u.1, hu⟩, hmg⟩
          exact Classical.choose_spec hex_x
        have hx2 : MemKPairP s (f ⟨x.1, lt_trans (ZFSet.rank_lt_of_mem x.2) hpz⟩)
            (fOrd η₂ hη₂) g := by
          have hex_x : ∃ x' : {x : ZFSet.{u} // x ∈ pz},
              MemKPairP s (f ⟨x'.1, lt_trans (ZFSet.rank_lt_of_mem x'.2) hpz⟩)
                (fOrd η₂ hη₂) g := by
            rcases hgS (fOrd η₂ hη₂) ((hmem_δ _).2 ⟨η₂, hη₂, rfl⟩) with ⟨xw, hxp, hmg⟩
            rcases hdown pv xw hxp with ⟨u, hu, rfl⟩
            exact ⟨⟨u.1, hu⟩, hmg⟩
          have hs2 := Classical.choose_spec hex_x
          have hceq : Classical.choose hex_x = x := heq.symm
          rwa [hceq] at hs2
        have hxp : s (f ⟨x.1, lt_trans (ZFSet.rank_lt_of_mem x.2) hpz⟩) (f pv) :=
          (hmem _ pv).2 x.2
        have hfeq : fOrd η₁ hη₁ = fOrd η₂ hη₂ := hgU _ _ _ hxp hx1 hx2
        exact (Ordinal.typein (· < · : κ.ord.ToType → κ.ord.ToType → Prop)).injective
          (hOrd_inj hη₁ hη₂ hfeq)
      have hcard_le : κ ≤ 2 ^ α.card := by
        have hinj' : Function.Injective (fun j => (zfOrdPowEquiv α).symm (pickSub j)) :=
          (zfOrdPowEquiv α).symm.injective.comp hpick_inj
        have h1 : Cardinal.mk κ.ord.ToType ≤ Cardinal.mk (Set α.ToType) :=
          Cardinal.mk_le_of_injective hinj'
        rwa [Cardinal.mk_toType, Cardinal.card_ord, Cardinal.mk_set, Cardinal.mk_toType] at h1
      exact not_lt_of_ge hcard_le (hSL (Cardinal.lt_ord.1 hα))
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun x y => (hmem x y).symm⟩

/-- Each cumulative-hierarchy stage below a strongly inaccessible cardinal `kappa` has a
surjection from a `Type u` index type of cardinality strictly less than `kappa`. -/
private lemma vk_stage_small {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    ∀ α : Ordinal.{u}, α < κ.ord →
      ∃ (ι : Type u) (g : ι → ZFSet.{u}),
        Cardinal.mk ι < κ ∧ ∀ x : ZFSet.{u}, x.rank < α → ∃ i : ι, g i = x :=
  WellFounded.fix (IsWellFounded.wf (r := (· < ·))) fun α ih hα => by
    have step : ∀ j : α.ToType,
        ∃ (ι : Type u) (g : ι → ZFSet.{u}), Cardinal.mk ι < κ ∧
          ∀ y : ZFSet.{u},
            y.rank < Ordinal.typein (· < · : α.ToType → α.ToType → Prop) j →
            ∃ t : ι, g t = y :=
      fun j => ih _ (Ordinal.typein_lt_self j) (lt_trans (Ordinal.typein_lt_self j) hα)
    let ιF : α.ToType → Type u := fun j => Classical.choose (step j)
    let gF : ∀ j : α.ToType, ιF j → ZFSet.{u} :=
      fun j => Classical.choose (Classical.choose_spec (step j))
    have hcardF : ∀ j : α.ToType, Cardinal.mk (Set (ιF j)) < κ := fun j => by
      rw [Cardinal.mk_set]
      exact hκ.isStrongPrelimit (Classical.choose_spec (Classical.choose_spec (step j))).1
    have hsurjF : ∀ (j : α.ToType) (y : ZFSet.{u}),
        y.rank < Ordinal.typein (· < · : α.ToType → α.ToType → Prop) j →
        ∃ t : ιF j, gF j t = y :=
      fun j => (Classical.choose_spec (Classical.choose_spec (step j))).2
    let ι : Type u := Sigma fun j : α.ToType => Set (ιF j)
    let g : ι → ZFSet.{u} := fun p =>
      ZFSet.range fun t : {t : ιF p.1 // t ∈ p.2} => gF p.1 t.1
    have hα_cof : Cardinal.mk α.ToType < κ.ord.cof := by
      rw [Cardinal.mk_toType]
      exact lt_of_lt_of_le (Cardinal.lt_ord.1 hα) hκ.le_cof_ord
    let γ : Ordinal.{u} := ⨆ j : α.ToType, (Cardinal.mk (Set (ιF j))).ord
    have hγ : γ < κ.ord :=
      Ordinal.iSup_lt_of_lt_cof hα_cof fun j => Cardinal.ord_lt_ord.2 (hcardF j)
    have hemb : ∀ j : α.ToType, Nonempty (Set (ιF j) ↪ γ.ToType) := fun j => by
      refine (Cardinal.le_def _ _).1 ?_
      rw [Cardinal.mk_toType, ← Cardinal.card_ord (Cardinal.mk (Set (ιF j)))]
      exact Ordinal.card_le_card
        (Ordinal.le_iSup (fun j' : α.ToType => (Cardinal.mk (Set (ιF j'))).ord) j)
    have hinj : Function.Injective
        (fun p : ι => (p.1, Classical.choice (hemb p.1) p.2)) := by
      intro p₁ p₂ heq
      rcases p₁ with ⟨j₁, s₁⟩
      rcases p₂ with ⟨j₂, s₂⟩
      have hj : j₁ = j₂ := congrArg Prod.fst heq
      subst hj
      have hs : s₁ = s₂ := (Classical.choice (hemb j₁)).injective (congrArg Prod.snd heq)
      rw [hs]
    have hι_lt : Cardinal.mk ι < κ := by
      have hle1 : Cardinal.mk ι ≤ α.card * γ.card := by
        have h0 : Cardinal.mk ι ≤ Cardinal.mk (α.ToType × γ.ToType) :=
          Cardinal.mk_le_of_injective hinj
        rwa [Cardinal.mk_prod, Cardinal.mk_toType, Cardinal.mk_toType,
          Cardinal.lift_id, Cardinal.lift_id] at h0
      let m : Cardinal.{u} := max (max α.card γ.card) Cardinal.aleph0
      have hm_lt : m < κ :=
        max_lt (max_lt (Cardinal.lt_ord.1 hα) (Cardinal.lt_ord.1 hγ)) hκ.aleph0_lt
      have hm_le : α.card * γ.card ≤ m := by
        have ha_m : α.card ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
        have hγ_m : γ.card ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
        have hmul : m * m = m := Cardinal.mul_eq_self (le_max_right _ _)
        exact le_trans (mul_le_mul' ha_m hγ_m) (le_of_eq hmul)
      exact lt_of_le_of_lt (le_trans hle1 hm_le) hm_lt
    refine ⟨ι, g, hι_lt, fun x hx => ?_⟩
    have hx' : x.rank < Ordinal.type (· < · : α.ToType → α.ToType → Prop) := by
      rwa [Ordinal.type_toType]
    rcases Ordinal.typein_surj (· < · : α.ToType → α.ToType → Prop) hx' with ⟨j, hj⟩
    refine ⟨⟨j, {t : ιF j | gF j t ∈ x}⟩, ?_⟩
    ext y
    change y ∈ ZFSet.range _ ↔ y ∈ x
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨⟨t, ht⟩, rfl⟩
      exact ht
    · intro hy
      have hyr : y.rank < Ordinal.typein (· < · : α.ToType → α.ToType → Prop) j := by
        rw [hj]
        exact ZFSet.rank_lt_of_mem hy
      rcases hsurjF j y hyr with ⟨t, rfl⟩
      exact ⟨⟨t, hy⟩, rfl⟩

/-- For every strongly inaccessible cardinal `kappa`, `(V_kappa; in)` satisfies
`forall X, wilkieScheme(X)` under `|=_2` by standardness of `omega` together with
well-foundedness, separation, and replacement on `V_kappa`. -/
private lemma vk_models2_wilkieScheme {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    Models2ForallSet (VonNeumannMem κ.ord) wilkieScheme := by
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord (le_of_lt hκ.aleph0_lt)
  have hω : Ordinal.omega0 < κ.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_omega0]
    exact hκ.aleph0_lt
  have hpos : (0 : Ordinal.{u}) < κ.ord := lt_trans Ordinal.omega0_pos hω
  intro X ρ
  refine (wilkieScheme_eval (VonNeumannMem κ.ord) X ρ).2 ⟨?_, ?_⟩
  · intro w hw _ ⟨hbase, hstep⟩ k hkw
    have hw' : w.1 = zfOrd Ordinal.omega0 := (isOmegaCore_vk_iff hω w).1 hw
    have hkm : k.1 ∈ zfOrd Ordinal.omega0 := by
      change k.1 ∈ w.1 at hkw
      rwa [hw'] at hkw
    rcases (mem_zfOrd Ordinal.omega0 k.1).1 hkm with ⟨β, hβ, hkeq⟩
    rcases Ordinal.lt_omega0.1 hβ with ⟨m, rfl⟩
    have hind : ∀ (n : ℕ) (u : VonNeumannStage κ.ord),
        u.1 = zfOrd (n : Ordinal.{u}) → InSlice0 (VonNeumannMem κ.ord) X u := by
      intro n
      induction n with
      | zero =>
        intro u hu
        rw [Nat.cast_zero, zfOrd_zero] at hu
        exact hbase u ((isEmpty_vk_iff u).2 hu)
      | succ n ih =>
        intro u hu
        have hnr : (zfOrd (n : Ordinal.{u})).rank < κ.ord := by
          rw [rank_zfOrd]
          exact lt_trans (Ordinal.natCast_lt_omega0 n) hω
        let nv : VonNeumannStage κ.ord := ⟨zfOrd n, hnr⟩
        have hnw : VonNeumannMem κ.ord nv w := by
          change zfOrd (n : Ordinal.{u}) ∈ w.1
          rw [hw']
          exact zfOrd_mem_iff.2 (Ordinal.natCast_lt_omega0 n)
        have hsu : IsSuccP (VonNeumannMem κ.ord) u nv :=
          (isSucc_vk_iff u nv).2 fun z => by rw [hu, Nat.cast_succ, zfOrd_add_one]
        exact hstep nv u hnw hsu (ih nv rfl)
    exact hind m k hkeq
  · intro _ _ _
    let Z : Set (VonNeumannStage κ.ord) := {u | InSlice1 (VonNeumannMem κ.ord) X u}
    refine ⟨?_, ?_, ?_⟩
    · intro hne
      have hwf : WellFounded (VonNeumannMem κ.ord) :=
        InvImage.wf (fun x : VonNeumannStage κ.ord => x.1) (IsWellFounded.wf (r := (· ∈ ·)))
      exact ⟨hwf.min Z hne, hwf.min_mem Z hne, fun _ hy => hwf.not_lt_min Z hy⟩
    · intro a
      let bz : ZFSet.{u} := a.1.sep fun z =>
        ∃ hz : z.rank < κ.ord, (⟨z, hz⟩ : VonNeumannStage κ.ord) ∈ Z
      have hbz : bz.rank < κ.ord :=
        lt_of_le_of_lt (rank_le_of_forall_mem fun z hz =>
          ZFSet.rank_lt_of_mem (ZFSet.mem_sep.1 hz).1) a.2
      refine ⟨⟨bz, hbz⟩, fun y => ?_⟩
      change y.1 ∈ bz ↔ y.1 ∈ a.1 ∧ y ∈ Z
      rw [ZFSet.mem_sep]
      exact and_congr_right fun _ => ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨y.2, hy⟩⟩
    · intro a huniq
      rcases vk_stage_small hκ a.1.rank a.2 with ⟨ι, g, hι_lt, hg⟩
      let rel : VonNeumannStage κ.ord → VonNeumannStage κ.ord → Prop := fun x y =>
        VonNeumannMem κ.ord x a ∧
          ∃ p : VonNeumannStage κ.ord, IsKPairP (VonNeumannMem κ.ord) p x y ∧ p ∈ Z
      let dom : ι → Prop := fun i =>
        ∃ (hx : g i ∈ a.1) (y : VonNeumannStage κ.ord),
          rel ⟨g i, lt_trans (ZFSet.rank_lt_of_mem hx) a.2⟩ y
      let F : ι → ZFSet.{u} := fun i =>
        @dite _ (dom i) (Classical.propDecidable _)
          (fun hi => (Classical.choose (Classical.choose_spec hi)).1)
          (fun _ => ∅)
      have hF_rk : ∀ i : ι, (F i).rank < κ.ord := fun i => by
        by_cases hi : dom i
        · have hfeq : F i = (Classical.choose (Classical.choose_spec hi)).1 := dif_pos hi
          rw [hfeq]
          exact (Classical.choose (Classical.choose_spec hi)).2
        · have hfeq : F i = ∅ := dif_neg hi
          rw [hfeq, ZFSet.rank_empty]
          exact hpos
      have hι_cof : Cardinal.mk ι < κ.ord.cof := lt_of_lt_of_le hι_lt hκ.le_cof_ord
      have hsup : (⨆ i : ι, (F i).rank) + 1 < κ.ord :=
        hlim.add_one_lt (Ordinal.iSup_lt_of_lt_cof hι_cof hF_rk)
      let bz : ZFSet.{u} := (ZFSet.range F).sep fun z =>
        ∃ (hz : z.rank < κ.ord) (x : VonNeumannStage κ.ord), rel x ⟨z, hz⟩
      have hbz : bz.rank < κ.ord := by
        refine lt_of_le_of_lt (rank_le_of_forall_mem fun z hz => ?_) hsup
        rcases ZFSet.mem_range.1 (ZFSet.mem_sep.1 hz).1 with ⟨i, rfl⟩
        exact lt_of_le_of_lt (Ordinal.le_iSup (fun j : ι => (F j).rank) i) (ord_lt_add_one _)
      refine ⟨⟨bz, hbz⟩, fun y => ?_⟩
      change y.1 ∈ bz ↔ _
      rw [ZFSet.mem_sep]
      constructor
      · rintro ⟨_, _, x, hxa, p, hkp, hpZ⟩
        exact ⟨x, p, hxa, hkp, hpZ⟩
      · rintro ⟨x, p, hxa, hkp, hpZ⟩
        rcases hg x.1 (ZFSet.rank_lt_of_mem hxa) with ⟨i, hgi⟩
        have hxa' : g i ∈ a.1 := by
          rw [hgi]
          exact hxa
        have hxeq : (⟨g i, lt_trans (ZFSet.rank_lt_of_mem hxa') a.2⟩ :
            VonNeumannStage κ.ord) = x := Subtype.ext hgi
        have hi : dom i := ⟨hxa', y, by rw [hxeq]; exact ⟨hxa, p, hkp, hpZ⟩⟩
        let y₀ : VonNeumannStage κ.ord := Classical.choose (Classical.choose_spec hi)
        have hy₀ : rel x y₀ := by
          have h0 : rel ⟨g i, lt_trans (ZFSet.rank_lt_of_mem (Classical.choose hi)) a.2⟩ y₀ :=
            Classical.choose_spec (Classical.choose_spec hi)
          have hxeq' : (⟨g i, lt_trans (ZFSet.rank_lt_of_mem (Classical.choose hi)) a.2⟩ :
              VonNeumannStage κ.ord) = x := Subtype.ext hgi
          rwa [hxeq'] at h0
        rcases hy₀ with ⟨_, p₀, hkp₀, hp₀Z⟩
        have hyeq : y₀ = y := huniq x y₀ y p₀ p hxa hkp₀ hp₀Z hkp hpZ
        have hFi : F i = y.1 := (dif_pos hi).trans (congrArg Subtype.val hyeq)
        exact ⟨ZFSet.mem_range.2 ⟨i, hFi⟩, y.2, x, hxa, p, hkp, hpZ⟩

/-! ## Section 6: Computable enumerability and Wilkie-capturing of `(V_kappa; in)` -/

private lemma empty_isComputablyEnumerable : IsComputablyEnumerable (∅ : SetTheory) := by
  have h1 : Partrec (fun _ : ℕ => (Part.none : Part Unit)) := Partrec.none
  refine Partrec.of_eq h1 fun c => ?_
  symm
  rw [Part.eq_none_iff']
  rintro ⟨⟨_, hφ, _⟩, _⟩
  exact hφ

private lemma empty_wilkieCaptures {κ : Cardinal.{u}} (hκ : IsLeastStronglyInaccessible κ) :
    WilkieCaptures (VonNeumannMem κ.ord) (∅ : SetTheory) := by
  have hSatEmpty : SatisfiesWilkieConditions (VonNeumannMem κ.ord) (∅ : SetTheory) := by
    refine ⟨fun _ hφ => False.elim hφ, fun _ _ _ _ _ _ => ?_⟩
    exact ⟨∅, fun _ hφ => by simp at hφ, fun _ _ _ _ _ _ hφ => False.elim hφ⟩
  refine ⟨hSatEmpty, fun B hB => ?_⟩
  let ψ : Fin 1 → SchemeTemplate := fun _ => ⟨0, wilkieScheme⟩
  have hVT0 : ModelsTheory (VonNeumannMem κ.ord) (baseTheory : SetTheory) :=
    (baseModel_iff (VonNeumannMem κ.ord)).2 (vk_baseModel hκ)
  have hVψ : ∀ i : Fin 1, Models2ForallSet (VonNeumannMem κ.ord) (ψ i).2 :=
    fun _ => vk_models2_wilkieScheme hκ.1
  have hCat : ∀ (W : Type (u + 1)) [Nonempty W] (s : W → W → Prop),
      ModelsTheory s (baseTheory : SetTheory) →
      (∀ i : Fin 1, Models2ForallSet s (ψ i).2) →
      ∀ φ ∈ SecondOrderTh (VonNeumannMem κ.ord), Models2 s φ := by
    intro W _ s hT hψ
    rcases vk_relIso_of_models2 hκ ((baseModel_iff s).1 hT) (hψ 0) with ⟨e, he⟩
    exact models2_of_relIso e he
  rcases hB.2 baseTheory 1 ψ hVT0 hVψ hCat with ⟨S, hVS, hSB⟩
  let _ : DecidableEq SetSentence := Classical.decEq _
  let U : Finset SetSentence := S ∪ baseTheory
  refine ⟨U, ?_, ?_⟩
  · intro φ hφ
    rcases Finset.mem_union.1 hφ with hS | h0
    · exact hVS φ hS
    · exact hVT0 φ h0
  · intro W hne s hWU
    have hWS : ModelsTheory s (S : SetTheory) :=
      fun φ hφ => hWU φ (Or.inr (Finset.mem_union.2 (Or.inl hφ)))
    have hWT0 : ModelsTheory s (baseTheory : SetTheory) :=
      fun φ hφ => hWU φ (Or.inr (Finset.mem_union.2 (Or.inr hφ)))
    exact @hSB W hne s hWS (fun _ => modelsDef_wilkieScheme hWT0)

end OMA

/-- Main result: for `V = (V_kappa; in)` where `kappa` is the least strongly inaccessible
cardinal, `V` is Wilkie-capturable and admits a computably enumerable Wilkie-capturing
theory. -/
theorem OMA.solution : type_of% @OMA.S_mo_447938.main := by
  intro κ hκ
  have hcap : OMA.S_mo_447938.WilkieCaptures (OMA.S_mo_447938.VonNeumannMem κ.ord)
      (∅ : OMA.S_mo_447938.SetTheory) :=
    OMA.empty_wilkieCaptures hκ
  exact ⟨⟨∅, hcap⟩, ⟨∅, OMA.empty_isComputablyEnumerable, hcap⟩⟩
