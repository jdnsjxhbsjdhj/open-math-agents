import OMAStatements.S_mo_464376
open OMA.S_mo_464376

namespace CF

/-- forcing names over a poset `Q` -/
inductive Name (Q : Type) : Type 1
  | mk (ι : Type) (σ : ι → Name Q) (p : ι → Q) : Name Q

namespace Name
variable {Q : Type}
def I : Name Q → Type
  | mk ι _ _ => ι
def c : (τ : Name Q) → τ.I → Name Q
  | mk _ σ _ => σ
def w : (τ : Name Q) → τ.I → Q
  | mk _ _ p => p
end Name

section general
variable {Q : Type} [PartialOrder Q]

/-- `q` forces `x = y` -/
def FEq : Name Q → Name Q → Q → Prop
  | .mk ι σ p, .mk κ τ r, q =>
    (∀ i : ι, ∀ q' ≤ q, q' ≤ p i → ∃ q'' ≤ q', ∃ j : κ, q'' ≤ r j ∧ FEq (σ i) (τ j) q'') ∧
    (∀ j : κ, ∀ q' ≤ q, q' ≤ r j → ∃ q'' ≤ q', ∃ i : ι, q'' ≤ p i ∧ FEq (σ i) (τ j) q'')

/-- `q` forces `x ∈ τ` -/
def FMem (x τ : Name Q) (q : Q) : Prop :=
  ∀ q' ≤ q, ∃ q'' ≤ q', ∃ j : τ.I, q'' ≤ τ.w j ∧ FEq x (τ.c j) q''

/-- `q` forces `φ` in the class of names `K` -/
def Forces (K : Set (Name Q)) : {n : ℕ} → Formula n → (Fin n → Name Q) → Q → Prop
  | _, .mem i j, ρ, q => FMem (ρ i) (ρ j) q
  | _, .eq i j, ρ, q => FEq (ρ i) (ρ j) q
  | _, .bot, _, _ => False
  | _, .imp φ ψ, ρ, q => ∀ q' ≤ q, Forces K φ ρ q' → Forces K ψ ρ q'
  | _, .all φ, ρ, q => ∀ x ∈ K, Forces K φ (Fin.snoc ρ x) q

def Name.map (g : Q ≃o Q) : Name Q → Name Q
  | .mk ι σ p => .mk ι (fun i => Name.map g (σ i)) (fun i => g (p i))

/-- structural equality of names (equality as sets of pairs) -/
def SEq : Name Q → Name Q → Prop
  | .mk ι σ p, .mk κ τ r =>
    (∀ i : ι, ∃ j : κ, p i = r j ∧ SEq (σ i) (τ j)) ∧
    (∀ j : κ, ∃ i : ι, p i = r j ∧ SEq (σ i) (τ j))

/-- a normal family of supports -/
structure Supp (Q : Type) [PartialOrder Q] where
  H : Finset ℕ → Set (Q ≃o Q)
  refl_mem : ∀ e, OrderIso.refl Q ∈ H e
  symm_mem : ∀ e, ∀ g ∈ H e, g.symm ∈ H e
  trans_mem : ∀ e, ∀ g ∈ H e, ∀ h ∈ H e, g.trans h ∈ H e
  anti : ∀ e e', e ⊆ e' → H e' ⊆ H e
  conj : ∀ g ∈ H ∅, ∀ e, ∃ e', ∀ h ∈ H e', (g.trans h).trans g.symm ∈ H e

/-- hereditarily symmetric names -/
def HS (S : Supp Q) : Name Q → Prop
  | .mk ι σ p => (∃ e, ∀ g ∈ S.H e, SEq (Name.map g (.mk ι σ p)) (.mk ι σ p)) ∧ ∀ i, HS S (σ i)

/-- evaluation, keeping only the children in `N` -/
noncomputable def val (N : Set (Name Q)) (G : Set Q) : Name Q → ZFSet.{0}
  | .mk ι σ p => ZFSet.range (fun i : {i : ι // p i ∈ G ∧ σ i ∈ N} => val N G (σ i.1))

/-- the model given by the symmetric names in `N` -/
def Vof (S : Supp Q) (N : Set (Name Q)) (G : Set Q) : Set ZFSet.{0} :=
  {x | ∃ τ ∈ N, HS S τ ∧ x = val N G τ}

structure Filt (G : Set Q) : Prop where
  ne : G.Nonempty
  up : ∀ p ∈ G, ∀ q, p ≤ q → q ∈ G
  dir : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q

/-- `N` has witnesses for `R` -/
def Sk (N : Set (Name Q)) (R : List (Name Q) → Name Q → Prop) : Prop :=
  ∀ l : List (Name Q), (∀ x ∈ l, x ∈ N) → (∃ y, R l y) → ∃ y ∈ N, R l y

/-- `G` decides `E` with parameters in `N` -/
def Dc (N : Set (Name Q)) (G : Set Q) (E : List (Name Q) → Q → Prop) : Prop :=
  ∀ l : List (Name Q), (∀ x ∈ l, x ∈ N) → ∃ p ∈ G, E l p ∨ ∀ q ≤ p, ¬ E l q

/-- `P` holds for all sufficiently closed `N` and sufficiently generic `G` -/
def Ev (P : Set (Name Q) → Set Q → Prop) : Prop :=
  ∃ (R : Set (List (Name Q) → Name Q → Prop)) (E : Set (List (Name Q) → Q → Prop)),
    R.Countable ∧ E.Countable ∧
    ∀ N G, Filt G → (∀ r ∈ R, Sk N r) → (∀ e ∈ E, Dc N G e) → P N G

variable [OrderTop Q]

/-- canonical name of a ground set -/
def chk : PSet.{0} → Name Q
  | .mk α A => .mk α (fun a => chk (A a)) (fun _ => ⊤)

def upr (σ τ : Name Q) : Name Q := .mk Bool (fun b => cond b σ τ) (fun _ => ⊤)
def pr (σ τ : Name Q) : Name Q := upr (upr σ σ) (upr σ τ)

end general

/-! ### the concrete poset -/

/-- finite functions from `ℕ × ℕ` to `Bool` -/
def Cond : Type := {p : ℕ × ℕ → Option Bool // {x | p x ≠ none}.Finite}

namespace Cond
instance : PartialOrder Cond where
  le p q := ∀ x b, q.1 x = some b → p.1 x = some b
  le_refl p := fun _ _ h => h
  le_trans p q r h1 h2 := fun x b h => h1 x b (h2 x b h)
  le_antisymm p q h1 h2 := by
    apply Subtype.ext; funext x
    cases hq : q.1 x with
    | some b => exact h1 x b hq
    | none =>
      cases hp : p.1 x with
      | some b => rw [h2 x b hp] at hq; exact hq
      | none => rfl

theorem le_def (p q : Cond) : p ≤ q ↔ ∀ x b, q.1 x = some b → p.1 x = some b := Iff.rfl

instance : Nonempty Cond := ⟨⟨fun _ => none, by simp⟩⟩

instance : OrderTop Cond where
  top := ⟨fun _ => none, by simp⟩
  le_top p := fun x b h => by cases h

theorem top_apply (x : ℕ × ℕ) : (⊤ : Cond).1 x = none := rfl

def single (x : ℕ × ℕ) (b : Bool) : Cond :=
  ⟨fun y => if y = x then some b else none, (Set.finite_singleton x).subset (by
    intro y hy; by_contra h; exact hy (if_neg h))⟩

/-- union, the first argument wins -/
def join (p q : Cond) : Cond :=
  ⟨fun x => (p.1 x).orElse (fun _ => q.1 x), (p.2.union q.2).subset (by
    intro x hx
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    apply hx; simp [h.1, h.2])⟩

/-- permute the rows by `π` and flip the bits of column `0` by `s` -/
def autFun (π : Equiv.Perm ℕ) (s : ℕ → Bool) (p : ℕ × ℕ → Option Bool) : ℕ × ℕ → Option Bool
  | (n, 0) => (p (π.symm n, 0)).map (fun b => xor (s n) b)
  | (n, k + 1) => p (π.symm n, k + 1)

theorem autFun_ne (π : Equiv.Perm ℕ) (s : ℕ → Bool) (p : ℕ × ℕ → Option Bool) (x : ℕ × ℕ) :
    autFun π s p x ≠ none ↔ p (π.symm x.1, x.2) ≠ none := by
  obtain ⟨n, k⟩ := x
  cases k <;> simp [autFun]

theorem autFun_fin (π : Equiv.Perm ℕ) (s : ℕ → Bool) (p : Cond) :
    {x | autFun π s p.1 x ≠ none}.Finite := by
  have h := p.2.image (fun x : ℕ × ℕ => (π x.1, x.2))
  refine h.subset ?_
  intro x hx
  exact ⟨(π.symm x.1, x.2), (autFun_ne π s p.1 x).1 hx, by simp⟩

def aut (π : Equiv.Perm ℕ) (s : ℕ → Bool) : Cond ≃o Cond where
  toFun p := ⟨autFun π s p.1, autFun_fin π s p⟩
  invFun p := ⟨autFun π.symm (fun n => s (π n)) p.1, autFun_fin _ _ p⟩
  left_inv p := by
    apply Subtype.ext; funext ⟨n, k⟩
    cases k with
    | zero => simp [autFun, Option.map_map, Function.comp_def]
    | succ k => simp [autFun]
  right_inv p := by
    apply Subtype.ext; funext ⟨n, k⟩
    cases k with
    | zero => simp [autFun, Option.map_map, Function.comp_def]
    | succ k => simp [autFun]
  map_rel_iff' := by
    intro p q
    constructor
    · intro h x b hb
      have h' : ∀ x b, autFun π s q.1 x = some b → autFun π s p.1 x = some b := h
      obtain ⟨n, k⟩ := x
      cases k with
      | zero =>
        have := h' (π n, 0) (xor (s (π n)) b) (by simp [autFun, hb])
        simpa [autFun] using this
      | succ k =>
        have := h' (π n, k + 1) b (by simp [autFun, hb])
        simpa [autFun] using this
    · intro h
      show ∀ x b, autFun π s q.1 x = some b → autFun π s p.1 x = some b
      intro x b hb
      obtain ⟨n, k⟩ := x
      cases k with
      | zero =>
        simp only [autFun, Option.map_eq_some_iff] at hb ⊢
        obtain ⟨b', h1, h2⟩ := hb
        exact ⟨b', h _ _ h1, h2⟩
      | succ k => exact h _ _ hb

theorem aut_zero (π : Equiv.Perm ℕ) (s : ℕ → Bool) (p : Cond) (n : ℕ) :
    (aut π s p).1 (n, 0) = (p.1 (π.symm n, 0)).map (fun b => xor (s n) b) := rfl
theorem aut_succ (π : Equiv.Perm ℕ) (s : ℕ → Bool) (p : Cond) (n k : ℕ) :
    (aut π s p).1 (n, k + 1) = p.1 (π.symm n, k + 1) := rfl

theorem aut_trans (π π' : Equiv.Perm ℕ) (s s' : ℕ → Bool) :
    (aut π s).trans (aut π' s') = aut (π.trans π') (fun n => xor (s' n) (s (π'.symm n))) := by
  apply OrderIso.ext; funext p
  rw [OrderIso.trans_apply]
  apply Subtype.ext; funext ⟨n, k⟩
  cases k with
  | zero =>
    rw [aut_zero, aut_zero, aut_zero]
    simp [Option.map_map, Function.comp_def]
  | succ k => rfl

theorem aut_symm (π : Equiv.Perm ℕ) (s : ℕ → Bool) :
    (aut π s).symm = aut π.symm (fun n => s (π n)) := by
  apply OrderIso.ext; funext p
  rw [OrderIso.symm_apply_eq]
  apply Subtype.ext; funext ⟨n, k⟩
  cases k with
  | zero =>
    show p.1 (n, 0) = autFun π s (autFun π.symm (fun n => s (π n)) p.1) (n, 0)
    simp [autFun, Option.map_map, Function.comp_def]
  | succ k =>
    show p.1 (n, k + 1) = autFun π s (autFun π.symm (fun n => s (π n)) p.1) (n, k + 1)
    simp [autFun]

theorem aut_refl : aut (Equiv.refl ℕ) (fun _ => false) = OrderIso.refl Cond := by
  apply OrderIso.ext; funext p
  apply Subtype.ext; funext ⟨n, k⟩
  cases k with
  | zero =>
    show autFun (Equiv.refl ℕ) (fun _ => false) p.1 (n, 0) = p.1 (n, 0)
    simp [autFun]
  | succ k => rfl
end Cond

open Cond

theorem fix_symm {π : Equiv.Perm ℕ} {e : Finset ℕ} (h : ∀ n ∈ e, π n = n) :
    ∀ n ∈ e, π.symm n = n := fun n hn => by
  rw [Equiv.symm_apply_eq]; exact (h n hn).symm

/-- supports for the ground model: row permutations and all flips of column `0` -/
def S0 : Supp Cond where
  H e := {g | ∃ π s, (∀ n ∈ e, π n = n) ∧ g = aut π s}
  refl_mem e := ⟨Equiv.refl ℕ, fun _ => false, by simp, aut_refl.symm⟩
  symm_mem := by
    rintro e _ ⟨π, s, h, rfl⟩
    exact ⟨_, _, fix_symm h, aut_symm π s⟩
  trans_mem := by
    rintro e _ ⟨π, s, h, rfl⟩ _ ⟨π', s', h', rfl⟩
    exact ⟨_, _, fun n hn => by simp [h n hn, h' n hn], aut_trans π π' s s'⟩
  anti := by
    rintro e e' h _ ⟨π, s, h', rfl⟩
    exact ⟨π, s, fun n hn => h' n (h hn), rfl⟩
  conj := by
    rintro _ ⟨π, s, -, rfl⟩ e
    refine ⟨e.map π.toEmbedding, ?_⟩
    rintro _ ⟨π', s', h', rfl⟩
    refine ⟨(π.trans π').trans π.symm, _, ?_, by rw [aut_trans, aut_symm, aut_trans]⟩
    intro n hn
    have := h' (π n) (by simp [hn])
    simp [this]

/-- supports for the extension: row permutations only -/
def S1 : Supp Cond where
  H e := {g | ∃ π, (∀ n ∈ e, π n = n) ∧ g = aut π (fun _ => false)}
  refl_mem e := ⟨Equiv.refl ℕ, by simp, aut_refl.symm⟩
  symm_mem := by
    rintro e _ ⟨π, h, rfl⟩
    exact ⟨_, fix_symm h, aut_symm π _⟩
  trans_mem := by
    rintro e _ ⟨π, h, rfl⟩ _ ⟨π', h', rfl⟩
    exact ⟨π.trans π', fun n hn => by simp [h n hn, h' n hn], by rw [aut_trans]; rfl⟩
  anti := by
    rintro e e' h _ ⟨π, h', rfl⟩
    exact ⟨π, fun n hn => h' n (h hn), rfl⟩
  conj := by
    rintro _ ⟨π, -, rfl⟩ e
    refine ⟨e.map π.toEmbedding, ?_⟩
    rintro _ ⟨π', h', rfl⟩
    refine ⟨(π.trans π').trans π.symm, ?_, by rw [aut_trans, aut_symm, aut_trans]; rfl⟩
    intro n hn
    have := h' (π n) (by simp [hn])
    simp [this]

/-- name of the natural number `k` -/
def nn (k : ℕ) : Name Cond := chk (PSet.ofNat k)
/-- name of the `n`-th generic real (columns `≥ 1` of row `n`) -/
def an (n : ℕ) : Name Cond := .mk ℕ nn (fun k => single (n, k + 1) true)
/-- name of `{a_n : n ∈ E}` -/
def st (E : Finset ℕ) : Name Cond := .mk {n // n ∈ E} (fun n => an n.1) (fun _ => ⊤)
def dd (E F : Finset ℕ) : Name Cond := pr (st E) (st F)
def nA : Name Cond := .mk ℕ an (fun _ => ⊤)
/-- name of `{a_n : bit (n,0) = b}` -/
def nAb (b : Bool) : Name Cond := .mk ℕ an (fun n => single (n, 0) b)
def nP : Name Cond :=
  .mk {x : Finset ℕ × Finset ℕ // Disjoint x.1 x.2} (fun x => dd x.1.1 x.1.2) (fun _ => ⊤)
def nle : Name Cond :=
  .mk {x : (Finset ℕ × Finset ℕ) × (Finset ℕ × Finset ℕ) //
      Disjoint x.1.1 x.1.2 ∧ Disjoint x.2.1 x.2.2 ∧ x.2.1 ⊆ x.1.1 ∧ x.2.2 ⊆ x.1.2}
    (fun x => pr (dd x.1.1.1 x.1.1.2) (dd x.1.2.1 x.1.2.2)) (fun _ => ⊤)

/-- the generic filter on `ℙ` read off `G` -/
def Gs (N : Set (Name Cond)) (G : Set Cond) : Set ZFSet.{0} :=
  {x | ∃ E F : Finset ℕ, Disjoint E F ∧ (∀ n ∈ E, single (n, 0) true ∈ G) ∧
    (∀ n ∈ F, single (n, 0) false ∈ G) ∧ x = val N G (dd E F)}

def p1_enc : {n : ℕ} → Formula n → ℕ
  | _, .mem i j => Nat.pair 0 (Nat.pair i j)
  | _, .eq i j => Nat.pair 1 (Nat.pair i j)
  | _, .bot => Nat.pair 2 0
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair (p1_enc φ) (p1_enc ψ))
  | _, .all φ => Nat.pair 4 (p1_enc φ)

theorem p1_enc_inj {n : ℕ} (φ : Formula n) : ∀ ψ : Formula n, p1_enc φ = p1_enc ψ → φ = ψ := by
  induction φ with
  | mem i j =>
    intro ψ h
    cases ψ <;> simp [p1_enc, Nat.pair_eq_pair, Fin.val_inj] at h ⊢
    exact h
  | eq i j =>
    intro ψ h
    cases ψ <;> simp [p1_enc, Nat.pair_eq_pair, Fin.val_inj] at h ⊢
    exact h
  | bot =>
    intro ψ h
    cases ψ <;> simp [p1_enc, Nat.pair_eq_pair] at h ⊢
  | imp a b iha ihb =>
    intro ψ h
    cases ψ <;> simp [p1_enc, Nat.pair_eq_pair] at h ⊢
    exact ⟨iha _ h.1, ihb _ h.2⟩
  | all a ih =>
    intro ψ h
    cases ψ <;> simp [p1_enc, Nat.pair_eq_pair] at h ⊢
    exact ih _ h

instance instCountableFormula (n : ℕ) : Countable (Formula n) :=
  ⟨⟨p1_enc, fun a b h => p1_enc_inj a b h⟩⟩

section general1
variable {Q : Type} [PartialOrder Q]

theorem mk_eta (τ : Name Q) : Name.mk τ.I τ.c τ.w = τ := by cases τ; rfl

theorem p1_FEq_def (σ τ : Name Q) (q : Q) : FEq σ τ q ↔
    (∀ i : σ.I, ∀ q' ≤ q, q' ≤ σ.w i → ∃ q'' ≤ q', ∃ j : τ.I, q'' ≤ τ.w j ∧
      FEq (σ.c i) (τ.c j) q'') ∧
    (∀ j : τ.I, ∀ q' ≤ q, q' ≤ τ.w j → ∃ q'' ≤ q', ∃ i : σ.I, q'' ≤ σ.w i ∧
      FEq (σ.c i) (τ.c j) q'') := by
  cases σ; cases τ; exact Iff.rfl

theorem p1_SEq_def (σ τ : Name Q) : SEq σ τ ↔
    (∀ i : σ.I, ∃ j : τ.I, σ.w i = τ.w j ∧ SEq (σ.c i) (τ.c j)) ∧
    (∀ j : τ.I, ∃ i : σ.I, σ.w i = τ.w j ∧ SEq (σ.c i) (τ.c j)) := by
  cases σ; cases τ; exact Iff.rfl

theorem p1_ind {P : Name Q → Prop} (h : ∀ τ : Name Q, (∀ i, P (τ.c i)) → P τ) (τ : Name Q) :
    P τ := by
  induction τ with
  | mk ι σ p ih => exact h _ ih

theorem p1_symm_le (g : Q ≃o Q) {x y : Q} : g.symm y ≤ x ↔ y ≤ g x := by
  rw [← g.le_iff_le, g.apply_symm_apply]

theorem FEq.refl (σ : Name Q) (q : Q) : FEq σ σ q := by
  induction σ using p1_ind generalizing q with
  | h σ ih =>
    exact (p1_FEq_def _ _ _).2 ⟨fun i q' _ h => ⟨q', le_rfl, i, h, ih i _⟩,
      fun i q' _ h => ⟨q', le_rfl, i, h, ih i _⟩⟩

theorem FEq.symm {σ τ : Name Q} {q : Q} (h : FEq σ τ q) : FEq τ σ q := by
  induction σ using p1_ind generalizing τ q with
  | h σ ih =>
    obtain ⟨h1, h2⟩ := (p1_FEq_def _ _ _).1 h
    refine (p1_FEq_def _ _ _).2 ⟨fun j q' hq hj => ?_, fun i q' hq hi => ?_⟩
    · obtain ⟨r, hr, i, h3, h4⟩ := h2 j q' hq hj
      exact ⟨r, hr, i, h3, ih i h4⟩
    · obtain ⟨r, hr, i', h3, h4⟩ := h1 i q' hq hi
      exact ⟨r, hr, i', h3, ih i h4⟩

theorem FEq.mono {σ τ : Name Q} {q r : Q} (h : FEq σ τ q) (hr : r ≤ q) : FEq σ τ r := by
  obtain ⟨h1, h2⟩ := (p1_FEq_def _ _ _).1 h
  exact (p1_FEq_def _ _ _).2 ⟨fun i q' hq => h1 i q' (hq.trans hr),
    fun i q' hq => h2 i q' (hq.trans hr)⟩

theorem FEq.trans {σ τ υ : Name Q} {q : Q} (h : FEq σ τ q) (h' : FEq τ υ q) : FEq σ υ q := by
  induction σ using p1_ind generalizing τ υ q with
  | h σ ih =>
    obtain ⟨h1, h2⟩ := (p1_FEq_def _ _ _).1 h
    obtain ⟨h1', h2'⟩ := (p1_FEq_def _ _ _).1 h'
    refine (p1_FEq_def _ _ _).2 ⟨fun i q' hq hi => ?_, fun k q' hq hk => ?_⟩
    · obtain ⟨r, hr, j, h3, h4⟩ := h1 i q' hq hi
      obtain ⟨s, hs, k, h5, h6⟩ := h1' j r (hr.trans hq) h3
      exact ⟨s, hs.trans hr, k, h5, ih i (h4.mono hs) h6⟩
    · obtain ⟨r, hr, j, h3, h4⟩ := h2' k q' hq hk
      obtain ⟨s, hs, i, h5, h6⟩ := h2 j r (hr.trans hq) h3
      exact ⟨s, hs.trans hr, i, h5, ih i h6 (h4.mono hs)⟩

theorem FEq.loc {σ τ : Name Q} {q : Q} (h : ∀ q' ≤ q, ∃ q'' ≤ q', FEq σ τ q'') : FEq σ τ q := by
  refine (p1_FEq_def _ _ _).2 ⟨fun i q' hq hi => ?_, fun i q' hq hi => ?_⟩
  · obtain ⟨r, hr, h1⟩ := h q' hq
    obtain ⟨s, hs, h2⟩ := ((p1_FEq_def _ _ _).1 h1).1 i r le_rfl (hr.trans hi)
    exact ⟨s, hs.trans hr, h2⟩
  · obtain ⟨r, hr, h1⟩ := h q' hq
    obtain ⟨s, hs, h2⟩ := ((p1_FEq_def _ _ _).1 h1).2 i r le_rfl (hr.trans hi)
    exact ⟨s, hs.trans hr, h2⟩

theorem FEq_iff (σ τ : Name Q) (q : Q) : FEq σ τ q ↔
    (∀ i : σ.I, ∀ q' ≤ q, q' ≤ σ.w i → FMem (σ.c i) τ q') ∧
    (∀ j : τ.I, ∀ q' ≤ q, q' ≤ τ.w j → FMem (τ.c j) σ q') := by
  rw [p1_FEq_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i q' hq hi r hr => h1 i r (hr.trans hq) (hr.trans hi), fun j q' hq hj r hr => ?_⟩
    obtain ⟨s, hs, i, h3, h4⟩ := h2 j r (hr.trans hq) (hr.trans hj)
    exact ⟨s, hs, i, h3, h4.symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i q' hq hi => h1 i q' hq hi q' le_rfl, fun j q' hq hj => ?_⟩
    obtain ⟨s, hs, i, h3, h4⟩ := h2 j q' hq hj q' le_rfl
    exact ⟨s, hs, i, h3, h4.symm⟩

theorem FMem.mono {σ τ : Name Q} {q r : Q} (h : FMem σ τ q) (hr : r ≤ q) : FMem σ τ r :=
  fun q' hq => h q' (hq.trans hr)

theorem FMem.loc {σ τ : Name Q} {q : Q} (h : ∀ q' ≤ q, ∃ q'' ≤ q', FMem σ τ q'') :
    FMem σ τ q := by
  intro q' hq
  obtain ⟨r, hr, h1⟩ := h q' hq
  obtain ⟨s, hs, h2⟩ := h1 r le_rfl
  exact ⟨s, hs.trans hr, h2⟩

theorem FMem.congr {σ τ σ' τ' : Name Q} {q : Q} (h : FMem σ τ q) (h1 : FEq σ σ' q)
    (h2 : FEq τ τ' q) : FMem σ' τ' q := by
  intro q' hq
  obtain ⟨r, hr, j, h3, h4⟩ := h q' hq
  obtain ⟨s, hs, k, h5, h6⟩ := ((p1_FEq_def _ _ _).1 h2).1 j r (hr.trans hq) h3
  exact ⟨s, hs.trans hr, k, h5, (h1.mono (hs.trans (hr.trans hq))).symm.trans ((h4.mono hs).trans h6)⟩

theorem FMem.child (τ : Name Q) (i : τ.I) {q : Q} (h : q ≤ τ.w i) : FMem (τ.c i) τ q :=
  fun q' hq => ⟨q', le_rfl, i, hq.trans h, FEq.refl _ _⟩

theorem Forces.mono {K : Set (Name Q)} {n : ℕ} {φ : Formula n} {ρ : Fin n → Name Q} {q r : Q}
    (h : Forces K φ ρ q) (hr : r ≤ q) : Forces K φ ρ r := by
  induction φ generalizing q r with
  | mem i j => exact FMem.mono h hr
  | eq i j => exact FEq.mono h hr
  | bot => exact h
  | imp φ ψ _ _ => exact fun q' hq h' => h q' (hq.trans hr) h'
  | all φ ih => exact fun x hx => ih (h x hx) hr

theorem Forces.loc {K : Set (Name Q)} {n : ℕ} {φ : Formula n} {ρ : Fin n → Name Q} {q : Q}
    (h : ∀ q' ≤ q, ∃ q'' ≤ q', Forces K φ ρ q'') : Forces K φ ρ q := by
  induction φ generalizing q with
  | mem i j => exact FMem.loc h
  | eq i j => exact FEq.loc h
  | bot => obtain ⟨_, _, h1⟩ := h q le_rfl; exact h1
  | imp φ ψ _ ih =>
    intro q' hq h'
    refine ih (fun r hr => ?_)
    obtain ⟨s, hs, h1⟩ := h r (hr.trans hq)
    exact ⟨s, hs, h1 s le_rfl (Forces.mono h' (hs.trans hr))⟩
  | all φ ih =>
    intro x hx
    refine ih (fun r hr => ?_)
    obtain ⟨s, hs, h1⟩ := h r hr
    exact ⟨s, hs, h1 x hx⟩

theorem Forces.congr {K : Set (Name Q)} {n : ℕ} {φ : Formula n} {ρ ρ' : Fin n → Name Q} {q : Q}
    (h : Forces K φ ρ q) (h' : ∀ i, FEq (ρ i) (ρ' i) q) : Forces K φ ρ' q := by
  induction φ generalizing q with
  | mem i j => exact FMem.congr h (h' i) (h' j)
  | eq i j => exact ((h' i).symm.trans h).trans (h' j)
  | bot => exact h
  | imp φ ψ ih1 ih2 =>
    intro q' hq h1
    exact ih2 (h q' hq (ih1 h1 (fun i => ((h' i).mono hq).symm))) (fun i => (h' i).mono hq)
  | all φ ih =>
    intro x hx
    refine ih (h x hx) (fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]; exact FEq.refl _ _
    · simp only [Fin.snoc_castSucc]; exact h' i

theorem SEq.refl (σ : Name Q) : SEq σ σ := by
  induction σ using p1_ind with
  | h σ ih => exact (p1_SEq_def _ _).2 ⟨fun i => ⟨i, rfl, ih i⟩, fun i => ⟨i, rfl, ih i⟩⟩

theorem SEq.symm {σ τ : Name Q} (h : SEq σ τ) : SEq τ σ := by
  induction σ using p1_ind generalizing τ with
  | h σ ih =>
    obtain ⟨h1, h2⟩ := (p1_SEq_def _ _).1 h
    refine (p1_SEq_def _ _).2 ⟨fun j => ?_, fun i => ?_⟩
    · obtain ⟨i, h3, h4⟩ := h2 j; exact ⟨i, h3.symm, ih i h4⟩
    · obtain ⟨j, h3, h4⟩ := h1 i; exact ⟨j, h3.symm, ih i h4⟩

theorem SEq.trans {σ τ υ : Name Q} (h : SEq σ τ) (h' : SEq τ υ) : SEq σ υ := by
  induction σ using p1_ind generalizing τ υ with
  | h σ ih =>
    obtain ⟨h1, h2⟩ := (p1_SEq_def _ _).1 h
    obtain ⟨h1', h2'⟩ := (p1_SEq_def _ _).1 h'
    refine (p1_SEq_def _ _).2 ⟨fun i => ?_, fun k => ?_⟩
    · obtain ⟨j, h3, h4⟩ := h1 i
      obtain ⟨k, h5, h6⟩ := h1' j
      exact ⟨k, h3.trans h5, ih i h4 h6⟩
    · obtain ⟨j, h3, h4⟩ := h2' k
      obtain ⟨i, h5, h6⟩ := h2 j
      exact ⟨i, h5.trans h3, ih i h6 h4⟩

theorem SEq.feq {σ τ : Name Q} (h : SEq σ τ) (q : Q) : FEq σ τ q := by
  induction σ using p1_ind generalizing τ q with
  | h σ ih =>
    obtain ⟨h1, h2⟩ := (p1_SEq_def _ _).1 h
    refine (p1_FEq_def _ _ _).2 ⟨fun i q' hq hi => ?_, fun j q' hq hj => ?_⟩
    · obtain ⟨j, h3, h4⟩ := h1 i
      exact ⟨q', le_rfl, j, h3 ▸ hi, ih i h4 _⟩
    · obtain ⟨i, h3, h4⟩ := h2 j
      exact ⟨q', le_rfl, i, h3 ▸ hj, ih i h4 _⟩

theorem SEq.map (g : Q ≃o Q) {σ τ : Name Q} (h : SEq σ τ) : SEq (σ.map g) (τ.map g) := by
  induction σ generalizing τ with
  | mk ι σ p ih =>
    obtain ⟨κ, τ, r⟩ := τ
    obtain ⟨h1, h2⟩ := (p1_SEq_def _ _).1 h
    refine (p1_SEq_def _ _).2 ⟨fun i => ?_, fun j => ?_⟩
    · obtain ⟨j, h3, h4⟩ := h1 i; exact ⟨j, congrArg g h3, ih i h4⟩
    · obtain ⟨i, h3, h4⟩ := h2 j; exact ⟨i, congrArg g h3, ih i h4⟩

theorem map_map (g h : Q ≃o Q) (σ : Name Q) : (σ.map g).map h = σ.map (g.trans h) := by
  induction σ with
  | mk ι σ p ih =>
    show Name.mk ι (fun i => ((σ i).map g).map h) (fun i => h (g (p i))) =
      Name.mk ι (fun i => (σ i).map (g.trans h)) (fun i => (g.trans h) (p i))
    simp only [ih, OrderIso.trans_apply]

theorem map_refl (σ : Name Q) : σ.map (OrderIso.refl Q) = σ := by
  induction σ with
  | mk ι σ p ih =>
    show Name.mk ι (fun i => (σ i).map (OrderIso.refl Q)) (fun i => OrderIso.refl Q (p i)) = _
    simp only [ih, OrderIso.refl_apply]

theorem p1_map_symm (g : Q ≃o Q) (σ : Name Q) : (σ.map g).map g.symm = σ := by
  rw [map_map, OrderIso.self_trans_symm, map_refl]
theorem p1_symm_map (g : Q ≃o Q) (σ : Name Q) : (σ.map g.symm).map g = σ := by
  rw [map_map, OrderIso.symm_trans_self, map_refl]

theorem FEq.map (g : Q ≃o Q) {σ τ : Name Q} {q : Q} (h : FEq σ τ q) :
    FEq (σ.map g) (τ.map g) (g q) := by
  induction σ generalizing τ q with
  | mk ι σ p ih =>
    obtain ⟨κ, τ, r⟩ := τ
    obtain ⟨h1, h2⟩ := (p1_FEq_def _ _ _).1 h
    refine (p1_FEq_def _ _ _).2 ⟨fun i q' hq hi => ?_, fun j q' hq hj => ?_⟩
    · obtain ⟨s, hs, j, h3, h4⟩ := h1 i (g.symm q') ((p1_symm_le g).2 hq) ((p1_symm_le g).2 hi)
      exact ⟨g s, g.le_symm_apply.1 hs, j, g.monotone h3, ih i h4⟩
    · obtain ⟨s, hs, i, h3, h4⟩ := h2 j (g.symm q') ((p1_symm_le g).2 hq) ((p1_symm_le g).2 hj)
      exact ⟨g s, g.le_symm_apply.1 hs, i, g.monotone h3, ih i h4⟩

theorem FMem.map (g : Q ≃o Q) {σ τ : Name Q} {q : Q} (h : FMem σ τ q) :
    FMem (σ.map g) (τ.map g) (g q) := by
  obtain ⟨κ, τ, r⟩ := τ
  intro q' hq
  obtain ⟨s, hs, j, h3, h4⟩ := h (g.symm q') ((p1_symm_le g).2 hq)
  exact ⟨g s, g.le_symm_apply.1 hs, j, g.monotone h3, FEq.map g h4⟩

theorem Forces.map (g : Q ≃o Q) {K : Set (Name Q)} (hK : ∀ τ ∈ K, τ.map g ∈ K)
    (hK' : ∀ τ ∈ K, τ.map g.symm ∈ K) {n : ℕ} {φ : Formula n} {ρ : Fin n → Name Q} {q : Q}
    (h : Forces K φ ρ q) : Forces K φ (fun i => (ρ i).map g) (g q) := by
  induction φ generalizing g q with
  | mem i j => exact FMem.map g h
  | eq i j => exact FEq.map g h
  | bot => exact h
  | @imp n φ ψ ih1 ih2 =>
    intro q' hq h1
    have h2 := ih1 g.symm hK' (by rwa [OrderIso.symm_symm]) h1
    simp only [p1_map_symm] at h2
    have h3 := ih2 g hK hK' (h _ ((p1_symm_le g).2 hq) h2)
    rwa [g.apply_symm_apply] at h3
  | @all n φ ih =>
    intro x hx
    have h1 := ih g hK hK' (h _ (hK' x hx))
    have h2 : (fun i => Name.map g ((Fin.snoc ρ (x.map g.symm) : Fin (n + 1) → Name Q) i)) =
        (Fin.snoc (fun i => (ρ i).map g) x : Fin (n + 1) → Name Q) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last, p1_symm_map]
      · simp only [Fin.snoc_castSucc]
    rw [← h2]; exact h1

theorem p1_lists {α : Type*} {s : Set α} (hs : s.Countable) :
    {l : List α | ∀ x ∈ l, x ∈ s}.Countable := by
  have := hs.to_subtype
  rw [← Set.range_list_map_coe]
  exact Set.countable_range _

theorem p1_closed (R : Set (List (Name Q) → Name Q → Prop)) (hR : R.Countable) :
    ∃ N : Set (Name Q), N.Countable ∧ ∀ r ∈ R, Sk N r := by
  classical
  let d : Name Q := .mk Empty (fun i => i.elim) (fun i => i.elim)
  let W : (List (Name Q) → Name Q → Prop) → List (Name Q) → Name Q := fun r l =>
    if h : ∃ y, r l y then h.choose else d
  let S : Set (Name Q) → Set (Name Q) := fun N => N ∪ ⋃ r ∈ R, (W r) '' {l | ∀ x ∈ l, x ∈ N}
  let F : ℕ → Set (Name Q) := fun k => S^[k] ∅
  have hF : ∀ k, F (k+1) = S (F k) := fun k => Function.iterate_succ_apply' _ _ _
  have hc : ∀ k, (F k).Countable := by
    intro k
    induction k with
    | zero => exact Set.countable_empty
    | succ k ih => rw [hF]; exact ih.union (hR.biUnion fun r _ => (p1_lists ih).image _)
  have hm : Monotone F := monotone_nat_of_le_succ
    (fun k => by rw [hF]; exact Set.subset_union_left)
  refine ⟨⋃ k, F k, Set.countable_iUnion hc, ?_⟩
  intro r hr l hl hy
  have : ∃ k, ∀ x ∈ l, x ∈ F k := by
    clear hy
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨k, hk⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      obtain ⟨m, hm'⟩ := Set.mem_iUnion.1 (hl a List.mem_cons_self)
      refine ⟨max k m, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hm (le_max_right _ _) hm'
      · exact hm (le_max_left _ _) (hk x hx)
  obtain ⟨k, hk⟩ := this
  refine ⟨W r l, Set.mem_iUnion.2 ⟨k+1, ?_⟩, ?_⟩
  · rw [hF]; exact Or.inr (Set.mem_biUnion hr ⟨l, hk, rfl⟩)
  · have : W r l = hy.choose := dif_pos hy
    rw [this]; exact hy.choose_spec

theorem p1_generic [Nonempty Q] (D : Set (Q → Prop)) (hD : D.Countable) :
    ∃ G : Set Q, Filt G ∧ ∀ d ∈ D, ∃ p ∈ G, d p ∨ ∀ q ≤ p, ¬ d q := by
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.1 hD
  have step : ∀ (d : Q → Prop) (p : Q), ∃ q ≤ p, d q ∨ ∀ r ≤ q, ¬ d r := by
    intro d p
    by_cases h : ∃ q ≤ p, d q
    · obtain ⟨q, h1, h2⟩ := h; exact ⟨q, h1, Or.inl h2⟩
    · exact ⟨p, le_rfl, Or.inr fun r hr hd => h ⟨r, hr, hd⟩⟩
  choose st h1 h2 using step
  obtain ⟨p0⟩ := ‹Nonempty Q›
  let s : ℕ → Q := fun k => Nat.rec p0 (fun k p => st (f k) p) k
  have hs : ∀ k, s (k+1) = st (f k) (s k) := fun k => rfl
  have ha : Antitone s := antitone_nat_of_succ_le (fun k => by rw [hs]; exact h1 _ _)
  refine ⟨{q | ∃ k, s k ≤ q}, ⟨⟨s 0, 0, le_rfl⟩, ?_, ?_⟩, ?_⟩
  · rintro p ⟨k, hk⟩ q hq; exact ⟨k, hk.trans hq⟩
  · rintro p ⟨k, hk⟩ q ⟨m, hm⟩
    exact ⟨s (max k m), ⟨_, le_rfl⟩, (ha (le_max_left _ _)).trans hk,
      (ha (le_max_right _ _)).trans hm⟩
  · intro d hd
    obtain ⟨k, rfl⟩ := hf hd
    exact ⟨s (k+1), ⟨k+1, le_rfl⟩, by rw [hs]; exact h2 _ _⟩

theorem Ev.exists [Countable Q] [Nonempty Q] {P : Set (Name Q) → Set Q → Prop} (h : Ev P) :
    ∃ N G, P N G := by
  obtain ⟨R, E, hR, hE, h⟩ := h
  obtain ⟨N, hN, hS⟩ := p1_closed R hR
  obtain ⟨G, hG, hd⟩ := p1_generic (⋃ e ∈ E, e '' {l | ∀ x ∈ l, x ∈ N})
    (hE.biUnion fun e _ => (p1_lists hN).image _)
  exact ⟨N, G, h N G hG hS (fun e he l hl => hd _ (Set.mem_biUnion he ⟨l, hl, rfl⟩))⟩

theorem Ev.mono {P P' : Set (Name Q) → Set Q → Prop} (h : Ev P) (h' : ∀ N G, P N G → P' N G) :
    Ev P' := by
  obtain ⟨R, E, hR, hE, h⟩ := h
  exact ⟨R, E, hR, hE, fun N G a b c => h' N G (h N G a b c)⟩

theorem Ev.and {P P' : Set (Name Q) → Set Q → Prop} (h : Ev P) (h' : Ev P') :
    Ev (fun N G => P N G ∧ P' N G) := by
  obtain ⟨R, E, hR, hE, h⟩ := h
  obtain ⟨R', E', hR', hE', h'⟩ := h'
  exact ⟨R ∪ R', E ∪ E', hR.union hR', hE.union hE', fun N G a b c =>
    ⟨h N G a (fun r hr => b r (Or.inl hr)) (fun r hr => c r (Or.inl hr)),
      h' N G a (fun r hr => b r (Or.inr hr)) (fun r hr => c r (Or.inr hr))⟩⟩

theorem Ev.all {ι : Sort*} [Countable ι] {P : ι → Set (Name Q) → Set Q → Prop}
    (h : ∀ i, Ev (P i)) : Ev (fun N G => ∀ i, P i N G) := by
  choose R E hR hE h using h
  exact ⟨⋃ i, R i, ⋃ i, E i, Set.countable_iUnion hR, Set.countable_iUnion hE, fun N G a b c i =>
    h i N G a (fun r hr => b r (Set.mem_iUnion.2 ⟨i, hr⟩))
      (fun r hr => c r (Set.mem_iUnion.2 ⟨i, hr⟩))⟩

theorem Ev.filt : Ev (fun (_ : Set (Name Q)) G => Filt G) :=
  ⟨∅, ∅, Set.countable_empty, Set.countable_empty, fun _ _ h _ _ => h⟩

theorem Ev.sk (R : List (Name Q) → Name Q → Prop) : Ev (fun N _ => Sk N R) :=
  ⟨{R}, ∅, Set.countable_singleton _, Set.countable_empty, fun _ _ _ h _ => h R rfl⟩

theorem Ev.dc (E : List (Name Q) → Q → Prop) : Ev (fun N G => Dc N G E) :=
  ⟨∅, {E}, Set.countable_empty, Set.countable_singleton _, fun _ _ _ _ h => h E rfl⟩

/-- a fixed name is in `N` -/
theorem Ev.const (c : Name Q) : Ev (fun N _ => c ∈ N) :=
  (Ev.sk (fun _ y => y = c)).mono fun N _ h => by
    obtain ⟨y, hy, rfl⟩ := h [] (by simp) ⟨c, rfl⟩
    exact hy

/-- `N` is closed under a function of a list -/
theorem Ev.op (F : List (Name Q) → Name Q) :
    Ev (fun N _ => ∀ l : List (Name Q), (∀ x ∈ l, x ∈ N) → F l ∈ N) :=
  (Ev.sk (fun l y => y = F l)).mono fun N _ h l hl => by
    obtain ⟨y, hy, rfl⟩ := h l hl ⟨_, rfl⟩
    exact hy

/-- decide a family of dense questions with finitely many parameters -/
theorem p1_dc {n : ℕ} (E : (Fin n → Name Q) → Q → Prop) : Ev (fun N G =>
    ∀ ρ : Fin n → Name Q, (∀ i, ρ i ∈ N) → ∃ p ∈ G, E ρ p ∨ ∀ q ≤ p, ¬ E ρ q) :=
  (Ev.dc (fun l q => ∃ ρ : Fin n → Name Q, l = List.ofFn ρ ∧ E ρ q)).mono fun N G h ρ hρ => by
    obtain ⟨p, hp, h1⟩ := h (List.ofFn ρ) (by
      intro x hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact hρ i)
    refine ⟨p, hp, h1.imp ?_ ?_⟩
    · rintro ⟨ρ', h2, h3⟩
      rwa [List.ofFn_injective h2]
    · exact fun h2 q hq h3 => h2 q hq ⟨ρ, rfl, h3⟩

theorem p1_sk {n : ℕ} (R : (Fin n → Name Q) → Name Q → Prop) : Ev (fun N (_ : Set Q) =>
    ∀ ρ : Fin n → Name Q, (∀ i, ρ i ∈ N) → (∃ y, R ρ y) → ∃ y ∈ N, R ρ y) :=
  (Ev.sk (fun l y => ∃ ρ : Fin n → Name Q, l = List.ofFn ρ ∧ R ρ y)).mono fun N G h ρ hρ hy => by
    obtain ⟨y, hy, ρ', h2, h3⟩ := h (List.ofFn ρ) (by
      intro x hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact hρ i) (by obtain ⟨y, hy⟩ := hy; exact ⟨y, ρ, rfl, hy⟩)
    exact ⟨y, hy, by rwa [List.ofFn_injective h2]⟩

/-- a question dense below some element of `G` is answered in `G` -/
theorem p1_dense {n : ℕ} (E : (Fin n → Name Q) → Q → Prop) : Ev (fun N G =>
    ∀ ρ : Fin n → Name Q, (∀ i, ρ i ∈ N) → (∃ p ∈ G, ∀ q ≤ p, ∃ r ≤ q, E ρ r) → ∃ r ∈ G, E ρ r) :=
  (Ev.filt.and (p1_dc E)).mono fun N G ⟨hG, h⟩ ρ hρ ⟨p, hp, h1⟩ => by
    obtain ⟨q, hq, h2 | h2⟩ := h ρ hρ
    · exact ⟨q, hq, h2⟩
    · obtain ⟨r, hr, h3, h4⟩ := hG.dir p hp q hq
      obtain ⟨s, hs, h5⟩ := h1 r h3
      exact (h2 s (hs.trans h4) h5).elim
theorem val_mem (N : Set (Name Q)) (G : Set Q) (τ : Name Q) (z : ZFSet.{0}) :
    z ∈ val N G τ ↔ ∃ i : τ.I, τ.w i ∈ G ∧ τ.c i ∈ N ∧ z = val N G (τ.c i) := by
  obtain ⟨ι, σ, p⟩ := τ
  show z ∈ ZFSet.range (fun i : {i : ι // p i ∈ G ∧ σ i ∈ N} => val N G (σ i.1)) ↔ _
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨⟨i, h1, h2⟩, rfl⟩; exact ⟨i, h1, h2, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩; exact ⟨⟨i, h1, h2⟩, rfl⟩

/-- extraction of a child from a forced membership -/
theorem p1_ev_ext [Countable Q] : Ev (fun (N : Set (Name Q)) (G : Set Q) => ∀ x ∈ N, ∀ τ ∈ N,
    ∀ p ∈ G, FMem x τ p → ∃ q ∈ G, q ≤ p ∧ ∃ j : τ.I, τ.c j ∈ N ∧ q ≤ τ.w j ∧ FEq x (τ.c j) q) := by
  refine (Ev.filt.and ((p1_dense (Q := Q) (n := 2) (fun ρ q => ∃ j : (ρ 1).I, q ≤ (ρ 1).w j ∧
    FEq (ρ 0) ((ρ 1).c j) q)).and (Ev.all fun r : Q => p1_sk (n := 2) (fun ρ y =>
      ∃ j : (ρ 1).I, y = (ρ 1).c j ∧ r ≤ (ρ 1).w j ∧ FEq (ρ 0) y r)))).mono ?_
  rintro N G ⟨hG, h1, h2⟩ x hx τ hτ p hp h
  have hN : ∀ i, (![x, τ] : Fin 2 → Name Q) i ∈ N := by
    intro i; fin_cases i <;> assumption
  obtain ⟨r, hr, j, h3, h4⟩ := h1 ![x, τ] hN ⟨p, hp, h⟩
  obtain ⟨_, hy, j', rfl, h5, h6⟩ := h2 r ![x, τ] hN ⟨_, j, rfl, h3, h4⟩
  obtain ⟨s, hs, h7, h8⟩ := hG.dir p hp r hr
  exact ⟨s, hs, h7, j', hy, h8.trans h5, FEq.mono h6 h8⟩

theorem p1_ev_sub [Countable Q] : Ev (fun (N : Set (Name Q)) (G : Set Q) => ∀ σ ∈ N, ∀ τ ∈ N,
    (∃ p ∈ G, ∀ i, ∀ q ≤ p, q ≤ σ.w i → FMem (σ.c i) τ q) ∨
    ∃ q ∈ G, ∃ i, σ.c i ∈ N ∧ q ≤ σ.w i ∧ ∀ q' ≤ q, ¬ FMem (σ.c i) τ q') := by
  refine ((p1_dc (Q := Q) (n := 2) (fun ρ q => ∃ i : (ρ 0).I, q ≤ (ρ 0).w i ∧
    ∀ q' ≤ q, ¬ FMem ((ρ 0).c i) (ρ 1) q')).and (Ev.all fun r : Q => p1_sk (n := 2) (fun ρ y =>
      ∃ i : (ρ 0).I, y = (ρ 0).c i ∧ r ≤ (ρ 0).w i ∧ ∀ q' ≤ r, ¬ FMem y (ρ 1) q'))).mono ?_
  rintro N G ⟨h1, h2⟩ σ hσ τ hτ
  have hN : ∀ i, (![σ, τ] : Fin 2 → Name Q) i ∈ N := by
    intro i; fin_cases i <;> assumption
  obtain ⟨p, hp, ⟨i, h3, h4⟩ | h3⟩ := h1 ![σ, τ] hN
  · obtain ⟨_, hy, i', rfl, h5, h6⟩ := h2 p ![σ, τ] hN ⟨_, i, rfl, h3, h4⟩
    exact Or.inr ⟨p, hp, i', hy, h5, h6⟩
  · refine Or.inl ⟨p, hp, fun i q hq hi => FMem.loc fun q' hq' => ?_⟩
    by_contra h5
    exact h3 q' (hq'.trans hq) ⟨i, hq'.trans hi, fun r hr hf => h5 ⟨r, hr, hf⟩⟩

theorem ev_eq [Countable Q] : Ev (fun (N : Set (Name Q)) (G : Set Q) => ∀ x ∈ N, ∀ τ ∈ N,
    (val N G x = val N G τ ↔ ∃ p ∈ G, FEq x τ p)) := by
  refine (Ev.filt.and (p1_ev_ext.and p1_ev_sub)).mono ?_
  rintro N G ⟨hG, hA, hB⟩ σ
  induction σ using p1_ind with
  | h σ ih =>
    intro hσ τ hτ
    constructor
    · intro h
      obtain ⟨p1, hp1, h1⟩ | ⟨q, hq, i, h1, h2, h3⟩ := hB σ hσ τ hτ
      · obtain ⟨p2, hp2, h2⟩ | ⟨q, hq, j, h2, h3, h4⟩ := hB τ hτ σ hσ
        · obtain ⟨r, hr, h3, h4⟩ := hG.dir p1 hp1 p2 hp2
          exact ⟨r, hr, (FEq_iff _ _ _).2 ⟨fun i q hq => h1 i q (hq.trans h3),
            fun i q hq => h2 i q (hq.trans h4)⟩⟩
        · exfalso
          have h5 : val N G (τ.c j) ∈ val N G σ := by
            rw [h, val_mem]; exact ⟨j, hG.up _ hq _ h3, h2, rfl⟩
          obtain ⟨i, h6, h7, h8⟩ := (val_mem _ _ _ _).1 h5
          obtain ⟨p, hp, h9⟩ := (ih i h7 _ h2).1 h8.symm
          obtain ⟨r, hr, h10, h11⟩ := hG.dir p hp q hq
          obtain ⟨s, hs, h12, h13⟩ := hG.dir r hr _ h6
          exact h4 s (h12.trans h11) ((FMem.child σ i h13).congr (h9.mono (h12.trans h10))
            (FEq.refl _ _))
      · exfalso
        have h5 : val N G (σ.c i) ∈ val N G τ := by
          rw [← h, val_mem]; exact ⟨i, hG.up _ hq _ h2, h1, rfl⟩
        obtain ⟨j, h6, h7, h8⟩ := (val_mem _ _ _ _).1 h5
        obtain ⟨p, hp, h9⟩ := (ih i h1 _ h7).1 h8
        obtain ⟨r, hr, h10, h11⟩ := hG.dir p hp q hq
        obtain ⟨s, hs, h12, h13⟩ := hG.dir r hr _ h6
        exact h3 s (h12.trans h11) ((FMem.child τ j h13).congr (h9.mono (h12.trans h10)).symm
          (FEq.refl _ _))
    · rintro ⟨p, hp, h⟩
      obtain ⟨h1, h2⟩ := (FEq_iff _ _ _).1 h
      ext z
      rw [val_mem, val_mem]
      constructor
      · rintro ⟨i, h3, h4, rfl⟩
        obtain ⟨q, hq, h5, h6⟩ := hG.dir p hp _ h3
        obtain ⟨r, hr, _, j, h7, h8, h9⟩ := hA _ h4 _ hτ q hq (h1 i q h5 h6)
        exact ⟨j, hG.up _ hr _ h8, h7, (ih i h4 _ h7).2 ⟨r, hr, h9⟩⟩
      · rintro ⟨j, h3, h4, rfl⟩
        obtain ⟨q, hq, h5, h6⟩ := hG.dir p hp _ h3
        obtain ⟨r, hr, _, i, h7, h8, h9⟩ := hA _ h4 _ hσ q hq (h2 j q h5 h6)
        exact ⟨i, hG.up _ hr _ h8, h7, ((ih i h7 _ h4).2 ⟨r, hr, h9.symm⟩).symm⟩

theorem ev_mem [Countable Q] : Ev (fun (N : Set (Name Q)) (G : Set Q) => ∀ x ∈ N, ∀ τ ∈ N,
    (val N G x ∈ val N G τ ↔ ∃ p ∈ G, FMem x τ p)) := by
  refine (Ev.filt.and (p1_ev_ext.and ev_eq)).mono ?_
  rintro N G ⟨hG, hA, hE⟩ x hx τ hτ
  constructor
  · intro h
    obtain ⟨j, h1, h2, h3⟩ := (val_mem _ _ _ _).1 h
    obtain ⟨p, hp, h4⟩ := (hE x hx _ h2).1 h3
    obtain ⟨r, hr, h5, h6⟩ := hG.dir p hp _ h1
    exact ⟨r, hr, (FMem.child τ j h6).congr (h4.mono h5).symm (FEq.refl _ _)⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨r, hr, _, j, h7, h8, h9⟩ := hA x hx _ hτ p hp h
    exact (val_mem _ _ _ _).2 ⟨j, hG.up _ hr _ h8, h7, (hE x hx _ h7).2 ⟨r, hr, h9⟩⟩

theorem p1_val_snoc (N : Set (Name Q)) (G : Set Q) {n : ℕ} (ρ : Fin n → Name Q) (x : Name Q) :
    (fun i => val N G ((Fin.snoc ρ x : Fin (n + 1) → Name Q) i)) =
      (Fin.snoc (fun i => val N G (ρ i)) (val N G x) : Fin (n + 1) → ZFSet.{0}) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

theorem ev_sat [Countable Q] (S : Supp Q) : Ev (fun (N : Set (Name Q)) (G : Set Q) =>
    ∀ (n : ℕ) (φ : Formula n) (ρ : Fin n → Name Q), (∀ i, ρ i ∈ N ∧ HS S (ρ i)) →
      (Sat (Vof S N G) φ (fun i => val N G (ρ i)) ↔
        ∃ p ∈ G, Forces {τ | HS S τ} φ ρ p)) := by
  have hC := Ev.all fun n : ℕ => Ev.all fun φ : Formula n =>
    p1_dc (Q := Q) (n := n) (fun ρ q => Forces {τ | HS S τ} φ ρ q)
  have hD := Ev.all fun n : ℕ => Ev.all fun φ : Formula (n + 1) =>
    p1_dc (Q := Q) (n := n) (fun ρ q => ∃ x, HS S x ∧
      ∀ q' ≤ q, ¬ Forces {τ | HS S τ} φ (Fin.snoc ρ x) q')
  have hS := Ev.all fun n : ℕ => Ev.all fun φ : Formula (n + 1) => Ev.all fun q : Q =>
    p1_sk (Q := Q) (n := n) (fun ρ x => HS S x ∧
      ∀ q' ≤ q, ¬ Forces {τ | HS S τ} φ (Fin.snoc ρ x) q')
  refine (Ev.filt.and (ev_mem.and (ev_eq.and (hC.and (hD.and hS))))).mono ?_
  rintro N G ⟨hG, hM, hE, hC, hD, hS⟩ n φ
  induction φ with
  | mem i j => exact fun ρ hρ => hM _ (hρ i).1 _ (hρ j).1
  | eq i j => exact fun ρ hρ => hE _ (hρ i).1 _ (hρ j).1
  | bot => exact fun ρ hρ => ⟨fun h => h.elim, fun ⟨_, _, h⟩ => h.elim⟩
  | @imp n φ ψ ih1 ih2 =>
    intro ρ hρ
    constructor
    · intro h
      obtain ⟨p, hp, h1 | h1⟩ := hC n φ ρ (fun i => (hρ i).1)
      · obtain ⟨q, hq, h2⟩ := (ih2 ρ hρ).1 (h ((ih1 ρ hρ).2 ⟨p, hp, h1⟩))
        exact ⟨q, hq, fun r hr _ => h2.mono hr⟩
      · exact ⟨p, hp, fun r hr h2 => (h1 r hr h2).elim⟩
    · rintro ⟨p, hp, h⟩ h1
      obtain ⟨q, hq, h2⟩ := (ih1 ρ hρ).1 h1
      obtain ⟨r, hr, h3, h4⟩ := hG.dir p hp q hq
      exact (ih2 ρ hρ).2 ⟨r, hr, h r h3 (h2.mono h4)⟩
  | @all n φ ih =>
    intro ρ hρ
    have hs : ∀ x, x ∈ N → HS S x → ∀ i, (Fin.snoc ρ x : Fin (n + 1) → Name Q) i ∈ N ∧
        HS S ((Fin.snoc ρ x : Fin (n + 1) → Name Q) i) := by
      intro x h1 h2 i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]; exact ⟨h1, h2⟩
      · simp only [Fin.snoc_castSucc]; exact hρ i
    constructor
    · intro h
      obtain ⟨p, hp, h1 | h1⟩ := hD n φ ρ (fun i => (hρ i).1)
      · exfalso
        obtain ⟨x, hx, h2, h3⟩ := hS n φ p ρ (fun i => (hρ i).1) h1
        have h4 : Sat (Vof S N G) φ (Fin.snoc (fun i => val N G (ρ i)) (val N G x)) :=
          h _ ⟨x, hx, h2, rfl⟩
        rw [← p1_val_snoc] at h4
        obtain ⟨q, hq, h5⟩ := (ih _ (hs x hx h2)).1 h4
        obtain ⟨r, hr, h6, h7⟩ := hG.dir p hp q hq
        exact h3 r h6 (h5.mono h7)
      · refine ⟨p, hp, fun x hx => Forces.loc fun q hq => ?_⟩
        by_contra h2
        exact h1 q hq ⟨x, hx, fun r hr h3 => h2 ⟨r, hr, h3⟩⟩
    · rintro ⟨p, hp, h⟩ z ⟨x, hx, h2, rfl⟩
      rw [← p1_val_snoc]
      exact (ih _ (hs x hx h2)).2 ⟨p, hp, h x h2⟩

theorem p1_HS_def (S : Supp Q) (τ : Name Q) : HS S τ ↔
    (∃ e, ∀ g ∈ S.H e, SEq (τ.map g) τ) ∧ ∀ i, HS S (τ.c i) := by
  cases τ; exact Iff.rfl

/-- children of hereditarily symmetric names -/
theorem HS.child {S : Supp Q} {τ : Name Q} (h : HS S τ) (i : τ.I) : HS S (τ.c i) :=
  ((p1_HS_def S τ).1 h).2 i
theorem HS.supp {S : Supp Q} {τ : Name Q} (h : HS S τ) :
    ∃ e, ∀ g ∈ S.H e, SEq (τ.map g) τ := ((p1_HS_def S τ).1 h).1
/-- it is enough to match one direction -/
theorem HS.intro {S : Supp Q} {τ : Name Q} (e : Finset ℕ)
    (h : ∀ g ∈ S.H e, ∀ i : τ.I, ∃ j : τ.I, g (τ.w i) = τ.w j ∧ SEq ((τ.c i).map g) (τ.c j))
    (h' : ∀ i : τ.I, HS S (τ.c i)) : HS S τ := by
  refine (p1_HS_def S τ).2 ⟨⟨e, fun g hg => ?_⟩, h'⟩
  have h2 := h g hg
  have h3 := h g.symm (S.symm_mem e g hg)
  clear h h'
  obtain ⟨ι, σ, p⟩ := τ
  refine (p1_SEq_def _ _).2 ⟨h2, fun j => ?_⟩
  obtain ⟨i, h4, h5⟩ := h3 j
  refine ⟨i, (g.symm_apply_eq.1 h4).symm, ?_⟩
  have h6 := SEq.map g h5
  rw [p1_symm_map] at h6
  exact h6.symm
theorem HS.of_le {S S' : Supp Q} (h : ∀ e, S'.H e ⊆ S.H e) {τ : Name Q} (hτ : HS S τ) :
    HS S' τ := by
  induction τ using p1_ind with
  | h τ ih =>
    obtain ⟨⟨e, h1⟩, h2⟩ := (p1_HS_def S τ).1 hτ
    exact (p1_HS_def S' τ).2 ⟨⟨e, fun g hg => h1 g (h e hg)⟩, fun i => ih i (h2 i)⟩
theorem Vof_transitive (S : Supp Q) (N : Set (Name Q)) (G : Set Q) :
    IsTransitiveModel (Vof S N G) := by
  rintro x _ ⟨τ, h1, h2, rfl⟩ hx
  obtain ⟨i, h3, h4, rfl⟩ := (val_mem _ _ _ _).1 hx
  exact ⟨_, h4, h2.child i, rfl⟩

variable [OrderTop Q]
theorem Filt.top {G : Set Q} (h : Filt G) : (⊤ : Q) ∈ G := by
  obtain ⟨p, hp⟩ := h.ne
  exact h.up p hp _ le_top
theorem map_chk (g : Q ≃o Q) (x : PSet.{0}) : (chk x).map g = chk x := by
  induction x with
  | mk α A ih =>
    show Name.mk α (fun a => (chk (A a)).map g) (fun _ => g ⊤) =
      Name.mk α (fun a => chk (A a)) (fun _ => ⊤)
    simp only [ih, OrderIso.map_top]
theorem map_upr (g : Q ≃o Q) (σ τ : Name Q) : (upr σ τ).map g = upr (σ.map g) (τ.map g) := by
  show Name.mk Bool (fun b => (cond b σ τ).map g) (fun _ => g ⊤) =
    Name.mk Bool (fun b => cond b (σ.map g) (τ.map g)) (fun _ => ⊤)
  have : (fun b => (cond b σ τ).map g) = fun b => cond b (σ.map g) (τ.map g) := by
    funext b; cases b <;> rfl
  rw [this, OrderIso.map_top]
theorem map_pr (g : Q ≃o Q) (σ τ : Name Q) : (pr σ τ).map g = pr (σ.map g) (τ.map g) := by
  simp only [CF.pr, map_upr]
theorem SEq.upr {σ τ σ' τ' : Name Q} (h : SEq σ σ') (h' : SEq τ τ') :
    SEq (upr σ τ) (upr σ' τ') := by
  have h1 : ∀ b : Bool, SEq (cond b σ τ) (cond b σ' τ') := by
    intro b; cases b
    · exact h'
    · exact h
  exact (p1_SEq_def _ _).2 ⟨fun b => ⟨b, rfl, h1 b⟩, fun b => ⟨b, rfl, h1 b⟩⟩
theorem SEq.pr {σ τ σ' τ' : Name Q} (h : SEq σ σ') (h' : SEq τ τ') : SEq (pr σ τ) (pr σ' τ') :=
  SEq.upr (SEq.upr h h) (SEq.upr h h')
theorem HS.chk (S : Supp Q) (x : PSet.{0}) : HS S (chk x) := by
  induction x with
  | mk α A ih =>
    exact (p1_HS_def S _).2 ⟨⟨∅, fun g _ => by rw [map_chk]; exact SEq.refl _⟩, ih⟩
theorem HS.upr {S : Supp Q} {σ τ : Name Q} (h : HS S σ) (h' : HS S τ) : HS S (upr σ τ) := by
  obtain ⟨e, he⟩ := h.supp
  obtain ⟨e', he'⟩ := h'.supp
  refine (p1_HS_def S _).2 ⟨⟨e ∪ e', fun g hg => ?_⟩, fun b => ?_⟩
  · rw [map_upr]
    exact SEq.upr (he g (S.anti _ _ Finset.subset_union_left hg))
      (he' g (S.anti _ _ Finset.subset_union_right hg))
  · cases b
    · exact h'
    · exact h
theorem HS.pr {S : Supp Q} {σ τ : Name Q} (h : HS S σ) (h' : HS S τ) : HS S (pr σ τ) :=
  HS.upr (HS.upr h h) (HS.upr h h')
theorem ev_upr_mem : Ev (fun (N : Set (Name Q)) (_ : Set Q) =>
    ∀ σ ∈ N, ∀ τ ∈ N, upr σ τ ∈ N ∧ pr σ τ ∈ N) := by
  refine ((p1_sk (Q := Q) (n := 2) (fun ρ y => y = upr (ρ 0) (ρ 1))).and
    (p1_sk (Q := Q) (n := 2) (fun ρ y => y = pr (ρ 0) (ρ 1)))).mono ?_
  rintro N G ⟨h1, h2⟩ σ hσ τ hτ
  have hN : ∀ i, (![σ, τ] : Fin 2 → Name Q) i ∈ N := by
    intro i; fin_cases i <;> assumption
  obtain ⟨y, hy, rfl⟩ := h1 ![σ, τ] hN ⟨_, rfl⟩
  obtain ⟨z, hz, rfl⟩ := h2 ![σ, τ] hN ⟨_, rfl⟩
  exact ⟨hy, hz⟩
theorem p1_val_upr {N : Set (Name Q)} {G : Set Q} (hG : Filt G) {σ τ : Name Q} (hσ : σ ∈ N)
    (hτ : τ ∈ N) : val N G (upr σ τ) = {val N G σ, val N G τ} := by
  ext z
  rw [val_mem, ZFSet.mem_pair]
  constructor
  · rintro ⟨b, _, _, rfl⟩
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨true, hG.top, hσ, rfl⟩
    · exact ⟨false, hG.top, hτ, rfl⟩
theorem ev_val_upr : Ev (fun (N : Set (Name Q)) (G : Set Q) =>
    ∀ σ ∈ N, ∀ τ ∈ N, val N G (upr σ τ) = {val N G σ, val N G τ}) :=
  Ev.filt.mono fun _ _ hG _ hσ _ hτ => p1_val_upr hG hσ hτ
theorem ev_val_pr : Ev (fun (N : Set (Name Q)) (G : Set Q) =>
    ∀ σ ∈ N, ∀ τ ∈ N, val N G (pr σ τ) = ZFSet.pair (val N G σ) (val N G τ)) := by
  refine (Ev.filt.and ev_upr_mem).mono ?_
  rintro N G ⟨hG, h⟩ σ hσ τ hτ
  show val N G (upr (upr σ σ) (upr σ τ)) = {{val N G σ}, {val N G σ, val N G τ}}
  rw [p1_val_upr hG (h σ hσ σ hσ).1 (h σ hσ τ hτ).1, p1_val_upr hG hσ hσ, p1_val_upr hG hσ hτ,
    ZFSet.pair_eq_singleton]
/-- all ground natural numbers -/
theorem ev_val_nat : Ev (fun (N : Set (Name Q)) (G : Set Q) => ∀ k : ℕ,
    (CF.chk (PSet.ofNat k) : Name Q) ∈ N ∧
      val N G (CF.chk (PSet.ofNat k)) = ZFSet.mk (PSet.ofNat k)) := by
  refine (Ev.filt.and (Ev.all fun k : ℕ => Ev.const (CF.chk (PSet.ofNat k) : Name Q))).mono ?_
  rintro N G ⟨hG, h⟩ k
  refine ⟨h k, ?_⟩
  induction k with
  | zero =>
    ext z
    rw [val_mem]
    constructor
    · rintro ⟨i, _⟩; exact PEmpty.elim i
    · intro hz; exact (ZFSet.notMem_empty z hz).elim
  | succ k ih =>
    have key : ∀ y : PSet.{0}, (CF.chk y : Name Q) ∈ N → val N G (CF.chk y) = ZFSet.mk y →
        val N G (CF.chk (insert y y)) = insert (ZFSet.mk y) (ZFSet.mk y) := by
      rintro ⟨α, A⟩ hy h1
      ext z
      rw [val_mem, ZFSet.mem_insert_iff, ← h1]
      constructor
      · rintro ⟨i, h2, h3, h4⟩
        cases i with
        | none => exact Or.inl h4
        | some i => exact Or.inr ((val_mem _ _ _ _).2 ⟨i, h2, h3, h4⟩)
      · rintro (h2 | h2)
        · exact ⟨none, hG.top, hy, h2⟩
        · obtain ⟨i, h4, h5, h6⟩ := (val_mem _ _ _ _).1 h2
          exact ⟨some i, h4, h5, h6⟩
    exact key _ (h k) ih
end general1
section general2
variable {Q : Type} [PartialOrder Q]
theorem p2_HS_iff (S : Supp Q) (τ : Name Q) :
    HS S τ ↔ (∃ e, ∀ g ∈ S.H e, SEq (τ.map g) τ) ∧ ∀ i : τ.I, HS S (τ.c i) := by
  cases τ; exact Iff.rfl

omit [PartialOrder Q] in
theorem p2_SEq_iff (σ τ : Name Q) : SEq σ τ ↔
    (∀ i : σ.I, ∃ j : τ.I, σ.w i = τ.w j ∧ SEq (σ.c i) (τ.c j)) ∧
    (∀ j : τ.I, ∃ i : σ.I, σ.w i = τ.w j ∧ SEq (σ.c i) (τ.c j)) := by
  cases σ; cases τ; exact Iff.rfl

theorem HS.map {S : Supp Q} {τ : Name Q} (h : HS S τ) {g : Q ≃o Q} (hg : g ∈ S.H ∅) :
    HS S (τ.map g) := by
  induction τ with
  | mk ι σ p ih =>
    obtain ⟨⟨e, he⟩, hc⟩ := h
    obtain ⟨e', he'⟩ := S.conj g hg e
    refine ⟨⟨e', fun h hh => ?_⟩, fun i => ih i (hc i)⟩
    have h1 := (he _ (he' h hh)).map g
    have h2 : ((g.trans h).trans g.symm).trans g = g.trans h := by
      apply OrderIso.ext; funext q
      simp [OrderIso.trans_apply]
    show SEq (((Name.mk ι σ p).map g).map h) ((Name.mk ι σ p).map g)
    rw [map_map] at h1 ⊢
    rw [h2] at h1
    exact h1

theorem p2_supp {a : Name Q} {g : Q ≃o Q} (h : SEq (a.map g) a) (i : a.I) :
    ∃ j : a.I, g (a.w i) = a.w j ∧ SEq ((a.c i).map g) (a.c j) := by
  cases a; exact h.1 i

theorem p2_HS_congr {S : Supp Q} {σ τ : Name Q} (h : SEq σ τ) (hσ : HS S σ) : HS S τ := by
  induction σ generalizing τ with
  | mk ι σ p ih =>
    obtain ⟨⟨e, he⟩, hc⟩ := hσ
    rw [p2_HS_iff]
    refine ⟨⟨e, fun g hg => (h.symm.map g).trans ((he g hg).trans h)⟩, fun j => ?_⟩
    obtain ⟨i, -, hi⟩ := ((p2_SEq_iff _ _).1 h).2 j
    exact ih i hi (hc i)

def p2_nm (a : Name Q) (R : a.I → Set Q) : Name Q :=
  .mk {x : a.I × Q // x.2 ∈ R x.1} (fun x => a.c x.1.1) (fun x => x.1.2)

structure p2_Good (S : Supp Q) (T : Name Q → Q → Prop) : Prop where
  mono : ∀ x q r, T x q → r ≤ q → T x r
  loc : ∀ x q, (∀ q' ≤ q, ∃ q'' ≤ q', T x q'') → T x q
  congr : ∀ x y q, FEq x y q → T x q → T y q
  supp : ∃ e, ∀ g ∈ S.H e, ∀ x q, T x q → T (x.map g) (g q)

def p2_sep (a : Name Q) (T : Name Q → Q → Prop) : Name Q :=
  p2_nm a (fun i => {r | r ≤ a.w i ∧ T (a.c i) r})

theorem p2_sep_mem {S : Supp Q} {T : Name Q → Q → Prop} (hT : p2_Good S T) (a x : Name Q) (q : Q) :
    FMem x (p2_sep a T) q ↔ FMem x a q ∧ T x q := by
  constructor
  · intro h
    refine ⟨fun q' hq' => ?_, hT.loc _ _ fun q' hq' => ?_⟩
    · obtain ⟨q'', h1, ⟨⟨i, r⟩, hr⟩, h2, h3⟩ := h q' hq'
      exact ⟨q'', h1, i, le_trans h2 hr.1, h3⟩
    · obtain ⟨q'', h1, ⟨⟨i, r⟩, hr⟩, h2, h3⟩ := h q' hq'
      exact ⟨q'', h1, hT.congr _ _ _ (FEq.symm h3) (hT.mono _ _ _ hr.2 h2)⟩
  · rintro ⟨h, h'⟩ q' hq'
    obtain ⟨q'', h1, i, h2, h3⟩ := h q' hq'
    exact ⟨q'', h1, ⟨(i, q''), h2, hT.congr _ _ _ h3 (hT.mono _ _ _ h' (h1.trans hq'))⟩, le_rfl, h3⟩

theorem p2_sep_HS {S : Supp Q} {T : Name Q → Q → Prop} (hT : p2_Good S T) {a : Name Q}
    (ha : HS S a) : HS S (p2_sep a T) := by
  obtain ⟨e, he⟩ := hT.supp
  obtain ⟨e', he'⟩ := ha.supp
  refine HS.intro (e ∪ e') (fun g hg => ?_) (fun x => ha.child x.1.1)
  rintro ⟨⟨i, r⟩, hr⟩
  obtain ⟨j, h1, h2⟩ := p2_supp (he' g (S.anti _ _ Finset.subset_union_right hg)) i
  refine ⟨⟨(j, g r), ?_, ?_⟩, rfl, h2⟩
  · show g r ≤ a.w j
    rw [← h1]; exact g.monotone hr.1
  · exact hT.congr _ _ _ (h2.feq _) (he g (S.anti _ _ Finset.subset_union_left hg) _ _ hr.2)

theorem p2_forces_map {S : Supp Q} {g : Q ≃o Q} (hg : g ∈ S.H ∅) {n : ℕ} {φ : Formula n}
    {ρ ρ' : Fin n → Name Q} {q : Q} (h : Forces {τ | HS S τ} φ ρ q)
    (h' : ∀ i, SEq ((ρ i).map g) (ρ' i)) : Forces {τ | HS S τ} φ ρ' (g q) :=
  (Forces.map (K := {τ | HS S τ}) g (fun _ hτ => HS.map (S := S) hτ hg)
    (fun _ hτ => HS.map (S := S) hτ (S.symm_mem _ _ hg)) h).congr (fun i => (h' i).feq _)

omit [PartialOrder Q] in
theorem p2_snoc {n : ℕ} (R : Name Q → Name Q → Prop) {ρ ρ' : Fin n → Name Q} {x x' : Name Q}
    (h : ∀ i, R (ρ i) (ρ' i)) (hx : R x x') :
    ∀ i, R ((Fin.snoc ρ x : Fin (n+1) → Name Q) i) ((Fin.snoc ρ' x' : Fin (n+1) → Name Q) i) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using hx
  · simpa using h j

theorem p2_supp_fin {S : Supp Q} {n : ℕ} {σ : Fin n → Name Q} (h : ∀ i, HS S (σ i)) :
    ∃ e, ∀ g ∈ S.H e, ∀ i, SEq ((σ i).map g) (σ i) := by
  choose e he using fun i => (h i).supp
  exact ⟨Finset.univ.biUnion e, fun g hg i =>
    he i g (S.anti _ _ (Finset.subset_biUnion_of_mem e (Finset.mem_univ i)) hg)⟩

theorem p2_good_forces {S : Supp Q} {n : ℕ} (φ : Formula (n+1)) {σ : Fin n → Name Q}
    (h : ∀ i, HS S (σ i)) :
    p2_Good S (fun x q => Forces {τ | HS S τ} φ (Fin.snoc σ x) q) where
  mono _ _ _ h hr := Forces.mono h hr
  loc _ _ h := Forces.loc h
  congr x y q hxy hx := Forces.congr hx (p2_snoc (fun a b => FEq a b q) (fun i => FEq.refl _ _) hxy)
  supp := by
    obtain ⟨e, he⟩ := p2_supp_fin h
    exact ⟨e, fun g hg x q hx => p2_forces_map (S.anti _ _ (Finset.empty_subset e) hg) hx
      (p2_snoc (fun a b => SEq (a.map g) b) (he g hg) (SEq.refl _))⟩

theorem p2_good_mem {S : Supp Q} {b : Name Q} (h : HS S b) :
    p2_Good S (fun x q => FMem x b q) where
  mono _ _ _ h hr := FMem.mono h hr
  loc _ _ h := FMem.loc h
  congr x y q hxy hx := FMem.congr hx hxy (FEq.refl _ _)
  supp := by
    obtain ⟨e, he⟩ := h.supp
    exact ⟨e, fun g hg x q hx => (FMem.map g hx).congr (FEq.refl _ _) ((he g hg).feq _)⟩

def p2_s2 {n : ℕ} (σ : Fin n → Name Q) (x y : Name Q) : Fin (n+2) → Name Q :=
  Fin.snoc (Fin.snoc σ x : Fin (n+1) → Name Q) y

/-- forcing of a value of a replacement instance -/
def p2_rT (S : Supp Q) {n : ℕ} (φ : Formula (n+2)) (a : Name Q) (σ : Fin n → Name Q)
    (y : Name Q) (q : Q) : Prop :=
  ∀ q' ≤ q, ∃ q'' ≤ q', ∃ i : a.I, q'' ≤ a.w i ∧ Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) y) q''

theorem p2_good_rT {S : Supp Q} {n : ℕ} (φ : Formula (n+2)) {a : Name Q} (ha : HS S a)
    {σ : Fin n → Name Q} (h : ∀ i, HS S (σ i)) : p2_Good S (p2_rT S φ a σ) where
  mono _ _ _ h hr := fun q' hq' => h q' (hq'.trans hr)
  loc _ _ h := fun q' hq' => by
    obtain ⟨r, hr, h1⟩ := h q' hq'
    obtain ⟨r', hr', h2⟩ := h1 r le_rfl
    exact ⟨r', hr'.trans hr, h2⟩
  congr x y q hxy hx := fun q' hq' => by
    obtain ⟨r, hr, i, h1, h2⟩ := hx q' hq'
    exact ⟨r, hr, i, h1, Forces.congr h2 (p2_snoc (fun a b => FEq a b r)
      (fun i => FEq.refl _ _) (hxy.mono (hr.trans hq')))⟩
  supp := by
    obtain ⟨e, he⟩ := p2_supp_fin h
    obtain ⟨e', he'⟩ := ha.supp
    refine ⟨e ∪ e', fun g hg x q hx q' hq' => ?_⟩
    obtain ⟨r, hr, i, h1, h2⟩ := hx (g.symm q') (by
      rw [← g.symm_apply_apply q]; exact g.symm.monotone hq')
    obtain ⟨j, h3, h4⟩ := p2_supp (he' g (S.anti _ _ Finset.subset_union_right hg)) i
    refine ⟨g r, ?_, j, ?_, p2_forces_map (S.anti _ _ (Finset.empty_subset _) hg) h2 ?_⟩
    · rw [← g.apply_symm_apply q']; exact g.monotone hr
    · rw [← h3]; exact g.monotone h1
    · exact p2_snoc (fun a b => SEq (a.map g) b) (p2_snoc (fun a b => SEq (a.map g) b)
        (he g (S.anti _ _ Finset.subset_union_left hg)) h4) (SEq.refl _)

theorem p2_sk {n : ℕ} (R : Name Q → Name Q → (Fin n → Name Q) → Name Q → Prop) :
    Ev (fun N (_ : Set Q) => ∀ a ∈ N, ∀ b ∈ N, ∀ σ : Fin n → Name Q, (∀ i, σ i ∈ N) →
      (∃ y, R a b σ y) → ∃ y ∈ N, R a b σ y) :=
  (Ev.sk (fun l y => ∃ a b σ, l = a :: b :: List.ofFn σ ∧ R a b σ y)).mono
    fun N G h a ha b hb σ hσ ⟨y, hy⟩ => by
    obtain ⟨y, hy, a', b', σ', h1, h2⟩ := h (a :: b :: List.ofFn σ) (by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact hσ i) ⟨y, a, b, σ, rfl, hy⟩
    simp only [List.cons.injEq] at h1
    obtain ⟨rfl, rfl, h1⟩ := h1
    obtain rfl := List.ofFn_injective h1
    exact ⟨y, hy, h2⟩

theorem p2_dc {n : ℕ} (E : Name Q → Name Q → (Fin n → Name Q) → Q → Prop) :
    Ev (fun N (G : Set Q) => ∀ a ∈ N, ∀ b ∈ N, ∀ σ : Fin n → Name Q, (∀ i, σ i ∈ N) →
      ∃ p ∈ G, E a b σ p ∨ ∀ q ≤ p, ¬ E a b σ q) :=
  (Ev.dc (fun l y => ∃ a b σ, l = a :: b :: List.ofFn σ ∧ E a b σ y)).mono
    fun N G h a ha b hb σ hσ => by
    obtain ⟨p, hp, h1⟩ := h (a :: b :: List.ofFn σ) (by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact hσ i)
    refine ⟨p, hp, ?_⟩
    rcases h1 with ⟨a', b', σ', h1, h2⟩ | h1
    · simp only [List.cons.injEq] at h1
      obtain ⟨rfl, rfl, h1⟩ := h1
      obtain rfl := List.ofFn_injective h1
      exact Or.inl h2
    · exact Or.inr fun q hq h2 => h1 q hq ⟨a, b, σ, rfl, h2⟩

omit [PartialOrder Q] in
theorem p2_val_snoc (N : Set (Name Q)) (G : Set Q) {n : ℕ} (σ : Fin n → Name Q) (x : Name Q) :
    (fun i => val N G ((Fin.snoc σ x : Fin (n+1) → Name Q) i)) =
      Fin.snoc (fun i => val N G (σ i)) (val N G x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

omit [PartialOrder Q] in
theorem p2_snoc_all {n : ℕ} (P : Name Q → Prop) {σ : Fin n → Name Q} {x : Name Q}
    (h : ∀ i, P (σ i)) (hx : P x) : ∀ i, P ((Fin.snoc σ x : Fin (n+1) → Name Q) i) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using hx
  · simpa using h j
variable [OrderTop Q]

omit [OrderTop Q] in
theorem p2_ax_ext (S : Supp Q) (N : Set (Name Q)) (G : Set Q) : ∀ x ∈ Vof S N G, ∀ y ∈ Vof S N G,
    (∀ z ∈ Vof S N G, z ∈ x ↔ z ∈ y) → x = y := by
  intro x hx y hy h
  apply ZFSet.ext
  intro z
  exact ⟨fun hz => (h z (Vof_transitive S N G hx hz)).1 hz,
    fun hz => (h z (Vof_transitive S N G hy hz)).2 hz⟩

theorem p2_ax_pair (S : Supp Q) : Ev (fun N G => ∀ x ∈ Vof S N G, ∀ y ∈ Vof S N G,
    ∃ u ∈ Vof S N G, ∀ z ∈ Vof S N G, z ∈ u ↔ z = x ∨ z = y) := by
  refine (ev_upr_mem.and ev_val_upr).mono ?_
  rintro N G ⟨h1, h2⟩ _ ⟨x, hx, hx', rfl⟩ _ ⟨y, hy, hy', rfl⟩
  refine ⟨_, ⟨_, (h1 x hx y hy).1, HS.upr hx' hy', rfl⟩, fun z _ => ?_⟩
  rw [h2 x hx y hy, ZFSet.mem_pair]

def p2_U (a : Name Q) : Name Q :=
  .mk {x : ((i : a.I) × (a.c i).I) × Q // x.2 ≤ a.w x.1.1 ∧ x.2 ≤ (a.c x.1.1).w x.1.2}
    (fun x => (a.c x.1.1.1).c x.1.1.2) (fun x => x.1.2)

omit [OrderTop Q] in
theorem p2_U_HS {S : Supp Q} {a : Name Q} (ha : HS S a) : HS S (p2_U a) := by
  obtain ⟨e, he⟩ := ha.supp
  refine HS.intro e (fun g hg => ?_) (fun x => (ha.child _).child _)
  rintro ⟨⟨⟨i, j⟩, q⟩, h1, h2⟩
  obtain ⟨i', h3, h4⟩ := p2_supp (he g hg) i
  have h5 : ∃ j' : (a.c i').I, g ((a.c i).w j) = (a.c i').w j' ∧
      SEq (((a.c i).c j).map g) ((a.c i').c j') := by
    clear h1 h2 h3
    generalize a.c i = u at *
    cases u
    generalize a.c i' = v at *
    cases v
    exact h4.1 j
  obtain ⟨j', h6, h7⟩ := h5
  refine ⟨⟨(⟨i', j'⟩, g q), ?_, ?_⟩, rfl, h7⟩
  · show g q ≤ a.w i'
    rw [← h3]; exact g.monotone h1
  · show g q ≤ (a.c i').w j'
    rw [← h6]; exact g.monotone h2

theorem p2_ax_union [Countable Q] (S : Supp Q) : Ev (fun N G => ∀ x ∈ Vof S N G,
    ∃ u ∈ Vof S N G, ∀ z ∈ Vof S N G, z ∈ u ↔ ∃ w ∈ Vof S N G, w ∈ x ∧ z ∈ w) := by
  refine ((Ev.filt.and (p2_sk (n := 0) (fun a _ _ y => y = p2_U a))).and (Ev.all fun q : Q =>
    p2_sk (n := 0) (fun a y _ b => ∃ i, b = a.c i ∧ ∃ j, (a.c i).c j = y ∧ q ≤ a.w i ∧
      q ≤ (a.c i).w j))).mono ?_
  rintro N G ⟨⟨hf, h1⟩, h2⟩ _ ⟨a, ha, ha', rfl⟩
  obtain ⟨_, hU, rfl⟩ := h1 a ha a ha Fin.elim0 (fun i => i.elim0) ⟨_, rfl⟩
  refine ⟨_, ⟨_, hU, p2_U_HS ha', rfl⟩, fun z _ => ?_⟩
  constructor
  · intro hz
    obtain ⟨⟨⟨⟨i, j⟩, q⟩, h3, h4⟩, h5, h6, rfl⟩ := (val_mem _ _ _ _).1 hz
    obtain ⟨_, h7, i', rfl, j', h8, h9, h10⟩ := h2 q a ha _ h6 Fin.elim0 (fun i => i.elim0)
      ⟨_, i, rfl, j, rfl, h3, h4⟩
    refine ⟨val N G (a.c i'), ⟨_, h7, ha'.child _, rfl⟩,
      (val_mem _ _ _ _).2 ⟨i', hf.up q h5 _ h9, h7, rfl⟩,
      (val_mem _ _ _ _).2 ⟨j', hf.up q h5 _ h10, ?_, ?_⟩⟩
    · rw [h8]; exact h6
    · rw [h8]
  · rintro ⟨w, -, hw, hz⟩
    obtain ⟨i, h3, h4, rfl⟩ := (val_mem _ _ _ _).1 hw
    obtain ⟨j, h5, h6, rfl⟩ := (val_mem _ _ _ _).1 hz
    obtain ⟨q, hq, h7, h8⟩ := hf.dir _ h3 _ h5
    exact (val_mem _ _ _ _).2 ⟨⟨(⟨i, j⟩, q), h7, h8⟩, hq, h6, rfl⟩

def p2_pw (S : Supp Q) (a : Name Q) : Name Q :=
  .mk {R : a.I → Set Q // (∀ i, ∀ r ∈ R i, r ≤ a.w i) ∧ HS S (p2_nm a R)}
    (fun R => p2_nm a R.1) (fun _ => ⊤)

theorem p2_pw_HS {S : Supp Q} {a : Name Q} (ha : HS S a) : HS S (p2_pw S a) := by
  obtain ⟨e, he⟩ := ha.supp
  refine HS.intro e (fun g hg => ?_) (fun R => R.2.2)
  rintro ⟨R, hR, hR'⟩
  have h0 : SEq ((p2_nm a R).map g) (p2_nm a (fun j => {q | ∃ i, SEq ((a.c i).map g) (a.c j) ∧
      g (a.w i) = a.w j ∧ g.symm q ∈ R i})) := by
    constructor
    · rintro ⟨⟨i, q⟩, hq⟩
      obtain ⟨j, h1, h2⟩ := p2_supp (he g hg) i
      refine ⟨⟨(j, g q), i, h2, h1, ?_⟩, rfl, h2⟩
      show g.symm (g q) ∈ R i
      rw [g.symm_apply_apply]; exact hq
    · rintro ⟨⟨j, q⟩, i, h1, h2, h3⟩
      exact ⟨⟨(i, g.symm q), h3⟩, g.apply_symm_apply q, h1⟩
  refine ⟨⟨_, ?_, p2_HS_congr h0 (HS.map hR' (S.anti _ _ (Finset.empty_subset e) hg))⟩,
    g.map_top, h0⟩
  rintro j q ⟨i, h1, h2, h3⟩
  rw [← h2, ← g.apply_symm_apply q]
  exact g.monotone (hR _ _ h3)

theorem p2_ax_pow [Countable Q] (S : Supp Q) : Ev (fun N G => ∀ x ∈ Vof S N G,
    ∃ p ∈ Vof S N G, ∀ z ∈ Vof S N G, z ∈ p ↔ ∀ w ∈ Vof S N G, w ∈ z → w ∈ x) := by
  refine ((Ev.filt.and (p2_sk (n := 0) (fun a _ _ y => y = p2_pw S a))).and
    (ev_mem.and (ev_sat S))).mono ?_
  rintro N G ⟨⟨hf, h1⟩, hm, hs⟩ _ ⟨a, ha, ha', rfl⟩
  obtain ⟨_, hU, rfl⟩ := h1 a ha a ha Fin.elim0 (fun i => i.elim0) ⟨_, rfl⟩
  refine ⟨_, ⟨_, hU, p2_pw_HS ha', rfl⟩, ?_⟩
  rintro _ ⟨x, hx, hx', rfl⟩
  constructor
  · intro hz w _ hw
    obtain ⟨⟨R, hR, hR'⟩, -, h4, h5⟩ := (val_mem _ _ _ _).1 hz
    rw [h5] at hw
    obtain ⟨⟨⟨i, q⟩, hq⟩, h6, h7, rfl⟩ := (val_mem _ _ _ _).1 hw
    exact (val_mem _ _ _ _).2 ⟨i, hf.up q h6 _ (hR _ _ hq), h7, rfl⟩
  · intro h
    have h2 : Sat (Vof S N G) (.all (.imp (.mem 2 1) (.mem 2 0)) : Formula 2)
        (fun i => val N G ((![a, x] : Fin 2 → Name Q) i)) := fun w hw hw' => h w hw hw'
    obtain ⟨p, hp, h3⟩ := (hs 2 _ ![a, x] (by
      intro i
      fin_cases i
      · exact ⟨ha, ha'⟩
      · exact ⟨hx, hx'⟩)).1 h2
    have h4 : ∀ w, HS S w → ∀ q ≤ p, FMem w x q → FMem w a q := fun w hw q hq h => h3 w hw q hq h
    refine (hm x hx _ hU).2 ⟨p, hp, fun q hq => ⟨q, le_rfl, ⟨fun i => {r | r ≤ a.w i ∧
      FMem (a.c i) x r}, fun i r hr => hr.1, p2_sep_HS (p2_good_mem hx') ha'⟩, le_top, ?_⟩⟩
    show FEq x (p2_sep a (fun y r => FMem y x r)) q
    rw [FEq_iff]
    refine ⟨fun i q' hq' hi => ?_, fun i q' hq' hi => ?_⟩
    · have := FMem.child x i hi
      exact (p2_sep_mem (p2_good_mem hx') _ _ _).2 ⟨h4 _ (hx'.child i) _ (hq'.trans hq) this, this⟩
    · exact FMem.mono i.2.2 hi

def p2_om : Name Q := .mk ℕ (fun k => chk (PSet.ofNat k)) (fun _ => ⊤)

theorem p2_om_HS (S : Supp Q) : HS S (p2_om : Name Q) := by
  refine HS.intro ∅ (fun g _ i => ⟨i, g.map_top, ?_⟩) (fun i => HS.chk _ _)
  show SEq ((chk (PSet.ofNat i)).map g) (chk (PSet.ofNat i))
  rw [map_chk]; exact SEq.refl _

theorem p2_ax_inf (S : Supp Q) : Ev (fun N G => (∃ e ∈ Vof S N G, ∀ z ∈ Vof S N G, z ∉ e) ∧
    ∃ w ∈ Vof S N G, (∃ e ∈ Vof S N G, (∀ z ∈ Vof S N G, z ∉ e) ∧ e ∈ w) ∧
    (∀ x ∈ Vof S N G, x ∈ w → ∃ s ∈ Vof S N G, (∀ z ∈ Vof S N G, z ∈ s ↔ z ∈ x ∨ z = x) ∧ s ∈ w)) := by
  refine (Ev.filt.and (ev_val_nat.and (Ev.const p2_om))).mono ?_
  rintro N G ⟨hf, hn, ho⟩
  have hV : ∀ k, ZFSet.mk (PSet.ofNat k) ∈ Vof S N G := fun k =>
    ⟨_, (hn k).1, HS.chk _ _, (hn k).2.symm⟩
  have hw : ∀ z, z ∈ val N G p2_om ↔ ∃ k, z = ZFSet.mk (PSet.ofNat k) := by
    intro z
    rw [val_mem]
    constructor
    · rintro ⟨k, -, -, rfl⟩; exact ⟨k, (hn k).2⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, hf.top, (hn k).1, (hn k).2.symm⟩
  have h0 : ∀ z ∈ Vof S N G, z ∉ ZFSet.mk (PSet.ofNat 0) := fun z _ => ZFSet.notMem_empty z
  refine ⟨⟨_, hV 0, h0⟩, _, ⟨_, ho, p2_om_HS S, rfl⟩, ⟨_, hV 0, h0, (hw _).2 ⟨0, rfl⟩⟩, ?_⟩
  intro x _ hx
  obtain ⟨k, rfl⟩ := (hw x).1 hx
  refine ⟨_, hV (k+1), fun z _ => ?_, (hw _).2 ⟨k+1, rfl⟩⟩
  have : ZFSet.mk (PSet.ofNat (k+1)) =
    insert (ZFSet.mk (PSet.ofNat k)) (ZFSet.mk (PSet.ofNat k)) := rfl
  rw [this, ZFSet.mem_insert_iff, or_comm]

omit [OrderTop Q] in
theorem p2_ax_reg (S : Supp Q) (N : Set (Name Q)) (G : Set Q) :
    ∀ x ∈ Vof S N G, (∃ y ∈ Vof S N G, y ∈ x) →
      ∃ y ∈ Vof S N G, y ∈ x ∧ ¬ ∃ z ∈ Vof S N G, z ∈ y ∧ z ∈ x := by
  rintro x hx ⟨y, -, hy⟩
  obtain ⟨z, hz, h⟩ := ZFSet.regularity x (by rintro rfl; exact ZFSet.notMem_empty _ hy)
  refine ⟨z, Vof_transitive S N G hx hz, hz, ?_⟩
  rintro ⟨u, -, h1, h2⟩
  have : u ∈ x ∩ z := ZFSet.mem_inter.2 ⟨h2, h1⟩
  rw [h] at this
  exact ZFSet.notMem_empty _ this
omit [OrderTop Q] in
theorem p2_ax_sep [Countable Q] (S : Supp Q) : Ev (fun N G => ∀ (n : ℕ) (φ : Formula (n + 1))
    (ρ : Fin n → ZFSet.{0}), (∀ i : Fin n, ρ i ∈ Vof S N G) →
    ∀ a ∈ Vof S N G, ∃ b ∈ Vof S N G, ∀ x ∈ Vof S N G,
      x ∈ b ↔ x ∈ a ∧ Sat (Vof S N G) φ (Fin.snoc ρ x)) := by
  refine Ev.all fun n => Ev.all fun φ => ?_
  refine ((ev_mem.and (ev_sat S)).and (Ev.filt.and (p2_sk (n := n) (fun a _ σ y =>
    y = p2_sep a (fun x q => Forces {τ | HS S τ} φ (Fin.snoc σ x) q))))).mono ?_
  rintro N G ⟨⟨hm, hs⟩, hf, hc⟩ ρ hρ _ ⟨a, ha, ha', rfl⟩
  choose σ hσ hσ' hσv using hρ
  obtain rfl : ρ = fun i => val N G (σ i) := funext hσv
  have hg := p2_good_forces (S := S) φ hσ'
  obtain ⟨_, hy, rfl⟩ := hc a ha a ha σ hσ ⟨_, rfl⟩
  refine ⟨_, ⟨_, hy, p2_sep_HS hg ha', rfl⟩, ?_⟩
  rintro _ ⟨x, hx, hx', rfl⟩
  rw [hm x hx _ hy, hm x hx a ha, ← p2_val_snoc, hs _ φ _ (p2_snoc_all (fun τ => τ ∈ N ∧ HS S τ)
    (fun i => ⟨hσ i, hσ' i⟩) ⟨hx, hx'⟩)]
  constructor
  · rintro ⟨p, hp, h⟩
    rw [p2_sep_mem hg] at h
    exact ⟨⟨p, hp, h.1⟩, p, hp, h.2⟩
  · rintro ⟨⟨p, hp, h⟩, q, hq, h'⟩
    obtain ⟨r, hr, h1, h2⟩ := hf.dir p hp q hq
    exact ⟨r, hr, (p2_sep_mem hg _ _ _).2 ⟨FMem.mono h h1, Forces.mono h' h2⟩⟩

open Classical in
/-- a chosen witness -/
noncomputable def p2_Y (S : Supp Q) {n : ℕ} (φ : Formula (n+2)) (a : Name Q) (σ : Fin n → Name Q)
    (i : a.I) (q : Q) : Name Q :=
  if h : ∃ y, HS S y ∧ Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) y) q then h.choose else chk ∅

theorem p2_Y_HS (S : Supp Q) {n : ℕ} (φ : Formula (n+2)) (a : Name Q) (σ : Fin n → Name Q)
    (i : a.I) (q : Q) : HS S (p2_Y S φ a σ i q) := by
  unfold p2_Y
  split
  · next h => exact h.choose_spec.1
  · exact HS.chk _ _

theorem p2_Y_spec (S : Supp Q) {n : ℕ} (φ : Formula (n+2)) (a : Name Q) (σ : Fin n → Name Q)
    (i : a.I) (q : Q) (h : ∃ y, HS S y ∧ Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) y) q) :
    Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) (p2_Y S φ a σ i q)) q := by
  unfold p2_Y
  rw [dif_pos h]
  exact h.choose_spec.2

/-- a symmetric name collecting all the witnesses -/
noncomputable def p2_B (S : Supp Q) {n : ℕ} (φ : Formula (n+2)) (a : Name Q)
    (σ : Fin n → Name Q) : Name Q :=
  .mk ({g : Q ≃o Q // g ∈ S.H ∅} × a.I × Q) (fun x => (p2_Y S φ a σ x.2.1 x.2.2).map x.1.1)
    (fun _ => ⊤)

theorem p2_B_HS (S : Supp Q) {n : ℕ} (φ : Formula (n+2)) (a : Name Q) (σ : Fin n → Name Q) :
    HS S (p2_B S φ a σ) := by
  refine HS.intro ∅ ?_ (fun x => HS.map (p2_Y_HS S φ a σ _ _) x.1.2)
  rintro g hg ⟨⟨h, hh⟩, i, q⟩
  refine ⟨(⟨h.trans g, S.trans_mem _ _ hh _ hg⟩, i, q), g.map_top, ?_⟩
  show SEq (((p2_Y S φ a σ i q).map h).map g) ((p2_Y S φ a σ i q).map (h.trans g))
  rw [map_map]; exact SEq.refl _

theorem p2_B_mem (S : Supp Q) {n : ℕ} (φ : Formula (n+2)) (a : Name Q) (σ : Fin n → Name Q)
    (i : a.I) (q r : Q) : FMem (p2_Y S φ a σ i q) (p2_B S φ a σ) r := by
  have := FMem.child (p2_B S φ a σ) (⟨OrderIso.refl Q, S.refl_mem _⟩, i, q) (q := r) le_top
  have h2 : (p2_B S φ a σ).c (⟨OrderIso.refl Q, S.refl_mem _⟩, i, q) = p2_Y S φ a σ i q :=
    map_refl _
  rwa [h2] at this

theorem p2_ax_repl [Countable Q] (S : Supp Q) : Ev (fun N G => ∀ (n : ℕ) (φ : Formula (n + 2))
    (ρ : Fin n → ZFSet.{0}), (∀ i : Fin n, ρ i ∈ Vof S N G) →
    ∀ a ∈ Vof S N G,
      (∀ x ∈ Vof S N G, x ∈ a → ∀ y₁ ∈ Vof S N G, ∀ y₂ ∈ Vof S N G,
        Sat (Vof S N G) φ (Fin.snoc (Fin.snoc ρ x) y₁) →
        Sat (Vof S N G) φ (Fin.snoc (Fin.snoc ρ x) y₂) → y₁ = y₂) →
      ∃ b ∈ Vof S N G, ∀ y ∈ Vof S N G, y ∈ b ↔ ∃ x ∈ Vof S N G, x ∈ a ∧
        Sat (Vof S N G) φ (Fin.snoc (Fin.snoc ρ x) y)) := by
  refine Ev.all fun n => Ev.all fun φ => ?_
  refine (((ev_mem.and (ev_sat S)).and (Ev.filt.and (p2_sk (n := n) (fun a _ σ y =>
    y = p2_sep (p2_B S φ a σ) (p2_rT S φ a σ))))).and
    ((p2_dc (n := n) (fun a y σ q => ∃ i, q ≤ a.w i ∧
      Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) y) q)).and
    ((Ev.all fun q : Q => p2_sk (n := n) (fun a y σ x => ∃ i, x = a.c i ∧ q ≤ a.w i ∧
      Forces {τ | HS S τ} φ (p2_s2 σ (a.c i) y) q)).and
    (Ev.all fun q : Q => p2_sk (n := n) (fun a x σ y => HS S y ∧
      Forces {τ | HS S τ} φ (p2_s2 σ x y) q ∧ FMem y (p2_B S φ a σ) q))))).mono ?_
  rintro N G ⟨⟨⟨hm, hs⟩, hf, hc⟩, hd, hk1, hk2⟩ ρ hρ _ ⟨a, ha, ha', rfl⟩ hfun
  choose σ hσ hσ' hσv using hρ
  obtain rfl : ρ = fun i => val N G (σ i) := funext hσv
  have hg := p2_good_rT (S := S) φ ha' hσ'
  have hS : ∀ x ∈ N, HS S x → ∀ y ∈ N, HS S y → (Sat (Vof S N G) φ
      (Fin.snoc (Fin.snoc (fun i => val N G (σ i)) (val N G x)) (val N G y)) ↔
      ∃ p ∈ G, Forces {τ | HS S τ} φ (p2_s2 σ x y) p) := by
    intro x hx hx' y hy hy'
    have h := hs _ φ (p2_s2 σ x y) (p2_snoc_all (fun τ => τ ∈ N ∧ HS S τ)
      (p2_snoc_all (fun τ => τ ∈ N ∧ HS S τ) (fun i => ⟨hσ i, hσ' i⟩) ⟨hx, hx'⟩) ⟨hy, hy'⟩)
    have h' : (fun i => val N G (p2_s2 σ x y i)) =
        Fin.snoc (Fin.snoc (fun i => val N G (σ i)) (val N G x)) (val N G y) := by
      unfold p2_s2
      rw [p2_val_snoc, p2_val_snoc]
    rw [h'] at h
    exact h
  obtain ⟨_, hy, rfl⟩ := hc a ha a ha σ hσ ⟨_, rfl⟩
  refine ⟨_, ⟨_, hy, p2_sep_HS hg (p2_B_HS S φ a σ), rfl⟩, ?_⟩
  rintro _ ⟨y, hy1, hy2, rfl⟩
  rw [hm y hy1 _ hy]
  constructor
  · rintro ⟨p, hp, h⟩
    have hT := ((p2_sep_mem hg _ _ _).1 h).2
    obtain ⟨p', hp', h1 | h1⟩ := hd a ha y hy1 σ hσ
    · obtain ⟨i, h1, h2⟩ := h1
      obtain ⟨_, hx, j, rfl, h3, h4⟩ := hk1 p' a ha y hy1 σ hσ ⟨_, i, rfl, h1, h2⟩
      refine ⟨val N G (a.c j), ⟨_, hx, ha'.child j, rfl⟩,
        (val_mem _ _ _ _).2 ⟨j, hf.up _ hp' _ h3, hx, rfl⟩, ?_⟩
      exact (hS _ hx (ha'.child j) _ hy1 hy2).2 ⟨p', hp', h4⟩
    · obtain ⟨r, -, hr1, hr2⟩ := hf.dir p hp p' hp'
      obtain ⟨r', hr', i, h2, h3⟩ := hT r hr1
      exact absurd ⟨i, h2, h3⟩ (h1 r' (hr'.trans hr2))
  · rintro ⟨x, -, hxa, hsat⟩
    obtain ⟨i, h1, h2, rfl⟩ := (val_mem _ _ _ _).1 hxa
    obtain ⟨q, hq, h3⟩ := (hS _ h2 (ha'.child i) _ hy1 hy2).1 hsat
    obtain ⟨p, hp, h4, h5⟩ := hf.dir _ h1 _ hq
    have h6 := p2_Y_spec S φ a σ i p ⟨y, hy2, Forces.mono h3 h5⟩
    obtain ⟨y', h7, h8, h9, h10⟩ := hk2 p a ha _ h2 σ hσ
      ⟨_, p2_Y_HS S φ a σ i p, h6, p2_B_mem S φ a σ i p p⟩
    have h11 := hfun _ ⟨_, h2, ha'.child i, rfl⟩ hxa _ ⟨y, hy1, hy2, rfl⟩ _ ⟨y', h7, h8, rfl⟩ hsat
      ((hS _ h2 (ha'.child i) _ h7 h8).2 ⟨p, hp, h9⟩)
    rw [← hm y hy1 _ hy, h11, hm y' h7 _ hy]
    exact ⟨p, hp, (p2_sep_mem hg _ _ _).2 ⟨h10, fun q' hq' =>
      ⟨q', le_rfl, i, hq'.trans h4, Forces.mono h9 hq'⟩⟩⟩

omit [OrderTop Q] in
theorem ev_ZF [Countable Q] [OrderTop Q] (S : Supp Q) :
    Ev (fun N G => ModelsZF (Vof S N G)) := by
  refine (((p2_ax_pair S).and ((p2_ax_union S).and (p2_ax_pow S))).and
    ((p2_ax_inf S).and ((p2_ax_sep S).and (p2_ax_repl S)))).mono ?_
  rintro N G ⟨⟨h1, h2, h3⟩, ⟨h0, h4⟩, h5, h6⟩
  exact ⟨p2_ax_ext S N G, h0, h1, h2, h3, h4, p2_ax_reg S N G, h5, h6⟩
end general2
theorem p3_single_apply (x y : ℕ × ℕ) (b : Bool) :
    (single x b).1 y = if y = x then some b else none := rfl
theorem p3_single_self (x : ℕ × ℕ) (b : Bool) : (single x b).1 x = some b := if_pos rfl
theorem p3_le_single (q : Cond) (x : ℕ × ℕ) (b : Bool) : q ≤ single x b ↔ q.1 x = some b := by
  constructor
  · intro h; exact h x b (p3_single_self x b)
  · intro h y c hy
    rw [p3_single_apply] at hy
    split_ifs at hy with h1
    rw [h1, h, hy]
theorem p3_join_apply (p q : Cond) (x : ℕ × ℕ) :
    (join p q).1 x = (p.1 x).orElse (fun _ => q.1 x) := rfl
theorem p3_join_left (p q : Cond) : join p q ≤ p := by
  intro x b h; rw [p3_join_apply, h]; rfl
theorem p3_join_right (p q : Cond)
    (h : ∀ x b c, p.1 x = some b → q.1 x = some c → b = c) : join p q ≤ q := by
  intro x c hc; rw [p3_join_apply]
  cases hp : p.1 x with
  | none => exact hc
  | some b => rw [h x b c hp hc]; rfl
theorem p3_fresh_col (p : Cond) : ∃ K, ∀ n k, K < k → p.1 (n, k) = none := by
  obtain ⟨K, hK⟩ := (p.2.image Prod.snd).bddAbove
  refine ⟨K, fun n k h => ?_⟩
  by_contra h'
  exact absurd (hK ⟨(n, k), h', rfl⟩) (not_le.2 h)
theorem p3_fresh_row (p : Cond) : ∃ K, ∀ n k, K < n → p.1 (n, k) = none := by
  obtain ⟨K, hK⟩ := (p.2.image Prod.fst).bddAbove
  refine ⟨K, fun n k h => ?_⟩
  by_contra h'
  exact absurd (hK ⟨(n, k), h', rfl⟩) (not_le.2 h)
theorem p3_aut_single_succ (π : Equiv.Perm ℕ) (s : ℕ → Bool) (n k : ℕ) (b : Bool) :
    aut π s (single (n, k + 1) b) = single (π n, k + 1) b := by
  apply Subtype.ext; funext ⟨m, j⟩
  cases j with
  | zero => rw [aut_zero, p3_single_apply, p3_single_apply]; simp
  | succ j =>
    rw [aut_succ, p3_single_apply, p3_single_apply]
    simp only [Prod.mk.injEq, Equiv.symm_apply_eq]
theorem p3_aut_single_zero (π : Equiv.Perm ℕ) (s : ℕ → Bool) (n : ℕ) (b : Bool) :
    aut π s (single (n, 0) b) = single (π n, 0) (xor (s (π n)) b) := by
  apply Subtype.ext; funext ⟨m, j⟩
  cases j with
  | zero =>
    rw [aut_zero, p3_single_apply, p3_single_apply]
    by_cases h : m = π n
    · subst h; simp
    · have h' : ¬ π.symm m = n := fun h2 => h ((Equiv.symm_apply_eq _).1 h2)
      simp [h, h']
  | succ j => rw [aut_succ, p3_single_apply, p3_single_apply]; simp

instance : Countable Cond := by
  have key : ∀ p q : Cond, p.2.toFinset.image (fun x => (x, p.1 x)) =
      q.2.toFinset.image (fun x => (x, q.1 x)) → ∀ x, p.1 x ≠ none → q.1 x = p.1 x := by
    intro p q h x hx
    have h1 : (x, p.1 x) ∈ p.2.toFinset.image (fun x => (x, p.1 x)) :=
      Finset.mem_image.2 ⟨x, (Set.Finite.mem_toFinset _).2 hx, rfl⟩
    rw [h] at h1
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 h1
    simp only [Prod.mk.injEq] at hy
    rw [← hy.2, hy.1]
  apply Function.Injective.countable
    (f := fun p : Cond => p.2.toFinset.image (fun x => (x, p.1 x)))
  intro p q h
  apply Subtype.ext; funext x
  by_cases hp : p.1 x = none
  · by_cases hq : q.1 x = none
    · rw [hp, hq]
    · exact key q p h.symm x hq
  · exact (key p q h x hp).symm

theorem map_nn (g : Cond ≃o Cond) (k : ℕ) : (nn k).map g = nn k := map_chk g _
theorem map_an (π : Equiv.Perm ℕ) (s : ℕ → Bool) (n : ℕ) :
    (an n).map (aut π s) = an (π n) := by
  show Name.mk ℕ (fun k => (nn k).map (aut π s)) (fun k => aut π s (single (n, k + 1) true)) =
    Name.mk ℕ nn (fun k => single (π n, k + 1) true)
  congr 1
  · funext k; exact map_nn _ k
  · funext k; exact p3_aut_single_succ π s n k true
theorem map_st (π : Equiv.Perm ℕ) (s : ℕ → Bool) (E : Finset ℕ) :
    SEq ((st E).map (aut π s)) (st (E.map π.toEmbedding)) := by
  show (∀ i : {n // n ∈ E}, ∃ j : {n // n ∈ E.map π.toEmbedding}, aut π s ⊤ = ⊤ ∧
      SEq ((an i.1).map (aut π s)) (an j.1)) ∧
    (∀ j : {n // n ∈ E.map π.toEmbedding}, ∃ i : {n // n ∈ E}, aut π s ⊤ = ⊤ ∧
      SEq ((an i.1).map (aut π s)) (an j.1))
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨⟨π n, Finset.mem_map.2 ⟨n, hn, rfl⟩⟩, OrderIso.map_top _,
      by rw [map_an]; exact SEq.refl _⟩
  · rintro ⟨m, hm⟩
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.1 hm
    exact ⟨⟨n, hn⟩, OrderIso.map_top _, by rw [map_an]; exact SEq.refl _⟩
theorem map_dd (π : Equiv.Perm ℕ) (s : ℕ → Bool) (E F : Finset ℕ) :
    SEq ((dd E F).map (aut π s)) (dd (E.map π.toEmbedding) (F.map π.toEmbedding)) := by
  unfold dd
  rw [map_pr]
  exact SEq.pr (map_st π s E) (map_st π s F)
theorem p3_flip_st (s : ℕ → Bool) (E : Finset ℕ) :
    (st E).map (aut (Equiv.refl ℕ) s) = st E := by
  show Name.mk {n // n ∈ E} (fun n => (an n.1).map (aut (Equiv.refl ℕ) s))
    (fun _ => aut (Equiv.refl ℕ) s ⊤) = Name.mk {n // n ∈ E} (fun n => an n.1) (fun _ => ⊤)
  congr 1
  · funext n; rw [map_an]; rfl
  · funext n; exact OrderIso.map_top _
theorem flip_dd (s : ℕ → Bool) (E F : Finset ℕ) :
    (dd E F).map (aut (Equiv.refl ℕ) s) = dd E F := by
  unfold dd
  rw [map_pr, p3_flip_st, p3_flip_st]
theorem HS_an (n : ℕ) : HS S0 (an n) := by
  refine HS.intro {n} ?_ (fun k => HS.chk _ _)
  rintro _ ⟨π, s, h, rfl⟩ (k : ℕ)
  refine ⟨k, ?_, ?_⟩
  · show aut π s (single (n, k + 1) true) = single (n, k + 1) true
    rw [p3_aut_single_succ, h n (by simp)]
  · show SEq ((nn k).map (aut π s)) (nn k)
    rw [map_nn]; exact SEq.refl _
theorem HS_st (E : Finset ℕ) : HS S0 (st E) := by
  refine HS.intro E ?_ (fun i => HS_an _)
  rintro _ ⟨π, s, h, rfl⟩ ⟨n, hn⟩
  refine ⟨⟨n, hn⟩, OrderIso.map_top _, ?_⟩
  show SEq ((an n).map (aut π s)) (an n)
  rw [map_an, h n hn]; exact SEq.refl _
theorem HS_dd (E F : Finset ℕ) : HS S0 (dd E F) := HS.pr (HS_st E) (HS_st F)
theorem HS_nA : HS S0 nA := by
  refine HS.intro ∅ ?_ (fun i => HS_an _)
  rintro _ ⟨π, s, h, rfl⟩ (n : ℕ)
  refine ⟨π n, OrderIso.map_top _, ?_⟩
  show SEq ((an n).map (aut π s)) (an (π n))
  rw [map_an]; exact SEq.refl _
theorem HS_nP : HS S0 nP := by
  refine HS.intro ∅ ?_ (fun i => HS_dd _ _)
  rintro _ ⟨π, s, h, rfl⟩ ⟨⟨E, F⟩, hd⟩
  exact ⟨⟨(E.map π.toEmbedding, F.map π.toEmbedding), (Finset.disjoint_map _).2 hd⟩,
    OrderIso.map_top _, map_dd π s E F⟩
theorem HS_nle : HS S0 nle := by
  refine HS.intro ∅ ?_ (fun i => HS.pr (HS_dd _ _) (HS_dd _ _))
  rintro _ ⟨π, s, h, rfl⟩ ⟨⟨⟨E, F⟩, ⟨E', F'⟩⟩, h1, h2, h3, h4⟩
  refine ⟨⟨((E.map π.toEmbedding, F.map π.toEmbedding), (E'.map π.toEmbedding, F'.map π.toEmbedding)),
    (Finset.disjoint_map _).2 h1, (Finset.disjoint_map _).2 h2,
    Finset.map_subset_map.2 h3, Finset.map_subset_map.2 h4⟩, OrderIso.map_top _, ?_⟩
  show SEq ((pr (dd E F) (dd E' F')).map (aut π s)) _
  rw [map_pr]
  exact SEq.pr (map_dd π s E F) (map_dd π s E' F')
theorem HS01 {τ : Name Cond} (h : HS S0 τ) : HS S1 τ := by
  refine HS.of_le ?_ h
  rintro e _ ⟨π, h, rfl⟩
  exact ⟨π, _, h, rfl⟩
theorem HS_nAb (b : Bool) : HS S1 (nAb b) := by
  refine HS.intro ∅ ?_ (fun i => HS01 (HS_an _))
  rintro _ ⟨π, h, rfl⟩ (n : ℕ)
  refine ⟨π n, ?_, ?_⟩
  · show aut π _ (single (n, 0) b) = single (π n, 0) b
    rw [p3_aut_single_zero]; simp
  · show SEq ((an n).map _) (an (π n))
    rw [map_an]; exact SEq.refl _

theorem ev_names : Ev (fun N (_ : Set Cond) => (∀ k, nn k ∈ N) ∧ (∀ n, an n ∈ N) ∧ (∀ E, st E ∈ N) ∧
    (∀ E F, dd E F ∈ N) ∧ nA ∈ N ∧ nP ∈ N ∧ nle ∈ N ∧ ∀ b, nAb b ∈ N) :=
  (Ev.all fun k => Ev.const (nn k)).and <| (Ev.all fun k => Ev.const (an k)).and <|
  (Ev.all fun k => Ev.const (st k)).and <|
  (Ev.all fun E => Ev.all fun F => Ev.const (dd E F)).and <|
  (Ev.const nA).and <| (Ev.const nP).and <| (Ev.const nle).and <|
  Ev.all fun b => Ev.const (nAb b)

theorem p3_dc (E : Cond → Prop) (h : ∀ p, ∃ q ≤ p, E q) :
    Ev (fun (_ : Set (Name Cond)) (G : Set Cond) => ∃ p ∈ G, E p) :=
  (Ev.dc (fun _ q => E q)).mono fun N G hd => by
    obtain ⟨p, hp, h1 | h1⟩ := hd [] (by simp)
    · exact ⟨p, hp, h1⟩
    · obtain ⟨q, hq, h2⟩ := h p
      exact absurd h2 (h1 q hq)

theorem ev_bits : Ev (fun (_ : Set (Name Cond)) (G : Set Cond) => ∀ x : ℕ × ℕ,
    (single x true ∈ G ∨ single x false ∈ G) ∧ ¬ (single x true ∈ G ∧ single x false ∈ G)) := by
  refine Ev.all fun x => ?_
  refine (Ev.filt.and (p3_dc (fun q => ∃ b, q.1 x = some b) ?_)).mono ?_
  · intro p
    cases hp : p.1 x with
    | some b => exact ⟨p, le_refl p, b, hp⟩
    | none =>
      refine ⟨join p (single x true), p3_join_left _ _, true, ?_⟩
      rw [p3_join_apply, hp]; exact p3_single_self x true
  · rintro N G ⟨hG, p, hp, b, hb⟩
    constructor
    · cases b with
      | true => exact Or.inl (hG.up p hp _ ((p3_le_single _ _ _).2 hb))
      | false => exact Or.inr (hG.up p hp _ ((p3_le_single _ _ _).2 hb))
    · rintro ⟨h1, h2⟩
      obtain ⟨r, -, h3, h4⟩ := hG.dir _ h1 _ h2
      rw [p3_le_single] at h3 h4
      rw [h3] at h4; cases h4

theorem ev_cond : Ev (fun (_ : Set (Name Cond)) (G : Set Cond) => ∀ p : Cond,
    p ∈ G ↔ ∀ x b, p.1 x = some b → single x b ∈ G) := by
  refine Ev.all fun p => ?_
  refine (Ev.filt.and (p3_dc (fun q => q ≤ p ∨ ∃ x b c, p.1 x = some b ∧ q.1 x = some c ∧ b ≠ c) ?_)).mono ?_
  · intro r
    by_cases h : ∃ x b c, p.1 x = some b ∧ r.1 x = some c ∧ b ≠ c
    · exact ⟨r, le_refl r, Or.inr h⟩
    · refine ⟨join r p, p3_join_left _ _, Or.inl (p3_join_right _ _ ?_)⟩
      intro x b c h1 h2
      by_contra h3
      exact h ⟨x, c, b, h2, h1, fun h4 => h3 h4.symm⟩
  · rintro N G ⟨hG, q, hq, h⟩
    constructor
    · intro hp x b hb
      exact hG.up p hp _ ((p3_le_single _ _ _).2 hb)
    · intro hp
      rcases h with h | ⟨x, b, c, h1, h2, h3⟩
      · exact hG.up q hq _ h
      · obtain ⟨r, -, h4, h5⟩ := hG.dir _ (hp x b h1) _ hq
        rw [p3_le_single] at h4
        have := h5 x c h2
        rw [h4] at this
        exact absurd (Option.some.inj this) h3

theorem p3_nat_lt {j k : ℕ} (h : j < k) :
    ZFSet.mk (PSet.ofNat j) ∈ ZFSet.mk (PSet.ofNat k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h1 : ZFSet.mk (PSet.ofNat (k + 1)) =
      insert (ZFSet.mk (PSet.ofNat k)) (ZFSet.mk (PSet.ofNat k)) := rfl
    rw [h1, ZFSet.mem_insert_iff]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h2 | h2
    · exact Or.inr (ih h2)
    · exact Or.inl (by rw [h2])
theorem p3_nat_inj {j k : ℕ} (h : ZFSet.mk (PSet.ofNat j) = ZFSet.mk (PSet.ofNat k)) : j = k := by
  rcases lt_trichotomy j k with h1 | h1 | h1
  · have := p3_nat_lt h1
    rw [h] at this; exact absurd this (ZFSet.mem_irrefl _)
  · exact h1
  · have := p3_nat_lt h1
    rw [h] at this; exact absurd this (ZFSet.mem_irrefl _)

/-- membership in a generic real -/
theorem p3_mem_an : Ev (fun N G => ∀ (n : ℕ) (z : ZFSet.{0}),
    z ∈ val N G (an n) ↔ ∃ k, single (n, k + 1) true ∈ G ∧ z = ZFSet.mk (PSet.ofNat k)) := by
  refine (ev_val_nat (Q := Cond)).mono fun N G h n z => ?_
  rw [val_mem]
  constructor
  · rintro ⟨(k : ℕ), h1, -, h2⟩
    exact ⟨k, h1, h2.trans (h k).2⟩
  · rintro ⟨k, h1, h2⟩
    exact ⟨k, h1, (h k).1, h2.trans (h k).2.symm⟩

theorem ev_an_inj : Ev (fun N G => ∀ n m, val N G (an n) = val N G (an m) → n = m) := by
  refine Ev.all fun n => Ev.all fun m => ?_
  by_cases hnm : n = m
  · exact Ev.filt.mono fun _ _ _ _ => hnm
  refine ((Ev.filt.and (p3_mem_an.and ev_bits)).and (p3_dc (fun q => ∃ k, q.1 (n, k + 1) = some true ∧
    q.1 (m, k + 1) = some false) ?_)).mono ?_
  · intro p
    obtain ⟨K, hK⟩ := p3_fresh_col p
    refine ⟨join p (join (single (n, K + 1) true) (single (m, K + 1) false)),
      p3_join_left _ _, K, ?_, ?_⟩
    · rw [p3_join_apply, hK n _ (Nat.lt_succ_self K)]
      show (join (single (n, K + 1) true) (single (m, K + 1) false)).1 (n, K + 1) = _
      rw [p3_join_apply, p3_single_self]; rfl
    · rw [p3_join_apply, hK m _ (Nat.lt_succ_self K)]
      show (join (single (n, K + 1) true) (single (m, K + 1) false)).1 (m, K + 1) = _
      rw [p3_join_apply, p3_single_apply, if_neg (by simpa using fun h => hnm h.symm)]
      exact p3_single_self _ _
  · rintro N G ⟨⟨hG, h1, h2⟩, q, hq, k, h3, h4⟩ h5
    exfalso
    have h6 : ZFSet.mk (PSet.ofNat k) ∈ val N G (an n) :=
      (h1 n _).2 ⟨k, hG.up q hq _ ((p3_le_single _ _ _).2 h3), rfl⟩
    rw [h5] at h6
    obtain ⟨j, h7, h8⟩ := (h1 m _).1 h6
    rw [← p3_nat_inj h8] at h7
    exact (h2 (m, k + 1)).2 ⟨h7, hG.up q hq _ ((p3_le_single _ _ _).2 h4)⟩

theorem ev_val_st : Ev (fun N G => ∀ (E : Finset ℕ) (z : ZFSet.{0}),
    z ∈ val N G (st E) ↔ ∃ n ∈ E, z = val N G (an n)) := by
  refine (Ev.filt.and ev_names).mono ?_
  rintro N G ⟨hG, -, h, -⟩ E z
  rw [val_mem]
  constructor
  · rintro ⟨⟨n, hn⟩, -, -, h2⟩
    exact ⟨n, hn, h2⟩
  · rintro ⟨n, hn, h2⟩
    exact ⟨⟨n, hn⟩, hG.top, h n, h2⟩
theorem ev_val_dd : Ev (fun N G => ∀ E F : Finset ℕ,
    val N G (dd E F) = ZFSet.pair (val N G (st E)) (val N G (st F))) := by
  refine ((ev_val_pr (Q := Cond)).and ev_names).mono ?_
  rintro N G ⟨h1, -, -, h, -⟩ E F
  exact h1 _ (h E) _ (h F)
theorem ev_val_nA : Ev (fun N G => ∀ z : ZFSet.{0}, z ∈ val N G nA ↔ ∃ n, z = val N G (an n)) := by
  refine (Ev.filt.and ev_names).mono ?_
  rintro N G ⟨hG, -, h, -⟩ z
  rw [val_mem]
  constructor
  · rintro ⟨(n : ℕ), -, -, h2⟩
    exact ⟨n, h2⟩
  · rintro ⟨n, h2⟩
    exact ⟨n, hG.top, h n, h2⟩
theorem ev_val_nAb : Ev (fun N G => ∀ (b : Bool) (z : ZFSet.{0}),
    z ∈ val N G (nAb b) ↔ ∃ n, single (n, 0) b ∈ G ∧ z = val N G (an n)) := by
  refine (Ev.filt.and ev_names).mono ?_
  rintro N G ⟨hG, -, h, -⟩ b z
  rw [val_mem]
  constructor
  · rintro ⟨(n : ℕ), h1, -, h2⟩
    exact ⟨n, h1, h2⟩
  · rintro ⟨n, h1, h2⟩
    exact ⟨n, h1, h n, h2⟩
theorem ev_val_nP : Ev (fun N G => ∀ z : ZFSet.{0},
    z ∈ val N G nP ↔ ∃ E F : Finset ℕ, Disjoint E F ∧ z = val N G (dd E F)) := by
  refine (Ev.filt.and ev_names).mono ?_
  rintro N G ⟨hG, -, -, -, h, -⟩ z
  rw [val_mem]
  constructor
  · rintro ⟨⟨⟨E, F⟩, hd⟩, -, -, h2⟩
    exact ⟨E, F, hd, h2⟩
  · rintro ⟨E, F, hd, h2⟩
    exact ⟨⟨(E, F), hd⟩, hG.top, h E F, h2⟩
theorem p4_le_single {r : Cond} {x : ℕ × ℕ} {b : Bool} : r ≤ single x b ↔ r.1 x = some b := by
  constructor
  · intro h; exact h x b (by simp [single])
  · intro h y c hy
    simp only [single] at hy
    split_ifs at hy with h1
    · rw [h1, h, hy]

theorem p4_beta : Ev (fun (_ : Set (Name Cond)) (G : Set Cond) =>
    ∃ β : ℕ × ℕ → Bool, ∀ x b, single x b ∈ G ↔ β x = b) := by
  classical
  refine ev_bits.mono fun N G h => ⟨fun x => decide (single x true ∈ G), fun x b => ?_⟩
  obtain ⟨h1, h2⟩ := h x
  cases b
  · rw [decide_eq_false_iff_not]
    exact ⟨fun h3 h4 => h2 ⟨h4, h3⟩, fun h3 => h1.resolve_left h3⟩
  · rw [decide_eq_true_iff]

def p4_lt (n m : ℕ) (q : Cond) : Prop :=
  ∃ k, q.1 (n, k+1) = some false ∧ q.1 (m, k+1) = some true ∧
    ∀ j < k, ∃ b, q.1 (n, j+1) = some b ∧ q.1 (m, j+1) = some b

/-- lexicographic order of the generic rows -/
def p4_nlt : Name Cond :=
  .mk {x : (ℕ × ℕ) × Cond // p4_lt x.1.1 x.1.2 x.2} (fun x => pr (an x.1.1.1) (an x.1.1.2))
    (fun x => x.1.2)

theorem p4_nlt_HS : HS S0 p4_nlt := by
  refine HS.intro ∅ ?_ (fun x => HS.pr (HS_an _) (HS_an _))
  rintro _ ⟨π, s, -, rfl⟩ ⟨⟨⟨n, m⟩, q⟩, k, h1, h2, h3⟩
  have h0 : ∀ n k, (aut π s q).1 (π n, k+1) = q.1 (n, k+1) := fun n k => by
    rw [aut_succ, Equiv.symm_apply_apply]
  refine ⟨⟨((π n, π m), aut π s q), k, (h0 _ _).trans h1, (h0 _ _).trans h2, fun j hj => ?_⟩,
    rfl, ?_⟩
  · obtain ⟨b, h4, h5⟩ := h3 j hj
    exact ⟨b, (h0 _ _).trans h4, (h0 _ _).trans h5⟩
  · show SEq ((pr (an n) (an m)).map (aut π s)) (pr (an (π n)) (an (π m)))
    rw [map_pr, map_an, map_an]; exact SEq.refl _

def p4_L (β : ℕ × ℕ → Bool) (n m : ℕ) : Prop :=
  ∃ k, β (n, k+1) = false ∧ β (m, k+1) = true ∧ ∀ j < k, β (n, j+1) = β (m, j+1)

theorem p4_L_trans {β : ℕ × ℕ → Bool} {n m l : ℕ} (h : p4_L β n m) (h' : p4_L β m l) :
    p4_L β n l := by
  obtain ⟨k, h1, h2, h3⟩ := h
  obtain ⟨k', h1', h2', h3'⟩ := h'
  rcases lt_trichotomy k k' with hk | rfl | hk
  · exact ⟨k, h1, (h3' k hk).symm.trans h2, fun j hj => (h3 j hj).trans (h3' j (hj.trans hk))⟩
  · rw [h2] at h1'; cases h1'
  · exact ⟨k', (h3 k' hk).trans h1', h2', fun j hj => (h3 j (hj.trans hk)).trans (h3' j hj)⟩

theorem p4_L_total {β : ℕ × ℕ → Bool} {n m : ℕ} (h : ¬ ∀ k, β (n, k+1) = β (m, k+1)) :
    p4_L β n m ∨ p4_L β m n := by
  classical
  have h' : ∃ k, β (n, k+1) ≠ β (m, k+1) := by
    by_contra h1
    exact h fun k => by
      by_contra h2
      exact h1 ⟨k, h2⟩
  have h1 := Nat.find_spec h'
  have h2 : ∀ j < Nat.find h', β (n, j+1) = β (m, j+1) := fun j hj => by
    by_contra h3
    exact Nat.find_min h' hj h3
  cases h3 : β (n, Nat.find h' + 1) <;> cases h4 : β (m, Nat.find h' + 1)
  · exact absurd (h3.trans h4.symm) h1
  · exact Or.inl ⟨_, h3, h4, h2⟩
  · exact Or.inr ⟨_, h4, h3, fun j hj => (h2 j hj).symm⟩
  · exact absurd (h3.trans h4.symm) h1

theorem p4_agree {G : Set Cond} (hf : Filt G) {β : ℕ × ℕ → Bool}
    (hβ : ∀ x b, single x b ∈ G ↔ β x = b) (n m k : ℕ)
    (h : ∀ j < k, β (n, j+1) = β (m, j+1)) :
    ∃ q ∈ G, ∀ j < k, ∃ b, q.1 (n, j+1) = some b ∧ q.1 (m, j+1) = some b := by
  induction k with
  | zero => exact ⟨⊤, hf.top, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨q, hq, h1⟩ := ih fun j hj => h j (hj.trans (Nat.lt_succ_self k))
    obtain ⟨r, hr, h2, h3⟩ := hf.dir _ ((hβ (n, k+1) _).2 rfl) _ ((hβ (m, k+1) _).2 rfl)
    obtain ⟨t, ht, h4, h5⟩ := hf.dir _ hq _ hr
    refine ⟨t, ht, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · obtain ⟨b, h6, h7⟩ := h1 j hj
      exact ⟨b, h4 _ _ h6, h4 _ _ h7⟩
    · refine ⟨_, p4_le_single.1 (h5.trans h2), ?_⟩
      rw [h j hj]
      exact p4_le_single.1 (h5.trans h3)

theorem ev_lin : Ev (fun N G => IsLinearlyOrderableIn (Vof S0 N G) (val N G nA)) := by
  refine (((Ev.filt.and p4_beta).and (ev_cond.and (ev_names.and (Ev.const p4_nlt)))).and
    ((ev_upr_mem.and ev_val_pr).and (ev_an_inj.and ev_val_nA))).mono ?_
  rintro N G ⟨⟨⟨hf, β, hβ⟩, hc, hn, hlt⟩, ⟨hu, hp⟩, hinj, hA⟩
  have han := hn.2.1
  have hr : ∀ z, z ∈ val N G p4_nlt ↔ ∃ n m, p4_L β n m ∧
      z = ZFSet.pair (val N G (an n)) (val N G (an m)) := by
    intro z
    rw [val_mem]
    constructor
    · rintro ⟨⟨⟨⟨n, m⟩, q⟩, k, h1, h2, h3⟩, h4, -, rfl⟩
      have h5 : ∀ x b, q.1 x = some b → β x = b := fun x b hx => (hβ x b).1 ((hc q).1 h4 x b hx)
      refine ⟨n, m, ⟨k, h5 _ _ h1, h5 _ _ h2, fun j hj => ?_⟩, hp _ (han n) _ (han m)⟩
      obtain ⟨b, h6, h7⟩ := h3 j hj
      exact (h5 _ _ h6).trans (h5 _ _ h7).symm
    · rintro ⟨n, m, ⟨k, h1, h2, h3⟩, rfl⟩
      obtain ⟨q, hq, h4⟩ := p4_agree hf hβ n m k h3
      obtain ⟨r, hr, h5, h6⟩ := hf.dir _ ((hβ _ _).2 h1) _ ((hβ _ _).2 h2)
      obtain ⟨t, ht, h7, h8⟩ := hf.dir _ hq _ hr
      refine ⟨⟨((n, m), t), k, p4_le_single.1 (h8.trans h5), p4_le_single.1 (h8.trans h6),
        fun j hj => ?_⟩, ht, (hu _ (han n) _ (han m)).2, (hp _ (han n) _ (han m)).symm⟩
      obtain ⟨b, h9, h10⟩ := h4 j hj
      exact ⟨b, h7 _ _ h9, h7 _ _ h10⟩
  have hr' : ∀ n m, ZFSet.pair (val N G (an n)) (val N G (an m)) ∈ val N G p4_nlt ↔ p4_L β n m := by
    intro n m
    rw [hr]
    constructor
    · rintro ⟨n', m', h, h'⟩
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 h'
      rw [hinj _ _ h1, hinj _ _ h2]; exact h
    · intro h; exact ⟨n, m, h, rfl⟩
  refine ⟨_, ⟨_, hlt, p4_nlt_HS, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨n, m, -, h⟩ := (hr z).1 hz
    exact ⟨_, (hA _).2 ⟨n, rfl⟩, _, (hA _).2 ⟨m, rfl⟩, h⟩
  · intro x hx
    obtain ⟨n, rfl⟩ := (hA x).1 hx
    rw [hr']
    rintro ⟨k, h1, h2, -⟩
    rw [h1] at h2; cases h2
  · intro x hx y hy z hz
    obtain ⟨n, rfl⟩ := (hA x).1 hx
    obtain ⟨m, rfl⟩ := (hA y).1 hy
    obtain ⟨l, rfl⟩ := (hA z).1 hz
    rw [hr', hr', hr']
    exact p4_L_trans
  · intro x hx y hy
    obtain ⟨n, rfl⟩ := (hA x).1 hx
    obtain ⟨m, rfl⟩ := (hA y).1 hy
    rw [hr', hr']
    by_cases h : ∀ k, β (n, k+1) = β (m, k+1)
    · left
      apply ZFSet.ext
      intro z
      have hv : ∀ n, z ∈ val N G (an n) ↔ ∃ k : ℕ, β (n, k+1) = true ∧ nn k ∈ N ∧
          z = val N G (nn k) := fun n => (val_mem N G (an n) z).trans
        (exists_congr fun k => and_congr (hβ _ _) Iff.rfl)
      rw [hv, hv]
      exact exists_congr fun k => by rw [h k]
    · exact Or.inr (p4_L_total h)

theorem p4_succ (k : ℕ) : ZFSet.mk (PSet.ofNat (k+1)) =
    insert (ZFSet.mk (PSet.ofNat k)) (ZFSet.mk (PSet.ofNat k)) := rfl

theorem p4_mem_nat (k : ℕ) (z : ZFSet.{0}) :
    z ∈ ZFSet.mk (PSet.ofNat k) ↔ ∃ i < k, z = ZFSet.mk (PSet.ofNat i) := by
  induction k with
  | zero =>
    constructor
    · intro h; exact absurd h (ZFSet.notMem_empty z)
    · rintro ⟨i, hi, -⟩; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    rw [p4_succ, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · exact ⟨i, hi.trans (Nat.lt_succ_self k), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact Or.inr ⟨i, hi, rfl⟩
      · exact Or.inl rfl

theorem p4_nat_inj {i j : ℕ} (h : ZFSet.mk (PSet.ofNat.{0} i) = ZFSet.mk (PSet.ofNat j)) :
    i = j := by
  rcases lt_trichotomy i j with hk | hk | hk
  · have := (p4_mem_nat j _).2 ⟨i, hk, rfl⟩
    rw [h] at this; exact absurd this (ZFSet.mem_irrefl _)
  · exact hk
  · have := (p4_mem_nat i _).2 ⟨j, hk, rfl⟩
    rw [h] at this; exact absurd this (ZFSet.mem_irrefl _)

def p4_om : Name Cond := .mk ℕ nn (fun _ => ⊤)

theorem p4_om_HS : HS S0 p4_om := by
  refine HS.intro ∅ (fun g _ (i : ℕ) => ⟨i, g.map_top, ?_⟩) (fun i => HS.chk _ _)
  show SEq ((nn i).map g) (nn i)
  rw [map_nn]; exact SEq.refl _

/-- a finite enumeration in the ground model -/
noncomputable def p4_f (E : Finset ℕ) : Name Cond :=
  .mk (Fin E.card) (fun i => pr (nn i) (an (E.equivFin.symm i).1)) (fun _ => ⊤)

theorem p4_f_HS (E : Finset ℕ) : HS S0 (p4_f E) := by
  refine HS.intro E ?_ (fun i => HS.pr (HS.chk _ _) (HS_an _))
  rintro _ ⟨π, s, h, rfl⟩ (i : Fin E.card)
  refine ⟨i, (aut π s).map_top, ?_⟩
  show SEq ((pr (nn i) (an (E.equivFin.symm i).1)).map (aut π s))
    (pr (nn i) (an (E.equivFin.symm i).1))
  rw [map_pr, map_nn, map_an, h _ (E.equivFin.symm i).2]
  exact SEq.refl _

/-- the values of the concrete names -/
structure p4_K (N : Set (Name Cond)) (G : Set Cond) : Prop where
  filt : Filt G
  ann : ∀ n, an n ∈ N
  stn : ∀ E, st E ∈ N
  ddn : ∀ E F, dd E F ∈ N
  nAn : nA ∈ N
  nPn : nP ∈ N
  nlen : nle ∈ N
  inj : ∀ n m, val N G (an n) = val N G (an m) → n = m
  vst : ∀ (E : Finset ℕ) (z : ZFSet.{0}), z ∈ val N G (st E) ↔ ∃ n ∈ E, z = val N G (an n)
  vdd : ∀ E F : Finset ℕ, val N G (dd E F) = ZFSet.pair (val N G (st E)) (val N G (st F))
  vA : ∀ z : ZFSet.{0}, z ∈ val N G nA ↔ ∃ n, z = val N G (an n)
  vP : ∀ z : ZFSet.{0}, z ∈ val N G nP ↔ ∃ E F : Finset ℕ, Disjoint E F ∧ z = val N G (dd E F)
  vle : ∀ z : ZFSet.{0}, z ∈ val N G nle ↔ ∃ E F E' F' : Finset ℕ, Disjoint E F ∧ Disjoint E' F' ∧
    E' ⊆ E ∧ F' ⊆ F ∧ z = ZFSet.pair (val N G (dd E F)) (val N G (dd E' F'))

theorem p4_ev_K : Ev p4_K := by
  refine (((Ev.filt.and ev_names).and (ev_an_inj.and (ev_val_st.and ev_val_dd))).and
    ((ev_val_nA.and ev_val_nP).and (ev_upr_mem.and ev_val_pr))).mono ?_
  rintro N G ⟨⟨⟨hf, -, h2, h3, h4, h5, h6, h7, -⟩, hinj, hst, hdd⟩, ⟨hA, hP⟩, hu, hp⟩
  refine ⟨hf, h2, h3, h4, h5, h6, h7, hinj, hst, hdd, hA, hP, fun z => ?_⟩
  rw [val_mem]
  constructor
  · rintro ⟨⟨⟨⟨E, F⟩, E', F'⟩, h8, h9, h10, h11⟩, -, -, rfl⟩
    exact ⟨E, F, E', F', h8, h9, h10, h11, hp _ (h4 _ _) _ (h4 _ _)⟩
  · rintro ⟨E, F, E', F', h8, h9, h10, h11, rfl⟩
    exact ⟨⟨((E, F), (E', F')), h8, h9, h10, h11⟩, hf.top, (hu _ (h4 _ _) _ (h4 _ _)).2,
      (hp _ (h4 _ _) _ (h4 _ _)).symm⟩

theorem p4_K.sub {N : Set (Name Cond)} {G : Set Cond} (h : p4_K N G) {E F : Finset ℕ} :
    val N G (st E) ⊆ val N G (st F) ↔ E ⊆ F := by
  constructor
  · intro h1 n hn
    obtain ⟨m, hm, h2⟩ := (h.vst F _).1 (h1 ((h.vst E _).2 ⟨n, hn, rfl⟩))
    rw [h.inj _ _ h2]; exact hm
  · intro h1 z hz
    obtain ⟨m, hm, h2⟩ := (h.vst E _).1 hz
    exact (h.vst F _).2 ⟨m, h1 hm, h2⟩

theorem p4_K.st_inj {N : Set (Name Cond)} {G : Set Cond} (h : p4_K N G) {E F : Finset ℕ}
    (h1 : val N G (st E) = val N G (st F)) : E = F :=
  Finset.Subset.antisymm (h.sub.1 (h1 ▸ fun _ hz => hz)) (h.sub.1 (h1 ▸ fun _ hz => hz))

theorem p4_K.dd_inj {N : Set (Name Cond)} {G : Set Cond} (h : p4_K N G) {E F E' F' : Finset ℕ}
    (h1 : val N G (dd E F) = val N G (dd E' F')) : E = E' ∧ F = F' := by
  rw [h.vdd, h.vdd, ZFSet.pair_inj] at h1
  exact ⟨h.st_inj h1.1, h.st_inj h1.2⟩

theorem p4_K.le {N : Set (Name Cond)} {G : Set Cond} (h : p4_K N G) {E F E' F' : Finset ℕ}
    (h1 : Disjoint E F) (h2 : Disjoint E' F') :
    ZFSet.pair (val N G (dd E F)) (val N G (dd E' F')) ∈ val N G nle ↔ E' ⊆ E ∧ F' ⊆ F := by
  rw [h.vle]
  constructor
  · rintro ⟨A, B, A', B', -, -, h3, h4, h5⟩
    obtain ⟨h6, h7⟩ := ZFSet.pair_inj.1 h5
    obtain ⟨rfl, rfl⟩ := h.dd_inj h6
    obtain ⟨rfl, rfl⟩ := h.dd_inj h7
    exact ⟨h3, h4⟩
  · rintro ⟨h3, h4⟩
    exact ⟨_, _, _, _, h1, h2, h3, h4, rfl⟩

theorem p4_omega : Ev (fun N G => IsOmegaIn (Vof S0 N G) (val N G p4_om) ∧
    ∀ z, z ∈ val N G p4_om ↔ ∃ k, z = ZFSet.mk (PSet.ofNat k)) := by
  refine (Ev.filt.and (ev_val_nat.and (Ev.const p4_om))).mono ?_
  rintro N G ⟨hf, hn, ho⟩
  have hw : ∀ z, z ∈ val N G p4_om ↔ ∃ k, z = ZFSet.mk (PSet.ofNat k) := by
    intro z
    rw [val_mem]
    constructor
    · rintro ⟨k, -, -, rfl⟩; exact ⟨k, (hn k).2⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, hf.top, (hn k).1, (hn k).2.symm⟩
  refine ⟨⟨⟨_, ho, p4_om_HS, rfl⟩, ⟨(hw _).2 ⟨0, rfl⟩, ?_⟩, ?_⟩, hw⟩
  · intro x hx
    obtain ⟨k, rfl⟩ := (hw x).1 hx
    exact (hw _).2 ⟨k+1, (p4_succ k).symm⟩
  · rintro a - ⟨h0, h1⟩ z hz
    obtain ⟨k, rfl⟩ := (hw z).1 hz
    clear hz
    induction k with
    | zero => exact h0
    | succ k ih => rw [p4_succ]; exact h1 _ ih

theorem p4_fin_st : Ev (fun N G => ∀ E, IsFiniteIn (Vof S0 N G) (val N G (st E))) := by
  refine ((p4_ev_K.and p4_omega).and ((Ev.all fun E => Ev.const (p4_f E)).and
    (ev_val_nat.and (ev_upr_mem.and ev_val_pr)))).mono ?_
  rintro N G ⟨⟨hK, ho, ho'⟩, hfN, hn0, hu, hp⟩ E
  have hn : ∀ k, nn k ∈ N ∧ val N G (nn k) = ZFSet.mk (PSet.ofNat k) := hn0
  have hv : ∀ z, z ∈ val N G (p4_f E) ↔ ∃ i : Fin E.card, z =
      ZFSet.pair (ZFSet.mk (PSet.ofNat i)) (val N G (an (E.equivFin.symm i).1)) := by
    intro z
    have h1 : ∀ i : Fin E.card, val N G (pr (nn i) (an (E.equivFin.symm i).1)) =
        ZFSet.pair (ZFSet.mk (PSet.ofNat i)) (val N G (an (E.equivFin.symm i).1)) := fun i => by
      rw [hp _ (hn i).1 _ (hK.ann _), (hn i).2]
    rw [val_mem]
    constructor
    · rintro ⟨i, -, -, rfl⟩; exact ⟨i, h1 i⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, hK.filt.top, (hu _ (hn i).1 _ (hK.ann _)).2, (h1 i).symm⟩
  refine ⟨_, ho, _, (ho' _).2 ⟨E.card, rfl⟩, _, ⟨_, hfN E, p4_f_HS E, rfl⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, rfl⟩ := (hv z).1 hz
    exact ⟨_, (p4_mem_nat _ _).2 ⟨i, i.2, rfl⟩, _,
      (hK.vst _ _).2 ⟨_, (E.equivFin.symm i).2, rfl⟩, rfl⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := (p4_mem_nat _ _).1 hx
    exact ⟨_, (hK.vst _ _).2 ⟨_, (E.equivFin.symm ⟨i, hi⟩).2, rfl⟩, (hv _).2 ⟨⟨i, hi⟩, rfl⟩⟩
  · intro x y₁ y₂ h1 h2
    obtain ⟨i, h1⟩ := (hv _).1 h1
    obtain ⟨j, h2⟩ := (hv _).1 h2
    rw [ZFSet.pair_inj] at h1 h2
    have : i = j := Fin.ext (p4_nat_inj (h1.1.symm.trans h2.1))
    rw [h1.2, h2.2, this]
  · intro x₁ x₂ y h1 h2
    obtain ⟨i, h1⟩ := (hv _).1 h1
    obtain ⟨j, h2⟩ := (hv _).1 h2
    rw [ZFSet.pair_inj] at h1 h2
    have h3 := hK.inj _ _ (h1.2.symm.trans h2.2)
    have : i = j := E.equivFin.symm.injective (Subtype.ext h3)
    rw [h1.1, h2.1, this]
  · intro y hy
    obtain ⟨n, hn, rfl⟩ := (hK.vst _ _).1 hy
    refine ⟨_, (p4_mem_nat _ _).2 ⟨E.equivFin ⟨n, hn⟩, (E.equivFin ⟨n, hn⟩).2, rfl⟩,
      (hv _).2 ⟨E.equivFin ⟨n, hn⟩, ?_⟩⟩
    rw [Equiv.symm_apply_apply]

theorem p4_fin_sub : Ev (fun N G => ∀ X, X ⊆ val N G nA → IsFiniteIn (Vof S0 N G) X →
    ∃ E, X = val N G (st E)) := by
  refine (p4_ev_K.and p4_omega).mono ?_
  rintro N G ⟨hK, ho, ho'⟩ X hX ⟨w, ⟨-, -, hw⟩, n, hn, f, -, ⟨-, -, h3⟩, -, h5⟩
  obtain ⟨k, rfl⟩ := (ho' _).1 (hw _ ho.1 ho.2.1 hn)
  have h6 : ∀ m ∈ {m | val N G (an m) ∈ X}, ∃ i, i < k ∧
      ZFSet.pair (ZFSet.mk (PSet.ofNat i)) (val N G (an m)) ∈ f := by
    intro m hm
    obtain ⟨x, hx, h7⟩ := h5 (val N G (an m)) hm
    obtain ⟨i, hi, rfl⟩ := (p4_mem_nat _ _).1 hx
    exact ⟨i, hi, h7⟩
  choose! i hi hi' using h6
  have hfin : {m | val N G (an m) ∈ X}.Finite := by
    refine Set.Finite.of_injOn (f := i) (t := Set.Iio k) (fun m hm => hi m hm) ?_
      (Set.finite_Iio k)
    intro m hm m' hm' h
    have h7 := hi' m hm
    rw [h] at h7
    exact hK.inj _ _ (h3 _ _ _ h7 (hi' m' hm'))
  refine ⟨hfin.toFinset, ZFSet.ext fun z => ?_⟩
  rw [hK.vst]
  constructor
  · intro hz
    obtain ⟨m, rfl⟩ := (hK.vA _).1 (hX hz)
    exact ⟨m, hfin.mem_toFinset.2 hz, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact hfin.mem_toFinset.1 hm

theorem ev_poset : Ev (fun N G =>
    IsDisjointFinPairForcing (Vof S0 N G) (val N G nA) (val N G nP) (val N G nle)) := by
  refine (p4_ev_K.and (p4_fin_st.and p4_fin_sub)).mono ?_
  rintro N G ⟨hK, h1, h2⟩
  have hV : ∀ E, val N G (st E) ∈ Vof S0 N G := fun E => ⟨_, hK.stn E, HS_st E, rfl⟩
  have hA : ∀ E, val N G (st E) ⊆ val N G nA := fun E z hz => by
    obtain ⟨n, -, h⟩ := (hK.vst _ _).1 hz
    exact (hK.vA _).2 ⟨n, h⟩
  refine ⟨⟨_, hK.nPn, HS_nP, rfl⟩, ⟨_, hK.nlen, HS_nle, rfl⟩, fun p => ?_, fun z => ?_⟩
  · rw [hK.vP]
    constructor
    · rintro ⟨E, F, hd, rfl⟩
      refine ⟨_, hV E, _, hV F, hA E, hA F, h1 E, h1 F, ?_, hK.vdd E F⟩
      rintro x ⟨hx, hx'⟩
      obtain ⟨n, hn, rfl⟩ := (hK.vst _ _).1 hx
      obtain ⟨m, hm, h⟩ := (hK.vst _ _).1 hx'
      rw [← hK.inj _ _ h] at hm
      exact Finset.disjoint_left.1 hd hn hm
    · rintro ⟨B, -, C, -, hB, hC, hB', hC', hd, rfl⟩
      obtain ⟨E, rfl⟩ := h2 B hB hB'
      obtain ⟨F, rfl⟩ := h2 C hC hC'
      refine ⟨E, F, Finset.disjoint_left.2 fun n hn hm => hd _
        ⟨(hK.vst _ _).2 ⟨n, hn, rfl⟩, (hK.vst _ _).2 ⟨n, hm, rfl⟩⟩, (hK.vdd E F).symm⟩
  · constructor
    · intro hz
      obtain ⟨E, F, E', F', hd, hd', h3, h4, rfl⟩ := (hK.vle z).1 hz
      refine ⟨_, hV E, _, hV F, _, hV E', _, hV F', ?_, ?_, hK.sub.2 h3, hK.sub.2 h4, ?_⟩
      · rw [← hK.vdd]; exact (hK.vP _).2 ⟨E, F, hd, rfl⟩
      · rw [← hK.vdd]; exact (hK.vP _).2 ⟨E', F', hd', rfl⟩
      · rw [hK.vdd, hK.vdd]
    · rintro ⟨B, -, C, -, B', -, C', -, h3, h4, h5, h6, rfl⟩
      obtain ⟨E, F, hd, h7⟩ := (hK.vP _).1 h3
      obtain ⟨E', F', hd', h8⟩ := (hK.vP _).1 h4
      rw [h7, h8, hK.le hd hd']
      rw [hK.vdd, ZFSet.pair_inj] at h7 h8
      rw [h7.1, h8.1] at h5
      rw [h7.2, h8.2] at h6
      exact ⟨hK.sub.1 h5, hK.sub.1 h6⟩

/-- the bits of a condition of the generic poset -/
def p4_bits (E F : Finset ℕ) : Cond :=
  ⟨fun x => if x.2 = 0 then (if x.1 ∈ E then some true else if x.1 ∈ F then some false else none)
    else none, ((E ∪ F) ×ˢ ({0} : Finset ℕ)).finite_toSet.subset (by
      rintro ⟨n, k⟩ h
      by_contra h'
      apply h
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_union,
        Finset.mem_singleton, not_and_or, not_or] at h'
      show (if k = 0 then (if n ∈ E then some true else if n ∈ F then some false else none)
        else none) = none
      rcases h' with ⟨h1, h2⟩ | h1
      · rw [if_neg h1, if_neg h2, ite_self]
      · rw [if_neg h1])⟩

theorem p4_bits_zero (E F : Finset ℕ) (n : ℕ) : (p4_bits E F).1 (n, 0) =
    if n ∈ E then some true else if n ∈ F then some false else none := rfl
theorem p4_bits_succ (E F : Finset ℕ) (n k : ℕ) : (p4_bits E F).1 (n, k+1) = none := rfl

theorem p4_col (p : Cond) (b : Bool) : ∃ E : Finset ℕ, ∀ n, n ∈ E ↔ p.1 (n, 0) = some b := by
  have h : {n | p.1 (n, 0) = some b}.Finite := by
    refine (p.2.image Prod.fst).subset ?_
    intro n hn
    refine ⟨(n, 0), ?_, rfl⟩
    show p.1 (n, 0) ≠ none
    rw [show p.1 (n, 0) = some b from hn]; exact Option.some_ne_none b
  exact ⟨h.toFinset, fun n => h.mem_toFinset⟩

theorem p4_join_le (p q : Cond) : join p q ≤ p := by
  intro x b h
  show (p.1 x).orElse (fun _ => q.1 x) = some b
  rw [h]; rfl

theorem p4_comb {p r : Cond} (hr : r ≤ p) {E F : Finset ℕ} (hd : Disjoint E F)
    (hE : ∀ n, p.1 (n, 0) = some true → n ∈ E) (hF : ∀ n, p.1 (n, 0) = some false → n ∈ F) :
    ∃ s : ℕ → Bool, ∃ q ≤ p, q ≤ aut (Equiv.refl ℕ) s r ∧ (∀ n ∈ E, q.1 (n, 0) = some true) ∧
      ∀ n ∈ F, q.1 (n, 0) = some false := by
  classical
  have hd' := Finset.disjoint_left.1 hd
  let s : ℕ → Bool := fun n => decide ((n ∈ E ∧ r.1 (n, 0) = some false) ∨
    (n ∈ F ∧ r.1 (n, 0) = some true))
  have h0 : ∀ n, (aut (Equiv.refl ℕ) s r).1 (n, 0) = (r.1 (n, 0)).map (fun b => xor (s n) b) :=
    fun n => aut_zero _ _ _ _
  have hq : ∀ n, (join (aut (Equiv.refl ℕ) s r) (p4_bits E F)).1 (n, 0) =
      ((r.1 (n, 0)).map (fun b => xor (s n) b)).orElse (fun _ => (p4_bits E F).1 (n, 0)) := by
    intro n; rw [← h0]; rfl
  refine ⟨s, join (aut (Equiv.refl ℕ) s r) (p4_bits E F), (p4_join_le _ _).trans ?_,
    p4_join_le _ _, fun n hn => ?_, fun n hn => ?_⟩
  · rintro ⟨n, k⟩ b h
    have h1 := hr _ _ h
    cases k with
    | succ k => exact h1
    | zero =>
      rw [h0, h1]
      cases b
      · have h2 := hF n h
        have h3 : n ∉ E := fun h3 => hd' h3 h2
        simp [s, h1, h3]
      · have h2 := hE n h
        have h3 : n ∉ F := hd' h2
        simp [s, h1, h3]
  · rw [hq, p4_bits_zero, if_pos hn]
    have h3 : n ∉ F := hd' hn
    rcases h : r.1 (n, 0) with _ | _ | _ <;> simp [s, h, hn, h3]
  · have h3 : n ∉ E := fun h3 => hd' h3 hn
    rw [hq, p4_bits_zero, if_neg h3, if_pos hn]
    rcases h : r.1 (n, 0) with _ | _ | _ <;> simp [s, h, hn, h3]

theorem ev_generic : Ev (fun N G =>
    IsGenericFilter (Vof S0 N G) (val N G nP) (val N G nle) (Gs N G)) := by
  refine ((p4_ev_K.and ev_bits).and ((ev_cond.and ev_mem).and (Ev.dc (fun l q => ∃ δ, l = [δ] ∧
    ∃ E F : Finset ℕ, Disjoint E F ∧ FMem (dd E F) δ q ∧ (∀ n ∈ E, q.1 (n, 0) = some true) ∧
      ∀ n ∈ F, q.1 (n, 0) = some false)))).mono ?_
  rintro N G ⟨⟨hK, hb⟩, ⟨hc, hm⟩, hdc⟩
  refine ⟨?_, ⟨_, ∅, ∅, Finset.disjoint_empty_left _, by simp, by simp, rfl⟩, ?_, ?_, ?_⟩
  · rintro p ⟨E, F, hd, -, -, rfl⟩
    exact (hK.vP _).2 ⟨E, F, hd, rfl⟩
  · rintro _ ⟨E, F, hd, h1, h2, rfl⟩ q hq h
    obtain ⟨E', F', hd', rfl⟩ := (hK.vP _).1 hq
    obtain ⟨h3, h4⟩ := (hK.le hd hd').1 h
    exact ⟨E', F', hd', fun n hn => h1 n (h3 hn), fun n hn => h2 n (h4 hn), rfl⟩
  · rintro _ ⟨E, F, hd, h1, h2, rfl⟩ _ ⟨E', F', hd', h1', h2', rfl⟩
    have h3 : ∀ n ∈ E ∪ E', single (n, 0) true ∈ G := fun n hn =>
      (Finset.mem_union.1 hn).elim (h1 n) (h1' n)
    have h4 : ∀ n ∈ F ∪ F', single (n, 0) false ∈ G := fun n hn =>
      (Finset.mem_union.1 hn).elim (h2 n) (h2' n)
    have h5 : Disjoint (E ∪ E') (F ∪ F') := Finset.disjoint_left.2 fun n hn hn' =>
      (hb (n, 0)).2 ⟨h3 n hn, h4 n hn'⟩
    exact ⟨_, ⟨_, _, h5, h3, h4, rfl⟩,
      (hK.le h5 hd).2 ⟨Finset.subset_union_left, Finset.subset_union_left⟩,
      (hK.le h5 hd').2 ⟨Finset.subset_union_right, Finset.subset_union_right⟩⟩
  · rintro _ ⟨δ, hδ, hδ', rfl⟩ hDP hdense
    obtain ⟨p, hp, ⟨δ', h0, E, F, hd, h1, h2, h3⟩ | h1⟩ := hdc [δ] (by simpa using hδ)
    · simp only [List.cons.injEq, and_true] at h0
      subst h0
      exact ⟨_, (hm _ (hK.ddn E F) _ hδ).2 ⟨p, hp, h1⟩, E, F, hd,
        fun n hn => (hc p).1 hp _ _ (h2 n hn), fun n hn => (hc p).1 hp _ _ (h3 n hn), rfl⟩
    · exfalso
      obtain ⟨Ep, hEp⟩ := p4_col p true
      obtain ⟨Fp, hFp⟩ := p4_col p false
      have hdp : Disjoint Ep Fp := Finset.disjoint_left.2 fun n hn hn' => by
        have := ((hEp n).1 hn).symm.trans ((hFp n).1 hn')
        cases this
      obtain ⟨d, hd, hle⟩ := hdense _ ((hK.vP _).2 ⟨Ep, Fp, hdp, rfl⟩)
      obtain ⟨E, F, hEF, rfl⟩ := (hK.vP _).1 (hDP hd)
      obtain ⟨h2, h3⟩ := (hK.le hEF hdp).1 hle
      obtain ⟨r0, hr0, h4⟩ := (hm _ (hK.ddn E F) _ hδ).1 hd
      obtain ⟨r, -, hr1, hr2⟩ := hK.filt.dir _ hp _ hr0
      obtain ⟨s, q, hq1, hq2, hq3, hq4⟩ := p4_comb hr1 hEF (fun n hn => h2 ((hEp n).2 hn))
        (fun n hn => h3 ((hFp n).2 hn))
      obtain ⟨e, he⟩ := hδ'.supp
      have h5 := FMem.map (aut (Equiv.refl ℕ) s) (h4.mono hr2)
      rw [flip_dd] at h5
      have h6 := h5.congr (FEq.refl _ _) ((he _ ⟨Equiv.refl ℕ, s, fun _ _ => rfl, rfl⟩).feq _)
      exact h1 q hq1 ⟨δ, rfl, E, F, hEF, h6.mono hq2, hq3, hq4⟩

/-- name of the generic filter -/
def p4_g : Name Cond :=
  .mk {x : Finset ℕ × Finset ℕ // Disjoint x.1 x.2} (fun x => dd x.1.1 x.1.2)
    (fun x => p4_bits x.1.1 x.1.2)

theorem p4_g_HS : HS S1 p4_g := by
  refine HS.intro ∅ ?_ (fun x => HS01 (HS_dd _ _))
  rintro _ ⟨π, -, rfl⟩ ⟨⟨E, F⟩, hd⟩
  refine ⟨⟨(E.map π.toEmbedding, F.map π.toEmbedding), (Finset.disjoint_map _).2 hd⟩, ?_,
    map_dd π _ E F⟩
  show aut π (fun _ => false) (p4_bits E F) = p4_bits (E.map π.toEmbedding) (F.map π.toEmbedding)
  apply Subtype.ext; funext ⟨n, k⟩
  cases k with
  | zero =>
    rw [aut_zero, p4_bits_zero, p4_bits_zero]
    simp only [Finset.mem_map_equiv]
    split_ifs <;> rfl
  | succ k => rw [aut_succ, p4_bits_succ, p4_bits_succ]

theorem ev_gset : Ev (fun N G => ∃ g ∈ Vof S1 N G, ∀ p : ZFSet.{0}, p ∈ g ↔ p ∈ Gs N G) := by
  refine ((Ev.const p4_g).and (p4_ev_K.and ev_cond)).mono ?_
  rintro N G ⟨hg, hK, hc⟩
  refine ⟨_, ⟨_, hg, p4_g_HS, rfl⟩, fun p => ?_⟩
  have h : ∀ E F : Finset ℕ, Disjoint E F → (p4_bits E F ∈ G ↔
      (∀ n ∈ E, single (n, 0) true ∈ G) ∧ ∀ n ∈ F, single (n, 0) false ∈ G) := by
    intro E F hd
    rw [hc]
    constructor
    · intro h
      refine ⟨fun n hn => h _ _ ?_, fun n hn => h _ _ ?_⟩
      · rw [p4_bits_zero, if_pos hn]
      · rw [p4_bits_zero, if_neg (fun h' => Finset.disjoint_left.1 hd h' hn), if_pos hn]
    · rintro ⟨h1, h2⟩ ⟨n, k⟩ b hb
      cases k with
      | succ k => rw [p4_bits_succ] at hb; cases hb
      | zero =>
        rw [p4_bits_zero] at hb
        split_ifs at hb with h3 h4
        · cases hb; exact h1 n h3
        · cases hb; exact h2 n h4
  rw [val_mem]
  constructor
  · rintro ⟨⟨⟨E, F⟩, hd⟩, h1, -, rfl⟩
    exact ⟨E, F, hd, ((h E F hd).1 h1).1, ((h E F hd).1 h1).2, rfl⟩
  · rintro ⟨E, F, hd, h1, h2, rfl⟩
    exact ⟨⟨(E, F), hd⟩, (h E F hd).2 ⟨h1, h2⟩, hK.ddn E F, rfl⟩
/-! ### evaluation of `ℙ`-names in `ZFSet` -/

/-- evaluation of `ℙ`-names by the filter `H` -/
noncomputable def p5_valG (H : Set ZFSet.{0}) (τ : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range (fun z : {z : {z : ZFSet.{0} // z ∈ τ} //
    ∃ σ p : ZFSet.{0}, z.1 = ZFSet.pair σ p ∧ p ∈ H} => p5_valG H z.2.choose)
termination_by ZFSet.rank τ
decreasing_by
  obtain ⟨p, h1, _⟩ := z.2.choose_spec
  have h2 : ({z.2.choose} : ZFSet.{0}) ∈ z.1.1 := by
    have h3 : ({z.2.choose} : ZFSet.{0}) ∈ ZFSet.pair z.2.choose p :=
      ZFSet.mem_pair.2 (Or.inl rfl)
    exact Eq.mpr (congrArg (fun t => ({z.2.choose} : ZFSet.{0}) ∈ t) h1) h3
  exact ((ZFSet.rank_lt_of_mem (ZFSet.mem_singleton.2 rfl)).trans
    (ZFSet.rank_lt_of_mem h2)).trans (ZFSet.rank_lt_of_mem z.1.2)

theorem p5_valG_mem (H : Set ZFSet.{0}) (τ y : ZFSet.{0}) : y ∈ p5_valG H τ ↔
    ∃ σ p : ZFSet.{0}, ZFSet.pair σ p ∈ τ ∧ p ∈ H ∧ y = p5_valG H σ := by
  rw [p5_valG, ZFSet.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨p, h1, h2⟩ := z.2.choose_spec
    exact ⟨_, p, h1 ▸ z.1.2, h2, rfl⟩
  · rintro ⟨σ, p, h1, h2, rfl⟩
    have h3 : ∃ σ' p' : ZFSet.{0}, ZFSet.pair σ p = ZFSet.pair σ' p' ∧ p' ∈ H :=
      ⟨σ, p, rfl, h2⟩
    refine ⟨⟨⟨_, h1⟩, h3⟩, ?_⟩
    obtain ⟨p', h4, _⟩ := h3.choose_spec
    exact congrArg (p5_valG H) (ZFSet.pair_inj.1 h4).1.symm

/-! ### elements of names -/

/-- `(u, r)` is an element of `τ` -/
def p5_El (u : Name Cond) (r : Cond) (τ : Name Cond) : Prop := ∃ i : τ.I, u = τ.c i ∧ r = τ.w i
def p5_ch (u τ : Name Cond) : Prop := ∃ i : τ.I, u = τ.c i

theorem p5_El.ch {u τ : Name Cond} {r : Cond} (h : p5_El u r τ) : p5_ch u τ :=
  let ⟨i, h, _⟩ := h; ⟨i, h⟩

theorem p5_wf : WellFounded p5_ch := by
  refine ⟨fun τ => ?_⟩
  induction τ with
  | mk ι σ p ih => exact ⟨_, by rintro _ ⟨i, rfl⟩; exact ih i⟩

/-- `π` is three steps below `τ` -/
def p5_GC (π τ : Name Cond) : Prop := ∃ a b, p5_ch a τ ∧ p5_ch b a ∧ p5_ch π b

theorem p5_GC_wf : WellFounded p5_GC :=
  Subrelation.wf (r := Relation.TransGen p5_ch)
    (fun {_ _} ⟨_, _, h1, h2, h3⟩ => .tail (.tail (.single h3) h2) h1) p5_wf.transGen

theorem p5_SEq_iff (σ τ : Name Cond) : SEq σ τ ↔
    (∀ u r, p5_El u r σ → ∃ v, p5_El v r τ ∧ SEq u v) ∧
    (∀ v r, p5_El v r τ → ∃ u, p5_El u r σ ∧ SEq u v) := by
  have key : SEq σ τ ↔ (∀ i : σ.I, ∃ j : τ.I, σ.w i = τ.w j ∧ SEq (σ.c i) (τ.c j)) ∧
      (∀ j : τ.I, ∃ i : σ.I, σ.w i = τ.w j ∧ SEq (σ.c i) (τ.c j)) := by
    cases σ; cases τ; exact Iff.rfl
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨i, rfl, rfl⟩
      obtain ⟨j, h3, h4⟩ := h1 i
      exact ⟨_, ⟨j, rfl, h3⟩, h4⟩
    · rintro _ _ ⟨j, rfl, rfl⟩
      obtain ⟨i, h3, h4⟩ := h2 j
      exact ⟨_, ⟨i, rfl, h3.symm⟩, h4⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro i
      obtain ⟨_, ⟨j, rfl, h3⟩, h4⟩ := h1 _ _ ⟨i, rfl, rfl⟩
      exact ⟨j, h3, h4⟩
    · intro j
      obtain ⟨_, ⟨i, rfl, h3⟩, h4⟩ := h2 _ _ ⟨j, rfl, rfl⟩
      exact ⟨i, h3.symm, h4⟩

theorem p5_El_map (g : Cond ≃o Cond) (u' : Name Cond) (r' : Cond) (τ : Name Cond) :
    p5_El u' r' (τ.map g) ↔ ∃ u r, p5_El u r τ ∧ u' = u.map g ∧ r' = g r := by
  cases τ
  constructor
  · rintro ⟨i, rfl, rfl⟩; exact ⟨_, _, ⟨i, rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨_, _, ⟨i, rfl, rfl⟩, rfl, rfl⟩; exact ⟨i, rfl, rfl⟩

theorem p5_ch_map (g : Cond ≃o Cond) (u' τ : Name Cond) :
    p5_ch u' (τ.map g) ↔ ∃ u, p5_ch u τ ∧ u' = u.map g := by
  cases τ
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩

theorem p5_GC_map (g : Cond ≃o Cond) (u' τ : Name Cond) :
    p5_GC u' (τ.map g) ↔ ∃ u, p5_GC u τ ∧ u' = u.map g := by
  constructor
  · rintro ⟨a', b', h1, h2, h3⟩
    obtain ⟨a, ha, rfl⟩ := (p5_ch_map _ _ _).1 h1
    obtain ⟨b, hb, rfl⟩ := (p5_ch_map _ _ _).1 h2
    obtain ⟨u, hu, rfl⟩ := (p5_ch_map _ _ _).1 h3
    exact ⟨u, ⟨a, b, ha, hb, hu⟩, rfl⟩
  · rintro ⟨u, ⟨a, b, ha, hb, hu⟩, rfl⟩
    exact ⟨a.map g, b.map g, (p5_ch_map _ _ _).2 ⟨a, ha, rfl⟩, (p5_ch_map _ _ _).2 ⟨b, hb, rfl⟩,
      (p5_ch_map _ _ _).2 ⟨u, hu, rfl⟩⟩

theorem p5_ch_SEq {τ τ' u : Name Cond} (h : SEq τ τ') (hu : p5_ch u τ) :
    ∃ u', p5_ch u' τ' ∧ SEq u u' := by
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨v, h1, h2⟩ := ((p5_SEq_iff _ _).1 h).1 _ _ ⟨i, rfl, rfl⟩
  exact ⟨v, h1.ch, h2⟩

theorem p5_GC_SEq {τ τ' u : Name Cond} (h : SEq τ τ') (hu : p5_GC u τ) :
    ∃ u', p5_GC u' τ' ∧ SEq u u' := by
  obtain ⟨a, b, h1, h2, h3⟩ := hu
  obtain ⟨a', h4, h5⟩ := p5_ch_SEq h h1
  obtain ⟨b', h6, h7⟩ := p5_ch_SEq h5 h2
  obtain ⟨u', h8, h9⟩ := p5_ch_SEq h7 h3
  exact ⟨u', ⟨a', b', h4, h6, h8⟩, h9⟩

theorem p5_HS_def (S : Supp Cond) (τ : Name Cond) : HS S τ ↔
    (∃ e, ∀ g ∈ S.H e, SEq (τ.map g) τ) ∧ ∀ i, HS S (τ.c i) := by
  cases τ; exact Iff.rfl

theorem p5_HS_ch {S : Supp Cond} {τ u : Name Cond} (h : HS S τ) (hu : p5_ch u τ) : HS S u := by
  obtain ⟨i, rfl⟩ := hu; exact h.child i

theorem p5_val_mem (N : Set (Name Cond)) (G : Set Cond) (τ : Name Cond) (z : ZFSet.{0}) :
    z ∈ val N G τ ↔ ∃ u r, p5_El u r τ ∧ r ∈ G ∧ u ∈ N ∧ z = val N G u := by
  rw [val_mem]
  constructor
  · rintro ⟨i, h1, h2, h3⟩; exact ⟨_, _, ⟨i, rfl, rfl⟩, h1, h2, h3⟩
  · rintro ⟨_, _, ⟨i, rfl, rfl⟩, h1, h2, h3⟩; exact ⟨i, h1, h2, h3⟩

/-! ### conditions -/

theorem p5_le_single {p : Cond} {x : ℕ × ℕ} {b : Bool} : p ≤ single x b ↔ p.1 x = some b := by
  constructor
  · intro h; exact h x b (if_pos rfl)
  · intro h y b' hy
    have hy' : (if y = x then some b else none) = some b' := hy
    by_cases hxy : y = x
    · rw [if_pos hxy] at hy'; rw [hxy, h, hy']
    · rw [if_neg hxy] at hy'; cases hy'

theorem p5_lb {G : Set Cond} (hG : Filt G) (b : Bool) (s : Finset ℕ)
    (h : ∀ n ∈ s, single (n, 0) b ∈ G) (p : Cond) (hp : p ∈ G) :
    ∃ r ∈ G, r ≤ p ∧ ∀ n ∈ s, r.1 (n, 0) = some b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨p, hp, le_rfl, by simp⟩
  | insert a s _ ih =>
    obtain ⟨r, hr, h1, h2⟩ := ih (fun n hn => h n (Finset.mem_insert_of_mem hn))
    obtain ⟨t, ht, h3, h4⟩ := hG.dir r hr _ (h a (Finset.mem_insert_self _ _))
    refine ⟨t, ht, h3.trans h1, fun n hn => ?_⟩
    rcases Finset.mem_insert.1 hn with rfl | hn
    · exact p5_le_single.1 h4
    · exact h3 _ _ (h2 n hn)

theorem p5_bits_fin (b : Bool) (p : Cond) : {n : ℕ | p.1 (n, 0) = some b}.Finite := by
  refine (p.2.preimage (f := fun n : ℕ => (n, 0)) (fun a _ c _ h => congrArg Prod.fst h)).subset ?_
  intro n hn
  show p.1 (n, 0) ≠ none
  rw [show p.1 (n, 0) = some b from hn]
  simp

/-- the bits of value `b` in column `0` -/
noncomputable def p5_bits (b : Bool) (p : Cond) : Finset ℕ := (p5_bits_fin b p).toFinset

theorem p5_mem_bits {b : Bool} {p : Cond} {n : ℕ} : n ∈ p5_bits b p ↔ p.1 (n, 0) = some b :=
  (p5_bits_fin b p).mem_toFinset

theorem p5_bits_disj (p : Cond) : Disjoint (p5_bits true p) (p5_bits false p) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  rw [p5_mem_bits] at h1 h2
  rw [h1] at h2
  simp at h2

/-- forget column `0` -/
def p5_hi (p : Cond) : Cond := ⟨fun x => if x.2 = 0 then none else p.1 x, p.2.subset (by
  intro x hx
  show p.1 x ≠ none
  intro h
  refine hx ?_
  show (if x.2 = 0 then none else p.1 x) = none
  rw [h, ite_self])⟩

theorem p5_le_hi (p : Cond) : p ≤ p5_hi p := by
  intro x b h
  have h' : (if x.2 = 0 then none else p.1 x) = some b := h
  by_cases hx : x.2 = 0
  · rw [if_pos hx] at h'; cases h'
  · rwa [if_neg hx] at h'

theorem p5_hi_aut (ρ : Equiv.Perm ℕ) (s : ℕ → Bool) (p : Cond) :
    p5_hi (aut ρ (fun _ => false) p) = aut ρ s (p5_hi p) := by
  apply Subtype.ext; funext ⟨n, k⟩
  cases k with
  | zero => rfl
  | succ k => rfl

theorem p5_bits_aut (ρ : Equiv.Perm ℕ) (b : Bool) (p : Cond) :
    p5_bits b (aut ρ (fun _ => false) p) = (p5_bits b p).map ρ.toEmbedding := by
  ext n
  rw [p5_mem_bits, aut_zero, Finset.mem_map]
  constructor
  · intro h
    exact ⟨ρ.symm n, p5_mem_bits.2 (by simpa using h), by simp⟩
  · rintro ⟨m, hm, rfl⟩
    have := p5_mem_bits.1 hm
    simp [this]

/-! ### from `S1` to `S0` -/

/-- the `ℙ`-name (as a name over the ground model) of a name over the extension -/
noncomputable def p5_W : Name Cond → Name Cond
  | .mk ι σ p => .mk ι
    (fun i => pr (p5_W (σ i)) (dd (p5_bits true (p i)) (p5_bits false (p i))))
    (fun i => p5_hi (p i))

theorem p5_El_W (u : Name Cond) (r : Cond) (τ : Name Cond) : p5_El u r (p5_W τ) ↔
    ∃ c p, p5_El c p τ ∧ u = pr (p5_W c) (dd (p5_bits true p) (p5_bits false p)) ∧
      r = p5_hi p := by
  cases τ
  constructor
  · rintro ⟨i, rfl, rfl⟩; exact ⟨_, _, ⟨i, rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨_, _, ⟨i, rfl, rfl⟩, rfl, rfl⟩; exact ⟨i, rfl, rfl⟩

theorem p5_W_SEq (τ : Name Cond) : ∀ τ', SEq τ τ' → SEq (p5_W τ) (p5_W τ') := by
  induction τ using p5_wf.induction with
  | _ τ ih =>
    intro τ' h
    obtain ⟨h1, h2⟩ := (p5_SEq_iff _ _).1 h
    refine (p5_SEq_iff _ _).2 ⟨?_, ?_⟩
    · intro u r hu
      obtain ⟨c, p, h3, rfl, rfl⟩ := (p5_El_W _ _ _).1 hu
      obtain ⟨c', h4, h5⟩ := h1 c p h3
      exact ⟨_, (p5_El_W _ _ _).2 ⟨c', p, h4, rfl, rfl⟩, SEq.pr (ih c h3.ch c' h5) (SEq.refl _)⟩
    · intro u r hu
      obtain ⟨c, p, h3, rfl, rfl⟩ := (p5_El_W _ _ _).1 hu
      obtain ⟨c', h4, h5⟩ := h2 c p h3
      exact ⟨_, (p5_El_W _ _ _).2 ⟨c', p, h4, rfl, rfl⟩, SEq.pr (ih c' h4.ch c h5) (SEq.refl _)⟩

theorem p5_W_map (ρ : Equiv.Perm ℕ) (s : ℕ → Bool) (τ : Name Cond) :
    SEq ((p5_W τ).map (aut ρ s)) (p5_W (τ.map (aut ρ (fun _ => false)))) := by
  induction τ using p5_wf.induction with
  | _ τ ih =>
    have key : ∀ c p, p5_El c p τ →
        SEq ((pr (p5_W c) (dd (p5_bits true p) (p5_bits false p))).map (aut ρ s))
          (pr (p5_W (c.map (aut ρ (fun _ => false))))
            (dd (p5_bits true (aut ρ (fun _ => false) p))
              (p5_bits false (aut ρ (fun _ => false) p)))) := by
      intro c p h
      rw [map_pr, p5_bits_aut, p5_bits_aut]
      exact SEq.pr (ih c h.ch) (map_dd ρ s _ _)
    refine (p5_SEq_iff _ _).2 ⟨?_, ?_⟩
    · intro u r hu
      obtain ⟨_, _, h1, rfl, rfl⟩ := (p5_El_map _ _ _ _).1 hu
      obtain ⟨c, p, h3, rfl, rfl⟩ := (p5_El_W _ _ _).1 h1
      exact ⟨_, (p5_El_W _ _ _).2 ⟨_, _, (p5_El_map _ _ _ _).2 ⟨c, p, h3, rfl, rfl⟩, rfl,
        (p5_hi_aut ρ s p).symm⟩, key c p h3⟩
    · intro u r hu
      obtain ⟨_, _, h1, rfl, rfl⟩ := (p5_El_W _ _ _).1 hu
      obtain ⟨c, p, h3, rfl, rfl⟩ := (p5_El_map _ _ _ _).1 h1
      exact ⟨_, (p5_El_map _ _ _ _).2 ⟨_, _, (p5_El_W _ _ _).2 ⟨c, p, h3, rfl, rfl⟩, rfl,
        p5_hi_aut ρ s p⟩, key c p h3⟩

theorem p5_HS_W (τ : Name Cond) : HS S1 τ → HS S0 (p5_W τ) := by
  induction τ using p5_wf.induction with
  | _ τ ih =>
    intro h
    refine (p5_HS_def _ _).2 ⟨?_, ?_⟩
    · obtain ⟨e, he⟩ := h.supp
      refine ⟨e, ?_⟩
      rintro _ ⟨ρ, s, hρ, rfl⟩
      exact (p5_W_map ρ s τ).trans (p5_W_SEq _ _ (he _ ⟨ρ, hρ, rfl⟩))
    · intro i
      obtain ⟨c, p, h1, h2, _⟩ := (p5_El_W _ _ _).1 ⟨i, rfl, rfl⟩
      rw [h2]
      exact HS.pr (ih c h1.ch (p5_HS_ch h h1.ch)) (HS_dd _ _)

/-! ### from `S0` to `S1` -/

/-- `r` forces `(π, (E, F))` to be in `τ` and `(E, F)` to be in the generic filter -/
def p5_C (τ π : Name Cond) (r : Cond) : Prop := ∃ E F : Finset ℕ, Disjoint E F ∧
  FMem (pr π (dd E F)) τ r ∧ (∀ n ∈ E, r.1 (n, 0) = some true) ∧ ∀ n ∈ F, r.1 (n, 0) = some false

abbrev p5_Path (τ : Name Cond) : Type := Σ i : τ.I, Σ j : (τ.c i).I, ((τ.c i).c j).I
def p5_at {τ : Name Cond} (x : p5_Path τ) : Name Cond := ((τ.c x.1).c x.2.1).c x.2.2
theorem p5_at_GC {τ : Name Cond} (x : p5_Path τ) : p5_GC (p5_at x) τ :=
  ⟨_, _, ⟨x.1, rfl⟩, ⟨x.2.1, rfl⟩, ⟨x.2.2, rfl⟩⟩
theorem p5_GC_at {π τ : Name Cond} (h : p5_GC π τ) : ∃ x : p5_Path τ, π = p5_at x := by
  obtain ⟨_, _, ⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩⟩ := h
  exact ⟨⟨i, j, k⟩, rfl⟩

/-- the name of the value of a `ℙ`-name -/
noncomputable def p5_U : Name Cond → Name Cond :=
  p5_GC_wf.fix (fun τ F => Name.mk {x : p5_Path τ × Cond // p5_C τ (p5_at x.1) x.2}
    (fun x => F (p5_at x.1.1) (p5_at_GC _)) (fun x => x.1.2))

theorem p5_U_eq (τ : Name Cond) : p5_U τ =
    Name.mk {x : p5_Path τ × Cond // p5_C τ (p5_at x.1) x.2}
      (fun x => p5_U (p5_at x.1.1)) (fun x => x.1.2) :=
  p5_GC_wf.fix_eq _ τ

theorem p5_El_U (u : Name Cond) (r : Cond) (τ : Name Cond) : p5_El u r (p5_U τ) ↔
    ∃ π, p5_GC π τ ∧ p5_C τ π r ∧ u = p5_U π := by
  rw [p5_U_eq τ]
  constructor
  · rintro ⟨⟨⟨x, r'⟩, hx⟩, rfl, rfl⟩; exact ⟨_, p5_at_GC x, hx, rfl⟩
  · rintro ⟨π, h1, h2, rfl⟩
    obtain ⟨x, rfl⟩ := p5_GC_at h1
    exact ⟨⟨⟨x, r⟩, h2⟩, rfl, rfl⟩

theorem p5_C_SEq {τ τ' π π' : Name Cond} {r : Cond} (h : SEq τ τ') (h' : SEq π π')
    (hC : p5_C τ π r) : p5_C τ' π' r := by
  obtain ⟨E, F, h1, h2, h3⟩ := hC
  exact ⟨E, F, h1, h2.congr (SEq.feq (SEq.pr h' (SEq.refl _)) r) (h.feq r), h3⟩

theorem p5_C_map (ρ : Equiv.Perm ℕ) {τ π : Name Cond} {r : Cond} (hC : p5_C τ π r) :
    p5_C (τ.map (aut ρ (fun _ => false))) (π.map (aut ρ (fun _ => false)))
      (aut ρ (fun _ => false) r) := by
  obtain ⟨E, F, h1, h2, h3, h4⟩ := hC
  refine ⟨E.map ρ.toEmbedding, F.map ρ.toEmbedding, (Finset.disjoint_map _).2 h1, ?_, ?_, ?_⟩
  · have := FMem.map (aut ρ (fun _ => false)) h2
    rw [map_pr] at this
    exact this.congr (SEq.feq (SEq.pr (SEq.refl _) (map_dd ρ _ E F)) _) (FEq.refl _ _)
  · intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hn
    rw [aut_zero]; simp [h3 m hm]
  · intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hn
    rw [aut_zero]; simp [h4 m hm]

theorem p5_U_SEq (τ : Name Cond) : ∀ τ', SEq τ τ' → SEq (p5_U τ) (p5_U τ') := by
  induction τ using p5_GC_wf.induction with
  | _ τ ih =>
    intro τ' h
    refine (p5_SEq_iff _ _).2 ⟨?_, ?_⟩
    · intro u r hu
      obtain ⟨π, h1, h2, rfl⟩ := (p5_El_U _ _ _).1 hu
      obtain ⟨π', h3, h4⟩ := p5_GC_SEq h h1
      exact ⟨_, (p5_El_U _ _ _).2 ⟨π', h3, p5_C_SEq h h4 h2, rfl⟩, ih π h1 π' h4⟩
    · intro u r hu
      obtain ⟨π', h1, h2, rfl⟩ := (p5_El_U _ _ _).1 hu
      obtain ⟨π, h3, h4⟩ := p5_GC_SEq h.symm h1
      exact ⟨_, (p5_El_U _ _ _).2 ⟨π, h3, p5_C_SEq h.symm h4 h2, rfl⟩, ih π h3 π' h4.symm⟩

theorem p5_map_symm (g : Cond ≃o Cond) (σ : Name Cond) : (σ.map g).map g.symm = σ := by
  rw [map_map, OrderIso.self_trans_symm, map_refl]

theorem p5_U_map (ρ : Equiv.Perm ℕ) (τ : Name Cond) :
    SEq ((p5_U τ).map (aut ρ (fun _ => false))) (p5_U (τ.map (aut ρ (fun _ => false)))) := by
  induction τ using p5_GC_wf.induction with
  | _ τ ih =>
    refine (p5_SEq_iff _ _).2 ⟨?_, ?_⟩
    · intro u r hu
      obtain ⟨_, _, h1, rfl, rfl⟩ := (p5_El_map _ _ _ _).1 hu
      obtain ⟨π, h2, h3, rfl⟩ := (p5_El_U _ _ _).1 h1
      exact ⟨_, (p5_El_U _ _ _).2 ⟨_, (p5_GC_map _ _ _).2 ⟨π, h2, rfl⟩, p5_C_map ρ h3, rfl⟩,
        ih π h2⟩
    · intro u r hu
      obtain ⟨_, h1, h2, rfl⟩ := (p5_El_U _ _ _).1 hu
      obtain ⟨π, h3, rfl⟩ := (p5_GC_map _ _ _).1 h1
      have h4 := p5_C_map ρ.symm h2
      have e : aut ρ.symm (fun _ => false) = (aut ρ (fun _ => false)).symm :=
        (aut_symm ρ (fun _ => false)).symm
      rw [e] at h4
      simp only [p5_map_symm] at h4
      exact ⟨_, (p5_El_map _ _ _ _).2 ⟨_, _, (p5_El_U _ _ _).2 ⟨π, h3, h4, rfl⟩, rfl,
        ((aut ρ (fun _ => false)).apply_symm_apply r).symm⟩, ih π h3⟩

theorem p5_HS_U (τ : Name Cond) : HS S1 τ → HS S1 (p5_U τ) := by
  induction τ using p5_GC_wf.induction with
  | _ τ ih =>
    intro h
    refine (p5_HS_def _ _).2 ⟨?_, ?_⟩
    · obtain ⟨e, he⟩ := h.supp
      refine ⟨e, ?_⟩
      rintro _ ⟨ρ, hρ, rfl⟩
      exact (p5_U_map ρ τ).trans (p5_U_SEq _ _ (he _ ⟨ρ, hρ, rfl⟩))
    · intro i
      obtain ⟨π, h1, _, h2⟩ := (p5_El_U _ _ _).1 ⟨i, rfl, rfl⟩
      rw [h2]
      obtain ⟨a, b, h3, h4, h5⟩ := id h1
      exact ih π h1 (p5_HS_ch (p5_HS_ch (p5_HS_ch h h3) h4) h5)

/-! ### closure of `N` -/

theorem p5_op (F : Name Cond → Name Cond) :
    Ev (fun N (_ : Set Cond) => ∀ a ∈ N, F a ∈ N) :=
  (Ev.sk (fun l y => ∃ a, l = [a] ∧ y = F a)).mono fun N _ h a ha => by
    obtain ⟨_, hy, a', h1, rfl⟩ := h [a] (by simpa using ha) ⟨_, a, rfl, rfl⟩
    obtain rfl : a = a' := by simpa using h1
    exact hy

theorem p5_sk2 (R : Name Cond → Name Cond → Name Cond → Prop) :
    Ev (fun N (_ : Set Cond) => ∀ a ∈ N, ∀ b ∈ N, (∃ y, R a b y) → ∃ y ∈ N, R a b y) :=
  (Ev.sk (fun l y => ∃ a b, l = [a, b] ∧ R a b y)).mono fun N _ h a ha b hb hy => by
    obtain ⟨y, hy⟩ := hy
    obtain ⟨y, hy, a', b', h1, h2⟩ := h [a, b] (by simp [ha, hb]) ⟨y, a, b, rfl, hy⟩
    obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using h1
    exact ⟨y, hy, h2⟩

theorem ev_ext : Ev (fun N G =>
    IsForcingExtension (Vof S0 N G) (val N G nP) (Gs N G) (Vof S1 N G)) := by
  have hsW := Ev.all fun r : Cond => p5_sk2 (fun u τ y => p5_El y r τ ∧
    u = pr (p5_W y) (dd (p5_bits true r) (p5_bits false r)))
  have hsU := Ev.all fun r : Cond => p5_sk2 (fun u τ π => p5_GC π τ ∧ p5_C τ π r ∧ u = p5_U π)
  refine (Ev.filt.and (ev_names.and (ev_cond.and (ev_an_inj.and (ev_val_st.and (ev_val_dd.and
    (ev_val_nP.and (ev_val_pr.and (ev_upr_mem.and (ev_mem.and ((p5_op p5_W).and
      ((p5_op p5_U).and (hsW.and hsU))))))))))))).mono ?_
  clear hsW hsU
  rintro N G ⟨hG, ⟨-, -, -, hddN, -⟩, hCo, hAn, hSt, hDd, hP, hPr, hUp, hM, hW, hU, hsW, hsU⟩
  have hstI : ∀ E E' : Finset ℕ, val N G (st E) = val N G (st E') → E ⊆ E' := by
    intro E E' h n hn
    have h1 : val N G (an n) ∈ val N G (st E') := by rw [← h, hSt]; exact ⟨n, hn, rfl⟩
    obtain ⟨m, hm, h2⟩ := (hSt _ _).1 h1
    rw [hAn _ _ h2]; exact hm
  have hddI : ∀ E F E' F' : Finset ℕ, val N G (dd E F) = val N G (dd E' F') →
      E = E' ∧ F = F' := by
    intro E F E' F' h
    rw [hDd, hDd, ZFSet.pair_inj] at h
    exact ⟨(hstI _ _ h.1).antisymm (hstI _ _ h.1.symm),
      (hstI _ _ h.2).antisymm (hstI _ _ h.2.symm)⟩
  have hWm : ∀ τ ∈ N, ∀ z, z ∈ val N G (p5_W τ) ↔ ∃ c r, p5_El c r τ ∧ c ∈ N ∧ p5_hi r ∈ G ∧
      z = ZFSet.pair (val N G (p5_W c)) (val N G (dd (p5_bits true r) (p5_bits false r))) := by
    intro τ hτ z
    rw [p5_val_mem]
    constructor
    · rintro ⟨u, r', hu, hr, huN, rfl⟩
      obtain ⟨c, r, h1, h2, rfl⟩ := (p5_El_W _ _ _).1 hu
      obtain ⟨y, hy, h3, h4⟩ := hsW r u huN τ hτ ⟨c, h1, h2⟩
      exact ⟨y, r, h3, hy, hr, by rw [h4]; exact hPr _ (hW y hy) _ (hddN _ _)⟩
    · rintro ⟨c, r, h1, h2, h3, rfl⟩
      exact ⟨_, _, (p5_El_W _ _ _).2 ⟨c, r, h1, rfl, rfl⟩, h3, (hUp _ (hW c h2) _ (hddN _ _)).2,
        (hPr _ (hW c h2) _ (hddN _ _)).symm⟩
  have hGs : ∀ r, p5_hi r ∈ G →
      (val N G (dd (p5_bits true r) (p5_bits false r)) ∈ Gs N G ↔ r ∈ G) := by
    intro r hr
    constructor
    · rintro ⟨E, F, h1, h2, h3, h4⟩
      obtain ⟨rfl, rfl⟩ := hddI _ _ _ _ h4
      refine (hCo r).2 ?_
      rintro ⟨n, k⟩ b hb
      cases k with
      | zero =>
        cases b with
        | true => exact h2 n (p5_mem_bits.2 hb)
        | false => exact h3 n (p5_mem_bits.2 hb)
      | succ k => exact (hCo _).1 hr (n, k + 1) b hb
    · intro h
      exact ⟨_, _, p5_bits_disj r, fun n hn => (hCo r).1 h _ _ (p5_mem_bits.1 hn),
        fun n hn => (hCo r).1 h _ _ (p5_mem_bits.1 hn), rfl⟩
  have hWv : ∀ τ, τ ∈ N → p5_valG (Gs N G) (val N G (p5_W τ)) = val N G τ := by
    intro τ
    induction τ using p5_wf.induction with
    | _ τ ih =>
      intro hτ
      ext y
      rw [p5_valG_mem, p5_val_mem]
      constructor
      · rintro ⟨σ, p, h1, h2, rfl⟩
        obtain ⟨c, r, h3, h4, h5, h6⟩ := (hWm τ hτ _).1 h1
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h6
        exact ⟨c, r, h3, (hGs r h5).1 h2, h4, ih c h3.ch h4⟩
      · rintro ⟨c, r, h3, h4, h5, rfl⟩
        have h6 : p5_hi r ∈ G := hG.up r h4 _ (p5_le_hi r)
        exact ⟨_, _, (hWm τ hτ _).2 ⟨c, r, h3, h5, h6, rfl⟩, (hGs r h6).2 h4,
          (ih c h3.ch h5).symm⟩
  have hWp : ∀ τ, τ ∈ N → IsPName (val N G nP) (val N G (p5_W τ)) := by
    intro τ
    induction τ using p5_wf.induction with
    | _ τ ih =>
      intro hτ
      refine IsPName.intro _ ?_ ?_
      · intro z hz
        obtain ⟨c, r, h3, h4, h5, rfl⟩ := (hWm τ hτ _).1 hz
        exact ⟨_, _, rfl, (hP _).2 ⟨_, _, p5_bits_disj r, rfl⟩⟩
      · intro σ p h
        obtain ⟨c, r, h3, h4, h5, h6⟩ := (hWm τ hτ _).1 h
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h6
        exact ih c h3.ch h4
  have hUv : ∀ τ, τ ∈ N → val N G (p5_U τ) = p5_valG (Gs N G) (val N G τ) := by
    intro τ
    induction τ using p5_GC_wf.induction with
    | _ τ ih =>
      intro hτ
      ext y
      rw [p5_valG_mem, p5_val_mem]
      constructor
      · rintro ⟨u, r, hu, hr, huN, rfl⟩
        obtain ⟨π, hπ, h1, ⟨E, F, h2, h3, h4, h5⟩, rfl⟩ :=
          hsU r u huN τ hτ ((p5_El_U _ _ _).1 hu)
        refine ⟨val N G π, val N G (dd E F), ?_, ⟨E, F, h2, ?_, ?_, rfl⟩, ih π h1 hπ⟩
        · rw [← hPr π hπ _ (hddN _ _)]
          exact (hM _ (hUp π hπ _ (hddN _ _)).2 τ hτ).2 ⟨r, hr, h3⟩
        · exact fun n hn => hG.up r hr _ (p5_le_single.2 (h4 n hn))
        · exact fun n hn => hG.up r hr _ (p5_le_single.2 (h5 n hn))
      · rintro ⟨σ, p, h1, ⟨E, F, h2, h3, h4, rfl⟩, rfl⟩
        obtain ⟨a, ra, ha, _, haN, h5⟩ := (p5_val_mem _ _ _ _).1 h1
        have h6 : ({σ} : ZFSet.{0}) ∈ val N G a := by
          rw [← h5]; exact ZFSet.mem_pair.2 (Or.inl rfl)
        obtain ⟨b, rb, hb, _, hbN, h7⟩ := (p5_val_mem _ _ _ _).1 h6
        have h8 : σ ∈ val N G b := by rw [← h7]; exact ZFSet.mem_singleton.2 rfl
        obtain ⟨π, rπ, hπ, _, hπN, rfl⟩ := (p5_val_mem _ _ _ _).1 h8
        have hgc : p5_GC π τ := ⟨a, b, ha.ch, hb.ch, hπ.ch⟩
        rw [← hPr π hπN _ (hddN _ _)] at h1
        obtain ⟨p0, hp0, h9⟩ := (hM _ (hUp π hπN _ (hddN _ _)).2 τ hτ).1 h1
        obtain ⟨p1, hp1, h10, h11⟩ := p5_lb hG true E h3 p0 hp0
        obtain ⟨p2, hp2, h12, h13⟩ := p5_lb hG false F h4 p1 hp1
        exact ⟨p5_U π, p2, (p5_El_U _ _ _).2 ⟨π, hgc, ⟨E, F, h2, h9.mono (h12.trans h10),
          fun n hn => h12 _ _ (h11 n hn), h13⟩, rfl⟩, hp2, hU π hπN, (ih π hgc hπN).symm⟩
  refine ⟨p5_valG (Gs N G), p5_valG_mem _, ?_⟩
  ext x
  constructor
  · rintro ⟨τ, h1, h2, rfl⟩
    exact ⟨_, ⟨_, hW τ h1, p5_HS_W τ h2, rfl⟩, hWp τ h1, (hWv τ h1).symm⟩
  · rintro ⟨_, ⟨τ, h1, h2, rfl⟩, _, rfl⟩
    exact ⟨_, hU τ h1, p5_HS_U τ (HS01 h2), (hUv τ h1).symm⟩
theorem p6_single_self (x : ℕ × ℕ) (b : Bool) : (single x b).1 x = some b := if_pos rfl
theorem p6_le_single (q : Cond) (x : ℕ × ℕ) (b : Bool) : q ≤ single x b ↔ q.1 x = some b := by
  constructor
  · intro h; exact h x b (p6_single_self x b)
  · intro h y c hy
    change (if y = x then some b else none) = some c at hy
    split_ifs at hy with h1
    rw [h1, h, hy]
theorem p6_join_apply (p q : Cond) (x : ℕ × ℕ) :
    (join p q).1 x = (p.1 x).orElse (fun _ => q.1 x) := rfl
theorem p6_join_left (p q : Cond) : join p q ≤ p := by
  intro x b h; rw [p6_join_apply, h]; rfl
theorem p6_join_right (p q : Cond)
    (h : ∀ x b c, p.1 x = some b → q.1 x = some c → b = c) : join p q ≤ q := by
  intro x c hc; rw [p6_join_apply]
  cases hp : p.1 x with
  | none => exact hc
  | some b => rw [h x b c hp hc]; rfl
theorem p6_fresh_row (p : Cond) : ∃ K, ∀ n k, K < n → p.1 (n, k) = none := by
  obtain ⟨K, hK⟩ := (p.2.image Prod.fst).bddAbove
  refine ⟨K, fun n k h => ?_⟩
  by_contra h'
  exact absurd (hK ⟨(n, k), h', rfl⟩) (not_le.2 h)

/-- moving row `n` to a fresh row `m` gives a compatible condition -/
theorem p6_compat (r : Cond) (n m : ℕ) (s : ℕ → Bool) (hm : ∀ k, r.1 (m, k) = none)
    (hs : ∀ x, x ≠ m → s x = false) :
    ∀ x b c, r.1 x = some b → (aut (Equiv.swap n m) s r).1 x = some c → b = c := by
  rintro ⟨x, k⟩ b c h1 h2
  have hxm : x ≠ m := by
    intro h; rw [h, hm k] at h1; cases h1
  by_cases hxn : x = n
  · exfalso
    rw [hxn] at h2
    cases k with
    | zero => rw [aut_zero, Equiv.symm_swap, Equiv.swap_apply_left, hm] at h2; cases h2
    | succ k => rw [aut_succ, Equiv.symm_swap, Equiv.swap_apply_left, hm] at h2; cases h2
  · cases k with
    | zero =>
      rw [aut_zero, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxn hxm, h1, hs x hxm] at h2
      simpa using h2
    | succ k =>
      rw [aut_succ, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxn hxm, h1] at h2
      exact Option.some.inj h2

theorem p6_move (T : Name Cond → ℕ → ℕ → Cond → Prop)
    (hmono : ∀ ρ n m q r, T ρ n m q → r ≤ q → T ρ n m r)
    (hcongr : ∀ ρ ρ' n m q, SEq ρ ρ' → T ρ n m q → T ρ' n m q)
    (hmap : ∀ (π : Equiv.Perm ℕ) ρ n m q, T ρ n m q →
      T (ρ.map (aut π fun _ => false)) (π n) (π m) (aut π (fun _ => false) q)) :
    Ev (fun N G => ∀ ρ ∈ N, HS S1 ρ → ∃ e : Finset ℕ, ∀ n m, n ≠ m → m ∉ e →
      (∃ p ∈ G, T ρ n m p) → ∃ m', m' ≠ m ∧ m' ≠ n ∧ ∃ p ∈ G, T ρ n m' p) := by
  have h1 : Ev (fun N G => ∀ n m : ℕ, Dc N G (fun l q => ∃ ρ, l = [ρ] ∧
      ∃ m', m' ≠ m ∧ m' ≠ n ∧ T ρ n m' q)) :=
    Ev.all fun n => Ev.all fun m => Ev.dc _
  refine (Ev.filt.and h1).mono ?_
  rintro N G ⟨hG, hd⟩ ρ hρ hS
  obtain ⟨e, he⟩ := hS.supp
  refine ⟨e, fun n m hnm hme ⟨p0, hp0, hT⟩ => ?_⟩
  obtain ⟨p, hp, h | h⟩ := hd n m [ρ] (by simpa using hρ)
  · obtain ⟨ρ', h2, m', h3, h4, h5⟩ := h
    cases h2
    exact ⟨m', h3, h4, p, hp, h5⟩
  · exfalso
    obtain ⟨r, -, hr1, hr2⟩ := hG.dir p hp p0 hp0
    obtain ⟨K, hK⟩ := p6_fresh_row r
    obtain ⟨m', hm'⟩ := Infinite.exists_notMem_finset (Finset.range (K + 1) ∪ e ∪ {n, m})
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      not_or, not_lt] at hm'
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hm'
    have hc := p6_compat r m m' (fun _ => false) (fun k => hK m' k h2) (fun _ _ => rfl)
    refine h (join r (aut (Equiv.swap m m') (fun _ => false) r))
      ((p6_join_left _ _).trans hr1) ⟨ρ, rfl, m', h5, h4, ?_⟩
    refine hmono _ _ _ _ _ ?_ (p6_join_right _ _ hc)
    have h6 := hmap (Equiv.swap m m') _ _ _ _ (hmono _ _ _ _ _ hT hr2)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hnm (Ne.symm h4)] at h6
    refine hcongr _ _ _ _ _ (he _ ⟨_, ?_, rfl⟩) h6
    intro x hx
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hme (h ▸ hx)) (fun h => h3 (h ▸ hx))

theorem p6_flip : Ev (fun N G => ∀ ρ ∈ N, HS S0 ρ → ∃ e : Finset ℕ, ∀ n, n ∉ e →
    val N G (an n) ∈ val N G ρ → ∀ (b : Bool) (F : Finset ℕ),
      ∃ m, m ∉ F ∧ single (m, 0) b ∈ G ∧ val N G (an m) ∈ val N G ρ) := by
  have h1 : Ev (fun N G => ∀ (b : Bool) (F : Finset ℕ), Dc N G (fun l q => ∃ ρ, l = [ρ] ∧
      ∃ m, m ∉ F ∧ FMem (an m) ρ q ∧ q.1 (m, 0) = some b)) :=
    Ev.all fun b => Ev.all fun F => Ev.dc _
  refine ((Ev.filt.and h1).and ((ev_mem (Q := Cond)).and ev_names)).mono ?_
  rintro N G ⟨⟨hG, hd⟩, hm, -, han, -⟩ ρ hρ hS
  obtain ⟨e, he⟩ := hS.supp
  refine ⟨e, fun n hne hn b F => ?_⟩
  obtain ⟨p0, hp0, hT⟩ := (hm _ (han n) _ hρ).1 hn
  obtain ⟨p, hp, h | h⟩ := hd b F [ρ] (by simpa using hρ)
  · obtain ⟨ρ', h2, m, h3, h4, h5⟩ := h
    cases h2
    exact ⟨m, h3, hG.up p hp _ ((p6_le_single _ _ _).2 h5), (hm _ (han m) _ hρ).2 ⟨p, hp, h4⟩⟩
  · exfalso
    obtain ⟨r, -, hr1, hr2⟩ := hG.dir p hp p0 hp0
    obtain ⟨K, hK⟩ := p6_fresh_row r
    obtain ⟨m, hm'⟩ := Infinite.exists_notMem_finset (Finset.range (K + 1) ∪ e ∪ F)
    simp only [Finset.mem_union, Finset.mem_range, not_or, not_lt] at hm'
    obtain ⟨⟨h2, h3⟩, h4⟩ := hm'
    have hs : ∃ s : ℕ → Bool, (∀ x, x ≠ m → s x = false) ∧
        ∀ c, r.1 (n, 0) = some c → xor (s m) c = b := by
      cases hr : r.1 (n, 0) with
      | none => exact ⟨fun _ => false, fun _ _ => rfl, fun c hc => by cases hc⟩
      | some c =>
        refine ⟨fun x => if x = m then xor b c else false, fun x hx => if_neg hx, fun d hd => ?_⟩
        cases hd
        show xor (if m = m then xor b c else false) c = b
        rw [if_pos rfl]
        cases b <;> cases c <;> rfl
    obtain ⟨s, hs1, hs2⟩ := hs
    have hc := p6_compat r n m s (fun k => hK m k h2) hs1
    have hle : join (join r (aut (Equiv.swap n m) s r)) (single (m, 0) b) ≤
      join r (aut (Equiv.swap n m) s r) := p6_join_left _ _
    refine h _ (hle.trans ((p6_join_left _ _).trans hr1)) ⟨ρ, rfl, m, h4, ?_, ?_⟩
    · refine FMem.mono ?_ (hle.trans (p6_join_right _ _ hc))
      have h6 := FMem.map (aut (Equiv.swap n m) s) (hT.mono hr2)
      rw [map_an, Equiv.swap_apply_left] at h6
      refine h6.congr (FEq.refl _ _) (SEq.feq (he _ ⟨_, s, ?_, rfl⟩) _)
      intro x hx
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hne (h ▸ hx)) (fun h => h3 (h ▸ hx))
    · rw [p6_join_apply, p6_join_apply, hK m 0 h2, aut_zero, Equiv.symm_swap,
        Equiv.swap_apply_right]
      cases hr : r.1 (n, 0) with
      | none => exact p6_single_self _ _
      | some c =>
        have := hs2 c hr
        show some (xor (s m) c) = some b
        rw [this]

theorem p6_dc (E : Cond → Prop) (h : ∀ p, ∃ q ≤ p, E q) :
    Ev (fun (_ : Set (Name Cond)) (G : Set Cond) => ∃ p ∈ G, E p) :=
  (Ev.dc (fun _ q => E q)).mono fun N G hd => by
    obtain ⟨p, hp, h1 | h1⟩ := hd [] (by simp)
    · exact ⟨p, hp, h1⟩
    · obtain ⟨q, hq, h2⟩ := h p
      exact absurd h2 (h1 q hq)

theorem p6_inf : Ev (fun (_ : Set (Name Cond)) (G : Set Cond) => ∀ (b : Bool) (F : Finset ℕ),
    ∃ n, n ∉ F ∧ single (n, 0) b ∈ G) := by
  refine Ev.all fun b => Ev.all fun F => ?_
  refine (Ev.filt.and (p6_dc (fun q => ∃ n, n ∉ F ∧ q.1 (n, 0) = some b) ?_)).mono ?_
  · intro p
    obtain ⟨K, hK⟩ := p6_fresh_row p
    obtain ⟨m, hm'⟩ := Infinite.exists_notMem_finset (Finset.range (K + 1) ∪ F)
    simp only [Finset.mem_union, Finset.mem_range, not_or, not_lt] at hm'
    refine ⟨join p (single (m, 0) b), p6_join_left _ _, m, hm'.2, ?_⟩
    rw [p6_join_apply, hK m 0 hm'.1]; exact p6_single_self _ _
  · rintro N G ⟨hG, p, hp, n, h1, h2⟩
    exact ⟨n, h1, hG.up p hp _ ((p6_le_single _ _ _).2 h2)⟩

theorem p6_one_ne : oneOrd ≠ (∅ : ZFSet.{0}) := by
  intro h
  have : (∅ : ZFSet.{0}) ∈ oneOrd := ZFSet.mem_singleton.2 rfl
  rw [h] at this
  exact ZFSet.notMem_empty _ this

theorem p6_size {V : Set ZFSet.{0}} {X x y z : ZFSet.{0}}
    (h : EquinumerousIn V X oneOrd ∨ EquinumerousIn V X twoOrd)
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) : x = y ∨ x = z ∨ y = z := by
  have key : ∃ f Y : ZFSet.{0}, (∀ u ∈ Y, u = ∅ ∨ u = oneOrd) ∧ IsBijectionGraph f X Y := by
    rcases h with ⟨f, -, hf⟩ | ⟨f, -, hf⟩
    · exact ⟨f, _, fun u hu => Or.inl (ZFSet.mem_singleton.1 hu), hf⟩
    · exact ⟨f, _, fun u hu => ZFSet.mem_pair.1 hu, hf⟩
  obtain ⟨f, Y, hY, ⟨-, h1, -⟩, h3, -⟩ := key
  obtain ⟨u, hu, hu'⟩ := h1 x hx
  obtain ⟨v, hv, hv'⟩ := h1 y hy
  obtain ⟨w, hw, hw'⟩ := h1 z hz
  have h4 : u = v ∨ u = w ∨ v = w := by
    rcases hY u hu with h | h <;> rcases hY v hv with h' | h' <;>
      rcases hY w hw with h'' | h'' <;> simp [h, h', h'']
  rcases h4 with rfl | rfl | rfl
  · exact Or.inl (h3 _ _ _ hu' hv')
  · exact Or.inr (Or.inl (h3 _ _ _ hu' hw'))
  · exact Or.inr (Or.inr (h3 _ _ _ hv' hw'))

theorem p6_bij1 (x : ZFSet.{0}) : IsBijectionGraph {ZFSet.pair x ∅} {x} oneOrd := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    exact ⟨x, ZFSet.mem_singleton.2 rfl, ∅, ZFSet.mem_singleton.2 rfl, ZFSet.mem_singleton.1 hz⟩
  · intro y hy
    exact ⟨∅, ZFSet.mem_singleton.2 rfl, by rw [ZFSet.mem_singleton.1 hy]; exact ZFSet.mem_singleton.2 rfl⟩
  · intro z y1 y2 h1 h2
    rw [ZFSet.mem_singleton, ZFSet.pair_inj] at h1 h2
    rw [h1.2, h2.2]
  · intro z y1 y2 h1 h2
    rw [ZFSet.mem_singleton, ZFSet.pair_inj] at h1 h2
    rw [h1.1, h2.1]
  · intro y hy
    exact ⟨x, ZFSet.mem_singleton.2 rfl, by rw [ZFSet.mem_singleton.1 hy]; exact ZFSet.mem_singleton.2 rfl⟩

theorem p6_bij2 {x y : ZFSet.{0}} (hxy : x ≠ y) :
    IsBijectionGraph {ZFSet.pair x ∅, ZFSet.pair y oneOrd} {x, y} twoOrd := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    rcases ZFSet.mem_pair.1 hz with h | h
    · exact ⟨x, ZFSet.mem_pair.2 (Or.inl rfl), ∅, ZFSet.mem_pair.2 (Or.inl rfl), h⟩
    · exact ⟨y, ZFSet.mem_pair.2 (Or.inr rfl), oneOrd, ZFSet.mem_pair.2 (Or.inr rfl), h⟩
  · intro z hz
    rcases ZFSet.mem_pair.1 hz with h | h
    · exact ⟨∅, ZFSet.mem_pair.2 (Or.inl rfl), by rw [h]; exact ZFSet.mem_pair.2 (Or.inl rfl)⟩
    · exact ⟨oneOrd, ZFSet.mem_pair.2 (Or.inr rfl), by rw [h]; exact ZFSet.mem_pair.2 (Or.inr rfl)⟩
  · intro z y1 y2 h1 h2
    rw [ZFSet.mem_pair, ZFSet.pair_inj, ZFSet.pair_inj] at h1 h2
    rcases h1 with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> rcases h2 with ⟨h2, h4⟩ | ⟨h2, h4⟩
    · rw [h3, h4]
    · exact absurd (h1.symm.trans h2) hxy
    · exact absurd (h2.symm.trans h1) hxy
    · rw [h3, h4]
  · intro z y1 y2 h1 h2
    rw [ZFSet.mem_pair, ZFSet.pair_inj, ZFSet.pair_inj] at h1 h2
    rcases h1 with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> rcases h2 with ⟨h2, h4⟩ | ⟨h2, h4⟩
    · rw [h1, h2]
    · exact absurd (h4.symm.trans h3) p6_one_ne
    · exact absurd (h3.symm.trans h4) p6_one_ne
    · rw [h1, h2]
  · intro z hz
    rcases ZFSet.mem_pair.1 hz with h | h
    · exact ⟨x, ZFSet.mem_pair.2 (Or.inl rfl), by rw [h]; exact ZFSet.mem_pair.2 (Or.inl rfl)⟩
    · exact ⟨y, ZFSet.mem_pair.2 (Or.inr rfl), by rw [h]; exact ZFSet.mem_pair.2 (Or.inr rfl)⟩

theorem p6_two_part {V : Set ZFSet.{0}} {A B C : ZFSet.{0}} (hI : twoOrd ∈ V)
    (hQ : ({ZFSet.pair ∅ B, ZFSet.pair oneOrd C} : ZFSet.{0}) ∈ V) (hB : B ∈ V) (hC : C ∈ V)
    (hBA : B ⊆ A) (hCA : C ⊆ A) (hB0 : ∃ x, x ∈ B) (hC0 : ∃ x, x ∈ C)
    (hd : ∀ x, x ∈ B → x ∈ C → False) (hu : ∀ x ∈ A, x ∈ B ∨ x ∈ C) :
    IsPartitionIn V A twoOrd {ZFSet.pair ∅ B, ZFSet.pair oneOrd C} := by
  have key : ∀ i X : ZFSet.{0}, ZFSet.pair i X ∈ ({ZFSet.pair ∅ B, ZFSet.pair oneOrd C} : ZFSet.{0}) ↔
      (i = ∅ ∧ X = B) ∨ (i = oneOrd ∧ X = C) := by
    intro i X
    rw [ZFSet.mem_pair, ZFSet.pair_inj, ZFSet.pair_inj]
  refine ⟨hI, hQ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases ZFSet.mem_pair.1 hz with h | h
    · exact ⟨∅, ZFSet.mem_pair.2 (Or.inl rfl), B, hB, hBA, h⟩
    · exact ⟨oneOrd, ZFSet.mem_pair.2 (Or.inr rfl), C, hC, hCA, h⟩
  · intro i hi
    rcases ZFSet.mem_pair.1 hi with h | h
    · exact ⟨B, hB, (key _ _).2 (Or.inl ⟨h, rfl⟩)⟩
    · exact ⟨C, hC, (key _ _).2 (Or.inr ⟨h, rfl⟩)⟩
  · intro i X1 X2 h1 h2
    rcases (key _ _).1 h1 with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> rcases (key _ _).1 h2 with ⟨h2, h4⟩ | ⟨h2, h4⟩
    · rw [h3, h4]
    · exact absurd (h2.symm.trans h1) p6_one_ne
    · exact absurd (h1.symm.trans h2) p6_one_ne
    · rw [h3, h4]
  · intro i _ X h
    rcases (key _ _).1 h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    · exact hB0
    · exact hC0
  · intro i _ j _ X1 X2 a h1 h2 h5 h6
    rcases (key _ _).1 h1 with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> rcases (key _ _).1 h2 with ⟨h2, h4⟩ | ⟨h2, h4⟩ <;>
      rw [h3] at h5 <;> rw [h4] at h6
    · rw [h1, h2]
    · exact (hd _ h5 h6).elim
    · exact (hd _ h6 h5).elim
    · rw [h1, h2]
  · intro a ha
    rcases hu a ha with h | h
    · exact ⟨∅, ZFSet.mem_pair.2 (Or.inl rfl), B, (key _ _).2 (Or.inl ⟨rfl, rfl⟩), h⟩
    · exact ⟨oneOrd, ZFSet.mem_pair.2 (Or.inr rfl), C, (key _ _).2 (Or.inr ⟨rfl, rfl⟩), h⟩

/-- the partner function of a partition into small pieces -/
theorem p6_partner {V : Set ZFSet.{0}} {A I R : ZFSet.{0}} (a : ℕ → ZFSet.{0})
    (ha : ∀ n m, a n = a m → n = m) (hA : ∀ z, z ∈ A ↔ ∃ n, z = a n)
    (hR : IsPairsOrSingletonsPartitionIn V A I R) (e : Finset ℕ)
    (he : ∀ n m i X, n ≠ m → ZFSet.pair i X ∈ R → a n ∈ X → a m ∈ X → m ∈ e) :
    ∃ h : ℕ → ℕ, (∀ n, h (h n) = n) ∧ (∀ n, n ∉ e → h n = n) ∧
      (∀ i X n, ZFSet.pair i X ∈ R → a n ∈ X → X = {a n, a (h n)}) := by
  classical
  obtain ⟨⟨-, -, h1, h2, h3, h4, h5, h6⟩, h7⟩ := hR
  have hi : ∀ i X, ZFSet.pair i X ∈ R → i ∈ I ∧ X ⊆ A := by
    intro i X h
    obtain ⟨j, hj, Y, -, hY, h'⟩ := h1 _ h
    rw [ZFSet.pair_inj] at h'
    rw [h'.1, h'.2]; exact ⟨hj, hY⟩
  -- same piece
  let S : ℕ → ℕ → Prop := fun n m => ∃ i X, ZFSet.pair i X ∈ R ∧ a n ∈ X ∧ a m ∈ X
  have huni : ∀ i X j Y n, ZFSet.pair i X ∈ R → ZFSet.pair j Y ∈ R → a n ∈ X → a n ∈ Y → X = Y := by
    intro i X j Y n h h' hn hn'
    have := h5 i (hi _ _ h).1 j (hi _ _ h').1 X Y (a n) h h' hn hn'
    subst this
    exact h3 _ _ _ h h'
  have hS : ∀ n m k, S n m → S n k → n ≠ m → n ≠ k → m = k := by
    rintro n m k ⟨i, X, hX, hn, hm⟩ ⟨j, Y, hY, hn', hk⟩ hnm hnk
    have := huni _ _ _ _ _ hX hY hn hn'
    subst this
    rcases p6_size (h7 i (hi _ _ hX).1 X hX) hn hm hk with h | h | h
    · exact absurd (ha _ _ h) hnm
    · exact absurd (ha _ _ h) hnk
    · exact ha _ _ h
  have hsymm : ∀ n m, S n m → S m n := fun n m ⟨i, X, h, h', h''⟩ => ⟨i, X, h, h'', h'⟩
  let h : ℕ → ℕ := fun n => if H : ∃ m, n ≠ m ∧ S n m then H.choose else n
  have hh : ∀ n m, n ≠ m → S n m → h n = m := by
    intro n m hnm hs
    have H : ∃ m, n ≠ m ∧ S n m := ⟨m, hnm, hs⟩
    have : h n = H.choose := dif_pos H
    rw [this]
    exact hS n _ _ H.choose_spec.2 hs H.choose_spec.1 hnm
  have hh' : ∀ n, h n = n ∨ (n ≠ h n ∧ S n (h n)) := by
    intro n
    by_cases H : ∃ m, n ≠ m ∧ S n m
    · right
      obtain ⟨m, h8, h9⟩ := H
      rw [hh n m h8 h9]; exact ⟨h8, h9⟩
    · left; exact dif_neg H
  refine ⟨h, ?_, ?_, ?_⟩
  · intro n
    rcases hh' n with h8 | ⟨h8, h9⟩
    · rw [h8, h8]
    · exact hh _ _ (Ne.symm h8) (hsymm _ _ h9)
  · intro n hn
    rcases hh' n with h8 | ⟨h8, h9⟩
    · exact h8
    · obtain ⟨i, X, h10, h11, h12⟩ := hsymm _ _ h9
      exact absurd (he _ _ i X (Ne.symm h8) h10 h11 h12) hn
  · intro i X n hX hn
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz
      obtain ⟨k, rfl⟩ := (hA z).1 ((hi _ _ hX).2 hz)
      by_cases hk : n = k
      · exact Or.inl (by rw [hk])
      · exact Or.inr (by rw [hh n k hk ⟨i, X, hX, hn, hz⟩])
    · rintro (rfl | rfl)
      · exact hn
      · rcases hh' n with h8 | ⟨-, j, Y, h9, h10, h11⟩
        · rw [h8]; exact hn
        · rw [huni _ _ _ _ _ hX h9 hn h10]; exact h11

theorem p6_upr_inj {σ τ σ' τ' : Name Cond} (h : upr σ τ = upr σ' τ') : σ = σ' ∧ τ = τ' := by
  simp only [upr, Name.mk.injEq, heq_eq_eq, true_and, and_true] at h
  exact ⟨congrFun h true, congrFun h false⟩
theorem p6_pr_inj {σ τ σ' τ' : Name Cond} (h : pr σ τ = pr σ' τ') : σ = σ' ∧ τ = τ' :=
  p6_upr_inj (p6_upr_inj h).2
theorem p6_pr_cl : Ev (fun N (_ : Set Cond) => ∀ σ τ, pr σ τ ∈ N → σ ∈ N ∧ τ ∈ N) := by
  refine ((Ev.sk (fun l y => ∃ σ τ : Name Cond, l = [pr σ τ] ∧ y = σ)).and
    (Ev.sk (fun l y => ∃ σ τ : Name Cond, l = [pr σ τ] ∧ y = τ))).mono ?_
  rintro N G ⟨h1, h2⟩ σ τ h
  constructor
  · obtain ⟨y, hy, σ', τ', h3, rfl⟩ := h1 [pr σ τ] (by simpa using h) ⟨σ, σ, τ, rfl, rfl⟩
    rw [(p6_pr_inj (List.singleton_inj.1 h3)).1]; exact hy
  · obtain ⟨y, hy, σ', τ', h3, rfl⟩ := h2 [pr σ τ] (by simpa using h) ⟨τ, σ, τ, rfl, rfl⟩
    rw [(p6_pr_inj (List.singleton_inj.1 h3)).2]; exact hy

/-- name of the identity on `X` -/
def p6_idn (X : Name Cond) : Name Cond := .mk X.I (fun i => pr (X.c i) (X.c i)) X.w
theorem p6_SEq_child {g : Cond ≃o Cond} {X : Name Cond} (h : SEq (X.map g) X) (i : X.I) :
    ∃ j : X.I, g (X.w i) = X.w j ∧ SEq ((X.c i).map g) (X.c j) := by
  cases X with
  | mk ι σ p => exact h.1 i
theorem p6_HS_idn {S : Supp Cond} {X : Name Cond} (h : HS S X) : HS S (p6_idn X) := by
  obtain ⟨e, he⟩ := h.supp
  refine HS.intro e ?_ (fun i => HS.pr (h.child i) (h.child i))
  intro g hg i
  obtain ⟨j, h1, h2⟩ := p6_SEq_child (he g hg) i
  refine ⟨j, h1, ?_⟩
  show SEq ((pr (X.c i) (X.c i)).map g) (pr (X.c j) (X.c j))
  rw [map_pr]; exact SEq.pr h2 h2
theorem p6_refl (S : Supp Cond) :
    Ev (fun N G => ∀ X ∈ Vof S N G, EquinumerousIn (Vof S N G) X X) := by
  refine (((Ev.op (fun l => p6_idn (l.headD (nn 0)))).and p6_pr_cl).and
    ((ev_val_pr (Q := Cond)).and (ev_upr_mem (Q := Cond)))).mono ?_
  rintro N G ⟨⟨h1, h2⟩, h3, h4⟩ _ ⟨X, hX, hS, rfl⟩
  have h5 : p6_idn X ∈ N := h1 [X] (by simpa using hX)
  have key : ∀ z, z ∈ val N G (p6_idn X) ↔ ∃ y ∈ val N G X, z = ZFSet.pair y y := by
    intro z
    rw [val_mem]
    constructor
    · rintro ⟨i, h6, h7, h8⟩
      have h9 := (h2 _ _ h7).1
      exact ⟨val N G (X.c i), (val_mem _ _ _ _).2 ⟨i, h6, h9, rfl⟩, h8.trans (h3 _ h9 _ h9)⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, h6, h7, rfl⟩ := (val_mem _ _ _ _).1 hy
      exact ⟨i, h6, (h4 _ h7 _ h7).2, (h3 _ h7 _ h7).symm⟩
  have key' : ∀ x y, ZFSet.pair x y ∈ val N G (p6_idn X) ↔ x ∈ val N G X ∧ x = y := by
    intro x y; rw [key]
    constructor
    · rintro ⟨u, hu, h⟩
      rw [ZFSet.pair_inj] at h
      rw [h.1, h.2]; exact ⟨hu, rfl⟩
    · rintro ⟨hx, rfl⟩; exact ⟨x, hx, rfl⟩
  refine ⟨_, ⟨_, h5, p6_HS_idn hS, rfl⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, h⟩ := (key z).1 hz
    exact ⟨y, hy, y, hy, h⟩
  · exact fun x hx => ⟨x, hx, (key' _ _).2 ⟨hx, rfl⟩⟩
  · intro x y1 y2 ha hb
    exact ((key' _ _).1 ha).2.symm.trans ((key' _ _).1 hb).2
  · intro x y1 y2 ha hb
    exact ((key' _ _).1 ha).2.trans ((key' _ _).1 hb).2.symm
  · exact fun x hx => ⟨x, hx, (key' _ _).2 ⟨hx, rfl⟩⟩

/-- a bijection in the extension moves only finitely many of the generic reals -/
theorem p6_almost : Ev (fun N G => ∀ f ∈ Vof S1 N G, ∀ X Y, IsBijectionGraph f X Y →
    Y ⊆ val N G nA →
    ∃ e : Finset ℕ, ∀ n, n ∉ e → val N G (an n) ∈ X → val N G (an n) ∈ Y) := by
  refine ((p6_move (fun ρ n m q => FMem (pr (an m) (an n)) ρ q) ?_ ?_ ?_).and
    (((ev_mem (Q := Cond)).and ev_names).and
      (((ev_val_pr (Q := Cond)).and (ev_upr_mem (Q := Cond))).and (ev_val_nA.and ev_an_inj)))).mono ?_
  · intro ρ n m q r h hr; exact FMem.mono h hr
  · intro ρ ρ' n m q h h'; exact FMem.congr h' (FEq.refl _ _) (h.feq _)
  · intro π ρ n m q h
    have := FMem.map (aut π fun _ => false) h
    rw [map_pr, map_an, map_an] at this
    exact this
  · rintro N G ⟨hmv, ⟨hm, -, han, -⟩, ⟨hpr, hcl⟩, vA, hinj⟩ _ ⟨ρ, hρ, hS, rfl⟩ X Y hf hY
    obtain ⟨e, he⟩ := hmv ρ hρ hS
    have key : ∀ n m, ZFSet.pair (val N G (an n)) (val N G (an m)) ∈ val N G ρ ↔
        ∃ p ∈ G, FMem (pr (an n) (an m)) ρ p := by
      intro n m
      rw [← hpr _ (han n) _ (han m)]
      exact hm _ (hcl _ (han n) _ (han m)).2 _ hρ
    refine ⟨e, fun k hk hX => ?_⟩
    obtain ⟨y, hy, hyf⟩ := hf.1.2.1 _ hX
    obtain ⟨n, rfl⟩ := (vA y).1 (hY hy)
    by_cases hnk : n = k
    · rw [← hnk]; exact hy
    · exfalso
      obtain ⟨m', h1, -, h2⟩ := he n k hnk hk ((key _ _).1 hyf)
      exact h1 (hinj _ _ (hf.2.1 _ _ _ ((key _ _).2 h2) hyf))

theorem ev_two : Ev (fun N G => ∃ I Q : ZFSet.{0}, IsTwoPiecePartitionIn (Vof S1 N G) (val N G nA) I Q ∧
    ∀ J Q₀ : ZFSet.{0}, IsPartitionIn (Vof S0 N G) (val N G nA) J Q₀ →
      ¬ ArePartitionsIsoIn (Vof S1 N G) I Q J Q₀) := by
  refine ((ev_names.and (ev_bits.and ((ev_val_pr (Q := Cond)).and ((ev_val_upr (Q := Cond)).and
    ((ev_upr_mem (Q := Cond)).and ((ev_val_nat (Q := Cond)).and (ev_val_nA.and (ev_val_nAb.and
    ((p6_refl S1).and (p6_inf.and (p6_flip.and p6_almost))))))))))).and ev_an_inj).mono ?_
  rintro N G ⟨⟨⟨hnn, han, -, -, hA, -, -, hAb⟩, hbits, hpr, hupr, hcl, hnat, vA, vAb, hrefl,
    hinf, hflip, halm⟩, hinj⟩
  have v0 : val N G (nn 0) = ∅ := (hnat 0).2
  have v1 : val N G (upr (nn 0) (nn 0)) = oneOrd := by
    rw [hupr _ (hnn 0) _ (hnn 0), v0]; exact ZFSet.pair_eq_singleton _
  have n1 : upr (nn 0) (nn 0) ∈ N := (hcl _ (hnn 0) _ (hnn 0)).1
  have v2 : val N G (upr (nn 0) (upr (nn 0) (nn 0))) = twoOrd := by
    rw [hupr _ (hnn 0) _ n1, v0, v1]; rfl
  have nQ0 := (hcl _ (hnn 0) _ (hAb false)).2
  have nQ1 := (hcl _ n1 _ (hAb true)).2
  have vQ : val N G (upr (pr (nn 0) (nAb false)) (pr (upr (nn 0) (nn 0)) (nAb true))) =
      {ZFSet.pair ∅ (val N G (nAb false)), ZFSet.pair oneOrd (val N G (nAb true))} := by
    rw [hupr _ nQ0 _ nQ1, hpr _ (hnn 0) _ (hAb false), hpr _ n1 _ (hAb true), v0, v1]
  have hsn : HS S1 (nn 0) := HS.chk _ _
  have hs1 : HS S1 (upr (nn 0) (nn 0)) := HS.upr hsn hsn
  have two_mem : twoOrd ∈ Vof S1 N G := ⟨_, (hcl _ (hnn 0) _ n1).1, HS.upr hsn hs1, v2.symm⟩
  have Q_mem : ({ZFSet.pair ∅ (val N G (nAb false)), ZFSet.pair oneOrd (val N G (nAb true))} :
      ZFSet.{0}) ∈ Vof S1 N G :=
    ⟨_, (hcl _ nQ0 _ nQ1).1, HS.upr (HS.pr hsn (HS_nAb _)) (HS.pr hs1 (HS_nAb _)), vQ.symm⟩
  have hsub : ∀ b, val N G (nAb b) ⊆ val N G nA := by
    intro b z hz
    obtain ⟨n, -, h⟩ := (vAb b z).1 hz
    exact (vA z).2 ⟨n, h⟩
  refine ⟨twoOrd, _, ⟨p6_two_part two_mem Q_mem ⟨_, hAb _, HS_nAb _, rfl⟩
    ⟨_, hAb _, HS_nAb _, rfl⟩ (hsub _) (hsub _) ?_ ?_ ?_ ?_, hrefl _ two_mem⟩, ?_⟩
  · obtain ⟨n, -, h⟩ := hinf false ∅
    exact ⟨_, (vAb _ _).2 ⟨n, h, rfl⟩⟩
  · obtain ⟨n, -, h⟩ := hinf true ∅
    exact ⟨_, (vAb _ _).2 ⟨n, h, rfl⟩⟩
  · intro x h1 h2
    obtain ⟨n, h4, rfl⟩ := (vAb _ _).1 h1
    obtain ⟨m, h5, h3⟩ := (vAb _ _).1 h2
    rw [← hinj _ _ h3] at h5
    exact (hbits (n, 0)).2 ⟨h5, h4⟩
  · intro x hx
    obtain ⟨n, rfl⟩ := (vA x).1 hx
    rcases (hbits (n, 0)).1 with h | h
    · exact Or.inr ((vAb _ _).2 ⟨n, h, rfl⟩)
    · exact Or.inl ((vAb _ _).2 ⟨n, h, rfl⟩)
  · rintro J Q₀ ⟨-, -, k1, k2, k3, -, k5, -⟩ ⟨f, -, hf, hiso⟩
    have piece : ∀ i ∈ twoOrd, ∀ X, ZFSet.pair i X ∈ ({ZFSet.pair ∅ (val N G (nAb false)),
        ZFSet.pair oneOrd (val N G (nAb true))} : ZFSet.{0}) →
        ∃ j ∈ J, ∃ Y ∈ Vof S0 N G, Y ⊆ val N G nA ∧ ZFSet.pair i j ∈ f ∧ ZFSet.pair j Y ∈ Q₀ ∧
          EquinumerousIn (Vof S1 N G) X Y := by
      intro i hi X hX
      obtain ⟨j, hj, h1⟩ := hf.1.2.1 i hi
      obtain ⟨Y, _, h2⟩ := k2 j hj
      obtain ⟨j', _, Y', h3, h4, h5⟩ := k1 _ h2
      rw [ZFSet.pair_inj] at h5
      obtain ⟨rfl, rfl⟩ := h5
      exact ⟨j, hj, Y, h3, h4, h1, h2, hiso i hi j hj X Y h1 hX h2⟩
    obtain ⟨j0, hj0, Y0, hY0, hYA0, hf0, hQ0, g0, hg0, hb0⟩ :=
      piece ∅ (ZFSet.mem_pair.2 (Or.inl rfl)) _ (ZFSet.mem_pair.2 (Or.inl rfl))
    obtain ⟨j1, hj1, Y1, hY1, hYA1, hf1, hQ1, g1, hg1, hb1⟩ :=
      piece oneOrd (ZFSet.mem_pair.2 (Or.inr rfl)) _ (ZFSet.mem_pair.2 (Or.inr rfl))
    obtain ⟨e0, he0⟩ := halm g0 hg0 _ _ hb0 hYA0
    obtain ⟨e1, he1⟩ := halm g1 hg1 _ _ hb1 hYA1
    obtain ⟨ρ, hρ, hS, rfl⟩ := hY1
    obtain ⟨e2, he2⟩ := hflip ρ hρ hS
    obtain ⟨n, hn, hn1⟩ := hinf true (e1 ∪ e2)
    simp only [Finset.mem_union, not_or] at hn
    obtain ⟨m, hm, hm1, hm2⟩ :=
      he2 n hn.2 (he1 n hn.1 ((vAb _ _).2 ⟨n, hn1, rfl⟩)) false e0
    have h5 := he0 m hm ((vAb _ _).2 ⟨m, hm1, rfl⟩)
    have h6 := k5 j0 hj0 j1 hj1 _ _ _ hQ0 hQ1 h5 hm2
    subst h6
    exact p6_one_ne (hf.2.1 _ _ _ hf1 hf0)

/-- an involution of `ℕ` with finite support, coded by a finite function -/
def p6_hh (f : ℕ →₀ ℕ) (n : ℕ) : ℕ := if f n = 0 then n else f n - 1
theorem p6_hh_ex (h : ℕ → ℕ) (e : Finset ℕ) (he : ∀ n, n ∉ e → h n = n) :
    ∃ f : ℕ →₀ ℕ, h = p6_hh f := by
  classical
  refine ⟨Finsupp.onFinset e (fun n => if h n = n then 0 else h n + 1) ?_, ?_⟩
  · intro n hn; by_contra h'; exact hn (if_pos (he n h'))
  · funext n
    show h n = if (if h n = n then 0 else h n + 1) = 0 then n
      else (if h n = n then 0 else h n + 1) - 1
    by_cases h1 : h n = n <;> simp [h1]
/-- the piece of `a_n` -/
def p6_pc (h : ℕ → ℕ) (n : ℕ) : Name Cond := upr (an n) (an (h n))
def p6_J (h : ℕ → ℕ) : Name Cond := .mk ℕ (p6_pc h) (fun _ => ⊤)
def p6_R (h : ℕ → ℕ) : Name Cond := .mk ℕ (fun n => pr (p6_pc h n) (p6_pc h n)) (fun _ => ⊤)
theorem p6_comm {h : ℕ → ℕ} {e : Finset ℕ} (hi : ∀ n, h (h n) = n) (he : ∀ n, n ∉ e → h n = n)
    {π : Equiv.Perm ℕ} (hπ : ∀ n ∈ e, π n = n) (n : ℕ) : π (h n) = h (π n) := by
  by_cases hn : n ∈ e
  · have h1 : h n ∈ e := by
      by_contra h2
      have := he _ h2
      rw [hi] at this
      exact h2 (this ▸ hn)
    rw [hπ _ h1, hπ _ hn]
  · have h1 : π n ∉ e := fun h2 => hn (π.injective (hπ _ h2) ▸ h2)
    rw [he _ hn, he _ h1]
theorem p6_pc_map {h : ℕ → ℕ} {e : Finset ℕ} (hi : ∀ n, h (h n) = n) (he : ∀ n, n ∉ e → h n = n)
    {π : Equiv.Perm ℕ} (hπ : ∀ n ∈ e, π n = n) (s : ℕ → Bool) (n : ℕ) :
    (p6_pc h n).map (aut π s) = p6_pc h (π n) := by
  unfold p6_pc
  rw [map_upr, map_an, map_an, p6_comm hi he hπ]
theorem p6_HS_J {h : ℕ → ℕ} {e : Finset ℕ} (hi : ∀ n, h (h n) = n) (he : ∀ n, n ∉ e → h n = n) :
    HS S0 (p6_J h) := by
  refine HS.intro e ?_ (fun i => HS.upr (HS_an _) (HS_an _))
  rintro _ ⟨π, s, hπ, rfl⟩ (n : ℕ)
  refine ⟨π n, OrderIso.map_top _, ?_⟩
  show SEq ((p6_pc h n).map (aut π s)) (p6_pc h (π n))
  rw [p6_pc_map hi he hπ]; exact SEq.refl _
theorem p6_HS_R {h : ℕ → ℕ} {e : Finset ℕ} (hi : ∀ n, h (h n) = n) (he : ∀ n, n ∉ e → h n = n) :
    HS S0 (p6_R h) := by
  refine HS.intro e ?_ (fun i => HS.pr (HS.upr (HS_an _) (HS_an _)) (HS.upr (HS_an _) (HS_an _)))
  rintro _ ⟨π, s, hπ, rfl⟩ (n : ℕ)
  refine ⟨π n, OrderIso.map_top _, ?_⟩
  show SEq ((pr (p6_pc h n) (p6_pc h n)).map (aut π s)) (pr (p6_pc h (π n)) (p6_pc h (π n)))
  rw [map_pr, p6_pc_map hi he hπ]; exact SEq.refl _

theorem p6_pairs_part {V : Set ZFSet.{0}} {A J R : ZFSet.{0}} (a : ℕ → ZFSet.{0})
    (ha : ∀ n m, a n = a m → n = m) (hA : ∀ z, z ∈ A ↔ ∃ n, z = a n) (h : ℕ → ℕ)
    (hi : ∀ n, h (h n) = n) (hJ : J ∈ V) (hR : R ∈ V)
    (vJ : ∀ z, z ∈ J ↔ ∃ n, z = {a n, a (h n)})
    (vR : ∀ z, z ∈ R ↔ ∃ n, z = ZFSet.pair {a n, a (h n)} {a n, a (h n)})
    (hpc : ∀ n, ({a n, a (h n)} : ZFSet.{0}) ∈ V)
    (h1 : ∀ n, ({ZFSet.pair (a n) ∅} : ZFSet.{0}) ∈ V)
    (h2 : ∀ n m, ({ZFSet.pair (a n) ∅, ZFSet.pair (a m) oneOrd} : ZFSet.{0}) ∈ V) :
    IsPairsOrSingletonsPartitionIn V A J R := by
  have key : ∀ i X, ZFSet.pair i X ∈ R ↔ ∃ n, i = {a n, a (h n)} ∧ X = {a n, a (h n)} := by
    intro i X
    rw [vR]
    simp only [ZFSet.pair_inj]
  have key2 : ∀ x n m, x ∈ ({a n, a (h n)} : ZFSet.{0}) → x ∈ ({a m, a (h m)} : ZFSet.{0}) →
      ({a n, a (h n)} : ZFSet.{0}) = {a m, a (h m)} := by
    intro x n m hn hm
    have hc : m = n ∨ m = h n := by
      rcases ZFSet.mem_pair.1 hn with h3 | h3 <;> rcases ZFSet.mem_pair.1 hm with h4 | h4 <;>
        have h5 := ha _ _ (h3.symm.trans h4)
      · exact Or.inl h5.symm
      · exact Or.inr (by rw [h5, hi])
      · exact Or.inr h5.symm
      · exact Or.inl (by rw [← hi m, ← h5, hi])
    rcases hc with rfl | rfl
    · rfl
    · rw [hi]
      apply ZFSet.ext; intro z
      rw [ZFSet.mem_pair, ZFSet.mem_pair, or_comm]
  refine ⟨⟨hJ, hR, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨n, rfl⟩ := (vR z).1 hz
    refine ⟨_, (vJ _).2 ⟨n, rfl⟩, _, hpc n, ?_, rfl⟩
    intro x hx
    rcases ZFSet.mem_pair.1 hx with h3 | h3
    · exact (hA x).2 ⟨_, h3⟩
    · exact (hA x).2 ⟨_, h3⟩
  · intro i hi'
    obtain ⟨n, rfl⟩ := (vJ i).1 hi'
    exact ⟨_, hpc n, (vR _).2 ⟨n, rfl⟩⟩
  · intro i X1 X2 h3 h4
    obtain ⟨n, h5, h6⟩ := (key _ _).1 h3
    obtain ⟨m, h7, h8⟩ := (key _ _).1 h4
    rw [h6, h8, ← h5, h7]
  · intro i _ X h3
    obtain ⟨n, -, h6⟩ := (key _ _).1 h3
    rw [h6]; exact ⟨a n, ZFSet.mem_pair.2 (Or.inl rfl)⟩
  · intro i _ j _ X1 X2 x h3 h4 h5 h6
    obtain ⟨n, h7, h8⟩ := (key _ _).1 h3
    obtain ⟨m, h9, h10⟩ := (key _ _).1 h4
    rw [h8] at h5; rw [h10] at h6
    rw [h7, h9]; exact key2 x n m h5 h6
  · intro x hx
    obtain ⟨n, rfl⟩ := (hA x).1 hx
    exact ⟨_, (vJ _).2 ⟨n, rfl⟩, _, (vR _).2 ⟨n, rfl⟩, ZFSet.mem_pair.2 (Or.inl rfl)⟩
  · intro i _ X h3
    obtain ⟨n, -, h6⟩ := (key _ _).1 h3
    rw [h6]
    by_cases hn : h n = n
    · left
      rw [hn, ZFSet.pair_eq_singleton]
      exact ⟨_, h1 n, p6_bij1 _⟩
    · right
      exact ⟨_, h2 n (h n), p6_bij2 (fun h7 => hn (ha _ _ h7).symm)⟩

theorem p6_pairs_iso {V : Set ZFSet.{0}} {A I R J R₀ : ZFSet.{0}} (a : ℕ → ZFSet.{0})
    (hA : ∀ z, z ∈ A ↔ ∃ n, z = a n) (hR : IsPartitionIn V A I R) (h : ℕ → ℕ)
    (hh : ∀ i X n, ZFSet.pair i X ∈ R → a n ∈ X → X = {a n, a (h n)})
    (vJ : ∀ z, z ∈ J ↔ ∃ n, z = {a n, a (h n)})
    (vR : ∀ z, z ∈ R₀ ↔ ∃ n, z = ZFSet.pair {a n, a (h n)} {a n, a (h n)})
    (hrefl : ∀ X ∈ V, EquinumerousIn V X X) : ArePartitionsIsoIn V I R J R₀ := by
  obtain ⟨-, hRV, h1, h2, h3, h4, h5, h6⟩ := hR
  have hi : ∀ i X, ZFSet.pair i X ∈ R → i ∈ I ∧ X ∈ V ∧ X ∈ J := by
    intro i X h7
    obtain ⟨j, hj, Y, hY, hYA, h'⟩ := h1 _ h7
    rw [ZFSet.pair_inj] at h'
    obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨x, hx⟩ := h4 i hj X h7
    obtain ⟨n, rfl⟩ := (hA x).1 (hYA hx)
    exact ⟨hj, hY, (vJ _).2 ⟨n, hh i X n h7 hx⟩⟩
  refine ⟨R, hRV, ⟨⟨?_, ?_, h3⟩, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨j, hj, Y, hY, hYA, rfl⟩ := h1 _ hz
    exact ⟨j, hj, Y, (hi _ _ hz).2.2, rfl⟩
  · intro i hi'
    obtain ⟨X, -, hX⟩ := h2 i hi'
    exact ⟨X, (hi _ _ hX).2.2, hX⟩
  · intro i j X h7 h8
    obtain ⟨x, hx⟩ := h4 i (hi _ _ h7).1 X h7
    exact h5 i (hi _ _ h7).1 j (hi _ _ h8).1 X X x h7 h8 hx hx
  · intro X hX
    obtain ⟨n, rfl⟩ := (vJ X).1 hX
    obtain ⟨i, hi', X, hX, hn⟩ := h6 (a n) ((hA _).2 ⟨n, rfl⟩)
    refine ⟨i, hi', ?_⟩
    rw [← hh i X n hX hn]; exact hX
  · intro i _ j _ X Y h7 h8 h9
    obtain ⟨n, h10⟩ := (vR _).1 h9
    rw [ZFSet.pair_inj] at h10
    rw [h10.2, ← h10.1, h3 i X j h8 h7]
    exact hrefl _ (hi _ _ h7).2.1

theorem p6_same : Ev (fun N G => ∀ I R : ZFSet.{0},
    IsPairsOrSingletonsPartitionIn (Vof S1 N G) (val N G nA) I R →
    ∃ e : Finset ℕ, ∀ n m i X, n ≠ m → ZFSet.pair i X ∈ R → val N G (an n) ∈ X →
      val N G (an m) ∈ X → m ∈ e) := by
  have hsk : Ev (fun N (_ : Set Cond) => ∀ (n m : ℕ) (p : Cond),
      Sk N (fun l σ => ∃ ρ, l = [ρ] ∧ ∃ X, FMem (pr σ X) ρ p ∧ FMem (an n) X p ∧ FMem (an m) X p) ∧
      Sk N (fun l X => ∃ ρ σ, l = [ρ, σ] ∧ FMem (pr σ X) ρ p ∧ FMem (an n) X p ∧ FMem (an m) X p)) :=
    Ev.all fun n => Ev.all fun m => Ev.all fun p => (Ev.sk _).and (Ev.sk _)
  refine ((p6_move (fun ρ n m q => ∃ σ X, FMem (pr σ X) ρ q ∧ FMem (an n) X q ∧ FMem (an m) X q)
    ?_ ?_ ?_).and ((hsk.and (Ev.filt.and ((ev_mem (Q := Cond)).and ev_names))).and
      (((ev_val_pr (Q := Cond)).and (ev_upr_mem (Q := Cond))).and ev_an_inj))).mono ?_
  · rintro ρ n m q r ⟨σ, X, h1, h2, h3⟩ hr
    exact ⟨σ, X, h1.mono hr, h2.mono hr, h3.mono hr⟩
  · rintro ρ ρ' n m q h ⟨σ, X, h1, h2, h3⟩
    exact ⟨σ, X, h1.congr (FEq.refl _ _) (h.feq _), h2, h3⟩
  · rintro π ρ n m q ⟨σ, X, h1, h2, h3⟩
    have h4 := FMem.map (aut π fun _ => false) h1
    have h5 := FMem.map (aut π fun _ => false) h2
    have h6 := FMem.map (aut π fun _ => false) h3
    rw [map_pr] at h4
    rw [map_an] at h5 h6
    exact ⟨_, _, h4, h5, h6⟩
  · rintro N G ⟨hmv, ⟨hsk, hG, hm, -, han, -⟩, ⟨hpr, hcl⟩, hinj⟩ I R ⟨⟨hI, hR, k1, k2, k3, k4, k5, k6⟩, k7⟩
    obtain ⟨ρ, hρ, hS, rfl⟩ := hR
    have hi : ∀ i X, ZFSet.pair i X ∈ val N G ρ → i ∈ I ∧ X ∈ Vof S1 N G := by
      intro i X h7
      obtain ⟨j, hj, Y, hY, hYA, h'⟩ := k1 _ h7
      rw [ZFSet.pair_inj] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨hj, hY⟩
    obtain ⟨e, he⟩ := hmv ρ hρ hS
    refine ⟨e, fun n m i X hnm hX hn hm' => ?_⟩
    by_contra hme
    have hT : ∃ p ∈ G, ∃ σ X, FMem (pr σ X) ρ p ∧ FMem (an n) X p ∧ FMem (an m) X p := by
      obtain ⟨σ, hσ, -, h1⟩ := Vof_transitive S1 N G hI (hi _ _ hX).1
      obtain ⟨ξ, hξ, -, h2⟩ := (hi _ _ hX).2
      rw [h1, h2, ← hpr _ hσ _ hξ] at hX
      rw [h2] at hn hm'
      obtain ⟨p1, hp1, h3⟩ := (hm _ (hcl _ hσ _ hξ).2 _ hρ).1 hX
      obtain ⟨p2, hp2, h4⟩ := (hm _ (han n) _ hξ).1 hn
      obtain ⟨p3, hp3, h5⟩ := (hm _ (han m) _ hξ).1 hm'
      obtain ⟨p4, hp4, h6, h7⟩ := hG.dir _ hp1 _ hp2
      obtain ⟨p5, hp5, h8, h9⟩ := hG.dir _ hp4 _ hp3
      exact ⟨p5, hp5, σ, ξ, h3.mono (h8.trans h6), h4.mono (h8.trans h7), h5.mono h9⟩
    obtain ⟨m', h1, h2, p, hp, h3⟩ := he n m hnm hme hT
    obtain ⟨σ, hσ, ρ', h4, h5⟩ := (hsk n m' p).1 [ρ] (by simpa using hρ)
      (by obtain ⟨σ, X, h3⟩ := h3; exact ⟨σ, ρ, rfl, X, h3⟩)
    cases h4
    obtain ⟨ξ, hξ, ρ', σ', h6, h7, h8, h9⟩ := (hsk n m' p).2 [ρ, σ]
      (by intro x hx; rcases List.mem_pair.1 hx with rfl | rfl <;> assumption)
      (by obtain ⟨X, h5⟩ := h5; exact ⟨X, ρ, σ, rfl, h5⟩)
    cases h6
    have h10 := (hm _ (hcl _ hσ _ hξ).2 _ hρ).2 ⟨p, hp, h7⟩
    rw [hpr _ hσ _ hξ] at h10
    have h11 := (hm _ (han n) _ hξ).2 ⟨p, hp, h8⟩
    have h12 := (hm _ (han m') _ hξ).2 ⟨p, hp, h9⟩
    have h13 := k5 _ (hi _ _ hX).1 _ (hi _ _ h10).1 _ _ _ hX h10 hn h11
    rw [← h13] at h10
    rw [← k3 _ _ _ hX h10] at h12
    rcases p6_size (k7 _ (hi _ _ hX).1 _ hX) hn hm' h12 with h | h | h
    · exact hnm (hinj _ _ h)
    · exact h2 (hinj _ _ h).symm
    · exact h1 (hinj _ _ h).symm

theorem ev_pairs : Ev (fun N G => ∀ I R : ZFSet.{0},
    IsPairsOrSingletonsPartitionIn (Vof S1 N G) (val N G nA) I R →
    ∃ J R₀ : ZFSet.{0}, IsPairsOrSingletonsPartitionIn (Vof S0 N G) (val N G nA) J R₀ ∧
      ArePartitionsIsoIn (Vof S1 N G) I R J R₀) := by
  have hc : Ev (fun N (_ : Set Cond) => ∀ f : ℕ →₀ ℕ, p6_J (p6_hh f) ∈ N ∧ p6_R (p6_hh f) ∈ N) :=
    Ev.all fun f => (Ev.const _).and (Ev.const _)
  refine ((p6_same.and (hc.and (Ev.filt.and ev_names))).and
    ((((ev_val_pr (Q := Cond)).and (ev_val_upr (Q := Cond))).and
      ((ev_upr_mem (Q := Cond)).and (ev_val_nat (Q := Cond)))).and
      (ev_val_nA.and ((p6_refl S1).and ev_an_inj)))).mono ?_
  rintro N G ⟨⟨hsame, hc, hG, hnn, han, -⟩, ⟨⟨hpr, hupr⟩, hcl, hnat⟩, vA, hrefl, hinj⟩ I R hR
  obtain ⟨e, he⟩ := hsame I R hR
  obtain ⟨h, hi, h1, h2⟩ := p6_partner (fun n => val N G (an n)) hinj vA hR e he
  obtain ⟨f, hf⟩ := p6_hh_ex h e h1
  have hJN : p6_J h ∈ N := by rw [hf]; exact (hc f).1
  have hRN : p6_R h ∈ N := by rw [hf]; exact (hc f).2
  have npc : ∀ n, p6_pc h n ∈ N := fun n => (hcl _ (han n) _ (han (h n))).1
  have vpc : ∀ n, val N G (p6_pc h n) = {val N G (an n), val N G (an (h n))} :=
    fun n => hupr _ (han n) _ (han (h n))
  have vJ : ∀ z, z ∈ val N G (p6_J h) ↔ ∃ n, z = {val N G (an n), val N G (an (h n))} := by
    intro z
    rw [val_mem]
    constructor
    · rintro ⟨(n : ℕ), -, -, h3⟩
      exact ⟨n, h3.trans (vpc n)⟩
    · rintro ⟨n, h3⟩
      exact ⟨n, hG.top, npc n, h3.trans (vpc n).symm⟩
  have vpp : ∀ n, val N G (pr (p6_pc h n) (p6_pc h n)) =
      ZFSet.pair {val N G (an n), val N G (an (h n))} {val N G (an n), val N G (an (h n))} := by
    intro n; rw [hpr _ (npc n) _ (npc n), vpc]
  have vR : ∀ z, z ∈ val N G (p6_R h) ↔ ∃ n, z =
      ZFSet.pair {val N G (an n), val N G (an (h n))} {val N G (an n), val N G (an (h n))} := by
    intro z
    rw [val_mem]
    constructor
    · rintro ⟨(n : ℕ), -, -, h3⟩
      exact ⟨n, h3.trans (vpp n)⟩
    · rintro ⟨n, h3⟩
      exact ⟨n, hG.top, (hcl _ (npc n) _ (npc n)).2, h3.trans (vpp n).symm⟩
  have v0 : val N G (nn 0) = ∅ := (hnat 0).2
  have v1 : val N G (upr (nn 0) (nn 0)) = oneOrd := by
    rw [hupr _ (hnn 0) _ (hnn 0), v0]; exact ZFSet.pair_eq_singleton _
  have n1 : upr (nn 0) (nn 0) ∈ N := (hcl _ (hnn 0) _ (hnn 0)).1
  have hs0 : HS S0 (nn 0) := HS.chk _ _
  have m0 : ∀ n, pr (an n) (nn 0) ∈ N := fun n => (hcl _ (han n) _ (hnn 0)).2
  have m1 : ∀ n, pr (an n) (upr (nn 0) (nn 0)) ∈ N := fun n => (hcl _ (han n) _ n1).2
  refine ⟨val N G (p6_J h), val N G (p6_R h),
    p6_pairs_part (fun n => val N G (an n)) hinj vA h hi ⟨_, hJN, p6_HS_J hi h1, rfl⟩
      ⟨_, hRN, p6_HS_R hi h1, rfl⟩ vJ vR
      (fun n => ⟨_, npc n, HS.upr (HS_an _) (HS_an _), (vpc n).symm⟩) ?_ ?_,
    p6_pairs_iso (fun n => val N G (an n)) vA hR.1 h h2 vJ vR hrefl⟩
  · intro n
    refine ⟨upr (pr (an n) (nn 0)) (pr (an n) (nn 0)), (hcl _ (m0 n) _ (m0 n)).1,
      HS.upr (HS.pr (HS_an _) hs0) (HS.pr (HS_an _) hs0), ?_⟩
    rw [hupr _ (m0 n) _ (m0 n), hpr _ (han n) _ (hnn 0), v0, ZFSet.pair_eq_singleton]
  · intro n m
    refine ⟨upr (pr (an n) (nn 0)) (pr (an m) (upr (nn 0) (nn 0))), (hcl _ (m0 n) _ (m1 m)).1,
      HS.upr (HS.pr (HS_an _) hs0) (HS.pr (HS_an _) (HS.upr hs0 hs0)), ?_⟩
    rw [hupr _ (m0 n) _ (m1 m), hpr _ (han n) _ (hnn 0), hpr _ (han m) _ n1, v0, v1]
end CF

open CF in
theorem OMA.solution : type_of% @OMA.S_mo_464376.main := by
  obtain ⟨N, G, ⟨h0, h1, h2, h3, h4, h5, h6⟩, h7, h8, h9, h10⟩ :=
    (((ev_ZF S0).and ((ev_ZF S1).and (ev_names.and (ev_lin.and (ev_poset.and
      (ev_generic.and ev_ext)))))).and (ev_gset.and (ev_two.and (ev_pairs.and
        (Ev.const nA))))).exists
  refine ⟨Vof S0 N G, Vof S1 N G, val N G nA, val N G nP, val N G nle, Gs N G,
    Vof_transitive _ _ _, h0, ⟨nA, h10, HS_nA, rfl⟩, h3, h4, h5, h6, ?_, h7,
    Vof_transitive _ _ _, h1, h8, h9⟩
  rintro x ⟨τ, h, h', rfl⟩
  exact ⟨τ, h, HS01 h', rfl⟩
