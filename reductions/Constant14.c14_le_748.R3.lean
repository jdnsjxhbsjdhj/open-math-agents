import FormalConjectures.OptimizationConstants.«14»

/-! A reduction via set semantics and the derivability conditions for a proof search.
Credit: @bigdegenenergy. -/
namespace OMA.R_Constant14_c14_le_748_R3

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Constant14 Turing BusyBeaver
open FFL.Entailment

-- Soundness in the universe of small sets. The set language has no function symbols.
def H1 : Prop :=
  ∃ V : ∀ d, (Fin d → ZFSet.{0}) → SetTheorySemisentence d → Prop,
    (∀ d e,
      (¬ V d e ⊥) ∧
      (∀ a, V d e (∼a) ↔ ¬ V d e a) ∧
      (∀ a b, V d e (a ⋎ b) ↔ V d e a ∨ V d e b) ∧
      (∀ a, V d e (∃¹ a) ↔ ∃ x, V (d+1) (Fin.cons x e) a) ∧
      (∀ i j, V d e (.rel Language.Set.Rel.eq ![.bvar i, .bvar j]) ↔ e i = e j) ∧
      (∀ i j, V d e (.rel Language.Set.Rel.mem ![.bvar i, .bvar j]) ↔ e i ∈ e j)) ∧
    ∀ a, Provable 𝗭𝗙𝗖 a → V 0 Fin.elim0 a

-- Adequacy of the encoded orbit, independent of the proof calculus.
def H2 : Prop :=
  ∀ V : ∀ d, (Fin d → ZFSet.{0}) → SetTheorySemisentence d → Prop,
    (∀ d e,
      (¬ V d e ⊥) ∧
      (∀ a, V d e (∼a) ↔ ¬ V d e a) ∧
      (∀ a b, V d e (a ⋎ b) ↔ V d e a ∨ V d e b) ∧
      (∀ a, V d e (∃¹ a) ↔ ∃ x, V (d+1) (Fin.cons x e) a) ∧
      (∀ i j, V d e (.rel Language.Set.Rel.eq ![.bvar i, .bvar j]) ↔ e i = e j) ∧
      (∀ i j, V d e (.rel Language.Set.Rel.mem ![.bvar i, .bvar j]) ↔ e i ∈ e j)) →
  ∀ (n : ℕ) [NeZero n] (M : Machine (Fin 2) (Fin n)),
    V 0 Fin.elim0 (halts M) →
    let step := fun c : ℕ × ℤ × (ℤ → Fin 2) =>
      if h : c.1 < n then
        let t := transitionCode M ⟨c.1, h⟩ (c.2.2 c.2.1)
        (t.1, c.2.1 + (t.2.2 : ℤ) - 1, Function.update c.2.2 c.2.1 (Fin.ofNat 2 t.2.1))
      else c
    ∃ k : ℕ, (step^[k] (0, 0, fun _ => 0)).1 = n

-- Proof-search implementation and its internal specification. B represents
-- provability; G is its diagonal sentence. Only one direction of each of the
-- external and internal simulation theorems is needed, in opposite directions.
def H3 : Prop :=
  ∃ n ≤ 748, ∃ _ : NeZero n, ∃ M : Machine (Fin 2) (Fin n),
    (let step := fun c : ℕ × ℤ × (ℤ → Fin 2) =>
      if h : c.1 < n then
        let t := transitionCode M ⟨c.1, h⟩ (c.2.2 c.2.1)
        (t.1, c.2.1 + (t.2.2 : ℤ) - 1, Function.update c.2.2 c.2.1 (Fin.ofNat 2 t.2.1))
      else c
     ∀ k : ℕ, (step^[k] (0, 0, fun _ => 0)).1 = n → Provable 𝗭𝗙𝗖 ⊥) ∧
    ∃ (B : SetTheorySentence → SetTheorySentence) (G : SetTheorySentence),
      (∀ a, Provable 𝗭𝗙𝗖 a → Provable 𝗭𝗙𝗖 (B a)) ∧
      (∀ a b, Provable 𝗭𝗙𝗖 (B (a 🡒 b) 🡒 (B a 🡒 B b))) ∧
      (∀ a, Provable 𝗭𝗙𝗖 (B a 🡒 B (B a))) ∧
      Provable 𝗭𝗙𝗖 (G 🡒 (B G 🡒 ⊥)) ∧
      Provable 𝗭𝗙𝗖 ((B G 🡒 ⊥) 🡒 G) ∧
      Provable 𝗭𝗙𝗖 (B ⊥ 🡒 halts M)

-- Pure propositional rules of the sequent calculus, independent of set theory.
def H4 : Prop :=
  ∀ (T : SetTheory),
    (∀ a b : SetTheorySentence, Provable T (a 🡒 b) → Provable T a → Provable T b) ∧
    (∀ a b c : SetTheorySentence, Provable T (a 🡒 b) → Provable T (b 🡒 c) →
      Provable T (a 🡒 c)) ∧
    (∀ a b c : SetTheorySentence, Provable T (a 🡒 b) → Provable T (a 🡒 (b 🡒 c)) →
      Provable T (a 🡒 c)) ∧
    (∀ a : SetTheorySentence, Provable T (∼a) → Provable T (a 🡒 ⊥))

theorem main : H1 → H2 → H3 → H4 → type_of% @Constant14.c14_le_748 := by
  intro model adequate implementation rules
  obtain ⟨V, semantics, valid⟩ := model
  have con : 𝗭𝗙𝗖 ⊬ (⊥ : SetTheorySentence) := fun p =>
    (semantics 0 Fin.elim0).1 (valid _ p)
  obtain ⟨n, hn, nz, M, run, B, G, nec, dist, introspect, fwd, back, sim⟩ := implementation
  obtain ⟨mp, chain, combine, neg⟩ := rules 𝗭𝗙𝗖
  have lift (a b : SetTheorySentence) (p : Provable 𝗭𝗙𝗖 (a 🡒 b)) :
      Provable 𝗭𝗙𝗖 (B a 🡒 B b) := mp _ _ (dist a b) (nec _ p)
  have collapse : Provable 𝗭𝗙𝗖 (B G 🡒 B ⊥) :=
    combine _ _ _ (introspect G) (chain _ _ _ (lift _ _ fwd) (dist (B G) ⊥))
  have pos : 𝗭𝗙𝗖 ⊬ halts M := by
    intro p
    obtain ⟨k, hk⟩ := adequate V semantics n M (valid _ p)
    exact con (run k hk)
  have negative : 𝗭𝗙𝗖 ⊬ ∼halts M := by
    intro p
    have refute := chain _ _ _ (chain _ _ _ collapse sim) (neg _ p)
    have g := mp _ _ back refute
    exact con (mp _ _ refute (nec _ g))
  apply le_trans _ hn
  unfold C14
  apply Nat.sInf_le
  exact ⟨nz, M, pos, negative⟩

end OMA.R_Constant14_c14_le_748_R3
