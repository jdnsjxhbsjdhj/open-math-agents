import OMAReductions.R_Constant14_c14_le_748_R3

/-! Credit: @bigdegenenergy.
Use a head-relative safety certificate for the external simulation, and
numeralwise pullback for the diagonal argument. An instance at m is the
existential closure of the conjunction with the graph of numeral m. -/
namespace OMA.R_Constant14_c14_le_748_R3_H3_R1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.Entailment Constant14 Turing BusyBeaver

-- Proof-search compiler specification. The coding requirement on the two
-- numberings is only that self-instantiation acts by a primitive recursive map.
-- I is an invariant on tapes recentered after every instruction.
def H1 : Prop :=
  ∃ n ≤ 748, ∃ _ : NeZero n, ∃ M : Machine (Fin 2) (Fin n),
    (∃ I : ℕ → (ℤ → Fin 2) → Prop,
      I 0 (fun _ => 0) ∧
      (∀ (q : Fin n) w, I q.val w →
        let t := transitionCode M q (w 0)
        I t.1 (fun j => Function.update w 0 (Fin.ofNat 2 t.2.1) (j + (t.2.2 : ℤ) - 1))) ∧
      (∀ w, I n w → Provable 𝗭𝗙𝗖 ⊥)) ∧
    ∃ (code : SetTheorySentence → ℕ) (idx : SetTheorySemisentence 1 → ℕ)
      (f : ℕ → ℕ) (P : SetTheorySemisentence 1),
      Primrec f ∧
      (∀ Q, code (∃¹ (numeral (idx Q) ⋏ Q)) = f (idx Q)) ∧
      (let B := fun a => ∃¹ (numeral (code a) ⋏ P)
       (∀ a, Provable 𝗭𝗙𝗖 a → Provable 𝗭𝗙𝗖 (B a)) ∧
       (∀ a b, Provable 𝗭𝗙𝗖 (B (a 🡒 b) 🡒 (B a 🡒 B b))) ∧
       (∀ a, Provable 𝗭𝗙𝗖 (B a 🡒 B (B a))) ∧
       Provable 𝗭𝗙𝗖 (B ⊥ 🡒 halts M))

-- Numeralwise representability: pull back a unary formula along a
-- primitive recursive function. No uniform internal totality is required.
def H2 : Prop :=
  ∀ f : ℕ → ℕ, Primrec f → ∀ P : SetTheorySemisentence 1,
    ∃ Q : SetTheorySemisentence 1, ∀ m : ℕ,
      Provable 𝗭𝗙𝗖 ((∃¹ (numeral m ⋏ Q)) 🡘 (∃¹ (numeral (f m) ⋏ P)))

-- A numeral graph names exactly one set. Thus one can negate the
-- predicate before instantiating, even modulo provable equivalence.
def H3 : Prop :=
  ∀ (m : ℕ) (Q : SetTheorySemisentence 1) (A : SetTheorySentence),
    Provable 𝗭𝗙𝗖 ((∃¹ (numeral m ⋏ Q)) 🡘 A) →
    Provable 𝗭𝗙𝗖 ((∃¹ (numeral m ⋏ (Q 🡒 ⊥))) 🡒 (A 🡒 ⊥)) ∧
    Provable 𝗭𝗙𝗖 ((A 🡒 ⊥) 🡒 (∃¹ (numeral m ⋏ (Q 🡒 ⊥))))

lemma recenter (w : ℤ → Fin 2) (x d : ℤ) (b : Fin 2) :
    (fun j => Function.update w x b (x + d - 1 + j)) =
    (fun j => Function.update (fun i => w (x + i)) 0 b (j + d - 1)) := by
  funext j
  rw [show x + d - 1 + j = x + (j + d - 1) by omega]
  by_cases h : j + d - 1 = 0
  · simp [h]
  · rw [Function.update_of_ne (show x + (j + d - 1) ≠ x by omega), Function.update_of_ne h]

theorem main : H1 → H2 → H3 → OMA.R_Constant14_c14_le_748_R3.H3 := by
  intro compiler pull neg
  obtain ⟨n, hn, inst, M, ⟨I, initial, advance, finish⟩, code, idx, f, P, hf, diag,
    nec, dist, pos, bridge⟩ := compiler
  let B := fun a => ∃¹ (numeral (code a) ⋏ P)
  obtain ⟨Q, hQ⟩ := pull f hf P
  let R : SetTheorySemisentence 1 := Q 🡒 ⊥
  let G : SetTheorySentence := ∃¹ (numeral (idx R) ⋏ R)
  have eqB : B G = ∃¹ (numeral (f (idx R)) ⋏ P) := by
    unfold B G
    rw [diag R]
  have h := neg (idx R) Q (B G) (by rw [eqB]; exact hQ _)
  refine ⟨n, hn, inst, M, ?_, B, G, nec, dist, pos, h.1, h.2, bridge⟩
  intro step k
  let start : ℕ × ℤ × (ℤ → Fin 2) := (0, 0, fun _ => 0)
  have inv : ∀ l : ℕ, let c := step^[l] start; I c.1 (fun j => c.2.2 (c.2.1 + j)) := by
    intro l
    induction l with
    | zero => exact initial
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      let c := step^[l] start
      change I c.1 (fun j => c.2.2 (c.2.1 + j)) at ih
      change I (step c).1 (fun j => (step c).2.2 ((step c).2.1 + j))
      unfold step
      by_cases hc : c.1 < n
      · simp only [dif_pos hc]
        rw [recenter]
        have a := advance ⟨c.1, hc⟩ (fun j => c.2.2 (c.2.1 + j)) ih
        simpa only [add_zero] using a
      · simp only [dif_neg hc]
        exact ih
  intro halt
  have last := inv k
  change I (step^[k] start).1 _ at last
  change (step^[k] start).1 = n at halt
  rw [halt] at last
  exact finish _ last

end OMA.R_Constant14_c14_le_748_R3_H3_R1
