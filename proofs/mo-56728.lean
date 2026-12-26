import OMAStatements.S_mo_56728

section
open OMA.S_mo_56728

namespace OMA.P_mo_56728

def path (R : A → A → Prop) : ℕ → A → Prop
  | 0, x => ¬ R x x ∧ ∀ y, ¬ R x y
  | n+1, x => ∃ y, ¬ R y y ∧ R x y ∧ path R n y

def edge (R : A → A → Prop) (x y : A) : Prop :=
  ∃ w, ¬ R w w ∧ R x w ∧ R w y

theorem chain {s : Fin 3 → A} (h : i ≠ j) :
    (chainTo n i j).holds R s ↔ path R n (s i) := by
  induction n generalizing s i j <;> simp [chainTo, PureFml.holds, path, h.symm, *]

def bound : MixFml → ℕ
  | .atomE .. => 0
  | .atomP k _ => k+1
  | .neg φ | .exi _ φ => bound φ
  | .conj φ ψ => max (bound φ) (bound ψ)

theorem semantics {R : B → B → Prop} {E : A → A → Prop}
    {P : ℕ → A → Prop} (f : A → B)
    (cov : ∀ y, R y y ↔ ∃ x, f x = y)
    (he : ∀ x y, E x y ↔ edge R (f x) (f y))
    (hp : ∀ k, k+1 ≤ b → ∀ x, P k x ↔ path R (k+2) (f x))
    (φ : MixFml) (hb : bound φ ≤ b) (s : Fin 3 → A) :
    φ.holds E P s ↔ (relativize φ).holds R (f ∘ s) := by
  have : ∀ i j, i ≠ spareVar i j ∧ j ≠ spareVar i j ∧ i ≠ nextVar i := by decide
  induction φ generalizing s with
  | atomE i j => simp [MixFml.holds, relativize, viaWitness, PureFml.holds, this i j, edge, he]
  | atomP k i => exact (hp k hb _).trans (chain (s := f ∘ s) (this i i).2.2).symm
  | neg φ ih => exact not_congr (ih hb s)
  | conj φ ψ ihφ ihψ => exact and_congr (ihφ (le_of_max_le_left hb) s) (ihψ (le_of_max_le_right hb) s)
  | exi i φ ih => simp [MixFml.holds, relativize, PureFml.holds, cov, ← Function.comp_update, ← ih hb]

abbrev Graph (A : Type) (b : ℕ) := A ⊕ ((A × A) ⊕ Fin (b+1))

def rel {A : Type} {b : ℕ} (E : A → A → Prop) (P : ℕ → A → Prop) :
    Graph A b → Graph A b → Prop
  | .inl x, .inl y => x = y
  | .inl x, .inr (.inl (u,v)) => x = u ∧ E u v
  | .inr (.inl (_,v)), .inl y => v = y
  | .inl x, .inr (.inr j) => P (j.val-1) x
  | .inr (.inr i), .inr (.inr j) => i.val = j.val+1
  | _, _ => False

section
variable {A : Type} {b : ℕ} {E : A → A → Prop} {P : ℕ → A → Prop}

theorem loops (x : Graph A b) : rel E P x x ↔ ∃ y : A, Sum.inl y = x := by
  rcases x with x | ⟨u,v⟩ | j <;> simp [rel]

theorem edges (x y : A) : E x y ↔ edge (@rel A b E P) (.inl x) (.inl y) := by
  simp [edge, rel]

theorem tail_path (n : ℕ) (i : Fin (b+1)) :
    path (rel E P) n (.inr (.inr i)) ↔ i.val = n := by
  induction n generalizing i with
  | zero => exact ⟨fun h => Nat.eq_zero_of_not_pos fun _ => h.2 (.inr (.inr ⟨i.1-1, by omega⟩))
      (by change i.1 = i.1-1+1; omega), fun h => ⟨by simp [rel], by rintro (_ | ⟨⟩ | _) <;> simp [rel]; omega⟩⟩
  | succ n ih => exact ⟨by rintro ⟨_ | ⟨⟩ | _, h⟩ <;> simp_all [rel],
      fun h => ⟨.inr (.inr ⟨n, by omega⟩), by simp [rel], h, (ih _).2 rfl⟩⟩

theorem predicates (k : ℕ) (hk : k+1 ≤ b) (x : A) :
    P k x ↔ path (@rel A b E P) (k+2) (.inl x) :=
  ⟨fun h => ⟨.inr (.inr ⟨k+1, by omega⟩), by simp [rel], by simp [rel, h], (tail_path _ _).2 rfl⟩,
    by rintro ⟨_ | ⟨⟩ | _, _, _, _ | ⟨⟩ | _, _⟩ <;> simp_all [rel, tail_path]⟩
end

theorem encode {s : Fin 3 → A} (h : MixFml.holds E P s φ) :
    (toPure φ).holds (@rel A (bound φ) E P) (Sum.inl ∘ s) :=
  ⟨rfl, rfl, rfl, (semantics Sum.inl loops edges predicates φ le_rfl s).1 h⟩

theorem decode {s : Fin 3 → B} (h : (toPure φ).holds R s) :
    ∃ t : Fin 3 → {x // R x x},
      φ.holds (fun x y => edge R x.val y.val) (fun k x => path R (k+2) x.val) t := by
  rcases h with ⟨_, _, _, hφ⟩
  exact ⟨fun i => ⟨s i, by fin_cases i <;> assumption⟩, (semantics Subtype.val (fun _ => by simp)
    (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) φ le_rfl _).2 hφ⟩

theorem inclusion (ψ : PureFml) (s : Fin 3 → A) : ψ.holds E s ↔ (liftPure ψ).holds E P s := by
  induction ψ generalizing s <;> simp [*, PureFml.holds, MixFml.holds, liftPure]

theorem sat (φ : MixFml) : φ.Satisfiable ↔ (toPure φ).Satisfiable :=
  ⟨fun ⟨A, _, E, P, s, h⟩ => ⟨Graph A (bound φ), ⟨.inl (s 0)⟩, rel E P, _, encode h⟩,
    fun ⟨_, _, _, _, h⟩ => let ⟨t, ht⟩ := decode h; ⟨_, ⟨t 0⟩, _, _, t, ht⟩⟩

end OMA.P_mo_56728

open OMA.P_mo_56728

theorem OMA.solution : type_of% @OMA.S_mo_56728.main := by
  classical
  exact ⟨sat, fun φ => ⟨fun ⟨A, _, _, E, P, s, h⟩ =>
    ⟨Graph A (bound φ), inferInstance, ⟨.inl (s 0)⟩, rel E P, _, encode h⟩,
    fun ⟨_, _, _, _, _, h⟩ => let ⟨t, ht⟩ := decode h; ⟨_, inferInstance, ⟨t 0⟩, _, _, t, ht⟩⟩,
    fun φ => by simpa [MixFml.Valid, MixFml.Satisfiable, PureFml.Valid, PureFml.Satisfiable,
      toPureValid, MixFml.holds, PureFml.holds] using not_congr (sat φ.neg),
    fun ψ => by simp [PureFml.Satisfiable, MixFml.Satisfiable, PureFml.FinSatisfiable,
      MixFml.FinSatisfiable, PureFml.Valid, MixFml.Valid, ← inclusion]⟩

end
