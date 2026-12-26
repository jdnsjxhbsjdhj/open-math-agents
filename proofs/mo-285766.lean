import OMAStatements.S_mo_285766
import Mathlib

open OMA.S_mo_285766 Cardinal

namespace OMA_Helpers

/-- Expansion of the sum of `I` and the naturals by a point `i`. -/
def Mod (I : Type) (i : I) : Model (Option ℕ) (I ⊕ ℕ → I ⊕ ℕ → Prop) where
  carrier := I ⊕ ℕ
  nonempty := ⟨.inl i⟩
  const := fun c => c.elim (.inl i) .inr
  rel := fun r => r

abbrev Fm (I : Type) := Form (Option ℕ) (I ⊕ ℕ → I ⊕ ℕ → Prop)

def imp {I : Type} (a b : Fm I) : Fm I := .neg (.conj a (.neg b))

theorem sat_imp {I : Type} (M : Model (Option ℕ) (I ⊕ ℕ → I ⊕ ℕ → Prop)) (a b : Fm I) (v V) :
    Sat M (imp a b) v V ↔ (Sat M a v V → Sat M b v V) := by
  simp [imp, Sat]

def p {I : Type} (A : Set I) : I ⊕ ℕ → I ⊕ ℕ → Prop := fun x _ => ∃ i ∈ A, x = .inl i
def nat {I : Type} : I ⊕ ℕ → I ⊕ ℕ → Prop := fun x _ => ∃ n, x = .inr n
def suc {I : Type} : I ⊕ ℕ → I ⊕ ℕ → Prop := fun x y => ∃ n, x = .inr n ∧ y = .inr (n + 1)
def out {I : Type} (X : ℕ → Set I) : I ⊕ ℕ → I ⊕ ℕ → Prop :=
  fun x y => ∃ i n, x = .inl i ∧ y = .inr n ∧ i ∉ X n

def at' {I : Type} (A : Set I) : Fm I := .rel (p A) (.const none) (.const none)

theorem sat_at {I : Type} (A : Set I) (i : I) (v V) : Sat (Mod I i) (at' A) v V ↔ i ∈ A := by
  simp [at', Sat, Mod, Term.val, p]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_285766.main := by
  classical
  intro κ hκ I F hF hc
  obtain ⟨N, hN⟩ := hκ (Option ℕ) (I ⊕ ℕ → I ⊕ ℕ → Prop)
    {φ | {i | ∀ v V, Sat (Mod I i) φ v V} ∈ F} (by
      intro t ht hlt
      have h := hc ((fun φ => {i | ∀ v V, Sat (Mod I i) φ v V}) '' t)
        (mk_image_le.trans_lt hlt) (by
          rintro _ ⟨φ, hφ, rfl⟩
          exact ht hφ)
      obtain ⟨i, hi⟩ := hF.nonempty_of_mem h
      exact ⟨Mod I i, fun φ hφ => hi _ ⟨φ, hφ, rfl⟩⟩)
  have key : ∀ φ : Fm I, (∀ i v V, Sat (Mod I i) φ v V) → ∀ v V, Sat N φ v V := fun φ h =>
    hN φ (Filter.mem_of_superset Filter.univ_mem fun i _ => h i)
  obtain ⟨d⟩ := N.nonempty
  let v0 : ℕ → N.carrier := fun _ => d
  let V0 : ℕ → Set N.carrier := fun _ => ∅
  let c := N.const none
  let W : Filter I :=
    { sets := {A | N.rel (p A) c c}
      univ_sets := key (at' Set.univ) (fun i v V => (sat_at _ i v V).2 trivial) v0 V0
      sets_of_superset := by
        intro A B hA hAB
        exact (sat_imp N (at' A) (at' B) v0 V0).1 (key _ (fun i v V => by
          rw [sat_imp, sat_at, sat_at]; exact fun h => hAB h) v0 V0) hA
      inter_sets := by
        intro A B hA hB
        exact (sat_imp N (.conj (at' A) (at' B)) (at' (A ∩ B)) v0 V0).1 (key _ (fun i v V => by
          rw [sat_imp, Sat, sat_at, sat_at, sat_at]; exact fun h => h) v0 V0) ⟨hA, hB⟩ }
  have hW : ∀ A, Aᶜ ∉ W ↔ A ∈ W := by
    intro A
    constructor
    · intro h
      exact (sat_imp N (.neg (at' Aᶜ)) (at' A) v0 V0).1 (key _ (fun i v V => by
          rw [sat_imp, Sat, sat_at, sat_at]; simp) v0 V0) h
    · intro h
      exact (sat_imp N (at' A) (.neg (at' Aᶜ)) v0 V0).1 (key _ (fun i v V => by
          rw [sat_imp, Sat, sat_at, sat_at]; simp) v0 V0) h
  refine ⟨Ultrafilter.ofComplNotMemIff W hW, ?_, ?_⟩
  · intro A hA
    exact hN (at' A) (Filter.mem_of_superset hA fun i hi v V => (sat_at _ i v V).2 hi) v0 V0
  · intro X hX
    change (⋂ n, X n) ∈ W
    have hX' : ∀ n, N.rel (p (X n)) c c := hX
    by_contra hn
    -- some index witnesses the failure
    have h1 := (sat_imp N (.neg (at' (⋂ n, X n)))
      (.ex1 0 (.conj (.rel nat (.var 0) (.var 0)) (.rel (out X) (.const none) (.var 0)))) v0 V0).1
      (key _ (fun i v V => by
        rw [sat_imp, Sat, sat_at]
        intro h
        simp only [Set.mem_iInter, not_forall] at h
        obtain ⟨n, h⟩ := h
        exact ⟨.inr n, ⟨n, rfl⟩, i, n, rfl, rfl, h⟩) v0 V0) hn
    obtain ⟨a, ha, hao⟩ := h1
    have ha' : N.rel nat a a := ha
    have hao' : N.rel (out X) c a := hao
    -- the natural number part is standard
    have h2 := (sat_imp N (.conj (.rel nat (.var 0) (.var 0))
        (.conj (.mem (.const (some 0)) 0) (.neg (.mem (.var 0) 0))))
      (.ex1 1 (.ex1 2 (.conj (.mem (.var 1) 0) (.conj (.rel suc (.var 1) (.var 2))
        (.neg (.mem (.var 2) 0)))))) (fun _ => a)
        (fun _ => Set.range fun n => N.const (some n))).1
      (key _ (fun i v V => by
        rw [sat_imp]
        rintro ⟨⟨n, hn⟩, h0, hx⟩
        by_contra hcon
        have all : ∀ m : ℕ, (Sum.inr m : I ⊕ ℕ) ∈ V 0 := by
          intro m
          induction m with
          | zero => exact h0
          | succ m ih =>
            by_contra hm
            exact hcon ⟨.inr m, .inr (m+1), ih, ⟨m, rfl, rfl⟩, hm⟩
        apply hx
        have hn' : v 0 = Sum.inr n := hn
        change v 0 ∈ V 0
        rw [hn']
        exact all n) _ _)
    have hr : a ∈ Set.range fun n => N.const (some n) := by
      by_contra hr
      obtain ⟨x, y, hx, hxy, hy⟩ := h2 ⟨ha', ⟨0, rfl⟩, hr⟩
      have hx' : x ∈ Set.range fun n => N.const (some n) := hx
      have hxy' : N.rel suc x y := hxy
      have hy' : y ∉ Set.range fun n => N.const (some n) := hy
      obtain ⟨n, rfl⟩ := hx'
      have h3 := (sat_imp N (.rel suc (.const (some n)) (.var 0))
        (.eq (.const (some (n+1))) (.var 0)) (fun _ => y) V0).1 (key _ (fun i v V => by
          rw [sat_imp]
          rintro ⟨m, hm, hm'⟩
          have e : n = m := Sum.inr.inj hm
          subst e
          exact hm'.symm) _ _) hxy'
      exact hy' ⟨n+1, h3⟩
    obtain ⟨n, rfl⟩ := hr
    exact (sat_imp N (at' (X n)) (.neg (.rel (out X) (.const none) (.const (some n)))) v0 V0).1
      (key _ (fun i v V => by
        rw [sat_imp, sat_at]
        rintro h ⟨j, m, hj, hm, hx⟩
        have e : i = j := Sum.inl.inj hj
        have e' : n = m := Sum.inr.inj hm
        subst e e'
        exact hx h) v0 V0) (hX' n) hao'
