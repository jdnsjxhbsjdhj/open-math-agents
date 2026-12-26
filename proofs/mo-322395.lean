import OMAStatements.S_mo_322395
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_322395

section
variable {X : Type} {N : ℕ} (A : LevelAlgebra X N)
include A

lemma act_gt (x : X) : ∀ i, i < N → A.crit x ≤ i → i + 1 ≤ A.act x i := by
  intro i
  induction i with
  | zero =>
    intro h h2
    have h0 : A.crit x = 0 := by omega
    have := A.act_crit x (by omega)
    rw [h0] at this
    omega
  | succ i ih =>
    intro h h2
    rcases Nat.lt_or_ge i (A.crit x) with h3 | h3
    · have h0 : A.crit x = i + 1 := by omega
      have := A.act_crit x (by omega)
      rw [h0] at this
      omega
    · have h4 := ih (by omega) h3
      have h5 := A.act_le x i (by omega)
      have h6 := A.act_mono x (i+1) (by omega) i (by omega)
      rcases Nat.lt_or_ge (A.act x i) N with h7 | h7
      · have := A.act_strict x i (by omega) h7
        omega
      · omega

lemma shadow {n : ℕ} (hn : n + 1 ≤ N) (j : X) (hj : A.crit j = n) :
    ∀ (l : List X) (p a : X), A.eqv (n+1) p (A.op j a) →
      (∀ i, A.crit ((l.take i).foldl A.op p) ≤ n) →
      A.eqv (n+1) (l.foldl A.op p) (A.op j (l.foldl A.op a)) := by
  intro l
  induction l with
  | nil => intro p a h _; simpa using h
  | cons z l ih =>
    intro p a h hc
    simp only [List.foldl_cons]
    refine ih _ _ ?_ (fun i => by simpa using hc (i+1))
    have h0 : A.crit p ≤ n := by simpa using hc 0
    have h1 : A.eqv n z (A.op j z) := by
      have := A.eqv_fix j z
      rw [hj] at this
      exact A.eqv_symm n (by omega) _ _ this
    have h2 := A.eqv_left n (by omega) p _ _ h1
    have h3 := act_gt A p n (by omega) h0
    have h4 := A.eqv_anti _ (A.act_le p n (by omega)) (n+1) h3 _ _ h2
    have h5 := A.eqv_right (n+1) hn _ _ (A.op j z) h
    rw [A.ld]
    exact A.eqv_trans _ hn _ _ _ h4 h5

lemma P1 : ∀ n, n ≤ N → ∀ (x : X) (l : List X), 2 ^ n ≤ l.length + 1 →
    ∃ k, k < 2 ^ n ∧ n ≤ A.crit ((l.take k).foldl A.op x) := by
  intro n
  induction n with
  | zero => intro _ x l _; exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    intro hn x l hl
    rw [pow_succ] at hl ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨k, hk, hk2⟩ := ih (by omega) x l (by omega)
    have hj : A.crit ((l.take k).foldl A.op x) = n := by
      have := hcon k (by omega)
      omega
    obtain ⟨y, l', hy⟩ : ∃ y l', l.drop k = y :: l' := by
      cases h : l.drop k with
      | nil =>
        have := congrArg List.length h
        simp at this
        omega
      | cons y l' => exact ⟨y, l', rfl⟩
    have hlen : l'.length + 1 = l.length - k := by
      have := congrArg List.length hy
      simp at this
      omega
    obtain ⟨m, hm, hm2⟩ := ih (by omega) y l' (by omega)
    have key : ∀ i, (l'.take i).foldl A.op (A.op ((l.take k).foldl A.op x) y)
        = (l.take (k + (i+1))).foldl A.op x := by
      intro i
      rw [List.take_add, hy, List.foldl_append]
      simp
    have hs := shadow A hn _ hj (l'.take m) _ y (A.eqv_refl _ hn _) (by
      intro i
      rw [List.take_take, key]
      have := hcon (k + (min i m + 1)) (by omega)
      omega)
    rw [key] at hs
    have h1 := act_gt A _ n (by omega) hj.le
    have h2 := A.act_mono ((l.take k).foldl A.op x) _ (A.crit_le _) n hm2
    rw [← A.crit_op] at h2
    have h3 := A.eqv_crit _ hn _ _ (A.eqv_symm _ hn _ _ hs) (by omega)
    have := hcon (k + (m+1)) (by omega)
    omega

lemma id_op (p q : X) (h : A.crit p = N) : A.op p q = q := by
  have := A.eqv_fix p q
  rw [h] at this
  exact A.eqv_top _ _ this
end

inductive Reach {X : Type} {N : ℕ} (A : LevelAlgebra X N) (S : Finset X) : ℕ → X → Prop
  | base {s : X} : s ∈ S → Reach A S 0 s
  | step {k : ℕ} {p s : X} : Reach A S k p → A.crit p ≠ N → s ∈ S → Reach A S (k+1) (A.op p s)

section
variable {X : Type} {N : ℕ} (A : LevelAlgebra X N) (S : Finset X)

lemma reach_list {k : ℕ} {p : X} (h : Reach A S k p) :
    ∃ (x : X) (l : List X), x ∈ S ∧ (∀ y ∈ l, y ∈ S) ∧ l.length = k ∧ l.foldl A.op x = p ∧
      ∀ i < k, A.crit ((l.take i).foldl A.op x) ≠ N := by
  induction h with
  | @base s hs => exact ⟨s, [], hs, by simp, rfl, rfl, by simp⟩
  | @step k p s h hp hs ih =>
    obtain ⟨x, l, hx, hl, hk, hf, hi⟩ := ih
    refine ⟨x, l ++ [s], hx, ?_, by simp [hk], by simp [hf], ?_⟩
    · intro y hy
      rcases List.mem_append.1 hy with h | h
      · exact hl y h
      · rw [List.mem_singleton.1 h]; exact hs
    · intro i hik
      rw [List.take_append_of_le_length (by omega)]
      rcases Nat.lt_or_ge i k with h | h
      · exact hi i h
      · rw [List.take_of_length_le (by omega), hf]; exact hp

lemma reach_lt {k : ℕ} {p : X} (h : Reach A S k p) (hp : A.crit p ≠ N) : k + 1 < 2 ^ N := by
  obtain ⟨x, l, _, _, hk, hf, hi⟩ := reach_list A S h
  by_contra hc
  obtain ⟨i, hi1, hi2⟩ := P1 A N le_rfl x l (by omega)
  have h3 := A.crit_le ((l.take i).foldl A.op x)
  rcases Nat.lt_or_ge i k with h | h
  · exact hi i h (by omega)
  · rw [List.take_of_length_le (by omega), hf] at hi2
    have := A.crit_le p
    omega

lemma reach_op : ∀ (m k : ℕ) (p : X), Reach A S k p → A.crit p ≠ N → 2 ^ N ≤ k + m →
    ∀ (kq : ℕ) (q : X), Reach A S kq q → ∃ k', k < k' ∧ Reach A S k' (A.op p q) := by
  intro m
  induction m with
  | zero =>
    intro k p h hp hk
    have := reach_lt A S h hp
    omega
  | succ m ih =>
    intro k p h hp hk kq q hq
    induction hq with
    | base hs => exact ⟨k+1, by omega, .step h hp hs⟩
    | @step k1 q s hq hqc hs ih2 =>
      obtain ⟨k', hk', hr⟩ := ih2
      rw [A.ld]
      by_cases hc : A.crit (A.op p q) = N
      · rw [id_op A _ _ hc]
        exact ⟨k+1, by omega, .step h hp hs⟩
      · obtain ⟨k2, h2, h3⟩ := ih k' _ hr hc (by omega) _ _ (.step h hp hs)
        exact ⟨k2, by omega, h3⟩

lemma gen_reach {x : X} (h : Gen A.op (S : Set X) x) : ∃ k, Reach A S k x := by
  induction h with
  | base hs => exact ⟨0, .base (by simpa using hs)⟩
  | @mul x y _ _ ihx ihy =>
    obtain ⟨k, hk⟩ := ihx
    obtain ⟨k2, hk2⟩ := ihy
    by_cases hc : A.crit x = N
    · rw [id_op A _ _ hc]; exact ⟨k2, hk2⟩
    · obtain ⟨k', _, h⟩ := reach_op A S (2^N) k x hk hc (by omega) k2 y hk2
      exact ⟨k', h⟩

lemma P2 (hS : ∀ x, Gen A.op (S : Set X) x) :
    Finite X ∧ Nat.card X ≤ ∑ k ∈ Finset.range (2 ^ N), S.card ^ k := by
  classical
  rcases isEmpty_or_nonempty X with he | ⟨⟨x0⟩⟩
  · exact ⟨inferInstance, by simp⟩
  let e : X := if h : ∃ x, A.crit x = N then h.choose else x0
  let g : List X → X := fun l => match l with
    | [] => e
    | x :: l => l.foldl A.op x
  let f : (Σ k : Fin (2 ^ N), List.Vector S k) → X := fun v => g (v.2.1.map Subtype.val)
  have hf : Function.Surjective f := by
    intro p
    by_cases hp : A.crit p = N
    · refine ⟨⟨⟨0, by positivity⟩, ⟨[], rfl⟩⟩, ?_⟩
      have h : ∃ x, A.crit x = N := ⟨p, hp⟩
      have he : e = h.choose := dif_pos h
      have h2 : A.crit e = N := by rw [he]; exact h.choose_spec
      change e = p
      exact A.eqv_top _ _ (A.eqv_id N le_rfl _ _ h2.ge hp.ge)
    · obtain ⟨k, hk⟩ := gen_reach A S (hS p)
      have hlt := reach_lt A S hk hp
      obtain ⟨x, l, hx, hl, hk, hf, _⟩ := reach_list A S hk
      have hm : ∀ y ∈ x :: l, y ∈ S := by
        intro y hy
        rcases List.mem_cons.1 hy with h | h
        · rw [h]; exact hx
        · exact hl y h
      refine ⟨⟨⟨k+1, hlt⟩, ⟨(x :: l).attachWith (· ∈ S) hm, by simp [hk]⟩⟩, ?_⟩
      change g (((x :: l).attachWith (· ∈ S) hm).map Subtype.val) = p
      rw [List.attachWith_map_subtype_val]
      exact hf
  refine ⟨Finite.of_surjective f hf, (Nat.card_le_card_of_surjective f hf).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [card_vector, Fintype.card_coe]
  rw [Finset.sum_range]
end

def A1 (r : ℕ) : LevelAlgebra (Option (Fin r)) 1 where
  op x y := if x = none then y else none
  crit x := if x = none then 1 else 0
  act x i := if x = none then i else 1
  eqv i x y := i = 0 ∨ x = y
  ld x y z := by split_ifs <;> simp_all
  crit_le x := by split_ifs <;> simp
  act_le x i hi := by split_ifs <;> omega
  act_top x := by simp
  act_mono x j hj i hi := by split_ifs <;> omega
  act_strict x i hi := by split_ifs <;> omega
  act_below x i hi := by split_ifs <;> omega
  act_crit x := by split_ifs <;> simp
  crit_op x y := by split_ifs <;> simp_all
  act_op x y i hi := by split_ifs <;> simp_all
  eqv_refl := by simp
  eqv_symm i hi x y h := h.imp id Eq.symm
  eqv_trans i hi x y z h1 h2 := by
    rcases h1 with h | h
    · exact .inl h
    · rw [h]; exact h2
  eqv_anti j hj i hi x y h := by
    rcases h with h | h
    · left; omega
    · exact .inr h
  eqv_top x y h := by simpa using h
  eqv_right i hi x x' y h := by
    rcases h with h | h
    · exact .inl h
    · right; rw [h]
  eqv_left i hi z x y h := by
    rcases h with h | h
    · by_cases hz : z = none <;> simp [hz, h]
    · right; rw [h]
  eqv_fix x y := by by_cases hz : x = none <;> simp [hz]
  eqv_crit i hi x y h h2 := by
    rcases h with h | h
    · omega
    · rw [← h]; exact h2
  eqv_id i hi x y h1 h2 := by
    by_cases hz : x = none <;> by_cases hy : y = none <;> simp_all

def op3 (x y : Fin 8) : Fin 8 :=
  (![![0,1,2,3,4,5,6,7], ![0,2,4,6,0,2,4,6], ![0,3,4,7,0,3,4,7], ![0,4,0,4,0,4,0,4],
    ![0,5,6,7,0,5,6,7], ![0,6,0,6,0,6,0,6], ![0,7,0,7,0,7,0,7], ![0,0,0,0,0,0,0,0]] :
    Fin 8 → Fin 8 → Fin 8) x y

def crit3 (x : Fin 8) : ℕ := (![3,0,1,0,2,0,1,0] : Fin 8 → ℕ) x

def act3 (x : Fin 8) (i : ℕ) : ℕ := crit3 (op3 x (Fin.ofNat 8 (2 ^ i)))

def A3 : LevelAlgebra (Fin 8) 3 where
  op := op3
  crit := crit3
  act := act3
  eqv i x y := x.val % 2 ^ i = y.val % 2 ^ i
  ld := by decide +kernel
  crit_le := by decide +kernel
  act_le := by decide +kernel
  act_top := by decide +kernel
  act_mono := by decide +kernel
  act_strict := by decide +kernel
  act_below := by decide +kernel
  act_crit := by decide +kernel
  crit_op := by decide +kernel
  act_op := by decide +kernel
  eqv_refl := by decide +kernel
  eqv_symm := by decide +kernel
  eqv_trans := by decide +kernel
  eqv_anti := by decide +kernel
  eqv_top := by decide +kernel
  eqv_right := by decide +kernel
  eqv_left := by decide +kernel
  eqv_fix := by decide +kernel
  eqv_crit := by decide +kernel
  eqv_id := by decide +kernel

lemma gen3 : ∀ x, Gen A3.op (({1} : Finset (Fin 8)) : Set (Fin 8)) x := by
  have h1 : Gen A3.op (({1} : Finset (Fin 8)) : Set (Fin 8)) 1 := .base (by simp)
  have h2 : Gen A3.op (({1} : Finset (Fin 8)) : Set (Fin 8)) 2 := .mul h1 h1
  have h3 : Gen A3.op (({1} : Finset (Fin 8)) : Set (Fin 8)) 3 := .mul h2 h1
  have h4 : Gen A3.op (({1} : Finset (Fin 8)) : Set (Fin 8)) 4 := .mul h3 h1
  have h5 : Gen A3.op (({1} : Finset (Fin 8)) : Set (Fin 8)) 5 := .mul h4 h1
  have h6 : Gen A3.op (({1} : Finset (Fin 8)) : Set (Fin 8)) 6 := .mul h5 h1
  have h7 : Gen A3.op (({1} : Finset (Fin 8)) : Set (Fin 8)) 7 := .mul h6 h1
  have h0 : Gen A3.op (({1} : Finset (Fin 8)) : Set (Fin 8)) 0 := .mul h7 h1
  intro x
  fin_cases x
  exacts [h0, h1, h2, h3, h4, h5, h6, h7]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_322395.main := by
  refine ⟨fun X N A => ⟨fun x l hl => ?_, P2 A, fun hX h => ?_⟩, fun r hr => ?_, ?_⟩
  · obtain ⟨k, hk, h⟩ := P1 A N le_rfl x l hl
    exact ⟨k, hk, le_antisymm (A.crit_le _) h⟩
  · choose f hf using h
    have := Nat.card_le_card_of_injective (fun i : Fin (N+1) => f i.1 (by omega)) (by
      intro i j hij
      have h2 := congrArg A.crit hij
      simp only [hf] at h2
      exact Fin.ext h2)
    simpa using this
  · refine ⟨Option (Fin r), A1 r, Finset.univ.map Function.Embedding.some, by simp, ?_, ?_⟩
    · have hs : ∀ i : Fin r, OMA.S_mo_322395.Gen (A1 r).op
          ((Finset.univ.map Function.Embedding.some : Finset (Option (Fin r))) :
            Set (Option (Fin r))) (some i) := fun i => .base (by simp)
      intro x
      cases x with
      | some i => exact hs i
      | none => exact .mul (hs ⟨0, hr⟩) (hs ⟨0, hr⟩)
    · simp [Finset.sum_range_succ, add_comm]
  · exact ⟨Fin 8, A3, {1}, by simp, gen3, by simp⟩
